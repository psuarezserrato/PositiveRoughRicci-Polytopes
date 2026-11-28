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

public import RoughRicciPolytopes.Polytopes.IntrinsicBoundary
public import RoughRicciPolytopes.RoughTransport.VacuityAndCouplings
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Unconditional Jung's Theorem, Boundary Voronoi Discretization, and Lemma 3.1

This module implements Milestone `M2` Part 2 of `RoughRicciAlexPolyGraph-2026.tex` (§3.1):

1. **Unconditional Jung's Theorem (`thm_Jung_enclosing_radius`)**: in any finite-dimensional real
   inner-product space $E$ of dimension $m$, every nonempty compact subset $S \subset E$ of
   diameter $\le D$ is contained in a closed ball of radius $r \le \sqrt{\frac{m}{2(m+1)}}\,D$
   centered in $\mathrm{conv}(S)$ (proved via global radius minimization, Hahn–Banach separation,
   and Carathéodory's theorem).
2. **Intrinsic Boundary Voronoi Discretization (`boundaryVoronoiDiscretization`,
   `boundaryVoronoiRadius`, `boundaryVertexMMS`)**: tie-broken Borel Voronoi partition of
   `(BoundaryPoint P, d_∂P, boundaryMeasure P)` centered at $V(P)$, with strictly positive
   covering radius $R_{\partial P}(P) > 0$, unconditional full support
   `(boundaryVertexMMS P hd).support = Set.univ`, strictly positive vertex masses $m_V(\{v\}) > 0$,
   and sharp Sturm $\mathbb{D}$-bound $\mathbb{D}(M_V, M_{\partial P}) \le R_{\partial P}(P)$.
3. **Simplicial Polytopes and Lemma 3.1 (`IsSimplicialPolytope`, `facetEnclosingRadius`,
   `lem_jung_voronoi_radius`, `lem_jung_voronoi_radius_simplicial`,
   `lem_jung_voronoi_radius_dim3`, `equilateralTriangle_voronoiRadius_eq`)**:
   $R_{\partial P}(P) \le \max_{F \in \mathcal{F}(P)} r_{\mathrm{enc}}(F)$, specializing for
   simplicial polytopes to $R_{\partial P}(P) \le \sqrt{\frac{d-1}{2d}}\,L_T \le L_T / \sqrt{2}$
   and for $d = 3$ to $R_{\partial P}(P) \le L_T / \sqrt{3}$, with sharpness on an equilateral
   triangle.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem jung_sq_bound_of_card_le {r D s : ℝ} {k m : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    (hs : (1 : ℝ) / (k : ℝ) ≤ s) (h2r : 2 * r ^ 2 ≤ D ^ 2 * (1 - s)) :
    r ^ 2 ≤ ((m : ℝ) / (2 * ((m : ℝ) + 1))) * D ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkm' : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
  have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hkpos hkm'
  have hsub : 1 - (1 : ℝ) / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    field_simp [hmpos.ne']
    ring
  have h1ms : 1 - s ≤ (m : ℝ) / ((m : ℝ) + 1) := by linarith
  have h2 : 2 * r ^ 2 ≤ ((m : ℝ) / ((m : ℝ) + 1)) * D ^ 2 := by
    nlinarith [sq_nonneg D]
  have h3 : ((m : ℝ) / (2 * ((m : ℝ) + 1))) * D ^ 2 =
      (((m : ℝ) / ((m : ℝ) + 1)) * D ^ 2) / 2 := by
    field_simp [hmpos.ne']
  linarith

-- tier: T0
theorem jung_factor_sq_le_half {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ 1 / 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

-- tier: T0
theorem jung_factor_dim3_sq :
    (((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ)) = 1 / 3 := by
  norm_num

-- tier: T0
theorem equilateral_centroid_sq_alg {L : ℝ} :
    ((1 / 3 : ℝ) ^ 2) * (L ^ 2 + L ^ 2 + L ^ 2) = L ^ 2 / 3 := by
  ring

theorem jung_factor_le_inv_sqrt_two {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) ≤ 1 / Real.sqrt 2 := by
  calc Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ)))
      ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (jung_factor_sq_le_half hd)
    _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem jung_factor_dim3 :
    Real.sqrt ((((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ))) = 1 / Real.sqrt 3 := by
  rw [jung_factor_dim3_sq, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ### 2. Convex-Combination Quadratic Identity and Unconditional Jung's Theorem -/

section JungTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Convex-combination quadratic identity**: for any affine combination
$x = \sum_{i \in s} w_i p_i$ with $\sum_{i \in s} w_i = 1$ and any reference point $z \in E$,
$\sum_{i \in s} w_i \|x - p_i\|^2 = \sum_{i \in s} w_i \|p_i - z\|^2 - \|x - z\|^2$. -/
theorem convexComb_norm_sq_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    {x : E} (hw1 : ∑ i ∈ s, w i = 1) (hx : ∑ i ∈ s, w i • p i = x) (z : E) :
    ∑ i ∈ s, w i * ‖x - p i‖ ^ 2 =
      (∑ i ∈ s, w i * ‖p i - z‖ ^ 2) - ‖x - z‖ ^ 2 := by
  have hsum_zero : ∑ i ∈ s, w i • (p i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hinner_zero : ∑ i ∈ s, w i * ⟪p i - x, x - z⟫ = 0 := by
    have hrew : ∀ i ∈ s, w i * ⟪p i - x, x - z⟫ = ⟪w i • (p i - x), x - z⟫ :=
      fun i _ ↦ (real_inner_smul_left (p i - x) (x - z) (w i)).symm
    rw [Finset.sum_congr rfl hrew, ← sum_inner, hsum_zero, inner_zero_left]
  have hexpand : ∑ i ∈ s, w i * ‖p i - z‖ ^ 2 =
      (∑ i ∈ s, w i * ‖x - p i‖ ^ 2) + 2 * (∑ i ∈ s, w i * ⟪p i - x, x - z⟫) +
        (∑ i ∈ s, w i) * ‖x - z‖ ^ 2 := by
    calc ∑ i ∈ s, w i * ‖p i - z‖ ^ 2
        = ∑ i ∈ s, (w i * ‖x - p i‖ ^ 2 +
            2 * (w i * ⟪p i - x, x - z⟫) + w i * ‖x - z‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : p i - z = (p i - x) + (x - z) := by abel
          rw [hsub, norm_add_sq_real, norm_sub_rev (p i) x]
          ring
      _ = (∑ i ∈ s, w i * ‖x - p i‖ ^ 2) +
            2 * (∑ i ∈ s, w i * ⟪p i - x, x - z⟫) +
            (∑ i ∈ s, w i) * ‖x - z‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hinner_zero, hw1, mul_zero, add_zero, one_mul] at hexpand
  linarith

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner-product space, the convex hull of any compact set is
compact (proved via Carathéodory's theorem). -/
theorem isCompact_convexHull_of_isCompact {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set m : ℕ := Module.finrank ℝ E
  let Δ : Set (Fin (m + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let prodS : Set (Fin (m + 1) → E) := Set.pi Set.univ (fun _ : Fin (m + 1) ↦ S)
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin (m + 1) → ℝ | ∀ i, 0 ≤ w i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun i : Fin (m + 1) ↦
        isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin (m + 1) → ℝ | ∑ i, w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    exact ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hprodS_compact : IsCompact prodS := isCompact_univ_pi fun _ ↦ hS
  let F : (Fin (m + 1) → ℝ) × (Fin (m + 1) → E) → E := fun p ↦ ∑ i, p.1 i • p.2 i
  have hF_cont : Continuous F := by fun_prop
  have hconv_eq : convexHull ℝ S = F '' (Δ ×ˢ prodS) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hzS, hind, hwpos, hwsum, hwx⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hne_ι : Nonempty ι := by
        by_contra hempty
        have : IsEmpty ι := not_nonempty_iff.mp hempty
        have : (∑ i : ι, w i) = 0 := by simp
        linarith
      have hcard_le : Fintype.card ι ≤ m + 1 := by
        have hdim := hind.finrank_vectorSpan_add_one
        have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m :=
          Submodule.finrank_le _
        omega
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let w' : Fin (m + 1) → ℝ := fun j ↦
        if h : j.1 < Fintype.card ι then w (e.symm ⟨j.1, h⟩) else 0
      let f' : Fin (m + 1) → E := fun j ↦
        if h : j.1 < Fintype.card ι then z (e.symm ⟨j.1, h⟩) else x₀
      let Sidx : Finset (Fin (m + 1)) := Finset.univ.image (Fin.castLE hcard_le)
      have hmem_Sidx (j : Fin (m + 1)) : j ∈ Sidx ↔ j.1 < Fintype.card ι := by
        simp only [Sidx, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact k.2
        · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      have hw'_nonneg : ∀ j, 0 ≤ w' j := fun j ↦ by
        dsimp only [w']
        split_ifs with h
        · exact (hwpos _).le
        · exact le_rfl
      have hw'_sum : ∑ j : Fin (m + 1), w' j = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ Sidx)]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hcard_le hab)]
          have hcongr : ∀ k : Fin (Fintype.card ι),
              w' (Fin.castLE hcard_le k) = w (e.symm k) := fun k ↦ by
            simp only [w', Fin.val_castLE, dite_eq_left k.2]
          simp_rw [hcongr]
          rw [Equiv.sum_comp e.symm w]
          exact hwsum
        · intro j _ hj
          have hnot : ¬ j.1 < Fintype.card ι := mt (hmem_Sidx j).mpr hj
          simp [w', hnot]
      have hf'_mem : f' ∈ prodS := fun j _ ↦ by
        dsimp only [f']
        split_ifs with h
        · exact hzS ⟨e.symm ⟨j.1, h⟩, rfl⟩
        · exact hx₀
      have hF_eq : F (w', f') = x := by
        dsimp only [F]
        rw [← Finset.sum_subset (Finset.subset_univ Sidx)]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hcard_le hab)]
          have hcongr : ∀ k : Fin (Fintype.card ι),
              w' (Fin.castLE hcard_le k) • f' (Fin.castLE hcard_le k) =
                w (e.symm k) • z (e.symm k) := fun k ↦ by
            simp only [w', f', Fin.val_castLE, dite_eq_left k.2]
          simp_rw [hcongr]
          rw [Equiv.sum_comp e.symm (fun i ↦ w i • z i)]
          exact hwx
        · intro j _ hj
          have hnot : ¬ j.1 < Fintype.card ι := mt (hmem_Sidx j).mpr hj
          simp [w', hnot]
      exact ⟨(w', f'), ⟨⟨hw'_nonneg, hw'_sum⟩, hf'_mem⟩, hF_eq⟩
    · rintro _ ⟨⟨w, f⟩, ⟨⟨hw0, hw1⟩, hf⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw0 i) hw1
        (fun i _ ↦ subset_convexHull ℝ S (hf i (mem_univ i)))
  rw [hconv_eq]
  exact (hΔ_compact.prod hprodS_compact).image hF_cont

/-- **Unconditional Jung's Theorem**: in a finite-dimensional real inner-product space $E$ of
dimension $m = \operatorname{finrank}_{\mathbb{R}} E$, every nonempty compact subset $S \subset E$
with pairwise distances $\le D$ ($0 \le D$) is contained in a closed ball of radius
$r \le \sqrt{\frac{m}{2(m+1)}}\,D$ centered in $\mathrm{conv}(S)$. -/
theorem thm_Jung_enclosing_radius {S : Set E} (hSne : S.Nonempty) (hS : IsCompact S)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∃ z ∈ convexHull ℝ S, ∃ r : ℝ,
      0 ≤ r ∧
      r ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) /
        (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D ∧
      ∀ v ∈ S, dist v z ≤ r := by
  classical
  obtain ⟨x₀, hx₀⟩ := hSne
  let Φ : E → ℝ := fun z ↦ sSup ((fun v : E ↦ dist v z) '' S)
  have hΦ_attained (z : E) : ∃ v ∈ S, dist v z = Φ z := by
    have hcont : ContinuousOn (fun v : E ↦ dist v z) S :=
      (continuous_id'.dist continuous_const).continuousOn
    obtain ⟨v, hvS, hvmax⟩ := hS.exists_isMaxOn ⟨x₀, hx₀⟩ hcont
    refine ⟨v, hvS, le_antisymm ?_ ?_⟩
    · exact le_csSup ((hS.image_of_continuousOn hcont).bddAbove) ⟨v, hvS, rfl⟩
    · refine csSup_le ((Set.image_nonempty.mpr ⟨x₀, hx₀⟩)) ?_
      rintro _ ⟨w, hwS, rfl⟩
      exact hvmax hwS
  have hdist_le_Φ (z : E) {v : E} (hv : v ∈ S) : dist v z ≤ Φ z :=
    le_csSup ((hS.image_of_continuousOn
      (continuous_id'.dist continuous_const).continuousOn).bddAbove) ⟨v, hv, rfl⟩
  have hΦ_nonneg (z : E) : 0 ≤ Φ z := dist_nonneg.trans (hdist_le_Φ z hx₀)
  have hΦ_lip : LipschitzWith 1 Φ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    constructor
    · obtain ⟨v, hvS, hv⟩ := hΦ_attained z₁
      have hle : dist v z₂ ≤ Φ z₂ := hdist_le_Φ z₂ hvS
      have htri : dist v z₁ ≤ dist v z₂ + dist z₂ z₁ := dist_triangle v z₂ z₁
      rw [dist_comm z₂ z₁] at htri
      linarith
    · obtain ⟨v, hvS, hv⟩ := hΦ_attained z₂
      have hle : dist v z₁ ≤ Φ z₁ := hdist_le_Φ z₁ hvS
      have htri : dist v z₂ ≤ dist v z₁ + dist z₁ z₂ := dist_triangle v z₁ z₂
      linarith
  -- Minimize `Φ` on the compact ball `closedBall x₀ D`, yielding a global minimum on `E`.
  have hball_comp : IsCompact (Metric.closedBall x₀ D) := isCompact_closedBall x₀ D
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ D := Metric.mem_closedBall_self hD0
  obtain ⟨zstar, _, hzstar_min⟩ :=
    hball_comp.exists_isMinOn ⟨x₀, hx₀_ball⟩ hΦ_lip.continuous.continuousOn
  have hΦ_x₀ : Φ x₀ ≤ D := by
    obtain ⟨v, hvS, hv⟩ := hΦ_attained x₀
    rw [← hv]
    exact hD v hvS x₀ hx₀
  have hzstar_global : ∀ z : E, Φ zstar ≤ Φ z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall x₀ D
    · exact hzstar_min hz
    · have hgt : D < dist x₀ z := by
        rw [Metric.mem_closedBall, dist_comm] at hz
        exact lt_of_not_ge hz
      have hle1 : Φ zstar ≤ Φ x₀ := hzstar_min hx₀_ball
      have hle2 : dist x₀ z ≤ Φ z := hdist_le_Φ z hx₀
      linarith
  set r : ℝ := Φ zstar
  have hr0 : 0 ≤ r := hΦ_nonneg zstar
  -- Degenerate case `r = 0`: `S = {zstar}`.
  rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
  · have hzstar_eq : x₀ = zstar := dist_eq_zero.mp (le_antisymm (by
      have := hdist_le_Φ zstar hx₀; linarith) dist_nonneg)
    refine ⟨zstar, hzstar_eq ▸ subset_convexHull ℝ S hx₀, 0, le_rfl, by positivity, ?_⟩
    intro v hv
    have := hdist_le_Φ zstar hv
    linarith
  -- Active contact set `A = {v ∈ S | dist v zstar = r}`.
  let A : Set E := {v ∈ S | dist v zstar = r}
  have hA_sub : A ⊆ S := fun _ hv ↦ hv.1
  have hA_closed_in_S : IsClosed {v : E | dist v zstar = r} :=
    isClosed_eq (continuous_id'.dist continuous_const) continuous_const
  have hA_comp : IsCompact A := hS.inter_right hA_closed_in_S
  have hA_ne : A.Nonempty := by
    obtain ⟨v, hvS, hv⟩ := hΦ_attained zstar
    exact ⟨v, hvS, hv⟩
  -- Hahn–Banach separation proves `zstar ∈ convexHull ℝ A`.
  have hzstar_mem_convA : zstar ∈ convexHull ℝ A := by
    by_contra hnot
    have hconvA_comp : IsCompact (convexHull ℝ A) := isCompact_convexHull_of_isCompact hA_comp
    obtain ⟨f, u, hfz, hfu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ A) hconvA_comp.isClosed hnot
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hw_apply (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply.trans rfl
    have hgap : 0 < u - f zstar := sub_pos.mpr hfz
    have hw_ne : w ≠ 0 := by
      intro hw0
      obtain ⟨a, ha⟩ := hA_ne
      have hfa : u < f a := hfu a (subset_convexHull ℝ A ha)
      have h1 : f a = 0 := by rw [← hw_apply, hw0, inner_zero_left]
      have h2 : f zstar = 0 := by rw [← hw_apply, hw0, inner_zero_left]
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let U : Set E := {v : E | (u - f zstar) / 2 < ⟪w, v - zstar⟫}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const
        (continuous_const.inner (continuous_id'.sub continuous_const))
    have hA_sub_U : A ⊆ U := by
      intro v hv
      show (u - f zstar) / 2 < ⟪w, v - zstar⟫
      rw [inner_sub_right, hw_apply, hw_apply]
      have hfv : u < f v := hfu v (subset_convexHull ℝ A hv)
      linarith
    have hS'_comp : IsCompact (S \ U) := hS.diff hU_open
    have hex_r' : ∃ r' : ℝ, r' < r ∧ ∀ v ∈ S \ U, dist v zstar ≤ r' := by
      rcases (S \ U).eq_empty_or_nonempty with hemp | hne'
      · exact ⟨0, hr_pos, fun v hv ↦ by rw [hemp] at hv; exact hv.elim⟩
      · obtain ⟨v', hv', hv'max⟩ := hS'_comp.exists_isMaxOn hne'
          (continuous_id'.dist continuous_const).continuousOn
        have hv'_lt : dist v' zstar < r := by
          refine lt_of_le_of_ne (hdist_le_Φ zstar hv'.1) fun heq ↦ ?_
          exact hv'.2 (hA_sub_U ⟨hv'.1, heq⟩)
        exact ⟨dist v' zstar, hv'_lt, fun v hv ↦ hv'max hv⟩
    obtain ⟨r', hr'_lt, hr'_le⟩ := hex_r'
    let t : ℝ := min ((r - r') / (2 * ‖w‖)) ((u - f zstar) / (2 * ‖w‖ ^ 2))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le1 : t ≤ (r - r') / (2 * ‖w‖) := min_le_left _ _
    have ht_le2 : t ≤ (u - f zstar) / (2 * ‖w‖ ^ 2) := min_le_right _ _
    let z' : E := zstar + t • w
    have hstrict : ∀ v ∈ S, dist v z' < r := by
      intro v hv
      by_cases hvU : v ∈ U
      · have hinner : (u - f zstar) / 2 < ⟪w, v - zstar⟫ := hvU
        have hsq_lt : ‖v - z'‖ ^ 2 < r ^ 2 := by
          have hsub : v - z' = (v - zstar) - t • w := by dsimp only [z']; abel
          rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
            real_inner_smul_right, real_inner_comm w (v - zstar)]
          have hv_sq : ‖v - zstar‖ ^ 2 ≤ r ^ 2 := by
            have hle := hdist_le_Φ zstar hv
            rw [dist_eq_norm] at hle
            nlinarith [norm_nonneg (v - zstar)]
          have ht_mul : t * ‖w‖ ^ 2 ≤ (u - f zstar) / 2 := by
            have h1 : t * (2 * ‖w‖ ^ 2) ≤ u - f zstar :=
              (le_div_iff₀ (by positivity)).mp ht_le2
            linarith
          have hterm1 : t * (u - f zstar) < 2 * t * ⟪w, v - zstar⟫ := by nlinarith
          have hterm2 : (t * ‖w‖) ^ 2 ≤ t * ((u - f zstar) / 2) := by
            have hsqw : (t * ‖w‖) ^ 2 = t * (t * ‖w‖ ^ 2) := by ring
            rw [hsqw]
            exact mul_le_mul_of_nonneg_left ht_mul ht_pos.le
          nlinarith
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (v - z')]
      · have htri : dist v z' ≤ dist v zstar + dist zstar z' := dist_triangle v zstar z'
        have hzz' : dist zstar z' = t * ‖w‖ := by
          rw [dist_eq_norm]
          have hsub : zstar - z' = -(t • w) := by dsimp only [z']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have htw : t * ‖w‖ ≤ (r - r') / 2 := by
          have h1 : t * (2 * ‖w‖) ≤ r - r' := (le_div_iff₀ (by positivity)).mp ht_le1
          linarith
        have hv' : dist v zstar ≤ r' := hr'_le v ⟨hv, hvU⟩
        linarith
    obtain ⟨v₁, hv₁S, hv₁⟩ := hΦ_attained z'
    have hcontra : Φ z' < r := hv₁ ▸ hstrict v₁ hv₁S
    exact (not_le_of_gt hcontra) (hzstar_global z')
  -- Apply Carathéodory to `zstar ∈ convexHull ℝ A`.
  obtain ⟨ι, hfin, v, w, hvA, hind, hwpos, hwsum, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hzstar_mem_convA
  have hne_ι : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have : (∑ i : ι, w i) = 0 := by simp
    linarith
  have hk1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hkm : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
    have hdim := hind.finrank_vectorSpan_add_one
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    omega
  have hv_norm (i : ι) : ‖zstar - v i‖ = r := by
    have hmem : v i ∈ A := hvA ⟨i, rfl⟩
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hmem.2
  -- Double sum identity: `∑ j, ∑ i, w j * w i * ‖v i - v j‖ ^ 2 = 2 * r ^ 2`.
  have hrow_eq (j : ι) : ∑ i : ι, w i * ‖v i - v j‖ ^ 2 = 2 * r ^ 2 := by
    have hid := convexComb_norm_sq_identity Finset.univ w v hwsum hwz (v j)
    have hlhs : ∑ i : ι, w i * ‖zstar - v i‖ ^ 2 = r ^ 2 := by
      simp_rw [hv_norm, ← Finset.sum_mul, hwsum, one_mul]
    rw [hlhs, hv_norm j] at hid
    linarith
  have hdouble_eq : ∑ j : ι, ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2 = 2 * r ^ 2 := by
    have hrew : ∀ j : ι, ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2 =
        w j * ∑ i : ι, w i * ‖v i - v j‖ ^ 2 := fun j ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrew, hrow_eq, ← Finset.sum_mul, hwsum, one_mul]
  have hdouble_le : ∑ j : ι, ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2 ≤
      D ^ 2 * (1 - ∑ j : ι, w j ^ 2) := by
    have hterm : ∀ j : ι, ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2 ≤
        D ^ 2 * (w j - w j ^ 2) := fun j ↦ by
      have hpoint : ∀ i : ι, w j * w i * ‖v i - v j‖ ^ 2 ≤
          if i = j then 0 else w j * w i * D ^ 2 := fun i ↦ by
        split_ifs with hij
        · subst hij; simp
        · have hle : ‖v i - v j‖ ≤ D := by
            rw [← dist_eq_norm]
            exact hD (v i) (hA_sub (hvA ⟨i, rfl⟩)) (v j) (hA_sub (hvA ⟨j, rfl⟩))
          have hsq : ‖v i - v j‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (v i - v j)]
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hwpos j).le (hwpos i).le)
      calc ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2
          ≤ ∑ i : ι, (if i = j then 0 else w j * w i * D ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = (∑ i : ι, w j * w i * D ^ 2) - w j * w j * D ^ 2 := by
            have hadd : (∑ i : ι, (if i = j then 0 else w j * w i * D ^ 2)) +
                (∑ i : ι, (if i = j then w j * w i * D ^ 2 else 0)) =
                ∑ i : ι, w j * w i * D ^ 2 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
            have hdiag : (∑ i : ι, (if i = j then w j * w i * D ^ 2 else 0)) =
                w j * w j * D ^ 2 := by
              simp
            linarith
        _ = D ^ 2 * (w j - w j ^ 2) := by
            have hfac : ∑ i : ι, w j * w i * D ^ 2 = w j * (∑ i : ι, w i) * D ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [hfac, hwsum]
            ring
    calc ∑ j : ι, ∑ i : ι, w j * w i * ‖v i - v j‖ ^ 2
        ≤ ∑ j : ι, D ^ 2 * (w j - w j ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = D ^ 2 * (1 - ∑ j : ι, w j ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hwsum]
  -- Apply Chebyshev / Cauchy–Schwarz `1 / |ι| ≤ ∑ w_j^2`.
  have hcs : (1 : ℝ) / (Fintype.card ι : ℝ) ≤ ∑ j : ι, w j ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := w)
    rw [hwsum, one_pow, Finset.card_univ] at hsq
    have hkpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hk1
    exact (div_le_iff₀ hkpos).mpr (by linarith)
  have hr_sq_le : r ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D ^ 2 :=
    jung_sq_bound_of_card_le hk1 hkm hcs (by linarith)
  have hr_le : r ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
      _ ≤ Real.sqrt (((Module.finrank ℝ E : ℝ) /
            (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D ^ 2) := Real.sqrt_le_sqrt hr_sq_le
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) /
            (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hD0]
  exact ⟨zstar, convexHull_mono hA_sub hzstar_mem_convA, r, hr0, hr_le,
    fun v hv ↦ hdist_le_Φ zstar hv⟩

/-- Finite-set specialization of Jung's theorem (`thm_Jung_enclosing_radius`). -/
theorem thm_Jung_enclosing_radius_finset {s : Finset E} (hs : s.Nonempty)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ z ∈ convexHull ℝ (s : Set E), ∃ r : ℝ,
      0 ≤ r ∧
      r ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) /
        (2 * ((Module.finrank ℝ E : ℝ) + 1))) * D ∧
      ∀ v ∈ s, dist v z ≤ r := by
  obtain ⟨z, hz, r, hr0, hr_le, hball⟩ :=
    thm_Jung_enclosing_radius (Finset.coe_nonempty.mpr hs) s.finite_toSet.isCompact hD0
      (fun x hx y hy ↦ hD x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy))
  exact ⟨z, hz, r, hr0, hr_le, fun v hv ↦ hball v (Finset.mem_coe.mpr hv)⟩

/-- Diameter-form specialization of Jung's theorem (`thm_Jung_enclosing_radius`). -/
theorem thm_Jung_enclosing_radius_diam {S : Set E} (hSne : S.Nonempty) (hS : IsCompact S) :
    ∃ z ∈ convexHull ℝ S, ∃ r : ℝ,
      0 ≤ r ∧
      r ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
        Metric.diam S ∧
      ∀ v ∈ S, dist v z ≤ r :=
  thm_Jung_enclosing_radius hSne hS Metric.diam_nonneg
    (fun _ hx _ hy ↦ Metric.dist_le_diam_of_mem hS.isBounded hx hy)

end JungTheorem

/-! ### 3. Intrinsic Boundary Voronoi Discretization (`boundaryVoronoiDiscretization`) -/

section BoundaryVoronoi

variable {d : ℕ} (P : ConvexPolytope d)

/-- Injective enumeration of the vertices $V(P)$ as centers in `BoundaryPoint P` (`1 ≤ d`). -/
def vertexBoundaryEmbedding (hd : 1 ≤ d) :
    Fin (Fintype.card P.Vertex) ↪ BoundaryPoint P where
  toFun i := vertexBoundaryPoint P hd ((Fintype.equivFin P.Vertex).symm i)
  inj' := (vertexBoundaryPoint_injective P hd).comp (Fintype.equivFin P.Vertex).symm.injective

/-- Intrinsic boundary distance from `x ∈ ∂P` to the nearest vertex in $V(P)$. -/
def nearestVertexDist (hd : 1 ≤ d) (x : BoundaryPoint P) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun v : P.Vertex ↦ dist (vertexBoundaryPoint P hd v) x)

theorem nearestVertexDist_nonneg (hd : 1 ≤ d) (x : BoundaryPoint P) :
    0 ≤ nearestVertexDist P hd x := by
  unfold nearestVertexDist
  rw [Finset.le_inf'_iff]
  intro v _
  exact dist_nonneg

theorem nearestVertexDist_le_vertex (hd : 1 ≤ d) (x : BoundaryPoint P) (v : P.Vertex) :
    nearestVertexDist P hd x ≤ dist (vertexBoundaryPoint P hd v) x :=
  Finset.inf'_le (f := fun w : P.Vertex ↦ dist (vertexBoundaryPoint P hd w) x) (Finset.mem_univ v)

theorem exists_vertex_dist_eq_nearestVertexDist (hd : 1 ≤ d) (x : BoundaryPoint P) :
    ∃ v : P.Vertex, dist (vertexBoundaryPoint P hd v) x = nearestVertexDist P hd x := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun w : P.Vertex ↦ dist (vertexBoundaryPoint P hd w) x)
  exact ⟨v, hv.symm⟩

theorem continuous_nearestVertexDist (hd : 1 ≤ d) :
    Continuous (nearestVertexDist P hd) := by
  have hlip : LipschitzWith 1 (nearestVertexDist P hd) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    constructor
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestVertexDist P hd y
      have h1 := nearestVertexDist_le_vertex P hd x v
      have h2 := dist_triangle (vertexBoundaryPoint P hd v) y x
      rw [dist_comm y x] at h2
      linarith
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestVertexDist P hd x
      have h1 := nearestVertexDist_le_vertex P hd y v
      have h2 := dist_triangle (vertexBoundaryPoint P hd v) x y
      linarith
  exact hlip.continuous

theorem dist_eq_nearestVertexDist_of_mem_voronoiCell (hd : 1 ≤ d)
    {i : Fin (Fintype.card P.Vertex)} {x : BoundaryPoint P}
    (hx : x ∈ voronoiCell (vertexBoundaryEmbedding P hd) i) :
    dist (vertexBoundaryEmbedding P hd i) x = nearestVertexDist P hd x := by
  apply le_antisymm
  · unfold nearestVertexDist
    rw [Finset.le_inf'_iff]
    intro v _
    have hle := hx.1 (Fintype.equivFin P.Vertex v)
    rw [dist_comm x, dist_comm x] at hle
    simpa [vertexBoundaryEmbedding] using hle
  · exact nearestVertexDist_le_vertex P hd x ((Fintype.equivFin P.Vertex).symm i)

/-- Boundary Voronoi covering radius
$R_{\partial P}(P) := \sup_{x \in \partial P} \min_{v \in V(P)} d_{\partial P}(v, x)$. -/
def boundaryVoronoiRadius (hd : 1 ≤ d) : ℝ :=
  sSup (Set.range (nearestVertexDist P hd))

theorem nearestVertexDist_le_boundaryVoronoiRadius (hd : 1 ≤ d) (x : BoundaryPoint P) :
    nearestVertexDist P hd x ≤ boundaryVoronoiRadius P hd := by
  have hbdd : BddAbove (Set.range (nearestVertexDist P hd)) :=
    (isCompact_range (continuous_nearestVertexDist P hd)).bddAbove
  exact le_csSup hbdd ⟨x, rfl⟩

theorem boundaryVoronoiRadius_nonneg (hd : 1 ≤ d) :
    0 ≤ boundaryVoronoiRadius P hd := by
  obtain ⟨x⟩ := BoundaryPoint.nonempty P hd
  exact (nearestVertexDist_nonneg P hd x).trans
    (nearestVertexDist_le_boundaryVoronoiRadius P hd x)

theorem dist_le_boundaryVoronoiRadius (hd : 1 ≤ d)
    (i : Fin (Fintype.card P.Vertex)) (x : BoundaryPoint P)
    (hx : x ∈ voronoiCell (vertexBoundaryEmbedding P hd) i) :
    dist (vertexBoundaryEmbedding P hd i) x ≤ boundaryVoronoiRadius P hd := by
  rw [dist_eq_nearestVertexDist_of_mem_voronoiCell P hd hx]
  exact nearestVertexDist_le_boundaryVoronoiRadius P hd x

theorem boundaryVoronoiRadius_le_of_forall (hd : 1 ≤ d) {R : ℝ}
    (hR : ∀ x : BoundaryPoint P, ∃ v : P.Vertex, dist (vertexBoundaryPoint P hd v) x ≤ R) :
    boundaryVoronoiRadius P hd ≤ R := by
  obtain ⟨x₀⟩ := BoundaryPoint.nonempty P hd
  refine csSup_le ⟨nearestVertexDist P hd x₀, ⟨x₀, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, hv⟩ := hR x
  exact (nearestVertexDist_le_vertex P hd x v).trans hv

/-- Every full-dimensional polytope `P : ConvexPolytope d` (`2 ≤ d`) has strictly positive
boundary Voronoi covering radius $R_{\partial P}(P) > 0$ (witnessed by the midpoint of any
$1$-skeleton edge). -/
theorem boundaryVoronoiRadius_pos (hd : 2 ≤ d) :
    0 < boundaryVoronoiRadius P (by omega) := by
  obtain ⟨⟨u, v⟩, huv⟩ := polytopeDirectedEdges_nonempty P (by omega)
  have hadj : P.oneSkeleton.Adj u v := (mem_polytopeDirectedEdges_iff P (u, v)).mp huv
  have hne : u.1 ≠ v.1 := fun h ↦ hadj.1 (Subtype.ext h)
  let mid : Euc d := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hmid_seg : mid ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_front : mid ∈ frontier P.carrier := P.edge_subset_frontier hd hadj hmid_seg
  let x_mid : BoundaryPoint P := ⟨mid, hmid_front⟩
  have hnot_vert : ∀ w : P.Vertex, vertexBoundaryPoint P (by omega) w ≠ x_mid := by
    intro w heq
    have hw_eq : w.1 = mid := congrArg BoundaryPoint.val heq
    have hmem : mid ∈ P.vertices ∩ segment ℝ u.1 v.1 := ⟨hw_eq ▸ w.2, hmid_seg⟩
    rw [P.vertices_inter_edge hadj] at hmem
    rcases hmem with hmu | hmv
    · apply hne
      have hsub : (1 / 2 : ℝ) • (v.1 - u.1) = 0 := by
        calc (1 / 2 : ℝ) • (v.1 - u.1) = mid - u.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmu, sub_self]
      have hv0 : v.1 - u.1 = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hv0).symm
    · apply hne
      have hsub : (1 / 2 : ℝ) • (u.1 - v.1) = 0 := by
        calc (1 / 2 : ℝ) • (u.1 - v.1) = mid - v.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmv, sub_self]
      have hv0 : u.1 - v.1 = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact sub_eq_zero.mp hv0
  have hpos_mid : 0 < nearestVertexDist P (by omega) x_mid := by
    obtain ⟨w, hw⟩ := exists_vertex_dist_eq_nearestVertexDist P (by omega) x_mid
    rw [← hw]
    exact dist_pos.mpr (hnot_vert w)
  exact hpos_mid.trans_le (nearestVertexDist_le_boundaryVoronoiRadius P (by omega) x_mid)

/-- Equivalence of `boundaryVoronoiRadius` with the supremum of Voronoi cell radii over all
tie-broken Voronoi cells. -/
theorem boundaryVoronoiRadius_eq_sSup_cells (hd : 1 ≤ d) :
    boundaryVoronoiRadius P hd =
      sSup {r : ℝ | ∃ (i : Fin (Fintype.card P.Vertex)) (x : BoundaryPoint P),
        x ∈ voronoiCell (vertexBoundaryEmbedding P hd) i ∧
        r = dist (vertexBoundaryEmbedding P hd i) x} := by
  unfold boundaryVoronoiRadius
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    have hxU : x ∈ ⋃ i : Fin (Fintype.card P.Vertex),
        voronoiCell (vertexBoundaryEmbedding P hd) i := by
      rw [iUnion_voronoiCell Fintype.card_pos]; exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    exact ⟨i, x, hi, (dist_eq_nearestVertexDist_of_mem_voronoiCell P hd hi).symm⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨x, (dist_eq_nearestVertexDist_of_mem_voronoiCell P hd hx).symm⟩

theorem isProbabilityMeasure_boundaryPolytopeMMS (hd : 2 ≤ d) :
    IsProbabilityMeasure (BoundaryPolytopeMMS P).reference := by
  rw [reference_boundaryPolytopeMMS]
  exact isProbabilityMeasure_boundaryMeasure P hd

theorem isOpenPosMeasure_boundaryPolytopeMMS (hd : 2 ≤ d) :
    (BoundaryPolytopeMMS P).reference.IsOpenPosMeasure := by
  rw [reference_boundaryPolytopeMMS]
  exact isOpenPosMeasure_boundaryMeasure P hd

/-- Canonical tie-broken Borel boundary Voronoi discretization of `BoundaryPolytopeMMS P`
centered at the vertices $V(P)$. -/
def boundaryVoronoiDiscretization (hd : 1 ≤ d) :
    VoronoiDiscretization (BoundaryPolytopeMMS P) where
  k := Fintype.card P.Vertex
  hk := Fintype.card_pos
  pts := vertexBoundaryEmbedding P hd
  radius := boundaryVoronoiRadius P hd
  radius_nonneg := boundaryVoronoiRadius_nonneg P hd
  dist_le_radius := dist_le_boundaryVoronoiRadius P hd

/-- Discrete boundary-vertex metric-measure space $(V(P), d_{\partial P}, m_V)$ produced by
`boundaryVoronoiDiscretization P hd`. -/
def boundaryVertexMMS (hd : 1 ≤ d) :
    TauCeti.MetricMeasureSpace (boundaryVoronoiDiscretization P hd).NetCarrier :=
  (boundaryVoronoiDiscretization P hd).discreteMMS

/-- Canonical bijection between `P.Vertex` and `(boundaryVoronoiDiscretization P hd).NetCarrier`.
-/
def vertexEquivBoundaryNetCarrier (hd : 1 ≤ d) :
    P.Vertex ≃ (boundaryVoronoiDiscretization P hd).NetCarrier :=
  (Fintype.equivFin P.Vertex).trans (boundaryVoronoiDiscretization P hd).netEquiv

/-- Unconditional full support of `boundaryVertexMMS P hd` (`2 ≤ d`):
$\operatorname{supp} m_V = V(P)$. -/
theorem support_boundaryVertexMMS_eq_univ (hd : 2 ≤ d) :
    (boundaryVertexMMS P (by omega)).support = Set.univ := by
  have : (BoundaryPolytopeMMS P).reference.IsOpenPosMeasure :=
    isOpenPosMeasure_boundaryPolytopeMMS P hd
  exact (boundaryVoronoiDiscretization P (by omega)).support_discreteMMS_eq_univ

/-- Every vertex has strictly positive discrete Voronoi mass $m_V(\{v\}) > 0$ (`2 ≤ d`). -/
theorem boundaryVertexMMS_singleton_pos (hd : 2 ≤ d)
    (y : (boundaryVoronoiDiscretization P (by omega)).NetCarrier) :
    0 < (boundaryVertexMMS P (by omega)).reference {y} := by
  have : (BoundaryPolytopeMMS P).reference.IsOpenPosMeasure :=
    isOpenPosMeasure_boundaryPolytopeMMS P hd
  let D := boundaryVoronoiDiscretization P (by omega)
  obtain ⟨i, rfl⟩ : ∃ i : Fin D.k, D.netPoint i = y := by
    rcases y with ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  change 0 < D.discreteMMS.reference {D.netPoint i}
  rw [VoronoiDiscretization.discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite,
    VoronoiDiscretization.discreteMeasure,
    VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : D.cellMass i = (D.cellMass i • Measure.dirac (D.netPoint i)) {D.netPoint i} := by
    simp [Measure.dirac_apply' (D.netPoint i) (measurableSet_singleton _)]
  have hle : D.cellMass i ≤
      ∑ j : Fin D.k, (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i} := by
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin D.k ↦ (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i})
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  exact lt_of_lt_of_le (D.cellMass_pos i) hle

/-- The discrete Voronoi vertex measure $m_V$ is a probability measure (`2 ≤ d`). -/
theorem isProbabilityMeasure_boundaryVertexMMS (hd : 2 ≤ d) :
    IsProbabilityMeasure (boundaryVertexMMS P (by omega)).reference := by
  have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference :=
    isProbabilityMeasure_boundaryPolytopeMMS P hd
  let D := boundaryVoronoiDiscretization P (by omega)
  refine ⟨?_⟩
  change D.discreteMMS.reference Set.univ = 1
  rw [VoronoiDiscretization.discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite,
    VoronoiDiscretization.discreteMeasure,
    VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, VoronoiDiscretization.cellMass]
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ D.pairwise_disjoint_cell hij)
    (fun i _ ↦ D.measurableSet_cell i)]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), D.cell i) = Set.univ := by
    simpa using D.iUnion_cell
  rw [hunion, measure_univ]

/-- Sharp Sturm $\mathbb{D}$-distance bound between the discrete boundary-vertex space and the
continuum boundary space: $\mathbb{D}((V, d_{\partial P}, m_V), (\partial P, d_{\partial P},
\mu)) \le R_{\partial P}(P)$. -/
theorem sturmDist_boundaryVertexMMS_le (hd : 2 ≤ d) :
    (TauCeti.sturmEDist 2 (boundaryVertexMMS P (by omega)).reference
      (BoundaryPolytopeMMS P).reference).toReal ≤
      boundaryVoronoiRadius P (by omega) := by
  have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference :=
    isProbabilityMeasure_boundaryPolytopeMMS P hd
  rw [boundaryVertexMMS, VoronoiDiscretization.discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  exact sturmDist_standardDiscretization_le (boundaryVoronoiDiscretization P (by omega))

end BoundaryVoronoi

/-! ### 4. Simplicial Polytopes, `facetEnclosingRadius`, and Lemma 3.1 -/

section SimplicialAndLemma31

variable {d : ℕ} (P : ConvexPolytope d)

/-- A convex $d$-polytope `P` is simplicial if every facet `F : P.Facet` is a $(d - 1)$-simplex:
$|V(F)| = d$ and every pair of distinct vertices of `F` is adjacent in `P.oneSkeleton`. -/
def IsSimplicialPolytope : Prop :=
  ∀ F : P.Facet, F.vertices.card = d ∧
    ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v → P.oneSkeleton.Adj u v

theorem IsSimplicialPolytope.facet_card_eq {P : ConvexPolytope d}
    (hS : IsSimplicialPolytope P) (F : P.Facet) :
    F.vertices.card = d :=
  (hS F).1

theorem IsSimplicialPolytope.adj_of_mem_facet {P : ConvexPolytope d}
    (hS : IsSimplicialPolytope P) {F : P.Facet} {u v : P.Vertex}
    (hu : u ∈ F.vertices) (hv : v ∈ F.vertices) (hne : u ≠ v) :
    P.oneSkeleton.Adj u v :=
  (hS F).2 u hu v hv hne

/-- Smallest enclosing ball radius $r_{\mathrm{enc}}(F)$ of the vertices $V(F)$ of a facet `F`
centered in $\mathrm{aff}(F)$. -/
def facetEnclosingRadius (F : P.Facet) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    ∃ z ∈ affineSpan ℝ F.carrier, ∀ v ∈ F.vertices, ‖v.1 - z‖ ≤ r}

theorem facetEnclosingRadius_set_nonempty (F : P.Facet) :
    {r : ℝ | 0 ≤ r ∧
      ∃ z ∈ affineSpan ℝ F.carrier, ∀ v ∈ F.vertices, ‖v.1 - z‖ ≤ r}.Nonempty := by
  obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
  let R : ℝ := F.vertices.sup' F.vertices_nonempty (fun v ↦ ‖v.1 - v₀.1‖)
  refine ⟨R, ?_, v₀.1, subset_affineSpan ℝ F.carrier ((F.mem_vertices_iff v₀).mp hv₀),
    fun v hv ↦ Finset.le_sup' (f := fun w : P.Vertex ↦ ‖w.1 - v₀.1‖) hv⟩
  exact (norm_nonneg (v₀.1 - v₀.1)).trans
    (Finset.le_sup' (f := fun w : P.Vertex ↦ ‖w.1 - v₀.1‖) hv₀)

theorem facetEnclosingRadius_nonneg (F : P.Facet) :
    0 ≤ facetEnclosingRadius P F :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

theorem facetEnclosingRadius_le_of_ball (F : P.Facet) {z : Euc d}
    (hz : z ∈ affineSpan ℝ F.carrier) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ v ∈ F.vertices, ‖v.1 - z‖ ≤ r) :
    facetEnclosingRadius P F ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, z, hz, hball⟩

/-- **Facet Jung Bound**: if all vertex pairs in a facet `F` have Euclidean distance $\le D$
($0 \le D$), then $r_{\mathrm{enc}}(F) \le \sqrt{\frac{d-1}{2d}}\,D$ (`2 ≤ d`). -/
theorem facetEnclosingRadius_le_jung (hd : 2 ≤ d) (F : P.Facet) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, ‖u.1 - v.1‖ ≤ D) :
    facetEnclosingRadius P F ≤ Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * D := by
  classical
  obtain ⟨p₀, hp₀⟩ := F.nonempty
  let A : AffineSubspace ℝ (Euc d) := affineSpan ℝ F.carrier
  let V : Submodule ℝ (Euc d) := A.direction
  have hV_finrank : Module.finrank ℝ V = d - 1 := by
    have hdir : V = vectorSpan ℝ F.carrier := direction_affineSpan ℝ F.carrier
    rw [hdir]
    have := F.finrank_add_one
    omega
  let toV : {v : P.Vertex // v ∈ F.vertices} → V := fun v ↦
    ⟨v.1.1 - p₀, by
      show v.1.1 - p₀ ∈ (affineSpan ℝ F.carrier).direction
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ ((F.mem_vertices_iff v.1).mp v.2) hp₀⟩
  let SV : Set V := Set.range toV
  have hSV_ne : SV.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
    exact ⟨toV ⟨v₀, hv₀⟩, ⟨⟨v₀, hv₀⟩, rfl⟩⟩
  have hSV_comp : IsCompact SV := (Set.finite_range toV).isCompact
  have hSV_diam : ∀ x ∈ SV, ∀ y ∈ SV, dist x y ≤ D := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : (toV u : Euc d) - (toV v : Euc d) = u.1.1 - v.1.1 := by
      change (u.1.1 - p₀) - (v.1.1 - p₀) = u.1.1 - v.1.1
      abel
    rw [hsub]
    exact hD u.1 u.2 v.1 v.2
  obtain ⟨zV, _, r, hr0, hr_le, hball_V⟩ :=
    thm_Jung_enclosing_radius hSV_ne hSV_comp hD0 hSV_diam
  let z : Euc d := (zV : Euc d) + p₀
  have hz_mem : z ∈ affineSpan ℝ F.carrier := by
    have hp₀_A : p₀ ∈ A := subset_affineSpan ℝ F.carrier hp₀
    simpa [z, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction zV.2 hp₀_A
  have hball_F : ∀ v ∈ F.vertices, ‖v.1 - z‖ ≤ r := by
    intro v hv
    have h1 := hball_V (toV ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    have hsub : (toV ⟨v, hv⟩ : Euc d) - (zV : Euc d) = v.1 - z := by
      change (v.1 - p₀) - (zV : Euc d) = v.1 - ((zV : Euc d) + p₀)
      abel
    rwa [hsub] at h1
  have hcast1 : (Module.finrank ℝ V : ℝ) = (d : ℝ) - 1 := by
    rw [hV_finrank, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hle_r : facetEnclosingRadius P F ≤ r :=
    facetEnclosingRadius_le_of_ball P F hz_mem hr0 hball_F
  calc facetEnclosingRadius P F
      ≤ r := hle_r
    _ ≤ Real.sqrt ((Module.finrank ℝ V : ℝ) /
          (2 * ((Module.finrank ℝ V : ℝ) + 1))) * D := hr_le
    _ = Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * D := by rw [hcast1, sub_add_cancel]

/-- Every point `x ∈ F` of a facet enclosed by `closedBall z r` has a facet vertex `v ∈ V(F)`
within intrinsic boundary distance `≤ r` (via `convexComb_norm_sq_identity`). -/
theorem exists_facet_vertex_dist_le (hd : 2 ≤ d) (F : P.Facet) {z : Euc d} {r : ℝ}
    (hr : 0 ≤ r) (hball : ∀ v ∈ F.vertices, ‖v.1 - z‖ ≤ r)
    {x : BoundaryPoint P} (hx : x.val ∈ F.carrier) :
    ∃ v ∈ F.vertices, dist (vertexBoundaryPoint P (by omega) v) x ≤ r := by
  have hx_conv : x.val ∈ convexHull ℝ
      ((Subtype.val : P.Vertex → Euc d) '' (F.vertices : Set P.Vertex)) := by
    rwa [← F.carrier_eq_convexHull_vertices]
  rw [convexHull_eq] at hx_conv
  obtain ⟨ι, t, w, p, hw₀, hw₁, hp, hx_cm⟩ := hx_conv
  have hsum_eq : ∑ i ∈ t, w i • p i = x.val := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
  have hid := convexComb_norm_sq_identity t w p hw₁ hsum_eq z
  have hrhs_le : ∑ i ∈ t, w i * ‖p i - z‖ ^ 2 ≤ r ^ 2 := by
    calc ∑ i ∈ t, w i * ‖p i - z‖ ^ 2
        ≤ ∑ i ∈ t, w i * r ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨v, hvF, hvp⟩ := hp i hi
          have hv_le : ‖p i - z‖ ≤ r := hvp ▸ hball v (Finset.mem_coe.mp hvF)
          have hsq : ‖p i - z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (p i - z)]
          exact mul_le_mul_of_nonneg_left hsq (hw₀ i hi)
      _ = r ^ 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hcomb_le : ∑ i ∈ t, w i * ‖x.val - p i‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_nonneg ‖x.val - z‖]
  have hex_i : ∃ i ∈ t, ‖x.val - p i‖ ^ 2 ≤ r ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hex_pos : ∃ i₀ ∈ t, 0 < w i₀ := by
      by_contra hzero
      push Not at hzero
      have hsum0 : ∑ i ∈ t, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hzero i hi) (hw₀ i hi)
      linarith
    obtain ⟨i₀, hi₀t, hi₀pos⟩ := hex_pos
    have hlt : ∑ i ∈ t, w i * r ^ 2 < ∑ i ∈ t, w i * ‖x.val - p i‖ ^ 2 :=
      Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hnot i hi).le (hw₀ i hi))
        ⟨i₀, hi₀t, mul_lt_mul_of_pos_left (hnot i₀ hi₀t) hi₀pos⟩
    rw [← Finset.sum_mul, hw₁, one_mul] at hlt
    linarith
  obtain ⟨i, hit, hi_sq⟩ := hex_i
  obtain ⟨v, hvF, hvp⟩ := hp i hit
  have hv_mem : v ∈ F.vertices := Finset.mem_coe.mp hvF
  have hnorm_le : ‖v.1 - x.val‖ ≤ r := by
    rw [norm_sub_rev, hvp]
    nlinarith [norm_nonneg (x.val - p i)]
  refine ⟨v, hv_mem, ?_⟩
  rw [facet_segment_boundaryDist_eq_norm P hd F ((F.mem_vertices_iff v).mp hv_mem) hx]
  exact hnorm_le

theorem exists_facet_vertex_dist_le_enclosingRadius (hd : 2 ≤ d) (F : P.Facet)
    {x : BoundaryPoint P} (hx : x.val ∈ F.carrier) :
    ∃ v ∈ F.vertices,
      dist (vertexBoundaryPoint P (by omega) v) x ≤ facetEnclosingRadius P F := by
  let mF : ℝ := F.vertices.inf' F.vertices_nonempty
    (fun v : P.Vertex ↦ dist (vertexBoundaryPoint P (by omega) v) x)
  obtain ⟨v, hvF, hvm⟩ := Finset.exists_mem_eq_inf' F.vertices_nonempty
    (fun w : P.Vertex ↦ dist (vertexBoundaryPoint P (by omega) w) x)
  refine ⟨v, hvF, ?_⟩
  change mF = dist (vertexBoundaryPoint P (by omega) v) x at hvm
  rw [← hvm]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, ⟨hr0, z, _, hball⟩, hr_lt⟩ :=
    Real.lt_sInf_add_pos (facetEnclosingRadius_set_nonempty P F) hε
  change r < facetEnclosingRadius P F + ε at hr_lt
  obtain ⟨w, hwF, hwx⟩ := exists_facet_vertex_dist_le P hd F hr0 hball hx
  have hm_le : mF ≤ dist (vertexBoundaryPoint P (by omega) w) x :=
    Finset.inf'_le (f := fun u : P.Vertex ↦ dist (vertexBoundaryPoint P (by omega) u) x) hwF
  linarith

/-- **Lemma 3.1 (General Facet Enclosing Radius Bound)**: for every full-dimensional polytope
`P : ConvexPolytope d` (`2 ≤ d`),
$R_{\partial P}(P) \le \max_{F \in \mathcal{F}(P)} r_{\mathrm{enc}}(F)$. -/
theorem lem_jung_voronoi_radius (hd : 2 ≤ d) :
    boundaryVoronoiRadius P (by omega) ≤
      P.facets.sup' (P.facets_nonempty (by omega)) (facetEnclosingRadius P) := by
  refine boundaryVoronoiRadius_le_of_forall P (by omega) fun x ↦ ?_
  have hxU : x ∈ ⋃ F ∈ P.facets, facetSet P F := by
    rw [biUnion_facetSet_eq_univ P]; exact mem_univ x
  obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.mp hxU
  obtain ⟨v, _, hvx⟩ := exists_facet_vertex_dist_le_enclosingRadius P hd F hxF
  exact ⟨v, hvx.trans (Finset.le_sup' (f := facetEnclosingRadius P) hF)⟩

/-- **Lemma 3.1 (Simplicial Jung Specialization)**: if `P : ConvexPolytope d` (`2 ≤ d`) is
simplicial, then
$R_{\partial P}(P) \le \sqrt{\frac{d - 1}{2 d}}\,L_T \le \frac{L_T}{\sqrt{2}}$. -/
theorem lem_jung_voronoi_radius_simplicial (hd : 2 ≤ d) (hS : IsSimplicialPolytope P) :
    boundaryVoronoiRadius P (by omega) ≤
        Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P ∧
      Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P ≤
        maxEdgeLength P / Real.sqrt 2 := by
  have hL_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P (by omega)
  have hbound : boundaryVoronoiRadius P (by omega) ≤
      Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P := by
    refine (lem_jung_voronoi_radius P hd).trans ?_
    refine Finset.sup'_le _ _ fun F _ ↦ ?_
    refine facetEnclosingRadius_le_jung P hd F hL_pos.le fun u hu v hv ↦ ?_
    by_cases huv : u = v
    · subst huv; simpa using hL_pos.le
    · exact edge_le_maxEdgeLength P (hS.adj_of_mem_facet hu hv huv)
  refine ⟨hbound, ?_⟩
  calc Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P
      ≤ (1 / Real.sqrt 2) * maxEdgeLength P :=
        mul_le_mul_of_nonneg_right (jung_factor_le_inv_sqrt_two (by omega)) hL_pos.le
    _ = maxEdgeLength P / Real.sqrt 2 := by ring

/-- **Lemma 3.1 ($d = 3$ Specialization)**: for every simplicial $3$-polytope `P`,
$R_{\partial P}(P) \le L_T / \sqrt{3}$. -/
theorem lem_jung_voronoi_radius_dim3 (P : ConvexPolytope 3) (hS : IsSimplicialPolytope P) :
    boundaryVoronoiRadius P (by omega) ≤ maxEdgeLength P / Real.sqrt 3 := by
  have h1 := (lem_jung_voronoi_radius_simplicial P (by omega) hS).1
  rw [jung_factor_dim3] at h1
  linarith [show (1 / Real.sqrt 3) * maxEdgeLength P = maxEdgeLength P / Real.sqrt 3 by ring]

end SimplicialAndLemma31

/-! ### 5. Sharpness of Lemma 3.1 on an Equilateral Triangle -/

section EquilateralSharpness

/-- Distance from the centroid of an equilateral triangle of side length `L ≥ 0` to any of its
three vertices equals `L / √3`. -/
theorem equilateralTriangle_centroid_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₀ v₁ v₂ : E} {L : ℝ} (hL : 0 ≤ L)
    (h01 : ‖v₀ - v₁‖ = L) (h12 : ‖v₁ - v₂‖ = L) (h20 : ‖v₂ - v₀‖ = L) :
    let c : E := (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂
    ‖c - v₀‖ = L / Real.sqrt 3 ∧
      ‖c - v₁‖ = L / Real.sqrt 3 ∧
      ‖c - v₂‖ = L / Real.sqrt 3 := by
  have hdist_one : ∀ (a b d' : E), ‖a - b‖ = L → ‖b - d'‖ = L → ‖d' - a‖ = L →
      ‖((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d') - a‖ =
        L / Real.sqrt 3 := by
    intro a b d' hab hbd hda
    have hdiff : ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d') - a =
        (1 / 3 : ℝ) • ((b - a) + (d' - a)) := by module
    have hba : ‖b - a‖ = L := by rw [norm_sub_rev]; exact hab
    have hsub_bd : (b - a) - (d' - a) = b - d' := by abel
    have hinner : 2 * ⟪b - a, d' - a⟫ = L ^ 2 := by
      have hsq := norm_sub_sq_real (b - a) (d' - a)
      rw [hsub_bd, hba, hda, hbd] at hsq
      linarith
    have hsum_sq : ‖(b - a) + (d' - a)‖ ^ 2 = L ^ 2 + L ^ 2 + L ^ 2 := by
      rw [norm_add_sq_real, hba, hda, hinner]
    have hsq_eq : ‖((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d') - a‖ ^ 2 =
        (L / Real.sqrt 3) ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
        mul_pow, hsum_sq, equilateral_centroid_sq_alg, div_pow, Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ L / Real.sqrt 3 := div_nonneg hL (Real.sqrt_nonneg 3)
    nlinarith [norm_nonneg (((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d') - a)]
  have h0 := hdist_one v₀ v₁ v₂ h01 h12 h20
  have h1 := hdist_one v₁ v₂ v₀ h12 h20 h01
  have h2 := hdist_one v₂ v₀ v₁ h20 h01 h12
  have hc1 : (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ =
      (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₀ := by abel
  have hc2 : (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ =
      (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ := by abel
  exact ⟨h0, by rwa [hc1], by rwa [hc2]⟩

/-- **Sharpness of Lemma 3.1 ($d = 3$)**: on any equilateral triangle $\{v_0, v_1, v_2\}$ of side
length $L \ge 0$ in a real inner-product space, the vertex Voronoi covering radius equals
$L / \sqrt{3}$ exactly (attained at the centroid). -/
theorem equilateralTriangle_voronoiRadius_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₀ v₁ v₂ : E} {L : ℝ} (hL : 0 ≤ L)
    (h01 : ‖v₀ - v₁‖ = L) (h12 : ‖v₁ - v₂‖ = L) (h20 : ‖v₂ - v₀‖ = L) :
    sSup ((fun x : E ↦ min ‖x - v₀‖ (min ‖x - v₁‖ ‖x - v₂‖)) ''
        convexHull ℝ ({v₀, v₁, v₂} : Set E)) =
      L / Real.sqrt 3 := by
  let c : E := (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂
  obtain ⟨hc0, hc1, hc2⟩ := equilateralTriangle_centroid_dist hL h01 h12 h20
  let pts : Fin 3 → E := ![v₀, v₁, v₂]
  have hc_mem : c ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := by
    have hsum : ∑ i : Fin 3, (1 / 3 : ℝ) • pts i = c := by
      simp [Fin.sum_univ_three, pts, c]
    rw [← hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by norm_num) (by norm_num) fun i _ ↦ ?_
    refine subset_convexHull ℝ _ ?_
    fin_cases i <;> simp [pts]
  have hupper : ∀ x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E),
      min ‖x - v₀‖ (min ‖x - v₁‖ ‖x - v₂‖) ≤ L / Real.sqrt 3 := by
    intro x hx
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, p, hw₀, hw₁, hp, hx_cm⟩ := hx
    have hsum_eq : ∑ i ∈ t, w i • p i = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
    have hid := convexComb_norm_sq_identity t w p hw₁ hsum_eq c
    have hpc : ∀ i ∈ t, ‖p i - c‖ = L / Real.sqrt 3 := fun i hi ↦ by
      rcases hp i hi with h0 | h1 | h2
      · rw [h0, norm_sub_rev]; exact hc0
      · rw [h1, norm_sub_rev]; exact hc1
      · rw [Set.mem_singleton_iff.mp h2, norm_sub_rev]; exact hc2
    have hcomb_le : ∑ i ∈ t, w i * ‖x - p i‖ ^ 2 ≤ (L / Real.sqrt 3) ^ 2 := by
      have hrhs : ∑ i ∈ t, w i * ‖p i - c‖ ^ 2 = (L / Real.sqrt 3) ^ 2 := by
        calc ∑ i ∈ t, w i * ‖p i - c‖ ^ 2
            = ∑ i ∈ t, w i * (L / Real.sqrt 3) ^ 2 :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hpc i hi]
          _ = (L / Real.sqrt 3) ^ 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
      nlinarith [sq_nonneg ‖x - c‖]
    have hex_i : ∃ i ∈ t, ‖x - p i‖ ^ 2 ≤ (L / Real.sqrt 3) ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hex_pos : ∃ i₀ ∈ t, 0 < w i₀ := by
        by_contra hzero
        push Not at hzero
        have : ∑ i ∈ t, w i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (hzero i hi) (hw₀ i hi)
        linarith
      obtain ⟨i₀, hi₀t, hi₀pos⟩ := hex_pos
      have hlt : ∑ i ∈ t, w i * (L / Real.sqrt 3) ^ 2 < ∑ i ∈ t, w i * ‖x - p i‖ ^ 2 :=
        Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hnot i hi).le (hw₀ i hi))
          ⟨i₀, hi₀t, mul_lt_mul_of_pos_left (hnot i₀ hi₀t) hi₀pos⟩
      rw [← Finset.sum_mul, hw₁, one_mul] at hlt
      linarith
    obtain ⟨i, hit, hi_sq⟩ := hex_i
    have hnonneg : 0 ≤ L / Real.sqrt 3 := div_nonneg hL (Real.sqrt_nonneg 3)
    have hle : ‖x - p i‖ ≤ L / Real.sqrt 3 := by nlinarith [norm_nonneg (x - p i)]
    rcases hp i hit with h0 | h1 | h2
    · rw [h0] at hle; exact (min_le_left _ _).trans hle
    · rw [h1] at hle; exact ((min_le_right _ _).trans (min_le_left _ _)).trans hle
    · rw [Set.mem_singleton_iff.mp h2] at hle
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans hle
  have hval_c : min ‖c - v₀‖ (min ‖c - v₁‖ ‖c - v₂‖) = L / Real.sqrt 3 := by
    rw [hc0, hc1, hc2, min_self, min_self]
  apply le_antisymm
  · refine csSup_le ⟨L / Real.sqrt 3, ⟨c, hc_mem, hval_c⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx
  · refine le_csSup ⟨L / Real.sqrt 3, ?_⟩ ⟨c, hc_mem, hval_c⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx

/-- Explicit non-vacuous realization of an equilateral triangle of side length `L ≥ 0` in `Euc 2`.
-/
theorem exists_equilateralTriangle_euc2 {L : ℝ} (hL : 0 ≤ L) :
    ∃ v₀ v₁ v₂ : Euc 2,
      ‖v₀ - v₁‖ = L ∧ ‖v₁ - v₂‖ = L ∧ ‖v₂ - v₀‖ = L := by
  let v₀ : Euc 2 := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 0]
  let v₁ : Euc 2 := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![L, 0]
  let v₂ : Euc 2 := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![L / 2, L * Real.sqrt 3 / 2]
  have hnorm_sq : ∀ x : Euc 2, ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨v₀, v₁, v₂, ?_, ?_, ?_⟩
  · have hsq : ‖v₀ - v₁‖ ^ 2 = L ^ 2 := by
      rw [hnorm_sq]; simp [v₀, v₁]
    nlinarith [norm_nonneg (v₀ - v₁)]
  · have hsq : ‖v₁ - v₂‖ ^ 2 = L ^ 2 := by
      rw [hnorm_sq]
      simp only [v₁, v₂, PiLp.sub_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_sub, neg_sq]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [show (L - L / 2) ^ 2 + (L * Real.sqrt 3 / 2) ^ 2 =
        L ^ 2 / 4 + L ^ 2 * (Real.sqrt 3) ^ 2 / 4 by ring]
    nlinarith [norm_nonneg (v₁ - v₂)]
  · have hsq : ‖v₂ - v₀‖ ^ 2 = L ^ 2 := by
      rw [hnorm_sq]
      simp only [v₂, v₀, PiLp.sub_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [show (L / 2) ^ 2 + (L * Real.sqrt 3 / 2) ^ 2 =
        L ^ 2 / 4 + L ^ 2 * (Real.sqrt 3) ^ 2 / 4 by ring]
    nlinarith [norm_nonneg (v₂ - v₀)]

end EquilateralSharpness

end RoughRicciPolytopes

end
