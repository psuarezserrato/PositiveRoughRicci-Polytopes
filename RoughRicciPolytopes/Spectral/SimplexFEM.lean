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

public import RoughRicciPolytopes.Interfaces
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Convex.Measure
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.Dirichlet.ReferenceMeasure

/-!
# Euclidean $(d - 1)$-Simplex Finite-Element Mass, Lumping, and Stiffness Identities

This module implements Section 2.2 (`lem:simplex-fem-mass-grad`) of
`AlexandrovSpectralPolytopes-2026.tex`:

1. **Non-Degenerate $(d - 1)$-Simplices (`EuclideanSimplex d`)**:
   Affinely independent vertex tuples `Fin d → Euc (d - 1)` (`1 ≤ d`), inducing an
   `AffineBasis (Fin d) ℝ (Euc (d - 1))`, barycentric coordinates `baryCoord`, constant Euclidean
   barycentric gradients `baryGrad`, simplex $(d - 1)$-volume `simplexVolume` (`> 0`), opposite-face
   altitudes `simplexAltitude` (`> 0` for `2 ≤ d`), and affine extensions `affineExt`.
2. **Dirichlet-Pushforward Integration & Mass-Lumping Identities**:
   Connects `(volume : Measure (Euc (d - 1))).restrict σ.carrier` directly to the pushforward of
   `TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))`, proving exact first moments
   $\int_\sigma \beta_i = \mathcal{H}^{d-1}(\sigma) / d$, exact barycentric Gram matrix
   $\int_\sigma \beta_i \beta_j = \frac{1 + \delta_{ij}}{d(d+1)} \mathcal{H}^{d-1}(\sigma)$, and the
   exact mass-lumping deficit `eq:mass-lumping-identity`.
3. **Euclidean Gradients, Exact Stiffness, Altitude Bound, Regular Simplices & 2D Cotangents**:
   Proves $\|\nabla \beta_i\|_2 = a_i(\sigma)^{-1}$, `eq:simplex-exact-stiffness`,
   `eq:simplex-altitude-bound`, the exact regular-simplex factor $\frac{1}{d(d-1)}$, and the 2D
   triangle Pinkall–Polthier cotangent formula $-\mathcal{H}^2(\sigma)\langle \nabla\beta_i,
   \nabla\beta_j\rangle = \frac{1}{2}\cot\theta_k$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Gradient

namespace RoughRicciPolytopes

/-! ### 1. Algebraic `T0` Helper Lemmas -/

-- tier: T0
theorem simplex_mass_sum_sq_ge {s_sq s_tot : ℝ} :
    s_sq ≤ s_sq + s_tot ^ 2 := by
  nlinarith [sq_nonneg s_tot]

private theorem double_sum_sub_sq_eq {d : ℕ} (g : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2 =
      2 * (d : ℝ) * (∑ i : Fin d, (g i) ^ 2) - 2 * (∑ i : Fin d, g i) ^ 2 := by
  have h1 : ∀ i : Fin d,
      ∑ j : Fin d, (g i - g j) ^ 2 =
        (d : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j : Fin d, g j) + ∑ j : Fin d, (g j) ^ 2 := by
    intro i
    calc ∑ j : Fin d, (g i - g j) ^ 2
        = ∑ j : Fin d, (((g i) ^ 2 - 2 * g i * g j) + (g j) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin d, ((g i) ^ 2 - 2 * g i * g j)) + ∑ j : Fin d, (g j) ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ _ : Fin d, (g i) ^ 2) - (∑ j : Fin d, 2 * g i * g j) +
            ∑ j : Fin d, (g j) ^ 2 := by rw [Finset.sum_sub_distrib]
      _ = (d : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j : Fin d, g j) +
            ∑ j : Fin d, (g j) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc, ← Finset.mul_sum]
  calc ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2
      = ∑ i : Fin d,
          ((d : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j : Fin d, g j) + ∑ j : Fin d, (g j) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = (∑ i : Fin d, ((d : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j : Fin d, g j))) +
          ∑ _ : Fin d, ∑ j : Fin d, (g j) ^ 2 := Finset.sum_add_distrib
    _ = (∑ i : Fin d, (d : ℝ) * (g i) ^ 2) -
          (∑ i : Fin d, 2 * g i * (∑ j : Fin d, g j)) +
          (d : ℝ) * ∑ j : Fin d, (g j) ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (d : ℝ) * (∑ i : Fin d, (g i) ^ 2) -
          2 * (∑ i : Fin d, g i) * (∑ j : Fin d, g j) +
          (d : ℝ) * ∑ j : Fin d, (g j) ^ 2 := by
        rw [← Finset.mul_sum]
        have hmid : ∑ i : Fin d, 2 * g i * (∑ j : Fin d, g j) =
            2 * (∑ i : Fin d, g i) * (∑ j : Fin d, g j) := by
          calc ∑ i : Fin d, 2 * g i * (∑ j : Fin d, g j)
              = (∑ i : Fin d, 2 * g i) * (∑ j : Fin d, g j) := (Finset.sum_mul _ _ _).symm
            _ = 2 * (∑ i : Fin d, g i) * (∑ j : Fin d, g j) := by rw [← Finset.mul_sum]
        rw [hmid]
    _ = 2 * (d : ℝ) * (∑ i : Fin d, (g i) ^ 2) - 2 * (∑ i : Fin d, g i) ^ 2 := by ring

-- tier: T0
theorem v3_mass_lumping_deficit_alg {d : ℕ} (hd : (d : ℝ) ≠ 0) (g : Fin d → ℝ) :
    (1 / (d : ℝ)) * ∑ i : Fin d, (g i) ^ 2 -
        (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
          ((∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2) := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [double_sum_sub_sq_eq g]
  field_simp [hd, hd1]
  ring

-- tier: T0
theorem v3_mean_centered_sq_sum_eq {d : ℕ} (hd : (d : ℝ) ≠ 0) (g : Fin d → ℝ) :
    ∑ i : Fin d, (g i - (∑ j : Fin d, g j) / (d : ℝ)) ^ 2 =
      (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2 := by
  set S := ∑ j : Fin d, g j
  have hexp : ∑ i : Fin d, (g i - S / (d : ℝ)) ^ 2 =
      (∑ i : Fin d, (g i) ^ 2) - 2 * (S / (d : ℝ)) * S + (d : ℝ) * (S / (d : ℝ)) ^ 2 := by
    calc ∑ i : Fin d, (g i - S / (d : ℝ)) ^ 2
        = ∑ i : Fin d, (((g i) ^ 2 - 2 * (S / (d : ℝ)) * g i) + (S / (d : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin d, ((g i) ^ 2 - 2 * (S / (d : ℝ)) * g i)) +
            ∑ _ : Fin d, (S / (d : ℝ)) ^ 2 := Finset.sum_add_distrib
      _ = (∑ i : Fin d, (g i) ^ 2) - 2 * (S / (d : ℝ)) * S + (d : ℝ) * (S / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, double_sum_sub_sq_eq g]
  field_simp [hd]
  ring

/-- Symmetry conversion between strict upper-triangular sums `i < j` and half the full double sum
for any symmetric kernel vanishing on the diagonal. -/
theorem sum_lt_eq_half_double_sum {d : ℕ} (F : Fin d → Fin d → ℝ)
    (hsym : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), F i j) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, F i j := by
  set U := ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), F i j
  have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), F i j) = U := by
    calc ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), F i j
        = ∑ i : Fin d, ∑ j : Fin d, if j < i then F i j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
      _ = ∑ j : Fin d, ∑ i : Fin d, if j < i then F j i else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsym i j]
      _ = U := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
  have hfull : (∑ i : Fin d, ∑ j : Fin d, F i j) = 2 * U := by
    have hrow : ∀ i : Fin d, ∑ j : Fin d, F i j =
        (∑ j ∈ Finset.univ.filter (i < ·), F i j) +
          (∑ j ∈ Finset.univ.filter (· < i), F i j) := by
      intro i
      calc ∑ j : Fin d, F i j
          = ∑ j : Fin d,
              ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases lt_trichotomy i j with hij | rfl | hji
            · simp [hij, not_lt.mpr hij.le]
            · simp [hdiag i]
            · simp [hji, not_lt.mpr hji.le]
        _ = (∑ j : Fin d, if i < j then F i j else 0) +
              (∑ j : Fin d, if j < i then F i j else 0) := Finset.sum_add_distrib
        _ = (∑ j ∈ Finset.univ.filter (i < ·), F i j) +
              (∑ j ∈ Finset.univ.filter (· < i), F i j) := by
            rw [Finset.sum_filter, Finset.sum_filter]
    calc ∑ i : Fin d, ∑ j : Fin d, F i j
        = ∑ i : Fin d, ((∑ j ∈ Finset.univ.filter (i < ·), F i j) +
            (∑ j ∈ Finset.univ.filter (· < i), F i j)) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = U + ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), F i j := Finset.sum_add_distrib
      _ = 2 * U := by rw [hswap]; ring
  linarith

/-! ### 2. Non-Degenerate Euclidean $(d - 1)$-Simplices (`EuclideanSimplex d`) -/

/-- A non-degenerate Euclidean $(d - 1)$-simplex in `Euc (d - 1)`, given by `d` affinely
independent vertices (`1 ≤ d`). -/
structure EuclideanSimplex (d : ℕ) where
  /-- Positivity of vertex count (`1 ≤ d`). -/
  one_le_dim : 1 ≤ d
  /-- Vertex family $v_0, \dots, v_{d-1} \in \mathbb{R}^{d-1}$. -/
  vertex : Fin d → Euc (d - 1)
  /-- Affine independence of the `d` vertices in `Euc (d - 1)`. -/
  affineIndependent : AffineIndependent ℝ vertex

namespace EuclideanSimplex

variable {d : ℕ} (σ : EuclideanSimplex d)

theorem nonempty_fin (σ : EuclideanSimplex d) : Nonempty (Fin d) :=
  ⟨⟨0, σ.one_le_dim⟩⟩

/-- Closed $(d - 1)$-simplex $\sigma = \operatorname{conv}(v_0, \dots, v_{d-1}) \subseteq
\mathbb{R}^{d-1}$. -/
def carrier : Set (Euc (d - 1)) :=
  convexHull ℝ (Set.range σ.vertex)

/-- Open $(d - 1)$-simplex $\sigma^\circ = \operatorname{int}(\sigma) \subseteq \mathbb{R}^{d-1}$.
-/
def openCarrier : Set (Euc (d - 1)) :=
  interior σ.carrier

theorem convex_carrier : Convex ℝ σ.carrier :=
  convex_convexHull ℝ (Set.range σ.vertex)

theorem isCompact_carrier : IsCompact σ.carrier :=
  (Set.finite_range σ.vertex).isCompact_convexHull ℝ

theorem isClosed_carrier : IsClosed σ.carrier :=
  σ.isCompact_carrier.isClosed

theorem isOpen_openCarrier : IsOpen σ.openCarrier :=
  isOpen_interior

theorem openCarrier_subset_carrier : σ.openCarrier ⊆ σ.carrier :=
  interior_subset

theorem vertex_mem_carrier (i : Fin d) : σ.vertex i ∈ σ.carrier :=
  subset_convexHull ℝ (Set.range σ.vertex) ⟨i, rfl⟩

theorem vertex_injective : Function.Injective σ.vertex :=
  σ.affineIndependent.injective

/-- Because `Fin d` has `d = finrank (Euc (d - 1)) + 1` points, `σ.vertex` spans `Euc (d - 1)`
affinely. -/
theorem affineSpan_eq_top : affineSpan ℝ (Set.range σ.vertex) = ⊤ := by
  classical
  let i₀ : Fin d := ⟨0, σ.one_le_dim⟩
  have hli : LinearIndependent ℝ (fun j : {j : Fin d // j ≠ i₀} ↦ σ.vertex j.1 -ᵥ σ.vertex i₀) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ σ.vertex i₀).mp σ.affineIndependent
  have hcard : Fintype.card {j : Fin d // j ≠ i₀} = Module.finrank ℝ (Euc (d - 1)) := by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have hspan_top : Submodule.span ℝ
      (Set.range fun j : {j : Fin d // j ≠ i₀} ↦ σ.vertex j.1 -ᵥ σ.vertex i₀) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, hcard]
  have hdir_eq_top : (affineSpan ℝ (Set.range σ.vertex)).direction = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact AffineSubspace.vsub_mem_direction
      (s := affineSpan ℝ (Set.range σ.vertex))
      (subset_affineSpan ℝ _ (Set.mem_range_self j.1))
      (subset_affineSpan ℝ _ (Set.mem_range_self i₀))
  have htop_dir : (⊤ : AffineSubspace ℝ (Euc (d - 1))).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv := AffineSubspace.vsub_mem_direction
      (s := (⊤ : AffineSubspace ℝ (Euc (d - 1))))
      (AffineSubspace.mem_top ℝ (Euc (d - 1)) v)
      (AffineSubspace.mem_top ℝ (Euc (d - 1)) 0)
    rwa [vsub_eq_sub, sub_zero] at hv
  exact AffineSubspace.ext_of_direction_eq
    (hdir_eq_top.trans htop_dir.symm)
    ⟨σ.vertex i₀, subset_affineSpan ℝ _ (Set.mem_range_self i₀), AffineSubspace.mem_top _ _ _⟩

/-- Canonical `AffineBasis (Fin d) ℝ (Euc (d - 1))` induced by `σ`. -/
def affineBasis : AffineBasis (Fin d) ℝ (Euc (d - 1)) where
  toFun := σ.vertex
  ind' := σ.affineIndependent
  tot' := σ.affineSpan_eq_top

@[simp]
theorem affineBasis_apply (i : Fin d) : σ.affineBasis i = σ.vertex i := rfl

theorem openCarrier_nonempty : σ.openCarrier.Nonempty :=
  ⟨Finset.univ.centroid ℝ σ.affineBasis, σ.affineBasis.centroid_mem_interior_convexHull⟩

theorem closure_openCarrier : closure σ.openCarrier = σ.carrier := by
  rw [openCarrier, σ.convex_carrier.closure_interior_eq_closure_of_nonempty_interior
    σ.openCarrier_nonempty, σ.isClosed_carrier.closure_eq]

/-- Boundary $(d - 2)$-skeleton $\partial\sigma = \sigma \setminus \sigma^\circ$ has zero
$(d - 1)$-dimensional Lebesgue measure in `Euc (d - 1)`. -/
theorem volume_carrier_sdiff_openCarrier :
    (volume : Measure (Euc (d - 1))) (σ.carrier \ σ.openCarrier) = 0 := by
  have h1 := σ.convex_carrier.restrict_eq_restrict_interior (volume : Measure (Euc (d - 1)))
  have hsub : σ.openCarrier ⊆ σ.carrier := σ.openCarrier_subset_carrier
  have hm_c : MeasurableSet σ.carrier := σ.isClosed_carrier.measurableSet
  have hm_o : MeasurableSet σ.openCarrier := σ.isOpen_openCarrier.measurableSet
  have hfin : (volume : Measure (Euc (d - 1))) σ.openCarrier ≠ ∞ :=
    ((measure_mono hsub).trans_lt σ.isCompact_carrier.measure_lt_top).ne
  have heq : (volume : Measure (Euc (d - 1))) σ.carrier =
      (volume : Measure (Euc (d - 1))) σ.openCarrier := by
    have ha := Measure.ext_iff.mp h1 Set.univ MeasurableSet.univ
    simpa only [Measure.restrict_apply_univ, openCarrier] using ha
  rw [measure_sdiff hsub hm_o.nullMeasurableSet hfin, heq, tsub_self]

end EuclideanSimplex

/-! ### 3. Barycentric Coordinates, Gradients, Volume, Altitudes & Affine Extensions -/

/-- Barycentric coordinate function $\beta_i : \mathbb{R}^{d-1} \to \mathbb{R}$ associated to vertex
$i$ of `σ`. -/
def baryCoord {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) (x : Euc (d - 1)) : ℝ :=
  σ.affineBasis.coord i x

/-- Continuous affine map packaging `baryCoord σ i`. -/
def baryCoordAffine {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) : Euc (d - 1) →ᴬ[ℝ] ℝ where
  toAffineMap := σ.affineBasis.coord i
  cont := continuous_barycentric_coord σ.affineBasis i

/-- Constant Euclidean gradient vector $\nabla \beta_i \in \mathbb{R}^{d-1}$ of `baryCoord σ i`. -/
def baryGrad {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) : Euc (d - 1) :=
  (InnerProductSpace.toDual ℝ (Euc (d - 1))).symm (baryCoordAffine σ i).contLinear

/-- Euclidean $(d - 1)$-volume $\mathcal{H}^{d-1}(\sigma) > 0$ of `σ`. -/
def simplexVolume {d : ℕ} (σ : EuclideanSimplex d) : ℝ :=
  ((volume : Measure (Euc (d - 1))) σ.carrier).toReal

/-- Affine hyperplane $\operatorname{aff}\{v_j : j \neq i\}$ spanned by the face opposite vertex
$i$. -/
def oppositeFaceAff {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) :
    AffineSubspace ℝ (Euc (d - 1)) :=
  affineSpan ℝ (σ.vertex '' {j : Fin d | j ≠ i})

/-- Closed $(d - 2)$-face $\operatorname{conv}\{v_j : j \neq i\}$ opposite vertex $i$. -/
def oppositeFace {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) : Set (Euc (d - 1)) :=
  convexHull ℝ (σ.vertex '' {j : Fin d | j ≠ i})

/-- Altitude $a_i(\sigma)$ from vertex $v_i$ to its opposite $(d - 2)$-face affine span. -/
def simplexAltitude {d : ℕ} (σ : EuclideanSimplex d) (i : Fin d) : ℝ :=
  Metric.infDist (σ.vertex i) (oppositeFaceAff σ i : Set (Euc (d - 1)))

/-- Affine extension $\tilde{g}(x) = \sum_{i=0}^{d-1} g_i \beta_i(x)$ on $\mathbb{R}^{d-1}$. -/
def affineExt {d : ℕ} (σ : EuclideanSimplex d) (g : Fin d → ℝ) (x : Euc (d - 1)) : ℝ :=
  ∑ i : Fin d, g i * baryCoord σ i x

/-- Constant Euclidean gradient vector $\nabla \tilde{g} = \sum_{i=0}^{d-1} g_i \nabla \beta_i$. -/
def affineExtGrad {d : ℕ} (σ : EuclideanSimplex d) (g : Fin d → ℝ) : Euc (d - 1) :=
  ∑ i : Fin d, g i • baryGrad σ i

/-- Maximum Euclidean edge length $\max_{i, j} \|v_i - v_j\|_2$ of a simplex `σ`. -/
def maxSimplexEdge {d : ℕ} (σ : EuclideanSimplex d) : ℝ :=
  Finset.univ.sup'
    ⟨(⟨0, σ.one_le_dim⟩, ⟨0, σ.one_le_dim⟩), Finset.mem_univ _⟩
    (fun p : Fin d × Fin d ↦ ‖σ.vertex p.1 - σ.vertex p.2‖)

/-- A Euclidean $(d - 1)$-simplex is regular if all distinct vertex pairs lie at a common positive
distance $\ell > 0$. -/
def IsRegularSimplex {d : ℕ} (σ : EuclideanSimplex d) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i j : Fin d, i ≠ j → ‖σ.vertex i - σ.vertex j‖ = ℓ

section BasicProperties

variable {d : ℕ} (σ : EuclideanSimplex d)

@[simp]
theorem baryCoordAffine_apply (i : Fin d) (x : Euc (d - 1)) :
    baryCoordAffine σ i x = baryCoord σ i x := rfl

theorem continuous_baryCoord (i : Fin d) : Continuous (baryCoord σ i) :=
  (baryCoordAffine σ i).continuous

theorem baryCoord_vertex_eq (i : Fin d) : baryCoord σ i (σ.vertex i) = 1 :=
  σ.affineBasis.coord_apply_eq i

theorem baryCoord_vertex_ne {i j : Fin d} (hij : i ≠ j) : baryCoord σ i (σ.vertex j) = 0 :=
  σ.affineBasis.coord_apply_ne hij

theorem baryCoord_vertex (i j : Fin d) :
    baryCoord σ i (σ.vertex j) = if i = j then 1 else 0 :=
  σ.affineBasis.coord_apply i j

@[simp]
theorem sum_baryCoord_eq_one (x : Euc (d - 1)) :
    ∑ i : Fin d, baryCoord σ i x = 1 :=
  σ.affineBasis.sum_coord_apply_eq_one x

@[simp]
theorem sum_baryCoord_smul_vertex (x : Euc (d - 1)) :
    ∑ i : Fin d, baryCoord σ i x • σ.vertex i = x :=
  σ.affineBasis.linear_combination_coord_eq_self x

theorem baryCoord_combination {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 1) (i : Fin d) :
    baryCoord σ i (∑ j : Fin d, w j • σ.vertex j) = w i := by
  have hcomb : (Finset.univ.affineCombination ℝ σ.affineBasis w) = ∑ j : Fin d, w j • σ.vertex j :=
    Finset.univ.affineCombination_eq_linear_combination _ _ hw
  rw [← hcomb]
  exact σ.affineBasis.coord_apply_combination_of_mem (Finset.mem_univ i) hw

theorem mem_carrier_iff_baryCoord_nonneg (x : Euc (d - 1)) :
    x ∈ σ.carrier ↔ ∀ i : Fin d, 0 ≤ baryCoord σ i x := by
  have h := σ.affineBasis.convexHull_eq_nonneg_coord
  change σ.carrier = {y | ∀ i, 0 ≤ baryCoord σ i y} at h
  rw [h]
  rfl

theorem mem_openCarrier_iff_baryCoord_pos (x : Euc (d - 1)) :
    x ∈ σ.openCarrier ↔ ∀ i : Fin d, 0 < baryCoord σ i x := by
  have h := σ.affineBasis.interior_convexHull
  change σ.openCarrier = {y | ∀ i, 0 < baryCoord σ i y} at h
  rw [h]
  rfl

theorem baryCoord_mem_Icc_of_mem_carrier {x : Euc (d - 1)} (hx : x ∈ σ.carrier) (i : Fin d) :
    baryCoord σ i x ∈ Set.Icc (0 : ℝ) 1 := by
  have hnn := (mem_carrier_iff_baryCoord_nonneg σ x).mp hx
  refine ⟨hnn i, ?_⟩
  rw [← sum_baryCoord_eq_one σ x]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

theorem baryCoord_sub_eq_inner (i : Fin d) (x y : Euc (d - 1)) :
    baryCoord σ i x - baryCoord σ i y = ⟪baryGrad σ i, x - y⟫ := by
  have hlin : baryCoord σ i x - baryCoord σ i y = (baryCoordAffine σ i).contLinear (x - y) := by
    simpa [baryCoordAffine, baryCoord, vsub_eq_sub] using
      ((baryCoordAffine σ i).contLinear_apply_vsub x y).symm
  rw [hlin]
  dsimp only [baryGrad]
  exact (InnerProductSpace.toDual_symm_apply).symm

theorem hasFDerivAt_baryCoord (i : Fin d) (x : Euc (d - 1)) :
    HasFDerivAt (baryCoord σ i)
      (InnerProductSpace.toDual ℝ (Euc (d - 1)) (baryGrad σ i)) x := by
  rw [baryGrad, (InnerProductSpace.toDual ℝ (Euc (d - 1))).apply_symm_apply]
  have h : baryCoord σ i = fun y ↦ baryCoord σ i x + (baryCoordAffine σ i).contLinear (y - x) := by
    ext y
    have hsub := baryCoord_sub_eq_inner σ i y x
    have hdual : ⟪baryGrad σ i, y - x⟫ = (baryCoordAffine σ i).contLinear (y - x) := by
      dsimp only [baryGrad]
      exact InnerProductSpace.toDual_symm_apply
    linarith
  rw [h]
  simpa using (((baryCoordAffine σ i).contLinear.hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub (hasFDerivAt_const x x))).const_add (baryCoord σ i x))

theorem hasGradientAt_baryCoord (i : Fin d) (x : Euc (d - 1)) :
    HasGradientAt (baryCoord σ i) (baryGrad σ i) x :=
  hasFDerivAt_baryCoord σ i x

@[simp]
theorem gradient_baryCoord (i : Fin d) (x : Euc (d - 1)) :
    ∇ (baryCoord σ i) x = baryGrad σ i :=
  (hasGradientAt_baryCoord σ i x).gradient

@[simp]
theorem fderiv_baryCoord (i : Fin d) (x : Euc (d - 1)) :
    fderiv ℝ (baryCoord σ i) x = InnerProductSpace.toDual ℝ (Euc (d - 1)) (baryGrad σ i) :=
  (hasFDerivAt_baryCoord σ i x).fderiv

@[simp]
theorem sum_baryGrad_eq_zero : ∑ i : Fin d, baryGrad σ i = 0 := by
  apply ext_inner_right ℝ
  intro z
  rw [sum_inner, inner_zero_left]
  let x₀ := σ.vertex ⟨0, σ.one_le_dim⟩
  have h : ∀ i : Fin d, ⟪baryGrad σ i, z⟫ = baryCoord σ i (x₀ + z) - baryCoord σ i x₀ := fun i ↦ by
    simpa using (baryCoord_sub_eq_inner σ i (x₀ + z) x₀).symm
  simp_rw [h, Finset.sum_sub_distrib, sum_baryCoord_eq_one, sub_self]

theorem continuous_affineExt (g : Fin d → ℝ) : Continuous (affineExt σ g) := by
  unfold affineExt
  have h := continuous_baryCoord σ
  fun_prop

@[simp]
theorem affineExt_vertex (g : Fin d → ℝ) (j : Fin d) :
    affineExt σ g (σ.vertex j) = g j := by
  simp [affineExt, baryCoord_vertex]

theorem affineExt_sub_eq_inner (g : Fin d → ℝ) (x y : Euc (d - 1)) :
    affineExt σ g x - affineExt σ g y = ⟪affineExtGrad σ g, x - y⟫ := by
  unfold affineExt affineExtGrad
  rw [← Finset.sum_sub_distrib, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, ← baryCoord_sub_eq_inner σ i x y, mul_sub]

theorem hasFDerivAt_affineExt (g : Fin d → ℝ) (x : Euc (d - 1)) :
    HasFDerivAt (affineExt σ g)
      (InnerProductSpace.toDual ℝ (Euc (d - 1)) (affineExtGrad σ g)) x := by
  have h : InnerProductSpace.toDual ℝ (Euc (d - 1)) (affineExtGrad σ g) =
      ∑ i : Fin d, g i • InnerProductSpace.toDual ℝ (Euc (d - 1)) (baryGrad σ i) := by
    unfold affineExtGrad
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [h]
  have hfun : (∑ i : Fin d, fun y ↦ g i * baryCoord σ i y) = affineExt σ g := by
    ext y
    simp [affineExt]
  have hsum : HasFDerivAt (∑ i : Fin d, fun y ↦ g i * baryCoord σ i y)
      (∑ i : Fin d, g i • InnerProductSpace.toDual ℝ (Euc (d - 1)) (baryGrad σ i)) x := by
    refine HasFDerivAt.sum fun i _ ↦ ?_
    simpa [smul_eq_mul] using (hasFDerivAt_baryCoord σ i x).const_mul (g i)
  rwa [hfun] at hsum

theorem hasGradientAt_affineExt (g : Fin d → ℝ) (x : Euc (d - 1)) :
    HasGradientAt (affineExt σ g) (affineExtGrad σ g) x :=
  hasFDerivAt_affineExt σ g x

@[simp]
theorem gradient_affineExt (g : Fin d → ℝ) (x : Euc (d - 1)) :
    ∇ (affineExt σ g) x = affineExtGrad σ g :=
  (hasGradientAt_affineExt σ g x).gradient

@[simp]
theorem fderiv_affineExt (g : Fin d → ℝ) (x : Euc (d - 1)) :
    fderiv ℝ (affineExt σ g) x =
      InnerProductSpace.toDual ℝ (Euc (d - 1)) (affineExtGrad σ g) :=
  (hasFDerivAt_affineExt σ g x).fderiv

@[simp]
theorem norm_fderiv_affineExt (g : Fin d → ℝ) (x : Euc (d - 1)) :
    ‖fderiv ℝ (affineExt σ g) x‖ = ‖affineExtGrad σ g‖ := by
  rw [fderiv_affineExt, LinearIsometryEquiv.norm_map]

theorem lipschitzWith_affineExt (g : Fin d → ℝ) :
    LipschitzWith ‖affineExtGrad σ g‖.toNNReal (affineExt σ g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, affineExt_sub_eq_inner, dist_eq_norm]
  exact abs_real_inner_le_norm (affineExtGrad σ g) (x - y)

/-- Positivity of `simplexVolume σ` for every non-degenerate `(d - 1)`-simplex (`1 ≤ d`). -/
theorem simplexVolume_pos : 0 < simplexVolume σ := by
  have hpos_open : 0 < (volume : Measure (Euc (d - 1))) σ.openCarrier :=
    σ.isOpen_openCarrier.measure_pos volume σ.openCarrier_nonempty
  have hpos : 0 < (volume : Measure (Euc (d - 1))) σ.carrier :=
    hpos_open.trans_le (measure_mono σ.openCarrier_subset_carrier)
  have hlt : (volume : Measure (Euc (d - 1))) σ.carrier < ∞ :=
    σ.isCompact_carrier.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

theorem volume_carrier_eq_ofReal_simplexVolume :
    (volume : Measure (Euc (d - 1))) σ.carrier = ENNReal.ofReal (simplexVolume σ) := by
  rw [simplexVolume, ENNReal.ofReal_toReal σ.isCompact_carrier.measure_lt_top.ne]

theorem maxSimplexEdge_nonneg : 0 ≤ maxSimplexEdge σ := by
  have hmem : (⟨0, σ.one_le_dim⟩, ⟨0, σ.one_le_dim⟩) ∈
      (Finset.univ : Finset (Fin d × Fin d)) := Finset.mem_univ _
  exact (norm_nonneg _).trans
    (Finset.le_sup' (fun p : Fin d × Fin d ↦ ‖σ.vertex p.1 - σ.vertex p.2‖) hmem)

theorem norm_vertex_sub_le_maxSimplexEdge (i j : Fin d) :
    ‖σ.vertex i - σ.vertex j‖ ≤ maxSimplexEdge σ :=
  Finset.le_sup' (fun p : Fin d × Fin d ↦ ‖σ.vertex p.1 - σ.vertex p.2‖) (Finset.mem_univ (i, j))

theorem maxSimplexEdge_pos (hd : 2 ≤ d) : 0 < maxSimplexEdge σ := by
  let i₀ : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let i₁ : Fin d := ⟨1, lt_of_lt_of_le Nat.one_lt_two hd⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hpos : 0 < ‖σ.vertex i₀ - σ.vertex i₁‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hne))
  exact hpos.trans_le (norm_vertex_sub_le_maxSimplexEdge σ i₀ i₁)

/-- Exact diameter identity $\operatorname{diam}(\sigma) = \max_{i, j} \|v_i - v_j\|_2$. -/
theorem diam_carrier_eq_maxSimplexEdge :
    Metric.diam σ.carrier = maxSimplexEdge σ := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (maxSimplexEdge_nonneg σ) fun x hx y hy ↦ ?_
    have hbx := (mem_carrier_iff_baryCoord_nonneg σ x).mp hx
    have hby := (mem_carrier_iff_baryCoord_nonneg σ y).mp hy
    have hdiff : x - y =
        ∑ i : Fin d, ∑ j : Fin d,
          (baryCoord σ i x * baryCoord σ j y) • (σ.vertex i - σ.vertex j) := by
      calc x - y
          = (∑ i : Fin d, baryCoord σ i x • σ.vertex i) -
              (∑ j : Fin d, baryCoord σ j y • σ.vertex j) := by
            rw [sum_baryCoord_smul_vertex, sum_baryCoord_smul_vertex]
        _ = (∑ i : Fin d, baryCoord σ i x •
              (∑ j : Fin d, baryCoord σ j y) • σ.vertex i) -
            (∑ j : Fin d, baryCoord σ j y •
              (∑ i : Fin d, baryCoord σ i x) • σ.vertex j) := by
            simp only [sum_baryCoord_eq_one, one_smul]
        _ = (∑ i : Fin d, ∑ j : Fin d,
              (baryCoord σ i x * baryCoord σ j y) • σ.vertex i) -
            (∑ i : Fin d, ∑ j : Fin d,
              (baryCoord σ i x * baryCoord σ j y) • σ.vertex j) := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_smul, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_smul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul, mul_comm]
        _ = ∑ i : Fin d, ∑ j : Fin d,
              (baryCoord σ i x * baryCoord σ j y) • (σ.vertex i - σ.vertex j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    rw [dist_eq_norm, hdiff]
    calc ‖∑ i : Fin d, ∑ j : Fin d,
            (baryCoord σ i x * baryCoord σ j y) • (σ.vertex i - σ.vertex j)‖
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            ‖(baryCoord σ i x * baryCoord σ j y) • (σ.vertex i - σ.vertex j)‖ :=
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            (baryCoord σ i x * baryCoord σ j y) * maxSimplexEdge σ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hbx i) (hby j))]
          exact mul_le_mul_of_nonneg_left (norm_vertex_sub_le_maxSimplexEdge σ i j)
            (mul_nonneg (hbx i) (hby j))
      _ = ∑ i : Fin d, baryCoord σ i x *
            ((∑ j : Fin d, baryCoord σ j y) * maxSimplexEdge σ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = maxSimplexEdge σ := by
          simp_rw [sum_baryCoord_eq_one, one_mul, ← Finset.sum_mul, sum_baryCoord_eq_one, one_mul]
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem σ.isCompact_carrier.isBounded
      (σ.vertex_mem_carrier p.1) (σ.vertex_mem_carrier p.2)

end BasicProperties

/-! ### 4. Dirichlet-Measure Pushforward & Exact Mass / Lumping Identities (Part 1) -/

section DirichletMomentsAndMass

variable {d : ℕ} (σ : EuclideanSimplex d)

/-- Linear combination map $\Phi(w) = \sum_{i=0}^{d-1} w_i v_i$ pushing `dirichletMeasure` onto
`σ.carrier`. -/
def simplexDirichletMap (w : EuclideanSpace ℝ (Fin d)) : Euc (d - 1) :=
  ∑ i : Fin d, w i • σ.vertex i

theorem continuous_simplexDirichletMap : Continuous (simplexDirichletMap σ) := by
  unfold simplexDirichletMap
  fun_prop

private theorem integrable_and_bochner_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

private theorem bochner_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_bochner_integral_finset_sum s hf).2

/-- Exact measure identity connecting `(volume : Measure (Euc (d - 1))).restrict σ.carrier` to
`TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))`. -/
theorem volume_restrict_carrier_eq_smul_map_dirichletMeasure :
    (volume : Measure (Euc (d - 1))).restrict σ.carrier =
      ((volume : Measure (Euc (d - 1))) σ.carrier) •
        (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map
          (simplexDirichletMap σ) := by
  classical
  let _ : Nonempty (Fin d) := σ.nonempty_fin
  let a : Fin d → ℝ := fun _ ↦ 1
  have ha : ∀ i : Fin d, 0 < a i := fun _ ↦ one_pos
  let i₀ : Fin d := ⟨0, σ.one_le_dim⟩
  have hprob : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  -- Express `simplexDirichletMap ∘ dirichletChart i₀` as an affine homeomorphism `A`:
  let b_lin : Module.Basis {j : Fin d // j ≠ i₀} ℝ (Euc (d - 1)) := σ.affineBasis.basisOf i₀
  let L : ({j : Fin d // j ≠ i₀} → ℝ) ≃L[ℝ] Euc (d - 1) :=
    b_lin.equivFun.symm.toContinuousLinearEquiv
  let A_homeo : ({j : Fin d // j ≠ i₀} → ℝ) ≃ₜ Euc (d - 1) :=
    L.toHomeomorph.trans (Homeomorph.addLeft (σ.vertex i₀))
  let A_meas : ({j : Fin d // j ≠ i₀} → ℝ) ≃ᵐ Euc (d - 1) := A_homeo.toMeasurableEquiv
  have hL_apply : ∀ x : {j : Fin d // j ≠ i₀} → ℝ,
      L x = ∑ j : {j : Fin d // j ≠ i₀}, x j • (σ.vertex j.1 - σ.vertex i₀) := fun x ↦ by
    change b_lin.equivFun.symm x = _
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
  have hchart_comp : simplexDirichletMap σ ∘ TauCeti.Probability.dirichletChart i₀ = A_meas := by
    ext1 x
    change (∑ i : Fin d, TauCeti.Probability.dirichletChart i₀ x i • σ.vertex i) =
      σ.vertex i₀ + L x
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀,
      TauCeti.Probability.dirichletChart_apply_self, hL_apply, sub_smul, one_smul]
    simp only [TauCeti.Probability.dirichletChart_apply_coe, Finset.sum_smul, smul_sub,
      Finset.sum_sub_distrib]
    abel
  -- `baryCoord σ i (A_meas x) = dirichletChart i₀ x i`:
  have hbary_A : ∀ (x : {j : Fin d // j ≠ i₀} → ℝ) (i : Fin d),
      baryCoord σ i (A_meas x) = TauCeti.Probability.dirichletChart i₀ x i := by
    intro x i
    have hxeq : (A_meas x : Euc (d - 1)) =
        ∑ k : Fin d, TauCeti.Probability.dirichletChart i₀ x k • σ.vertex k :=
      (congrFun hchart_comp x).symm
    rw [hxeq, baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart i₀ x) i]
  -- Image of `dirichletChartRegion i₀` under `A_meas` is `σ.openCarrier`:
  have himg_reg : A_meas '' TauCeti.Probability.dirichletChartRegion i₀ = σ.openCarrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_openCarrier_iff_baryCoord_pos]
      intro i
      rw [hbary_A]
      exact TauCeti.Probability.dirichletChart_pos hx i
    · intro hy
      refine ⟨A_meas.symm y, ?_, A_meas.apply_symm_apply y⟩
      have hy_pos := (mem_openCarrier_iff_baryCoord_pos σ y).mp hy
      have hcoord_eq : ∀ i : Fin d,
          TauCeti.Probability.dirichletChart i₀ (A_meas.symm y) i = baryCoord σ i y := fun i ↦ by
        rw [← hbary_A (A_meas.symm y) i, A_meas.apply_symm_apply]
      rw [TauCeti.Probability.mem_dirichletChartRegion_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := hcoord_eq j.1
        rw [TauCeti.Probability.dirichletChart_apply_coe] at hj
        exact hj ▸ hy_pos j.1
      · have hi₀ := hcoord_eq i₀
        rw [TauCeti.Probability.dirichletChart_apply_self] at hi₀
        have hpos₀ : 0 < baryCoord σ i₀ y := hy_pos i₀
        linarith
  -- Constant chart density on `dirichletChartRegion i₀`:
  let c_pdf : ℝ≥0∞ :=
    ENNReal.ofReal (Real.Gamma (∑ i : Fin d, a i) / ∏ i : Fin d, Real.Gamma (a i))
  have hpdf_eq : TauCeti.Probability.dirichletChartPDF a i₀ =
      (TauCeti.Probability.dirichletChartRegion i₀).indicator (fun _ ↦ c_pdf) := by
    ext x
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
    · rw [TauCeti.Probability.dirichletChartPDF_of_mem a hx, Set.indicator_of_mem hx]
      dsimp only [c_pdf, a]
      simp only [sub_self, Real.rpow_zero, Finset.prod_const_one, mul_one]
    · rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hx, Set.indicator_of_notMem hx]
  have hwd : (volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).withDensity
      (TauCeti.Probability.dirichletChartPDF a i₀) =
      c_pdf • (volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).restrict
        (TauCeti.Probability.dirichletChartRegion i₀) := by
    rw [hpdf_eq, withDensity_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
      withDensity_const]
  -- Haar pushforward along `A_meas`:
  have hhaar_L : ((volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).map L).IsAddHaarMeasure :=
    L.isAddHaarMeasure_map volume
  obtain ⟨J, hJ⟩ : ∃ J : ℝ≥0,
      (volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).map L =
        J • (volume : Measure (Euc (d - 1))) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hmap_A : (volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).map A_meas =
      J • (volume : Measure (Euc (d - 1))) := by
    have hcomp_A : (A_meas : ({j : Fin d // j ≠ i₀} → ℝ) → Euc (d - 1)) =
        (fun y ↦ σ.vertex i₀ + y) ∘ L := rfl
    rw [hcomp_A,
      ← MeasureTheory.Measure.map_map (continuous_const_add _).measurable L.continuous.measurable,
      hJ, Measure.map_smul _ (continuous_const_add _).aemeasurable,
      (measurePreserving_add_left volume (σ.vertex i₀)).map_eq]
  have hdir_map : (TauCeti.Probability.dirichletMeasure a).map (simplexDirichletMap σ) =
      (c_pdf * (J : ℝ≥0∞)) • (volume : Measure (Euc (d - 1))).restrict σ.carrier := by
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
      MeasureTheory.Measure.map_map (continuous_simplexDirichletMap σ).measurable
        TauCeti.Probability.measurable_dirichletChart,
      hchart_comp, hwd, Measure.map_smul _ A_meas.measurable.aemeasurable]
    have hpre : A_meas ⁻¹' σ.openCarrier = TauCeti.Probability.dirichletChartRegion i₀ := by
      rw [← himg_reg]
      exact A_meas.preimage_image _
    have hres_map : ((volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).restrict
        (TauCeti.Probability.dirichletChartRegion i₀)).map A_meas =
        ((volume : Measure ({j : Fin d // j ≠ i₀} → ℝ)).map A_meas).restrict σ.openCarrier := by
      rw [← hpre]
      exact (A_meas.restrict_map volume σ.openCarrier).symm
    rw [hres_map, hmap_A, Measure.restrict_smul]
    have hrest_int : (volume : Measure (Euc (d - 1))).restrict σ.openCarrier =
        (volume : Measure (Euc (d - 1))).restrict σ.carrier :=
      (σ.convex_carrier.restrict_eq_restrict_interior volume).symm
    rw [hrest_int]
    ext S hS
    simp [smul_apply, mul_assoc]
  -- Normalize total mass using `IsProbabilityMeasure`:
  have hmass_one : ((TauCeti.Probability.dirichletMeasure a).map (simplexDirichletMap σ)) Set.univ =
      1 := by
    rw [Measure.map_apply (continuous_simplexDirichletMap σ).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  have hprod_one : (c_pdf * (J : ℝ≥0∞)) * (volume : Measure (Euc (d - 1))) σ.carrier = 1 := by
    rw [hdir_map] at hmass_one
    simpa [smul_apply, smul_eq_mul] using hmass_one
  have hvol_ne0 : (volume : Measure (Euc (d - 1))) σ.carrier ≠ 0 := by
    rw [volume_carrier_eq_ofReal_simplexVolume]
    exact (ENNReal.ofReal_pos.mpr (simplexVolume_pos σ)).ne'
  have hvol_top : (volume : Measure (Euc (d - 1))) σ.carrier ≠ ∞ :=
    σ.isCompact_carrier.measure_lt_top.ne
  have hcJ_eq : c_pdf * (J : ℝ≥0∞) = ((volume : Measure (Euc (d - 1))) σ.carrier)⁻¹ := by
    have h := congrArg (· * ((volume : Measure (Euc (d - 1))) σ.carrier)⁻¹) hprod_one
    simpa [mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_top] using h
  rw [hdir_map, hcJ_eq, smul_smul, ENNReal.mul_inv_cancel hvol_ne0 hvol_top, one_smul]

/-- Bochner integral over `σ.carrier` equals `simplexVolume σ` times expectation under
`dirichletMeasure (fun _ : Fin d ↦ 1)`. -/
theorem setIntegral_carrier_eq_simplexVolume_mul_dirichlet {f : Euc (d - 1) → ℝ}
    (hf : Continuous f) :
    ∫ x in σ.carrier, f x ∂volume =
      simplexVolume σ *
        ∫ w, f (simplexDirichletMap σ w)
          ∂(TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))) := by
  let _ : Nonempty (Fin d) := σ.nonempty_fin
  let μ_D := TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))
  have ha : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have : IsProbabilityMeasure μ_D := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  rw [volume_restrict_carrier_eq_smul_map_dirichletMeasure σ,
    volume_carrier_eq_ofReal_simplexVolume σ, integral_smul_measure,
    ENNReal.toReal_ofReal (simplexVolume_pos σ).le, smul_eq_mul,
    integral_map (continuous_simplexDirichletMap σ).aemeasurable hf.aestronglyMeasurable]

/-- Almost surely under `dirichletMeasure (fun _ ↦ 1)`, `baryCoord σ i (simplexDirichletMap σ w) =
w i`. -/
private theorem ae_baryCoord_simplexDirichletMap (i : Fin d) :
    (fun w ↦ baryCoord σ i (simplexDirichletMap σ w)) =ᵐ[
      TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))]
    fun w ↦ w i := by
  filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
    (a := fun _ : Fin d ↦ (1 : ℝ))] with w hw
  exact baryCoord_combination σ hw i

/-- Exact first barycentric moment: $\int_\sigma \beta_i \, d\mathcal{H}^{d-1} =
\mathcal{H}^{d-1}(\sigma) / d$. -/
theorem integral_baryCoord (i : Fin d) :
    ∫ x in σ.carrier, baryCoord σ i x ∂volume = simplexVolume σ / (d : ℝ) := by
  let _ : Nonempty (Fin d) := σ.nonempty_fin
  have ha : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ one_pos
  rw [setIntegral_carrier_eq_simplexVolume_mul_dirichlet σ (continuous_baryCoord σ i),
    integral_congr_ae (ae_baryCoord_simplexDirichletMap σ i),
    TauCeti.Probability.integral_eval_dirichletMeasure ha i]
  simp [div_eq_mul_inv]

/-- Exact barycentric Gram matrix:
$\int_\sigma \beta_i \beta_j \, d\mathcal{H}^{d-1} = \frac{1 + \delta_{ij}}{d(d+1)}
\mathcal{H}^{d-1}(\sigma)$. -/
theorem integral_baryCoord_mul (i j : Fin d) :
    ∫ x in σ.carrier, baryCoord σ i x * baryCoord σ j x ∂volume =
      ((1 + if i = j then (1 : ℝ) else 0) / ((d : ℝ) * ((d : ℝ) + 1))) * simplexVolume σ := by
  let _ : Nonempty (Fin d) := σ.nonempty_fin
  let a : Fin d → ℝ := fun _ ↦ 1
  let μ_D := TauCeti.Probability.dirichletMeasure a
  have ha : ∀ k : Fin d, 0 < a k := fun _ ↦ one_pos
  have hprob : IsProbabilityMeasure μ_D :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hcont : Continuous (fun x ↦ baryCoord σ i x * baryCoord σ j x) :=
    (continuous_baryCoord σ i).mul (continuous_baryCoord σ j)
  have h1 := setIntegral_carrier_eq_simplexVolume_mul_dirichlet σ hcont
  have hae : (fun w ↦ baryCoord σ i (simplexDirichletMap σ w) *
        baryCoord σ j (simplexDirichletMap σ w)) =ᵐ[μ_D] fun w ↦ w i * w j := by
    filter_upwards [ae_baryCoord_simplexDirichletMap σ i,
      ae_baryCoord_simplexDirichletMap σ j] with w hwi hwj
    rw [hwi, hwj]
  have hsum_a : ∑ r : Fin d, a r = (d : ℝ) := by simp [a]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := σ.one_le_dim; omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, integral_congr_ae hae, TauCeti.Probability.integral_mul_eval_dirichletMeasure ha i j]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    rw [covariance_self (TauCeti.Probability.memLp_eval_dirichletMeasure i 2).aemeasurable,
      TauCeti.Probability.variance_eval_dirichletMeasure ha i, hsum_a]
    simp only [a]
    field_simp [hd_ne, hd1_ne]
    ring
  · simp only [hij, ↓reduceIte]
    rw [TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hij, hsum_a]
    simp only [a]
    field_simp [hd_ne, hd1_ne]
    ring

/-- Exact first moment of an affine extension $\tilde{g} = \sum_i g_i \beta_i$. -/
theorem integral_affineExt (g : Fin d → ℝ) :
    ∫ x in σ.carrier, affineExt σ g x ∂volume =
      (simplexVolume σ / (d : ℝ)) * ∑ i : Fin d, g i := by
  unfold affineExt
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x ↦ g i * baryCoord σ i x) σ.carrier volume := fun i _ ↦
    ((continuous_baryCoord σ i).const_mul (g i)).continuousOn.integrableOn_compact
      σ.isCompact_carrier
  rw [bochner_integral_finset_sum Finset.univ (f := fun i x ↦ g i * baryCoord σ i x) hint]
  simp_rw [integral_const_mul, integral_baryCoord σ]
  rw [← Finset.sum_mul, mul_comm]

/-- Exact quadratic mass form of an affine extension $\tilde{g} = \sum_i g_i \beta_i$. -/
theorem integral_affineExt_sq (g : Fin d → ℝ) :
    ∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂volume =
      (simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1))) *
        ((∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2) := by
  have hexp : ∀ x : Euc (d - 1), (affineExt σ g x) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (g i * g j) * (baryCoord σ i x * baryCoord σ j x) := by
    intro x
    unfold affineExt
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hint_ij : ∀ i j : Fin d,
      IntegrableOn (fun x ↦ (g i * g j) * (baryCoord σ i x * baryCoord σ j x))
        σ.carrier volume := fun i j ↦
    (((continuous_baryCoord σ i).mul (continuous_baryCoord σ j)).const_mul
      (g i * g j)).continuousOn.integrableOn_compact σ.isCompact_carrier
  rw [bochner_integral_finset_sum Finset.univ
    (f := fun i x ↦ ∑ j : Fin d, (g i * g j) * (baryCoord σ i x * baryCoord σ j x))
    (fun i _ ↦ (integrable_and_bochner_integral_finset_sum Finset.univ
      (f := fun j x ↦ (g i * g j) * (baryCoord σ i x * baryCoord σ j x))
      (fun j _ ↦ hint_ij i j)).1)]
  have hinner_sum : ∀ i : Fin d,
      ∫ x in σ.carrier,
        (∑ j : Fin d, (g i * g j) * (baryCoord σ i x * baryCoord σ j x)) ∂volume =
      ∑ j : Fin d, (g i * g j) *
        (((1 + if i = j then (1 : ℝ) else 0) / ((d : ℝ) * ((d : ℝ) + 1))) * simplexVolume σ) := by
    intro i
    rw [bochner_integral_finset_sum Finset.univ
      (f := fun j x ↦ (g i * g j) * (baryCoord σ i x * baryCoord σ j x))
      (fun j _ ↦ hint_ij i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_baryCoord_mul]
  simp_rw [hinner_sum]
  set c := simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1))
  have hterm : ∀ i j : Fin d,
      (g i * g j) * (((1 + if i = j then (1 : ℝ) else 0) / ((d : ℝ) * ((d : ℝ) + 1))) *
        simplexVolume σ) =
      c * (g i * g j + if i = j then (g i) ^ 2 else 0) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, c]
      ring
    · simp only [hij, ↓reduceIte, c]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  calc ∑ i : Fin d, ∑ j : Fin d, (g i * g j + if i = j then (g i) ^ 2 else 0)
      = ∑ i : Fin d, ((∑ j : Fin d, g i * g j) + (g i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
    _ = (∑ i : Fin d, ∑ j : Fin d, g i * g j) + ∑ i : Fin d, (g i) ^ 2 :=
        Finset.sum_add_distrib
    _ = (∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        ring

/-- Lower bound $\int_\sigma \tilde{g}^2 \ge \frac{\mathcal{H}^{d-1}(\sigma)}{d(d+1)} \sum_i g_i^2$.
-/
theorem integral_affineExt_sq_ge (g : Fin d → ℝ) :
    (simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1))) * ∑ i : Fin d, (g i) ^ 2 ≤
      ∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂(volume : Measure (Euc (d - 1))) := by
  rw [integral_affineExt_sq]
  have hpos : 0 ≤ simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1)) := by
    have := simplexVolume_pos σ
    positivity
  exact mul_le_mul_of_nonneg_left simplex_mass_sum_sq_ge hpos

/-- Exact mass-lumping deficit (`eq:mass-lumping-identity`, L439). -/
theorem mass_lumping_deficit_identity (σ : EuclideanSimplex d) (g : Fin d → ℝ) :
    (1 / (d : ℝ)) * ∑ i : Fin d, (g i) ^ 2 -
        (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
          ((∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp σ.one_le_dim)
  rw [sum_lt_eq_half_double_sum (fun i j ↦ (g i - g j) ^ 2)
    (fun i j ↦ by rw [← neg_sub (g j) (g i), neg_sq])
    (fun i ↦ by simp only [sub_self, sq, mul_zero])]
  exact v3_mass_lumping_deficit_alg hd g

end DirichletMomentsAndMass

/-! ### 5. Altitudes, Stiffness, Regular Simplices & 2D Cotangents (Part 2) -/

section AltitudesAndStiffness

variable {d : ℕ} (σ : EuclideanSimplex d)

/-- Exact zero-set characterization of `oppositeFaceAff σ i` when `2 ≤ d`:
$y \in \operatorname{aff}\{v_j : j \neq i\} \iff \beta_i(y) = 0$. -/
theorem mem_oppositeFaceAff_iff_baryCoord_eq_zero (hd : 2 ≤ d) (i : Fin d) (y : Euc (d - 1)) :
    y ∈ oppositeFaceAff σ i ↔ baryCoord σ i y = 0 := by
  constructor
  · intro hy
    have hon : Set.EqOn (σ.affineBasis.coord i) (AffineMap.const ℝ (Euc (d - 1)) 0)
        (σ.vertex '' {j : Fin d | j ≠ i}) := by
      rintro _ ⟨j, hj, rfl⟩
      exact baryCoord_vertex_ne σ (Ne.symm hj)
    exact AffineMap.eqOn_affineSpan hon hy
  · intro hy0
    let S : Finset (Fin d) := Finset.univ.erase i
    have hsum_S : ∑ j ∈ S, baryCoord σ j y = 1 := by
      have htot := sum_baryCoord_eq_one σ y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy0, zero_add] at htot
      exact htot
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, j₀ ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h ↦ by subst h0; exact absurd (congrArg Fin.val h) (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hy_sum : ∑ j ∈ S, baryCoord σ j y • σ.vertex j = y := by
      have htot := sum_baryCoord_smul_vertex σ y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy0, zero_smul, zero_add] at htot
      exact htot
    have hy_sub : y - σ.vertex j₀ =
        ∑ j ∈ S, baryCoord σ j y • (σ.vertex j - σ.vertex j₀) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hy_sum, ← Finset.sum_smul, hsum_S, one_smul]
    have hj₀_mem : σ.vertex j₀ ∈ (oppositeFaceAff σ i : Set (Euc (d - 1))) :=
      subset_affineSpan ℝ _ ⟨j₀, hj₀, rfl⟩
    have hdir_mem : y - σ.vertex j₀ ∈ (oppositeFaceAff σ i).direction := by
      rw [hy_sub]
      refine Submodule.sum_mem _ fun j hjS ↦ Submodule.smul_mem _ _ ?_
      have hj_mem : σ.vertex j ∈ (oppositeFaceAff σ i : Set (Euc (d - 1))) :=
        subset_affineSpan ℝ _ ⟨j, (Finset.mem_erase.mp hjS).1, rfl⟩
      exact AffineSubspace.vsub_mem_direction hj_mem hj₀_mem
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdir_mem hj₀_mem
    simpa [vadd_eq_add, sub_add_cancel] using hvadd

/-- For `2 ≤ d`, `baryGrad σ i ≠ 0` and the altitude $a_i(\sigma) > 0$ satisfies
$\|\nabla \beta_i\|_2 = a_i(\sigma)^{-1}$. -/
theorem baryGrad_ne_zero (hd : 2 ≤ d) (i : Fin d) : baryGrad σ i ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by subst h0; exact absurd (congrArg Fin.val h) (by norm_num)⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  intro hg0
  have h1 := baryCoord_sub_eq_inner σ i (σ.vertex i) (σ.vertex j)
  rw [baryCoord_vertex_eq, baryCoord_vertex_ne σ hj.symm, hg0, inner_zero_left, sub_zero] at h1
  norm_num at h1

theorem simplexAltitude_eq_inv_norm_baryGrad (hd : 2 ≤ d) (i : Fin d) :
    simplexAltitude σ i = ‖baryGrad σ i‖⁻¹ := by
  have hg_pos : 0 < ‖baryGrad σ i‖ := norm_pos_iff.mpr (baryGrad_ne_zero σ hd i)
  -- Construct orthogonal foot `y_* = v_i - ‖∇β_i‖⁻² • ∇β_i ∈ oppositeFaceAff σ i`:
  let y_star : Euc (d - 1) := σ.vertex i - (‖baryGrad σ i‖ ^ 2)⁻¹ • baryGrad σ i
  have hy_star_mem : y_star ∈ (oppositeFaceAff σ i : Set (Euc (d - 1))) := by
    rw [SetLike.mem_coe, mem_oppositeFaceAff_iff_baryCoord_eq_zero σ hd i]
    have hsub := baryCoord_sub_eq_inner σ i y_star (σ.vertex i)
    have hdiff : y_star - σ.vertex i = -((‖baryGrad σ i‖ ^ 2)⁻¹ • baryGrad σ i) := by
      simp [y_star]
    rw [baryCoord_vertex_eq, hdiff, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ (sq_pos_of_pos hg_pos).ne'] at hsub
    linarith
  have hdist_star : dist (σ.vertex i) y_star = ‖baryGrad σ i‖⁻¹ := by
    rw [dist_eq_norm]
    have hdiff : σ.vertex i - y_star = (‖baryGrad σ i‖ ^ 2)⁻¹ • baryGrad σ i := by
      simp [y_star]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hg_pos))]
    field_simp [hg_pos.ne']
  apply le_antisymm
  · rw [simplexAltitude, ← hdist_star]
    exact Metric.infDist_le_dist_of_mem hy_star_mem
  · rw [simplexAltitude]
    refine (Metric.le_infDist ⟨y_star, hy_star_mem⟩).mpr fun y hy ↦ ?_
    have hy0 := (mem_oppositeFaceAff_iff_baryCoord_eq_zero σ hd i y).mp hy
    have h1 : 1 = ⟪baryGrad σ i, σ.vertex i - y⟫ := by
      have hsub := baryCoord_sub_eq_inner σ i (σ.vertex i) y
      rwa [baryCoord_vertex_eq, hy0, sub_zero] at hsub
    have hcs : 1 ≤ ‖baryGrad σ i‖ * dist (σ.vertex i) y := by
      rw [h1, dist_eq_norm]
      exact real_inner_le_norm (baryGrad σ i) (σ.vertex i - y)
    calc ‖baryGrad σ i‖⁻¹
        = ‖baryGrad σ i‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ ‖baryGrad σ i‖⁻¹ * (‖baryGrad σ i‖ * dist (σ.vertex i) y) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hg_pos.le)
      _ = dist (σ.vertex i) y := inv_mul_cancel_left₀ hg_pos.ne' _

/-- Strict positivity of every altitude $a_i(\sigma) > 0$ (`2 ≤ d`). -/
theorem simplexAltitude_pos (hd : 2 ≤ d) (i : Fin d) :
    0 < simplexAltitude σ i := by
  rw [simplexAltitude_eq_inv_norm_baryGrad σ hd i]
  exact inv_pos.mpr (norm_pos_iff.mpr (baryGrad_ne_zero σ hd i))

/-- Exact Euclidean barycentric gradient norm $\|\nabla \beta_i\|_2 = a_i(\sigma)^{-1}$ (`2 ≤ d`).
-/
theorem norm_baryGrad_eq_inv_simplexAltitude (hd : 2 ≤ d) (i : Fin d) :
    ‖baryGrad σ i‖ = (simplexAltitude σ i)⁻¹ := by
  rw [simplexAltitude_eq_inv_norm_baryGrad σ hd i, inv_inv]

/-- Every altitude is bounded above by the maximum edge length (`2 ≤ d`). -/
theorem simplexAltitude_le_maxSimplexEdge (hd : 2 ≤ d) (i : Fin d) :
    simplexAltitude σ i ≤ maxSimplexEdge σ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by subst h0; exact absurd (congrArg Fin.val h) (by norm_num)⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  have hj_mem : σ.vertex j ∈ (oppositeFaceAff σ i : Set (Euc (d - 1))) :=
    subset_affineSpan ℝ _ ⟨j, hj, rfl⟩
  calc simplexAltitude σ i
      ≤ dist (σ.vertex i) (σ.vertex j) := Metric.infDist_le_dist_of_mem hj_mem
    _ = ‖σ.vertex i - σ.vertex j‖ := dist_eq_norm _ _
    _ ≤ maxSimplexEdge σ := norm_vertex_sub_le_maxSimplexEdge σ i j

/-- Exact cotangent stiffness identity (`eq:simplex-exact-stiffness`, L446):
$\|\nabla \tilde{g}\|_2^2 = \sum_{0 \le i < j \le d - 1} (-\langle \nabla \beta_i, \nabla \beta_j
\rangle)(g_i - g_j)^2$. -/
theorem exact_stiffness_identity (g : Fin d → ℝ) :
    ‖affineExtGrad σ g‖ ^ 2 =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2 := by
  rw [sum_lt_eq_half_double_sum
    (fun i j ↦ (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2)
    (fun i j ↦ by rw [real_inner_comm]; ring)
    (fun i ↦ by simp)]
  -- Expand `(1/2) ∑_i ∑_j (-⟪∇β_i, ∇β_j⟫)(g_i^2 - 2 g_i g_j + g_j^2)` using `∑_j ∇β_j = 0`:
  have hsum_zero : ∀ i : Fin d, ∑ j : Fin d, ⟪baryGrad σ i, baryGrad σ j⟫ = 0 := fun i ↦ by
    rw [← inner_sum, sum_baryGrad_eq_zero, inner_zero_right]
  have hsum_zero_l : ∀ j : Fin d, ∑ i : Fin d, ⟪baryGrad σ i, baryGrad σ j⟫ = 0 := fun j ↦ by
    rw [← sum_inner, sum_baryGrad_eq_zero, inner_zero_left]
  have hrhs : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (g i * g j) * ⟪baryGrad σ i, baryGrad σ j⟫ := by
    have hsplit : ∀ i j : Fin d,
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2 =
          -(g i) ^ 2 * ⟪baryGrad σ i, baryGrad σ j⟫ +
            2 * ((g i * g j) * ⟪baryGrad σ i, baryGrad σ j⟫) -
            (g j) ^ 2 * ⟪baryGrad σ i, baryGrad σ j⟫ := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin d, ∑ j : Fin d, -(g i) ^ 2 * ⟪baryGrad σ i, baryGrad σ j⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, hsum_zero i, mul_zero]
    have ht3 : ∑ i : Fin d, ∑ j : Fin d, (g j) ^ 2 * ⟪baryGrad σ i, baryGrad σ j⟫ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.mul_sum, hsum_zero_l j, mul_zero]
    have ht2 : ∑ i : Fin d, ∑ j : Fin d, 2 * ((g i * g j) * ⟪baryGrad σ i, baryGrad σ j⟫) =
        2 * ∑ i : Fin d, ∑ j : Fin d, (g i * g j) * ⟪baryGrad σ i, baryGrad σ j⟫ := by
      simp_rw [← Finset.mul_sum]
    rw [ht1, ht2, ht3]
    ring
  rw [hrhs, ← real_inner_self_eq_norm_sq]
  unfold affineExtGrad
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_smul_right]
  ring

/-- Altitude Cauchy–Schwarz gradient bound (`eq:simplex-altitude-bound`, L451):
$\|\nabla \tilde{g}\|_2^2 \le \left(\sum_i a_i(\sigma)^{-2}\right) \frac{1}{d} \sum_{i < j}
(g_i - g_j)^2$. -/
theorem altitude_stiffness_bound (hd : 2 ≤ d) (g : Fin d → ℝ) :
    ‖affineExtGrad σ g‖ ^ 2 ≤
      (∑ i : Fin d, (simplexAltitude σ i)⁻¹ ^ 2) *
        ((1 / (d : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) := by
  let g_bar : ℝ := (∑ j : Fin d, g j) / (d : ℝ)
  have hshift : affineExtGrad σ g = ∑ i : Fin d, (g i - g_bar) • baryGrad σ i := by
    unfold affineExtGrad
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_baryGrad_eq_zero, smul_zero,
      sub_zero]
  have hcs_norm : ‖affineExtGrad σ g‖ ^ 2 ≤
      (∑ i : Fin d, |g i - g_bar| * ‖baryGrad σ i‖) ^ 2 := by
    have hle : ‖affineExtGrad σ g‖ ≤ ∑ i : Fin d, |g i - g_bar| * ‖baryGrad σ i‖ := by
      rw [hshift]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs_fin : (∑ i : Fin d, |g i - g_bar| * ‖baryGrad σ i‖) ^ 2 ≤
      (∑ i : Fin d, (g i - g_bar) ^ 2) * (∑ i : Fin d, ‖baryGrad σ i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin d ↦ |g i - g_bar|) (fun i : Fin d ↦ ‖baryGrad σ i‖)
    simpa only [sq_abs] using h
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : ∑ i : Fin d, (g i - g_bar) ^ 2 =
      (1 / (d : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 := by
    rw [sum_lt_eq_half_double_sum (fun i j ↦ (g i - g j) ^ 2) (fun i j ↦ by ring) (by simp)]
    calc ∑ i : Fin d, (g i - g_bar) ^ 2
        = (1 / (2 * (d : ℝ))) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2 :=
          v3_mean_centered_sq_sum_eq hd_ne g
      _ = (1 / (d : ℝ)) * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2) := by ring
  have halt : ∑ i : Fin d, ‖baryGrad σ i‖ ^ 2 = ∑ i : Fin d, (simplexAltitude σ i)⁻¹ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [norm_baryGrad_eq_inv_simplexAltitude σ hd i]
  calc ‖affineExtGrad σ g‖ ^ 2
      ≤ (∑ i : Fin d, (g i - g_bar) ^ 2) * (∑ i : Fin d, ‖baryGrad σ i‖ ^ 2) :=
        hcs_norm.trans hcs_fin
    _ = (∑ i : Fin d, (simplexAltitude σ i)⁻¹ ^ 2) *
          ((1 / (d : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) := by
        rw [hmean, halt, mul_comm]

/-- Closed-form barycentric gradient and off-diagonal inner products on a regular $(d - 1)$-simplex
of edge length $\ell > 0$ (`2 ≤ d`). -/
theorem regular_simplex_inner_baryGrad (hd : 2 ≤ d) (hreg : IsRegularSimplex σ) :
    (∀ i j : Fin d, i ≠ j →
      -⟪baryGrad σ i, baryGrad σ j⟫ =
        (1 / ((d : ℝ) * ((d : ℝ) - 1))) * ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2) ∧
    (∀ g : Fin d → ℝ,
      ‖affineExtGrad σ g‖ ^ 2 =
        (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
          (∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) := by
  obtain ⟨ℓ, hℓ, hdist⟩ := hreg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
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
  -- Summing `hrow_expand` over `i` gives `∑_m ‖u_m‖^2 = ((d - 1) / 2) * ℓ^2` and
  -- `‖u_i‖^2 = ((d - 1) / (2 * d)) * ℓ^2`:
  have htot_u : ∑ m : Fin d, ‖u m‖ ^ 2 = (((d : ℝ) - 1) / 2) * ℓ ^ 2 := by
    have hsum2 : ∑ i : Fin d, ∑ m : Fin d, ‖u i - u m‖ ^ 2 = (d : ℝ) * (((d : ℝ) - 1) * ℓ ^ 2) := by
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
  -- Identify `baryGrad σ i = (2 / ℓ^2) • u i` by testing against the basis `basisOf i`:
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
  have halt_sum : ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 = 2 * ((d : ℝ) - 1) / ℓ ^ 2 := by
    have heach : ∀ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 =
        2 * ((d : ℝ) - 1) / ((d : ℝ) * ℓ ^ 2) := by
      intro r
      rw [← norm_baryGrad_eq_inv_simplexAltitude σ hd r, hbaryGrad_eq r, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hu_norm_sq r]
      field_simp [hℓ.ne', hd_pos.ne']
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne', hℓ.ne']
  have hoff : ∀ i j : Fin d, i ≠ j →
      -⟪baryGrad σ i, baryGrad σ j⟫ =
        (1 / ((d : ℝ) * ((d : ℝ) - 1))) * ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 := by
    intro i j hij
    rw [hbaryGrad_eq i, hbaryGrad_eq j, real_inner_smul_left, inner_smul_right,
      hu_inner i j hij, halt_sum]
    field_simp [hℓ.ne', hd_pos.ne', hd1_pos.ne']
  refine ⟨hoff, fun g ↦ ?_⟩
  rw [exact_stiffness_identity σ g]
  have hcongr : ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2 =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
        ((1 / ((d : ℝ) * ((d : ℝ) - 1))) * ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2) *
          (g i - g j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hoff i j (Finset.mem_filter.mp hj).2.ne]
  rw [hcongr]
  simp_rw [← Finset.mul_sum]

end AltitudesAndStiffness

/-! ### 6. Bundled Lemma `lem_simplex_fem_mass_grad` & 2D Triangle Cotangent Identities -/

/-- **Lemma `lem:simplex-fem-mass-grad` (Simplex Finite-Element Mass, Lumping, and Gradient
Identities, `AlexandrovSpectralPolytopes-2026.tex` L421–461)**:
on any non-degenerate Euclidean $(d - 1)$-simplex `σ : EuclideanSimplex d` (`2 ≤ d`) and vertex
function `g : Fin d → ℝ`, all first/second barycentric moments, exact mass-lumping deficit,
altitude-gradient identities, exact cotangent stiffness, and altitude Cauchy–Schwarz bounds hold
unconditionally. -/
theorem lem_simplex_fem_mass_grad {d : ℕ} (hd : 2 ≤ d) (σ : EuclideanSimplex d) (g : Fin d → ℝ) :
    (∀ i : Fin d, ∫ x in σ.carrier, baryCoord σ i x ∂volume = simplexVolume σ / (d : ℝ)) ∧
    (∀ i j : Fin d,
      ∫ x in σ.carrier, baryCoord σ i x * baryCoord σ j x ∂volume =
        ((1 + if i = j then (1 : ℝ) else 0) / ((d : ℝ) * ((d : ℝ) + 1))) * simplexVolume σ) ∧
    (∫ x in σ.carrier, affineExt σ g x ∂volume =
      (simplexVolume σ / (d : ℝ)) * ∑ i : Fin d, g i) ∧
    (∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂volume =
      (simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1))) *
        ((∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2)) ∧
    ((simplexVolume σ / ((d : ℝ) * ((d : ℝ) + 1))) * ∑ i : Fin d, (g i) ^ 2 ≤
      ∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂volume) ∧
    ((1 / (d : ℝ)) * ∑ i : Fin d, (g i) ^ 2 -
        (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
          ((∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, g i) ^ 2) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) ∧
    (∀ i : Fin d, 0 < simplexAltitude σ i ∧ ‖baryGrad σ i‖ = (simplexAltitude σ i)⁻¹) ∧
    (‖affineExtGrad σ g‖ ^ 2 =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2) ∧
    (‖affineExtGrad σ g‖ ^ 2 ≤
      (∑ i : Fin d, (simplexAltitude σ i)⁻¹ ^ 2) *
        ((1 / (d : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2)) ∧
    (IsRegularSimplex σ →
      ‖affineExtGrad σ g‖ ^ 2 =
        (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
          (∑ i : Fin d, (simplexAltitude σ i)⁻¹ ^ 2) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) :=
  ⟨integral_baryCoord σ,
    integral_baryCoord_mul σ,
    integral_affineExt σ g,
    integral_affineExt_sq σ g,
    integral_affineExt_sq_ge σ g,
    mass_lumping_deficit_identity σ g,
    fun i ↦ ⟨simplexAltitude_pos σ hd i, norm_baryGrad_eq_inv_simplexAltitude σ hd i⟩,
    exact_stiffness_identity σ g,
    altitude_stiffness_bound σ hd g,
    fun hreg ↦ (regular_simplex_inner_baryGrad σ hd hreg).2 g⟩

section TriangleCotangent2D

/-- Interior angle $\theta_k \in (0, \pi)$ at vertex $k$ of a Euclidean triangle
`σ : EuclideanSimplex 3` opposite edge $\{i, j\}$. -/
def triangleOppositeAngle (σ : EuclideanSimplex 3) (i j k : Fin 3) : ℝ :=
  InnerProductGeometry.angle (σ.vertex i - σ.vertex k) (σ.vertex j - σ.vertex k)

/-- Every interior angle of a non-degenerate Euclidean triangle lies strictly in $(0, \pi)$. -/
theorem triangleOppositeAngle_mem_Ioo (σ : EuclideanSimplex 3) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleOppositeAngle σ i j k ∈ Set.Ioo 0 Real.pi := by
  let u := σ.vertex i - σ.vertex k
  let w := σ.vertex j - σ.vertex k
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ σ.vertex k).mp σ.affineIndependent
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (σ.vertex_injective.ne hik)
  -- Non-collinearity of `u` and `w` from `AffineIndependent`:
  have hnot_smul : ∀ r : ℝ, w ≠ r • u := by
    intro r hr
    let ji : {m : Fin 3 // m ≠ k} := ⟨i, hik⟩
    let jj : {m : Fin 3 // m ≠ k} := ⟨j, hjk⟩
    have hji_ne : ji ≠ jj := fun h ↦ hij (congrArg Subtype.val h)
    have hcomb : (1 : ℝ) • (σ.vertex jj.1 -ᵥ σ.vertex k) +
        (-r) • (σ.vertex ji.1 -ᵥ σ.vertex k) = 0 := by
      change 1 • w + (-r) • u = 0
      rw [hr, one_smul, neg_smul, add_neg_cancel]
    have hnot : jj ∉ ({ji} : Finset {m : Fin 3 // m ≠ k}) := by simp [hji_ne.symm]
    have hlin2 := linearIndependent_iff'.mp hli {jj, ji}
      (fun m ↦ if m = jj then 1 else -r)
      (by
        rw [Finset.sum_insert hnot, Finset.sum_singleton]
        simp only [↓reduceIte, hji_ne]
        exact hcomb)
    have h10 := hlin2 jj (Finset.mem_insert_self _ _)
    norm_num at h10
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u w) fun h0 ↦ ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u w) fun hpi ↦ ?_⟩
  · obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
    exact hnot_smul r hr
  · obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
    exact hnot_smul r hr

theorem sin_triangleOppositeAngle_pos (σ : EuclideanSimplex 3) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < Real.sin (triangleOppositeAngle σ i j k) := by
  have hm := triangleOppositeAngle_mem_Ioo σ hij hik hjk
  exact Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2

/-- Exact Euclidean triangle area formula $\mathcal{H}^2(\sigma) = \frac{1}{2} \|v_i - v_k\|
\|v_j - v_k\| \sin \theta_k$. -/
theorem triangle_simplexVolume_eq_half_sin (σ : EuclideanSimplex 3) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    simplexVolume σ =
      (1 / 2 : ℝ) * ‖σ.vertex i - σ.vertex k‖ * ‖σ.vertex j - σ.vertex k‖ *
        Real.sin (triangleOppositeAngle σ i j k) := by
  classical
  -- Compute `simplexVolume σ` directly from `dirichletChartPDF` at `k` (`2! = 2`) and the `2 × 2`
  -- Jacobian determinant of `(u, w)` in `ℝ²`:
  let u : Euc 2 := σ.vertex i - σ.vertex k
  let w : Euc 2 := σ.vertex j - σ.vertex k
  let a : Fin 3 → ℝ := fun _ ↦ 1
  have ha : ∀ m : Fin 3, 0 < a m := fun _ ↦ one_pos
  -- Bijection `e_idx : Fin 2 ≃ {m : Fin 3 // m ≠ k}` sending `0 ↦ i`, `1 ↦ j`:
  let toSub : Fin 2 → {m : Fin 3 // m ≠ k} := fun r ↦
    if r = 0 then ⟨i, hik⟩ else ⟨j, hjk⟩
  have htoSub_inj : Function.Injective toSub := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd (congrArg Subtype.val h) hij
    · exact absurd (congrArg Subtype.val h) hij.symm
    · rfl
  have hcard_sub : Fintype.card (Fin 2) = Fintype.card {m : Fin 3 // m ≠ k} := by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  let e_idx : Fin 2 ≃ {m : Fin 3 // m ≠ k} := Equiv.ofBijective toSub
    ((Fintype.bijective_iff_injective_and_card toSub).mpr ⟨htoSub_inj, hcard_sub⟩)
  -- Linear map `M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` sending `(s, t) ↦ s • u.ofLp + t • w.ofLp`:
  let M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y ↦ y 0 • u.ofLp + y 1 • w.ofLp
      map_add' := fun x y ↦ by ext r; simp [add_smul]; ring
      map_smul' := fun c x ↦ by ext r; simp [mul_smul]; ring }
  have hM_apply : ∀ y : Fin 2 → ℝ, M y = y 0 • u.ofLp + y 1 • w.ofLp := fun _ ↦ rfl
  -- Compute `M.det = u 0 * w 1 - u 1 * w 0`:
  have hM_det : LinearMap.det M = u 0 * w 1 - u 1 * w 0 := by
    rw [← LinearMap.det_toMatrix' M, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix' M 0 0 = u 0 := by
      simpa [LinearMap.toMatrix'_apply, Pi.single_apply] using congrFun (hM_apply (Pi.single 0 1)) 0
    have h10 : LinearMap.toMatrix' M 1 0 = u 1 := by
      simpa [LinearMap.toMatrix'_apply, Pi.single_apply] using congrFun (hM_apply (Pi.single 0 1)) 1
    have h01 : LinearMap.toMatrix' M 0 1 = w 0 := by
      simpa [LinearMap.toMatrix'_apply, Pi.single_apply] using congrFun (hM_apply (Pi.single 1 1)) 0
    have h11 : LinearMap.toMatrix' M 1 1 = w 1 := by
      simpa [LinearMap.toMatrix'_apply, Pi.single_apply] using congrFun (hM_apply (Pi.single 1 1)) 1
    rw [h00, h01, h10, h11]
    ring
  -- Lagrange 2D identity `(u 0 * w 1 - u 1 * w 0)^2 = ⟪u, u⟫ * ⟪w, w⟫ - ⟪u, w⟫^2`:
  have hdet_sq : (LinearMap.det M) ^ 2 = ⟪u, u⟫ * ⟪w, w⟫ - ⟪u, w⟫ * ⟪u, w⟫ := by
    rw [hM_det]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have habs_det : |LinearMap.det M| =
      ‖u‖ * ‖w‖ * Real.sin (triangleOppositeAngle σ i j k) := by
    have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm u w
    change Real.sin (triangleOppositeAngle σ i j k) * (‖u‖ * ‖w‖) = _ at hsin
    rw [← hdet_sq, Real.sqrt_sq_eq_abs] at hsin
    linarith
  have hdet_pos : 0 < |LinearMap.det M| := by
    rw [habs_det]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hik))
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hjk))
    exact mul_pos (mul_pos hu_pos hw_pos) (sin_triangleOppositeAngle_pos σ hij hik hjk)
  have hdet_ne : LinearMap.det M ≠ 0 := abs_pos.mp hdet_pos
  -- Relate `volume (dirichletChartRegion k)` (`= 1 / 2` since `dirichletChartPDFReal = 2`) to
  -- `volume σ.openCarrier` via `M`:
  have hreg_vol : (volume : Measure ({m : Fin 3 // m ≠ k} → ℝ))
      (TauCeti.Probability.dirichletChartRegion k) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h1 := TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha k
    have hpdf : TauCeti.Probability.dirichletChartPDF a k =
        (TauCeti.Probability.dirichletChartRegion k).indicator
          (fun _ ↦ ENNReal.ofReal 2) := by
      ext x
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion k
      · rw [TauCeti.Probability.dirichletChartPDF_of_mem a hx, Set.indicator_of_mem hx]
        have hsum3 : (∑ r : Fin 3, a r) = ((2 : ℕ) + 1 : ℝ) := by norm_num [a]
        rw [hsum3, Real.Gamma_nat_eq_factorial 2]
        simp [a, Real.Gamma_one, Nat.factorial]
      · rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hx, Set.indicator_of_notMem hx]
    rw [hpdf, lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion k),
      setLIntegral_const] at h1
    have h2 : ENNReal.ofReal 2 *
        (volume : Measure ({m : Fin 3 // m ≠ k} → ℝ))
          (TauCeti.Probability.dirichletChartRegion k) =
        ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [h1, ← ENNReal.ofReal_mul zero_le_two]
      norm_num
    exact (ENNReal.mul_right_inj (by norm_num) ENNReal.ofReal_ne_top).mp h2
  -- Push `dirichletChartRegion k` through `e_idx`, `M`, `toLp`, and `+ σ.vertex k` onto
  -- `σ.openCarrier`:
  let φ_all : ({m : Fin 3 // m ≠ k} → ℝ) → Euc 2 :=
    (fun z : Euc 2 ↦ σ.vertex k + z) ∘
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ M ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e_idx.symm)
  have hφ_eq : ∀ x : {m : Fin 3 // m ≠ k} → ℝ,
      φ_all x = simplexDirichletMap σ (TauCeti.Probability.dirichletChart k x) := by
    intro x
    have hy : M (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e_idx.symm x) =
        x (e_idx 0) • u.ofLp + x (e_idx 1) • w.ofLp := by
      rw [hM_apply]
      have h0 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e_idx.symm x 0 = x (e_idx 0) := by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ)
          e_idx.symm x (e_idx 0)
      have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e_idx.symm x 1 = x (e_idx 1) := by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ)
          e_idx.symm x (e_idx 1)
      rw [h0, h1]
    have hlhs : φ_all x = σ.vertex k + (x (e_idx 0) • u + x (e_idx 1) • w) := by
      dsimp only [φ_all, Function.comp_apply]
      rw [hy]
      ext r
      rfl
    have hrhs : simplexDirichletMap σ (TauCeti.Probability.dirichletChart k x) =
        σ.vertex k + (x (e_idx 0) • u + x (e_idx 1) • w) := by
      unfold simplexDirichletMap
      rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
        TauCeti.Probability.dirichletChart_apply_self,
        ← e_idx.sum_comp (fun m ↦ x m),
        ← e_idx.sum_comp (fun m ↦ TauCeti.Probability.dirichletChart k x m.1 • σ.vertex m.1)]
      simp only [Fin.sum_univ_two, TauCeti.Probability.dirichletChart_apply_coe]
      have he0 : (e_idx 0).1 = i := rfl
      have he1 : (e_idx 1).1 = j := rfl
      rw [he0, he1]
      dsimp only [u, w]
      module
    rw [hlhs, hrhs]
  have hφ_img : φ_all '' TauCeti.Probability.dirichletChartRegion k = σ.openCarrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hφ_eq x, mem_openCarrier_iff_baryCoord_pos]
      intro m
      rw [simplexDirichletMap, baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x)]
      exact TauCeti.Probability.dirichletChart_pos hx m
    · intro hy
      have hy_pos := (mem_openCarrier_iff_baryCoord_pos σ y).mp hy
      let x : {m : Fin 3 // m ≠ k} → ℝ := fun m ↦ baryCoord σ m.1 y
      have hchart_y : TauCeti.Probability.dirichletChart k x =
          WithLp.toLp 2 (fun m : Fin 3 ↦ baryCoord σ m y) := by
        ext m
        by_cases hmk : m = k
        · subst hmk
          rw [TauCeti.Probability.dirichletChart_apply_self]
          have htot := sum_baryCoord_eq_one σ y
          rw [Fintype.sum_eq_add_sum_subtype_ne _ m] at htot
          change 1 - ∑ j : {j : Fin 3 // j ≠ m}, baryCoord σ j.1 y = baryCoord σ m y
          linarith
        · rw [TauCeti.Probability.dirichletChart_apply_of_ne k x hmk]
      have hx_reg : x ∈ TauCeti.Probability.dirichletChartRegion k := by
        rw [TauCeti.Probability.mem_dirichletChartRegion_iff]
        refine ⟨fun m ↦ hy_pos m.1, ?_⟩
        have htot := sum_baryCoord_eq_one σ y
        rw [Fintype.sum_eq_add_sum_subtype_ne _ k] at htot
        have hk_pos : 0 < baryCoord σ k y := hy_pos k
        dsimp only [x]
        linarith
      refine ⟨x, hx_reg, ?_⟩
      rw [hφ_eq x, hchart_y]
      exact sum_baryCoord_smul_vertex σ y
  -- Compute `(volume : Measure ({m // m ≠ k} → ℝ)).map φ_all`:
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ ℝ) e_idx.symm
  have hmap_M : (volume : Measure (Fin 2 → ℝ)).map M =
      ENNReal.ofReal |(LinearMap.det M)⁻¹| • (volume : Measure (Fin 2 → ℝ)) :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
  have hmp3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hmp4 := measurePreserving_add_left (volume : Measure (Euc 2)) (σ.vertex k)
  have hmap_φ : (volume : Measure ({m : Fin 3 // m ≠ k} → ℝ)).map φ_all =
      ENNReal.ofReal |(LinearMap.det M)⁻¹| • (volume : Measure (Euc 2)) := by
    dsimp only [φ_all]
    rw [← Measure.map_map (continuous_const_add _).measurable
        ((MeasurableEquiv.toLp 2 _).measurable.comp
          (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable)),
      ← Measure.map_map (MeasurableEquiv.toLp 2 _).measurable
        (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable),
      ← Measure.map_map M.continuous_of_finiteDimensional.measurable hmp1.measurable,
      hmp1.map_eq, hmap_M, Measure.map_smul _ (MeasurableEquiv.toLp 2 _).measurable.aemeasurable,
      hmp3.map_eq, Measure.map_smul _ (continuous_const_add _).aemeasurable, hmp4.map_eq]
  have hφ_inj : Function.Injective φ_all := by
    intro x₁ x₂ h
    rw [hφ_eq, hφ_eq] at h
    apply TauCeti.Probability.dirichletChart_injective k
    ext m
    have hm1 := baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x₁) m
    have hm2 := baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x₂) m
    change baryCoord σ m (simplexDirichletMap σ _) = _ at hm1 hm2
    rw [← hm1, ← hm2, h]
  have hpre_open : φ_all ⁻¹' σ.openCarrier = TauCeti.Probability.dirichletChartRegion k := by
    rw [← hφ_img]
    exact Set.preimage_image_eq _ hφ_inj
  have hvol_open : ENNReal.ofReal |(LinearMap.det M)⁻¹| *
      (volume : Measure (Euc 2)) σ.openCarrier = ENNReal.ofReal (1 / 2 : ℝ) := by
    have hm := congrArg (fun μ : Measure (Euc 2) ↦ μ σ.openCarrier) hmap_φ
    rw [Measure.map_apply
      ((continuous_const_add _).measurable.comp ((MeasurableEquiv.toLp 2 _).measurable.comp
        (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable)))
      σ.isOpen_openCarrier.measurableSet, hpre_open, hreg_vol] at hm
    simpa [smul_apply, smul_eq_mul] using hm.symm
  have hvol_eq :
      (volume : Measure (Euc 2)) σ.carrier = (volume : Measure (Euc 2)) σ.openCarrier := by
    let μ2 : Measure (Euc 2) := volume
    have hdiff : μ2 (σ.carrier \ σ.openCarrier) = 0 := σ.volume_carrier_sdiff_openCarrier
    have hlt_top : μ2 σ.carrier < ∞ := σ.isCompact_carrier.measure_lt_top
    have hsplit := measure_sdiff (μ := μ2) σ.openCarrier_subset_carrier
      σ.isOpen_openCarrier.measurableSet.nullMeasurableSet
      ((measure_mono σ.openCarrier_subset_carrier).trans_lt hlt_top).ne
    have hle : μ2 σ.carrier ≤ μ2 σ.openCarrier := by
      rw [hdiff] at hsplit
      exact tsub_eq_zero_iff_le.mp hsplit.symm
    exact le_antisymm hle (measure_mono σ.openCarrier_subset_carrier)
  have hvol_car : (volume : Measure (Euc 2)) σ.carrier = ENNReal.ofReal (simplexVolume σ) :=
    volume_carrier_eq_ofReal_simplexVolume σ
  rw [← hvol_eq, hvol_car, ← ENNReal.ofReal_mul (abs_nonneg _)] at hvol_open
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (abs_nonneg _) (simplexVolume_pos σ).le) (by norm_num)).mp hvol_open
  rw [abs_inv] at hreal
  have hvol_det : simplexVolume σ = (1 / 2 : ℝ) * |LinearMap.det M| := by
    field_simp [hdet_pos.ne'] at hreal ⊢
    linarith
  rw [hvol_det, habs_det]
  ring

/-- **Pinkall–Polthier 2D Cotangent Stiffness Formula**:
on any non-degenerate Euclidean triangle `σ : EuclideanSimplex 3` and distinct vertices
`i, j, k : Fin 3`,
$$-\mathcal{H}^2(\sigma)\,\langle \nabla \beta_i, \nabla \beta_j \rangle =
  \frac{1}{2} \cot \theta_k.$$ -/
theorem triangle_neg_area_inner_baryGrad_eq_half_cot (σ : EuclideanSimplex 3) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    -(simplexVolume σ * ⟪baryGrad σ i, baryGrad σ j⟫) =
      (1 / 2 : ℝ) * Real.cot (triangleOppositeAngle σ i j k) := by
  let u : Euc 2 := σ.vertex i - σ.vertex k
  let w : Euc 2 := σ.vertex j - σ.vertex k
  let D : ℝ := ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2
  have hsin_prod : Real.sin (triangleOppositeAngle σ i j k) * (‖u‖ * ‖w‖) = Real.sqrt D := by
    have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm u w
    simpa only [triangleOppositeAngle, real_inner_self_eq_norm_sq, sq, D] using h
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hik))
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hjk))
  have hsin_pos : 0 < Real.sin (triangleOppositeAngle σ i j k) :=
    sin_triangleOppositeAngle_pos σ hij hik hjk
  have hsqrtD_pos : 0 < Real.sqrt D := by
    rw [← hsin_prod]
    positivity
  have hD_pos : 0 < D := by
    by_contra hnp
    push Not at hnp
    rw [Real.sqrt_eq_zero_of_nonpos hnp] at hsqrtD_pos
    exact lt_irrefl 0 hsqrtD_pos
  have hD_eq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_pos.le
  -- Express `baryGrad σ i` and `baryGrad σ j` explicitly as the dual basis to `(u, w)` in `Euc 2`:
  let p_i : Euc 2 := D⁻¹ • (‖w‖ ^ 2 • u - ⟪u, w⟫ • w)
  let p_j : Euc 2 := D⁻¹ • ((-⟪u, w⟫) • u + ‖u‖ ^ 2 • w)
  let b_k := σ.affineBasis.basisOf k
  have hp_i_eq : baryGrad σ i = p_i := by
    apply ext_inner_right ℝ
    intro z
    rw [← b_k.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have hbm : b_k m = σ.vertex m.1 - σ.vertex k := by
      rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
    rw [hbm]
    have hm_ij : m.1 = i ∨ m.1 = j :=
      (by decide : ∀ m₀ i₀ j₀ k₀ : Fin 3,
        i₀ ≠ j₀ → i₀ ≠ k₀ → j₀ ≠ k₀ → m₀ ≠ k₀ → m₀ = i₀ ∨ m₀ = j₀)
        m.1 i j k hij hik hjk m.2
    rcases hm_ij with hmi | hmj
    · rw [hmi, ← baryCoord_sub_eq_inner σ i (σ.vertex i) (σ.vertex k),
        baryCoord_vertex_eq, baryCoord_vertex_ne σ hik, sub_zero]
      change 1 = ⟪p_i, u⟫
      dsimp only [p_i]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm u w]
      have hnum : ‖w‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, w⟫ * ⟪u, w⟫ = D := by dsimp [D]; ring
      rw [hnum, inv_mul_cancel₀ hD_pos.ne']
    · rw [hmj, ← baryCoord_sub_eq_inner σ i (σ.vertex j) (σ.vertex k),
        baryCoord_vertex_ne σ hij, baryCoord_vertex_ne σ hik, sub_self]
      change 0 = ⟪p_i, w⟫
      dsimp only [p_i]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
  have hp_j_eq : baryGrad σ j = p_j := by
    apply ext_inner_right ℝ
    intro z
    rw [← b_k.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have hbm : b_k m = σ.vertex m.1 - σ.vertex k := by
      rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
    rw [hbm]
    have hm_ij : m.1 = i ∨ m.1 = j :=
      (by decide : ∀ m₀ i₀ j₀ k₀ : Fin 3,
        i₀ ≠ j₀ → i₀ ≠ k₀ → j₀ ≠ k₀ → m₀ ≠ k₀ → m₀ = i₀ ∨ m₀ = j₀)
        m.1 i j k hij hik hjk m.2
    rcases hm_ij with hmi | hmj
    · rw [hmi, ← baryCoord_sub_eq_inner σ j (σ.vertex i) (σ.vertex k),
        baryCoord_vertex_ne σ hij.symm, baryCoord_vertex_ne σ hjk, sub_self]
      change 0 = ⟪p_j, u⟫
      dsimp only [p_j]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm u w]
      ring
    · rw [hmj, ← baryCoord_sub_eq_inner σ j (σ.vertex j) (σ.vertex k),
        baryCoord_vertex_eq, baryCoord_vertex_ne σ hjk, sub_zero]
      change 1 = ⟪p_j, w⟫
      dsimp only [p_j]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hnum : -⟪u, w⟫ * ⟪u, w⟫ + ‖u‖ ^ 2 * ‖w‖ ^ 2 = D := by dsimp [D]; ring
      rw [hnum, inv_mul_cancel₀ hD_pos.ne']
  -- Compute `⟪baryGrad σ i, baryGrad σ j⟫ = -⟪u, w⟫ / D`:
  have hinner_ij : ⟪baryGrad σ i, baryGrad σ j⟫ = -⟪u, w⟫ / D := by
    have hpu : ⟪p_i, u⟫ = 1 := by
      rw [← hp_i_eq, ← baryCoord_sub_eq_inner σ i (σ.vertex i) (σ.vertex k),
        baryCoord_vertex_eq, baryCoord_vertex_ne σ hik, sub_zero]
    have hpw : ⟪p_i, w⟫ = 0 := by
      rw [← hp_i_eq, ← baryCoord_sub_eq_inner σ i (σ.vertex j) (σ.vertex k),
        baryCoord_vertex_ne σ hij, baryCoord_vertex_ne σ hik, sub_self]
    rw [hp_i_eq, hp_j_eq]
    dsimp only [p_j]
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hpu, hpw]
    ring
  have hcos : ⟪u, w⟫ = Real.cos (triangleOppositeAngle σ i j k) * (‖u‖ * ‖w‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm u w).symm
  rw [triangle_simplexVolume_eq_half_sin σ hij hik hjk, hinner_ij, Real.cot_eq_cos_div_sin,
    ← hD_eq, hcos]
  have hvol_rw : (1 / 2 : ℝ) * ‖u‖ * ‖w‖ * Real.sin (triangleOppositeAngle σ i j k) =
      (1 / 2 : ℝ) * Real.sqrt D := by
    calc (1 / 2 : ℝ) * ‖u‖ * ‖w‖ * Real.sin (triangleOppositeAngle σ i j k)
        = (1 / 2 : ℝ) * (Real.sin (triangleOppositeAngle σ i j k) * (‖u‖ * ‖w‖)) := by ring
      _ = (1 / 2 : ℝ) * Real.sqrt D := by rw [hsin_prod]
  change -(((1 / 2 : ℝ) * ‖u‖ * ‖w‖ * Real.sin (triangleOppositeAngle σ i j k)) * _) = _
  rw [hvol_rw, ← hsin_prod]
  field_simp [hu_pos.ne', hw_pos.ne', hsin_pos.ne']

/-- Exact 2D altitude-trace cotangent identity (`AlexandrovSpectralPolytopes-2026.tex` L764):
$$\mathcal{H}^2(\sigma) \sum_{r=0}^2 a_r(\sigma)^{-2} = \cot \theta_0 + \cot \theta_1 +
\cot \theta_2.$$ -/
theorem triangle_area_sum_inv_altitude_sq_eq_sum_cot (σ : EuclideanSimplex 3) :
    simplexVolume σ * (∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2) =
      Real.cot (triangleOppositeAngle σ 1 2 0) +
        Real.cot (triangleOppositeAngle σ 0 2 1) +
        Real.cot (triangleOppositeAngle σ 0 1 2) := by
  have hd : 2 ≤ 3 := by norm_num
  simp_rw [← norm_baryGrad_eq_inv_simplexAltitude σ hd, ← real_inner_self_eq_norm_sq]
  have h012 : baryGrad σ 0 + baryGrad σ 1 + baryGrad σ 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_baryGrad_eq_zero σ
  have hsum_inner : ∑ r : Fin 3, ⟪baryGrad σ r, baryGrad σ r⟫ =
      -2 * (⟪baryGrad σ 1, baryGrad σ 2⟫ + ⟪baryGrad σ 0, baryGrad σ 2⟫ +
        ⟪baryGrad σ 0, baryGrad σ 1⟫) := by
    rw [Fin.sum_univ_three]
    have h0 : ⟪baryGrad σ 0, baryGrad σ 0⟫ + ⟪baryGrad σ 0, baryGrad σ 1⟫ +
        ⟪baryGrad σ 0, baryGrad σ 2⟫ = 0 := by
      have := congrArg (fun v ↦ ⟪baryGrad σ 0, v⟫) h012
      simpa [inner_add_right, add_assoc] using this
    have h1 : ⟪baryGrad σ 1, baryGrad σ 0⟫ + ⟪baryGrad σ 1, baryGrad σ 1⟫ +
        ⟪baryGrad σ 1, baryGrad σ 2⟫ = 0 := by
      have := congrArg (fun v ↦ ⟪baryGrad σ 1, v⟫) h012
      simpa [inner_add_right, add_assoc] using this
    have h2 : ⟪baryGrad σ 2, baryGrad σ 0⟫ + ⟪baryGrad σ 2, baryGrad σ 1⟫ +
        ⟪baryGrad σ 2, baryGrad σ 2⟫ = 0 := by
      have := congrArg (fun v ↦ ⟪baryGrad σ 2, v⟫) h012
      simpa [inner_add_right, add_assoc] using this
    rw [real_inner_comm (baryGrad σ 0) (baryGrad σ 1)] at h1
    rw [real_inner_comm (baryGrad σ 0) (baryGrad σ 2),
      real_inner_comm (baryGrad σ 1) (baryGrad σ 2)] at h2
    linarith
  have hc0 := triangle_neg_area_inner_baryGrad_eq_half_cot σ
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  have hc1 := triangle_neg_area_inner_baryGrad_eq_half_cot σ
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
  have hc2 := triangle_neg_area_inner_baryGrad_eq_half_cot σ
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  rw [hsum_inner]
  linarith

/-- Bobenko–Springborn Delaunay non-negativity helper: if $\alpha, \beta \in (0, \pi)$ satisfy
$\alpha + \beta \le \pi$, then $\cot \alpha + \cot \beta \ge 0$. -/
theorem cot_add_cot_nonneg_of_add_le_pi {α β : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi)
    (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hsum : α + β ≤ Real.pi) :
    0 ≤ Real.cot α + Real.cot β := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi
  have hssum : 0 ≤ Real.sin (α + β) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg hα0.le hβ0.le) hsum
  have hid : Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]
    field_simp [hsα.ne', hsβ.ne']
    ring
  rw [hid]
  exact div_nonneg hssum (mul_pos hsα hsβ).le

end TriangleCotangent2D

end RoughRicciPolytopes

end
