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
public import RoughRicciPolytopes.Spectral.CheegerMixingAndChung
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Continuum $\Theta(1)$ Spectral Gap and $\Theta(d^5)$ Discrete Loss on the Unit Hypercube $Q_d$

For every dimension $d \ge 3$, this module formalizes `AlexandrovSpectralPolytopes-2026.tex`
Proposition `prop:hypercube-d5-loss` (L808–869) and §5.1 hypercube geometry (L2272–2279) on the
unit hypercube $Q_d = [0, 1]^d \subset \mathbb{R}^d$ (`unitHypercube d hd`):

1. **Explicit Unit Hypercube Geometry (`unitHypercube d hd`)**:
   - $2^d$ vertices (`unitVertexEquiv`), $1$-skeleton graph isomorphism `unitHypercubeGraphIso`
     to `Hypercube d` (`[-1, 1]^d`, compatible with `Cube3` and `Hypercube4`), combinatorial
     diameter $\Delta(Q_d) = d$, $2d$ unit-area facets (`unitFacetEquiv`), surface area
     $\mathcal{H}^{d-1}(\partial Q_d) = 2d$, and exact intrinsic boundary and vertex diameters
     $D_{\partial Q_d} = D_V(Q_d) = \sqrt{d + 2}$.
2. **Dimension-Free Continuum Boundary Spectral Gap Sandwich
   (`thm_hypercube_boundary_lambda1_sandwich`)**:
   $$\frac{1}{\frac{8}{9} + \pi^{-2}} \le \lambda_1(\partial Q_d, d_{\partial Q_d}, \mu)
     \le \frac{12(d - 1)}{d + 2} < 12.$$
3. **$\operatorname{Aut}(Q_d)$-Averaged Kuhn Pulling Triangulation & $\Theta(d^5)$ Loss
   (`kuhnPullingTriangulation`, `prop_hypercube_d5_loss`)**:
   - Exact $\bar{m}_{\mathrm{bar}}(\{v\}) = 2^{-d}$,
     $\bar{c}_{uv} = \frac{(d - 1)(d^2 - 1)}{3 \cdot 2^d}$,
     $M_{\mathrm{deg}}(Q_d) = \frac{d(d - 1)(d^2 - 1)}{3}$,
     $\lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}}) = \frac{2(d - 1)(d^2 - 1)}{3}$,
     and $\gamma(K_{\mathrm{std}}) = \gamma(K_{\mathrm{RW}}) = \frac{2}{d}$;
   - Unweighted cut-loss bound vs. exact edge-isoperimetry $|\partial_{E(Q_d)} S| \ge |S|$, and
     exact $\Theta(d^5)$ gap ratio $\frac{2(d - 1)(d^2 - 1)(d + 1)(d + 2)}{3\pi^2}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace intervalIntegral
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace Interval

namespace RoughRicciPolytopes

/-! ### 0. Pre-Verified `T0` Algebraic & Benchmark Helper Lemmas -/

-- tier: T0
theorem v3_hypercube_rayleigh_const {d : ℝ} (hd : 3 ≤ d) :
    2 * (d - 1) / (2 * (1 / 4) + 2 * (d - 1) * (1 / 12)) =
      12 * (d - 1) / (d + 2) := by
  have hd2 : d + 2 ≠ 0 := by linarith
  have hden : (2 : ℝ) * (1 / 4) + 2 * (d - 1) * (1 / 12) ≠ 0 := by linarith
  rw [div_eq_div_iff hden hd2]
  ring

-- tier: T0
theorem v3_hypercube_upper_lt_twelve {d : ℝ} (hd : 3 ≤ d) :
    12 * (d - 1) / (d + 2) < 12 := by
  field_simp
  linarith

-- tier: T0
theorem v3_hypercube_gap_std_inv {d : ℝ} (hd : 0 < d) : 0 < 2 / d := by
  positivity

-- tier: T0
theorem hypercube_kuhn_conductance_d3 :
    ((3 : ℝ) - 1) * ((3 : ℝ) ^ 2 - 1) / (6 * (2 : ℝ) ^ (3 - 1)) = 2 / 3 := by
  norm_num

-- tier: T0
theorem hypercube_kuhn_conductance_d4 :
    ((4 : ℝ) - 1) * ((4 : ℝ) ^ 2 - 1) / (6 * (2 : ℝ) ^ (4 - 1)) = 15 / 16 := by
  norm_num

-- tier: T0
theorem hypercube_kuhn_gap_d3 :
    (2 : ℝ) * (3 - 1) * (3 ^ 2 - 1) / 3 = 32 / 3 := by
  norm_num

-- tier: T0
theorem hypercube_kuhn_gap_d4 :
    (2 : ℝ) * (4 - 1) * (4 ^ 2 - 1) / 3 = 30 := by
  norm_num

-- tier: T0
theorem v3_hypercube_mdeg_d3 : (3 : ℝ) * (3 - 1) * (3 ^ 2 - 1) / 3 = 16 := by
  norm_num

-- tier: T0
theorem v3_hypercube_mdeg_d4 : (4 : ℝ) * (4 - 1) * (4 ^ 2 - 1) / 3 = 60 := by
  norm_num

-- tier: T0
theorem v3_hypercube_gap_std_d3 : ((32 : ℝ) / 3) / 16 = 2 / 3 := by
  field_simp
  norm_num

-- tier: T0
theorem v3_hypercube_gap_std_d4 : (30 : ℝ) / 60 = 1 / 2 := by
  norm_num

-- tier: T0
theorem v3_hypercube_diam_sq_d3 : (3 : ℝ) + 2 = 5 := by
  norm_num

-- tier: T0
theorem v3_hypercube_diam_sq_d4 : (4 : ℝ) + 2 = 6 := by
  norm_num

-- tier: T0
theorem v3_hypercube_cspec_d3 : (16 : ℝ) * 5 = 80 := by
  norm_num

-- tier: T0
theorem v3_hypercube_cspec_d4 : (60 : ℝ) * 6 = 360 := by
  norm_num

-- tier: T0
theorem v3_hypercube_cut_factor_d3 :
    (2 : ℝ) * (3 - 1) * (3 ^ 2 - 1) * (3 + 1) * (3 + 2) / 3 = 640 / 3 := by
  norm_num

-- tier: T0
theorem v3_hypercube_cut_factor_d4 :
    (2 : ℝ) * (4 - 1) * (4 ^ 2 - 1) * (4 + 1) * (4 + 2) / 3 = 900 := by
  norm_num

-- tier: T0
theorem v3_hypercube_v_count_d3 : 2 ^ 3 = 8 := by
  norm_num

-- tier: T0
theorem v3_hypercube_v_count_d4 : 2 ^ 4 = 16 := by
  norm_num

-- tier: T0
theorem v3_hypercube_v_count_d5 : 2 ^ 5 = 32 := by
  norm_num

-- tier: T0
theorem cube_three_stretch_sq : (Real.sqrt 2) ^ 2 = 2 := by
  norm_cast
  simp

-- tier: T0
theorem cube_three_diam_lt : Real.sqrt 3 < Real.sqrt 5 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 1. Unit Hypercube `unitHypercube d hd` (`[0, 1]^d`), Facets & Boundary Diameter -/

/-- Standard coordinate basis vector `e_i ∈ Euc m`. -/
def eucBasis {m : ℕ} (i : Fin m) : Euc m :=
  WithLp.toLp 2 (fun j : Fin m ↦ if j = i then (1 : ℝ) else 0)

@[simp]
theorem eucBasis_apply {m : ℕ} (i j : Fin m) :
    eucBasis i j = if j = i then (1 : ℝ) else 0 :=
  rfl

theorem norm_eucBasis {m : ℕ} (i : Fin m) : ‖eucBasis i‖ = 1 := by
  have hsq : ‖eucBasis i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin m, ‖eucBasis i j‖ ^ 2 = if j = i then 1 else 0 := fun j ↦ by
      rw [eucBasis_apply, Real.norm_eq_abs, sq_abs]
      by_cases hj : j = i <;> simp [hj]
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (eucBasis i)]

theorem inner_eucBasis_left {m : ℕ} (i : Fin m) (x : Euc m) :
    ⟪eucBasis i, x⟫ = x i := by
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin m, ⟪eucBasis i j, x j⟫ = if j = i then x j else 0 := fun j ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real, eucBasis_apply]
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hterm]
  simp

/-- Binary corner `(0/1, ..., 0/1) ∈ Euc d` indexed by `σ : Fin d → Bool`. -/
def unitCorner {d : ℕ} (σ : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d ↦ if σ i then (1 : ℝ) else (0 : ℝ))

@[simp]
theorem unitCorner_apply {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    unitCorner σ i = if σ i then (1 : ℝ) else (0 : ℝ) :=
  rfl

theorem injective_unitCorner (d : ℕ) : Function.Injective (unitCorner (d := d)) := by
  intro σ₁ σ₂ h
  ext i
  have hi := congrArg (· i) h
  simp only [unitCorner_apply] at hi
  cases h₁ : σ₁ i <;> cases h₂ : σ₂ i <;> simp_all

/-- All-ones vector `(1, ..., 1) ∈ Euc d`. -/
def eucOnes (d : ℕ) : Euc d :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

@[simp]
theorem eucOnes_apply (d : ℕ) (i : Fin d) : eucOnes d i = 1 :=
  rfl

/-- Affine map `y ↦ (1/2) • (y + 1)` sending `[-1, 1]^d` (`Hypercube d`) onto `[0, 1]^d`. -/
def signedToUnitAffine (d : ℕ) : Euc d →ᵃ[ℝ] Euc d :=
  (1 / 2 : ℝ) • AffineMap.id ℝ (Euc d) +
    AffineMap.const ℝ (Euc d) ((1 / 2 : ℝ) • eucOnes d)

/-- Inverse affine map `x ↦ 2 • x - 1` sending `[0, 1]^d` onto `[-1, 1]^d`. -/
def unitToSignedAffine (d : ℕ) : Euc d →ᵃ[ℝ] Euc d :=
  (2 : ℝ) • AffineMap.id ℝ (Euc d) - AffineMap.const ℝ (Euc d) (eucOnes d)

theorem signedToUnitAffine_apply {d : ℕ} (y : Euc d) (i : Fin d) :
    signedToUnitAffine d y i = (1 / 2 : ℝ) * y i + 1 / 2 := by
  change ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • eucOnes d) i = _
  simp [PiLp.add_apply, PiLp.smul_apply]

theorem unitToSignedAffine_apply {d : ℕ} (x : Euc d) (i : Fin d) :
    unitToSignedAffine d x i = 2 * x i - 1 := by
  change ((2 : ℝ) • x - eucOnes d) i = _
  simp [PiLp.sub_apply, PiLp.smul_apply]

/-- Finite corner set `{0, 1}^d` in `Euc d`. -/
def unitPts (d : ℕ) : Finset (Euc d) :=
  Finset.univ.image unitCorner

/-- Closed unit box `[0, 1]^m ⊆ Euc m`. -/
def unitBox (m : ℕ) : Set (Euc m) :=
  {x : Euc m | ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Open unit box `(0, 1)^m ⊆ Euc m`. -/
def openUnitBox (m : ℕ) : Set (Euc m) :=
  {x : Euc m | ∀ i : Fin m, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem isClosed_unitBox (m : ℕ) : IsClosed (unitBox m) := by
  have heq : unitBox m = ⋂ i : Fin m, (fun x : Euc m ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp [unitBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem isOpen_openUnitBox (m : ℕ) : IsOpen (openUnitBox m) := by
  have heq : openUnitBox m = ⋂ i : Fin m, (fun x : Euc m ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [openUnitBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

theorem convex_unitBox (m : ℕ) : Convex ℝ (unitBox m) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
  exact (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab

theorem interior_unitBox_eq (m : ℕ) : interior (unitBox m) = openUnitBox m := by
  apply Subset.antisymm
  · intro x hx i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have h_plus : x + δ • eucBasis i ∈ unitBox m := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eucBasis, mul_one,
        Real.norm_eq_abs, abs_of_pos hδ]
      exact half_lt_self hr
    have h_minus : x - δ • eucBasis i ∈ unitBox m := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_eucBasis,
        mul_one, Real.norm_eq_abs, abs_of_pos hδ]
      exact half_lt_self hr
    have hp : (x + δ • eucBasis i) i ≤ 1 := (h_plus i).2
    have hm : 0 ≤ (x - δ • eucBasis i) i := (h_minus i).1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, eucBasis_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at hp hm
    exact ⟨by linarith, by linarith⟩
  · exact interior_maximal (fun _ hx i ↦ Ioo_subset_Icc_self (hx i)) (isOpen_openUnitBox m)

theorem frontier_unitBox_eq (m : ℕ) :
    frontier (unitBox m) =
      {x : Euc m | x ∈ unitBox m ∧ ∃ i : Fin m, x i = 0 ∨ x i = 1} := by
  rw [frontier, (isClosed_unitBox m).closure_eq, interior_unitBox_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, ⟨i, hi⟩⟩ ↦ ⟨hx, fun hoo ↦ ?_⟩⟩
  · by_contra hall
    push Not at hall
    apply hnot
    intro i
    exact ⟨lt_of_le_of_ne (hx i).1 (hall i).1.symm, lt_of_le_of_ne (hx i).2 (hall i).2⟩
  · rcases hi with h0 | h1
    · linarith [(hoo i).1]
    · linarith [(hoo i).2]

theorem volume_unitBox (m : ℕ) : (volume : Measure (Euc m)) (unitBox m) = 1 := by
  have hpre : unitBox m = WithLp.ofLp ⁻¹' Set.Icc (0 : Fin m → ℝ) 1 := by
    ext x
    simp only [unitBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, forall_and]
  have hm_pi : MeasurableSet (Set.Icc (0 : Fin m → ℝ) 1) := isClosed_Icc.measurableSet
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage hm_pi.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

theorem volume_openUnitBox (m : ℕ) : (volume : Measure (Euc m)) (openUnitBox m) = 1 := by
  rw [← interior_unitBox_eq]
  have h1 := (convex_unitBox m).restrict_eq_restrict_interior (volume : Measure (Euc m))
  have ha := Measure.ext_iff.mp h1 Set.univ MeasurableSet.univ
  simpa only [Measure.restrict_apply_univ, volume_unitBox] using ha.symm

theorem convexHull_unitPts_eq (d : ℕ) :
    convexHull ℝ (unitPts d : Set (Euc d)) = unitBox d := by
  have hcorner : ∀ σ : Fin d → Bool, signedToUnitAffine d (cubeCorner σ) = unitCorner σ := by
    intro σ
    ext i
    rw [signedToUnitAffine_apply, cubeCorner_apply, unitCorner_apply]
    cases σ i <;> norm_num
  have himg_pts : (unitPts d : Set (Euc d)) =
      signedToUnitAffine d '' (cubePts d : Set (Euc d)) := by
    ext x
    simp only [unitPts, cubePts, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨cubeCorner σ, ⟨σ, rfl⟩, hcorner σ⟩
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (hcorner σ).symm⟩
  rw [himg_pts, ← AffineMap.image_convexHull, convexHull_cubePts_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [signedToUnitAffine_apply]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · intro hx
    refine ⟨unitToSignedAffine d x, fun i ↦ ?_, ?_⟩
    · rw [unitToSignedAffine_apply]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · ext i
      rw [signedToUnitAffine_apply, unitToSignedAffine_apply]
      ring

/-- **Unit $d$-Hypercube (`unitHypercube d hd`)**: $Q_d = [0, 1]^d \subset \mathbb{R}^d$ for
$d \ge 3$ (`AlexandrovSpectralPolytopes-2026.tex` L809, L2273). -/
def unitHypercube (d : ℕ) (_hd : 3 ≤ d) : ConvexPolytope d where
  carrier := unitBox d
  pts := unitPts d
  carrier_eq_convexHull := (convexHull_unitPts_eq d).symm
  interior_nonempty := ⟨(1 / 2 : ℝ) • eucOnes d, by
    rw [interior_unitBox_eq]
    intro i
    simp only [PiLp.smul_apply, eucOnes_apply, smul_eq_mul, mul_one, Set.mem_Ioo]
    norm_num⟩

theorem isExposed_unitCorner (d : ℕ) (hd : 3 ≤ d) (σ : Fin d → Bool) :
    IsExposed ℝ (unitHypercube d hd).carrier {unitCorner σ} := by
  intro _
  let w : Euc d := WithLp.toLp 2 (fun i : Fin d ↦ if σ i then (1 : ℝ) else (-1 : ℝ))
  refine ⟨innerSL ℝ w, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, innerSL_apply_apply, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    refine ⟨fun i ↦ by simp only [unitCorner_apply]; split_ifs <;> constructor <;> norm_num,
      fun z hz ↦ ?_⟩
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real, unitCorner_apply, w]
    split_ifs <;> linarith [(hz i).1, (hz i).2]
  · rintro ⟨hx, hmax⟩
    have hc_mem : unitCorner σ ∈ (unitHypercube d hd).carrier := fun i ↦ by
      simp only [unitCorner_apply]; split_ifs <;> constructor <;> norm_num
    have hge := hmax (unitCorner σ) hc_mem
    rw [PiLp.inner_apply, PiLp.inner_apply] at hge
    have hterm_le (i : Fin d) : w i * x i ≤ w i * unitCorner σ i := by
      simp only [unitCorner_apply, w]
      split_ifs <;> linarith [(hx i).1, (hx i).2]
    have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        w i * x i = w i * unitCorner σ i := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j, hj, hne⟩ := hnot
      have hlt : ∑ i : Fin d, w i * x i < ∑ i : Fin d, w i * unitCorner σ i :=
        Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, hj, lt_of_le_of_ne (hterm_le j) hne⟩
      simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm (x _),
        mul_comm (unitCorner σ _)] at hge
      linarith
    ext i
    have hi := hall_eq i (Finset.mem_univ i)
    simp only [unitCorner_apply, w] at hi ⊢
    split_ifs at hi ⊢ <;> linarith

theorem unitHypercube_vertices_eq_range (d : ℕ) (hd : 3 ≤ d) :
    (unitHypercube d hd).vertices = Set.range (unitCorner (d := d)) := by
  apply Subset.antisymm
  · intro x hx
    have hsub : (unitHypercube d hd).vertices ⊆ (unitPts d : Set (Euc d)) := by
      rw [ConvexPolytope.vertices, (unitHypercube d hd).carrier_eq_convexHull]
      exact extremePoints_convexHull_subset
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
    exact ⟨σ, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    exact isExtreme_singleton.mp (isExposed_unitCorner d hd σ).isExtreme

/-- Canonical bijection `(Fin d → Bool) ≃ (unitHypercube d hd).Vertex`. -/
def unitVertexEquiv (d : ℕ) (hd : 3 ≤ d) : (Fin d → Bool) ≃ (unitHypercube d hd).Vertex :=
  Equiv.ofBijective
    (fun σ ↦ ⟨unitCorner σ,
      isExtreme_singleton.mp (isExposed_unitCorner d hd σ).isExtreme⟩)
    ⟨fun _ _ h ↦ injective_unitCorner d (congrArg Subtype.val h),
     fun v ↦ by
       have hv : v.1 ∈ Set.range (unitCorner (d := d)) :=
         unitHypercube_vertices_eq_range d hd ▸ v.2
       obtain ⟨σ, hσ⟩ := hv
       exact ⟨σ, Subtype.ext hσ⟩⟩

@[simp]
theorem coe_unitVertexEquiv (d : ℕ) (hd : 3 ≤ d) (σ : Fin d → Bool) :
    (unitVertexEquiv d hd σ : Euc d) = unitCorner σ :=
  rfl

theorem unitHypercube_card_vertex (d : ℕ) (hd : 3 ≤ d) :
    Fintype.card (unitHypercube d hd).Vertex = 2 ^ d := by
  rw [← Fintype.card_congr (unitVertexEquiv d hd)]
  simp

/-- Adjacency in `(unitHypercube d hd).oneSkeleton` holds iff Hamming distance is `1`. -/
theorem unitHypercube_adj_iff_card_diff_eq_one (d : ℕ) (hd : 3 ≤ d) (σ₁ σ₂ : Fin d → Bool) :
    (unitHypercube d hd).oneSkeleton.Adj (unitVertexEquiv d hd σ₁) (unitVertexEquiv d hd σ₂) ↔
      (boolDiffFinset σ₁ σ₂).card = 1 := by
  constructor
  · intro hadj
    have hne_σ : σ₁ ≠ σ₂ := fun h ↦ hadj.1 (congrArg (unitVertexEquiv d hd) h)
    have hpos : 0 < (boolDiffFinset σ₁ σ₂).card := by
      rw [Finset.card_pos]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne_σ
      ext i
      by_contra hi
      have : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    by_contra hne1
    obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (boolDiffFinset σ₁ σ₂).card)
    have hdiff₁ : σ₁ i₁ ≠ σ₂ i₁ := (Finset.mem_filter.mp hi₁).2
    have hdiff₂ : σ₁ i₂ ≠ σ₂ i₂ := (Finset.mem_filter.mp hi₂).2
    let τ₁ : Fin d → Bool := Function.update σ₁ i₁ (σ₂ i₁)
    let τ₂ : Fin d → Bool := fun i ↦ if i = i₁ then σ₁ i₁ else σ₂ i
    let m : Euc d := (1 / 2 : ℝ) • unitCorner σ₁ + (1 / 2 : ℝ) • unitCorner σ₂
    have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hm_seg : m ∈ segment ℝ (unitVertexEquiv d hd σ₁).1 (unitVertexEquiv d hd σ₂).1 :=
      ⟨1 / 2, 1 / 2, by positivity, by positivity, hhalf_sum, rfl⟩
    have hm_open : m ∈ openSegment ℝ (unitCorner τ₁) (unitCorner τ₂) := by
      refine ⟨1 / 2, 1 / 2, by positivity, by positivity, hhalf_sum, ?_⟩
      ext i
      change (1 / 2 : ℝ) * unitCorner τ₁ i + (1 / 2 : ℝ) * unitCorner τ₂ i =
        (1 / 2 : ℝ) * unitCorner σ₁ i + (1 / 2 : ℝ) * unitCorner σ₂ i
      by_cases hi : i = i₁
      · subst i
        simp only [τ₁, τ₂, unitCorner_apply, Function.update_self, ↓reduceIte]
        ring
      · simp [τ₁, τ₂, hi]
    have hτ₁_seg : unitCorner τ₁ ∈
        segment ℝ (unitVertexEquiv d hd σ₁).1 (unitVertexEquiv d hd σ₂).1 :=
      hadj.2.isExtreme.left_mem_of_mem_openSegment
        (unitVertexEquiv d hd τ₁).2.1 (unitVertexEquiv d hd τ₂).2.1 hm_seg hm_open
    have hτ₁_inter : unitCorner τ₁ ∈ (unitHypercube d hd).vertices ∩
        segment ℝ (unitVertexEquiv d hd σ₁).1 (unitVertexEquiv d hd σ₂).1 :=
      ⟨(unitVertexEquiv d hd τ₁).2, hτ₁_seg⟩
    rw [(unitHypercube d hd).vertices_inter_edge hadj] at hτ₁_inter
    rcases hτ₁_inter with h1 | h2
    · have hτ₁_eq : τ₁ = σ₁ := injective_unitCorner d h1
      have := congrArg (· i₁) hτ₁_eq
      simp only [τ₁, Function.update_self] at this
      exact hdiff₁ this.symm
    · have hτ₁_eq : τ₁ = σ₂ := injective_unitCorner d h2
      have := congrArg (· i₂) hτ₁_eq
      simp only [τ₁, Function.update_of_ne hi₁₂.symm] at this
      exact hdiff₂ this
  · intro hcard1
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hi₀_mem : i₀ ∈ boolDiffFinset σ₁ σ₂ := hi₀_eq ▸ Finset.mem_singleton_self i₀
    have hdiff₀ : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hsame (i : Fin d) (hi : i ≠ i₀) : σ₁ i = σ₂ i := by
      by_contra hne
      have hm : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hi₀_eq] at hm
      exact hi (Finset.mem_singleton.mp hm)
    refine ⟨fun heq ↦ hdiff₀ (congrArg (· i₀) ((unitVertexEquiv d hd).injective heq)), ?_⟩
    intro _
    let w : Euc d := WithLp.toLp 2 fun i : Fin d ↦
      if i = i₀ then 0 else if σ₁ i then (1 : ℝ) else (-1 : ℝ)
    refine ⟨innerSL ℝ w, ?_⟩
    ext x
    simp only [innerSL_apply_apply, Set.mem_ofPred_eq]
    constructor
    · intro hx_seg
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_seg
      refine ⟨(unitHypercube d hd).convex (unitVertexEquiv d hd σ₁).2.1
        (unitVertexEquiv d hd σ₂).2.1 ha hb hab, fun z hz ↦ ?_⟩
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, coe_unitVertexEquiv, unitCorner_apply, w]
      by_cases hi : i = i₀
      · simp [hi]
      · rw [ite_eq_right hi, hsame i hi]
        cases σ₂ i <;> simp <;> nlinarith [(hz i).1, (hz i).2]
    · rintro ⟨hx, hmax⟩
      have h1_mem : unitCorner σ₁ ∈ (unitHypercube d hd).carrier :=
        (unitVertexEquiv d hd σ₁).2.1
      have hge := hmax (unitCorner σ₁) h1_mem
      rw [PiLp.inner_apply, PiLp.inner_apply] at hge
      have hterm_le (i : Fin d) : w i * x i ≤ w i * unitCorner σ₁ i := by
        simp only [unitCorner_apply, w]
        by_cases hi : i = i₀
        · simp [hi]
        · rw [ite_eq_right hi]
          cases σ₁ i <;> simp <;> linarith [(hx i).1, (hx i).2]
      have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          w i * x i = w i * unitCorner σ₁ i := by
        by_contra hnot
        push Not at hnot
        obtain ⟨j, hj, hne⟩ := hnot
        have hlt : ∑ i : Fin d, w i * x i < ∑ i : Fin d, w i * unitCorner σ₁ i :=
          Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, hj, lt_of_le_of_ne (hterm_le j) hne⟩
        simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm (x _),
          mul_comm (unitCorner σ₁ _)] at hge
        linarith
      have hcoord_other (i : Fin d) (hi : i ≠ i₀) : x i = unitCorner σ₁ i := by
        have h_eq := hall_eq i (Finset.mem_univ i)
        have hw_apply : w i = if σ₁ i then (1 : ℝ) else (-1 : ℝ) := by simp [w, hi]
        rw [hw_apply, unitCorner_apply] at h_eq
        rw [unitCorner_apply]
        cases hσ : σ₁ i <;> simp [hσ] at h_eq ⊢ <;> linarith
      cases hσ₁ : σ₁ i₀
      · have hσ₂ : σ₂ i₀ = true := by cases h2 : σ₂ i₀ <;> simp_all
        refine ⟨1 - x i₀, x i₀, by linarith [(hx i₀).2], (hx i₀).1, by ring, ?_⟩
        ext i
        change (1 - x i₀) * unitCorner σ₁ i + x i₀ * unitCorner σ₂ i = x i
        by_cases hi : i = i₀
        · subst hi; simp [unitCorner_apply, hσ₁, hσ₂]
        · rw [hcoord_other i hi, unitCorner_apply, unitCorner_apply, hsame i hi]; ring
      · have hσ₂ : σ₂ i₀ = false := by cases h2 : σ₂ i₀ <;> simp_all
        refine ⟨x i₀, 1 - x i₀, (hx i₀).1, by linarith [(hx i₀).2], by ring, ?_⟩
        ext i
        change x i₀ * unitCorner σ₁ i + (1 - x i₀) * unitCorner σ₂ i = x i
        by_cases hi : i = i₀
        · subst hi; simp [unitCorner_apply, hσ₁, hσ₂]
        · rw [hcoord_other i hi, unitCorner_apply, unitCorner_apply, hsame i hi]; ring

/-- Explicit $1$-skeleton graph isomorphism `(unitHypercube d hd).oneSkeleton ≃g
(Hypercube d (by omega)).oneSkeleton` (`Cube3` at $d = 3$, `Hypercube4` at $d = 4$). -/
def unitHypercubeGraphIso (d : ℕ) (hd : 3 ≤ d) :
    (unitHypercube d hd).oneSkeleton ≃g (Hypercube d (by omega)).oneSkeleton where
  toEquiv := (unitVertexEquiv d hd).symm.trans (cubeVertexEquiv d (by omega))
  map_rel_iff' := by
    intro u v
    let σ₁ := (unitVertexEquiv d hd).symm u
    let σ₂ := (unitVertexEquiv d hd).symm v
    have hu : u = unitVertexEquiv d hd σ₁ := ((unitVertexEquiv d hd).apply_symm_apply u).symm
    have hv : v = unitVertexEquiv d hd σ₂ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
    change (Hypercube d (by omega)).oneSkeleton.Adj
        (cubeVertexEquiv d (by omega) σ₁) (cubeVertexEquiv d (by omega) σ₂) ↔
      (unitHypercube d hd).oneSkeleton.Adj u v
    rw [hu, hv, hypercube_adj_iff_card_diff_eq_one d (by omega),
      unitHypercube_adj_iff_card_diff_eq_one d hd]

private theorem graphIso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) :
    G.edist u v = H.edist (φ u) (φ v) := by
  apply le_antisymm
  · refine le_iInf fun w ↦ ?_
    let w' : G.Walk u v :=
      (w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)
    calc G.edist u v ≤ w'.length := G.edist_le w'
      _ = w.length := by simp [w']
  · refine le_iInf fun w ↦ ?_
    calc H.edist (φ u) (φ v) ≤ (w.map φ.toHom).length := H.edist_le _
      _ = w.length := by simp

theorem graphIso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    G.diam = H.diam := by
  unfold SimpleGraph.diam SimpleGraph.ediam
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun u v ↦ ?_
    rw [graphIso_edist_eq φ u v]
    exact le_iSup₂ (f := fun a b : W ↦ H.edist a b) (φ u) (φ v)
  · refine iSup₂_le fun a b ↦ ?_
    have h := graphIso_edist_eq φ (φ.symm a) (φ.symm b)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
    rw [← h]
    exact le_iSup₂ (f := fun u v : V ↦ G.edist u v) (φ.symm a) (φ.symm b)

theorem unitHypercube_combDiam (d : ℕ) (hd : 3 ≤ d) :
    (unitHypercube d hd).combDiam = d := by
  unfold ConvexPolytope.combDiam
  rw [graphIso_diam_eq (unitHypercubeGraphIso d hd)]
  exact hypercube_combDiam d (by omega)

theorem unitHypercube_dist_eq_card_diff (d : ℕ) (hd : 3 ≤ d) (σ₁ σ₂ : Fin d → Bool) :
    (unitHypercube d hd).oneSkeleton.dist
        (unitVertexEquiv d hd σ₁) (unitVertexEquiv d hd σ₂) =
      (boolDiffFinset σ₁ σ₂).card := by
  let φ := unitHypercubeGraphIso d hd
  have hed := graphIso_edist_eq φ (unitVertexEquiv d hd σ₁) (unitVertexEquiv d hd σ₂)
  have hφ₁ : φ (unitVertexEquiv d hd σ₁) = cubeVertexEquiv d (by omega) σ₁ := by
    simp [φ, unitHypercubeGraphIso]
  have hφ₂ : φ (unitVertexEquiv d hd σ₂) = cubeVertexEquiv d (by omega) σ₂ := by
    simp [φ, unitHypercubeGraphIso]
  rw [hφ₁, hφ₂] at hed
  unfold SimpleGraph.dist
  rw [hed]
  exact hypercube_dist_eq_card_diff d (by omega) σ₁ σ₂

theorem unitHypercube_degree (d : ℕ) (hd : 3 ≤ d) (u : (unitHypercube d hd).Vertex) :
    (unitHypercube d hd).oneSkeleton.degree u = d := by
  let σ := (unitVertexEquiv d hd).symm u
  have hu : u = unitVertexEquiv d hd σ := ((unitVertexEquiv d hd).apply_symm_apply u).symm
  rw [hu, SimpleGraph.degree]
  let flipAt : Fin d → (unitHypercube d hd).Vertex := fun i ↦
    unitVertexEquiv d hd (Function.update σ i (!σ i))
  have hmem : ∀ i : Fin d,
      flipAt i ∈ (unitHypercube d hd).oneSkeleton.neighborFinset (unitVertexEquiv d hd σ) := by
    intro i
    rw [SimpleGraph.mem_neighborFinset, unitHypercube_adj_iff_card_diff_eq_one]
    have hdiff : boolDiffFinset σ (Function.update σ i (!σ i)) = {i} := by
      ext j
      simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hdiff, Finset.card_singleton]
  have hinj : Function.Injective flipAt := by
    intro i₁ i₂ heq
    have hfn := (unitVertexEquiv d hd).injective heq
    by_contra hne
    have hval := congrArg (· i₁) hfn
    simp [Function.update_self, Function.update_of_ne hne] at hval
  have hsurj : (Finset.univ : Finset (Fin d)).image flipAt =
      (unitHypercube d hd).oneSkeleton.neighborFinset (unitVertexEquiv d hd σ) := by
    apply Finset.Subset.antisymm
    · rintro _ himg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      exact hmem i
    · intro v hv
      let τ := (unitVertexEquiv d hd).symm v
      have hv_eq : v = unitVertexEquiv d hd τ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
      rw [SimpleGraph.mem_neighborFinset, hv_eq, unitHypercube_adj_iff_card_diff_eq_one] at hv
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hv
      have hτ_eq : τ = Function.update σ i₀ (!σ i₀) := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hm : j ∈ boolDiffFinset σ τ := hi₀ ▸ Finset.mem_singleton_self j
          have hne_b : σ j ≠ τ j := (Finset.mem_filter.mp hm).2
          simp only [Function.update_self]
          cases h1 : σ j <;> cases h2 : τ j <;> simp_all
        · simp only [Function.update_of_ne hj]
          by_contra hne_b
          have hm : j ∈ boolDiffFinset σ τ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne_b⟩
          rw [hi₀] at hm
          exact hj (Finset.mem_singleton.mp hm)
      rw [hv_eq, hτ_eq]
      exact Finset.mem_image_of_mem flipAt (Finset.mem_univ i₀)
  rw [← hsurj, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! #### 1B. Isometric Facet Charts, Surface Area $2d$, and Boundary Diameter $\sqrt{d + 2}$ -/

/-- Insert scalar `c` at coordinate `i : Fin d` of `y : Euc (d - 1)` (`1 ≤ d`). -/
def insertCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ) (y : Euc (d - 1)) : Euc d :=
  let e := finSubAddEquiv hd1
  WithLp.toLp 2 (fun j : Fin d ↦
    Fin.insertNth (α := fun _ ↦ ℝ) (e i) c (WithLp.ofLp y) (e j))

/-- Project `x : Euc d` (`1 ≤ d`) onto `Euc (d - 1)` by omitting coordinate `i`. -/
def removeCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (x : Euc d) : Euc (d - 1) :=
  let e := finSubAddEquiv hd1
  WithLp.toLp 2 (fun k : Fin (d - 1) ↦ x (e.symm ((e i).succAbove k)))

@[simp]
theorem insertCoord_same {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ) (y : Euc (d - 1)) :
    insertCoord hd1 i c y i = c := by
  simp [insertCoord]

@[simp]
theorem insertCoord_succAbove {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ)
    (y : Euc (d - 1)) (k : Fin (d - 1)) :
    insertCoord hd1 i c y ((finSubAddEquiv hd1).symm ((finSubAddEquiv hd1 i).succAbove k)) =
      y k := by
  simp [insertCoord]

@[simp]
theorem removeCoord_insertCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ) (y : Euc (d - 1)) :
    removeCoord hd1 i (insertCoord hd1 i c y) = y := by
  ext k
  simp [removeCoord, insertCoord]

theorem insertCoord_removeCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) {x : Euc d} {c : ℝ}
    (hxi : x i = c) :
    insertCoord hd1 i c (removeCoord hd1 i x) = x := by
  set e := finSubAddEquiv hd1
  ext j
  by_cases hji : j = i
  · subst hji
    rw [insertCoord_same, hxi]
  · have hne : e j ≠ e i := e.injective.ne hji
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    have hj_eq : j = e.symm ((e i).succAbove k) := by rw [hk, e.symm_apply_apply]
    rw [hj_eq, insertCoord_succAbove]
    rfl

theorem norm_insertCoord_sub {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ) (y₁ y₂ : Euc (d - 1)) :
    ‖insertCoord hd1 i c y₁ - insertCoord hd1 i c y₂‖ = ‖y₁ - y₂‖ := by
  set e := finSubAddEquiv hd1
  have hsq : ‖insertCoord hd1 i c y₁ - insertCoord hd1 i c y₂‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← e.symm.sum_comp (fun j ↦ ‖(insertCoord hd1 i c y₁ - insertCoord hd1 i c y₂) j‖ ^ 2),
      Fin.sum_univ_succAbove _ (e i)]
    simp only [PiLp.sub_apply, Equiv.symm_apply_apply, insertCoord_same, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [insertCoord_succAbove, insertCoord_succAbove]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem lipschitzWith_insertCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (c : ℝ) :
    LipschitzWith 1 (insertCoord hd1 i c) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, norm_insertCoord_sub]

theorem lipschitzWith_removeCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) :
    LipschitzWith 1 (removeCoord hd1 i) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖removeCoord hd1 i x₁ - removeCoord hd1 i x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      set e := finSubAddEquiv hd1
      rw [← e.symm.sum_comp (fun j ↦ ‖(x₁ - x₂) j‖ ^ 2), Fin.sum_univ_succAbove _ (e i)]
      have h0 : 0 ≤ ‖(x₁ - x₂) (e.symm (e i))‖ ^ 2 := sq_nonneg _
      have hrest : ∑ k : Fin (d - 1), ‖(removeCoord hd1 i x₁ - removeCoord hd1 i x₂) k‖ ^ 2 =
          ∑ k : Fin (d - 1), ‖(x₁ - x₂) (e.symm ((e i).succAbove k))‖ ^ 2 := rfl
      linarith
    nlinarith [norm_nonneg (removeCoord hd1 i x₁ - removeCoord hd1 i x₂), norm_nonneg (x₁ - x₂)]

/-- Subset `{x ∈ [0, 1]^d | x i = if b then 1 else 0}` defining facet `(i, b)` of $Q_d$. -/
def unitFacetCarrier (d : ℕ) (i : Fin d) (b : Bool) : Set (Euc d) :=
  {x : Euc d | x ∈ unitBox d ∧ x i = if b then (1 : ℝ) else 0}

theorem mem_unitFacetCarrier_insertCoord {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (b : Bool)
    {y : Euc (d - 1)} :
    insertCoord hd1 i (if b then (1 : ℝ) else 0) y ∈ unitFacetCarrier d i b ↔
      y ∈ unitBox (d - 1) := by
  set e := finSubAddEquiv hd1
  constructor
  · rintro ⟨hbox, _⟩ k
    have h := hbox (e.symm ((e i).succAbove k))
    rwa [insertCoord_succAbove] at h
  · intro hy
    refine ⟨fun j ↦ ?_, insertCoord_same hd1 i _ y⟩
    by_cases hji : j = i
    · subst hji
      rw [insertCoord_same]
      cases b <;> simp
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
      have hj_eq : j = e.symm ((e i).succAbove k) := by rw [hk, e.symm_apply_apply]
      rw [hj_eq, insertCoord_succAbove]
      exact hy k

theorem image_insertCoord_unitBox {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (b : Bool) :
    insertCoord hd1 i (if b then (1 : ℝ) else 0) '' unitBox (d - 1) = unitFacetCarrier d i b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_unitFacetCarrier_insertCoord hd1 i b).mpr hy
  · intro hx
    refine ⟨removeCoord hd1 i x, ?_, insertCoord_removeCoord hd1 i hx.2⟩
    rw [← mem_unitFacetCarrier_insertCoord hd1 i b, insertCoord_removeCoord hd1 i hx.2]
    exact hx

theorem isExposed_unitFacetCarrier (d : ℕ) (hd : 3 ≤ d) (i : Fin d) (b : Bool) :
    IsExposed ℝ (unitHypercube d hd).carrier (unitFacetCarrier d i b) := by
  intro _
  let w : Euc d := (if b then (1 : ℝ) else -1) • eucBasis i
  refine ⟨innerSL ℝ w, ?_⟩
  ext x
  simp only [innerSL_apply_apply, Set.mem_ofPred_eq, unitFacetCarrier]
  have hinter (z : Euc d) : ⟪w, z⟫ = (if b then (1 : ℝ) else -1) * z i := by
    dsimp only [w]
    rw [real_inner_smul_left, inner_eucBasis_left]
  constructor
  · rintro ⟨hx, hxi⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    rw [hinter, hinter, hxi]
    cases b <;> simp <;> linarith [(hz i).1, (hz i).2]
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    let x₀ : Euc d := insertCoord (by omega) i (if b then (1 : ℝ) else 0)
      (removeCoord (by omega) i x)
    have hx₀_mem : x₀ ∈ unitBox d := by
      have hy : removeCoord (by omega) i x ∈ unitBox (d - 1) := fun k ↦ hx _
      exact ((mem_unitFacetCarrier_insertCoord (by omega) i b).mpr hy).1
    have hge := hmax x₀ hx₀_mem
    rw [hinter, hinter, insertCoord_same] at hge
    cases b <;> simp at hge ⊢ <;> linarith [(hx i).1, (hx i).2]

theorem vectorSpan_unitFacetCarrier (d : ℕ) (hd1 : 1 ≤ d) (i : Fin d) (b : Bool) :
    vectorSpan ℝ (unitFacetCarrier d i b) =
      LinearMap.ker (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).toLinearMap := by
  set c : ℝ := if b then 1 else 0
  let p₀ : Euc d := insertCoord hd1 i c 0
  have hp₀ : p₀ ∈ unitFacetCarrier d i b :=
    (mem_unitFacetCarrier_insertCoord hd1 i b).mpr fun _ ↦ ⟨by simp, by simp⟩
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change (x - p₀) i = 0
    rw [PiLp.sub_apply, hx.2, insertCoord_same, sub_self]
  · intro v hv
    have hvi : v i = 0 := hv
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀]
    set y := removeCoord hd1 i v
    have hv_eq : v = ∑ k : Fin (d - 1), y k • (insertCoord hd1 i c (eucBasis k) - p₀) := by
      ext j
      set e := finSubAddEquiv hd1
      have hsum_j : (∑ k : Fin (d - 1), y k •
          (insertCoord hd1 i c (eucBasis k) - p₀)) j =
        ∑ k : Fin (d - 1), y k * (insertCoord hd1 i c (eucBasis k) j - p₀ j) := by
        simp
      rw [hsum_j]
      by_cases hji : j = i
      · subst hji
        simp [p₀, hvi]
      · obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
        have hj_eq : j = e.symm ((e i).succAbove k₀) := by rw [hk₀, e.symm_apply_apply]
        rw [hj_eq]
        have hterm (k : Fin (d - 1)) :
            insertCoord hd1 i c (eucBasis k) (e.symm ((e i).succAbove k₀)) -
              p₀ (e.symm ((e i).succAbove k₀)) = if k₀ = k then 1 else 0 := by
          dsimp only [p₀]
          rw [insertCoord_succAbove, insertCoord_succAbove, PiLp.zero_apply, sub_zero,
            eucBasis_apply]
        simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
    rw [hv_eq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨insertCoord hd1 i c (eucBasis k), ?_, rfl⟩
    refine (mem_unitFacetCarrier_insertCoord hd1 i b).mpr fun r ↦ ?_
    rw [eucBasis_apply]
    split_ifs <;> constructor <;> norm_num

theorem finrank_unitFacetCarrier (d : ℕ) (hd1 : 1 ≤ d) (i : Fin d) (b : Bool) :
    Module.finrank ℝ (vectorSpan ℝ (unitFacetCarrier d i b)) + 1 = d := by
  rw [vectorSpan_unitFacetCarrier d hd1 i b]
  set f : Euc d →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).toLinearMap
  have hsurj : Function.Surjective f := fun t ↦ ⟨t • eucBasis i, by simp [f]⟩
  have hrk := f.finrank_range_add_finrank_ker
  have hran : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  rw [hran, finrank_euclideanSpace_fin] at hrk
  omega

/-- Explicit facet `(i, b)` of `unitHypercube d hd`. -/
def unitFacet (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) : (unitHypercube d hd).Facet where
  carrier := unitFacetCarrier d p.1 p.2
  nonempty := ⟨insertCoord (by omega) p.1 (if p.2 then 1 else 0) 0,
    (mem_unitFacetCarrier_insertCoord (by omega) p.1 p.2).mpr fun _ ↦ ⟨by simp, by simp⟩⟩
  isExposed := isExposed_unitFacetCarrier d hd p.1 p.2
  finrank_add_one := finrank_unitFacetCarrier d (by omega) p.1 p.2

theorem unitFacet_injective (d : ℕ) (hd : 3 ≤ d) :
    Function.Injective (unitFacet d hd) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
  have hcar : unitFacetCarrier d i₁ b₁ = unitFacetCarrier d i₂ b₂ :=
    congrArg ConvexPolytope.Facet.carrier heq
  let z : Euc d := insertCoord (by omega) i₁ (if b₁ then 1 else 0)
    ((1 / 2 : ℝ) • eucOnes (d - 1))
  have hz₁ : z ∈ unitFacetCarrier d i₁ b₁ :=
    (mem_unitFacetCarrier_insertCoord (by omega) i₁ b₁).mpr fun _ ↦ by
      simp only [PiLp.smul_apply, eucOnes_apply, smul_eq_mul, mul_one, Set.mem_Icc]
      norm_num
  have hz₂ : z ∈ unitFacetCarrier d i₂ b₂ := hcar ▸ hz₁
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    set e := finSubAddEquiv (by omega : 1 ≤ d)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne (Ne.symm hne))
    have hi₂_eq : i₂ = e.symm ((e i₁).succAbove k) := by rw [hk, e.symm_apply_apply]
    have hval : z i₂ = 1 / 2 := by
      rw [hi₂_eq]
      dsimp only [z]
      rw [insertCoord_succAbove]
      simp
    have hb₂ := hz₂.2
    rw [hval] at hb₂
    cases b₂ <;> norm_num at hb₂
  subst hi_eq
  have hb_eq : (if b₁ then (1 : ℝ) else 0) = if b₂ then (1 : ℝ) else 0 :=
    hz₁.2.symm.trans hz₂.2
  cases b₁ <;> cases b₂ <;> simp_all

theorem unitFacet_euclideanHausdorffMeasure (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) :
    (μHE[d - 1] : Measure (Euc d)) (unitFacet d hd p).carrier = 1 := by
  have hd1 : 1 ≤ d := by omega
  change (μHE[d - 1] : Measure (Euc d)) (unitFacetCarrier d p.1 p.2) = 1
  set c : ℝ := if p.2 then 1 else 0
  have hvol : (μHE[(d - 1 : ℕ)] : Measure (Euc (d - 1))) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
    rwa [finrank_euclideanSpace_fin] at h
  apply le_antisymm
  · rw [← image_insertCoord_unitBox hd1 p.1 p.2]
    have hle :=
      ((lipschitzWith_insertCoord hd1 p.1 c).lipschitzOnWith).euclideanHausdorffMeasure_image_le
        (s := unitBox (d - 1)) (d - 1)
    simpa [hvol, volume_unitBox] using hle
  · have himg : removeCoord hd1 p.1 '' unitFacetCarrier d p.1 p.2 = unitBox (d - 1) := by
      rw [← image_insertCoord_unitBox hd1 p.1 p.2, ← Set.image_comp]
      have hcomp : removeCoord hd1 p.1 ∘ insertCoord hd1 p.1 c = id :=
        funext (removeCoord_insertCoord hd1 p.1 c)
      rw [hcomp, Set.image_id]
    have hle :=
      ((lipschitzWith_removeCoord hd1 p.1).lipschitzOnWith).euclideanHausdorffMeasure_image_le
        (s := unitFacetCarrier d p.1 p.2) (d - 1)
    simpa [himg, hvol, volume_unitBox] using hle

theorem unitFacet_surjective (d : ℕ) (hd : 3 ≤ d) :
    Function.Surjective (unitFacet d hd) := by
  intro F
  have hpos_F : 0 < (μHE[d - 1] : Measure (Euc d)) F.carrier := by
    set A : AffineSubspace ℝ (Euc d) := affineSpan ℝ F.carrier
    obtain ⟨p₀, hp₀_int⟩ := (intrinsicInterior_nonempty F.convex).mpr F.nonempty
    obtain ⟨p₀A, hp₀A_nhds, _⟩ := hp₀_int
    have hdim : Module.finrank ℝ A.direction = d - 1 := by
      rw [direction_affineSpan]; have := F.finrank_add_one; omega
    have hA_ne : Nonempty A := ⟨p₀A⟩
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀A_nhds)
    have hsub : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
      inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
    rw [← hdim, ← hsub, ← AffineSubspace.volume_preimage_coe_vadd A p₀A F.carrier]
    have hball_sub : Metric.ball (0 : A.direction) ρ ⊆
        (fun v : A.direction ↦ ((v +ᵥ p₀A : A) : Euc d)) ⁻¹' F.carrier := by
      intro v hv
      apply hρ_sub
      rw [Metric.mem_ball] at hv ⊢
      simpa [dist_eq_norm] using hv
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : A.direction) hρ)
      (measure_mono hball_sub)
  have hcov : F.carrier ⊆ ⋃ p : Fin d × Bool, (unitFacet d hd p).carrier := by
    intro x hx
    have hfr : x ∈ frontier (unitBox d) := F.subset_frontier hx
    rw [frontier_unitBox_eq] at hfr
    obtain ⟨hx_box, i, h0 | h1⟩ := hfr
    · exact Set.mem_iUnion.mpr ⟨(i, false), hx_box, by simp [h0]⟩
    · exact Set.mem_iUnion.mpr ⟨(i, true), hx_box, by simp [h1]⟩
  have hne_zero : ∃ p : Fin d × Bool,
      (μHE[d - 1] : Measure (Euc d)) (F.carrier ∩ (unitFacet d hd p).carrier) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hle : (μHE[d - 1] : Measure (Euc d)) F.carrier ≤
        ∑ p : Fin d × Bool,
          (μHE[d - 1] : Measure (Euc d)) (F.carrier ∩ (unitFacet d hd p).carrier) := by
      have h1 : F.carrier = ⋃ p : Fin d × Bool, F.carrier ∩ (unitFacet d hd p).carrier := by
        ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hx ↦ let ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hx); ⟨p, hx, hp⟩,
          fun ⟨_, hx, _⟩ ↦ hx⟩
      conv_lhs => rw [h1]
      exact measure_iUnion_fintype_le _ _
    have hsum0 : ∑ p : Fin d × Bool,
        (μHE[d - 1] : Measure (Euc d)) (F.carrier ∩ (unitFacet d hd p).carrier) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ hall0 p
    rw [hsum0] at hle
    exact hpos_F.ne' (nonpos_iff_eq_zero.mp hle)
  obtain ⟨p, hp_ne⟩ := hne_zero
  refine ⟨p, ?_⟩
  by_contra hne_F
  exact hp_ne (facet_inter_euclideanHausdorffMeasure_eq_zero (unitHypercube d hd)
    (by omega) (Ne.symm hne_F))

/-- Canonical bijection `(Fin d × Bool) ≃ (unitHypercube d hd).Facet`. -/
def unitFacetEquiv (d : ℕ) (hd : 3 ≤ d) : (Fin d × Bool) ≃ (unitHypercube d hd).Facet :=
  Equiv.ofBijective (unitFacet d hd) ⟨unitFacet_injective d hd, unitFacet_surjective d hd⟩

theorem unitHypercube_card_facets (d : ℕ) (hd : 3 ≤ d) :
    (unitHypercube d hd).facets.card = 2 * d := by
  rw [ConvexPolytope.facets, Finset.card_univ, ← Fintype.card_congr (unitFacetEquiv d hd)]
  simp [mul_comm]

theorem unitHypercube_boundaryArea (d : ℕ) (hd : 3 ≤ d) :
    boundaryArea (unitHypercube d hd) = 2 * (d : ℝ≥0∞) ∧
      (boundaryArea (unitHypercube d hd)).toReal = 2 * (d : ℝ) := by
  have h1 : boundaryArea (unitHypercube d hd) = 2 * (d : ℝ≥0∞) := by
    rw [boundaryArea_eq_sum_facets (unitHypercube d hd) (by omega)]
    change ∑ F : (unitHypercube d hd).Facet,
      (μHE[d - 1] : Measure (Euc d)) F.carrier = 2 * (d : ℝ≥0∞)
    rw [← (unitFacetEquiv d hd).sum_comp]
    have hunit : ∀ p : Fin d × Bool,
        (μHE[d - 1] : Measure (Euc d)) (unitFacetEquiv d hd p).carrier = 1 :=
      unitFacet_euclideanHausdorffMeasure d hd
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

/-- Exact intrinsic boundary and vertex diameters $D_{\partial Q_d} = D_V(Q_d) = \sqrt{d + 2}$
(`AlexandrovSpectralPolytopes-2026.tex` L816, L2273–2277). -/
theorem unitHypercube_boundaryDiam (d : ℕ) (hd : 3 ≤ d) :
    vertexBoundaryDiam (unitHypercube d hd) (by omega) = Real.sqrt ((d : ℝ) + 2) ∧
      boundaryDiam (unitHypercube d hd) = Real.sqrt ((d : ℝ) + 2) := by
  set Q := unitHypercube d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_sub2 : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    have hsub : d - 1 - 1 = d - 2 := rfl
    rw [hsub, Nat.cast_sub hd2]
    push_cast
    rfl
  let v₀ : Q.Vertex := unitVertexEquiv d hd (fun _ ↦ false)
  let v₁ : Q.Vertex := unitVertexEquiv d hd (fun _ ↦ true)
  let bp₀ : BoundaryPoint Q := vertexBoundaryPoint Q hd1 v₀
  let bp₁ : BoundaryPoint Q := vertexBoundaryPoint Q hd1 v₁
  have hlb_pair : Real.sqrt ((d : ℝ) + 2) ≤ dist bp₀ bp₁ := by
    have hed : edist bp₀ bp₁ =
        ⨅ (δ : ℝ → ↥(frontier Q.carrier)) (_ : TauCeti.IsCurveJoining δ bp₀.toFrontier
          bp₁.toFrontier), eVariationOn δ (Set.Icc 0 1) := by
      rw [BoundaryPoint.boundaryEDist_eq_intrinsicEDist hd2,
        TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
    suffices h_le_edist : ENNReal.ofReal (Real.sqrt ((d : ℝ) + 2)) ≤ edist bp₀ bp₁ by
      have hreal := ENNReal.toReal_mono (edist_ne_top bp₀ bp₁) h_le_edist
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← dist_edist] at hreal
    rw [hed]
    refine le_iInf₂ fun δ hδ ↦ ?_
    let S₀ : Set ℝ := {t : ℝ | ∃ i : Fin d, (δ t).1 i = 0}
    let S₁ : Set ℝ := {t : ℝ | ∃ j : Fin d, (δ t).1 j = 1}
    have hδ_cont : ContinuousOn (fun t ↦ (δ t).1) (Set.Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hδ.continuousOn
    have hS₀_closed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ S₀) := by
      have heq : Set.Icc (0 : ℝ) 1 ∩ S₀ =
          ⋃ i : Fin d, Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (δ t).1 i = 0} := by
        ext t; simp [S₀]
      rw [heq]
      refine isClosed_iUnion_of_finite fun i ↦ ?_
      exact ContinuousOn.preimage_isClosed_of_isClosed
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn hδ_cont) isClosed_Icc isClosed_singleton
    have hS₁_closed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ S₁) := by
      have heq : Set.Icc (0 : ℝ) 1 ∩ S₁ =
          ⋃ j : Fin d, Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (δ t).1 j = 1} := by
        ext t; simp [S₁]
      rw [heq]
      refine isClosed_iUnion_of_finite fun j ↦ ?_
      exact ContinuousOn.preimage_isClosed_of_isClosed
        ((PiLp.continuous_apply 2 _ j).comp_continuousOn hδ_cont) isClosed_Icc isClosed_singleton
    have hcov_Icc : Set.Icc (0 : ℝ) 1 ⊆ (Set.Icc 0 1 ∩ S₀) ∪ (Set.Icc 0 1 ∩ S₁) := by
      intro t ht
      have hfr : (δ t).1 ∈ frontier (unitBox d) := (δ t).2
      rw [frontier_unitBox_eq] at hfr
      obtain ⟨_, k, h0 | h1⟩ := hfr
      · exact Or.inl ⟨ht, k, h0⟩
      · exact Or.inr ⟨ht, k, h1⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ S₀ := by
      refine ⟨left_mem_Icc.mpr zero_le_one, ⟨0, by omega⟩, ?_⟩
      have hsrc : (δ 0).1 = unitCorner (fun _ ↦ false) := congrArg Subtype.val hδ.source
      rw [hsrc, unitCorner_apply]; simp
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ S₁ := by
      refine ⟨right_mem_Icc.mpr zero_le_one, ⟨0, by omega⟩, ?_⟩
      have hdst : (δ 1).1 = unitCorner (fun _ ↦ true) := congrArg Subtype.val hδ.target
      rw [hdst, unitCorner_apply]; simp
    have hpre := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      (Set.Icc 0 1 ∩ S₀) (Set.Icc 0 1 ∩ S₁) hS₀_closed hS₁_closed hcov_Icc
      ⟨0, left_mem_Icc.mpr zero_le_one, h0_mem⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1_mem⟩
    obtain ⟨t₀, ht₀_Icc, ⟨_, i, hpi⟩, ⟨_, j, hpj⟩⟩ := hpre
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    set p : Euc d := (δ t₀).1
    let q : Euc d := WithLp.toLp 2 (fun k : Fin d ↦ (eucOnes d - p) (Equiv.swap i j k))
    have hnorm_q : ‖q‖ = ‖eucOnes d - p‖ := by
      have hsq : ‖q‖ ^ 2 = ‖eucOnes d - p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ ‖(eucOnes d - p) k‖ ^ 2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hnorm_pq : ‖p + q‖ ^ 2 = (d : ℝ) + 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin d,
          ‖(p + q) k‖ ^ 2 = if k = i then 0 else if k = j then 4 else 1 := by
        intro k
        rw [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, q, PiLp.sub_apply, eucOnes_apply, Equiv.swap_apply_left]
          rw [hpi, hpj]; norm_num
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ↓reduceIte, q, PiLp.sub_apply, eucOnes_apply, Equiv.swap_apply_right]
            rw [hpj, hpi]; norm_num
          · simp only [hki, hkj, ↓reduceIte, q, PiLp.sub_apply, eucOnes_apply,
              Equiv.swap_apply_of_ne_of_ne hki hkj]
            ring
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_er]
      have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then (0 : ℝ) else if k = j then 4 else 1) = 1 := by
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      simp only [↓reduceIte, hij.symm, zero_add, nsmul_eq_mul, mul_one]
      rw [hd_sub2]
      ring
    have hsum_norm : Real.sqrt ((d : ℝ) + 2) ≤ ‖p - (δ 0).1‖ + ‖(δ 1).1 - p‖ := by
      have h0_val : (δ 0).1 = 0 := by
        have hsrc : (δ 0).1 = unitCorner (fun _ ↦ false) := congrArg Subtype.val hδ.source
        ext k; rw [hsrc, unitCorner_apply]; simp
      have h1_val : (δ 1).1 = eucOnes d := by
        have hdst : (δ 1).1 = unitCorner (fun _ ↦ true) := congrArg Subtype.val hδ.target
        ext k; rw [hdst, unitCorner_apply, eucOnes_apply]; simp
      rw [h0_val, sub_zero, h1_val, ← hnorm_q, ← hnorm_pq, Real.sqrt_sq (norm_nonneg _)]
      exact norm_add_le p q
    calc ENNReal.ofReal (Real.sqrt ((d : ℝ) + 2))
        ≤ ENNReal.ofReal (‖p - (δ 0).1‖ + ‖(δ 1).1 - p‖) :=
          ENNReal.ofReal_le_ofReal hsum_norm
      _ = ENNReal.ofReal (dist (δ t₀) (δ 0)) + ENNReal.ofReal (dist (δ 1) (δ t₀)) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), Subtype.dist_eq, Subtype.dist_eq,
            dist_eq_norm, dist_eq_norm]
      _ = edist (δ t₀) (δ 0) + edist (δ 1) (δ t₀) := by
          rw [edist_dist, edist_dist]
      _ ≤ eVariationOn δ (Set.Icc 0 t₀) + eVariationOn δ (Set.Icc t₀ 1) :=
          add_le_add
            (eVariationOn.edist_le δ (right_mem_Icc.mpr ht₀_Icc.1) (left_mem_Icc.mpr ht₀_Icc.1))
            (eVariationOn.edist_le δ (right_mem_Icc.mpr ht₀_Icc.2) (left_mem_Icc.mpr ht₀_Icc.2))
      _ = eVariationOn δ (Set.Icc 0 1) := by
          have hjoin := eVariationOn.Icc_add_Icc δ (s := Set.univ) ht₀_Icc.1 ht₀_Icc.2 (mem_univ _)
          simpa using hjoin
  have hub_all : ∀ x y : BoundaryPoint Q, dist x y ≤ Real.sqrt ((d : ℝ) + 2) := by
    intro x y
    have hQ_car : Q.carrier = unitBox d := rfl
    have hx_fr_mem := x.mem_frontier
    rw [hQ_car, frontier_unitBox_eq] at hx_fr_mem
    have hy_fr_mem := y.mem_frontier
    rw [hQ_car, frontier_unitBox_eq] at hy_fr_mem
    obtain ⟨hx_box, i, hxi_01⟩ := hx_fr_mem
    by_cases hsame_i : y.val i = x.val i
    · rcases hxi_01 with hxi0 | hxi1
      · let F := unitFacet d hd (i, false)
        have hxF : x.val ∈ F.carrier := ⟨hx_box, by simp [hxi0]⟩
        have hyF : y.val ∈ F.carrier := ⟨hy_fr_mem.1, by simp [hsame_i, hxi0]⟩
        rw [facet_segment_boundaryDist_eq_norm Q hd2 F hxF hyF, ← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin d, ‖(x.val - y.val) k‖ ^ 2
            ≤ ∑ _k : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              have h1 : -1 ≤ x.val k - y.val k := by linarith [(hx_box k).1, (hy_fr_mem.1 k).2]
              have h2 : x.val k - y.val k ≤ 1 := by linarith [(hx_box k).2, (hy_fr_mem.1 k).1]
              nlinarith
          _ = (d : ℝ) := by simp
          _ ≤ (d : ℝ) + 2 := by linarith
      · let F := unitFacet d hd (i, true)
        have hxF : x.val ∈ F.carrier := ⟨hx_box, by simp [hxi1]⟩
        have hyF : y.val ∈ F.carrier := ⟨hy_fr_mem.1, by simp [hsame_i, hxi1]⟩
        rw [facet_segment_boundaryDist_eq_norm Q hd2 F hxF hyF, ← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin d, ‖(x.val - y.val) k‖ ^ 2
            ≤ ∑ _k : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              have h1 : -1 ≤ x.val k - y.val k := by linarith [(hx_box k).1, (hy_fr_mem.1 k).2]
              have h2 : x.val k - y.val k ≤ 1 := by linarith [(hx_box k).2, (hy_fr_mem.1 k).1]
              nlinarith
          _ = (d : ℝ) := by simp
          _ ≤ (d : ℝ) + 2 := by linarith
    · obtain ⟨hy_box, j_y, hyj_01⟩ := hy_fr_mem
      by_cases hij_eq : j_y = i
      · subst hij_eq
        let f0 : Fin d := ⟨0, by omega⟩
        let f1 : Fin d := ⟨1, by omega⟩
        let j : Fin d := if j_y = f0 then f1 else f0
        have hij : j ≠ j_y := by
          dsimp only [j]
          split_ifs with h0
          · rw [h0]; intro heq
            have hval : (1 : ℕ) = 0 := congrArg Fin.val heq
            omega
          · exact Ne.symm h0
        let b_j : Bool := decide (1 < x.val j + y.val j)
        let a : ℝ := if b_j then 1 - x.val j else x.val j
        let b : ℝ := if b_j then 1 - y.val j else y.val j
        have ha0 : 0 ≤ a := by
          dsimp only [a]; split_ifs <;> linarith [(hx_box j).1, (hx_box j).2]
        have hb0 : 0 ≤ b := by
          dsimp only [b]; split_ifs <;> linarith [(hy_box j).1, (hy_box j).2]
        have hab_le1 : a + b ≤ 1 := by
          dsimp only [a, b, b_j]
          by_cases hgt : 1 < x.val j + y.val j <;> simp [hgt] <;> linarith
        set L : ℝ := a + 1 + b
        have hL_pos : 0 < L := by dsimp [L]; linarith
        have hL_le2 : L ≤ 2 := by dsimp [L]; linarith
        let t₁ : ℝ := a / L
        let t₂ : ℝ := (a + 1) / L
        have ht₁0 : 0 ≤ t₁ := div_nonneg ha0 hL_pos.le
        have ht₁₂ : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by linarith) hL_pos.le
        have ht₂1 : t₂ ≤ 1 := (div_le_one hL_pos).mpr (by dsimp [L]; linarith)
        let c_j : ℝ := if b_j then 1 else 0
        let z₁_val : Euc d := WithLp.toLp 2 fun k : Fin d ↦
          if k = j_y then x.val j_y
          else if k = j then c_j
          else (1 - t₁) * x.val k + t₁ * y.val k
        let z₂_val : Euc d := WithLp.toLp 2 fun k : Fin d ↦
          if k = j_y then y.val j_y
          else if k = j then c_j
          else (1 - t₂) * x.val k + t₂ * y.val k
        let b_x : Bool := decide (x.val j_y = 1)
        let b_y : Bool := decide (y.val j_y = 1)
        have hcx : x.val j_y = if b_x then 1 else 0 := by
          dsimp only [b_x]
          rcases hxi_01 with h0 | h1
          · simp [h0]
          · simp [h1]
        have hcy : y.val j_y = if b_y then 1 else 0 := by
          dsimp only [b_y]
          rcases hyj_01 with h0 | h1
          · simp [h0]
          · simp [h1]
        have hxy_diff_sq : (x.val j_y - y.val j_y) ^ 2 = 1 := by
          rcases hxi_01 with hx0 | hx1 <;> rcases hyj_01 with hy0 | hy1
          · exact absurd (hy0.trans hx0.symm) hsame_i
          · rw [hx0, hy1]; norm_num
          · rw [hx1, hy0]; norm_num
          · exact absurd (hy1.trans hx1.symm) hsame_i
        have hz₁_box : z₁_val ∈ unitBox d := fun k ↦ by
          dsimp only [z₁_val]
          split_ifs with h1 h2
          · exact h1 ▸ hx_box j_y
          · dsimp only [c_j]; split_ifs <;> constructor <;> norm_num
          · exact (convex_Icc (0 : ℝ) 1) (hx_box k) (hy_box k)
              (by linarith [ht₁₂, ht₂1]) ht₁0 (by ring)
        have hz₂_box : z₂_val ∈ unitBox d := fun k ↦ by
          dsimp only [z₂_val]
          split_ifs with h1 h2
          · exact h1 ▸ hy_box j_y
          · dsimp only [c_j]; split_ifs <;> constructor <;> norm_num
          · exact (convex_Icc (0 : ℝ) 1) (hx_box k) (hy_box k)
              (by linarith) (ht₁0.trans ht₁₂) (by ring)
        let Fx := unitFacet d hd (j_y, b_x)
        let Fm := unitFacet d hd (j, b_j)
        let Fy := unitFacet d hd (j_y, b_y)
        have hz₁_Fx : z₁_val ∈ Fx.carrier := ⟨hz₁_box, by simp [z₁_val, hcx]⟩
        have hz₁_Fm : z₁_val ∈ Fm.carrier := ⟨hz₁_box, by simp [z₁_val, hij, c_j]⟩
        have hz₂_Fm : z₂_val ∈ Fm.carrier := ⟨hz₂_box, by simp [z₂_val, hij, c_j]⟩
        have hz₂_Fy : z₂_val ∈ Fy.carrier := ⟨hz₂_box, by simp [z₂_val, hcy]⟩
        let bp_z₁ : BoundaryPoint Q := ⟨z₁_val, Fx.subset_frontier hz₁_Fx⟩
        let bp_z₂ : BoundaryPoint Q := ⟨z₂_val, Fy.subset_frontier hz₂_Fy⟩
        have hd_xz₁ : dist x bp_z₁ = ‖x.val - z₁_val‖ :=
          facet_segment_boundaryDist_eq_norm Q hd2 Fx ⟨hx_box, hcx⟩ hz₁_Fx
        have hd_z₁z₂ : dist bp_z₁ bp_z₂ = ‖z₁_val - z₂_val‖ :=
          facet_segment_boundaryDist_eq_norm Q hd2 Fm hz₁_Fm hz₂_Fm
        have hd_z₂y : dist bp_z₂ y = ‖z₂_val - y.val‖ :=
          facet_segment_boundaryDist_eq_norm Q hd2 Fy hz₂_Fy ⟨hy_box, hcy⟩
        set S_rest : ℝ :=
          ∑ k ∈ (Finset.univ.erase j_y).erase j, (x.val k - y.val k) ^ 2
        have hS_nn : 0 ≤ S_rest := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hS_le : S_rest ≤ (d : ℝ) - 2 := by
          calc S_rest ≤ ∑ _k ∈ (Finset.univ.erase j_y).erase j, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have h1 : -1 ≤ x.val k - y.val k := by linarith [(hx_box k).1, (hy_box k).2]
                have h2 : x.val k - y.val k ≤ 1 := by linarith [(hx_box k).2, (hy_box k).1]
                nlinarith
            _ = (d : ℝ) - 2 := by
                have hj_er : j ∈ Finset.univ.erase j_y :=
                  Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
                rw [Finset.sum_const, Finset.card_erase_of_mem hj_er,
                  Finset.card_erase_of_mem (Finset.mem_univ j_y), Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, hd_sub2]
        have hR_pos : 0 ≤ L ^ 2 + S_rest := by positivity
        have hn1 : ‖x.val - z₁_val‖ = t₁ * Real.sqrt (L ^ 2 + S_rest) := by
          have hsq : ‖x.val - z₁_val‖ ^ 2 = (t₁ * Real.sqrt (L ^ 2 + S_rest)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hR_pos,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j_y)]
            have hj_er : j ∈ Finset.univ.erase j_y :=
              Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have h_i : ‖(x.val - z₁_val) j_y‖ ^ 2 = 0 := by simp [z₁_val]
            have h_j : ‖(x.val - z₁_val) j‖ ^ 2 = t₁ ^ 2 * L ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₁_val, t₁, a, c_j]
              rw [ite_eq_right hij, ite_eq_left rfl]
              field_simp [hL_pos.ne']
              cases b_j <;> simp; ring
            have h_k : ∑ k ∈ (Finset.univ.erase j_y).erase j, ‖(x.val - z₁_val) k‖ ^ 2 =
                t₁ ^ 2 * S_rest := by
              dsimp only [S_rest]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ j_y := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₁_val]
              rw [ite_eq_right hki, ite_eq_right hkj]
              ring
            rw [h_i, h_j, h_k]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht₁0 (Real.sqrt_nonneg _))).mp hsq
        have hn2 : ‖z₁_val - z₂_val‖ = (t₂ - t₁) * Real.sqrt (L ^ 2 + S_rest) := by
          have hsq : ‖z₁_val - z₂_val‖ ^ 2 = ((t₂ - t₁) * Real.sqrt (L ^ 2 + S_rest)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hR_pos,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j_y)]
            have hj_er : j ∈ Finset.univ.erase j_y :=
              Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have hdiff_t : t₂ - t₁ = 1 / L := by
              dsimp only [t₁, t₂]
              rw [div_sub_div_same, add_sub_cancel_left]
            have h_i : ‖(z₁_val - z₂_val) j_y‖ ^ 2 = (t₂ - t₁) ^ 2 * L ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₁_val, z₂_val]
              rw [ite_eq_left rfl, ite_eq_left rfl, hxy_diff_sq, hdiff_t]
              field_simp [hL_pos.ne']
            have h_j : ‖(z₁_val - z₂_val) j‖ ^ 2 = 0 := by simp [z₁_val, z₂_val, hij]
            have h_k : ∑ k ∈ (Finset.univ.erase j_y).erase j, ‖(z₁_val - z₂_val) k‖ ^ 2 =
                (t₂ - t₁) ^ 2 * S_rest := by
              dsimp only [S_rest]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ j_y := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₁_val, z₂_val]
              rw [ite_eq_right hki, ite_eq_right hkj, ite_eq_right hki, ite_eq_right hkj]
              ring
            rw [h_i, h_j, h_k]; ring
          exact (sq_eq_sq₀ (norm_nonneg _)
            (mul_nonneg (sub_nonneg.mpr ht₁₂) (Real.sqrt_nonneg _))).mp hsq
        have hn3 : ‖z₂_val - y.val‖ = (1 - t₂) * Real.sqrt (L ^ 2 + S_rest) := by
          have hsq : ‖z₂_val - y.val‖ ^ 2 = ((1 - t₂) * Real.sqrt (L ^ 2 + S_rest)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hR_pos,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j_y)]
            have hj_er : j ∈ Finset.univ.erase j_y :=
              Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have h1_t₂ : 1 - t₂ = b / L := by
              dsimp only [t₂, L]
              rw [one_sub_div hL_pos.ne']
              congr 1; ring
            have h_i : ‖(z₂_val - y.val) j_y‖ ^ 2 = 0 := by simp [z₂_val]
            have h_j : ‖(z₂_val - y.val) j‖ ^ 2 = (1 - t₂) ^ 2 * L ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₂_val, c_j]
              rw [ite_eq_right hij, ite_eq_left rfl, h1_t₂]
              dsimp only [b]
              field_simp [hL_pos.ne']
              cases b_j <;> simp
            have h_k : ∑ k ∈ (Finset.univ.erase j_y).erase j, ‖(z₂_val - y.val) k‖ ^ 2 =
                (1 - t₂) ^ 2 * S_rest := by
              dsimp only [S_rest]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ j_y := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z₂_val]
              rw [ite_eq_right hki, ite_eq_right hkj]
              ring
            rw [h_i, h_j, h_k]; ring
          exact (sq_eq_sq₀ (norm_nonneg _)
            (mul_nonneg (sub_nonneg.mpr ht₂1) (Real.sqrt_nonneg _))).mp hsq
        calc dist x y
            ≤ dist x bp_z₁ + dist bp_z₁ bp_z₂ + dist bp_z₂ y := dist_triangle4 x bp_z₁ bp_z₂ y
          _ = Real.sqrt (L ^ 2 + S_rest) := by
              rw [hd_xz₁, hd_z₁z₂, hd_z₂y, hn1, hn2, hn3]; ring
          _ ≤ Real.sqrt ((d : ℝ) + 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hL2 : L ^ 2 ≤ 4 := by nlinarith
              linarith
      · let b_x : Bool := decide (x.val i = 1)
        let b_y : Bool := decide (y.val j_y = 1)
        have hcx : x.val i = if b_x then 1 else 0 := by
          dsimp only [b_x]
          rcases hxi_01 with h0 | h1
          · simp [h0]
          · simp [h1]
        have hcy : y.val j_y = if b_y then 1 else 0 := by
          dsimp only [b_y]
          rcases hyj_01 with h0 | h1
          · simp [h0]
          · simp [h1]
        let a : ℝ := |x.val j_y - y.val j_y|
        let b : ℝ := |y.val i - x.val i|
        have ha_le1 : a ≤ 1 := by
          dsimp only [a]; rw [abs_le]
          exact ⟨by linarith [(hx_box j_y).1, (hy_box j_y).2],
            by linarith [(hx_box j_y).2, (hy_box j_y).1]⟩
        have hb_pos : 0 < b := abs_pos.mpr (sub_ne_zero.mpr hsame_i)
        have hb_le1 : b ≤ 1 := by
          dsimp only [b]; rw [abs_le]
          exact ⟨by linarith [(hy_box i).1, (hx_box i).2],
            by linarith [(hy_box i).2, (hx_box i).1]⟩
        set L : ℝ := a + b
        have hL_pos : 0 < L := add_pos_of_nonneg_of_pos (abs_nonneg _) hb_pos
        have hL_le2 : L ≤ 2 := by dsimp [L]; linarith
        let t : ℝ := a / L
        have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hL_pos.le
        have ht1 : t ≤ 1 := (div_le_one hL_pos).mpr (by dsimp [L]; linarith)
        let z_val : Euc d := WithLp.toLp 2 fun k : Fin d ↦
          if k = i then x.val i
          else if k = j_y then y.val j_y
          else (1 - t) * x.val k + t * y.val k
        have hz_box : z_val ∈ unitBox d := fun k ↦ by
          dsimp only [z_val]
          split_ifs with h1 h2
          · exact h1 ▸ hx_box i
          · exact h2 ▸ hy_box j_y
          · exact (convex_Icc (0 : ℝ) 1) (hx_box k) (hy_box k) (by linarith) ht0 (by ring)
        let Fx := unitFacet d hd (i, b_x)
        let Fy := unitFacet d hd (j_y, b_y)
        have hz_Fx : z_val ∈ Fx.carrier := ⟨hz_box, by simp [z_val, hcx]⟩
        have hz_Fy : z_val ∈ Fy.carrier := ⟨hz_box, by simp [z_val, hij_eq, hcy]⟩
        let bp_z : BoundaryPoint Q := ⟨z_val, Fx.subset_frontier hz_Fx⟩
        set S_rest : ℝ :=
          ∑ k ∈ (Finset.univ.erase i).erase j_y, (x.val k - y.val k) ^ 2
        have hS_nn : 0 ≤ S_rest := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hS_le : S_rest ≤ (d : ℝ) - 2 := by
          calc S_rest ≤ ∑ _k ∈ (Finset.univ.erase i).erase j_y, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have h1 : -1 ≤ x.val k - y.val k := by linarith [(hx_box k).1, (hy_box k).2]
                have h2 : x.val k - y.val k ≤ 1 := by linarith [(hx_box k).2, (hy_box k).1]
                nlinarith
            _ = (d : ℝ) - 2 := by
                have hj_er : j_y ∈ Finset.univ.erase i :=
                  Finset.mem_erase.mpr ⟨hij_eq, Finset.mem_univ j_y⟩
                rw [Finset.sum_const, Finset.card_erase_of_mem hj_er,
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, hd_sub2]
        have hR_pos : 0 ≤ L ^ 2 + S_rest := by positivity
        have hn1 : ‖x.val - z_val‖ = t * Real.sqrt (L ^ 2 + S_rest) := by
          have hsq : ‖x.val - z_val‖ ^ 2 = (t * Real.sqrt (L ^ 2 + S_rest)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hR_pos,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hj_er : j_y ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨hij_eq, Finset.mem_univ j_y⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have h_i : ‖(x.val - z_val) i‖ ^ 2 = 0 := by simp [z_val]
            have h_j : ‖(x.val - z_val) j_y‖ ^ 2 = t ^ 2 * L ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z_val, t, a]
              rw [ite_eq_right hij_eq, ite_eq_left rfl]
              field_simp [hL_pos.ne']
              rw [sq_abs]
            have h_k : ∑ k ∈ (Finset.univ.erase i).erase j_y, ‖(x.val - z_val) k‖ ^ 2 =
                t ^ 2 * S_rest := by
              dsimp only [S_rest]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j_y := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z_val]
              rw [ite_eq_right hki, ite_eq_right hkj]
              ring
            rw [h_i, h_j, h_k]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht0 (Real.sqrt_nonneg _))).mp hsq
        have hn2 : ‖z_val - y.val‖ = (1 - t) * Real.sqrt (L ^ 2 + S_rest) := by
          have hsq : ‖z_val - y.val‖ ^ 2 = ((1 - t) * Real.sqrt (L ^ 2 + S_rest)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hR_pos,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hj_er : j_y ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨hij_eq, Finset.mem_univ j_y⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have h1_t : 1 - t = b / L := by
              dsimp only [t, L]
              rw [one_sub_div hL_pos.ne', add_sub_cancel_left]
            have h_i : ‖(z_val - y.val) i‖ ^ 2 = (1 - t) ^ 2 * L ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z_val]
              rw [ite_eq_left rfl, h1_t]
              dsimp only [b]
              field_simp [hL_pos.ne']
              rw [sq_abs]
              ring
            have h_j : ‖(z_val - y.val) j_y‖ ^ 2 = 0 := by simp [z_val, hij_eq]
            have h_k : ∑ k ∈ (Finset.univ.erase i).erase j_y, ‖(z_val - y.val) k‖ ^ 2 =
                (1 - t) ^ 2 * S_rest := by
              dsimp only [S_rest]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j_y := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              dsimp only [z_val]
              rw [ite_eq_right hki, ite_eq_right hkj]
              ring
            rw [h_i, h_j, h_k]; ring
          exact (sq_eq_sq₀ (norm_nonneg _)
            (mul_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg _))).mp hsq
        calc dist x y
            ≤ dist x bp_z + dist bp_z y := dist_triangle x bp_z y
          _ = ‖x.val - z_val‖ + ‖z_val - y.val‖ := by
              rw [facet_segment_boundaryDist_eq_norm Q hd2 Fx ⟨hx_box, hcx⟩ hz_Fx,
                facet_segment_boundaryDist_eq_norm Q hd2 Fy hz_Fy ⟨hy_box, hcy⟩]
          _ = Real.sqrt (L ^ 2 + S_rest) := by rw [hn1, hn2]; ring
          _ ≤ Real.sqrt ((d : ℝ) + 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hL2 : L ^ 2 ≤ 4 := by nlinarith
              linarith
  have hub_diam : boundaryDiam Q ≤ Real.sqrt ((d : ℝ) + 2) :=
    Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x _ y _ ↦ hub_all x y
  have hlb_vdiam : Real.sqrt ((d : ℝ) + 2) ≤ vertexBoundaryDiam Q hd1 := by
    unfold vertexBoundaryDiam
    exact hlb_pair.trans (Metric.dist_le_diam_of_mem
      (Set.finite_range _).isBounded ⟨v₀, rfl⟩ ⟨v₁, rfl⟩)
  have hvdiam_le_bdiam : vertexBoundaryDiam Q hd1 ≤ boundaryDiam Q :=
    Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded
  exact ⟨le_antisymm (hvdiam_le_bdiam.trans hub_diam) hlb_vdiam,
    le_antisymm hub_diam (hlb_vdiam.trans hvdiam_le_bdiam)⟩

/-! ### 2. Dimension-Free Continuum Boundary Spectral Gap Sandwich
(`thm_hypercube_boundary_lambda1_sandwich`) -/

section ContinuumBoundarySandwich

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

/-- Uniform probability measure on $[0, 1] \subset \mathbb{R}$. -/
def unitIntervalProb : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitIntervalProb : IsProbabilityMeasure unitIntervalProb where
  measure_univ := by
    rw [unitIntervalProb, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Product probability measure on $[0, 1]^m$ modeled on `Fin m → ℝ`. -/
def boxPiMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ unitIntervalProb

instance instIsProbabilityMeasureBoxPi (m : ℕ) : IsProbabilityMeasure (boxPiMeasure m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ unitIntervalProb))

private theorem boxPiMeasure_eq_restrict (m : ℕ) :
    boxPiMeasure m =
      (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  symm
  exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
    (fun _ ↦ Set.Icc (0 : ℝ) 1)

private theorem measurePreserving_toLp_unitBox (m : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → Euc m)
      (boxPiMeasure m) ((volume : Measure (Euc m)).restrict (unitBox m)) := by
  let φ : (Fin m → ℝ) ≃ᵐ Euc m := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp : MeasurePreserving φ (volume : Measure (Fin m → ℝ)) (volume : Measure (Euc m)) :=
    PiLp.volume_preserving_toLp (Fin m)
  have hpre : φ ⁻¹' unitBox m = Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    rfl
  change MeasurePreserving φ (boxPiMeasure m) ((volume : Measure (Euc m)).restrict (unitBox m))
  refine ⟨φ.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply φ.measurable hS, boxPiMeasure_eq_restrict,
    Measure.restrict_apply (φ.measurable hS), ← hpre, ← Set.preimage_inter,
    hmp.measure_preimage (hS.inter (isClosed_unitBox m).measurableSet).nullMeasurableSet,
    Measure.restrict_apply hS]

/-- Coordinate clamping onto $[0, 1]$. -/
def clamp01 (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem lipschitzWith_clamp01 : LipschitzWith 1 clamp01 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  have hxy := le_abs_self (x - y)
  have hyx := neg_le_abs (x - y)
  unfold clamp01
  rcases le_total 1 x with hx1 | hx1 <;> rcases le_total 1 y with hy1 | hy1
  · simp [min_eq_left hx1, min_eq_left hy1]
  · rw [min_eq_left hx1, min_eq_right hy1, max_eq_right zero_le_one]
    rcases le_total 0 y with hy0 | hy0
    · rw [max_eq_right hy0]; constructor <;> linarith
    · rw [max_eq_left hy0]; constructor <;> linarith
  · rw [min_eq_right hx1, min_eq_left hy1, max_eq_right zero_le_one]
    rcases le_total 0 x with hx0 | hx0
    · rw [max_eq_right hx0]; constructor <;> linarith
    · rw [max_eq_left hx0]; constructor <;> linarith
  · rw [min_eq_right hx1, min_eq_right hy1]
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · rw [max_eq_right hx0, max_eq_right hy0]; constructor <;> linarith
    · rw [max_eq_right hx0, max_eq_left hy0]; constructor <;> linarith
    · rw [max_eq_left hx0, max_eq_right hy0]; constructor <;> linarith
    · rw [max_eq_left hx0, max_eq_left hy0]; simp

/-- Componentwise clamping onto `unitBox m`. -/
def clampUnitBox (m : ℕ) (y : Euc m) : Euc m :=
  WithLp.toLp 2 fun k : Fin m ↦ clamp01 (y k)

theorem clampUnitBox_mem_unitBox (m : ℕ) (y : Euc m) : clampUnitBox m y ∈ unitBox m :=
  fun k ↦ clamp01_mem_Icc (y k)

private theorem clampUnitBox_of_mem_unitBox {m : ℕ} {y : Euc m} (hy : y ∈ unitBox m) :
    clampUnitBox m y = y := by
  ext k
  exact clamp01_of_mem_Icc (hy k)

private theorem openUnitBox_subset (m : ℕ) : openUnitBox m ⊆ unitBox m :=
  fun _ hy k ↦ ⟨(hy k).1.le, (hy k).2.le⟩

private theorem lipschitzWith_clampUnitBox (m : ℕ) : LipschitzWith 1 (clampUnitBox m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖clampUnitBox m x - clampUnitBox m y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hk := lipschitzWith_clamp01.dist_le_mul (x k) (y k)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hk
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  nlinarith [norm_nonneg (clampUnitBox m x - clampUnitBox m y), norm_nonneg (x - y)]

/-- Clamped facet parametrization `Euc (d - 1) → BoundaryPoint (unitHypercube d hd)`. -/
def unitFacetParam (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) (y : Euc (d - 1)) :
    BoundaryPoint (unitHypercube d hd) :=
  ⟨insertCoord (by omega) p.1 (if p.2 then 1 else 0) (clampUnitBox (d - 1) y),
    (unitFacet d hd p).subset_frontier
      ((mem_unitFacetCarrier_insertCoord (by omega) p.1 p.2).mpr
        (clampUnitBox_mem_unitBox (d - 1) y))⟩

theorem unitFacetParam_val_of_mem_unitBox (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool)
    {y : Euc (d - 1)} (hy : y ∈ unitBox (d - 1)) :
    (unitFacetParam d hd p y).val = insertCoord (by omega) p.1 (if p.2 then 1 else 0) y := by
  change insertCoord _ p.1 _ (clampUnitBox (d - 1) y) = _
  rw [clampUnitBox_of_mem_unitBox hy]

private theorem dist_unitFacetParam_le (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool)
    (y₁ y₂ : Euc (d - 1)) :
    dist (unitFacetParam d hd p y₁) (unitFacetParam d hd p y₂) ≤ ‖y₁ - y₂‖ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let F := unitFacet d hd p
  have hm₁ : (unitFacetParam d hd p y₁).val ∈ F.carrier :=
    (mem_unitFacetCarrier_insertCoord hd1 p.1 p.2).mpr (clampUnitBox_mem_unitBox (d - 1) y₁)
  have hm₂ : (unitFacetParam d hd p y₂).val ∈ F.carrier :=
    (mem_unitFacetCarrier_insertCoord hd1 p.1 p.2).mpr (clampUnitBox_mem_unitBox (d - 1) y₂)
  rw [facet_segment_boundaryDist_eq_norm (unitHypercube d hd) hd2 F hm₁ hm₂]
  change ‖insertCoord hd1 p.1 _ (clampUnitBox (d - 1) y₁) -
    insertCoord hd1 p.1 _ (clampUnitBox (d - 1) y₂)‖ ≤ ‖y₁ - y₂‖
  rw [norm_insertCoord_sub]
  simpa [dist_eq_norm] using (lipschitzWith_clampUnitBox (d - 1)).dist_le_mul y₁ y₂

theorem lipschitzWith_unitFacetParam (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) :
    LipschitzWith 1 (unitFacetParam d hd p) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact dist_unitFacetParam_le d hd p y₁ y₂

/-- Linear isometry equivalence onto `(facetAffineSpan Q (unitFacet d hd p)).direction`
inserting `0` at coordinate `p.1`. -/
def unitFacetDirIso (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) :
    Euc (d - 1) ≃ₗᵢ[ℝ]
      (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction := by
  have hd1 : 1 ≤ d := by omega
  have hdir_eq : (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction =
      LinearMap.ker (EuclideanSpace.proj p.1 : Euc d →L[ℝ] ℝ).toLinearMap := by
    rw [facetAffineSpan, direction_affineSpan]
    exact vectorSpan_unitFacetCarrier d hd1 p.1 p.2
  let toDir : Euc (d - 1) →ₗ[ℝ]
      (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction :=
    { toFun := fun y ↦ ⟨insertCoord hd1 p.1 0 y, by
        rw [hdir_eq]
        change (insertCoord hd1 p.1 0 y) p.1 = 0
        exact insertCoord_same hd1 p.1 0 y⟩
      map_add' := fun y₁ y₂ ↦ by
        apply Subtype.ext
        ext j
        set e := finSubAddEquiv hd1
        by_cases hji : j = p.1
        · subst hji; simp [insertCoord_same]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
          have hj_eq : j = e.symm ((e p.1).succAbove k) := by rw [hk, e.symm_apply_apply]
          rw [hj_eq]
          change insertCoord hd1 p.1 0 (y₁ + y₂) _ =
            insertCoord hd1 p.1 0 y₁ _ + insertCoord hd1 p.1 0 y₂ _
          rw [insertCoord_succAbove, insertCoord_succAbove, insertCoord_succAbove, PiLp.add_apply]
      map_smul' := fun r y ↦ by
        apply Subtype.ext
        ext j
        set e := finSubAddEquiv hd1
        by_cases hji : j = p.1
        · subst hji; simp [insertCoord_same]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
          have hj_eq : j = e.symm ((e p.1).succAbove k) := by rw [hk, e.symm_apply_apply]
          rw [hj_eq]
          change insertCoord hd1 p.1 0 (r • y) _ = r * insertCoord hd1 p.1 0 y _
          rw [insertCoord_succAbove, insertCoord_succAbove, PiLp.smul_apply, smul_eq_mul] }
  let invDir : (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction →
      Euc (d - 1) := fun v ↦ removeCoord hd1 p.1 v.1
  let leq : Euc (d - 1) ≃ₗ[ℝ]
      (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction :=
    LinearEquiv.ofBijective toDir ⟨fun y₁ y₂ h ↦ by
      have hval : insertCoord hd1 p.1 0 y₁ = insertCoord hd1 p.1 0 y₂ := congrArg Subtype.val h
      rw [← removeCoord_insertCoord hd1 p.1 0 y₁, hval, removeCoord_insertCoord],
      fun v ↦ ⟨invDir v, Subtype.ext (by
        let w : Euc d := v.1
        have hv0 : w p.1 = 0 := by
          have hv_mem : w ∈ (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction :=
            v.2
          rw [hdir_eq] at hv_mem
          exact hv_mem
        exact insertCoord_removeCoord hd1 p.1 hv0)⟩⟩
  exact
    { toLinearEquiv := leq
      norm_map' := fun y ↦ by
        change ‖insertCoord hd1 p.1 0 y‖ = ‖y‖
        have h0 : insertCoord hd1 p.1 0 (0 : Euc (d - 1)) = 0 := by
          ext j
          set e := finSubAddEquiv hd1
          by_cases hji : j = p.1
          · subst hji; simp [insertCoord_same]
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
            have hj_eq : j = e.symm ((e p.1).succAbove k) := by rw [hk, e.symm_apply_apply]
            rw [hj_eq, insertCoord_succAbove, PiLp.zero_apply, PiLp.zero_apply]
        simpa [h0] using norm_insertCoord_sub hd1 p.1 0 y 0 }

/-- Affine isometry equivalence `Euc (d - 1) ≃ᵃⁱ[ℝ] (facetAffineSpan Q F).direction` aligning
`facetEmbed Q F` with `insertCoord hd1 p.1 (if p.2 then 1 else 0)`. -/
def unitFacetAffChart (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool) :
    Euc (d - 1) ≃ᵃⁱ[ℝ]
      (facetAffineSpan (unitHypercube d hd) (unitFacet d hd p)).direction :=
  let Q := unitHypercube d hd
  let F := unitFacet d hd p
  let y₀ : Euc (d - 1) := removeCoord (by omega) p.1 (facetBasepoint Q F : Euc d)
  (AffineIsometryEquiv.vaddConst ℝ (-y₀)).trans (unitFacetDirIso d hd p).toAffineIsometryEquiv

private theorem facetEmbed_unitFacetAffChart (d : ℕ) (hd : 3 ≤ d) (p : Fin d × Bool)
    (y : Euc (d - 1)) :
    facetEmbed (unitHypercube d hd) (unitFacet d hd p) (unitFacetAffChart d hd p y) =
      insertCoord (by omega) p.1 (if p.2 then 1 else 0) y := by
  have hd1 : 1 ≤ d := by omega
  set Q := unitHypercube d hd
  set F := unitFacet d hd p
  let p₀ : Euc d := (facetBasepoint Q F : Euc d)
  have hp₀_F : p₀ ∈ F.carrier := F.nonempty.some_mem
  have hp₀_i : p₀ p.1 = if p.2 then 1 else 0 := hp₀_F.2
  have hval_dir : ((unitFacetAffChart d hd p y) : Euc d) =
      insertCoord hd1 p.1 0 (y + -removeCoord hd1 p.1 p₀) := by
    simp only [unitFacetAffChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst, vadd_eq_add,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    rfl
  unfold facetEmbed
  rw [hval_dir]
  ext j
  set e := finSubAddEquiv hd1
  by_cases hji : j = p.1
  · subst hji
    rw [PiLp.add_apply, insertCoord_same, insertCoord_same, zero_add, hp₀_i]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
    have hj_eq : j = e.symm ((e p.1).succAbove k) := by rw [hk, e.symm_apply_apply]
    rw [hj_eq, PiLp.add_apply, insertCoord_succAbove, insertCoord_succAbove, PiLp.add_apply,
      PiLp.neg_apply]
    dsimp only [removeCoord]
    ring

private theorem preimage_unitFacetAffChart_facetInteriorDomain (d : ℕ) (hd : 3 ≤ d)
    (p : Fin d × Bool) :
    unitFacetAffChart d hd p ⁻¹'
      facetInteriorDomain (unitHypercube d hd) (unitFacet d hd p) =
      openUnitBox (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  set Q := unitHypercube d hd
  set F := unitFacet d hd p
  set ψ := unitFacetAffChart d hd p
  have hpre_F : ψ ⁻¹' (facetEmbed Q F ⁻¹' F.carrier) = unitBox (d - 1) := by
    ext y
    change facetEmbed Q F (ψ y) ∈ F.carrier ↔ y ∈ unitBox (d - 1)
    rw [facetEmbed_unitFacetAffChart]
    exact mem_unitFacetCarrier_insertCoord hd1 p.1 p.2
  have hpre_int : ψ ⁻¹' interior (facetEmbed Q F ⁻¹' F.carrier) = interior (unitBox (d - 1)) := by
    have h1 := ψ.toHomeomorph.preimage_interior (facetEmbed Q F ⁻¹' F.carrier)
    change ⇑ψ ⁻¹' interior (facetEmbed Q F ⁻¹' F.carrier) =
      interior (⇑ψ ⁻¹' (facetEmbed Q F ⁻¹' F.carrier)) at h1
    rw [h1, hpre_F]
  have hint_eq : interior (unitBox (d - 1)) = openUnitBox (d - 1) := by
    apply Subset.antisymm
    · intro y hy k
      have hproj : Continuous (fun z : Euc (d - 1) ↦ z k) := PiLp.continuous_apply 2 _ k
      have hsub : unitBox (d - 1) ⊆ (fun z : Euc (d - 1) ↦ z k) ⁻¹' Set.Icc (0 : ℝ) 1 :=
        fun z hz ↦ hz k
      have hy_int : y ∈ interior ((fun z : Euc (d - 1) ↦ z k) ⁻¹' Set.Icc (0 : ℝ) 1) :=
        interior_mono hsub hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
      have hlo : 0 < y k := by
        have hm : y - (r / 2) • eucBasis k ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_eucBasis, mul_one]
          exact half_lt_self hr
        have hmem := interior_subset (hball hm)
        have hval : (y - (r / 2) • eucBasis k) k = y k - r / 2 := by simp
        linarith [hmem.1]
      have hhi : y k < 1 := by
        have hm : y + (r / 2) • eucBasis k ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_eucBasis, mul_one]
          exact half_lt_self hr
        have hmem := interior_subset (hball hm)
        have hval : (y + (r / 2) • eucBasis k) k = y k + r / 2 := by simp
        linarith [hmem.2]
      exact ⟨hlo, hhi⟩
    · exact interior_maximal (openUnitBox_subset (d - 1)) (isOpen_openUnitBox (d - 1))
  unfold facetInteriorDomain
  rw [Set.preimage_sdiff, hpre_int, hint_eq]
  refine sdiff_eq_left.mpr (Set.disjoint_left.mpr fun y hy hother ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hother
  obtain ⟨G, hG_er, hyG⟩ := hother
  have hGF : G ≠ F := (Finset.mem_erase.mp hG_er).1
  obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective G
  have hqp : q ≠ p := fun h ↦ hGF (congrArg (unitFacet d hd) h)
  rw [facetEmbed_unitFacetAffChart] at hyG
  have hq_val : (insertCoord hd1 p.1 (if p.2 then 1 else 0) y) q.1 =
      if q.2 then (1 : ℝ) else 0 := hyG.2
  by_cases hq1 : q.1 = p.1
  · have hqp2 : q.2 ≠ p.2 := fun h2 ↦ hqp (Prod.ext hq1 h2)
    rw [hq1, insertCoord_same] at hq_val
    cases q_b : q.2 <;> cases p_b : p.2 <;> simp_all
  · set e := finSubAddEquiv hd1
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hq1)
    have hq_eq : q.1 = e.symm ((e p.1).succAbove k) := by rw [hk, e.symm_apply_apply]
    rw [hq_eq, insertCoord_succAbove] at hq_val
    have hk1 : 0 < y k := (hy k).1
    have hk2 : y k < 1 := (hy k).2
    cases hqb : q.2 <;> simp [hqb] at hq_val <;> linarith

private theorem boundaryMeasure_unitHypercube_eq (d : ℕ) (hd : 3 ≤ d) :
    boundaryMeasure (unitHypercube d hd) =
      (ENNReal.ofReal (2 * (d : ℝ)))⁻¹ •
        ∑ p : Fin d × Bool,
          ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
            (unitFacetParam d hd p) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set Q := unitHypercube d hd
  have harea : boundaryArea Q = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [(unitHypercube_boundaryArea d hd).1, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [boundaryMeasure, harea]
  congr 1
  ext S hS
  have hsum_apply : ∀ (s : Finset (Fin d × Bool))
      (μf : Fin d × Bool → Measure (BoundaryPoint Q)),
      (∑ p ∈ s, μf p) S = ∑ p ∈ s, μf p S := by
    intro s μf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  rw [boundaryHausdorffMeasure_apply_eq_sum_facets Q hd2 S, hsum_apply]
  have hfacets_eq : ∀ p : Fin d × Bool,
      boundaryHausdorffMeasure Q (S ∩ facetSet Q (unitFacetEquiv d hd p)) =
        (((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
          (unitFacetParam d hd p)) S := by
    intro p
    set F := unitFacet d hd p
    have hm_param : Measurable (unitFacetParam d hd p) :=
      (lipschitzWith_unitFacetParam d hd p).continuous.measurable
    rw [Measure.map_apply hm_param hS,
      Measure.restrict_apply' (isClosed_unitBox (d - 1)).measurableSet]
    change boundaryHausdorffMeasure Q (S ∩ facetSet Q F) = _
    rw [boundaryHausdorffMeasure_facet_subset_eq_euc Q hd2 F Set.inter_subset_right]
    set T : Set (Euc d) := BoundaryPoint.val '' (S ∩ facetSet Q F)
    set U : Set (Euc (d - 1)) := unitFacetParam d hd p ⁻¹' S ∩ unitBox (d - 1)
    have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
      rwa [finrank_euclideanSpace_fin] at h
    have hTU : insertCoord hd1 p.1 (if p.2 then 1 else 0) '' U = T := by
      ext z
      simp only [T, U, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, facetSet]
      constructor
      · rintro ⟨y, ⟨hyS, hyBox⟩, rfl⟩
        exact ⟨unitFacetParam d hd p y,
          ⟨hyS, (mem_unitFacetCarrier_insertCoord hd1 p.1 p.2).mpr
            (clampUnitBox_mem_unitBox (d - 1) y)⟩,
          unitFacetParam_val_of_mem_unitBox d hd p hyBox⟩
      · rintro ⟨x, ⟨hxS, hxF⟩, rfl⟩
        let y := removeCoord hd1 p.1 x.val
        have hyBox : y ∈ unitBox (d - 1) := by
          rw [← mem_unitFacetCarrier_insertCoord hd1 p.1 p.2, insertCoord_removeCoord hd1 p.1 hxF.2]
          exact hxF
        have hparam_eq : unitFacetParam d hd p y = x := by
          apply BoundaryPoint.ext
          rw [unitFacetParam_val_of_mem_unitBox d hd p hyBox]
          exact insertCoord_removeCoord hd1 p.1 hxF.2
        exact ⟨y, ⟨hparam_eq.symm ▸ hxS, hyBox⟩, insertCoord_removeCoord hd1 p.1 hxF.2⟩
    have hUT : removeCoord hd1 p.1 '' T = U := by
      rw [← hTU, ← Set.image_comp]
      have hcomp : removeCoord hd1 p.1 ∘ insertCoord hd1 p.1 (if p.2 then 1 else 0) = id :=
        funext (removeCoord_insertCoord hd1 p.1 _)
      rw [hcomp, Set.image_id]
    apply le_antisymm
    · rw [← hTU, ← hvol_euc]
      simpa using
        ((lipschitzWith_insertCoord hd1 p.1 _).lipschitzOnWith).euclideanHausdorffMeasure_image_le
          (s := U) (d - 1)
    · rw [← hUT, ← hvol_euc]
      simpa using
        ((lipschitzWith_removeCoord hd1 p.1).lipschitzOnWith).euclideanHausdorffMeasure_image_le
          (s := T) (d - 1)
  rw [ConvexPolytope.facets,
    ← (unitFacetEquiv d hd).sum_comp
      (fun F : Q.Facet ↦ boundaryHausdorffMeasure Q (S ∩ facetSet Q F))]
  exact Finset.sum_congr rfl fun p _ ↦ hfacets_eq p

private theorem integral_boundaryMeasure_unitHypercube (d : ℕ) (hd : 3 ≤ d)
    {Φ : BoundaryPoint (unitHypercube d hd) → ℝ} (hΦ : Continuous Φ) :
    ∫ x, Φ x ∂boundaryMeasure (unitHypercube d hd) =
      (2 * (d : ℝ))⁻¹ *
        ∑ p : Fin d × Bool,
          ∫ z, Φ (unitFacetParam d hd p (WithLp.toLp 2 z)) ∂boxPiMeasure (d - 1) := by
  have hd_pos : 0 < 2 * (d : ℝ) := by positivity
  rw [boundaryMeasure_unitHypercube_eq d hd, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hd_pos.le, smul_eq_mul]
  congr 1
  have hint_sum : ∀ (s : Finset (Fin d × Bool)),
      ∫ x, Φ x ∂(∑ p ∈ s,
        ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
          (unitFacetParam d hd p)) =
      ∑ p ∈ s,
        ∫ x, Φ x ∂(((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
          (unitFacetParam d hd p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfin_a : IsFiniteMeasure
          (((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
            (unitFacetParam d hd a)) := by
        have : IsFiniteMeasure ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_unitBox]; exact ENNReal.one_lt_top⟩
        exact Measure.isFiniteMeasure_map _ _
      have hfin_s : IsFiniteMeasure
          (∑ p ∈ s, ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
            (unitFacetParam d hd p)) := by
        refine ⟨?_⟩
        have hsum_app : ∀ (t : Finset (Fin d × Bool)),
            (∑ p ∈ t, ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
              (unitFacetParam d hd p)) Set.univ = (t.card : ℝ≥0∞) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert b t hb iht =>
            rw [Finset.sum_insert hb, add_apply, iht,
              Measure.map_apply (lipschitzWith_unitFacetParam d hd b).continuous.measurable
                MeasurableSet.univ,
              Set.preimage_univ, Measure.restrict_apply_univ, volume_unitBox,
              Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one, add_comm]
        rw [hsum_app s]
        exact ENNReal.natCast_lt_top s.card
      have hint_a : Integrable Φ
          (((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
            (unitFacetParam d hd a)) :=
        hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
      have hint_s : Integrable Φ
          (∑ p ∈ s, ((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))).map
            (unitFacetParam d hd p)) :=
        hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
      rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, ih, Finset.sum_insert ha]
  rw [hint_sum Finset.univ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hm_param : Measurable (unitFacetParam d hd p) :=
    (lipschitzWith_unitFacetParam d hd p).continuous.measurable
  have hmp_box := measurePreserving_toLp_unitBox (d - 1)
  rw [integral_map hm_param.aemeasurable hΦ.aestronglyMeasurable]
  exact (hmp_box.integral_comp (MeasurableEquiv.toLp 2 (Fin (d - 1) → ℝ)).measurableEmbedding
    (Φ ∘ unitFacetParam d hd p)).symm

private theorem integral_localLipschitzConstant_sq_unitHypercube (d : ℕ) (hd : 3 ≤ d)
    {u : BoundaryPoint (unitHypercube d hd) → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2
        ∂boundaryMeasure (unitHypercube d hd) =
      (2 * (d : ℝ))⁻¹ *
        ∑ p : Fin d × Bool,
          ∫ z, ‖fderiv ℝ (u ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < 2 * (d : ℝ) := by positivity
  let Q := unitHypercube d hd
  have hm_slope : Measurable fun x : BoundaryPoint Q ↦ TauCeti.localLipschitzConstant u x ^ 2 :=
    hu.continuous.measurable_localLipschitzConstant.pow_const 2
  have hslope_le : ∀ x : BoundaryPoint Q, TauCeti.localLipschitzConstant u x ≤ K :=
    fun x ↦ hu.localLipschitzConstant_le x
  have htoReal_int :
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂boundaryMeasure Q =
        (∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂boundaryMeasure Q).toReal := by
    have hbdd : ∀ x : BoundaryPoint Q,
        TauCeti.localLipschitzConstant u x ^ 2 ≤ (K : ℝ≥0∞) ^ 2 :=
      fun x ↦ pow_le_pow_left₀ zero_le (hslope_le x) 2
    have hcongr : (fun x : BoundaryPoint Q ↦ ((TauCeti.localLipschitzConstant u x).toReal) ^ 2) =
        fun x ↦ (TauCeti.localLipschitzConstant u x ^ 2).toReal := by
      ext x
      rw [ENNReal.toReal_pow]
    rw [hcongr]
    exact integral_toReal hm_slope.aemeasurable
      (Eventually.of_forall fun x ↦ lt_of_le_of_lt (hbdd x)
        (ENNReal.pow_lt_top ENNReal.coe_lt_top))
  rw [htoReal_int]
  have hhalf := boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets Q hd2 hu
  have hmul2 := congrArg (· * 2) hhalf
  simp only [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul2
  rw [hmul2]
  have harea : boundaryArea Q = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [(unitHypercube_boundaryArea d hd).1, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [harea, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hd_pos.le]
  congr 1
  rw [ConvexPolytope.facets,
    ← (unitFacetEquiv d hd).sum_comp
      (fun F : Q.Facet ↦
        ∫⁻ v in facetInteriorDomain Q F,
          ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) v‖ₑ ^ 2 ∂volume)]
  have hfacet_eq : ∀ p : Fin d × Bool,
      ∫⁻ v in facetInteriorDomain Q (unitFacet d hd p),
          ‖fderiv ℝ (u ∘ facetChartMap Q hd1 (unitFacet d hd p)) v‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal
          (∫ z, ‖fderiv ℝ (u ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1)) := by
    intro p
    set F := unitFacet d hd p
    set ψ := unitFacetAffChart d hd p
    let L₀ : Euc (d - 1) ≃ₗᵢ[ℝ] (facetAffineSpan Q F).direction := unitFacetDirIso d hd p
    let y₀ : Euc (d - 1) := removeCoord hd1 p.1 (facetBasepoint Q F : Euc d)
    have hψ_def : (ψ : Euc (d - 1) → (facetAffineSpan Q F).direction) =
        L₀ ∘ fun y ↦ y + -y₀ := rfl
    have hmp_ψ : MeasurePreserving ψ (volume : Measure (Euc (d - 1)))
        (volume : Measure (facetAffineSpan Q F).direction) := by
      rw [hψ_def]
      exact L₀.measurePreserving.comp (measurePreserving_add_right volume (-y₀))
    have hm_int : Measurable fun v : (facetAffineSpan Q F).direction ↦
        ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) v‖ₑ ^ 2 := by
      have h1 : (fun v : (facetAffineSpan Q F).direction ↦
          ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) v‖ₑ ^ 2) =
          fun v ↦ (ENNReal.ofReal ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) v‖) ^ 2 := by
        ext v; rw [← ofReal_norm]
      rw [h1]
      exact ((measurable_fderiv ℝ (u ∘ facetChartMap Q hd1 F)).norm.ennreal_ofReal).pow_const 2
    have hpull :
        ∫⁻ v in facetInteriorDomain Q F,
            ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) v‖ₑ ^ 2 ∂volume =
          ∫⁻ y in openUnitBox (d - 1),
            ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) (ψ y)‖ₑ ^ 2 ∂volume := by
      rw [← preimage_unitFacetAffChart_facetInteriorDomain d hd p]
      conv_lhs => rw [← hmp_ψ.map_eq]
      exact setLIntegral_map (isOpen_facetInteriorDomain Q F).measurableSet hm_int hmp_ψ.measurable
    rw [hpull]
    have heq_open : Set.EqOn ((u ∘ facetChartMap Q hd1 F) ∘ ψ)
        (u ∘ unitFacetParam d hd p) (openUnitBox (d - 1)) := by
      intro y hy
      have hy_box : y ∈ unitBox (d - 1) := openUnitBox_subset (d - 1) hy
      dsimp only [Function.comp_apply]
      congr 1
      apply BoundaryPoint.ext
      have hmem_emb : facetEmbed Q F (ψ y) ∈ F.carrier := by
        rw [facetEmbed_unitFacetAffChart]
        exact (mem_unitFacetCarrier_insertCoord hd1 p.1 p.2).mpr hy_box
      have hfr : facetEmbed Q F (ψ y) ∈ frontier Q.carrier := F.subset_frontier hmem_emb
      have hchart_val : (facetChartMap Q hd1 F (ψ y)).val = facetEmbed Q F (ψ y) := by
        unfold facetChartMap
        rw [dite_eq_left hfr]
      rw [hchart_val, facetEmbed_unitFacetAffChart,
        unitFacetParam_val_of_mem_unitBox d hd p hy_box]
    have hnorm_eq : ∀ y ∈ openUnitBox (d - 1),
        ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) (ψ y)‖ =
          ‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ := by
      intro y hy
      have hev : ((u ∘ facetChartMap Q hd1 F) ∘ ψ) =ᶠ[𝓝 y] (u ∘ unitFacetParam d hd p) :=
        Filter.eventuallyEq_of_mem ((isOpen_openUnitBox (d - 1)).mem_nhds hy) heq_open
      rw [← hev.fderiv_eq]
      let g := u ∘ facetChartMap Q hd1 F
      let L₀c : Euc (d - 1) →L[ℝ] (facetAffineSpan Q F).direction :=
        L₀.toLinearIsometry.toContinuousLinearMap
      have hψ_fd : HasFDerivAt ψ L₀c y := by
        rw [hψ_def]
        have htr : HasFDerivAt (fun w : Euc (d - 1) ↦ w + -y₀)
            (ContinuousLinearMap.id ℝ (Euc (d - 1))) y := by
          simpa using (hasFDerivAt_id y).add_const (-y₀)
        exact (L₀c.hasFDerivAt.comp y htr).congr_fderiv (by ext w; simp [L₀c])
      by_cases hdiff : DifferentiableAt ℝ g (ψ y)
      · rw [(hdiff.hasFDerivAt.comp y hψ_fd).fderiv]
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _
            (norm_nonneg ((fderiv ℝ g (ψ y)).comp L₀c)) fun v ↦ ?_
          have hv : (fderiv ℝ g (ψ y)) v =
              ((fderiv ℝ g (ψ y)).comp L₀c) (L₀.symm v) := by
            simp [L₀c]
          rw [hv]
          have hle := ((fderiv ℝ g (ψ y)).comp L₀c).le_opNorm (L₀.symm v)
          rwa [L₀.symm.norm_map] at hle
        · refine ContinuousLinearMap.opNorm_le_bound _
            (norm_nonneg (fderiv ℝ g (ψ y))) fun w ↦ ?_
          have hle := (fderiv ℝ g (ψ y)).le_opNorm (L₀ w)
          rwa [L₀.norm_map] at hle
      · have hnot2 : ¬ DifferentiableAt ℝ (g ∘ ψ) y := by
          intro hd_comp
          apply hdiff
          have hψ_symm : (ψ.symm : (facetAffineSpan Q F).direction → Euc (d - 1)) =
              (fun w ↦ w + y₀) ∘ L₀.symm :=
            funext fun v ↦ ψ.injective (by
              rw [ψ.apply_symm_apply]
              change v = L₀ ((L₀.symm v + y₀) + -y₀)
              simp)
          have h1 : g = (g ∘ ψ) ∘ ψ.symm := funext fun v ↦ by simp
          rw [h1]
          have hdiff_symm : DifferentiableAt ℝ ψ.symm (ψ y) := by
            rw [hψ_symm]
            exact (differentiableAt_id.add_const y₀).comp (ψ y)
              L₀.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
          have hd_comp' : DifferentiableAt ℝ (g ∘ ψ) (ψ.symm (ψ y)) := by
            rwa [ψ.symm_apply_apply]
          exact hd_comp'.comp (ψ y) hdiff_symm
        rw [fderiv_zero_of_not_differentiableAt hdiff,
          fderiv_zero_of_not_differentiableAt hnot2,
          ContinuousLinearMap.opNorm_zero, ContinuousLinearMap.opNorm_zero]
    have hlhs_congr :
        ∫⁻ y in openUnitBox (d - 1),
            ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) (ψ y)‖ₑ ^ 2 ∂volume =
          ∫⁻ y in unitBox (d - 1),
            ENNReal.ofReal (‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ ^ 2) ∂volume := by
      have hcongr1 :
          ∫⁻ y in openUnitBox (d - 1),
              ‖fderiv ℝ (u ∘ facetChartMap Q hd1 F) (ψ y)‖ₑ ^ 2 ∂volume =
            ∫⁻ y in openUnitBox (d - 1),
              ENNReal.ofReal (‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ ^ 2) ∂volume :=
        setLIntegral_congr_fun (isOpen_openUnitBox (d - 1)).measurableSet fun y hy ↦ by
          rw [← ofReal_norm, hnorm_eq y hy, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hcongr1]
      have hrest : (volume : Measure (Euc (d - 1))).restrict (openUnitBox (d - 1)) =
          (volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1)) := by
        have hint_box : interior (unitBox (d - 1)) = openUnitBox (d - 1) := by
          apply Subset.antisymm
          · intro y hy k
            obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
            have hm1 : y - (r / 2) • eucBasis k ∈ Metric.ball y r := by
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_eucBasis, mul_one]
              exact half_lt_self hr
            have hm2 : y + (r / 2) • eucBasis k ∈ Metric.ball y r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_eucBasis, mul_one]
              exact half_lt_self hr
            have hb1 := (interior_subset (hball hm1)) k
            have hb2 := (interior_subset (hball hm2)) k
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, eucBasis_apply,
              ↓reduceIte, smul_eq_mul, mul_one, Set.mem_Icc] at hb1 hb2
            exact ⟨by linarith, by linarith⟩
          · exact interior_maximal (openUnitBox_subset (d - 1)) (isOpen_openUnitBox (d - 1))
        rw [← hint_box]
        exact ((convex_unitBox (d - 1)).restrict_eq_restrict_interior volume).symm
      rw [hrest]
    rw [hlhs_congr]
    have hmp_box := measurePreserving_toLp_unitBox (d - 1)
    have hlip_fp : LipschitzWith K (u ∘ unitFacetParam d hd p) := by
      simpa [mul_one] using hu.comp (lipschitzWith_unitFacetParam d hd p)
    have hfd_le : ∀ y : Euc (d - 1), ‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ ≤ K :=
      fun y ↦ norm_fderiv_le_of_lipschitz ℝ hlip_fp
    have hm_toLp : Measurable (WithLp.toLp 2 : (Fin (d - 1) → ℝ) → Euc (d - 1)) :=
      (PiLp.continuous_toLp 2 fun _ : Fin (d - 1) ↦ ℝ).measurable
    have hint_box : Integrable
        (fun z : Fin (d - 1) → ℝ ↦
          ‖fderiv ℝ (u ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2)
        (boxPiMeasure (d - 1)) := by
      refine Integrable.of_bound
        ((((measurable_fderiv ℝ (u ∘ unitFacetParam d hd p)).norm).pow_const 2).comp
          hm_toLp).aestronglyMeasurable
        ((K : ℝ) ^ 2) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfd_le _) 2
    have hm_en : Measurable fun y : Euc (d - 1) ↦
        ENNReal.ofReal (‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ ^ 2) :=
      (((measurable_fderiv ℝ (u ∘ unitFacetParam d hd p)).norm).pow_const 2).ennreal_ofReal
    change ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (u ∘ unitFacetParam d hd p) y‖ ^ 2)
      ∂((volume : Measure (Euc (d - 1))).restrict (unitBox (d - 1))) = _
    rw [← hmp_box.map_eq, lintegral_map hm_en hm_toLp]
    exact (ofReal_integral_eq_lintegral_ofReal hint_box
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hsum_eq :
      (∑ i : Fin d × Bool,
        ∫⁻ v in facetInteriorDomain Q (unitFacetEquiv d hd i),
          ‖fderiv ℝ (u ∘ facetChartMap Q hd1 (unitFacetEquiv d hd i)) v‖ₑ ^ 2 ∂volume) =
      ∑ p : Fin d × Bool,
        ENNReal.ofReal
          (∫ z, ‖fderiv ℝ (u ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1)) :=
    Finset.sum_congr rfl fun p _ ↦ hfacet_eq p
  rw [hsum_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]

/-- One-dimensional Neumann Wirtinger inequality on `[0, 1]` with sharp constant `π⁻²`, proved by
even reflection onto `[-1, 1]` and `TauCeti.integral_norm_sub_average_sq_le`. -/
private theorem neumann_wirtinger_unitInterval {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    variance g unitIntervalProb ≤
      Real.pi⁻¹ ^ 2 * ∫ t, (deriv g t) ^ 2 ∂unitIntervalProb := by
  let h : ℝ → ℝ := fun t ↦ g |t|
  have habs_lip : LipschitzWith 1 (fun t : ℝ ↦ |t|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
  have hh_lip : LipschitzWith K h := by
    simpa [h, mul_one, Function.comp_def] using hg.comp habs_lip
  have hh_ac : AbsolutelyContinuousOnInterval h (-1) 1 :=
    hh_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hh_end : h (-1) = h 1 := by simp [h]
  let h' : ℝ → ℝ := fun t ↦ if 0 ≤ t then deriv g t else -deriv g (-t)
  have hg_ae : ∀ᵐ s ∂(volume : Measure ℝ), DifferentiableAt ℝ g s :=
    hg.ae_differentiableAt
  have hg_ae_neg : ∀ᵐ s ∂(volume : Measure ℝ), DifferentiableAt ℝ g (-s) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hg_ae
  have hzero_ae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (0 : ℝ) := by
    rw [ae_iff]; simp
  have hh_deriv : ∀ᵐ t, t ∈ Set.uIoc (-1 : ℝ) 1 → HasDerivAt h (h' t) t := by
    filter_upwards [hg_ae, hg_ae_neg, hzero_ae] with t ht₁ ht₂ ht0 _
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hev : h =ᶠ[𝓝 t] (g ∘ Neg.neg) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        dsimp only [h, Function.comp_apply]
        rw [abs_of_neg hs]
      have hd : HasDerivAt (g ∘ Neg.neg) (-deriv g (-t)) t := by
        simpa using ht₂.hasDerivAt.comp t (hasDerivAt_neg t)
      have hcond : ¬ (0 ≤ t) := not_le.mpr hlt
      simpa [h', hcond] using hd.congr_of_eventuallyEq hev
    · have hev : h =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp only [h]
        rw [abs_of_pos hs]
      have hcond : 0 ≤ t := hgt.le
      simpa [h', hcond] using ht₁.hasDerivAt.congr_of_eventuallyEq hev
  have hderiv_le : ∀ s : ℝ, ‖deriv g s‖ ≤ K :=
    fun _ ↦ norm_deriv_le_of_lipschitz hg
  have hm_h' : Measurable h' :=
    Measurable.ite measurableSet_Ici (measurable_deriv g)
      (((measurable_deriv g).comp measurable_neg).neg)
  have hh'_L2 : MemLp h' 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    refine MemLp.of_bound hm_h'.aestronglyMeasurable K (Eventually.of_forall fun t ↦ ?_)
    dsimp only [h']
    split_ifs
    · exact hderiv_le t
    · rw [norm_neg]; exact hderiv_le (-t)
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (a := (-1 : ℝ)) (b := 1) (by norm_num)
    hh_ac hh_deriv hh_end hh'_L2
  have hconst_eq : ((1 - (-1 : ℝ)) / (2 * Real.pi)) ^ 2 = Real.pi⁻¹ ^ 2 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hconst_eq] at hwirt
  set m : ℝ := ∫ t in (0 : ℝ)..1, g t
  have hg_cont : Continuous g := hg.continuous
  have hh_cont : Continuous h := hh_lip.continuous
  have hm_avg : (⨍ y in (-1 : ℝ)..1, h y) = m := by
    rw [interval_average_eq,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (-1) 0) (hh_cont.intervalIntegrable 0 1)]
    have hneg_int : ∫ y in (-1 : ℝ)..0, h y = m := by
      have hcongr : ∫ y in (-1 : ℝ)..0, h y = ∫ y in (-1 : ℝ)..0, g (-y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
        dsimp only [h]
        rw [abs_of_nonpos hy.2]
      rw [hcongr, intervalIntegral.integral_comp_neg]
      simp [m]
    have hpos_int : ∫ y in (0 : ℝ)..1, h y = m := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hy
      dsimp only [h]
      rw [abs_of_nonneg hy.1]
    rw [hneg_int, hpos_int, smul_eq_mul]
    ring
  rw [hm_avg] at hwirt
  have hlhs_split : (∫ x in (-1 : ℝ)..1, ‖h x - m‖ ^ 2) =
      2 * ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 := by
    have hii1 : IntervalIntegrable (fun x ↦ ‖h x - m‖ ^ 2) volume (-1) 0 :=
      ((hh_cont.sub continuous_const).norm.pow 2).intervalIntegrable _ _
    have hii2 : IntervalIntegrable (fun x ↦ ‖h x - m‖ ^ 2) volume 0 1 :=
      ((hh_cont.sub continuous_const).norm.pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
    have h1 : ∫ x in (-1 : ℝ)..0, ‖h x - m‖ ^ 2 = ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 := by
      let gm : ℝ → ℝ := fun y ↦ (g y - m) ^ 2
      have hc : ∫ x in (-1 : ℝ)..0, ‖h x - m‖ ^ 2 = ∫ x in (-1 : ℝ)..0, gm (-x) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        rw [Real.norm_eq_abs, sq_abs]
        dsimp only [h, gm]
        rw [abs_of_nonpos hx.2]
      rw [hc, intervalIntegral.integral_comp_neg]
      simp [gm]
    have h2 : ∫ x in (0 : ℝ)..1, ‖h x - m‖ ^ 2 = ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [h]
      rw [abs_of_nonneg hx.1]
    rw [h1, h2]
    ring
  have hrhs_split : (∫ x in (-1 : ℝ)..1, ‖h' x‖ ^ 2) =
      2 * ∫ x in (0 : ℝ)..1, (deriv g x) ^ 2 := by
    have hii_all : IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        ((memLp_two_iff_integrable_sq_norm hh'_L2.aestronglyMeasurable).mp hh'_L2)
    have hii1 : IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2) volume (-1) 0 :=
      hii_all.mono_set (Set.uIcc_subset_uIcc_left (by simp))
    have hii2 : IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2) volume 0 1 :=
      hii_all.mono_set (Set.uIcc_subset_uIcc_right (by simp))
    rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
    have h1 : ∫ x in (-1 : ℝ)..0, ‖h' x‖ ^ 2 = ∫ x in (0 : ℝ)..1, (deriv g x) ^ 2 := by
      let dg2 : ℝ → ℝ := fun y ↦ (deriv g y) ^ 2
      have hae1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) 0 → ‖h' x‖ ^ 2 = dg2 (-x) := by
        filter_upwards [hzero_ae] with x hx0 hx_mem
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx_mem
        have hlt : x < 0 := lt_of_le_of_ne hx_mem.2 hx0
        have hnot : ¬ (0 ≤ x) := not_le.mpr hlt
        dsimp only [h', dg2]
        rw [ite_eq_right hnot, Real.norm_eq_abs, abs_neg, sq_abs]
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_comp_neg]
      simp [dg2]
    have h2 : ∫ x in (0 : ℝ)..1, ‖h' x‖ ^ 2 = ∫ x in (0 : ℝ)..1, (deriv g x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hge : 0 ≤ x := hx.1.le
      dsimp only [h']
      rw [ite_eq_left hge, Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
    ring
  rw [hlhs_split, hrhs_split] at hwirt
  have h01 : ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 ≤
      Real.pi⁻¹ ^ 2 * ∫ x in (0 : ℝ)..1, (deriv g x) ^ 2 := by linarith
  have hprob_eq : ∀ φ : ℝ → ℝ, ∫ x, φ x ∂unitIntervalProb = ∫ x in (0 : ℝ)..1, φ x := by
    intro φ
    rw [unitIntervalProb, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hg_L2 : MemLp g 2 unitIntervalProb := by
    have hae_01 : ∀ᵐ t ∂unitIntervalProb, t ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    refine MemLp.of_bound hg_cont.measurable.aestronglyMeasurable
      (|g 0| + (K : ℝ)) (hae_01.mono fun t ht ↦ ?_)
    have hl0 := hg.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hl0
    rw [Real.norm_eq_abs]
    have htri := abs_sub_abs_le_abs_sub (g t) (g 0)
    nlinarith [ht.2, K.coe_nonneg]
  rw [variance_eq_integral hg_L2.aemeasurable, hprob_eq (fun x ↦ (g x - _) ^ 2),
    hprob_eq g, hprob_eq (fun t ↦ (deriv g t) ^ 2)]
  exact h01

/-- One-dimensional endpoint-to-mean trace inequality on `[0, 1]`: for any Lipschitz `g : ℝ → ℝ`
and `b : Bool` (`c = if b then 1 else 0`),
`(∫_0^1 g(t) dt - g(c))^2 ≤ (4 / 9) ∫_0^1 (g'(t))^2 dt` (in fact `≤ 1 / 3`). -/
private theorem endpoint_mean_sq_le_unitInterval {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (b : Bool) :
    ((∫ t, g t ∂unitIntervalProb) - g (if b then 1 else 0)) ^ 2 ≤
      (4 / 9 : ℝ) * ∫ t, (deriv g t) ^ 2 ∂unitIntervalProb := by
  have hprob_eq : ∀ φ : ℝ → ℝ, ∫ x, φ x ∂unitIntervalProb = ∫ x in (0 : ℝ)..1, φ x := by
    intro φ
    rw [unitIntervalProb, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rw [hprob_eq g, hprob_eq (fun t ↦ (deriv g t) ^ 2)]
  have h_at_zero : ∀ {f : ℝ → ℝ}, LipschitzWith K f →
      ((∫ t in (0 : ℝ)..1, f t) - f 0) ^ 2 ≤
        (4 / 9 : ℝ) * ∫ t in (0 : ℝ)..1, (deriv f t) ^ 2 := by
    intro f hf
    have hf_ac : AbsolutelyContinuousOnInterval f 0 1 :=
      hf.lipschitzOnWith.absolutelyContinuousOnInterval
    have hw_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t - 1) 0 1 :=
      ((LipschitzWith.id.sub (LipschitzWith.const 1)).lipschitzOnWith
        ).absolutelyContinuousOnInterval
    have hf_ae : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt f (deriv f t) t := by
      filter_upwards [hf.ae_differentiableAt] with t ht _
      exact ht.hasDerivAt
    have hw_ae : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt (fun s : ℝ ↦ s - 1) 1 t :=
      Eventually.of_forall fun t _ ↦ (hasDerivAt_id t).sub_const 1
    have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac hf_ae hw_ae
    simp only [mul_one] at hibp
    set I : ℝ := (∫ t in (0 : ℝ)..1, f t) - f 0
    have hI_eq : I = ∫ t in (0 : ℝ)..1, deriv f t * (1 - t) := by
      have hcongr : ∫ t in (0 : ℝ)..1, deriv f t * (t - 1) =
          -(∫ t in (0 : ℝ)..1, deriv f t * (1 - t)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      dsimp only [I]
      linarith [hibp, hcongr]
    have hfd_ii : IntervalIntegrable (deriv f) volume 0 1 :=
      hf_ac.intervalIntegrable_deriv_of_finiteDimensional
    have hfd_sq_ii : IntervalIntegrable (fun t ↦ (deriv f t) ^ 2) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
      refine Integrable.of_bound ((measurable_deriv f).pow_const 2).aestronglyMeasurable
        ((K : ℝ) ^ 2) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hf) 2
    have hcross_ii : IntervalIntegrable (fun t ↦ deriv f t * (1 - t)) volume 0 1 :=
      hfd_ii.mul_continuousOn (continuousOn_const.sub continuousOn_id)
    have hpoly_ii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
    have hpoly_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -((1 - t) ^ 3 / 3))
        (f' := fun t : ℝ ↦ (1 - t) ^ 2) (a := 0) (b := 1)
        (fun t _ ↦ by
          have hd_cub := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3).div_const
            3).neg
          exact hd_cub.congr_deriv (by dsimp; ring))
        hpoly_ii
      linarith [show -(((1 : ℝ) - 1) ^ 3 / 3) - -(((1 : ℝ) - 0) ^ 3 / 3) = 1 / 3 by norm_num]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv f t - 3 * I * (1 - t)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : (fun t : ℝ ↦ (deriv f t - 3 * I * (1 - t)) ^ 2) =
        fun t ↦ ((deriv f t) ^ 2 - 6 * I * (deriv f t * (1 - t))) + 9 * I ^ 2 * (1 - t) ^ 2 := by
      ext t; ring
    rw [hexp,
      intervalIntegral.integral_add (hfd_sq_ii.sub (hcross_ii.const_mul (6 * I)))
        (hpoly_ii.const_mul (9 * I ^ 2)),
      intervalIntegral.integral_sub hfd_sq_ii (hcross_ii.const_mul (6 * I)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hI_eq, hpoly_val] at hnn
    have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv f t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    linarith
  cases b
  · exact h_at_zero hg
  · simp only [↓reduceIte]
    let rev01 : ℝ → ℝ := fun t ↦ 1 - t
    let g_rev : ℝ → ℝ := g ∘ rev01
    have hrev01_lip : LipschitzWith 1 rev01 :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        dsimp only [rev01]
        have : (1 - x) - (1 - y) = -(x - y) := by ring
        rw [this, abs_neg]
    have hrev_lip : LipschitzWith K g_rev := by
      simpa [g_rev, mul_one] using hg.comp hrev01_lip
    have h0 := h_at_zero hrev_lip
    have hint1 : ∫ t in (0 : ℝ)..1, g_rev t = ∫ t in (0 : ℝ)..1, g t := by
      dsimp only [g_rev, Function.comp_apply, rev01]
      simp [intervalIntegral.integral_comp_sub_left]
    have hder_rev : ∀ᵐ t ∂volume, (deriv g_rev t) ^ 2 = (deriv g (1 - t)) ^ 2 := by
      have hmp : MeasurePreserving rev01 (volume : Measure ℝ) (volume : Measure ℝ) :=
        volume.measurePreserving_sub_left (1 : ℝ)
      have hae_sub : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ g (1 - t) :=
        hmp.quasiMeasurePreserving.ae hg.ae_differentiableAt
      filter_upwards [hae_sub] with t ht
      have hd := ht.hasDerivAt.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have hd' : HasDerivAt g_rev (deriv g (1 - t) * (0 - 1)) t := hd
      rw [hd'.deriv]
      ring
    have hint2 : ∫ t in (0 : ℝ)..1, (deriv g_rev t) ^ 2 =
        ∫ t in (0 : ℝ)..1, (deriv g t) ^ 2 := by
      rw [intervalIntegral.integral_congr_ae (hder_rev.mono fun _ h _ ↦ h)]
      simpa using intervalIntegral.integral_comp_sub_left (fun s ↦ (deriv g s) ^ 2) (1 : ℝ)
        (a := 0) (b := 1)
    have hg0 : g_rev 0 = g 1 := by simp [g_rev, rev01]
    rwa [hint1, hint2, hg0] at h0

/-- Multi-dimensional `[0, 1]^m` Neumann Poincaré + coordinate-slice energy decomposition via
`TauCeti.Probability.efronStein` and `TauCeti.lintegral_pi_update`. -/
private theorem boxPi_poincare_and_slice_energy (m : ℕ) {K : ℝ≥0} {g : Euc m → ℝ}
    (hg : LipschitzWith K g) :
    let G : (Fin m → ℝ) → ℝ := fun z ↦ g (WithLp.toLp 2 z)
    (∫ z, (G z - ∫ w, G w ∂boxPiMeasure m) ^ 2 ∂boxPiMeasure m ≤
      Real.pi⁻¹ ^ 2 * ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m) ∧
    (∀ (k : Fin m) (b : Bool),
      ((∫ z, G z ∂boxPiMeasure m) -
          ∫ z, G (Function.update z k (if b then 1 else 0)) ∂boxPiMeasure m) ^ 2 ≤
        (4 / 9 : ℝ) * ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m) := by
  intro G
  have hG_cont : Continuous G :=
    hg.continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ)
  have hG_meas : Measurable G := hG_cont.measurable
  have hG_L2 : MemLp G 2 (boxPiMeasure m) := by
    have hae_box : ∀ᵐ z ∂boxPiMeasure m, z ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
      rw [boxPiMeasure_eq_restrict]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    refine MemLp.of_bound hG_meas.aestronglyMeasurable
      (|g 0| + (K : ℝ) * Real.sqrt m) (hae_box.mono fun z hz ↦ ?_)
    have hnorm_z : ‖WithLp.toLp 2 z‖ ≤ Real.sqrt m := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ k : Fin m, ‖(WithLp.toLp 2 z) k‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk := hz k (Set.mem_univ k)
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [hk.1, hk.2]
        _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
    have hlip0 := hg.dist_le_mul (WithLp.toLp 2 z) 0
    rw [Real.dist_eq, dist_zero_right] at hlip0
    rw [Real.norm_eq_abs]
    have htri : |G z| ≤ |g 0| + |G z - g 0| := by
      dsimp only [G]
      linarith [abs_sub_abs_le_abs_sub (g (WithLp.toLp 2 z)) (g 0)]
    have hmul_le : (K : ℝ) * ‖WithLp.toLp 2 z‖ ≤ (K : ℝ) * Real.sqrt m :=
      mul_le_mul_of_nonneg_left hnorm_z K.coe_nonneg
    dsimp only [G] at htri ⊢
    linarith
  let D : Fin m → (Fin m → ℝ) → ℝ :=
    fun k z ↦ deriv (fun s ↦ G (Function.update z k s)) (z k)
  have hslice_lip : ∀ (k : Fin m) (z : Fin m → ℝ),
      LipschitzWith K (fun s : ℝ ↦ G (Function.update z k s)) := by
    intro k z
    have h1 : LipschitzWith 1 (fun s : ℝ ↦ WithLp.toLp 2 (Function.update z k s)) := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
      have hsq : ‖WithLp.toLp 2 (Function.update z k s₁) -
          WithLp.toLp 2 (Function.update z k s₂)‖ ^ 2 = (s₁ - s₂) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hk : ‖(WithLp.toLp 2 (Function.update z k s₁) -
            WithLp.toLp 2 (Function.update z k s₂)) k‖ ^ 2 = (s₁ - s₂) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        have hrest : ∑ j ∈ Finset.univ.erase k,
            ‖(WithLp.toLp 2 (Function.update z k s₁) -
              WithLp.toLp 2 (Function.update z k s₂)) j‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [hjk]
        rw [hk, hrest, add_zero]
      have habs : ‖WithLp.toLp 2 (Function.update z k s₁) -
          WithLp.toLp 2 (Function.update z k s₂)‖ = |s₁ - s₂| :=
        (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm)
      exact habs.le
    simpa [G, mul_one, Function.comp_def] using hg.comp h1
  have hD_meas : ∀ k : Fin m, Measurable (D k) := by
    intro k
    have hcont_upd : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ G (Function.update p.1 k p.2)) := by
      refine hG_cont.comp (continuous_pi fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_snd
      · have hc : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ p.1 j) :=
          (continuous_apply j).comp continuous_fst
        simpa [hjk] using hc
    exact (measurable_deriv_with_param (f := fun (z : Fin m → ℝ) (s : ℝ) ↦
      G (Function.update z k s)) hcont_upd).comp (measurable_id.prodMk (measurable_pi_apply k))
  have hD_le : ∀ (k : Fin m) (z : Fin m → ℝ), |D k z| ≤ K := by
    intro k z
    simpa [D, Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (hslice_lip k z)
  have hD_L2 : ∀ k : Fin m, MemLp (D k) 2 (boxPiMeasure m) := fun k ↦
    MemLp.of_bound (hD_meas k).aestronglyMeasurable K
      (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hD_le k z)
  have hD_sq_int : ∀ k : Fin m, Integrable (fun z ↦ (D k z) ^ 2) (boxPiMeasure m) := fun k ↦
    ((memLp_two_iff_integrable_sq_norm (hD_meas k).aestronglyMeasurable).mp (hD_L2 k)).congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hD_upd : ∀ (k : Fin m) (z : Fin m → ℝ) (t : ℝ),
      D k (Function.update z k t) = deriv (fun s ↦ G (Function.update z k s)) t := by
    intro k z t
    dsimp only [D]
    simp_rw [Function.update_idem, Function.update_self]
  have hsum_D_eq_fderiv :
      (∑ k : Fin m, ∫ z, (D k z) ^ 2 ∂boxPiMeasure m) =
        ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m := by
    rw [← bochner_integral_finset_sum Finset.univ (fun k _ ↦ hD_sq_int k)]
    have hae_diff_euc : ∀ᵐ y ∂(volume : Measure (Euc m)), DifferentiableAt ℝ g y :=
      hg.ae_differentiableAt
    have hae_diff_pi : ∀ᵐ z ∂(volume : Measure (Fin m → ℝ)),
        DifferentiableAt ℝ g (WithLp.toLp 2 z) :=
      (PiLp.volume_preserving_toLp (Fin m)).quasiMeasurePreserving.ae hae_diff_euc
    have hae_diff_box : ∀ᵐ z ∂boxPiMeasure m, DifferentiableAt ℝ g (WithLp.toLp 2 z) := by
      rw [boxPiMeasure_eq_restrict]
      exact ae_restrict_of_ae hae_diff_pi
    refine integral_congr_ae (hae_diff_box.mono fun z hz ↦ ?_)
    have hDk_eq : ∀ k : Fin m, D k z = (fderiv ℝ g (WithLp.toLp 2 z)) (eucBasis k) := by
      intro k
      have hcurve : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update z k s)) =
          fun s : ℝ ↦ WithLp.toLp 2 z + (s - z k) • eucBasis k := by
        ext s j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      have hd_curve : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update z k s))
          (eucBasis k) (z k) := by
        rw [hcurve]
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - z k) • eucBasis k) ((1 : ℝ) • eucBasis k) (z k) :=
          ((hasDerivAt_id (z k)).sub_const (z k)).smul_const (eucBasis k)
        simpa using h1.const_add (WithLp.toLp 2 z)
      have hfd_z : HasFDerivAt g (fderiv ℝ g (WithLp.toLp 2 z))
          (WithLp.toLp 2 (Function.update z k (z k))) := by
        rw [Function.update_eq_self]
        exact hz.hasFDerivAt
      exact (hfd_z.comp_hasDerivAt (z k) hd_curve).deriv
    simp_rw [hDk_eq]
    set L := fderiv ℝ g (WithLp.toLp 2 z)
    set w : Euc m := (InnerProductSpace.toDual ℝ (Euc m)).symm L
    have hw_norm : ‖w‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
    have hw_coord : ∀ k : Fin m, L (eucBasis k) = w k := fun k ↦ by
      have h1 : ⟪w, eucBasis k⟫ = L (eucBasis k) := InnerProductSpace.toDual_symm_apply
      rw [← h1, real_inner_comm, inner_eucBasis_left]
    simp_rw [hw_coord]
    rw [← hw_norm, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  constructor
  · have hes := TauCeti.Probability.efronStein (fun _ : Fin m ↦ unitIntervalProb) hG_meas hG_L2
    have hterm_le : ∀ k : Fin m,
        (∫⁻ z, evariance (fun t ↦ G (Function.update z k t)) unitIntervalProb ∂boxPiMeasure m) ≤
          ENNReal.ofReal (Real.pi⁻¹ ^ 2 * ∫ z, (D k z) ^ 2 ∂boxPiMeasure m) := by
      intro k
      have hslice_L2 : ∀ z : Fin m → ℝ,
          MemLp (fun t ↦ G (Function.update z k t)) 2 unitIntervalProb := by
        intro z
        have hae_01 : ∀ᵐ t ∂unitIntervalProb, t ∈ Set.Icc (0 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Icc
        refine MemLp.of_bound (hslice_lip k z).continuous.measurable.aestronglyMeasurable
          (|G (Function.update z k 0)| + (K : ℝ)) (hae_01.mono fun t ht ↦ ?_)
        have hl0 := (hslice_lip k z).dist_le_mul t 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hl0
        rw [Real.norm_eq_abs]
        have htri := abs_sub_abs_le_abs_sub (G (Function.update z k t)) (G (Function.update z k 0))
        nlinarith [ht.2, K.coe_nonneg]
      have hpt : ∀ z : Fin m → ℝ,
          evariance (fun t ↦ G (Function.update z k t)) unitIntervalProb ≤
            ENNReal.ofReal
              (Real.pi⁻¹ ^ 2 * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb) := by
        intro z
        rw [← ofReal_variance (hslice_L2 z)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw := neumann_wirtinger_unitInterval (hslice_lip k z)
        simpa [hD_upd k z] using hw
      have hupd_eq :
          ∫ z, (∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb) ∂boxPiMeasure m =
            ∫ z, (D k z) ^ 2 ∂boxPiMeasure m :=
        TauCeti.integral_integral_update_pi (fun _ : Fin m ↦ unitIntervalProb) k (hD_sq_int k)
      have hmeas_inner : Integrable
          (fun z : Fin m → ℝ ↦
            Real.pi⁻¹ ^ 2 * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
          (boxPiMeasure m) := by
        have hmp_u := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin m ↦ unitIntervalProb) k
        have hint_p := hmp_u.integrable_comp_of_integrable (hD_sq_int k)
        exact hint_p.integral_prod_left.const_mul (Real.pi⁻¹ ^ 2)
      calc ∫⁻ z, evariance (fun t ↦ G (Function.update z k t)) unitIntervalProb ∂boxPiMeasure m
          ≤ ∫⁻ z, ENNReal.ofReal
              (Real.pi⁻¹ ^ 2 * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
              ∂boxPiMeasure m := lintegral_mono hpt
        _ = ENNReal.ofReal
              (∫ z, (Real.pi⁻¹ ^ 2 * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
                ∂boxPiMeasure m) :=
            (ofReal_integral_eq_lintegral_ofReal hmeas_inner
              (Eventually.of_forall fun _ ↦
                mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).symm
        _ = ENNReal.ofReal (Real.pi⁻¹ ^ 2 * ∫ z, (D k z) ^ 2 ∂boxPiMeasure m) := by
            rw [MeasureTheory.integral_const_mul, hupd_eq]
    have hvar_enn : evariance G (boxPiMeasure m) ≤
        ENNReal.ofReal
          (Real.pi⁻¹ ^ 2 * ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m) := by
      calc evariance G (boxPiMeasure m)
          ≤ ∑ k : Fin m,
              ENNReal.ofReal (Real.pi⁻¹ ^ 2 * ∫ z, (D k z) ^ 2 ∂boxPiMeasure m) :=
            hes.trans (Finset.sum_le_sum fun k _ ↦ hterm_le k)
        _ = ENNReal.ofReal
              (∑ k : Fin m, Real.pi⁻¹ ^ 2 * ∫ z, (D k z) ^ 2 ∂boxPiMeasure m) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).symm
        _ = ENNReal.ofReal
              (Real.pi⁻¹ ^ 2 * ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m) := by
            rw [← Finset.mul_sum, hsum_D_eq_fderiv]
    rw [← ofReal_variance hG_L2] at hvar_enn
    have hvar_real := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hvar_enn
    rwa [variance_eq_integral hG_L2.aemeasurable] at hvar_real
  · intro k b
    let c_b : ℝ := if b then 1 else 0
    let hk_fn : (Fin m → ℝ) → ℝ :=
      fun z ↦ (∫ t, G (Function.update z k t) ∂unitIntervalProb) - G (Function.update z k c_b)
    have hG_int : Integrable G (boxPiMeasure m) := hG_L2.integrable one_le_two
    have hmp_u := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin m ↦ unitIntervalProb) k
    have hint_avg : Integrable (fun z ↦ ∫ t, G (Function.update z k t) ∂unitIntervalProb)
        (boxPiMeasure m) :=
      (hmp_u.integrable_comp_of_integrable hG_int).integral_prod_left
    have hcont_cb : Continuous (fun z : Fin m → ℝ ↦ G (Function.update z k c_b)) := by
      refine hG_cont.comp (continuous_pi fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_const
      · simpa [hjk] using continuous_apply j
    have hcb_L2 : MemLp (fun z : Fin m → ℝ ↦ G (Function.update z k c_b)) 2 (boxPiMeasure m) := by
      have hae_box : ∀ᵐ z ∂boxPiMeasure m, z ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
        rw [boxPiMeasure_eq_restrict]
        exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      refine MemLp.of_bound hcont_cb.measurable.aestronglyMeasurable
        (|g 0| + (K : ℝ) * Real.sqrt m) (hae_box.mono fun z hz ↦ ?_)
      have hz_upd : Function.update z k c_b ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk; dsimp only [c_b]; rw [Function.update_self]; cases b <;> norm_num
        · simpa [hjk] using hz j (Set.mem_univ j)
      have hnorm_u : ‖WithLp.toLp 2 (Function.update z k c_b)‖ ≤ Real.sqrt m := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt ?_
        calc ∑ r : Fin m, ‖(WithLp.toLp 2 (Function.update z k c_b)) r‖ ^ 2
            ≤ ∑ _r : Fin m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hr := hz_upd r (Set.mem_univ r)
              rw [Real.norm_eq_abs, sq_abs]
              nlinarith [hr.1, hr.2]
          _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      have hlip0 := hg.dist_le_mul (WithLp.toLp 2 (Function.update z k c_b)) 0
      rw [Real.dist_eq, dist_zero_right] at hlip0
      rw [Real.norm_eq_abs]
      have htri := abs_sub_abs_le_abs_sub (g (WithLp.toLp 2 (Function.update z k c_b))) (g 0)
      have hmul_le : (K : ℝ) * ‖WithLp.toLp 2 (Function.update z k c_b)‖ ≤
          (K : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hnorm_u K.coe_nonneg
      dsimp only [G]
      linarith
    have hhk_pt : ∀ z : Fin m → ℝ,
        (hk_fn z) ^ 2 ≤
          (4 / 9 : ℝ) * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb := by
      intro z
      have he := endpoint_mean_sq_le_unitInterval (hslice_lip k z) b
      simpa [hk_fn, c_b, hD_upd k z] using he
    have hhk_L2 : MemLp hk_fn 2 (boxPiMeasure m) := by
      have hm_hk : AEStronglyMeasurable hk_fn (boxPiMeasure m) :=
        hint_avg.aestronglyMeasurable.sub hcont_cb.aestronglyMeasurable
      refine MemLp.of_bound hm_hk K (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := hhk_pt z
      have h2 : ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb ≤ (K : ℝ) ^ 2 := by
        have hm_t : Measurable (fun t : ℝ ↦ (D k (Function.update z k t)) ^ 2) := by
          simp_rw [hD_upd k z]
          exact (measurable_deriv _).pow_const 2
        calc ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb
            ≤ ∫ _t, (K : ℝ) ^ 2 ∂unitIntervalProb := by
              refine integral_mono
                (Integrable.of_bound hm_t.aestronglyMeasurable
                  ((K : ℝ) ^ 2) (Eventually.of_forall fun t ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hD_le k _) 2))
                (integrable_const _) fun t ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hD_le k _) 2
          _ = (K : ℝ) ^ 2 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]
      have hsq_le : |hk_fn z| ^ 2 ≤ (K : ℝ) ^ 2 := by
        rw [sq_abs]
        nlinarith [K.coe_nonneg]
      nlinarith [abs_nonneg (hk_fn z), K.coe_nonneg]
    have hhk_sq_int : Integrable (fun z ↦ (hk_fn z) ^ 2) (boxPiMeasure m) :=
      ((memLp_two_iff_integrable_sq_norm hhk_L2.aestronglyMeasurable).mp hhk_L2).congr
        (Eventually.of_forall fun z ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hrhs_int : Integrable
        (fun z : Fin m → ℝ ↦
          (4 / 9 : ℝ) * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
        (boxPiMeasure m) :=
      ((hmp_u.integrable_comp_of_integrable (hD_sq_int k)).integral_prod_left).const_mul (4 / 9)
    have hjensen : (∫ z, hk_fn z ∂boxPiMeasure m) ^ 2 ≤ ∫ z, (hk_fn z) ^ 2 ∂boxPiMeasure m := by
      have hv := ProbabilityTheory.variance_nonneg hk_fn (boxPiMeasure m)
      rw [ProbabilityTheory.variance_eq_sub hhk_L2] at hv
      simpa only [Pi.pow_apply, sub_nonneg] using hv
    have hmean_hk : ∫ z, hk_fn z ∂boxPiMeasure m =
        (∫ z, G z ∂boxPiMeasure m) -
          ∫ z, G (Function.update z k c_b) ∂boxPiMeasure m := by
      dsimp only [hk_fn]
      rw [integral_sub hint_avg (hcb_L2.integrable one_le_two)]
      congr 1
      exact TauCeti.integral_integral_update_pi (fun _ : Fin m ↦ unitIntervalProb) k hG_int
    have hupd_D : ∫ z, (∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
        ∂boxPiMeasure m = ∫ z, (D k z) ^ 2 ∂boxPiMeasure m :=
      TauCeti.integral_integral_update_pi (fun _ : Fin m ↦ unitIntervalProb) k (hD_sq_int k)
    calc ((∫ z, G z ∂boxPiMeasure m) -
            ∫ z, G (Function.update z k c_b) ∂boxPiMeasure m) ^ 2
        = (∫ z, hk_fn z ∂boxPiMeasure m) ^ 2 := by rw [hmean_hk]
      _ ≤ ∫ z, (hk_fn z) ^ 2 ∂boxPiMeasure m := hjensen
      _ ≤ ∫ z, ((4 / 9 : ℝ) * ∫ t, (D k (Function.update z k t)) ^ 2 ∂unitIntervalProb)
            ∂boxPiMeasure m := integral_mono hhk_sq_int hrhs_int hhk_pt
      _ = (4 / 9 : ℝ) * ∫ z, (D k z) ^ 2 ∂boxPiMeasure m := by
          rw [MeasureTheory.integral_const_mul, hupd_D]
      _ ≤ (4 / 9 : ℝ) * ∑ r : Fin m, ∫ z, (D r z) ^ 2 ∂boxPiMeasure m := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum
            (f := fun r : Fin m ↦ ∫ z, (D r z) ^ 2 ∂boxPiMeasure m)
            (fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
      _ = (4 / 9 : ℝ) * ∫ z, ‖fderiv ℝ g (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure m := by
          rw [hsum_D_eq_fderiv]

/-- Projection `(Fin d → ℝ) → (Fin (d - 1) → ℝ)` dropping coordinate `i`, measure-preserving from
`boxPiMeasure d` to `boxPiMeasure (d - 1)`. -/
def dropCoordPi {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) (x : Fin d → ℝ) : Fin (d - 1) → ℝ :=
  fun k ↦ x ((finSubAddEquiv hd1).symm (((finSubAddEquiv hd1) i).succAbove k))

private theorem measurePreserving_dropCoordPi {d : ℕ} (hd1 : 1 ≤ d) (i : Fin d) :
    MeasurePreserving (dropCoordPi hd1 i) (boxPiMeasure d) (boxPiMeasure (d - 1)) := by
  let emb : Fin (d - 1) ↪ Fin d :=
    ⟨fun k ↦ (finSubAddEquiv hd1).symm (((finSubAddEquiv hd1) i).succAbove k),
      fun k₁ k₂ h ↦ Fin.succAbove_right_injective ((finSubAddEquiv hd1).symm.injective h)⟩
  exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin d ↦ unitIntervalProb) emb

/-- **Dimension-Free Continuum Boundary Spectral Gap Sandwich on $Q_d = [0, 1]^d$**
(`eq:hypercube-continuum-gap`, `AlexandrovSpectralPolytopes-2026.tex` L811–815, L833–862):
for every $d \ge 3$,
$$\frac{1}{\frac{8}{9} + \pi^{-2}} \le \lambda_1(\partial Q_d, d_{\partial Q_d}, \mu)
  \le \frac{12(d - 1)}{d + 2} < 12.$$ -/
theorem thm_hypercube_boundary_lambda1_sandwich (d : ℕ) (hd : 3 ≤ d) :
    (8 / 9 + Real.pi⁻¹ ^ 2)⁻¹ ≤ continuumSpectralGap (unitHypercube d hd) ∧
    continuumSpectralGap (unitHypercube d hd) ≤ 12 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧
    12 * ((d : ℝ) - 1) / ((d : ℝ) + 2) < 12 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < 2 * (d : ℝ) := by linarith
  set Q := unitHypercube d hd
  refine ⟨?_, ?_, v3_hypercube_upper_lt_twelve hd_real⟩
  · -- ====================================================================
    -- PART 1: LOWER BOUND `(8 / 9 + Real.pi⁻¹ ^ 2)⁻¹ ≤ continuumSpectralGap Q`
    -- ====================================================================
    refine le_csInf (continuumRayleighSet_nonempty Q hd2) ?_
    rintro q ⟨u, ⟨K, hu_lip⟩, hu_mean, hu2_pos, rfl⟩
    set g_p : Fin d × Bool → Euc (d - 1) → ℝ := fun p ↦ u ∘ unitFacetParam d hd p
    set G_p : Fin d × Bool → (Fin (d - 1) → ℝ) → ℝ :=
      fun p z ↦ g_p p (WithLp.toLp 2 z)
    have hgp_lip : ∀ p : Fin d × Bool, LipschitzWith K (g_p p) := fun p ↦ by
      simpa [g_p, mul_one] using hu_lip.comp (lipschitzWith_unitFacetParam d hd p)
    set a_p : Fin d × Bool → ℝ := fun p ↦ ∫ z, G_p p z ∂boxPiMeasure (d - 1)
    set E_p : Fin d × Bool → ℝ :=
      fun p ↦ ∫ z, ‖fderiv ℝ (g_p p) (WithLp.toLp 2 z)‖ ^ 2 ∂boxPiMeasure (d - 1)
    have hEp_nn : ∀ p : Fin d × Bool, 0 ≤ E_p p := fun p ↦
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_ap : ∑ p : Fin d × Bool, a_p p = 0 := by
      have hm := hu_mean
      rw [integral_boundaryMeasure_unitHypercube d hd hu_lip.continuous] at hm
      exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero hd_pos.ne')
    have hfacet_l2 : ∀ p : Fin d × Bool,
        ∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1) ≤
          Real.pi⁻¹ ^ 2 * E_p p + (a_p p) ^ 2 := by
      intro p
      have hpoin := (boxPi_poincare_and_slice_energy (d - 1) (hgp_lip p)).1
      have hGp_cont : Continuous (G_p p) :=
        (hgp_lip p).continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin (d - 1) ↦ ℝ)
      have hGp_L2 : MemLp (G_p p) 2 (boxPiMeasure (d - 1)) := by
        have hae_box : ∀ᵐ z ∂boxPiMeasure (d - 1),
            z ∈ Set.univ.pi fun _ : Fin (d - 1) ↦ Set.Icc (0 : ℝ) 1 := by
          rw [boxPiMeasure_eq_restrict]
          exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        refine MemLp.of_bound hGp_cont.measurable.aestronglyMeasurable
          (|g_p p 0| + (K : ℝ) * Real.sqrt (d - 1 : ℕ)) (hae_box.mono fun z hz ↦ ?_)
        have hnz : ‖WithLp.toLp 2 z‖ ≤ Real.sqrt (d - 1 : ℕ) := by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ k : Fin (d - 1), ‖(WithLp.toLp 2 z) k‖ ^ 2
              ≤ ∑ _k : Fin (d - 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
                have hk := hz k (Set.mem_univ k)
                rw [Real.norm_eq_abs, sq_abs]; nlinarith [hk.1, hk.2]
            _ = ((d - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hl0 := (hgp_lip p).dist_le_mul (WithLp.toLp 2 z) 0
        rw [Real.dist_eq, dist_zero_right] at hl0
        rw [Real.norm_eq_abs]
        have htri := abs_sub_abs_le_abs_sub (g_p p (WithLp.toLp 2 z)) (g_p p 0)
        have hmul_le : (K : ℝ) * ‖WithLp.toLp 2 z‖ ≤ (K : ℝ) * Real.sqrt (d - 1 : ℕ) :=
          mul_le_mul_of_nonneg_left hnz K.coe_nonneg
        dsimp only [G_p]
        linarith
      have hvar_sub := ProbabilityTheory.variance_eq_sub hGp_L2
      rw [variance_eq_integral hGp_L2.aemeasurable] at hvar_sub
      change ∫ z, (G_p p z - a_p p) ^ 2 ∂boxPiMeasure (d - 1) =
        (∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1)) - (a_p p) ^ 2 at hvar_sub
      linarith
    have hperp_le : ∀ p q' : Fin d × Bool, p.1 ≠ q'.1 →
        (a_p p - a_p q') ^ 2 ≤ (8 / 9 : ℝ) * (E_p p + E_p q') := by
      intro p q' hij
      set i := p.1
      set b := p.2
      set j := q'.1
      set η := q'.2
      set c_b : ℝ := if b then 1 else 0
      set c_η : ℝ := if η then 1 else 0
      set e := finSubAddEquiv hd1
      obtain ⟨k_ij, hk_ij⟩ := Fin.exists_succAbove_eq (e.injective.ne hij.symm)
      obtain ⟨k_ji, hk_ji⟩ := Fin.exists_succAbove_eq (e.injective.ne hij)
      have hj_eq : e.symm ((e i).succAbove k_ij) = j := by rw [hk_ij, e.symm_apply_apply]
      have hi_eq : e.symm ((e j).succAbove k_ji) = i := by rw [hk_ji, e.symm_apply_apply]
      have hmp_i := measurePreserving_dropCoordPi hd1 i
      have hmp_j := measurePreserving_dropCoordPi hd1 j
      let f_i_eta : (Fin (d - 1) → ℝ) → ℝ := fun z ↦ G_p p (Function.update z k_ij c_η)
      let f_j_b : (Fin (d - 1) → ℝ) → ℝ := fun z ↦ G_p q' (Function.update z k_ji c_b)
      have hf_i_cont : Continuous f_i_eta := by
        refine ((hgp_lip p).continuous.comp (PiLp.continuous_toLp 2 _)).comp
          (continuous_pi fun r ↦ ?_)
        by_cases hr : r = k_ij
        · subst hr; simpa using continuous_const
        · simpa [hr] using continuous_apply r
      have hf_j_cont : Continuous f_j_b := by
        refine ((hgp_lip q').continuous.comp (PiLp.continuous_toLp 2 _)).comp
          (continuous_pi fun r ↦ ?_)
        by_cases hr : r = k_ji
        · subst hr; simpa using continuous_const
        · simpa [hr] using continuous_apply r
      have hpull_i : ∫ z, f_i_eta z ∂boxPiMeasure (d - 1) =
          ∫ x, f_i_eta (dropCoordPi hd1 i x) ∂boxPiMeasure d := by
        rw [← hmp_i.map_eq,
          integral_map hmp_i.measurable.aemeasurable hf_i_cont.aestronglyMeasurable]
      have hpull_j : ∫ z, f_j_b z ∂boxPiMeasure (d - 1) =
          ∫ x, f_j_b (dropCoordPi hd1 j x) ∂boxPiMeasure d := by
        rw [← hmp_j.map_eq,
          integral_map hmp_j.measurable.aemeasurable hf_j_cont.aestronglyMeasurable]
      have hpt_ridge : ∀ x : Fin d → ℝ,
          f_i_eta (dropCoordPi hd1 i x) = f_j_b (dropCoordPi hd1 j x) := by
        intro x
        dsimp only [f_i_eta, f_j_b, G_p, g_p, Function.comp_apply]
        congr 1
        apply BoundaryPoint.ext
        change insertCoord hd1 i c_b
            (clampUnitBox (d - 1)
              (WithLp.toLp 2 (Function.update (dropCoordPi hd1 i x) k_ij c_η))) =
          insertCoord hd1 j c_η
            (clampUnitBox (d - 1)
              (WithLp.toLp 2 (Function.update (dropCoordPi hd1 j x) k_ji c_b)))
        have hcb_01 : clamp01 c_b = c_b := by
          dsimp only [c_b]; cases b <;> simp [clamp01]
        have hcη_01 : clamp01 c_η = c_η := by
          dsimp only [c_η]; cases η <;> simp [clamp01]
        have hlhs_coord : ∀ r : Fin d,
            (insertCoord hd1 i c_b
              (clampUnitBox (d - 1) (WithLp.toLp 2
                (Function.update (dropCoordPi hd1 i x) k_ij c_η)))) r =
            Function.update (Function.update (fun s ↦ clamp01 (x s)) j c_η) i c_b r := by
          intro r
          by_cases hri : r = i
          · subst hri
            rw [insertCoord_same, Function.update_self]
          · obtain ⟨kr, hkr⟩ := Fin.exists_succAbove_eq (e.injective.ne hri)
            have hr_eq : r = e.symm ((e i).succAbove kr) := by rw [hkr, e.symm_apply_apply]
            rw [hr_eq, insertCoord_succAbove, Function.update_of_ne (hr_eq ▸ hri)]
            change clamp01 (Function.update (dropCoordPi hd1 i x) k_ij c_η kr) = _
            by_cases hkr_ij : kr = k_ij
            · subst hkr_ij
              rw [hj_eq, Function.update_self, Function.update_self, hcη_01]
            · have hr_ne_j : e.symm ((e i).succAbove kr) ≠ j := by
                rw [← hj_eq]
                exact e.symm.injective.ne ((Fin.succAbove_right_injective).ne hkr_ij)
              rw [Function.update_of_ne hkr_ij, Function.update_of_ne hr_ne_j]
              rfl
        have hrhs_coord : ∀ r : Fin d,
            (insertCoord hd1 j c_η
              (clampUnitBox (d - 1) (WithLp.toLp 2
                (Function.update (dropCoordPi hd1 j x) k_ji c_b)))) r =
            Function.update (Function.update (fun s ↦ clamp01 (x s)) i c_b) j c_η r := by
          intro r
          by_cases hrj : r = j
          · subst hrj
            rw [insertCoord_same, Function.update_self]
          · obtain ⟨kr, hkr⟩ := Fin.exists_succAbove_eq (e.injective.ne hrj)
            have hr_eq : r = e.symm ((e j).succAbove kr) := by rw [hkr, e.symm_apply_apply]
            rw [hr_eq, insertCoord_succAbove, Function.update_of_ne (hr_eq ▸ hrj)]
            change clamp01 (Function.update (dropCoordPi hd1 j x) k_ji c_b kr) = _
            by_cases hkr_ji : kr = k_ji
            · subst hkr_ji
              rw [hi_eq, Function.update_self, Function.update_self, hcb_01]
            · have hr_ne_i : e.symm ((e j).succAbove kr) ≠ i := by
                rw [← hi_eq]
                exact e.symm.injective.ne ((Fin.succAbove_right_injective).ne hkr_ji)
              rw [Function.update_of_ne hkr_ji, Function.update_of_ne hr_ne_i]
              rfl
        ext r
        rw [hlhs_coord r, hrhs_coord r, Function.update_comm hij.symm]
      have hridge_eq : ∫ z, f_i_eta z ∂boxPiMeasure (d - 1) =
          ∫ z, f_j_b z ∂boxPiMeasure (d - 1) := by
        rw [hpull_i, hpull_j]
        exact integral_congr_ae (Eventually.of_forall hpt_ridge)
      set R_val := ∫ z, f_i_eta z ∂boxPiMeasure (d - 1)
      have hb_i : (a_p p - R_val) ^ 2 ≤ (4 / 9 : ℝ) * E_p p :=
        (boxPi_poincare_and_slice_energy (d - 1) (hgp_lip p)).2 k_ij η
      have hb_j : (a_p q' - R_val) ^ 2 ≤ (4 / 9 : ℝ) * E_p q' := by
        rw [hridge_eq]
        exact (boxPi_poincare_and_slice_energy (d - 1) (hgp_lip q')).2 k_ji b
      have htwo := path_telescoping_sq_two (a_p p) R_val (a_p q')
      have hj_sym : (R_val - a_p q') ^ 2 = (a_p q' - R_val) ^ 2 := by ring
      linarith
    have hsum_perp_lb :
        4 * ((d : ℝ) - 1) * (∑ p : Fin d × Bool, (a_p p) ^ 2) ≤
          ∑ p : Fin d × Bool, ∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1),
            (a_p p - a_p q') ^ 2 := by
      have hsplit_p : ∀ p : Fin d × Bool,
          (∑ q' : Fin d × Bool, (a_p p - a_p q') ^ 2) =
            (∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1),
              (a_p p - a_p q') ^ 2) +
            (∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 = q'.1),
              (a_p p - a_p q') ^ 2) := fun p ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1)]
        congr 2
        ext q'
        simp
      have hfull_sum :
          (∑ p : Fin d × Bool, ∑ q' : Fin d × Bool, (a_p p - a_p q') ^ 2) =
            4 * (d : ℝ) * ∑ p : Fin d × Bool, (a_p p) ^ 2 := by
        have hinner : ∀ p : Fin d × Bool,
            ∑ q' : Fin d × Bool, (a_p p - a_p q') ^ 2 =
              2 * (d : ℝ) * (a_p p) ^ 2 - 2 * a_p p * (∑ q' : Fin d × Bool, a_p q') +
                ∑ q' : Fin d × Bool, (a_p q') ^ 2 := fun p ↦ by
          have hexp : ∀ q' : Fin d × Bool,
              (a_p p - a_p q') ^ 2 = ((a_p p) ^ 2 - 2 * a_p p * a_p q') + (a_p q') ^ 2 :=
            fun _ ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
        simp_rw [hinner, hsum_ap, mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
      have hdiag_le :
          (∑ p : Fin d × Bool,
            ∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 = q'.1),
              (a_p p - a_p q') ^ 2) ≤
            4 * ∑ p : Fin d × Bool, (a_p p) ^ 2 := by
        have hprod_sum : ∀ f : Fin d × Bool → ℝ,
            (∑ p : Fin d × Bool, f p) = ∑ i : Fin d, (f (i, false) + f (i, true)) := by
          intro f
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [add_comm]
        rw [hprod_sum, hprod_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hfilt_i : Finset.univ.filter (fun q' : Fin d × Bool ↦ i = q'.1) =
            {(i, false), (i, true)} := by
          ext ⟨j, b'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          cases b' <;> simp [eq_comm]
        simp only [hfilt_i]
        have hne_ft : ((i, false) : Fin d × Bool) ≠ (i, true) := by simp
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne_ft), Finset.sum_singleton,
          Finset.sum_insert (Finset.notMem_singleton.mpr hne_ft), Finset.sum_singleton]
        nlinarith [sq_nonneg (a_p (i, false) + a_p (i, true))]
      have htot := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ hsplit_p p
      rw [Finset.sum_add_distrib, hfull_sum] at htot
      linarith
    have hsum_perp_ub :
        (∑ p : Fin d × Bool, ∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1),
          (a_p p - a_p q') ^ 2) ≤
          (32 / 9 : ℝ) * ((d : ℝ) - 1) * ∑ p : Fin d × Bool, E_p p := by
      have hcard_perp : ∀ i : Fin d,
          ((Finset.univ.filter (fun q' : Fin d × Bool ↦ i ≠ q'.1)).card : ℝ) =
            2 * ((d : ℝ) - 1) := by
        intro i
        have hbij : (Finset.univ.filter (fun q' : Fin d × Bool ↦ i ≠ q'.1)) =
            (Finset.univ.erase i) ×ˢ (Finset.univ : Finset Bool) := by
          ext ⟨j, b'⟩
          simp [eq_comm]
        rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_bool,
          Nat.cast_mul, Nat.cast_sub hd1]
        push_cast; ring
      calc ∑ p : Fin d × Bool, ∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1),
              (a_p p - a_p q') ^ 2
          ≤ ∑ p : Fin d × Bool, ∑ q' ∈ Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1),
              (8 / 9 : ℝ) * (E_p p + E_p q') :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q' hq' ↦
              hperp_le p q' (Finset.mem_filter.mp hq').2
        _ = (8 / 9 : ℝ) *
              ((∑ p : Fin d × Bool,
                  ((Finset.univ.filter (fun q' : Fin d × Bool ↦ p.1 ≠ q'.1)).card : ℝ) * E_p p) +
                (∑ p : Fin d × Bool, ∑ q' : Fin d × Bool,
                  if p.1 ≠ q'.1 then E_p q' else 0)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            congr 1
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_filter]
        _ = (32 / 9 : ℝ) * ((d : ℝ) - 1) * ∑ p : Fin d × Bool, E_p p := by
            have hswap_E :
                (∑ p : Fin d × Bool, ∑ q' : Fin d × Bool,
                  if p.1 ≠ q'.1 then E_p q' else 0) =
                ∑ q' : Fin d × Bool,
                  ((Finset.univ.filter (fun p : Fin d × Bool ↦ q'.1 ≠ p.1)).card : ℝ) * E_p q' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q' _ ↦ ?_
              have hsym : ∀ p : Fin d × Bool,
                  (if p.1 ≠ q'.1 then E_p q' else 0) = if q'.1 ≠ p.1 then E_p q' else 0 :=
                fun p ↦ by simp [ne_comm]
              simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hswap_E]
            simp_rw [hcard_perp, ← Finset.mul_sum]
            ring
    have hap_le_Ep :
        (∑ p : Fin d × Bool, (a_p p) ^ 2) ≤ (8 / 9 : ℝ) * ∑ p : Fin d × Bool, E_p p := by
      have hd_sub_pos : 0 < 4 * ((d : ℝ) - 1) := by linarith
      have hcomb := hsum_perp_lb.trans hsum_perp_ub
      exact le_of_mul_le_mul_left (by linarith) hd_sub_pos
    have htot_l2 :
        (∑ p : Fin d × Bool, ∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1)) ≤
          (8 / 9 + Real.pi⁻¹ ^ 2) * ∑ p : Fin d × Bool, E_p p := by
      have h1 : (∑ p : Fin d × Bool, ∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1)) ≤
          Real.pi⁻¹ ^ 2 * (∑ p : Fin d × Bool, E_p p) + ∑ p : Fin d × Bool, (a_p p) ^ 2 := by
        calc ∑ p : Fin d × Bool, ∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1)
            ≤ ∑ p : Fin d × Bool, (Real.pi⁻¹ ^ 2 * E_p p + (a_p p) ^ 2) :=
              Finset.sum_le_sum fun p _ ↦ hfacet_l2 p
          _ = Real.pi⁻¹ ^ 2 * (∑ p : Fin d × Bool, E_p p) + ∑ p : Fin d × Bool, (a_p p) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hu2_eq := integral_boundaryMeasure_unitHypercube d hd (Φ := fun x ↦ (u x) ^ 2)
      (hu_lip.continuous.pow 2)
    have henergy_eq := integral_localLipschitzConstant_sq_unitHypercube d hd hu_lip
    have hc_pos : 0 < (8 / 9 : ℝ) + Real.pi⁻¹ ^ 2 := by positivity
    have hbound_int :
        ∫ x, (u x) ^ 2 ∂boundaryMeasure Q ≤
          (8 / 9 + Real.pi⁻¹ ^ 2) *
            ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂boundaryMeasure Q := by
      change ∫ x, (u x) ^ 2 ∂boundaryMeasure (unitHypercube d hd) ≤
        (8 / 9 + Real.pi⁻¹ ^ 2) *
          ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2
            ∂boundaryMeasure (unitHypercube d hd)
      rw [hu2_eq, henergy_eq]
      calc (2 * (d : ℝ))⁻¹ * ∑ p : Fin d × Bool, ∫ z, (G_p p z) ^ 2 ∂boxPiMeasure (d - 1)
          ≤ (2 * (d : ℝ))⁻¹ * ((8 / 9 + Real.pi⁻¹ ^ 2) * ∑ p : Fin d × Bool, E_p p) :=
            mul_le_mul_of_nonneg_left htot_l2 (inv_nonneg.mpr hd_pos.le)
        _ = (8 / 9 + Real.pi⁻¹ ^ 2) * ((2 * (d : ℝ))⁻¹ * ∑ p : Fin d × Bool, E_p p) := by ring
    rw [le_div_iff₀ hu2_pos, inv_mul_le_iff₀ hc_pos]
    linarith
  · -- ====================================================================
    -- PART 2: UPPER BOUND `continuumSpectralGap Q ≤ 12 * (d - 1) / (d + 2)`
    -- ====================================================================
    let i₀ : Fin d := ⟨0, hd1⟩
    let u₀ : BoundaryPoint Q → ℝ := fun x ↦ x.val i₀ - 1 / 2
    have hu₀_lip : LipschitzWith 1 u₀ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have hcoord : |u₀ x - u₀ y| ≤ ‖x.val - y.val‖ := by
        dsimp only [u₀]
        have h1 : x.val i₀ - 1 / 2 - (y.val i₀ - 1 / 2) = (x.val - y.val) i₀ := by simp
        rw [h1, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x.val - y.val) i₀
      have hval := (BoundaryPoint.lipschitzWith_one_val Q).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, dist_eq_norm] at hval
      exact hcoord.trans hval
    have hae_box : ∀ᵐ z ∂boxPiMeasure (d - 1),
        z ∈ Set.univ.pi fun _ : Fin (d - 1) ↦ Set.Icc (0 : ℝ) 1 := by
      rw [boxPiMeasure_eq_restrict]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    have hprob_eq : ∀ φ : ℝ → ℝ, ∫ x, φ x ∂unitIntervalProb = ∫ x in (0 : ℝ)..1, φ x := by
      intro φ
      rw [unitIntervalProb, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hcoord_mean : ∀ k : Fin (d - 1),
        ∫ z, (z k - 1 / 2) ∂boxPiMeasure (d - 1) = 0 := by
      intro k
      have hint_z : Integrable (fun z : Fin (d - 1) → ℝ ↦ z k - 1 / 2) (boxPiMeasure (d - 1)) := by
        refine Integrable.of_bound
          (((continuous_apply k).sub continuous_const).measurable).aestronglyMeasurable 1
          (hae_box.mono fun z hz ↦ ?_)
        have hk := hz k (Set.mem_univ k)
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      unfold boxPiMeasure at hint_z ⊢
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin (d - 1) ↦ unitIntervalProb) k hint_z]
      have h1d : ∀ z : Fin (d - 1) → ℝ,
          ∫ t, (Function.update z k t k - 1 / 2) ∂unitIntervalProb = 0 := fun z ↦ by
        simp only [Function.update_self, hprob_eq]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (f' := fun t : ℝ ↦ t - 1 / 2)
          (a := 0) (b := 1)
          (fun t _ ↦ by
            simpa using (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).div_const 2)
          ((continuous_id.sub continuous_const).intervalIntegrable 0 1)
        linarith [show ((1 : ℝ) - 1 / 2) ^ 2 / 2 - ((0 : ℝ) - 1 / 2) ^ 2 / 2 = 0 by norm_num]
      simp_rw [h1d]
      simp
    have hcoord_sq : ∀ k : Fin (d - 1),
        ∫ z, (z k - 1 / 2) ^ 2 ∂boxPiMeasure (d - 1) = 1 / 12 := by
      intro k
      have hint_z2 : Integrable (fun z : Fin (d - 1) → ℝ ↦ (z k - 1 / 2) ^ 2)
          (boxPiMeasure (d - 1)) := by
        refine Integrable.of_bound
          ((((continuous_apply k).sub continuous_const).pow 2).measurable).aestronglyMeasurable 1
          (hae_box.mono fun z hz ↦ ?_)
        have hk := hz k (Set.mem_univ k)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hk.1, hk.2]
      unfold boxPiMeasure at hint_z2 ⊢
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin (d - 1) ↦ unitIntervalProb) k hint_z2]
      have h1d : ∀ z : Fin (d - 1) → ℝ,
          ∫ t, (Function.update z k t k - 1 / 2) ^ 2 ∂unitIntervalProb = 1 / 12 := fun z ↦ by
        simp only [Function.update_self, hprob_eq]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) (f' := fun t : ℝ ↦ (t - 1 / 2) ^ 2)
          (a := 0) (b := 1)
          (fun t _ ↦ by
            simpa using (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 3).div_const 3)
          (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1)
        linarith [show ((1 : ℝ) - 1 / 2) ^ 3 / 3 - ((0 : ℝ) - 1 / 2) ^ 3 / 3 = 1 / 12 by norm_num]
      simp_rw [h1d]
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set e := finSubAddEquiv hd1
    have hfacet_u₀ : ∀ p : Fin d × Bool,
        (∫ z, u₀ (unitFacetParam d hd p (WithLp.toLp 2 z)) ∂boxPiMeasure (d - 1) =
          if p.1 = i₀ then (if p.2 then 1 / 2 else -(1 / 2)) else 0) ∧
        (∫ z, (u₀ (unitFacetParam d hd p (WithLp.toLp 2 z))) ^ 2 ∂boxPiMeasure (d - 1) =
          if p.1 = i₀ then 1 / 4 else 1 / 12) ∧
        (∫ z, ‖fderiv ℝ (u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1) =
          if p.1 = i₀ then 0 else 1) := by
      intro p
      by_cases hp0 : p.1 = i₀
      · simp only [hp0, ↓reduceIte]
        have hconst_fn : u₀ ∘ unitFacetParam d hd p =
            fun _ : Euc (d - 1) ↦ (if p.2 then (1 : ℝ) else 0) - 1 / 2 := by
          ext y
          dsimp only [Function.comp_apply, u₀, unitFacetParam]
          rw [hp0, insertCoord_same]
        have hm1 : ∫ z, u₀ (unitFacetParam d hd p (WithLp.toLp 2 z)) ∂boxPiMeasure (d - 1) =
            if p.2 then 1 / 2 else -(1 / 2) := by
          change ∫ z, (u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z) ∂boxPiMeasure (d - 1) = _
          rw [hconst_fn, MeasureTheory.integral_const, probReal_univ, one_smul]
          cases p.2 <;> norm_num
        have hm2 : ∫ z, (u₀ (unitFacetParam d hd p (WithLp.toLp 2 z))) ^ 2 ∂boxPiMeasure (d - 1) =
            1 / 4 := by
          have hsq_fn : (fun z : Fin (d - 1) → ℝ ↦
              (u₀ (unitFacetParam d hd p (WithLp.toLp 2 z))) ^ 2) = fun _ ↦ 1 / 4 := by
            ext z
            change ((u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)) ^ 2 = 1 / 4
            rw [hconst_fn]; cases p.2 <;> norm_num
          rw [hsq_fn, MeasureTheory.integral_const, probReal_univ, one_smul]
        have hm3 : ∫ z, ‖fderiv ℝ (u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1) = 0 := by
          rw [hconst_fn]
          simp
        exact ⟨hm1, hm2, hm3⟩
      · simp only [hp0, ↓reduceIte]
        obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq (e.injective.ne (Ne.symm hp0))
        have hi₀_eq : i₀ = e.symm ((e p.1).succAbove k₀) := by rw [hk₀, e.symm_apply_apply]
        have hae_val : ∀ᵐ z ∂boxPiMeasure (d - 1),
            u₀ (unitFacetParam d hd p (WithLp.toLp 2 z)) = z k₀ - 1 / 2 := by
          refine hae_box.mono fun z hz ↦ ?_
          have hy_box : WithLp.toLp 2 z ∈ unitBox (d - 1) := fun k ↦ hz k (Set.mem_univ k)
          dsimp only [u₀]
          rw [unitFacetParam_val_of_mem_unitBox d hd p hy_box, hi₀_eq, insertCoord_succAbove]
        have hm1 : ∫ z, u₀ (unitFacetParam d hd p (WithLp.toLp 2 z)) ∂boxPiMeasure (d - 1) = 0 :=
          (integral_congr_ae hae_val).trans (hcoord_mean k₀)
        have hm2 : ∫ z, (u₀ (unitFacetParam d hd p (WithLp.toLp 2 z))) ^ 2 ∂boxPiMeasure (d - 1) =
            1 / 12 :=
          (integral_congr_ae (hae_val.mono fun _ h ↦ by rw [h])).trans (hcoord_sq k₀)
        have hae_open : ∀ᵐ z ∂boxPiMeasure (d - 1), WithLp.toLp 2 z ∈ openUnitBox (d - 1) := by
          have hall : ∀ k : Fin (d - 1),
              ∀ᵐ z ∂boxPiMeasure (d - 1), z k ∈ Set.Ioo (0 : ℝ) 1 := by
            intro k
            have h0 : ∀ᵐ t ∂unitIntervalProb, t ∈ Set.Ioo (0 : ℝ) 1 := by
              rw [unitIntervalProb]
              have hnull : (volume : Measure ℝ)
                  {t : ℝ | ¬ (t ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1)} = 0 := by
                have hsub : {t : ℝ | ¬ (t ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1)} ⊆
                    {(0 : ℝ), 1} := by
                  intro t ht
                  push Not at ht
                  obtain ⟨ht1, ht2⟩ := ht
                  simp only [Set.mem_Ioo, not_and_or, not_lt] at ht2
                  rcases ht2 with hle0 | hge1
                  · exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm hle0 ht1.1))
                  · exact Set.mem_insert_iff.mpr
                      (Or.inr (Set.mem_singleton_iff.mpr (le_antisymm ht1.2 hge1)))
                exact measure_mono_null hsub (Set.Countable.measure_zero (Set.to_countable _) _)
              rw [ae_restrict_iff' measurableSet_Icc]
              exact ae_iff.mpr hnull
            exact Measure.tendsto_eval_ae_ae.eventually h0
          exact (Filter.eventually_all.mpr hall).mono fun z hz k ↦ hz k
        have hae_fd : ∀ᵐ z ∂boxPiMeasure (d - 1),
            ‖fderiv ℝ (u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2 = 1 := by
          refine hae_open.mono fun z hz ↦ ?_
          set y₀ := WithLp.toLp 2 z
          have heq_on : Set.EqOn (u₀ ∘ unitFacetParam d hd p)
              (fun y : Euc (d - 1) ↦ (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ) y - 1 / 2)
              (openUnitBox (d - 1)) := by
            intro y hy
            dsimp only [Function.comp_apply, u₀]
            rw [unitFacetParam_val_of_mem_unitBox d hd p (openUnitBox_subset (d - 1) hy),
              hi₀_eq, insertCoord_succAbove]
            rfl
          have hev : (u₀ ∘ unitFacetParam d hd p) =ᶠ[𝓝 y₀]
              (fun y : Euc (d - 1) ↦ (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ) y - 1 / 2) :=
            Filter.eventuallyEq_of_mem ((isOpen_openUnitBox (d - 1)).mem_nhds hz) heq_on
          rw [hev.fderiv_eq]
          have hfd_proj : HasFDerivAt
              (fun y : Euc (d - 1) ↦ (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ) y - 1 / 2)
              (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ) y₀ := by
            simpa using ((EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ).hasFDerivAt).sub_const
              (1 / 2 : ℝ)
          rw [hfd_proj.fderiv]
          have hnorm1 : ‖(EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ)‖ = 1 := by
            apply le_antisymm
            · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
              rw [one_mul]
              exact PiLp.norm_apply_le w k₀
            · have h1 := (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ).le_opNorm (eucBasis k₀)
              have hev1 : (EuclideanSpace.proj k₀ : Euc (d - 1) →L[ℝ] ℝ) (eucBasis k₀) = 1 := by
                simp
              rw [hev1, norm_one, norm_eucBasis, mul_one] at h1
              exact h1
          rw [hnorm1, one_pow]
        have hm3 : ∫ z, ‖fderiv ℝ (u₀ ∘ unitFacetParam d hd p) (WithLp.toLp 2 z)‖ ^ 2
            ∂boxPiMeasure (d - 1) = 1 := by
          rw [integral_congr_ae hae_fd, MeasureTheory.integral_const, probReal_univ, one_smul]
        exact ⟨hm1, hm2, hm3⟩
    have hsum_split : ∀ (c₀ c₁ : ℝ),
        (∑ p : Fin d × Bool, if p.1 = i₀ then c₀ else c₁) =
          2 * c₀ + 2 * ((d : ℝ) - 1) * c₁ := by
      intro c₀ c₁
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d,
          (∑ b : Bool, if i = i₀ then c₀ else c₁) = if i = i₀ then 2 * c₀ else 2 * c₁ := by
        intro i
        by_cases h : i = i₀ <;> simp [h, two_mul]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      have hrest : ∀ i ∈ Finset.univ.erase i₀, (if i = i₀ then 2 * c₀ else 2 * c₁) = 2 * c₁ :=
        fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hd1]
      push_cast; ring
    have hu₀_mean : ∫ x, u₀ x ∂boundaryMeasure Q = 0 := by
      change ∫ x, u₀ x ∂boundaryMeasure (unitHypercube d hd) = 0
      rw [integral_boundaryMeasure_unitHypercube d hd hu₀_lip.continuous,
        Finset.sum_congr rfl fun p _ ↦ (hfacet_u₀ p).1, Fintype.sum_prod_type]
      have h0 : ∀ i : Fin d,
          (∑ b : Bool, if i = i₀ then (if b then (1 / 2 : ℝ) else -(1 / 2)) else 0) = 0 := by
        intro i; by_cases h : i = i₀ <;> simp [h]
      simp_rw [h0]
      simp
    have hu₀_sq : ∫ x, (u₀ x) ^ 2 ∂boundaryMeasure Q =
        (2 * (d : ℝ))⁻¹ * (2 * (1 / 4) + 2 * ((d : ℝ) - 1) * (1 / 12)) := by
      change ∫ x, (u₀ x) ^ 2 ∂boundaryMeasure (unitHypercube d hd) = _
      rw [integral_boundaryMeasure_unitHypercube d hd (Φ := fun x ↦ (u₀ x) ^ 2)
          (hu₀_lip.continuous.pow 2),
        Finset.sum_congr rfl fun p _ ↦ (hfacet_u₀ p).2.1, hsum_split]
    have hu₀_sq_pos : 0 < ∫ x, (u₀ x) ^ 2 ∂boundaryMeasure Q := by
      rw [hu₀_sq]
      exact mul_pos (inv_pos.mpr hd_pos) (by linarith)
    have hu₀_en : ∫ x, ((TauCeti.localLipschitzConstant u₀ x).toReal) ^ 2 ∂boundaryMeasure Q =
        (2 * (d : ℝ))⁻¹ * (2 * ((d : ℝ) - 1)) := by
      change ∫ x, ((TauCeti.localLipschitzConstant u₀ x).toReal) ^ 2
        ∂boundaryMeasure (unitHypercube d hd) = _
      rw [integral_localLipschitzConstant_sq_unitHypercube d hd hu₀_lip,
        Finset.sum_congr rfl fun p _ ↦ (hfacet_u₀ p).2.2, hsum_split]
      ring
    have hmem_ray : (∫ x, ((TauCeti.localLipschitzConstant u₀ x).toReal) ^ 2 ∂boundaryMeasure Q) /
        (∫ x, (u₀ x) ^ 2 ∂boundaryMeasure Q) ∈ continuumRayleighSet Q :=
      ⟨u₀, ⟨1, hu₀_lip⟩, hu₀_mean, hu₀_sq_pos, rfl⟩
    refine (csInf_le (continuumRayleighSet_bddBelow Q) hmem_ray).trans_eq ?_
    rw [hu₀_en, hu₀_sq, mul_div_mul_left _ _ (inv_ne_zero hd_pos.ne')]
    exact v3_hypercube_rayleigh_const hd_real

end ContinuumBoundarySandwich

/-! ### 3. $\operatorname{Aut}(Q_d)$-Averaged Kuhn Pulling Triangulation & $\Theta(d^5)$ Loss
(`kuhnPullingTriangulation`, `prop_hypercube_d5_loss`) -/

section KuhnPullingTriangulation

/-- Model Kuhn staircase vertex $v_m^\sigma = \sum_{s < m} e_{\sigma(s)} \in \mathbb{R}^{d-1}$. -/
def kuhnModelVertex (d : ℕ) (σ : Equiv.Perm (Fin (d - 1))) (m : Fin d) : Euc (d - 1) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (d - 1) ↦ s.val < m.val), eucBasis (σ s)

private theorem kuhnModelVertex_apply (d : ℕ) (σ : Equiv.Perm (Fin (d - 1))) (m : Fin d)
    (k : Fin (d - 1)) :
    kuhnModelVertex d σ m k = if (σ.symm k).val < m.val then (1 : ℝ) else 0 := by
  unfold kuhnModelVertex
  have heval : (∑ s ∈ Finset.univ.filter (fun s : Fin (d - 1) ↦ s.val < m.val), eucBasis (σ s)) k =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (d - 1) ↦ s.val < m.val),
        (eucBasis (σ s) k) := by
    change (EuclideanSpace.proj k) _ = _
    rw [map_sum]
    rfl
  rw [heval]
  have hrw : ∀ s : Fin (d - 1),
      eucBasis (σ s) k = if s = σ.symm k then (1 : ℝ) else 0 := fun s ↦ by
    rw [eucBasis_apply]
    by_cases hs : s = σ.symm k
    · subst hs; simp
    · have hne : k ≠ σ s := fun hk ↦ hs (by rw [hk, σ.symm_apply_apply])
      simp [hs, hne]
  simp_rw [hrw, Finset.sum_ite_eq']
  simp

/-- Level sequence $L_\sigma(y, k) := 1$ ($k = 0$), $y_{\sigma(k - 1)}$ ($1 \le k \le d - 1$),
$0$ ($k \ge d$). -/
def kuhnLevel (d : ℕ) (_hd : 3 ≤ d) (σ : Equiv.Perm (Fin (d - 1))) (y : Euc (d - 1))
    (k : ℕ) : ℝ :=
  if k = 0 then 1 else if hk : k ≤ d - 1 then y (σ ⟨k - 1, by omega⟩) else 0

private theorem kuhnLevel_eval (d : ℕ) (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (d - 1)))
    (y : Euc (d - 1)) :
    kuhnLevel d hd σ y 0 = 1 ∧
    (∀ (k : ℕ) (_hk0 : 0 < k) (_hkle : k ≤ d - 1),
      kuhnLevel d hd σ y k = y (σ ⟨k - 1, by omega⟩)) ∧
    (∀ k : ℕ, d - 1 < k → kuhnLevel d hd σ y k = 0) := by
  refine ⟨by simp [kuhnLevel], fun k hk0 hkle ↦ ?_, fun k hkgt ↦ ?_⟩
  · unfold kuhnLevel
    have hne : k ≠ 0 := by omega
    simp [hne, hkle]
  · unfold kuhnLevel
    have hne : k ≠ 0 := by omega
    have hnot : ¬ (k ≤ d - 1) := by omega
    simp [hne, hnot]

/-- Explicit Kuhn barycentric coordinate $\beta_m^\sigma(y) = L_\sigma(y, m) - L_\sigma(y, m + 1)$.
-/
def kuhnCoord (d : ℕ) (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (d - 1))) (m : Fin d)
    (y : Euc (d - 1)) : ℝ :=
  kuhnLevel d hd σ y m.val - kuhnLevel d hd σ y (m.val + 1)

private theorem sum_kuhnCoord_eq_one_and_comb (d : ℕ) (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (d - 1))) (y : Euc (d - 1)) :
    (∑ m : Fin d, kuhnCoord d hd σ m y = 1) ∧
      (∑ m : Fin d, kuhnCoord d hd σ m y • kuhnModelVertex d σ m = y) := by
  obtain ⟨hL0, hLmid, hLhi⟩ := kuhnLevel_eval d hd σ y
  have hsum1 : ∑ m : Fin d, kuhnCoord d hd σ m y = 1 := by
    unfold kuhnCoord
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ kuhnLevel d hd σ y n - kuhnLevel d hd σ y (n + 1)) d,
      Finset.sum_range_sub' (fun n ↦ kuhnLevel d hd σ y n) d, hL0, hLhi d (by omega)]
    ring
  refine ⟨hsum1, ?_⟩
  ext k
  have heval : (∑ m : Fin d, kuhnCoord d hd σ m y • kuhnModelVertex d σ m) k =
      ∑ m : Fin d, kuhnCoord d hd σ m y * kuhnModelVertex d σ m k := by
    change (EuclideanSpace.proj k) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [heval]
  set r := σ.symm k
  have hrw : ∀ m : Fin d,
      kuhnCoord d hd σ m y * kuhnModelVertex d σ m k =
        if r.val < m.val then kuhnLevel d hd σ y m.val - kuhnLevel d hd σ y (m.val + 1) else 0 := by
    intro m
    rw [kuhnModelVertex_apply]
    change kuhnCoord d hd σ m y * (if r.val < m.val then 1 else 0) = _
    split_ifs <;> simp [kuhnCoord]
  simp_rw [hrw]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ if r.val < n then kuhnLevel d hd σ y n - kuhnLevel d hd σ y (n + 1) else 0) d,
    ← Finset.sum_filter]
  have hflt : (Finset.range d).filter (fun n ↦ r.val < n) = Finset.Ico (r.val + 1) d := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hr_le : r.val + 1 ≤ d := by have := r.isLt; omega
  rw [hflt]
  have hsplit_ico := Finset.sum_range_add_sum_Ico
    (fun n ↦ kuhnLevel d hd σ y n - kuhnLevel d hd σ y (n + 1)) hr_le
  rw [Finset.sum_range_sub' (fun n ↦ kuhnLevel d hd σ y n) (r.val + 1),
    Finset.sum_range_sub' (fun n ↦ kuhnLevel d hd σ y n) d] at hsplit_ico
  have hlo : kuhnLevel d hd σ y (r.val + 1) = y k := by
    rw [hLmid (r.val + 1) (by omega) (by have := r.isLt; omega)]
    have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin (d - 1)) = r := Fin.ext rfl
    rw [hfin]
    exact congrArg (fun s ↦ y s) (σ.apply_symm_apply k)
  have hhi : kuhnLevel d hd σ y d = 0 := hLhi d (by omega)
  linarith

/-- Model Kuhn $(d - 1)$-simplex $\hat{\sigma}_\sigma \subset [0, 1]^{d-1}$ for $\sigma \in
\mathfrak{S}_{d-1}$. -/
def kuhnModelSimplex (d : ℕ) (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (d - 1))) : EuclideanSimplex d where
  one_le_dim := by omega
  vertex := kuhnModelVertex d σ
  affineIndependent := by
    have hd1 : 1 ≤ d := by omega
    let m₀ : Fin d := ⟨0, hd1⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (kuhnModelVertex d σ) m₀]
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨m, hm⟩
    have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
    have hv0 : kuhnModelVertex d σ m₀ = 0 := by
      unfold kuhnModelVertex
      have hemp : Finset.univ.filter (fun s : Fin (d - 1) ↦ s.val < m₀.val) = ∅ := by
        ext s; simp [m₀]
      rw [hemp, Finset.sum_empty]
    have htail_zero : ∀ t : ℕ, t ≤ d - 1 →
        ∑ x : {x : Fin d // x ≠ m₀}, (if t < x.1.val then c x else 0) = 0 := by
      intro t ht
      by_cases htd : t = d - 1
      · subst htd
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : ¬ (d - 1 < x.1.val) := by have := x.1.isLt; omega
        simp [hnot]
      · have ht_lt : t < d - 1 := by omega
        let s : Fin (d - 1) := ⟨t, ht_lt⟩
        have h0_coord : (∑ x : {x : Fin d // x ≠ m₀},
            c x • (kuhnModelVertex d σ x.1 -ᵥ kuhnModelVertex d σ m₀)) (σ s) = 0 := by
          rw [hc]; rfl
        have hexp : (∑ x : {x : Fin d // x ≠ m₀},
            c x • (kuhnModelVertex d σ x.1 -ᵥ kuhnModelVertex d σ m₀)) (σ s) =
            ∑ x : {x : Fin d // x ≠ m₀}, (if t < x.1.val then c x else 0) := by
          change (EuclideanSpace.proj (σ s)) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [vsub_eq_sub, hv0, sub_zero, map_smul, smul_eq_mul]
          change c x * kuhnModelVertex d σ x.1 (σ s) = _
          rw [kuhnModelVertex_apply, σ.symm_apply_apply]
          change c x * (if t < x.1.val then 1 else 0) = _
          split_ifs <;> ring
        exact hexp.symm.trans h0_coord
    have h1 := htail_zero (m.val - 1) (by omega)
    have h2 := htail_zero m.val (by omega)
    have hdiff :
        (∑ x : {x : Fin d // x ≠ m₀}, (if m.val - 1 < x.1.val then c x else 0)) -
          (∑ x : {x : Fin d // x ≠ m₀}, (if m.val < x.1.val then c x else 0)) =
        c ⟨m, hm⟩ := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ x : {x : Fin d // x ≠ m₀},
          (if m.val - 1 < x.1.val then c x else 0) - (if m.val < x.1.val then c x else 0) =
            if x = ⟨m, hm⟩ then c x else 0 := by
        intro x
        by_cases hx : x = ⟨m, hm⟩
        · subst hx
          have ha : m.val - 1 < m.val := by omega
          simp [ha]
        · have hval_ne : x.1.val ≠ m.val := fun hv ↦ hx (Subtype.ext (Fin.ext hv))
          by_cases hgt : m.val < x.1.val
          · have hgt' : m.val - 1 < x.1.val := by omega
            simp [hgt, hgt', hx]
          · have hnot' : ¬ (m.val - 1 < x.1.val) := by omega
            simp [hgt, hnot', hx]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp
    linarith

private theorem baryCoord_kuhnModelSimplex (d : ℕ) (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (d - 1)))
    (m : Fin d) (y : Euc (d - 1)) :
    baryCoord (kuhnModelSimplex d hd σ) m y = kuhnCoord d hd σ m y := by
  obtain ⟨hsum1, hcomb⟩ := sum_kuhnCoord_eq_one_and_comb d hd σ y
  conv_lhs => rw [← hcomb]
  exact baryCoord_combination (kuhnModelSimplex d hd σ) hsum1 m

private theorem mem_kuhnModelSimplex_carrier_iff (d : ℕ) (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (d - 1))) (y : Euc (d - 1)) :
    y ∈ (kuhnModelSimplex d hd σ).carrier ↔
      y ∈ unitBox (d - 1) ∧ Antitone ((fun r : Fin (d - 1) ↦ y r) ∘ σ) := by
  obtain ⟨hL0, hLmid, hLhi⟩ := kuhnLevel_eval d hd σ y
  rw [mem_carrier_iff_baryCoord_nonneg]
  simp_rw [baryCoord_kuhnModelSimplex]
  constructor
  · intro hnn
    have hstep : ∀ r : Fin (d - 1), (hr : r.val + 1 < d - 1) →
        y (σ ⟨r.val + 1, hr⟩) ≤ y (σ r) := by
      intro r hr
      have hm := hnn ⟨r.val + 1, by omega⟩
      unfold kuhnCoord at hm
      rw [hLmid (r.val + 1) (by omega) (by omega),
        hLmid (r.val + 1 + 1) (by omega) (by omega)] at hm
      have hfin1 : (⟨r.val + 1 - 1, by omega⟩ : Fin (d - 1)) = r := Fin.ext rfl
      have hfin2 : (⟨r.val + 1 + 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨r.val + 1, hr⟩ :=
        Fin.ext rfl
      rw [hfin1, hfin2] at hm
      linarith
    have hanti : Antitone ((fun r : Fin (d - 1) ↦ y r) ∘ σ) := by
      have hnat : ∀ (n : ℕ) (a : Fin (d - 1)) (h : a.val + n < d - 1),
          y (σ ⟨a.val + n, h⟩) ≤ y (σ a) := by
        intro n
        induction n with
        | zero => intro a h; simp
        | succ n ih =>
          intro a h
          have hprev : a.val + n < d - 1 := by omega
          have h1 := ih a hprev
          have h2 := hstep ⟨a.val + n, hprev⟩ (by simpa [Nat.add_assoc] using h)
          exact le_trans (by simpa [Nat.add_assoc] using h2) h1
      intro a b hab
      have hsub : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
      have h := hnat (b.val - a.val) a (by omega)
      have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (d - 1)) = b := Fin.ext hsub
      rwa [hb_eq] at h
    have h0 : y (σ ⟨0, by omega⟩) ≤ 1 := by
      have hm0 := hnn ⟨0, by omega⟩
      unfold kuhnCoord at hm0
      rw [hL0, hLmid 1 (by omega) (by omega)] at hm0
      linarith
    have hlast : 0 ≤ y (σ ⟨d - 2, by omega⟩) := by
      have hmd := hnn ⟨d - 1, by omega⟩
      unfold kuhnCoord at hmd
      rw [hLmid (d - 1) (by omega) le_rfl, hLhi (d - 1 + 1) (by omega)] at hmd
      have hfin : (⟨d - 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨d - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hmd
      linarith
    refine ⟨fun k ↦ ?_, hanti⟩
    have hk_eq : y k = ((fun r : Fin (d - 1) ↦ y r) ∘ σ) (σ.symm k) := by simp
    rw [hk_eq]
    exact ⟨hlast.trans (hanti (by change (σ.symm k).val ≤ d - 2; have := (σ.symm k).isLt; omega)),
      (hanti (show (⟨0, by omega⟩ : Fin (d - 1)) ≤ σ.symm k from Nat.zero_le _)).trans h0⟩
  · rintro ⟨hy, hanti⟩ m
    unfold kuhnCoord
    by_cases hm0 : m.val = 0
    · rw [hm0, zero_add, hL0, hLmid 1 (by omega) (by omega)]
      exact sub_nonneg.mpr (hy _).2
    · by_cases hmd : m.val = d - 1
      · rw [hmd, hLmid (d - 1) (by omega) le_rfl, hLhi (d - 1 + 1) (by omega), sub_zero]
        exact (hy _).1
      · rw [hLmid m.val (by omega) (by have := m.isLt; omega),
          hLmid (m.val + 1) (by omega) (by have := m.isLt; omega)]
        exact sub_nonneg.mpr (hanti (by change m.val - 1 ≤ m.val + 1 - 1; omega))

private theorem mem_kuhnModelSimplex_openCarrier_iff (d : ℕ) (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (d - 1))) (y : Euc (d - 1)) :
    y ∈ (kuhnModelSimplex d hd σ).openCarrier ↔
      y ∈ openUnitBox (d - 1) ∧ StrictAnti ((fun r : Fin (d - 1) ↦ y r) ∘ σ) := by
  obtain ⟨hL0, hLmid, hLhi⟩ := kuhnLevel_eval d hd σ y
  rw [mem_openCarrier_iff_baryCoord_pos]
  simp_rw [baryCoord_kuhnModelSimplex]
  constructor
  · intro hpos
    have hstep : ∀ r : Fin (d - 1), (hr : r.val + 1 < d - 1) →
        y (σ ⟨r.val + 1, hr⟩) < y (σ r) := by
      intro r hr
      have hm := hpos ⟨r.val + 1, by omega⟩
      unfold kuhnCoord at hm
      rw [hLmid (r.val + 1) (by omega) (by omega),
        hLmid (r.val + 1 + 1) (by omega) (by omega)] at hm
      have hfin1 : (⟨r.val + 1 - 1, by omega⟩ : Fin (d - 1)) = r := Fin.ext rfl
      have hfin2 : (⟨r.val + 1 + 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨r.val + 1, hr⟩ :=
        Fin.ext rfl
      rw [hfin1, hfin2] at hm
      linarith
    have hsanti : StrictAnti ((fun r : Fin (d - 1) ↦ y r) ∘ σ) := by
      have hnat : ∀ (n : ℕ) (a : Fin (d - 1)) (h : a.val + (n + 1) < d - 1),
          y (σ ⟨a.val + (n + 1), h⟩) < y (σ a) := by
        intro n
        induction n with
        | zero => intro a h; exact hstep a h
        | succ n ih =>
          intro a h
          have hprev : a.val + (n + 1) < d - 1 := by omega
          have h1 := ih a hprev
          have h2 := hstep ⟨a.val + (n + 1), hprev⟩ (by simpa [Nat.add_assoc] using h)
          exact lt_trans (by simpa [Nat.add_assoc] using h2) h1
      intro a b hab
      have hsub : a.val + ((b.val - a.val - 1) + 1) = b.val := by
        have : a.val < b.val := hab
        omega
      have h := hnat (b.val - a.val - 1) a (by omega)
      have hb_eq : (⟨a.val + ((b.val - a.val - 1) + 1), by omega⟩ : Fin (d - 1)) = b :=
        Fin.ext hsub
      rwa [hb_eq] at h
    have h0 : y (σ ⟨0, by omega⟩) < 1 := by
      have hm0 := hpos ⟨0, by omega⟩
      unfold kuhnCoord at hm0
      rw [hL0, hLmid 1 (by omega) (by omega)] at hm0
      linarith
    have hlast : 0 < y (σ ⟨d - 2, by omega⟩) := by
      have hmd := hpos ⟨d - 1, by omega⟩
      unfold kuhnCoord at hmd
      rw [hLmid (d - 1) (by omega) le_rfl, hLhi (d - 1 + 1) (by omega)] at hmd
      have hfin : (⟨d - 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨d - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hmd
      linarith
    refine ⟨fun k ↦ ?_, hsanti⟩
    have hk_eq : y k = ((fun r : Fin (d - 1) ↦ y r) ∘ σ) (σ.symm k) := by simp
    rw [hk_eq]
    exact ⟨lt_of_lt_of_le hlast
      (hsanti.antitone (by change (σ.symm k).val ≤ d - 2; have := (σ.symm k).isLt; omega)),
      lt_of_le_of_lt
        (hsanti.antitone (show (⟨0, by omega⟩ : Fin (d - 1)) ≤ σ.symm k from Nat.zero_le _)) h0⟩
  · rintro ⟨hy, hsanti⟩ m
    unfold kuhnCoord
    by_cases hm0 : m.val = 0
    · rw [hm0, zero_add, hL0, hLmid 1 (by omega) (by omega)]
      exact sub_pos.mpr (hy _).2
    · by_cases hmd : m.val = d - 1
      · rw [hmd, hLmid (d - 1) (by omega) le_rfl, hLhi (d - 1 + 1) (by omega), sub_zero]
        exact (hy _).1
      · rw [hLmid m.val (by omega) (by have := m.isLt; omega),
          hLmid (m.val + 1) (by omega) (by have := m.isLt; omega)]
        exact sub_pos.mpr (hsanti (by change m.val - 1 < m.val + 1 - 1; omega))

private theorem kuhnModelSimplex_openCarrier_disjoint (d : ℕ) (hd : 3 ≤ d) :
    Pairwise fun σ₁ σ₂ : Equiv.Perm (Fin (d - 1)) ↦
      Disjoint (kuhnModelSimplex d hd σ₁).openCarrier
        (kuhnModelSimplex d hd σ₂).openCarrier := by
  intro σ₁ σ₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨_, hs₁⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd σ₁ y).mp hy₁
  obtain ⟨_, hs₂⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd σ₂ y).mp hy₂
  apply hne
  ext r
  -- Compare cardinalities of `{k : Fin (d - 1) | y (σ₁ r) < y k}` under `σ₁` and `σ₂`:
  have hcard_gt : ∀ (τ : Equiv.Perm (Fin (d - 1))),
      StrictAnti ((fun s : Fin (d - 1) ↦ y s) ∘ τ) →
      ∀ t : Fin (d - 1),
        (Finset.univ.filter (fun k : Fin (d - 1) ↦ y (τ t) < y k)).card = t.val := by
    intro τ hτ t
    have himg : Finset.univ.filter (fun k : Fin (d - 1) ↦ y (τ t) < y k) =
        (Finset.univ.filter (fun s : Fin (d - 1) ↦ s < t)).image τ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        refine ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩
        by_contra hge
        have hle : t ≤ τ.symm k := le_of_not_gt hge
        have hy_le : y (τ (τ.symm k)) ≤ y (τ t) := hτ.antitone hle
        rw [τ.apply_symm_apply] at hy_le
        linarith
      · rintro ⟨s, hst, rfl⟩
        exact hτ hst
    rw [himg, Finset.card_image_of_injective _ τ.injective]
    have hIio : Finset.univ.filter (fun s : Fin (d - 1) ↦ s < t) = Finset.Iio t := by
      ext s; simp
    rw [hIio, Fin.card_Iio]
  have hc1 := hcard_gt σ₁ hs₁ r
  have hc2 := hcard_gt σ₂ hs₂ (σ₂.symm (σ₁ r))
  rw [σ₂.apply_symm_apply] at hc2
  have hfin_eq : σ₂.symm (σ₁ r) = r := Fin.ext (hc2.symm.trans hc1)
  have h := congrArg σ₂ hfin_eq
  rw [σ₂.apply_symm_apply] at h
  exact congrArg Fin.val h

private theorem iUnion_kuhnModelSimplex_carrier_eq_unitBox (d : ℕ) (hd : 3 ≤ d) :
    (⋃ σ : Equiv.Perm (Fin (d - 1)), (kuhnModelSimplex d hd σ).carrier) = unitBox (d - 1) := by
  apply Subset.antisymm
  · refine Set.iUnion_subset fun σ y hy ↦ ?_
    exact ((mem_kuhnModelSimplex_carrier_iff d hd σ y).mp hy).1
  · intro y hy
    let σ : Equiv.Perm (Fin (d - 1)) := Tuple.sortDesc (fun k : Fin (d - 1) ↦ y k)
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    rw [mem_kuhnModelSimplex_carrier_iff]
    exact ⟨hy, Tuple.antitone_sortDesc (fun k : Fin (d - 1) ↦ y k)⟩

private theorem simplexVolume_kuhnModelSimplex (d : ℕ) (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (d - 1))) :
    simplexVolume (kuhnModelSimplex d hd σ) = (((d - 1).factorial : ℝ))⁻¹ := by
  -- Permutation isometry maps `(kuhnModelSimplex d hd 1).carrier` onto `(kuhnModelSimplex d hd σ)`:
  have hvol_eq : ∀ τ : Equiv.Perm (Fin (d - 1)),
      simplexVolume (kuhnModelSimplex d hd τ) = simplexVolume (kuhnModelSimplex d hd 1) := by
    intro τ
    let L : Euc (d - 1) ≃ₗᵢ[ℝ] Euc (d - 1) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ
    have himg : (L : Euc (d - 1) → Euc (d - 1)) '' (kuhnModelSimplex d hd 1).carrier =
        (kuhnModelSimplex d hd τ).carrier := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hx_box, hx_anti⟩ := (mem_kuhnModelSimplex_carrier_iff d hd 1 x).mp hx
        rw [mem_kuhnModelSimplex_carrier_iff]
        refine ⟨fun k ↦ by simpa [L] using hx_box (τ.symm k), ?_⟩
        intro a b hab
        change L x (τ b) ≤ L x (τ a)
        have ha : L x (τ a) = x a := by simp [L]
        have hb : L x (τ b) = x b := by simp [L]
        rw [ha, hb]
        exact hx_anti hab
      · intro hy
        obtain ⟨hy_box, hy_anti⟩ := (mem_kuhnModelSimplex_carrier_iff d hd τ y).mp hy
        refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
        rw [mem_kuhnModelSimplex_carrier_iff]
        refine ⟨fun k ↦ by simpa [L] using hy_box (τ k), ?_⟩
        intro a b hab
        change L.symm y b ≤ L.symm y a
        have ha : L.symm y a = y (τ a) := by simp [L]
        have hb : L.symm y b = y (τ b) := by simp [L]
        rw [ha, hb]
        exact hy_anti hab
    have hm : (volume : Measure (Euc (d - 1))) (kuhnModelSimplex d hd τ).carrier =
        (volume : Measure (Euc (d - 1))) (kuhnModelSimplex d hd 1).carrier := by
      have hpre : (L : Euc (d - 1) → Euc (d - 1)) '' (kuhnModelSimplex d hd 1).carrier =
          L.symm ⁻¹' (kuhnModelSimplex d hd 1).carrier :=
        L.toEquiv.image_eq_preimage_symm _
      rw [← himg, hpre]
      exact L.symm.measurePreserving.measure_preimage
        (kuhnModelSimplex d hd 1).isCompact_carrier.isClosed.measurableSet.nullMeasurableSet
    rw [volume_carrier_eq_ofReal_simplexVolume (kuhnModelSimplex d hd τ),
      volume_carrier_eq_ofReal_simplexVolume (kuhnModelSimplex d hd 1)] at hm
    have hreal := congrArg ENNReal.toReal hm
    rwa [ENNReal.toReal_ofReal (simplexVolume_pos _).le,
      ENNReal.toReal_ofReal (simplexVolume_pos _).le] at hreal
  -- Decompose `volume (unitBox (d - 1)) = 1` into the `(d - 1)!` open carriers:
  set U := ⋃ τ : Equiv.Perm (Fin (d - 1)), (kuhnModelSimplex d hd τ).openCarrier
  have hU_sub : U ⊆ unitBox (d - 1) := by
    rw [← iUnion_kuhnModelSimplex_carrier_eq_unitBox d hd]
    exact Set.iUnion_mono fun τ ↦ (kuhnModelSimplex d hd τ).openCarrier_subset_carrier
  have hsdiff_null : (volume : Measure (Euc (d - 1))) (unitBox (d - 1) \ U) = 0 := by
    have hcov : unitBox (d - 1) \ U ⊆
        ⋃ τ : Equiv.Perm (Fin (d - 1)),
          ((kuhnModelSimplex d hd τ).carrier \ (kuhnModelSimplex d hd τ).openCarrier) := by
      rintro y ⟨hy, hyn⟩
      rw [← iUnion_kuhnModelSimplex_carrier_eq_unitBox d hd] at hy
      obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨τ, hτ, fun ho ↦ hyn (Set.mem_iUnion.mpr ⟨τ, ho⟩)⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hcov).trans ((measure_iUnion_le _).trans ?_))
    simp_rw [(kuhnModelSimplex d hd _).volume_carrier_sdiff_openCarrier]
    simp
  have hvol_U : (volume : Measure (Euc (d - 1))) U = 1 := by
    have hmU : MeasurableSet U :=
      MeasurableSet.iUnion fun τ ↦ (kuhnModelSimplex d hd τ).isOpen_openCarrier.measurableSet
    have hadd := measure_sdiff_add_inter (μ := (volume : Measure (Euc (d - 1))))
      (s := unitBox (d - 1)) hmU
    rw [Set.inter_eq_right.mpr hU_sub, hsdiff_null, zero_add, volume_unitBox] at hadd
    exact hadd
  have hdisj := measure_iUnion (μ := (volume : Measure (Euc (d - 1))))
    (kuhnModelSimplex_openCarrier_disjoint d hd)
    (fun τ ↦ (kuhnModelSimplex d hd τ).isOpen_openCarrier.measurableSet)
  rw [tsum_fintype] at hdisj
  have hopen_vol : ∀ τ : Equiv.Perm (Fin (d - 1)),
      (volume : Measure (Euc (d - 1))) (kuhnModelSimplex d hd τ).openCarrier =
        ENNReal.ofReal (simplexVolume (kuhnModelSimplex d hd 1)) := by
    intro τ
    have hd_null := (kuhnModelSimplex d hd τ).volume_carrier_sdiff_openCarrier
    have hadd := measure_sdiff_add_inter (μ := (volume : Measure (Euc (d - 1))))
      (s := (kuhnModelSimplex d hd τ).carrier)
      (kuhnModelSimplex d hd τ).isOpen_openCarrier.measurableSet
    rw [Set.inter_eq_right.mpr (kuhnModelSimplex d hd τ).openCarrier_subset_carrier,
      hd_null, zero_add, volume_carrier_eq_ofReal_simplexVolume (kuhnModelSimplex d hd τ),
      hvol_eq τ] at hadd
    exact hadd
  simp_rw [hopen_vol, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    at hdisj
  rw [hvol_U] at hdisj
  have hreal := congrArg ENNReal.toReal hdisj
  rw [ENNReal.toReal_one, ENNReal.toReal_nsmul,
    ENNReal.toReal_ofReal (simplexVolume_pos _).le, nsmul_eq_mul] at hreal
  have hfac_pos : 0 < ((d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))
  rw [hvol_eq σ]
  exact eq_inv_of_mul_eq_one_right hreal.symm

private theorem sum_inv_simplexAltitude_sq_kuhnModelSimplex (d : ℕ) (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (d - 1))) :
    ∑ w : Fin d, (simplexAltitude (kuhnModelSimplex d hd σ) w)⁻¹ ^ 2 =
      2 * ((d : ℝ) - 1) := by
  have hd2 : 2 ≤ d := by omega
  let g_vec : Fin d → Euc (d - 1) := fun m ↦
    if hm0 : m.val = 0 then -eucBasis (σ ⟨0, by omega⟩)
    else if hmd : m.val = d - 1 then eucBasis (σ ⟨d - 2, by omega⟩)
    else eucBasis (σ ⟨m.val - 1, by omega⟩) - eucBasis (σ ⟨m.val, by omega⟩)
  have hgrad_eq : ∀ m : Fin d, baryGrad (kuhnModelSimplex d hd σ) m = g_vec m := by
    intro m
    have hinner_eq : ∀ y : Euc (d - 1),
        ⟪baryGrad (kuhnModelSimplex d hd σ) m, y⟫ = ⟪g_vec m, y⟫ := by
      intro y
      obtain ⟨hL0_y, hLmid_y, hLhi_y⟩ := kuhnLevel_eval d hd σ y
      obtain ⟨hL0_0, hLmid_0, hLhi_0⟩ := kuhnLevel_eval d hd σ 0
      have h1 := baryCoord_sub_eq_inner (kuhnModelSimplex d hd σ) m y 0
      rw [sub_zero, baryCoord_kuhnModelSimplex, baryCoord_kuhnModelSimplex] at h1
      rw [← h1]
      dsimp only [kuhnCoord, g_vec]
      by_cases hm0 : m.val = 0
      · rw [dite_eq_left hm0, hm0, zero_add, hL0_y, hLmid_y 1 (by omega) (by omega),
          hL0_0, hLmid_0 1 (by omega) (by omega), PiLp.zero_apply, sub_zero,
          inner_neg_left, inner_eucBasis_left]
        ring
      · rw [dite_eq_right hm0]
        by_cases hmd : m.val = d - 1
        · rw [dite_eq_left hmd, hmd, hLmid_y (d - 1) (by omega) le_rfl,
            hLhi_y (d - 1 + 1) (by omega), hLmid_0 (d - 1) (by omega) le_rfl,
            hLhi_0 (d - 1 + 1) (by omega), PiLp.zero_apply, inner_eucBasis_left]
          have hfin : (⟨d - 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨d - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          ring
        · rw [dite_eq_right hmd,
            hLmid_y m.val (by omega) (by have := m.isLt; omega),
            hLmid_y (m.val + 1) (by omega) (by have := m.isLt; omega),
            hLmid_0 m.val (by omega) (by have := m.isLt; omega),
            hLmid_0 (m.val + 1) (by omega) (by have := m.isLt; omega),
            PiLp.zero_apply, PiLp.zero_apply, inner_sub_left,
            inner_eucBasis_left, inner_eucBasis_left]
          have hfin2 : (⟨m.val + 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨m.val, by omega⟩ :=
            Fin.ext rfl
          rw [hfin2]
          ring
    set diff := baryGrad (kuhnModelSimplex d hd σ) m - g_vec m
    have h0 : ⟪diff, diff⟫ = 0 := by
      rw [inner_sub_left, hinner_eq diff, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hnorm_sq : ∀ m : Fin d, ‖g_vec m‖ ^ 2 =
      if m.val = 0 then 1 else if m.val = d - 1 then 1 else 2 := by
    intro m
    dsimp only [g_vec]
    by_cases hm0 : m.val = 0
    · rw [dite_eq_left hm0, norm_neg, norm_eucBasis]
      simp [hm0]
    · rw [dite_eq_right hm0]
      by_cases hmd : m.val = d - 1
      · rw [dite_eq_left hmd, norm_eucBasis]
        simp [hmd]
      · rw [dite_eq_right hmd]
        simp only [hm0, hmd, ↓reduceIte]
        have hne_idx : σ ⟨m.val - 1, by have := m.isLt; omega⟩ ≠
            σ ⟨m.val, by have := m.isLt; omega⟩ :=
          σ.injective.ne (fun h ↦ by
            have hv : m.val - 1 = m.val := congrArg Fin.val h
            omega)
        rw [@norm_sub_sq ℝ, norm_eucBasis, norm_eucBasis, inner_eucBasis_left,
          eucBasis_apply, ite_eq_right hne_idx]
        norm_num
  have hrew : ∀ w : Fin d,
      (simplexAltitude (kuhnModelSimplex d hd σ) w)⁻¹ ^ 2 = ‖g_vec w‖ ^ 2 := fun w ↦ by
    rw [← norm_baryGrad_eq_inv_simplexAltitude (kuhnModelSimplex d hd σ) hd2 w, hgrad_eq w]
  simp_rw [hrew, hnorm_sq]
  let fn : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = d - 1 then 1 else 2
  have hr : Finset.range d = Finset.range ((d - 1) + 1) := congrArg Finset.range (by omega)
  rw [Fin.sum_univ_eq_sum_range fn d, hr, Finset.sum_range_succ]
  dsimp only [fn]
  have hne0 : d - 1 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hsum_pre : ∑ x ∈ Finset.range (d - 1),
      (if x = 0 then (1 : ℝ) else if x = d - 1 then 1 else 2) =
      1 + 2 * ((d - 2 : ℕ) : ℝ) := by
    have hcongr : ∀ x ∈ Finset.range (d - 1),
        (if x = 0 then (1 : ℝ) else if x = d - 1 then 1 else 2) =
          if x = 0 then 1 else 2 := by
      intro x hx
      have hlt : x < d - 1 := Finset.mem_range.mp hx
      have hne : x ≠ d - 1 := hlt.ne
      by_cases hx0 : x = 0 <;> simp [hx0, hne]
    rw [Finset.sum_congr rfl hcongr, ← Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by omega : 0 < d - 1))]
    simp only [↓reduceIte]
    have her : ∀ x ∈ (Finset.range (d - 1)).erase 0, (if x = 0 then (1 : ℝ) else 2) = 2 :=
      fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl her, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < d - 1)),
      Finset.card_range, nsmul_eq_mul, mul_comm]
    rfl
  rw [hsum_pre, Nat.cast_sub hd2]
  push_cast
  ring

/-- Index type of the $2d(d - 1)!$ Kuhn boundary simplices on `unitHypercube d hd`. -/
abbrev KuhnCell (d : ℕ) := (Fin d × Bool) × Equiv.Perm (Fin (d - 1))

/-- Bit-string of the $m$-th vertex of Kuhn cell `c = ((i, b), σ)`. -/
def kuhnBitString (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) (m : Fin d) : Fin d → Bool :=
  let e := finSubAddEquiv (by omega : 1 ≤ d)
  fun j ↦
    Fin.insertNth (α := fun _ ↦ Bool) (e c.1.1) c.1.2
      (fun r : Fin (d - 1) ↦ decide ((c.2.symm r).val < m.val)) (e j)

private theorem kuhnBitString_eval (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) (m : Fin d) :
    kuhnBitString d hd c m c.1.1 = c.1.2 ∧
    (∀ r : Fin (d - 1),
      kuhnBitString d hd c m
        ((finSubAddEquiv (by omega : 1 ≤ d)).symm
          (((finSubAddEquiv (by omega : 1 ≤ d)) c.1.1).succAbove r)) =
        decide ((c.2.symm r).val < m.val)) ∧
    insertCoord (by omega) c.1.1 (if c.1.2 then 1 else 0) (kuhnModelVertex d c.2 m) =
      unitCorner (kuhnBitString d hd c m) := by
  have hsame : kuhnBitString d hd c m c.1.1 = c.1.2 := by simp [kuhnBitString]
  have hsucc : ∀ r : Fin (d - 1),
      kuhnBitString d hd c m
        ((finSubAddEquiv (by omega : 1 ≤ d)).symm
          (((finSubAddEquiv (by omega : 1 ≤ d)) c.1.1).succAbove r)) =
        decide ((c.2.symm r).val < m.val) := fun _ ↦ by simp [kuhnBitString]
  refine ⟨hsame, hsucc, ?_⟩
  have hd1 : 1 ≤ d := by omega
  set e := finSubAddEquiv hd1
  ext j
  by_cases hji : j = c.1.1
  · rw [hji, insertCoord_same, unitCorner_apply, hsame]
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
    have hj_eq : j = e.symm ((e c.1.1).succAbove r) := by rw [hr, e.symm_apply_apply]
    rw [hj_eq, insertCoord_succAbove, kuhnModelVertex_apply, unitCorner_apply, hsucc r]
    by_cases hlt : (c.2.symm r).val < m.val <;> simp [hlt]

/-- Vertex assignment `KuhnCell d → Fin d → (unitHypercube d hd).Vertex`. -/
def kuhnCellVertex (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) (m : Fin d) :
    (unitHypercube d hd).Vertex :=
  unitVertexEquiv d hd (kuhnBitString d hd c m)

theorem kuhnCellVertex_injective (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) :
    Function.Injective (kuhnCellVertex d hd c) := by
  have hlt_ne : ∀ {a b : Fin d}, a.val < b.val →
      kuhnCellVertex d hd c a ≠ kuhnCellVertex d hd c b := by
    intro a b hlt heq
    have hfn := (unitVertexEquiv d hd).injective heq
    have ha_lt : a.val < d - 1 := by have := b.isLt; omega
    let r : Fin (d - 1) := c.2 ⟨a.val, ha_lt⟩
    let e := finSubAddEquiv (by omega : 1 ≤ d)
    have hval := congrArg (· (e.symm ((e c.1.1).succAbove r))) hfn
    rw [(kuhnBitString_eval d hd c a).2.1 r, (kuhnBitString_eval d hd c b).2.1 r] at hval
    have hsymm : c.2.symm r = ⟨a.val, ha_lt⟩ := c.2.symm_apply_apply _
    rw [hsymm] at hval
    simp [hlt] at hval
  intro m₁ m₂ heq
  rcases lt_trichotomy m₁.val m₂.val with h1 | h2 | h3
  · exact (hlt_ne h1 heq).elim
  · exact Fin.ext h2
  · exact (hlt_ne h3 heq.symm).elim

/-- Ambient Choquet weight on `[0, 1]^d` showing that Kuhn barycentric weights depend ONLY on the
ambient point `x ∈ [0, 1]^d` and vertex bit-string `τ : Fin d → Bool`. -/
private def choquetWeight {d : ℕ} (x : Euc d) (τ : Fin d → Bool) : ℝ :=
  let S₁ : Finset ℝ :=
    insert 1 ((Finset.univ.filter fun j : Fin d ↦ τ j = true).image fun j ↦ x j)
  let S₀ : Finset ℝ :=
    insert 0 ((Finset.univ.filter fun j : Fin d ↦ τ j = false).image fun j ↦ x j)
  max 0 (S₁.min' (Finset.insert_nonempty _ _) - S₀.max' (Finset.insert_nonempty _ _))

private theorem sum_kuhnBaryCoord_eq_choquetWeight (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d)
    {y : Euc (d - 1)} (hy : y ∈ (kuhnModelSimplex d hd c.2).carrier) (τ : Fin d → Bool) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ kuhnCellVertex d hd c m = unitVertexEquiv d hd τ),
      baryCoord (kuhnModelSimplex d hd c.2) m y) =
    choquetWeight (insertCoord (by omega) c.1.1 (if c.1.2 then 1 else 0) y) τ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hy_box, hy_anti⟩ := (mem_kuhnModelSimplex_carrier_iff d hd c.2 y).mp hy
  obtain ⟨hL0, hLmid, hLhi⟩ := kuhnLevel_eval d hd c.2 y
  set x : Euc d := insertCoord hd1 c.1.1 (if c.1.2 then 1 else 0) y
  set e := finSubAddEquiv hd1
  let S₁ : Finset ℝ :=
    insert 1 ((Finset.univ.filter fun j : Fin d ↦ τ j = true).image fun j ↦ x j)
  let S₀ : Finset ℝ :=
    insert 0 ((Finset.univ.filter fun j : Fin d ↦ τ j = false).image fun j ↦ x j)
  set mn := S₁.min' (Finset.insert_nonempty _ _)
  set mx := S₀.max' (Finset.insert_nonempty _ _)
  have hmn_mem : ∀ j : Fin d, τ j = true → mn ≤ x j := fun j hj ↦
    Finset.min'_le S₁ (x j) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
  have hmn_le1 : mn ≤ 1 := Finset.min'_le S₁ 1 (Finset.mem_insert_self _ _)
  have hmx_mem : ∀ j : Fin d, τ j = false → x j ≤ mx := fun j hj ↦
    Finset.le_max' S₀ (x j) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
  have h0_le_mx : 0 ≤ mx := Finset.le_max' S₀ 0 (Finset.mem_insert_self _ _)
  let j_of : Fin (d - 1) → Fin d := fun s ↦ e.symm ((e c.1.1).succAbove (c.2 s))
  have hx_j : ∀ s : Fin (d - 1), x (j_of s) = y (c.2 s) := fun s ↦ by
    dsimp only [x, j_of]
    exact insertCoord_succAbove hd1 c.1.1 _ y (c.2 s)
  have hx_i : x c.1.1 = if c.1.2 then 1 else 0 := insertCoord_same hd1 c.1.1 _ y
  have hkuhn_le1 : ∀ k : ℕ, kuhnLevel d hd c.2 y k ≤ 1 := fun k ↦ by
    by_cases hk0 : k = 0
    · rw [hk0, hL0]
    · by_cases hkle : k ≤ d - 1
      · rw [hLmid k (by omega) hkle]; exact (hy_box _).2
      · rw [hLhi k (by omega)]; norm_num
  have hkuhn_ge0 : ∀ k : ℕ, 0 ≤ kuhnLevel d hd c.2 y k := fun k ↦ by
    by_cases hk0 : k = 0
    · rw [hk0, hL0]; norm_num
    · by_cases hkle : k ≤ d - 1
      · rw [hLmid k (by omega) hkle]; exact (hy_box _).1
      · rw [hLhi k (by omega)]
  by_cases hex : ∃ m : Fin d, kuhnCellVertex d hd c m = unitVertexEquiv d hd τ
  · obtain ⟨m₀, hm₀⟩ := hex
    have hflt : Finset.univ.filter
        (fun m : Fin d ↦ kuhnCellVertex d hd c m = unitVertexEquiv d hd τ) = {m₀} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hm ↦ kuhnCellVertex_injective d hd c (hm.trans hm₀.symm), fun h ↦ h ▸ hm₀⟩
    have hτ_eq : kuhnBitString d hd c m₀ = τ := (unitVertexEquiv d hd).injective hm₀
    have hτ_i : τ c.1.1 = c.1.2 := by rw [← hτ_eq, (kuhnBitString_eval d hd c m₀).1]
    have hτ_s : ∀ s : Fin (d - 1), τ (j_of s) = decide (s.val < m₀.val) := fun s ↦ by
      rw [← hτ_eq]
      dsimp only [j_of]
      rw [(kuhnBitString_eval d hd c m₀).2.1 (c.2 s), c.2.symm_apply_apply]
    -- Show `mn = kuhnLevel d hd c.2 y m₀.val`:
    have hmn_eq : mn = kuhnLevel d hd c.2 y m₀.val := by
      apply le_antisymm
      · by_cases hm0 : m₀.val = 0
        · rw [hm0, hL0]; exact hmn_le1
        · rw [hLmid m₀.val (by omega) (by have := m₀.isLt; omega)]
          let s₀ : Fin (d - 1) := ⟨m₀.val - 1, by have := m₀.isLt; omega⟩
          have hs₀_true : τ (j_of s₀) = true := by
            rw [hτ_s s₀]; simp [s₀]; omega
          simpa [hx_j s₀] using hmn_mem (j_of s₀) hs₀_true
      · refine Finset.le_min' S₁ _ _ fun v hv ↦ ?_
        rcases Finset.mem_insert.mp hv with rfl | himg
        · exact hkuhn_le1 m₀.val
        · obtain ⟨j, hj_f, rfl⟩ := Finset.mem_image.mp himg
          have hj_true : τ j = true := (Finset.mem_filter.mp hj_f).2
          by_cases hji : j = c.1.1
          · have hcb : c.1.2 = true := by rw [← hτ_i, ← hji, hj_true]
            rw [hji, hx_i, hcb]
            simp only [↓reduceIte]
            exact hkuhn_le1 m₀.val
          · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
            have hj_eq : j = j_of (c.2.symm r) := by
              dsimp only [j_of]; rw [c.2.apply_symm_apply, hr, e.symm_apply_apply]
            rw [hj_eq] at hj_true ⊢
            have hlt : (c.2.symm r).val < m₀.val := by simpa [hτ_s] using hj_true
            rw [hx_j, hLmid m₀.val (by omega) (by have := m₀.isLt; omega)]
            exact hy_anti (by change (c.2.symm r).val ≤ m₀.val - 1; omega)
    -- Show `mx = kuhnLevel d hd c.2 y (m₀.val + 1)`:
    have hmx_eq : mx = kuhnLevel d hd c.2 y (m₀.val + 1) := by
      apply le_antisymm
      · refine Finset.max'_le S₀ _ _ fun v hv ↦ ?_
        rcases Finset.mem_insert.mp hv with rfl | himg
        · exact hkuhn_ge0 (m₀.val + 1)
        · obtain ⟨j, hj_f, rfl⟩ := Finset.mem_image.mp himg
          have hj_false : τ j = false := (Finset.mem_filter.mp hj_f).2
          by_cases hji : j = c.1.1
          · have hcb : c.1.2 = false := by rw [← hτ_i, ← hji, hj_false]
            rw [hji, hx_i, hcb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hkuhn_ge0 (m₀.val + 1)
          · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
            have hj_eq : j = j_of (c.2.symm r) := by
              dsimp only [j_of]; rw [c.2.apply_symm_apply, hr, e.symm_apply_apply]
            rw [hj_eq] at hj_false ⊢
            have hge : m₀.val ≤ (c.2.symm r).val := by
              have hnot : ¬ ((c.2.symm r).val < m₀.val) := by simpa [hτ_s] using hj_false
              omega
            have hm_lt : m₀.val < d - 1 := lt_of_le_of_lt hge (c.2.symm r).isLt
            rw [hx_j, hLmid (m₀.val + 1) (by omega) (by omega)]
            exact hy_anti (by change m₀.val + 1 - 1 ≤ (c.2.symm r).val; omega)
      · by_cases hle1 : m₀.val + 1 ≤ d - 1
        · rw [hLmid (m₀.val + 1) (by omega) hle1]
          let s₁ : Fin (d - 1) := ⟨m₀.val + 1 - 1, by omega⟩
          have hs₁_false : τ (j_of s₁) = false := by
            rw [hτ_s s₁]; simp [s₁]
          change y (c.2 s₁) ≤ mx
          simpa [hx_j s₁] using hmx_mem (j_of s₁) hs₁_false
        · rw [hLhi (m₀.val + 1) (by omega)]
          exact h0_le_mx
    rw [hflt, Finset.sum_singleton, baryCoord_kuhnModelSimplex]
    have hnn := (mem_carrier_iff_baryCoord_nonneg (kuhnModelSimplex d hd c.2) y).mp hy m₀
    rw [baryCoord_kuhnModelSimplex] at hnn
    unfold choquetWeight
    change kuhnCoord d hd c.2 m₀ y = max 0 (mn - mx)
    rw [hmn_eq, hmx_eq, ← kuhnCoord, max_eq_right hnn]
  · have hflt_emp : Finset.univ.filter
        (fun m : Fin d ↦ kuhnCellVertex d hd c m = unitVertexEquiv d hd τ) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hm ↦ hex ⟨m, hm⟩
    rw [hflt_emp, Finset.sum_empty]
    -- Show `mn - mx ≤ 0`:
    suffices hle0 : mn - mx ≤ 0 by
      unfold choquetWeight
      change 0 = max 0 (mn - mx)
      exact (max_eq_left hle0).symm
    by_cases hti : τ c.1.1 = c.1.2
    · -- Since `τ` matches `c.1.2` at `c.1.1` yet `τ ≠ kuhnBitString c m` for every `m`,
      -- there exist `s₁ < s₂` with `τ (j_of s₁) = false` and `τ (j_of s₂) = true`!
      have hbad : ∃ s₁ s₂ : Fin (d - 1), s₁ < s₂ ∧ τ (j_of s₁) = false ∧ τ (j_of s₂) = true := by
        by_contra hmono
        push Not at hmono
        -- Count `true`s in `s ↦ τ (j_of s)`:
        let k_cnt : ℕ := (Finset.univ.filter fun s : Fin (d - 1) ↦ τ (j_of s) = true).card
        have hk_le : k_cnt ≤ d - 1 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin (d - 1))
        let m₀ : Fin d := ⟨k_cnt, by omega⟩
        apply hex
        refine ⟨m₀, ?_⟩
        unfold kuhnCellVertex
        congr 1
        ext j
        by_cases hji : j = c.1.1
        · rw [hji, (kuhnBitString_eval d hd c m₀).1, hti]
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
          have hj_eq : j = e.symm ((e c.1.1).succAbove r) := by rw [hr, e.symm_apply_apply]
          rw [hj_eq, (kuhnBitString_eval d hd c m₀).2.1 r]
          set s := c.2.symm r
          have hj_s : e.symm ((e c.1.1).succAbove r) = j_of s := by
            dsimp only [j_of, s]; rw [c.2.apply_symm_apply]
          rw [hj_s]
          cases hts : τ (j_of s)
          · have hsub_s : (Finset.univ.filter fun t : Fin (d - 1) ↦ τ (j_of t) = true) ⊆
                Finset.Iio s := by
              intro t ht
              have htt : τ (j_of t) = true := (Finset.mem_filter.mp ht).2
              rw [Finset.mem_Iio]
              by_contra hge
              rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
              · rw [hts] at htt; exact Bool.false_ne_true htt
              · exact hmono s t hgt hts htt
            have hle_s : k_cnt ≤ s.val := by
              have hc := Finset.card_le_card hsub_s
              rwa [Fin.card_Iio] at hc
            have hnot_lt : ¬ (s.val < m₀.val) := by dsimp [m₀]; omega
            simp [hnot_lt]
          · have hsup_s : Finset.Iic s ⊆
                Finset.univ.filter fun t : Fin (d - 1) ↦ τ (j_of t) = true := by
              intro t ht
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ t, ?_⟩
              rcases eq_or_lt_of_le (Finset.mem_Iic.mp ht) with rfl | hlt
              · exact hts
              · by_contra htf
                have htf' : τ (j_of t) = false := Bool.eq_false_iff.mpr htf
                exact hmono t s hlt htf' hts
            have hlt_k : s.val < k_cnt := by
              have hc := Finset.card_le_card hsup_s
              rw [Fin.card_Iic] at hc
              omega
            have hlt_m : s.val < m₀.val := hlt_k
            simp [hlt_m]
      obtain ⟨s₁, s₂, hlt_s, hs₁_f, hs₂_t⟩ := hbad
      have h1 : mn ≤ y (c.2 s₂) := by simpa [hx_j s₂] using hmn_mem (j_of s₂) hs₂_t
      have h2 : y (c.2 s₁) ≤ mx := by simpa [hx_j s₁] using hmx_mem (j_of s₁) hs₁_f
      have h3 : y (c.2 s₂) ≤ y (c.2 s₁) := hy_anti hlt_s.le
      linarith
    · cases hcb : c.1.2
      · have hti_t : τ c.1.1 = true := by cases h : τ c.1.1 <;> simp_all
        have hmn0 : mn ≤ 0 := by simpa [hx_i, hcb] using hmn_mem c.1.1 hti_t
        linarith
      · have hti_f : τ c.1.1 = false := by cases h : τ c.1.1 <;> simp_all
        have hmx1 : 1 ≤ mx := by simpa [hx_i, hcb] using hmx_mem c.1.1 hti_f
        linarith

theorem kuhn_vertex_surjective (d : ℕ) (hd : 3 ≤ d) (v : (unitHypercube d hd).Vertex) :
    ∃ (c : KuhnCell d) (m : Fin d), kuhnCellVertex d hd c m = v := by
  let τ := (unitVertexEquiv d hd).symm v
  have hv_eq : v = unitVertexEquiv d hd τ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
  have hd1 : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, hd1⟩
  let e := finSubAddEquiv hd1
  let w : Fin (d - 1) → Nat := fun r ↦ if τ (e.symm ((e i₀).succAbove r)) then 1 else 0
  let σ : Equiv.Perm (Fin (d - 1)) := Tuple.sortDesc w
  have hanti : Antitone (w ∘ σ) := Tuple.antitone_sortDesc w
  let k_cnt : ℕ :=
    (Finset.univ.filter fun s : Fin (d - 1) ↦ w (σ s) = 1).card
  have hk_le : k_cnt ≤ d - 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin (d - 1))
  let m₀ : Fin d := ⟨k_cnt, by omega⟩
  let c₀ : KuhnCell d := ((i₀, τ i₀), σ)
  refine ⟨c₀, m₀, ?_⟩
  rw [hv_eq]
  unfold kuhnCellVertex
  congr 1
  ext j
  by_cases hji : j = i₀
  · rw [hji]
    exact (kuhnBitString_eval d hd c₀ m₀).1
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
    have hj_eq : j = e.symm ((e i₀).succAbove r) := by rw [hr, e.symm_apply_apply]
    rw [hj_eq, (kuhnBitString_eval d hd c₀ m₀).2.1 r]
    set s := σ.symm r
    have hw_s : w (σ s) = if τ (e.symm ((e i₀).succAbove r)) then 1 else 0 := by
      dsimp only [w, s]; rw [σ.apply_symm_apply]
    cases htr : τ (e.symm ((e i₀).succAbove r))
    · rw [htr] at hw_s
      simp only [Bool.false_eq_true, ↓reduceIte] at hw_s
      have hsub : (Finset.univ.filter fun t : Fin (d - 1) ↦ w (σ t) = 1) ⊆ Finset.Iio s := by
        intro t ht
        have hwt : w (σ t) = 1 := (Finset.mem_filter.mp ht).2
        rw [Finset.mem_Iio]
        by_contra hge
        have hle : w (σ t) ≤ w (σ s) := hanti (le_of_not_gt hge)
        omega
      have hle_s : k_cnt ≤ s.val := by
        have hc := Finset.card_le_card hsub
        rwa [Fin.card_Iio] at hc
      have hnot : ¬ (s.val < m₀.val) := by dsimp [m₀]; omega
      simp [hnot]
    · rw [htr] at hw_s
      simp only [↓reduceIte] at hw_s
      have hsup : Finset.Iic s ⊆ Finset.univ.filter fun t : Fin (d - 1) ↦ w (σ t) = 1 := by
        intro t ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ?_⟩
        have h1 : w (σ s) ≤ w (σ t) := hanti (Finset.mem_Iic.mp ht)
        have h2 : w (σ t) ≤ 1 := by dsimp [w]; split_ifs <;> omega
        omega
      have hlt_s : s.val < m₀.val := by
        have hc := Finset.card_le_card hsup
        rw [Fin.card_Iic] at hc
        dsimp [m₀]; omega
      simp [hlt_s]

theorem kuhn_chart_vertex (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) (m : Fin d) :
    unitFacetParam d hd c.1 ((kuhnModelSimplex d hd c.2).vertex m) =
      vertexBoundaryPoint (unitHypercube d hd) (Nat.le_trans (by decide : 1 ≤ 3) hd)
        (kuhnCellVertex d hd c m) := by
  apply BoundaryPoint.ext
  change (unitFacetParam d hd c.1 (kuhnModelVertex d c.2 m)).val =
    (kuhnCellVertex d hd c m).val
  have hy_box : kuhnModelVertex d c.2 m ∈ unitBox (d - 1) :=
    ((mem_kuhnModelSimplex_carrier_iff d hd c.2 _).mp
      ((kuhnModelSimplex d hd c.2).vertex_mem_carrier m)).1
  rw [unitFacetParam_val_of_mem_unitBox d hd c.1 hy_box,
    (kuhnBitString_eval d hd c m).2.2]
  rfl

theorem kuhn_isOpen_openCell (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) :
    IsOpen (unitFacetParam d hd c.1 '' (kuhnModelSimplex d hd c.2).openCarrier) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let Q := unitHypercube d hd
  let F := unitFacet d hd c.1
  have hparam_F : ∀ w : Euc (d - 1), (unitFacetParam d hd c.1 w).val ∈ F.carrier := fun w ↦
    (mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2).mpr (clampUnitBox_mem_unitBox (d - 1) w)
  rw [Metric.isOpen_iff]
  rintro _ ⟨x₀, hx₀, rfl⟩
  let p₀ := unitFacetParam d hd c.1 x₀
  obtain ⟨hx₀_oo, _⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd c.2 x₀).mp hx₀
  let U_open : Set (BoundaryPoint Q) := (⋃ G ∈ Q.facets.erase F, facetSet Q G)ᶜ
  have hU_open : IsOpen U_open :=
    (isClosed_biUnion_finset fun G _ ↦ isClosed_facetSet Q G).isOpen_compl
  have hp₀_U : p₀ ∈ U_open := by
    simp only [U_open, mem_compl_iff, mem_iUnion, facetSet, not_exists]
    intro G hG hpG
    have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
    obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective G
    have hqp : q ≠ c.1 := fun h ↦ hGF (congrArg (unitFacet d hd) h)
    change (unitFacetParam d hd c.1 x₀).val ∈ (unitFacet d hd q).carrier at hpG
    rw [unitFacetParam_val_of_mem_unitBox d hd c.1 (openUnitBox_subset (d - 1) hx₀_oo)] at hpG
    have hq_val : (insertCoord hd1 c.1.1 (if c.1.2 then 1 else 0) x₀) q.1 =
        if q.2 then (1 : ℝ) else 0 := hpG.2
    by_cases hq1 : q.1 = c.1.1
    · have hqp2 : q.2 ≠ c.1.2 := fun h2 ↦ hqp (Prod.ext hq1 h2)
      rw [hq1, insertCoord_same] at hq_val
      cases hqb : q.2 <;> cases hcb : c.1.2 <;> simp_all
    · set e := finSubAddEquiv hd1
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hq1)
      have hq_eq : q.1 = e.symm ((e c.1.1).succAbove k) := by rw [hk, e.symm_apply_apply]
      rw [hq_eq, insertCoord_succAbove] at hq_val
      have hk1 : 0 < x₀ k := (hx₀_oo k).1
      have hk2 : x₀ k < 1 := (hx₀_oo k).2
      cases hqb : q.2 <;> simp [hqb] at hq_val <;> linarith
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  obtain ⟨r₂, hr₂, hball_σ⟩ :=
    Metric.isOpen_iff.mp (kuhnModelSimplex d hd c.2).isOpen_openCarrier x₀ hx₀
  let r := min r₁ r₂
  refine ⟨r, lt_min hr₁ hr₂, fun p hp ↦ ?_⟩
  have hp_U : p ∈ U_open := hball_U (Metric.ball_subset_ball (min_le_left _ _) hp)
  have hp_F : p.val ∈ F.carrier := by
    obtain ⟨H, hH, hpH⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ Q ▸ Set.mem_univ p)
    by_cases hHF : H = F
    · exact hHF ▸ hpH
    · exact (hp_U (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_erase.mpr ⟨hHF, hH⟩, hpH⟩)).elim
  let y : Euc (d - 1) := removeCoord hd1 c.1.1 p.val
  have hy_box : y ∈ unitBox (d - 1) := by
    rw [← mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2,
      insertCoord_removeCoord hd1 c.1.1 hp_F.2]
    exact hp_F
  have hchart_y : unitFacetParam d hd c.1 y = p := BoundaryPoint.ext (by
    rw [unitFacetParam_val_of_mem_unitBox d hd c.1 hy_box]
    exact insertCoord_removeCoord hd1 c.1.1 hp_F.2)
  have hdist_eq : dist p p₀ = ‖y - x₀‖ := by
    rw [facet_segment_boundaryDist_eq_norm Q hd2 F hp_F (hparam_F x₀),
      unitFacetParam_val_of_mem_unitBox d hd c.1 (openUnitBox_subset (d - 1) hx₀_oo),
      ← insertCoord_removeCoord hd1 c.1.1 hp_F.2, norm_insertCoord_sub]
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, ← hdist_eq]
    exact Metric.mem_ball.mp hp
  exact ⟨y, hball_σ (Metric.ball_subset_ball (min_le_right _ _) hy_ball), hchart_y⟩

theorem kuhn_injOn_openCell (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) :
    Set.InjOn (unitFacetParam d hd c.1) (kuhnModelSimplex d hd c.2).openCarrier := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hd1 : 1 ≤ d := by omega
  have hb₁ := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 x₁).mp
    ((kuhnModelSimplex d hd c.2).openCarrier_subset_carrier hx₁)).1
  have hb₂ := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 x₂).mp
    ((kuhnModelSimplex d hd c.2).openCarrier_subset_carrier hx₂)).1
  have hv : (unitFacetParam d hd c.1 x₁).val = (unitFacetParam d hd c.1 x₂).val :=
    congrArg BoundaryPoint.val heq
  rw [unitFacetParam_val_of_mem_unitBox d hd c.1 hb₁,
    unitFacetParam_val_of_mem_unitBox d hd c.1 hb₂] at hv
  rw [← removeCoord_insertCoord hd1 c.1.1 (if c.1.2 then 1 else 0) x₁, hv,
    removeCoord_insertCoord]

theorem kuhn_openCell_pairwiseDisjoint (d : ℕ) (hd : 3 ≤ d) :
    Pairwise fun c₁ c₂ : KuhnCell d ↦
      Disjoint (unitFacetParam d hd c₁.1 '' (kuhnModelSimplex d hd c₁.2).openCarrier)
        (unitFacetParam d hd c₂.1 '' (kuhnModelSimplex d hd c₂.2).openCarrier) := by
  intro c₁ c₂ hne
  have hd1 : 1 ≤ d := by omega
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  obtain ⟨ho₁, _⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd c₁.2 x₁).mp hx₁
  obtain ⟨ho₂, _⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd c₂.2 x₂).mp hx₂
  have hv : (unitFacetParam d hd c₂.1 x₂).val = (unitFacetParam d hd c₁.1 x₁).val :=
    congrArg BoundaryPoint.val heq
  rw [unitFacetParam_val_of_mem_unitBox d hd c₁.1 (openUnitBox_subset (d - 1) ho₁),
    unitFacetParam_val_of_mem_unitBox d hd c₂.1 (openUnitBox_subset (d - 1) ho₂)] at hv
  have hp_eq : c₁.1 = c₂.1 := by
    by_contra hne_p
    by_cases h1 : c₁.1.1 = c₂.1.1
    · have h2 : c₁.1.2 ≠ c₂.1.2 := fun hb ↦ hne_p (Prod.ext h1 hb)
      have hc := congrArg (· c₁.1.1) hv
      rw [h1, insertCoord_same, insertCoord_same] at hc
      cases hcb1 : c₁.1.2 <;> cases hcb2 : c₂.1.2 <;> simp_all
    · set e := finSubAddEquiv hd1
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne (Ne.symm h1))
      have h2_eq : c₂.1.1 = e.symm ((e c₁.1.1).succAbove k) := by rw [hk, e.symm_apply_apply]
      have hc := congrArg (· c₂.1.1) hv
      rw [insertCoord_same] at hc
      conv_rhs at hc => rw [h2_eq, insertCoord_succAbove]
      have hk1 : 0 < x₁ k := (ho₁ k).1
      have hk2 : x₁ k < 1 := (ho₁ k).2
      cases hcb2 : c₂.1.2 <;> simp [hcb2] at hc <;> linarith
  have hx_eq : x₁ = x₂ := by
    rw [hp_eq] at hv
    rw [← removeCoord_insertCoord hd1 c₂.1.1 (if c₂.1.2 then 1 else 0) x₁, ← hv,
      removeCoord_insertCoord]
  subst hx_eq
  have hσ_ne : c₁.2 ≠ c₂.2 := fun hσ ↦ hne (Prod.ext hp_eq hσ)
  exact Set.disjoint_left.mp (kuhnModelSimplex_openCarrier_disjoint d hd hσ_ne) hx₁ hx₂

theorem kuhn_closedCell_cover (d : ℕ) (hd : 3 ≤ d) :
    (⋃ c : KuhnCell d, unitFacetParam d hd c.1 '' (kuhnModelSimplex d hd c.2).carrier) =
      Set.univ := by
  have hd1 : 1 ≤ d := by omega
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨F, _, hpF⟩ :=
    Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ (unitHypercube d hd) ▸ Set.mem_univ p)
  obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective F
  change p.val ∈ (unitFacet d hd q).carrier at hpF
  let y : Euc (d - 1) := removeCoord hd1 q.1 p.val
  have hy_box : y ∈ unitBox (d - 1) := by
    rw [← mem_unitFacetCarrier_insertCoord hd1 q.1 q.2, insertCoord_removeCoord hd1 q.1 hpF.2]
    exact hpF
  rw [← iUnion_kuhnModelSimplex_carrier_eq_unitBox d hd] at hy_box
  obtain ⟨σ, hy_σ⟩ := Set.mem_iUnion.mp hy_box
  refine ⟨(q, σ), y, hy_σ, BoundaryPoint.ext ?_⟩
  rw [unitFacetParam_val_of_mem_unitBox d hd q
    ((mem_kuhnModelSimplex_carrier_iff d hd σ y).mp hy_σ).1]
  exact insertCoord_removeCoord hd1 q.1 hpF.2

theorem kuhn_skeleton_null (d : ℕ) (hd : 3 ≤ d) :
    boundaryHausdorffMeasure (unitHypercube d hd)
      (Set.univ \ ⋃ c : KuhnCell d,
        unitFacetParam d hd c.1 '' (kuhnModelSimplex d hd c.2).openCarrier) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
    rwa [finrank_euclideanSpace_fin] at h
  have hcov_all :
      (Set.univ \ ⋃ c : KuhnCell d,
        unitFacetParam d hd c.1 '' (kuhnModelSimplex d hd c.2).openCarrier) ⊆
      ⋃ c : KuhnCell d,
        unitFacetParam d hd c.1 ''
          ((kuhnModelSimplex d hd c.2).carrier \ (kuhnModelSimplex d hd c.2).openCarrier) := by
    rintro p ⟨_, hnot⟩
    obtain ⟨F, _, hpF⟩ :=
      Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ (unitHypercube d hd) ▸ Set.mem_univ p)
    obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective F
    change p.val ∈ (unitFacet d hd q).carrier at hpF
    let y : Euc (d - 1) := removeCoord hd1 q.1 p.val
    have hy_box : y ∈ unitBox (d - 1) := by
      rw [← mem_unitFacetCarrier_insertCoord hd1 q.1 q.2,
        insertCoord_removeCoord hd1 q.1 hpF.2]
      exact hpF
    rw [← iUnion_kuhnModelSimplex_carrier_eq_unitBox d hd] at hy_box
    obtain ⟨σ, hy_σ⟩ := Set.mem_iUnion.mp hy_box
    have hchart : unitFacetParam d hd q y = p := BoundaryPoint.ext (by
      rw [unitFacetParam_val_of_mem_unitBox d hd q
        ((mem_kuhnModelSimplex_carrier_iff d hd σ y).mp hy_σ).1]
      exact insertCoord_removeCoord hd1 q.1 hpF.2)
    refine Set.mem_iUnion.mpr ⟨(q, σ), y, ⟨hy_σ, fun ho ↦ ?_⟩, hchart⟩
    exact hnot (Set.mem_iUnion.mpr ⟨(q, σ), y, ho, hchart⟩)
  refine nonpos_iff_eq_zero.mp ((measure_mono hcov_all).trans ((measure_iUnion_le _).trans ?_))
  have h0 : ∀ c : KuhnCell d,
      boundaryHausdorffMeasure (unitHypercube d hd)
        (unitFacetParam d hd c.1 ''
          ((kuhnModelSimplex d hd c.2).carrier \
            (kuhnModelSimplex d hd c.2).openCarrier)) = 0 := by
    intro c
    set B := (kuhnModelSimplex d hd c.2).carrier \ (kuhnModelSimplex d hd c.2).openCarrier
    have hle :=
      ((lipschitzWith_unitFacetParam d hd c.1).lipschitzOnWith
        (s := B)).euclideanHausdorffMeasure_image_le (d - 1)
    have hle' : boundaryHausdorffMeasure (unitHypercube d hd) (unitFacetParam d hd c.1 '' B) ≤
        (volume : Measure (Euc (d - 1))) B := by
      simpa [boundaryHausdorffMeasure, hvol_euc] using hle
    exact nonpos_iff_eq_zero.mp
      (hle'.trans_eq (kuhnModelSimplex d hd c.2).volume_carrier_sdiff_openCarrier)
  simp [h0]

theorem kuhn_baryWeight_consistent (d : ℕ) (hd : 3 ≤ d) {c₁ c₂ : KuhnCell d}
    {x₁ x₂ : Euc (d - 1)} (hx₁ : x₁ ∈ (kuhnModelSimplex d hd c₁.2).carrier)
    (hx₂ : x₂ ∈ (kuhnModelSimplex d hd c₂.2).carrier)
    (hchart : unitFacetParam d hd c₁.1 x₁ = unitFacetParam d hd c₂.1 x₂)
    (v : (unitHypercube d hd).Vertex) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ kuhnCellVertex d hd c₁ m = v),
      baryCoord (kuhnModelSimplex d hd c₁.2) m x₁) =
    (∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ kuhnCellVertex d hd c₂ m = v),
      baryCoord (kuhnModelSimplex d hd c₂.2) m x₂) := by
  let τ := (unitVertexEquiv d hd).symm v
  have hv_eq : v = unitVertexEquiv d hd τ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
  rw [hv_eq, sum_kuhnBaryCoord_eq_choquetWeight d hd c₁ hx₁ τ,
    sum_kuhnBaryCoord_eq_choquetWeight d hd c₂ hx₂ τ]
  have hb₁ := ((mem_kuhnModelSimplex_carrier_iff d hd c₁.2 x₁).mp hx₁).1
  have hb₂ := ((mem_kuhnModelSimplex_carrier_iff d hd c₂.2 x₂).mp hx₂).1
  have hval : (unitFacetParam d hd c₁.1 x₁).val = (unitFacetParam d hd c₂.1 x₂).val :=
    congrArg BoundaryPoint.val hchart
  rw [unitFacetParam_val_of_mem_unitBox d hd c₁.1 hb₁,
    unitFacetParam_val_of_mem_unitBox d hd c₂.1 hb₂] at hval
  rw [hval]

theorem kuhn_chart_localIsometry_open (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d)
    (x₀ : Euc (d - 1)) (hx₀ : x₀ ∈ (kuhnModelSimplex d hd c.2).openCarrier) :
    ∃ r > 0,
      Metric.ball x₀ r ⊆ (kuhnModelSimplex d hd c.2).openCarrier ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        dist (unitFacetParam d hd c.1 x) (unitFacetParam d hd c.1 y) = dist x y) ∧
      (∀ p ∈ Metric.ball (unitFacetParam d hd c.1 x₀) r,
        ∃ x ∈ Metric.ball x₀ r, unitFacetParam d hd c.1 x = p) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let Q := unitHypercube d hd
  let F := unitFacet d hd c.1
  let p₀ := unitFacetParam d hd c.1 x₀
  have hparam_F : ∀ w : Euc (d - 1), (unitFacetParam d hd c.1 w).val ∈ F.carrier := fun w ↦
    (mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2).mpr (clampUnitBox_mem_unitBox (d - 1) w)
  obtain ⟨hx₀_oo, _⟩ := (mem_kuhnModelSimplex_openCarrier_iff d hd c.2 x₀).mp hx₀
  let U_open : Set (BoundaryPoint Q) := (⋃ G ∈ Q.facets.erase F, facetSet Q G)ᶜ
  have hU_open : IsOpen U_open :=
    (isClosed_biUnion_finset fun G _ ↦ isClosed_facetSet Q G).isOpen_compl
  have hp₀_U : p₀ ∈ U_open := by
    simp only [U_open, mem_compl_iff, mem_iUnion, facetSet, not_exists]
    intro G hG hpG
    have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
    obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective G
    have hqp : q ≠ c.1 := fun h ↦ hGF (congrArg (unitFacet d hd) h)
    change (unitFacetParam d hd c.1 x₀).val ∈ (unitFacet d hd q).carrier at hpG
    rw [unitFacetParam_val_of_mem_unitBox d hd c.1 (openUnitBox_subset (d - 1) hx₀_oo)] at hpG
    have hq_val : (insertCoord hd1 c.1.1 (if c.1.2 then 1 else 0) x₀) q.1 =
        if q.2 then (1 : ℝ) else 0 := hpG.2
    by_cases hq1 : q.1 = c.1.1
    · rw [hq1, insertCoord_same] at hq_val
      have hqp2 : q.2 ≠ c.1.2 := fun h2 ↦ hqp (Prod.ext hq1 h2)
      cases hqb : q.2 <;> cases hcb : c.1.2 <;> simp_all
    · set e := finSubAddEquiv hd1
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (e.injective.ne hq1)
      have hq_eq : q.1 = e.symm ((e c.1.1).succAbove k) := by rw [hk, e.symm_apply_apply]
      rw [hq_eq, insertCoord_succAbove] at hq_val
      have hk1 : 0 < x₀ k := (hx₀_oo k).1
      have hk2 : x₀ k < 1 := (hx₀_oo k).2
      cases hqb : q.2 <;> simp [hqb] at hq_val <;> linarith
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  obtain ⟨r₂, hr₂, hball_σ⟩ :=
    Metric.isOpen_iff.mp (kuhnModelSimplex d hd c.2).isOpen_openCarrier x₀ hx₀
  let r := min r₁ r₂
  have hsub_σ : Metric.ball x₀ r ⊆ (kuhnModelSimplex d hd c.2).openCarrier :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball_σ
  refine ⟨r, lt_min hr₁ hr₂, hsub_σ, ?_, ?_⟩
  · intro x hx y hy
    have hbx := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 x).mp
      ((kuhnModelSimplex d hd c.2).openCarrier_subset_carrier (hsub_σ hx))).1
    have hby := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 y).mp
      ((kuhnModelSimplex d hd c.2).openCarrier_subset_carrier (hsub_σ hy))).1
    rw [facet_segment_boundaryDist_eq_norm Q hd2 F (hparam_F x) (hparam_F y),
      unitFacetParam_val_of_mem_unitBox d hd c.1 hbx,
      unitFacetParam_val_of_mem_unitBox d hd c.1 hby,
      norm_insertCoord_sub, dist_eq_norm]
  · intro p hp
    have hp_U : p ∈ U_open := hball_U (Metric.ball_subset_ball (min_le_left _ _) hp)
    have hp_F : p.val ∈ F.carrier := by
      obtain ⟨H, hH, hpH⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ Q ▸ Set.mem_univ p)
      by_cases hHF : H = F
      · exact hHF ▸ hpH
      · exact (hp_U (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_erase.mpr ⟨hHF, hH⟩, hpH⟩)).elim
    let y : Euc (d - 1) := removeCoord hd1 c.1.1 p.val
    have hy_box : y ∈ unitBox (d - 1) := by
      rw [← mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2,
        insertCoord_removeCoord hd1 c.1.1 hp_F.2]
      exact hp_F
    have hchart_y : unitFacetParam d hd c.1 y = p := BoundaryPoint.ext (by
      rw [unitFacetParam_val_of_mem_unitBox d hd c.1 hy_box]
      exact insertCoord_removeCoord hd1 c.1.1 hp_F.2)
    have hdist_eq : dist p p₀ = ‖y - x₀‖ := by
      rw [facet_segment_boundaryDist_eq_norm Q hd2 F hp_F (hparam_F x₀),
        unitFacetParam_val_of_mem_unitBox d hd c.1 (openUnitBox_subset (d - 1) hx₀_oo),
        ← insertCoord_removeCoord hd1 c.1.1 hp_F.2, norm_insertCoord_sub]
    refine ⟨y, ?_, hchart_y⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hdist_eq]
    exact Metric.mem_ball.mp hp

theorem kuhn_local_radial_subisometry (d : ℕ) (hd : 3 ≤ d)
    (p : BoundaryPoint (unitHypercube d hd)) :
    ∃ r_p > 0, ∀ z ∈ Metric.ball p r_p,
      ∃ (c : KuhnCell d) (x_p x_z : Euc (d - 1)),
        x_p ∈ (kuhnModelSimplex d hd c.2).carrier ∧
        x_z ∈ (kuhnModelSimplex d hd c.2).carrier ∧
        unitFacetParam d hd c.1 x_p = p ∧
        unitFacetParam d hd c.1 x_z = z ∧
        ‖x_z - x_p‖ ≤ dist p z := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let Q := unitHypercube d hd
  let C : KuhnCell d → Set (BoundaryPoint Q) := fun c ↦
    unitFacetParam d hd c.1 '' (kuhnModelSimplex d hd c.2).carrier
  have hC_closed : ∀ c : KuhnCell d, IsClosed (C c) := fun c ↦
    ((kuhnModelSimplex d hd c.2).isCompact_carrier.image
      (lipschitzWith_unitFacetParam d hd c.1).continuous).isClosed
  let bad : Finset (KuhnCell d) := Finset.univ.filter fun c ↦ p ∉ C c
  let K_bad : Set (BoundaryPoint Q) := ⋃ c ∈ bad, C c
  have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun c _ ↦ hC_closed c
  have hp_compl : p ∈ K_badᶜ := by
    simp only [K_bad, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro c hc hpC
    exact (Finset.mem_filter.mp hc).2 hpC
  obtain ⟨r_p, hr_p, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl p hp_compl
  refine ⟨r_p, hr_p, fun z hz ↦ ?_⟩
  obtain ⟨F, _, hzF⟩ :=
    Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ Q ▸ Set.mem_univ z)
  obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective F
  change z.val ∈ (unitFacet d hd q).carrier at hzF
  let y_z : Euc (d - 1) := removeCoord hd1 q.1 z.val
  have hyz_box : y_z ∈ unitBox (d - 1) := by
    rw [← mem_unitFacetCarrier_insertCoord hd1 q.1 q.2, insertCoord_removeCoord hd1 q.1 hzF.2]
    exact hzF
  rw [← iUnion_kuhnModelSimplex_carrier_eq_unitBox d hd] at hyz_box
  obtain ⟨σ, hyz_σ⟩ := Set.mem_iUnion.mp hyz_box
  let c : KuhnCell d := (q, σ)
  have hchart_z : unitFacetParam d hd c.1 y_z = z := BoundaryPoint.ext (by
    rw [unitFacetParam_val_of_mem_unitBox d hd q
      ((mem_kuhnModelSimplex_carrier_iff d hd σ y_z).mp hyz_σ).1]
    exact insertCoord_removeCoord hd1 q.1 hzF.2)
  have hp_C : p ∈ C c := by
    by_contra hp_not
    exact hball hz (Set.mem_iUnion₂.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp_not⟩, y_z, hyz_σ, hchart_z⟩)
  obtain ⟨x_p, hxp_σ, hchart_p⟩ := hp_C
  have hbxp := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 x_p).mp hxp_σ).1
  have hbyz := ((mem_kuhnModelSimplex_carrier_iff d hd c.2 y_z).mp hyz_σ).1
  have hm_xp : (unitFacetParam d hd c.1 x_p).val ∈ (unitFacet d hd c.1).carrier :=
    (mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2).mpr (clampUnitBox_mem_unitBox (d - 1) x_p)
  have hm_yz : (unitFacetParam d hd c.1 y_z).val ∈ (unitFacet d hd c.1).carrier :=
    (mem_unitFacetCarrier_insertCoord hd1 c.1.1 c.1.2).mpr (clampUnitBox_mem_unitBox (d - 1) y_z)
  refine ⟨c, x_p, y_z, hxp_σ, hyz_σ, hchart_p, hchart_z, ?_⟩
  apply le_of_eq
  rw [norm_sub_rev,
    ← norm_insertCoord_sub hd1 c.1.1 (if c.1.2 then 1 else 0) x_p y_z,
    ← unitFacetParam_val_of_mem_unitBox d hd c.1 hbxp,
    ← unitFacetParam_val_of_mem_unitBox d hd c.1 hbyz,
    ← facet_segment_boundaryDist_eq_norm Q hd2 (unitFacet d hd c.1) hm_xp hm_yz,
    hchart_p, hchart_z]

/-- Underlying `IntrinsicDeltaComplex` of the Kuhn staircase triangulation of `unitHypercube d hd`.
-/
def kuhnIntrinsicDeltaComplex (d : ℕ) (hd : 3 ≤ d) :
    IntrinsicDeltaComplex (unitHypercube d hd) where
  three_le_dim := hd
  Cell := KuhnCell d
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell_nonempty := ⟨((⟨0, by omega⟩, false), 1)⟩
  simplex c := kuhnModelSimplex d hd c.2
  cellVertex := kuhnCellVertex d hd
  vertex_surjective := kuhn_vertex_surjective d hd
  chart c := unitFacetParam d hd c.1
  continuousOn_chart c := (lipschitzWith_unitFacetParam d hd c.1).continuous.continuousOn
  chart_vertex := kuhn_chart_vertex d hd
  isOpen_openCell := kuhn_isOpen_openCell d hd
  injOn_openCell := kuhn_injOn_openCell d hd
  openCell_pairwiseDisjoint := kuhn_openCell_pairwiseDisjoint d hd
  closedCell_cover := kuhn_closedCell_cover d hd
  skeleton_null := kuhn_skeleton_null d hd
  baryWeight_consistent := kuhn_baryWeight_consistent d hd
  chart_localIsometry_open := kuhn_chart_localIsometry_open d hd
  local_radial_subisometry := kuhn_local_radial_subisometry d hd

theorem kuhn_cellVertex_mem_facet (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d) (m : Fin d) :
    kuhnCellVertex d hd c m ∈ (unitFacet d hd c.1).vertices := by
  rw [ConvexPolytope.Facet.mem_vertices_iff]
  change (unitCorner (kuhnBitString d hd c m)) ∈ unitFacetCarrier d c.1.1 c.1.2
  refine ⟨(kuhnCellVertex d hd c m).2.1, ?_⟩
  rw [unitCorner_apply, (kuhnBitString_eval d hd c m).1]

theorem kuhn_cellFacet_unique (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d)
    (F' : (unitHypercube d hd).Facet)
    (hF' : ∀ m : Fin d, kuhnCellVertex d hd c m ∈ F'.vertices) :
    F' = unitFacet d hd c.1 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨q, rfl⟩ := (unitFacetEquiv d hd).surjective F'
  change unitFacet d hd q = unitFacet d hd c.1
  congr 1
  by_cases hq1 : q.1 = c.1.1
  · have h0 := (ConvexPolytope.Facet.mem_vertices_iff _ _).mp (hF' ⟨0, hd1⟩)
    have hval : (unitCorner (kuhnBitString d hd c ⟨0, hd1⟩)) q.1 =
        if q.2 then (1 : ℝ) else 0 := h0.2
    rw [unitCorner_apply, hq1, (kuhnBitString_eval d hd c ⟨0, hd1⟩).1] at hval
    refine Prod.ext hq1 ?_
    cases hqb : q.2 <;> cases hcb : c.1.2 <;> simp_all
  · set e := finSubAddEquiv hd1
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hq1)
    have hq_eq : q.1 = e.symm ((e c.1.1).succAbove r) := by rw [hr, e.symm_apply_apply]
    have h0 := (ConvexPolytope.Facet.mem_vertices_iff _ _).mp (hF' ⟨0, hd1⟩)
    have hd_last := (ConvexPolytope.Facet.mem_vertices_iff _ _).mp (hF' ⟨d - 1, by omega⟩)
    have hv0 : (unitCorner (kuhnBitString d hd c ⟨0, hd1⟩)) q.1 =
        if q.2 then (1 : ℝ) else 0 := h0.2
    have hvd : (unitCorner (kuhnBitString d hd c ⟨d - 1, by omega⟩)) q.1 =
        if q.2 then (1 : ℝ) else 0 := hd_last.2
    rw [hq_eq, unitCorner_apply, (kuhnBitString_eval d hd c _).2.1 r] at hv0 hvd
    have hlt_last : (c.2.symm r).val < d - 1 := (c.2.symm r).isLt
    simp [hlt_last] at hv0 hvd
    cases hqb : q.2
    · rw [hqb] at hvd; norm_num at hvd
    · rw [hqb] at hv0; norm_num at hv0

theorem kuhn_edge_covered (d : ℕ) (hd : 3 ≤ d) {u v : (unitHypercube d hd).Vertex}
    (hadj : (unitHypercube d hd).oneSkeleton.Adj u v) :
    ∃ (c : KuhnCell d) (m₁ m₂ : Fin d),
      m₁ ≠ m₂ ∧ kuhnCellVertex d hd c m₁ = u ∧ kuhnCellVertex d hd c m₂ = v := by
  have hd1 : 1 ≤ d := by omega
  let τ₁ := (unitVertexEquiv d hd).symm u
  let τ₂ := (unitVertexEquiv d hd).symm v
  have hu : u = unitVertexEquiv d hd τ₁ := ((unitVertexEquiv d hd).apply_symm_apply u).symm
  have hv : v = unitVertexEquiv d hd τ₂ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
  rw [hu, hv, unitHypercube_adj_iff_card_diff_eq_one] at hadj
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hadj
  let i₀ : Fin d := if j₀ = ⟨0, hd1⟩ then ⟨1, by omega⟩ else ⟨0, hd1⟩
  have hi₀_ne : j₀ ≠ i₀ := by
    dsimp only [i₀]
    split_ifs with h0
    · rw [h0]; exact fun h ↦ by have hv_eq := congrArg Fin.val h; norm_num at hv_eq
    · exact h0
  have hsame : ∀ j : Fin d, j ≠ j₀ → τ₁ j = τ₂ j := by
    intro j hj
    by_contra hne_b
    have hm : j ∈ boolDiffFinset τ₁ τ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_b⟩
    rw [hj₀] at hm
    exact hj (Finset.mem_singleton.mp hm)
  have hdiff_j₀ : τ₁ j₀ ≠ τ₂ j₀ := by
    have hm : j₀ ∈ boolDiffFinset τ₁ τ₂ := hj₀ ▸ Finset.mem_singleton_self j₀
    exact (Finset.mem_filter.mp hm).2
  let e := finSubAddEquiv hd1
  obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq (e.injective.ne hi₀_ne)
  have hj₀_eq : j₀ = e.symm ((e i₀).succAbove r₀) := by rw [hr₀, e.symm_apply_apply]
  let score : Fin (d - 1) → ℕ := fun r ↦
    if r = r₀ then 1 else if τ₁ (e.symm ((e i₀).succAbove r)) then 2 else 0
  let σ : Equiv.Perm (Fin (d - 1)) := Tuple.sortDesc score
  have hanti : Antitone (score ∘ σ) := Tuple.antitone_sortDesc score
  let s₀ : Fin (d - 1) := σ.symm r₀
  have hsc_s₀ : score (σ s₀) = 1 := by simp [score, s₀]
  have hscore_iff : ∀ s : Fin (d - 1),
      (s < s₀ → τ₁ (e.symm ((e i₀).succAbove (σ s))) = true) ∧
      (s₀ < s → τ₁ (e.symm ((e i₀).succAbove (σ s))) = false) := by
    intro s
    constructor
    · intro hlt
      have hs_ne' : σ s ≠ r₀ := fun h ↦ hlt.ne (by dsimp [s₀]; rw [← h, σ.symm_apply_apply])
      have hge := hanti hlt.le
      rw [Function.comp_apply, Function.comp_apply, hsc_s₀] at hge
      dsimp only [score] at hge
      rw [ite_eq_right hs_ne'] at hge
      by_contra hf
      simp [hf] at hge
    · intro hgt
      have hs_ne' : σ s ≠ r₀ := fun h ↦ hgt.ne' (by dsimp [s₀]; rw [← h, σ.symm_apply_apply])
      have hle := hanti hgt.le
      rw [Function.comp_apply, Function.comp_apply, hsc_s₀] at hle
      dsimp only [score] at hle
      rw [ite_eq_right hs_ne'] at hle
      cases htr : τ₁ (e.symm ((e i₀).succAbove (σ s)))
      · rfl
      · rw [htr] at hle; simp at hle
  let c : KuhnCell d := ((i₀, τ₁ i₀), σ)
  let m_lo : Fin d := ⟨s₀.val, by have := s₀.isLt; omega⟩
  let m_hi : Fin d := ⟨s₀.val + 1, by have := s₀.isLt; omega⟩
  have hm_ne : m_lo ≠ m_hi := fun h ↦ by
    have hv_eq : s₀.val = s₀.val + 1 := congrArg Fin.val h
    omega
  have hbit_lo : ∀ j : Fin d,
      kuhnBitString d hd c m_lo j = Function.update τ₁ j₀ false j := by
    intro j
    by_cases hji : j = i₀
    · rw [hji, (kuhnBitString_eval d hd c m_lo).1, Function.update_of_ne hi₀_ne.symm]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
      have hj_eq : j = e.symm ((e i₀).succAbove r) := by rw [hr, e.symm_apply_apply]
      rw [hj_eq, (kuhnBitString_eval d hd c m_lo).2.1 r]
      dsimp only [c]
      by_cases hr_eq : r = r₀
      · rw [hr_eq, ← hj₀_eq, Function.update_self]
        have hs_eq : σ.symm r₀ = s₀ := rfl
        simp [hs_eq, m_lo]
      · have hj_ne : e.symm ((e i₀).succAbove r) ≠ j₀ := by
          rw [hj₀_eq]; exact e.symm.injective.ne ((Fin.succAbove_right_injective).ne hr_eq)
        rw [Function.update_of_ne hj_ne]
        have hs_ne : σ.symm r ≠ s₀ := fun h ↦ hr_eq (by
          have h1 := congrArg σ h; simpa [s₀] using h1)
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · have ht := (hscore_iff (σ.symm r)).1 hlt
          rw [σ.apply_symm_apply] at ht
          have hlt' : (σ.symm r).val < m_lo.val := hlt
          rw [ht]; simp [hlt']
        · have hf := (hscore_iff (σ.symm r)).2 hgt
          rw [σ.apply_symm_apply] at hf
          have hnot : ¬ ((σ.symm r).val < m_lo.val) := not_lt_of_ge hgt.le
          rw [hf]; simp [hnot]
  have hbit_hi : ∀ j : Fin d,
      kuhnBitString d hd c m_hi j = Function.update τ₁ j₀ true j := by
    intro j
    by_cases hji : j = i₀
    · rw [hji, (kuhnBitString_eval d hd c m_hi).1, Function.update_of_ne hi₀_ne.symm]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
      have hj_eq : j = e.symm ((e i₀).succAbove r) := by rw [hr, e.symm_apply_apply]
      rw [hj_eq, (kuhnBitString_eval d hd c m_hi).2.1 r]
      dsimp only [c]
      by_cases hr_eq : r = r₀
      · rw [hr_eq, ← hj₀_eq, Function.update_self]
        have hs_eq : σ.symm r₀ = s₀ := rfl
        have hlt' : s₀.val < m_hi.val := by dsimp [m_hi]; omega
        simp [hs_eq, hlt']
      · have hj_ne : e.symm ((e i₀).succAbove r) ≠ j₀ := by
          rw [hj₀_eq]; exact e.symm.injective.ne ((Fin.succAbove_right_injective).ne hr_eq)
        rw [Function.update_of_ne hj_ne]
        have hs_ne : σ.symm r ≠ s₀ := fun h ↦ hr_eq (by
          have h1 := congrArg σ h; simpa [s₀] using h1)
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · have ht := (hscore_iff (σ.symm r)).1 hlt
          rw [σ.apply_symm_apply] at ht
          have hlt' : (σ.symm r).val < m_hi.val := by
            change (σ.symm r).val < s₀.val + 1
            have : (σ.symm r).val < s₀.val := hlt
            omega
          rw [ht]; simp [hlt']
        · have hf := (hscore_iff (σ.symm r)).2 hgt
          rw [σ.apply_symm_apply] at hf
          have hnot : ¬ ((σ.symm r).val < m_hi.val) := by
            change ¬ ((σ.symm r).val < s₀.val + 1)
            have : s₀.val < (σ.symm r).val := hgt
            omega
          rw [hf]; simp [hnot]
  cases h1_b : τ₁ j₀
  · have h2_b : τ₂ j₀ = true := by
      cases h2 : τ₂ j₀
      · exact absurd (h1_b.trans h2.symm) hdiff_j₀
      · rfl
    have hlo_eq : kuhnBitString d hd c m_lo = τ₁ := by
      ext j; rw [hbit_lo j]
      by_cases hj : j = j₀
      · rw [hj, Function.update_self, h1_b]
      · rw [Function.update_of_ne hj]
    have hhi_eq : kuhnBitString d hd c m_hi = τ₂ := by
      ext j; rw [hbit_hi j]
      by_cases hj : j = j₀
      · rw [hj, Function.update_self, h2_b]
      · rw [Function.update_of_ne hj, hsame j hj]
    exact ⟨c, m_lo, m_hi, hm_ne,
      by dsimp only [kuhnCellVertex]; rw [hlo_eq, ← hu],
      by dsimp only [kuhnCellVertex]; rw [hhi_eq, ← hv]⟩
  · have h2_b : τ₂ j₀ = false := by
      cases h2 : τ₂ j₀
      · rfl
      · exact absurd (h1_b.trans h2.symm) hdiff_j₀
    have hhi_eq : kuhnBitString d hd c m_hi = τ₁ := by
      ext j; rw [hbit_hi j]
      by_cases hj : j = j₀
      · rw [hj, Function.update_self, h1_b]
      · rw [Function.update_of_ne hj]
    have hlo_eq : kuhnBitString d hd c m_lo = τ₂ := by
      ext j; rw [hbit_lo j]
      by_cases hj : j = j₀
      · rw [hj, Function.update_self, h2_b]
      · rw [Function.update_of_ne hj, hsame j hj]
    exact ⟨c, m_hi, m_lo, hm_ne.symm,
      by dsimp only [kuhnCellVertex]; rw [hhi_eq, ← hu],
      by dsimp only [kuhnCellVertex]; rw [hlo_eq, ← hv]⟩

theorem kuhn_simplicial_card (d : ℕ) (hd : 3 ≤ d)
    (hSimp : IsSimplicialPolytope (unitHypercube d hd))
    (F : (unitHypercube d hd).Facet) :
    (Finset.univ.filter fun c : KuhnCell d ↦ unitFacet d hd c.1 = F).card = 1 := by
  exfalso
  have hd1 : 1 ≤ d := by omega
  let G := unitFacet d hd (⟨0, hd1⟩, false)
  let τ₀ : Fin d → Bool := fun _ ↦ false
  let τ₁ : Fin d → Bool := fun j ↦ decide (j.val ≠ 0)
  let u := unitVertexEquiv d hd τ₀
  let v := unitVertexEquiv d hd τ₁
  have huG : u ∈ G.vertices := (G.mem_vertices_iff u).mpr ⟨u.2.1, by simp [u, τ₀, unitCorner]⟩
  have hvG : v ∈ G.vertices := (G.mem_vertices_iff v).mpr ⟨v.2.1, by simp [v, τ₁, unitCorner]⟩
  have huv : u ≠ v := fun h ↦ by
    have hv1 := congrArg (· ⟨1, by omega⟩) ((unitVertexEquiv d hd).injective h)
    simp [τ₀, τ₁] at hv1
  have hadj := hSimp.adj_of_mem_facet huG hvG huv
  rw [unitHypercube_adj_iff_card_diff_eq_one] at hadj
  have hm1 : (⟨1, by omega⟩ : Fin d) ∈ boolDiffFinset τ₀ τ₁ := by simp [boolDiffFinset, τ₀, τ₁]
  have hm2 : (⟨2, by omega⟩ : Fin d) ∈ boolDiffFinset τ₀ τ₁ := by simp [boolDiffFinset, τ₀, τ₁]
  have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin d)) ⊆ boolDiffFinset τ₀ τ₁ := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · exact hm1
    · exact Finset.mem_singleton.mp hj2 ▸ hm2
  have hcard_ge : 2 ≤ (boolDiffFinset τ₀ τ₁).card := by
    have hc := Finset.card_le_card hsub
    have hne12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := fun h ↦ by
      have hv_eq := congrArg Fin.val h; norm_num at hv_eq
    rwa [Finset.card_pair hne12] at hc
  omega

/-- **Explicit Kuhn Pulling Triangulation (`kuhnPullingTriangulation d hd`)** of the unit hypercube
$Q_d = [0, 1]^d$ (`3 ≤ d`, `AlexandrovSpectralPolytopes-2026.tex` L809, L863–866). -/
def kuhnPullingTriangulation (d : ℕ) (hd : 3 ≤ d) :
    PullingTriangulation (unitHypercube d hd) where
  toIntrinsicDeltaComplex := kuhnIntrinsicDeltaComplex d hd
  cellFacet c := unitFacet d hd c.1
  cellVertex_mem_facet := kuhn_cellVertex_mem_facet d hd
  cellFacet_unique := kuhn_cellFacet_unique d hd
  closedCell_subset_facetSet c := by
    rintro _ ⟨y, _, rfl⟩
    exact (mem_unitFacetCarrier_insertCoord (by omega) c.1.1 c.1.2).mpr
      (clampUnitBox_mem_unitBox (d - 1) y)
  cellVertex_injective := kuhnCellVertex_injective d hd
  edge_covered := kuhn_edge_covered d hd
  simplicial_card_cell_per_facet := kuhn_simplicial_card d hd

/-! #### 3B. Hyperoctahedral Symmetries & Exact $\operatorname{Aut}(Q_d)$-Averaged Quantities -/

/-- Hyperoctahedral symmetry of $Q_d = [0, 1]^d$ applying coordinate permutation `π` followed by
reflections `x_j ↦ 1 - x_j` on coordinates where `flip j = true`. -/
def cubeSymmetry (d : ℕ) (hd : 3 ≤ d) (π : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    PolytopeSymmetry (unitHypercube d hd) := by
  let signLin : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ if flip j then -x (π.symm j) else x (π.symm j)
      invFun := fun y ↦ WithLp.toLp 2 fun k ↦ if flip (π k) then -y (π k) else y (π k)
      map_add' := fun x₁ x₂ ↦ by ext j; dsimp; split_ifs <;> ring
      map_smul' := fun r x ↦ by ext j; dsimp; split_ifs <;> ring
      left_inv := fun x ↦ by ext k; dsimp; split_ifs <;> simp
      right_inv := fun y ↦ by ext j; dsimp; split_ifs with h1 h2 <;> simp_all
      norm_map' := fun x ↦ by
        have hsq : ‖(WithLp.toLp 2 fun j ↦ if flip j then -x (π.symm j) else x (π.symm j))‖ ^ 2 =
            ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Equiv.sum_comp π.symm (fun k ↦ ‖x k‖ ^ 2)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ‖if flip j then -x (π.symm j) else x (π.symm j)‖ ^ 2 = ‖x (π.symm j)‖ ^ 2
          cases flip j <;> simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let shift : Euc d := WithLp.toLp 2 fun j ↦ if flip j then (1 : ℝ) else 0
  let iso : Euc d ≃ᵃⁱ[ℝ] Euc d :=
    signLin.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ shift)
  refine ⟨iso, ?_⟩
  ext y
  change (∃ x ∈ unitBox d, iso x = y) ↔ y ∈ unitBox d
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    change (if flip j then -x (π.symm j) else x (π.symm j)) + (if flip j then 1 else 0) ∈
      Set.Icc 0 1
    have hxj := hx (π.symm j)
    cases flip j <;> simp <;> exact ⟨by linarith [hxj.1, hxj.2], by linarith [hxj.1, hxj.2]⟩
  · intro hy
    refine ⟨iso.symm y, fun k ↦ ?_, iso.apply_symm_apply y⟩
    have hy_eq := congrArg (· (π k)) (iso.apply_symm_apply y)
    change (if flip (π k) then -(iso.symm y) (π.symm (π k)) else (iso.symm y) (π.symm (π k))) +
      (if flip (π k) then 1 else 0) = y (π k) at hy_eq
    rw [π.symm_apply_apply] at hy_eq
    have hyk := hy (π k)
    cases hfl : flip (π k) <;> simp [hfl] at hy_eq <;>
      exact ⟨by linarith [hyk.1, hyk.2], by linarith [hyk.1, hyk.2]⟩

/-- `unitHypercube d hd` is vertex-transitive under `PolytopeSymmetry`. -/
theorem isVertexTransitive_unitHypercube (d : ℕ) (hd : 3 ≤ d) :
    IsVertexTransitivePolytope (unitHypercube d hd) := by
  intro u v
  let τ₁ := (unitVertexEquiv d hd).symm u
  let τ₂ := (unitVertexEquiv d hd).symm v
  have hu : u = unitVertexEquiv d hd τ₁ := ((unitVertexEquiv d hd).apply_symm_apply u).symm
  have hv : v = unitVertexEquiv d hd τ₂ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
  refine ⟨cubeSymmetry d hd 1 (fun j ↦ bne (τ₂ j) (τ₁ j)), ?_⟩
  rw [hu, hv]
  apply Subtype.ext
  ext j
  change (if bne (τ₂ j) (τ₁ j) then -(unitCorner τ₁) j else (unitCorner τ₁) j) +
    (if bne (τ₂ j) (τ₁ j) then 1 else 0) = unitCorner τ₂ j
  rw [unitCorner_apply, unitCorner_apply]
  cases τ₁ j <;> cases τ₂ j <;> norm_num

/-- `PolytopeSymmetry (unitHypercube d hd)` acts transitively on all directed edges of
`(unitHypercube d hd).oneSkeleton`. -/
private theorem isDirectedEdgeTransitive_unitHypercube (d : ℕ) (hd : 3 ≤ d)
    {u₁ v₁ u₂ v₂ : (unitHypercube d hd).Vertex}
    (h₁ : (unitHypercube d hd).oneSkeleton.Adj u₁ v₁)
    (h₂ : (unitHypercube d hd).oneSkeleton.Adj u₂ v₂) :
    ∃ g : PolytopeSymmetry (unitHypercube d hd),
      g.toPerm u₁ = u₂ ∧ g.toPerm v₁ = v₂ := by
  let τ₁ := (unitVertexEquiv d hd).symm u₁
  let σ₁ := (unitVertexEquiv d hd).symm v₁
  let τ₂ := (unitVertexEquiv d hd).symm u₂
  let σ₂ := (unitVertexEquiv d hd).symm v₂
  have hu₁ : u₁ = unitVertexEquiv d hd τ₁ := ((unitVertexEquiv d hd).apply_symm_apply u₁).symm
  have hv₁ : v₁ = unitVertexEquiv d hd σ₁ := ((unitVertexEquiv d hd).apply_symm_apply v₁).symm
  have hu₂ : u₂ = unitVertexEquiv d hd τ₂ := ((unitVertexEquiv d hd).apply_symm_apply u₂).symm
  have hv₂ : v₂ = unitVertexEquiv d hd σ₂ := ((unitVertexEquiv d hd).apply_symm_apply v₂).symm
  rw [hu₁, hv₁, unitHypercube_adj_iff_card_diff_eq_one] at h₁
  rw [hu₂, hv₂, unitHypercube_adj_iff_card_diff_eq_one] at h₂
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp h₂
  have hσ₁_eq : σ₁ = Function.update τ₁ i₁ (!τ₁ i₁) := by
    ext j
    by_cases hj : j = i₁
    · rw [hj]
      have hm : i₁ ∈ boolDiffFinset τ₁ σ₁ := hi₁ ▸ Finset.mem_singleton_self i₁
      have hne_b : τ₁ i₁ ≠ σ₁ i₁ := (Finset.mem_filter.mp hm).2
      rw [Function.update_self]
      cases hb1 : τ₁ i₁ <;> cases hb2 : σ₁ i₁ <;> simp_all
    · rw [Function.update_of_ne hj]
      by_contra hne_b
      have hm : j ∈ boolDiffFinset τ₁ σ₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne_b⟩
      rw [hi₁] at hm
      exact hj (Finset.mem_singleton.mp hm)
  have hσ₂_eq : σ₂ = Function.update τ₂ i₂ (!τ₂ i₂) := by
    ext j
    by_cases hj : j = i₂
    · rw [hj]
      have hm : i₂ ∈ boolDiffFinset τ₂ σ₂ := hi₂ ▸ Finset.mem_singleton_self i₂
      have hne_b : τ₂ i₂ ≠ σ₂ i₂ := (Finset.mem_filter.mp hm).2
      rw [Function.update_self]
      cases hb1 : τ₂ i₂ <;> cases hb2 : σ₂ i₂ <;> simp_all
    · rw [Function.update_of_ne hj]
      by_contra hne_b
      have hm : j ∈ boolDiffFinset τ₂ σ₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne_b⟩
      rw [hi₂] at hm
      exact hj (Finset.mem_singleton.mp hm)
  let π : Equiv.Perm (Fin d) := Equiv.swap i₁ i₂
  let flip : Fin d → Bool := fun j ↦ bne (τ₂ j) (τ₁ (π.symm j))
  have hact : ∀ τ : Fin d → Bool,
      (cubeSymmetry d hd π flip).toPerm (unitVertexEquiv d hd τ) =
        unitVertexEquiv d hd (fun j ↦ bne (flip j) (τ (π.symm j))) := fun τ ↦ by
    apply Subtype.ext
    ext j
    change (if flip j then -(unitCorner τ) (π.symm j) else (unitCorner τ) (π.symm j)) +
      (if flip j then 1 else 0) = unitCorner (fun k ↦ bne (flip k) (τ (π.symm k))) j
    rw [unitCorner_apply, unitCorner_apply]
    cases flip j <;> cases τ (π.symm j) <;> norm_num
  refine ⟨cubeSymmetry d hd π flip, ?_, ?_⟩
  · rw [hu₁, hu₂, hact]
    congr 1
    ext j
    dsimp only [flip]
    cases τ₂ j <;> cases τ₁ (π.symm j) <;> rfl
  · rw [hv₁, hv₂, hσ₁_eq, hσ₂_eq, hact]
    congr 1
    ext j
    by_cases hj : j = i₂
    · rw [hj]
      have hsymm : π.symm i₂ = i₁ := by simp [π]
      dsimp only [flip]
      rw [hsymm, Function.update_self, Function.update_self]
      cases τ₂ i₂ <;> cases τ₁ i₁ <;> rfl
    · have hsymm_ne : π.symm j ≠ i₁ := fun h ↦ hj (by
        have h1 := congrArg π h; simpa [π] using h1)
      dsimp only [flip]
      rw [Function.update_of_ne hsymm_ne, Function.update_of_ne hj]
      cases τ₂ j <;> cases τ₁ (π.symm j) <;> rfl

/-- Exact $\operatorname{Aut}(Q_d)$-averaged barycentric weight $\bar{m}_{\mathrm{bar}}(\{v\}) =
2^{-d}$. -/
theorem orbitAvgBaryWeight_kuhn (d : ℕ) (hd : 3 ≤ d) (v : (unitHypercube d hd).Vertex) :
    orbitAvgBaryWeight (unitHypercube d hd) (kuhnPullingTriangulation d hd) v =
      ((2 : ℝ) ^ d)⁻¹ := by
  have hvt := (rem_orbit_averaging_pulling (unitHypercube d hd)
    (kuhnPullingTriangulation d hd)).2.2.2.2.1 (isVertexTransitive_unitHypercube d hd) v
  rw [hvt, ← Fintype.card_congr (unitVertexEquiv d hd), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  push_cast
  rfl

private theorem facetGraph_dist_kuhnCellVertex (d : ℕ) (hd : 3 ≤ d) (c : KuhnCell d)
    {m₁ m₂ : Fin d} (hlt : m₁ < m₂) :
    (cellPairShortestWalk (unitHypercube d hd) (kuhnPullingTriangulation d hd) c m₁ m₂).length =
      m₂.val - m₁.val := by
  set Q := unitHypercube d hd
  set T := kuhnPullingTriangulation d hd
  set F := unitFacet d hd c.1
  let vF : Fin d → F.vertices := fun m ↦ ⟨T.cellVertex c m, T.cellVertex_mem_facet c m⟩
  change (liftedFacetWalk Q F (vF m₁) (vF m₂)).length = m₂.val - m₁.val
  rw [liftedFacetWalk_length]
  apply le_antisymm
  · -- Construct explicit staircase path of length `m₂.val - m₁.val` in `facetGraph Q F`:
    have hadj_succ : ∀ (k : ℕ) (hk : k + 1 < d),
        (facetGraph Q F).Adj (vF ⟨k, by omega⟩) (vF ⟨k + 1, hk⟩) := by
      intro k hk
      change Q.oneSkeleton.Adj (kuhnCellVertex d hd c ⟨k, by omega⟩)
        (kuhnCellVertex d hd c ⟨k + 1, hk⟩)
      dsimp only [kuhnCellVertex]
      rw [unitHypercube_adj_iff_card_diff_eq_one]
      let e := finSubAddEquiv (by omega : 1 ≤ d)
      let r₀ : Fin (d - 1) := c.2 ⟨k, by omega⟩
      let j₀ : Fin d := e.symm ((e c.1.1).succAbove r₀)
      have hdiff_eq :
          boolDiffFinset (kuhnBitString d hd c ⟨k, by omega⟩)
            (kuhnBitString d hd c ⟨k + 1, hk⟩) = {j₀} := by
        ext j
        simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        by_cases hji : j = c.1.1
        · rw [hji]
          have hne_j₀ : c.1.1 ≠ j₀ := by
            dsimp only [j₀]
            intro h
            have he := congrArg e h
            rw [e.apply_symm_apply] at he
            exact Fin.succAbove_ne (e c.1.1) r₀ he.symm
          rw [(kuhnBitString_eval d hd c ⟨k, by omega⟩).1,
            (kuhnBitString_eval d hd c ⟨k + 1, hk⟩).1]
          simp [hne_j₀]
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (e.injective.ne hji)
          have hj_eq : j = e.symm ((e c.1.1).succAbove r) := by rw [hr, e.symm_apply_apply]
          rw [hj_eq, (kuhnBitString_eval d hd c ⟨k, by omega⟩).2.1 r,
            (kuhnBitString_eval d hd c ⟨k + 1, hk⟩).2.1 r]
          by_cases hrr : r = r₀
          · rw [hrr]
            have hsym : c.2.symm r₀ = ⟨k, by omega⟩ := c.2.symm_apply_apply _
            rw [hsym]
            simp [j₀]
          · have hj_ne : e.symm ((e c.1.1).succAbove r) ≠ j₀ := by
              dsimp only [j₀]
              exact e.symm.injective.ne ((Fin.succAbove_right_injective).ne hrr)
            have hs_ne : (c.2.symm r).val ≠ k := fun hv ↦ hrr (by
              have hfin : c.2.symm r = ⟨k, by omega⟩ := Fin.ext hv
              have := congrArg c.2 hfin
              simpa [r₀] using this)
            have hiff : ((c.2.symm r).val < k) ↔ ((c.2.symm r).val < k + 1) := by omega
            simp [hj_ne, hiff]
      rw [hdiff_eq, Finset.card_singleton]
    have hwalk_ex : ∀ (n : ℕ) (a : ℕ) (ha : a + n < d),
        ∃ w : (facetGraph Q F).Walk (vF ⟨a, by omega⟩) (vF ⟨a + n, ha⟩), w.length = n := by
      intro n
      induction n with
      | zero => intro a ha; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ n ih =>
        intro a ha
        obtain ⟨w₀, hw₀⟩ := ih a (by omega)
        refine ⟨w₀.append (SimpleGraph.Walk.cons (hadj_succ (a + n) (by omega))
          (SimpleGraph.Walk.nil.copy rfl (congrArg vF (Fin.ext (by dsimp; omega))))), ?_⟩
        simp [hw₀]
    have hsub : m₁.val + (m₂.val - m₁.val) = m₂.val := Nat.add_sub_of_le hlt.le
    obtain ⟨w_st, hw_st⟩ := hwalk_ex (m₂.val - m₁.val) m₁.val (by omega)
    have hle_st :
        (facetGraph Q F).dist (vF ⟨m₁.val, by omega⟩)
          (vF ⟨m₁.val + (m₂.val - m₁.val), by omega⟩) ≤ m₂.val - m₁.val :=
      ((facetGraph Q F).dist_le w_st).trans_eq hw_st
    have hm₁_eq : (⟨m₁.val, by omega⟩ : Fin d) = m₁ := Fin.ext rfl
    have hm₂_eq : (⟨m₁.val + (m₂.val - m₁.val), by omega⟩ : Fin d) = m₂ := Fin.ext hsub
    rwa [hm₁_eq, hm₂_eq] at hle_st
  · -- Lower bound via ambient Hamming distance in `Q.oneSkeleton`:
    obtain ⟨w, hw_len⟩ :=
      (facetGraph_connected Q F (vF m₁) (vF m₂)).exists_walk_length_eq_dist
    have hdist_Q :
        Q.oneSkeleton.dist (vF m₁).1 (vF m₂).1 ≤ (facetGraph Q F).dist (vF m₁) (vF m₂) := by
      rw [← hw_len, ← SimpleGraph.Walk.length_map (facetGraphEmbedding Q F).toHom w]
      exact Q.oneSkeleton.dist_le (w.map (facetGraphEmbedding Q F).toHom)
    refine le_trans ?_ hdist_Q
    change m₂.val - m₁.val ≤
      Q.oneSkeleton.dist (unitVertexEquiv d hd (kuhnBitString d hd c m₁))
        (unitVertexEquiv d hd (kuhnBitString d hd c m₂))
    rw [unitHypercube_dist_eq_card_diff]
    let e := finSubAddEquiv (by omega : 1 ≤ d)
    let emb : ℕ → Fin d := fun s ↦
      if hs : s < d - 1 then e.symm ((e c.1.1).succAbove (c.2 ⟨s, hs⟩)) else c.1.1
    have hinj : Set.InjOn emb (Finset.Ico m₁.val m₂.val : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hlt₁ : s₁ < d - 1 := by have := (Finset.mem_Ico.mp hs₁).2; have := m₂.isLt; omega
      have hlt₂ : s₂ < d - 1 := by have := (Finset.mem_Ico.mp hs₂).2; have := m₂.isLt; omega
      dsimp only [emb] at heq
      rw [dite_eq_left hlt₁, dite_eq_left hlt₂] at heq
      have hsucc := Fin.succAbove_right_injective (e.symm.injective heq)
      exact congrArg Fin.val (c.2.injective hsucc)
    have hsub_diff : (Finset.Ico m₁.val m₂.val).image emb ⊆
        boolDiffFinset (kuhnBitString d hd c m₁) (kuhnBitString d hd c m₂) := by
      rintro _ himg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs
      have hs_lt : s < d - 1 := by have := m₂.isLt; omega
      dsimp only [emb]
      rw [dite_eq_left hs_lt, boolDiffFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(kuhnBitString_eval d hd c m₁).2.1 (c.2 ⟨s, hs_lt⟩),
        (kuhnBitString_eval d hd c m₂).2.1 (c.2 ⟨s, hs_lt⟩), c.2.symm_apply_apply]
      have hnot1 : ¬ (s < m₁.val) := not_lt_of_ge hs_lo
      simp only [hnot1, hs_hi, decide_false, decide_true]
      exact Bool.false_ne_true
    have hc := Finset.card_le_card hsub_diff
    rwa [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hc

/-- Exact $\operatorname{Aut}(Q_d)$-averaged edge conductance
$\bar{c}_{uv} = \frac{(d - 1)(d^2 - 1)}{3 \cdot 2^d}$ on every edge $\{u, v\} \in E(Q_d)$
(and $0$ on non-edges). -/
theorem orbitAvgConductance_kuhn (d : ℕ) (hd : 3 ≤ d) (u v : (unitHypercube d hd).Vertex) :
    orbitAvgConductance (unitHypercube d hd) (kuhnPullingTriangulation d hd) u v =
      if (unitHypercube d hd).oneSkeleton.Adj u v
      then ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d)
      else 0 := by
  let Q := unitHypercube d hd
  let T := kuhnPullingTriangulation d hd
  by_cases hadj : (unitHypercube d hd).oneSkeleton.Adj u v
  · rw [ite_eq_left hadj]
    have hinv_c := (rem_orbit_averaging_pulling Q T).2.1
    -- All directed edges share the same `orbitAvgConductance`:
    have hconst_edge : ∀ a b : Q.Vertex, Q.oneSkeleton.Adj a b →
        orbitAvgConductance Q T a b = orbitAvgConductance Q T u v := by
      intro a b hab
      obtain ⟨g, hgu, hgv⟩ := isDirectedEdgeTransitive_unitHypercube d hd hadj hab
      rw [← hgu, ← hgv, hinv_c g u v]
    -- Sum `orbitAvgConductance` over all `2^d * d` directed edges:
    have hsum_avg_const :
        (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, orbitAvgConductance Q T a b) =
          (2 : ℝ) ^ d * (d : ℝ) * orbitAvgConductance Q T u v := by
      have hinner : ∀ a : Q.Vertex,
          (∑ b ∈ Q.oneSkeleton.neighborFinset a, orbitAvgConductance Q T a b) =
            (d : ℝ) * orbitAvgConductance Q T u v := by
        intro a
        have h1 : ∀ b ∈ Q.oneSkeleton.neighborFinset a,
            orbitAvgConductance Q T a b = orbitAvgConductance Q T u v :=
          fun b hb ↦ hconst_edge a b ((Q.oneSkeleton.mem_neighborFinset a b).mp hb)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Q.oneSkeleton.card_neighborFinset_eq_degree,
          unitHypercube_degree d hd a, nsmul_eq_mul]
      simp_rw [hinner]
      dsimp only [Q]
      rw [Finset.sum_const, Finset.card_univ,
        ← Fintype.card_congr (unitVertexEquiv d hd), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    -- Total directed conductance is preserved by orbit averaging:
    have hsum_avg_eq_routed :
        (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, orbitAvgConductance Q T a b) =
          ∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b := by
      have hcard_G_pos : 0 < (Fintype.card (PolytopeSymmetry Q) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      unfold orbitAvgConductance pushedConductance
      simp_rw [← Finset.mul_sum]
      conv_lhs =>
        arg 2
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      have hg_sum : ∀ g : PolytopeSymmetry Q,
          (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
            routedConductance Q T (g.toPerm.symm a) (g.toPerm.symm b)) =
          ∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b := by
        intro g
        have h1 : ∀ a : Q.Vertex,
            (∑ b ∈ Q.oneSkeleton.neighborFinset a,
              routedConductance Q T (g.toPerm.symm a) (g.toPerm.symm b)) =
            ∑ b : Q.Vertex,
              if Q.oneSkeleton.Adj (g.toPerm.symm a) (g.toPerm.symm b)
              then routedConductance Q T (g.toPerm.symm a) (g.toPerm.symm b) else 0 := by
          intro a
          rw [← Finset.sum_subset (Finset.subset_univ (Q.oneSkeleton.neighborFinset a))]
          · refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hab : Q.oneSkeleton.Adj a b := (Q.oneSkeleton.mem_neighborFinset a b).mp hb
            have hab' : Q.oneSkeleton.Adj (g.toPerm.symm a) (g.toPerm.symm b) := by
              simpa [PolytopeSymmetry.toPerm_inv] using
                (PolytopeSymmetry.toPerm_adj_iff (g := g⁻¹) a b).mpr hab
            simp [hab']
          · intro b _ hbn
            have hnot : ¬ Q.oneSkeleton.Adj (g.toPerm.symm a) (g.toPerm.symm b) := fun hab' ↦
              hbn ((Q.oneSkeleton.mem_neighborFinset a b).mpr (by
                have h := (PolytopeSymmetry.toPerm_adj_iff (g := g) (g.toPerm.symm a)
                  (g.toPerm.symm b)).mpr hab'
                simpa using h))
            simp [hnot]
        have h2 : ∀ a : Q.Vertex,
            (∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b) =
            ∑ b : Q.Vertex,
              if Q.oneSkeleton.Adj a b then routedConductance Q T a b else 0 := by
          intro a
          rw [← Finset.sum_subset (Finset.subset_univ (Q.oneSkeleton.neighborFinset a))]
          · refine Finset.sum_congr rfl fun b hb ↦ ?_
            simp [(Q.oneSkeleton.mem_neighborFinset a b).mp hb]
          · intro b _ hbn
            have hnot : ¬ Q.oneSkeleton.Adj a b := fun h ↦
              hbn ((Q.oneSkeleton.mem_neighborFinset a b).mpr h)
            simp [hnot]
        simp_rw [h1, h2]
        refine Equiv.sum_comp g.toPerm.symm (fun a ↦ ∑ b : Q.Vertex,
          if Q.oneSkeleton.Adj a (g.toPerm.symm b)
          then routedConductance Q T a (g.toPerm.symm b) else 0) |>.trans ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact Equiv.sum_comp g.toPerm.symm
          (fun b ↦ if Q.oneSkeleton.Adj a b then routedConductance Q T a b else 0)
      simp_rw [hg_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hcard_G_pos.ne']
    -- Compute `∑_{a, b} routedConductance Q T a b` explicitly across all Kuhn cells:
    have hpair_sum_sq : ∀ n : ℕ,
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ((p.2.val - p.1.val : ℕ) : ℝ) ^ 2) =
        (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit :
            (∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2),
              ((p.2.val - p.1.val : ℕ) : ℝ) ^ 2) =
            (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
              ((p.2.val - p.1.val : ℕ) : ℝ) ^ 2) +
            ∑ i : Fin n, ((n - i.val : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
          -- Sum over `p.2` first via `Finset.sum_comm`:
          rw [Finset.sum_comm (f := fun a b : Fin (n + 1) ↦
              if a < b then ((b.val - a.val : ℕ) : ℝ) ^ 2 else 0),
            Fin.sum_univ_castSucc,
            Finset.sum_comm (f := fun a b : Fin n ↦
              if a < b then ((b.val - a.val : ℕ) : ℝ) ^ 2 else 0)]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Fin.sum_univ_castSucc]
            have hnot_last : ¬ (Fin.last n < j.castSucc) :=
              not_lt_of_ge (Fin.le_last j.castSucc)
            simp only [hnot_last, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
          · rw [Fin.sum_univ_castSucc]
            have hnot_self : ¬ (Fin.last n < Fin.last n) := lt_irrefl _
            simp only [hnot_self, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
            simp only [hlt, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
        have hlin_sum : ∀ m : ℕ,
            (∑ i : Fin m, ((m - i.val : ℕ) : ℝ) ^ 2) =
              (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
            rw [ihm]
            push_cast
            ring
        rw [hsplit, ih, hlin_sum n]
        push_cast
        ring
    have hrouted_total :
        (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b) =
          (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by
      have hexp : ∀ a : Q.Vertex, ∀ b ∈ Q.oneSkeleton.neighborFinset a,
          routedConductance Q T a b =
            ∑ c : KuhnCell d,
              (simplexVolume (kuhnModelSimplex d hd c.2) /
                ((d : ℝ) * (boundaryArea Q).toReal)) *
              (∑ w : Fin d, (simplexAltitude (kuhnModelSimplex d hd c.2) w)⁻¹ ^ 2) *
              ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if s(a, b) ∈ (cellPairShortestWalk Q T c p.1 p.2).edges
                then ((cellPairShortestWalk Q T c p.1 p.2).length : ℝ) else 0 := by
        intro a b hb
        have hab : Q.oneSkeleton.Adj a b := (Q.oneSkeleton.mem_neighborFinset a b).mp hb
        unfold routedConductance
        rw [ite_eq_left hab]
        rfl
      have hswap1 :
          (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b) =
          ∑ c : KuhnCell d,
            (simplexVolume (kuhnModelSimplex d hd c.2) /
              ((d : ℝ) * (boundaryArea Q).toReal)) *
            (∑ w : Fin d, (simplexAltitude (kuhnModelSimplex d hd c.2) w)⁻¹ ^ 2) *
            ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              ∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
                if s(a, b) ∈ (cellPairShortestWalk Q T c p.1 p.2).edges
                then ((cellPairShortestWalk Q T c p.1 p.2).length : ℝ) else 0 := by
        have hcongr : ∀ a : Q.Vertex,
            (∑ b ∈ Q.oneSkeleton.neighborFinset a, routedConductance Q T a b) =
            ∑ c : KuhnCell d, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
              (simplexVolume (kuhnModelSimplex d hd c.2) /
                ((d : ℝ) * (boundaryArea Q).toReal)) *
              (∑ w : Fin d, (simplexAltitude (kuhnModelSimplex d hd c.2) w)⁻¹ ^ 2) *
              ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if s(a, b) ∈ (cellPairShortestWalk Q T c p.1 p.2).edges
                then ((cellPairShortestWalk Q T c p.1 p.2).length : ℝ) else 0 := fun a ↦ by
          rw [Finset.sum_congr rfl (hexp a), Finset.sum_comm]
        simp_rw [hcongr]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        conv_lhs =>
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
      rw [hswap1]
      have hcell_val : ∀ c : KuhnCell d,
          (simplexVolume (kuhnModelSimplex d hd c.2) /
            ((d : ℝ) * (boundaryArea Q).toReal)) *
          (∑ w : Fin d, (simplexAltitude (kuhnModelSimplex d hd c.2) w)⁻¹ ^ 2) *
          (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            ∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
              if s(a, b) ∈ (cellPairShortestWalk Q T c p.1 p.2).edges
              then ((cellPairShortestWalk Q T c p.1 p.2).length : ℝ) else 0) =
          (((d - 1).factorial : ℝ))⁻¹ * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 6 := by
        intro c
        have hp_eval : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
              if s(a, b) ∈ (cellPairShortestWalk Q T c p.1 p.2).edges
              then ((cellPairShortestWalk Q T c p.1 p.2).length : ℝ) else 0) =
            2 * ((p.2.val - p.1.val : ℕ) : ℝ) ^ 2 := by
          intro p hp
          set γ := cellPairShortestWalk Q T c p.1 p.2
          have hnodup : γ.edges.Nodup :=
            liftedFacetWalk_edges_nodup Q (T.cellFacet c) _ _
          have hmem_ind : ∀ a b : Q.Vertex,
              (if s(a, b) ∈ γ.edges then (γ.length : ℝ) else 0) =
                ∑ e ∈ γ.edges.toFinset, if s(a, b) = e then (γ.length : ℝ) else 0 := by
            intro a b
            by_cases hm : s(a, b) ∈ γ.edges
            · have hm_fin : s(a, b) ∈ γ.edges.toFinset := List.mem_toFinset.mpr hm
              simp only [hm, ↓reduceIte]
              rw [← Finset.add_sum_erase _ _ hm_fin]
              simp only [↓reduceIte]
              have h0 : ∑ e ∈ γ.edges.toFinset.erase s(a, b),
                  (if s(a, b) = e then (γ.length : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun e he ↦ ?_
                have hne_e : s(a, b) ≠ e := (Finset.mem_erase.mp he).1.symm
                simp [hne_e]
              rw [h0, add_zero]
            · have h0 : ∑ e ∈ γ.edges.toFinset,
                  (if s(a, b) = e then (γ.length : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun e he ↦ ?_
                have hne_e : s(a, b) ≠ e := fun h ↦ hm (h ▸ List.mem_toFinset.mp he)
                simp [hne_e]
              simp [hm, h0]
          simp_rw [hmem_ind]
          conv_lhs =>
            rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
          rw [Finset.sum_comm]
          have hedge_two : ∀ e ∈ γ.edges.toFinset,
              (∑ a : Q.Vertex, ∑ b ∈ Q.oneSkeleton.neighborFinset a,
                if s(a, b) = e then (γ.length : ℝ) else 0) = 2 * (γ.length : ℝ) := by
            intro e he
            have he_set : e ∈ Q.oneSkeleton.edgeSet :=
              γ.edges_subset_edgeSet (List.mem_toFinset.mp he)
            have hhalf := sum_directed_edges_sym2_indicator Q e he_set (fun _ ↦ (γ.length : ℝ))
            linarith
          rw [Finset.sum_congr rfl hedge_two, Finset.sum_const,
            List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_edges, nsmul_eq_mul]
          have hlen_eq : γ.length = p.2.val - p.1.val :=
            facetGraph_dist_kuhnCellVertex d hd c (Finset.mem_filter.mp hp).2
          rw [hlen_eq]
          ring
        rw [Finset.sum_congr rfl hp_eval, ← Finset.mul_sum, hpair_sum_sq d,
          simplexVolume_kuhnModelSimplex d hd c.2,
          sum_inv_simplexAltitude_sq_kuhnModelSimplex d hd c.2,
          (unitHypercube_boundaryArea d hd).2]
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hd_ne, hfac_ne]
        ring
      simp_rw [hcell_val]
      rw [Finset.sum_const, Finset.card_univ]
      have hcard_cell : Fintype.card (KuhnCell d) = 2 * d * (d - 1).factorial := by
        simp only [KuhnCell, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_perm]
        ring
      rw [hcard_cell, nsmul_eq_mul]
      have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hfac_ne]
      ring
    have heq_tot :
        (2 : ℝ) ^ d * (d : ℝ) * orbitAvgConductance Q T u v =
          (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 :=
      hsum_avg_const.symm.trans (hsum_avg_eq_routed.trans hrouted_total)
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    apply (mul_right_inj' (mul_ne_zero h2_ne hd_ne)).mp
    dsimp only [Q, T] at heq_tot
    rw [heq_tot]
    field_simp [h2_ne, hd_ne]
  · rw [ite_eq_right hadj]
    unfold orbitAvgConductance pushedConductance
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun g _ ↦ ?_))
    have hnot : ¬ Q.oneSkeleton.Adj (g.toPerm.symm u) (g.toPerm.symm v) := fun hab ↦
      hadj (by
        have h := (PolytopeSymmetry.toPerm_adj_iff (g := g) (g.toPerm.symm u)
          (g.toPerm.symm v)).mpr hab
        simpa using h)
    exact routedConductance_of_not_adj Q T hnot

/-- Exact maximum conductance-to-measure degree ratio
$M_{\mathrm{deg}}(Q_d) = \frac{d(d - 1)(d^2 - 1)}{3}$ for $(\bar{c}, \bar{m}_{\mathrm{bar}})$. -/
theorem maxConductanceDeg_kuhn (d : ℕ) (hd : 3 ≤ d) :
    maxConductanceDegOf (unitHypercube d hd)
      (orbitAvgConductance (unitHypercube d hd) (kuhnPullingTriangulation d hd))
      (orbitAvgBaryWeight (unitHypercube d hd) (kuhnPullingTriangulation d hd)) =
    (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by
  set Q := unitHypercube d hd
  set T := kuhnPullingTriangulation d hd
  have hdeg_u : ∀ u : Q.Vertex,
      (∑ v ∈ Q.oneSkeleton.neighborFinset u, orbitAvgConductance Q T u v) /
        orbitAvgBaryWeight Q T u =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by
    intro u
    have h1 : ∀ v ∈ Q.oneSkeleton.neighborFinset u,
        orbitAvgConductance Q T u v =
          ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d) := by
      intro v hv
      have hadj : Q.oneSkeleton.Adj u v := (Q.oneSkeleton.mem_neighborFinset u v).mp hv
      rw [orbitAvgConductance_kuhn d hd u v, ite_eq_left hadj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Q.oneSkeleton.card_neighborFinset_eq_degree,
      unitHypercube_degree d hd u, nsmul_eq_mul, orbitAvgBaryWeight_kuhn d hd u]
    have h2_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2_ne]
  unfold maxConductanceDegOf
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro u _
    exact (hdeg_u u).le
  · let u₀ : Q.Vertex := unitVertexEquiv d hd (fun _ ↦ false)
    exact (hdeg_u u₀).symm.trans_le
      (Finset.le_sup'
        (f := fun u ↦ (∑ v ∈ Q.oneSkeleton.neighborFinset u, orbitAvgConductance Q T u v) /
          orbitAvgBaryWeight Q T u)
        (Finset.mem_univ u₀))

/-- Exact unweighted Boolean hypercube discrete Poincaré inequality by induction on dimension `m`:
for every $g : (\operatorname{Fin} m \to \operatorname{Bool}) \to \mathbb{R}$,
$$2 \cdot 2^{-m} \sum_{\tau} \bigl(g(\tau) - \bar{g}\bigr)^2 \le
  \frac{1}{2} \cdot 2^{-m} \sum_{\tau} \sum_{i : \operatorname{Fin} m}
    \bigl(g(\tau) - g(\operatorname{flip}_i \tau)\bigr)^2.$$ -/
private theorem boolCube_poincare_two (m : ℕ) (g : (Fin m → Bool) → ℝ) :
    let μ : ℝ := ((2 : ℝ) ^ m)⁻¹
    let avg : ℝ := μ * ∑ τ : Fin m → Bool, g τ
    2 * (μ * ∑ τ : Fin m → Bool, (g τ - avg) ^ 2) ≤
      (1 / 2 : ℝ) * μ *
        ∑ τ : Fin m → Bool, ∑ i : Fin m, (g τ - g (Function.update τ i (!τ i))) ^ 2 := by
  induction m with
  | zero =>
    intro μ avg
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {default} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun τ _ ↦ Subsingleton.elim τ default⟩
    simp [μ, avg]
  | succ m ih =>
    intro μ₁ avg₁
    set μ := ((2 : ℝ) ^ m)⁻¹
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hμ₁_eq : μ₁ = (1 / 2 : ℝ) * μ := by
      dsimp only [μ₁, μ]; rw [pow_succ]; ring
    let g₀ : (Fin m → Bool) → ℝ := fun x ↦ g (Fin.cons false x)
    let g₁ : (Fin m → Bool) → ℝ := fun x ↦ g (Fin.cons true x)
    let a₀ : ℝ := μ * ∑ x : Fin m → Bool, g₀ x
    let a₁ : ℝ := μ * ∑ x : Fin m → Bool, g₁ x
    -- Bijection `(Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool)` via `Fin.cons`:
    let consEquiv : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun τ ↦ (τ 0, Fin.tail τ)
        left_inv := fun ⟨b, x⟩ ↦
          Prod.ext (by dsimp; exact @Fin.cons_zero _ (fun _ ↦ Bool) b x)
            (by dsimp; exact @Fin.tail_cons _ (fun _ ↦ Bool) b x)
        right_inv := fun τ ↦ Fin.cons_self_tail τ }
    have hsum_split : ∀ F : (Fin (m + 1) → Bool) → ℝ,
        (∑ τ : Fin (m + 1) → Bool, F τ) =
          (∑ x : Fin m → Bool, F (Fin.cons false x)) +
            ∑ x : Fin m → Bool, F (Fin.cons true x) := by
      intro F
      rw [← consEquiv.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    have hcard_m : ∑ _x : Fin m → Bool, (1 : ℝ) = (2 : ℝ) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hμ_sum1 : μ * ∑ _x : Fin m → Bool, (1 : ℝ) = 1 := by
      rw [hcard_m]; dsimp only [μ]; exact inv_mul_cancel₀ (by positivity)
    have havg₁ : avg₁ = (a₀ + a₁) / 2 := by
      dsimp only [avg₁, a₀, a₁]
      rw [hμ₁_eq, hsum_split]
      ring
    -- Variance decomposition on `Bool × Bool^m`:
    have hvar_sub : ∀ (h : (Fin m → Bool) → ℝ) (ah c : ℝ),
        ah = μ * ∑ x : Fin m → Bool, h x →
        (μ * ∑ x : Fin m → Bool, (h x - c) ^ 2) =
          (μ * ∑ x : Fin m → Bool, (h x - ah) ^ 2) + (ah - c) ^ 2 := by
      intro h ah c hah
      have hexp : ∀ x : Fin m → Bool,
          (h x - c) ^ 2 = (h x - ah) ^ 2 + 2 * (ah - c) * (h x - ah) + (ah - c) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hzero : μ * (∑ x : Fin m → Bool, h x - ∑ _x : Fin m → Bool, ah) = 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, mul_sub, ← hah]
        have h2m : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
        rw [h2m]
        have hc : μ * ((2 : ℝ) ^ m * ah) = ah := by
          dsimp only [μ]; field_simp
        linarith
      have hconst : μ * ∑ _x : Fin m → Bool, (ah - c) ^ 2 = (ah - c) ^ 2 := by
        have h1 : (∑ _x : Fin m → Bool, (ah - c) ^ 2) =
            (ah - c) ^ 2 * ∑ _x : Fin m → Bool, (1 : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_one _).symm
        rw [h1, ← mul_assoc, mul_comm μ, mul_assoc, hμ_sum1, mul_one]
      calc μ * ((∑ x, (h x - ah) ^ 2 + 2 * (ah - c) * (∑ x, h x - ∑ _x, ah)) +
              ∑ _x, (ah - c) ^ 2)
          = (μ * ∑ x, (h x - ah) ^ 2) +
              2 * (ah - c) * (μ * (∑ x, h x - ∑ _x, ah)) +
              μ * ∑ _x, (ah - c) ^ 2 := by ring
        _ = (μ * ∑ x, (h x - ah) ^ 2) + (ah - c) ^ 2 := by rw [hzero, hconst]; ring
    have hvar_decomp :
        2 * (μ₁ * ∑ τ : Fin (m + 1) → Bool, (g τ - avg₁) ^ 2) =
          (μ * ∑ x : Fin m → Bool, (g₀ x - a₀) ^ 2) +
            (μ * ∑ x : Fin m → Bool, (g₁ x - a₁) ^ 2) +
            (1 / 2 : ℝ) * (a₀ - a₁) ^ 2 := by
      rw [hμ₁_eq, hsum_split]
      have hv0 := hvar_sub g₀ a₀ avg₁ rfl
      have hv1 := hvar_sub g₁ a₁ avg₁ rfl
      calc 2 * ((1 / 2 : ℝ) * μ *
            ((∑ x, (g₀ x - avg₁) ^ 2) + ∑ x, (g₁ x - avg₁) ^ 2))
          = (μ * ∑ x, (g₀ x - avg₁) ^ 2) + (μ * ∑ x, (g₁ x - avg₁) ^ 2) := by ring
        _ = (μ * ∑ x, (g₀ x - a₀) ^ 2) + (a₀ - avg₁) ^ 2 +
              ((μ * ∑ x, (g₁ x - a₁) ^ 2) + (a₁ - avg₁) ^ 2) := by rw [hv0, hv1]
        _ = (μ * ∑ x, (g₀ x - a₀) ^ 2) + (μ * ∑ x, (g₁ x - a₁) ^ 2) +
              (1 / 2 : ℝ) * (a₀ - a₁) ^ 2 := by rw [havg₁]; ring
    -- Cauchy–Schwarz `(a₀ - a₁)^2 ≤ μ * ∑_x (g₀ x - g₁ x)^2`:
    have hcs_01 : (a₀ - a₁) ^ 2 ≤ μ * ∑ x : Fin m → Bool, (g₀ x - g₁ x) ^ 2 := by
      let δ : (Fin m → Bool) → ℝ := fun x ↦ g₀ x - g₁ x
      let aδ : ℝ := a₀ - a₁
      have haδ : aδ = μ * ∑ x : Fin m → Bool, δ x := by
        dsimp only [aδ, a₀, a₁, δ]; rw [Finset.sum_sub_distrib, mul_sub]
      have hvδ := hvar_sub δ aδ 0 haδ
      have hnn : 0 ≤ μ * ∑ x : Fin m → Bool, (δ x - aδ) ^ 2 :=
        mul_nonneg hμ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp only [sub_zero] at hvδ
      linarith
    -- Decompose the RHS edge sum into `i = 0` and `i = k.succ`:
    have hupd_zero_f : ∀ x : Fin m → Bool,
        Function.update (Fin.cons (α := fun _ ↦ Bool) false x) 0
          (!(Fin.cons (α := fun _ ↦ Bool) false x 0)) = Fin.cons true x := by
      intro x; ext i; refine Fin.cases ?_ ?_ i <;> simp
    have hupd_zero_t : ∀ x : Fin m → Bool,
        Function.update (Fin.cons (α := fun _ ↦ Bool) true x) 0
          (!(Fin.cons (α := fun _ ↦ Bool) true x 0)) = Fin.cons false x := by
      intro x; ext i; refine Fin.cases ?_ ?_ i <;> simp
    have hupd_succ : ∀ (b : Bool) (x : Fin m → Bool) (k : Fin m),
        Function.update (Fin.cons (α := fun _ ↦ Bool) b x) k.succ
          (!(Fin.cons (α := fun _ ↦ Bool) b x k.succ)) =
          Fin.cons b (Function.update x k (!x k)) := by
      intro b x k; ext i; refine Fin.cases ?_ ?_ i
      · rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        exact @Fin.cons_zero _ (fun _ ↦ Bool) b x
      · intro j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hs_ne : j.succ ≠ k.succ := Fin.succ_injective _ |>.ne hjk
          simp [hjk, hs_ne]
    have hrhs_decomp :
        (1 / 2 : ℝ) * μ₁ *
          (∑ τ : Fin (m + 1) → Bool,
            ∑ i : Fin (m + 1), (g τ - g (Function.update τ i (!τ i))) ^ 2) =
        (1 / 2 : ℝ) * (μ * ∑ x : Fin m → Bool, (g₀ x - g₁ x) ^ 2) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * μ *
            ∑ x : Fin m → Bool, ∑ k : Fin m, (g₀ x - g₀ (Function.update x k (!x k))) ^ 2) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * μ *
            ∑ x : Fin m → Bool, ∑ k : Fin m, (g₁ x - g₁ (Function.update x k (!x k))) ^ 2) := by
      rw [hμ₁_eq, hsum_split]
      have hf_row : ∀ x : Fin m → Bool,
          (∑ i : Fin (m + 1),
            (g (Fin.cons false x) -
              g (Function.update (Fin.cons (α := fun _ ↦ Bool) false x) i
                (!(Fin.cons (α := fun _ ↦ Bool) false x i)))) ^ 2) =
          (g₀ x - g₁ x) ^ 2 +
            ∑ k : Fin m, (g₀ x - g₀ (Function.update x k (!x k))) ^ 2 := by
        intro x
        rw [Fin.sum_univ_succ, hupd_zero_f]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hupd_succ]
      have ht_row : ∀ x : Fin m → Bool,
          (∑ i : Fin (m + 1),
            (g (Fin.cons true x) -
              g (Function.update (Fin.cons (α := fun _ ↦ Bool) true x) i
                (!(Fin.cons (α := fun _ ↦ Bool) true x i)))) ^ 2) =
          (g₀ x - g₁ x) ^ 2 +
            ∑ k : Fin m, (g₁ x - g₁ (Function.update x k (!x k))) ^ 2 := by
        intro x
        rw [Fin.sum_univ_succ, hupd_zero_t]
        congr 1
        · dsimp only [g₀, g₁]; ring
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [hupd_succ]
      simp_rw [hf_row, ht_row, Finset.sum_add_distrib]
      ring
    have hih₀ := ih g₀
    have hih₁ := ih g₁
    dsimp only at hih₀ hih₁
    rw [hvar_decomp, hrhs_decomp]
    linarith

/-- Exact spectral gap $\lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}}) =
\frac{2(d - 1)(d^2 - 1)}{3}$, together with $\gamma(K_{\mathrm{std}}) = \gamma(K_{\mathrm{RW}}) =
\frac{2}{d}$ (`AlexandrovSpectralPolytopes-2026.tex` L816, L2275). -/
theorem graphSpectralGap_and_walk_gaps_kuhn (d : ℕ) (hd : 3 ≤ d) :
    let Q := unitHypercube d hd
    let T := kuhnPullingTriangulation d hd
    graphSpectralGap Q (orbitAvgConductance Q T) (orbitAvgBaryWeight Q T) =
      2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 ∧
    spectralGapStdOf Q (orbitAvgConductance Q T) (orbitAvgBaryWeight Q T) =
      2 / (d : ℝ) ∧
    spectralGapRW Q = 2 / (d : ℝ) := by
  intro Q T
  have hd1 : 1 ≤ d := by omega
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by positivity
  have h2_pos : 0 < (2 : ℝ) ^ d := by positivity
  -- General exact formula for ANY constant-edge-conductance `α > 0` and uniform measure `2^{-d}`:
  have hconst_gap : ∀ (c : Q.Vertex → Q.Vertex → ℝ) (m : Q.Vertex → ℝ) (α : ℝ),
      0 < α →
      (∀ u v : Q.Vertex, c u v = if Q.oneSkeleton.Adj u v then α else 0) →
      (∀ v : Q.Vertex, m v = ((2 : ℝ) ^ d)⁻¹) →
      graphSpectralGap Q c m = 2 * (2 : ℝ) ^ d * α := by
    intro c m α hα hc_eq hm_eq
    have hm_pos : ∀ v : Q.Vertex, 0 < m v := fun v ↦ by rw [hm_eq]; positivity
    have hm_sum : ∑ v : Q.Vertex, m v = 1 := by
      simp_rw [hm_eq]
      dsimp only [Q]
      rw [Finset.sum_const, Finset.card_univ,
        ← Fintype.card_congr (unitVertexEquiv d hd), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ h2_pos.ne'
    apply le_antisymm
    · -- Upper bound via coordinate function `f₀(v) = v.1 0`:
      let i₀ : Fin d := ⟨0, hd1⟩
      let f₀ : Q.Vertex → ℝ := fun v ↦ v.1 i₀
      have hmean_f₀ : discreteMean Q m f₀ = 1 / 2 := by
        unfold discreteMean
        simp_rw [hm_eq, ← Finset.sum_mul]
        rw [← (unitVertexEquiv d hd).sum_comp (fun v : Q.Vertex ↦ f₀ v)]
        have hval : ∀ τ : Fin d → Bool,
            f₀ (unitVertexEquiv d hd τ) = if τ i₀ then 1 else 0 := fun τ ↦ by
          change unitCorner τ i₀ = _; exact unitCorner_apply τ i₀
        simp_rw [hval]
        -- Pair `τ` with `Function.update τ i₀ (!τ i₀)`:
        let invFlip : (Fin d → Bool) ≃ (Fin d → Bool) :=
          { toFun := fun τ ↦ Function.update τ i₀ (!τ i₀)
            invFun := fun τ ↦ Function.update τ i₀ (!τ i₀)
            left_inv := fun τ ↦ by ext j; by_cases h : j = i₀ <;> simp [h]
            right_inv := fun τ ↦ by ext j; by_cases h : j = i₀ <;> simp [h] }
        have htwice : 2 * (∑ τ : Fin d → Bool, if τ i₀ then (1 : ℝ) else 0) = (2 : ℝ) ^ d := by
          have hrev := invFlip.sum_comp (fun τ : Fin d → Bool ↦ if τ i₀ then (1 : ℝ) else 0)
          have hadd : (∑ τ : Fin d → Bool, if τ i₀ then (1 : ℝ) else 0) +
              (∑ τ : Fin d → Bool, if (invFlip τ) i₀ then (1 : ℝ) else 0) =
              ∑ _τ : Fin d → Bool, (1 : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            change (if τ i₀ = true then (1 : ℝ) else 0) +
              (if Function.update τ i₀ (!τ i₀) i₀ = true then 1 else 0) = 1
            rw [Function.update_self]
            cases τ i₀ <;> norm_num
          rw [hrev] at hadd
          have hcard_d : ∑ _τ : Fin d → Bool, (1 : ℝ) = (2 : ℝ) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, mul_one]
            push_cast; rfl
          linarith
        have hsum_val : (∑ τ : Fin d → Bool, if τ i₀ then (1 : ℝ) else 0) = (2 : ℝ) ^ d / 2 := by
          linarith
        rw [hsum_val]
        field_simp [h2_pos.ne']
      have hvar_f₀ : discreteVar Q m f₀ = 1 / 4 := by
        unfold discreteVar
        rw [hmean_f₀]
        have hsq_u : ∀ v : Q.Vertex, (f₀ v - 1 / 2) ^ 2 = 1 / 4 := by
          intro v
          let τ := (unitVertexEquiv d hd).symm v
          have hv_eq : v = unitVertexEquiv d hd τ :=
            ((unitVertexEquiv d hd).apply_symm_apply v).symm
          have hf_eq : f₀ v = if τ i₀ then 1 else 0 := by
            rw [hv_eq]; exact unitCorner_apply τ i₀
          rw [hf_eq]
          cases τ i₀ <;> norm_num
        simp_rw [hsq_u, ← Finset.mul_sum, hm_sum, mul_one]
      have hdir_f₀ : graphDirichletForm Q c f₀ = (1 / 2 : ℝ) * (2 : ℝ) ^ d * α := by
        unfold graphDirichletForm
        rw [← (unitVertexEquiv d hd).sum_comp]
        have hrow : ∀ τ : Fin d → Bool,
            (∑ b ∈ Q.oneSkeleton.neighborFinset (unitVertexEquiv d hd τ),
              c (unitVertexEquiv d hd τ) b * (f₀ (unitVertexEquiv d hd τ) - f₀ b) ^ 2) = α := by
          intro τ
          let flipV : Fin d → Q.Vertex := fun j ↦
            unitVertexEquiv d hd (Function.update τ j (!τ j))
          have hinj : Function.Injective flipV := by
            intro j₁ j₂ heq
            have hfn := (unitVertexEquiv d hd).injective heq
            by_contra hne
            have hv := congrArg (· j₁) hfn
            simp [Function.update_self, Function.update_of_ne hne] at hv
          have hnb : Q.oneSkeleton.neighborFinset (unitVertexEquiv d hd τ) =
              Finset.univ.image flipV := by
            apply Finset.Subset.antisymm
            · intro b hb
              let σ := (unitVertexEquiv d hd).symm b
              have hb_eq : b = unitVertexEquiv d hd σ :=
                ((unitVertexEquiv d hd).apply_symm_apply b).symm
              rw [Q.oneSkeleton.mem_neighborFinset, hb_eq,
                unitHypercube_adj_iff_card_diff_eq_one] at hb
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hb
              have hσ : σ = Function.update τ j (!τ j) := by
                ext k
                by_cases hk : k = j
                · subst hk
                  have hm : k ∈ boolDiffFinset τ σ := hj ▸ Finset.mem_singleton_self k
                  have hne_b : τ k ≠ σ k := (Finset.mem_filter.mp hm).2
                  rw [Function.update_self]
                  cases h1 : τ k <;> cases h2 : σ k <;> simp_all
                · rw [Function.update_of_ne hk]
                  by_contra hne_b
                  have hm : k ∈ boolDiffFinset τ σ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne_b⟩
                  rw [hj] at hm
                  exact hk (Finset.mem_singleton.mp hm)
              rw [hb_eq, hσ]
              exact Finset.mem_image_of_mem flipV (Finset.mem_univ j)
            · rintro _ himg
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
              rw [Q.oneSkeleton.mem_neighborFinset, unitHypercube_adj_iff_card_diff_eq_one]
              have hdiff : boolDiffFinset τ (Function.update τ j (!τ j)) = {j} := by
                ext k
                simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                by_cases hk : k = j <;> simp [hk]
              rw [hdiff, Finset.card_singleton]
          rw [hnb, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
          have hterm : ∀ j : Fin d,
              c (unitVertexEquiv d hd τ) (flipV j) *
                (f₀ (unitVertexEquiv d hd τ) - f₀ (flipV j)) ^ 2 =
              if j = i₀ then α else 0 := by
            intro j
            have hadj_j : Q.oneSkeleton.Adj (unitVertexEquiv d hd τ) (flipV j) := by
              have hm : flipV j ∈ Finset.univ.image flipV :=
                Finset.mem_image_of_mem flipV (Finset.mem_univ j)
              rw [← hnb] at hm
              exact (Q.oneSkeleton.mem_neighborFinset _ _).mp hm
            rw [hc_eq, ite_eq_left hadj_j]
            change α * (unitCorner τ i₀ - unitCorner (Function.update τ j (!τ j)) i₀) ^ 2 = _
            rw [unitCorner_apply, unitCorner_apply]
            by_cases hj : j = i₀
            · rw [hj, Function.update_self]
              simp only [↓reduceIte]
              cases τ i₀ <;> norm_num
            · rw [Function.update_of_ne (Ne.symm hj)]; simp [hj]
          simp_rw [hterm, Finset.sum_ite_eq']
          simp
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
      have hvar_pos : 0 < discreteVar Q m f₀ := by rw [hvar_f₀]; positivity
      have hmem : graphDirichletForm Q c f₀ / discreteVar Q m f₀ ∈ graphRayleighSet Q c m :=
        ⟨f₀, hvar_pos, rfl⟩
      have hbdd : BddBelow (graphRayleighSet Q c m) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨f, hf_pos, rfl⟩
        refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
          Finset.sum_nonneg fun v hv ↦ ?_)) hf_pos.le
        rw [hc_eq, ite_eq_left ((Q.oneSkeleton.mem_neighborFinset u v).mp hv)]
        exact mul_nonneg hα.le (sq_nonneg _)
      refine (csInf_le hbdd hmem).trans_eq ?_
      rw [hdir_f₀, hvar_f₀]
      ring
    · -- Lower bound via `boolCube_poincare_two`:
      refine le_csInf (graphRayleighSet_nonempty Q hd1 c hm_pos hm_sum) ?_
      rintro _ ⟨f, hvar_pos, rfl⟩
      rw [le_div_iff₀ hvar_pos]
      let g : (Fin d → Bool) → ℝ := fun τ ↦ f (unitVertexEquiv d hd τ)
      have hpoin := boolCube_poincare_two d g
      dsimp only at hpoin
      have hmean_eq : discreteMean Q m f = ((2 : ℝ) ^ d)⁻¹ * ∑ τ : Fin d → Bool, g τ := by
        unfold discreteMean
        simp_rw [hm_eq, ← Finset.sum_mul]
        rw [← (unitVertexEquiv d hd).sum_comp f, mul_comm]
      have hvar_eq : discreteVar Q m f =
          ((2 : ℝ) ^ d)⁻¹ * ∑ τ : Fin d → Bool, (g τ - discreteMean Q m f) ^ 2 := by
        unfold discreteVar
        simp_rw [hm_eq, ← Finset.sum_mul]
        rw [← (unitVertexEquiv d hd).sum_comp (fun v ↦ (f v - discreteMean Q m f) ^ 2), mul_comm]
      have hdir_eq : graphDirichletForm Q c f =
          (1 / 2 : ℝ) * α *
            ∑ τ : Fin d → Bool, ∑ i : Fin d, (g τ - g (Function.update τ i (!τ i))) ^ 2 := by
        unfold graphDirichletForm
        rw [← (unitVertexEquiv d hd).sum_comp]
        have hrow : ∀ τ : Fin d → Bool,
            (∑ b ∈ Q.oneSkeleton.neighborFinset (unitVertexEquiv d hd τ),
              c (unitVertexEquiv d hd τ) b * (f (unitVertexEquiv d hd τ) - f b) ^ 2) =
            α * ∑ i : Fin d, (g τ - g (Function.update τ i (!τ i))) ^ 2 := by
          intro τ
          let flipV : Fin d → Q.Vertex := fun i ↦
            unitVertexEquiv d hd (Function.update τ i (!τ i))
          have hinj : Function.Injective flipV := by
            intro i₁ i₂ heq
            have hfn := (unitVertexEquiv d hd).injective heq
            by_contra hne
            have hv := congrArg (· i₁) hfn
            simp [Function.update_self, Function.update_of_ne hne] at hv
          have hnb : Q.oneSkeleton.neighborFinset (unitVertexEquiv d hd τ) =
              Finset.univ.image flipV := by
            apply Finset.Subset.antisymm
            · intro b hb
              let σ := (unitVertexEquiv d hd).symm b
              have hb_eq : b = unitVertexEquiv d hd σ :=
                ((unitVertexEquiv d hd).apply_symm_apply b).symm
              rw [Q.oneSkeleton.mem_neighborFinset, hb_eq,
                unitHypercube_adj_iff_card_diff_eq_one] at hb
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hb
              have hσ : σ = Function.update τ j (!τ j) := by
                ext k
                by_cases hk : k = j
                · subst hk
                  have hm : k ∈ boolDiffFinset τ σ := hj ▸ Finset.mem_singleton_self k
                  have hne_b : τ k ≠ σ k := (Finset.mem_filter.mp hm).2
                  rw [Function.update_self]
                  cases h1 : τ k <;> cases h2 : σ k <;> simp_all
                · rw [Function.update_of_ne hk]
                  by_contra hne_b
                  have hm : k ∈ boolDiffFinset τ σ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne_b⟩
                  rw [hj] at hm
                  exact hk (Finset.mem_singleton.mp hm)
              rw [hb_eq, hσ]
              exact Finset.mem_image_of_mem flipV (Finset.mem_univ j)
            · rintro _ himg
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
              rw [Q.oneSkeleton.mem_neighborFinset, unitHypercube_adj_iff_card_diff_eq_one]
              have hdiff : boolDiffFinset τ (Function.update τ j (!τ j)) = {j} := by
                ext k
                simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                by_cases hk : k = j <;> simp [hk]
              rw [hdiff, Finset.card_singleton]
          rw [hnb, Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hadj_i : Q.oneSkeleton.Adj (unitVertexEquiv d hd τ) (flipV i) := by
            have hm : flipV i ∈ Finset.univ.image flipV :=
              Finset.mem_image_of_mem flipV (Finset.mem_univ i)
            rw [← hnb] at hm
            exact (Q.oneSkeleton.mem_neighborFinset _ _).mp hm
          rw [hc_eq, ite_eq_left hadj_i]
        simp_rw [hrow, ← Finset.mul_sum, ← mul_assoc]
      rw [hvar_eq, hmean_eq, hdir_eq]
      have hmul := mul_le_mul_of_nonneg_left hpoin (mul_pos h2_pos hα).le
      have hlhs : (2 : ℝ) ^ d * α *
          (2 * (((2 : ℝ) ^ d)⁻¹ *
            ∑ τ : Fin d → Bool, (g τ - ((2 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool, g σ) ^ 2)) =
          2 * (2 : ℝ) ^ d * α *
            (((2 : ℝ) ^ d)⁻¹ *
              ∑ τ : Fin d → Bool, (g τ - ((2 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool, g σ) ^ 2) := by
        ring
      have hrhs : (2 : ℝ) ^ d * α *
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ *
            ∑ τ : Fin d → Bool, ∑ i : Fin d, (g τ - g (Function.update τ i (!τ i))) ^ 2) =
          (1 / 2 : ℝ) * α *
            ∑ τ : Fin d → Bool, ∑ i : Fin d, (g τ - g (Function.update τ i (!τ i))) ^ 2 := by
        field_simp [h2_pos.ne']
      linarith
  -- 1. `graphSpectralGap Q c̄ m̄ = 2 * (d - 1) * (d^2 - 1) / 3`:
  set c_bar := ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d)
  have hc_bar_pos : 0 < c_bar := by
    dsimp only [c_bar]
    exact div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  have hgap_kuhn : graphSpectralGap Q (orbitAvgConductance Q T) (orbitAvgBaryWeight Q T) =
      2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by
    rw [hconst_gap (orbitAvgConductance Q T) (orbitAvgBaryWeight Q T) c_bar hc_bar_pos
      (orbitAvgConductance_kuhn d hd) (orbitAvgBaryWeight_kuhn d hd)]
    dsimp only [c_bar]
    field_simp [h2_pos.ne']
  -- 2. `spectralGapStdOf Q c̄ m̄ = 2 / d`:
  have hstd_kuhn : spectralGapStdOf Q (orbitAvgConductance Q T) (orbitAvgBaryWeight Q T) =
      2 / (d : ℝ) := by
    unfold spectralGapStdOf
    rw [hgap_kuhn, maxConductanceDeg_kuhn d hd]
    have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hd_pos.ne', h1, h2]
  -- 3. `spectralGapRW Q = 2 / d`:
  have h2E : 2 * (Q.oneSkeleton.edgeFinset.card : ℝ) = (d : ℝ) * (2 : ℝ) ^ d := by
    have hsum_deg := Q.oneSkeleton.sum_degrees_eq_twice_card_edges
    have hconst_deg : ∑ v : Q.Vertex, Q.oneSkeleton.degree v = 2 ^ d * d := by
      dsimp only [Q]
      simp_rw [unitHypercube_degree d hd]
      rw [Finset.sum_const, Finset.card_univ,
        ← Fintype.card_congr (unitVertexEquiv d hd), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.nsmul_eq_mul]
    rw [hconst_deg] at hsum_deg
    have hcast : (2 * Q.oneSkeleton.edgeFinset.card : ℝ) = ((2 ^ d * d : ℕ) : ℝ) := by
      exact_mod_cast hsum_deg.symm
    push_cast at hcast ⊢
    linarith
  have hrw_gap : spectralGapRW Q = 2 / (d : ℝ) := by
    unfold spectralGapRW
    have hstat : ∀ v : Q.Vertex, stationaryRW Q v = ((2 : ℝ) ^ d)⁻¹ := by
      intro v
      unfold stationaryRW
      rw [h2E, unitHypercube_degree d hd v]
      field_simp [hd_pos.ne', h2_pos.ne']
    have hcond : ∀ u v : Q.Vertex,
        conductanceRW Q u v = if Q.oneSkeleton.Adj u v then ((d : ℝ) * (2 : ℝ) ^ d)⁻¹ else 0 := by
      intro u v
      unfold conductanceRW
      rw [h2E, one_div]
    rw [hconst_gap (conductanceRW Q) (stationaryRW Q) (((d : ℝ) * (2 : ℝ) ^ d)⁻¹)
      (by positivity) hcond hstat]
    field_simp [hd_pos.ne', h2_pos.ne']
  exact ⟨hgap_kuhn, hstd_kuhn, hrw_gap⟩

/-- Unweighted $1$-skeleton edge-boundary cardinality $|\partial_{E(P)} S| :=
\sum_{u \in S} |\{v \sim u : v \notin S\}|$ (`AlexandrovSpectralPolytopes-2026.tex` L819). -/
def edgeBoundaryCard {d : ℕ} (P : ConvexPolytope d) (S : Finset P.Vertex) : ℕ :=
  ∑ u ∈ S, (P.oneSkeleton.neighborFinset u \ S).card

/-- Boolean hypercube edge boundary on `Fin m → Bool`. -/
private def boolEdgeBoundary (m : ℕ) (A : Finset (Fin m → Bool)) : ℕ :=
  ∑ τ ∈ A, (Finset.univ.filter fun i : Fin m ↦ Function.update τ i (!τ i) ∉ A).card

private theorem boolEdgeBoundary_ge_card :
    ∀ (m : ℕ) (A : Finset (Fin m → Bool)),
      2 * A.card ≤ 2 ^ m → A.card ≤ boolEdgeBoundary m A
  | 0, A, hcard => by
    have hle1 : 2 * A.card ≤ 1 := by simpa using hcard
    omega
  | m + 1, A, hcard => by
    let A₀ : Finset (Fin m → Bool) := Finset.univ.filter fun x ↦ Fin.cons false x ∈ A
    let A₁ : Finset (Fin m → Bool) := Finset.univ.filter fun x ↦ Fin.cons true x ∈ A
    let consEquiv : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun τ ↦ (τ 0, Fin.tail τ)
        left_inv := fun ⟨b, x⟩ ↦
          Prod.ext (by dsimp; exact @Fin.cons_zero _ (fun _ ↦ Bool) b x)
            (by dsimp; exact @Fin.tail_cons _ (fun _ ↦ Bool) b x)
        right_inv := fun τ ↦ Fin.cons_self_tail τ }
    have hcard_split : A.card = A₀.card + A₁.card := by
      have h1 : (A.card : ℕ) = ∑ τ : Fin (m + 1) → Bool, if τ ∈ A then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : A₀.card = ∑ x : Fin m → Bool, if Fin.cons false x ∈ A then 1 else 0 := by
        dsimp only [A₀]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have h3 : A₁.card = ∑ x : Fin m → Bool, if Fin.cons true x ∈ A then 1 else 0 := by
        dsimp only [A₁]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, h2, h3, ← consEquiv.sum_comp (fun τ ↦ if τ ∈ A then 1 else 0),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    have hupd_zero_f : ∀ x : Fin m → Bool,
        Function.update (Fin.cons (α := fun _ ↦ Bool) false x) 0
          (!(Fin.cons (α := fun _ ↦ Bool) false x 0)) = Fin.cons true x := by
      intro x; ext i; refine Fin.cases ?_ ?_ i <;> simp
    have hupd_zero_t : ∀ x : Fin m → Bool,
        Function.update (Fin.cons (α := fun _ ↦ Bool) true x) 0
          (!(Fin.cons (α := fun _ ↦ Bool) true x 0)) = Fin.cons false x := by
      intro x; ext i; refine Fin.cases ?_ ?_ i <;> simp
    have hupd_succ : ∀ (b : Bool) (x : Fin m → Bool) (k : Fin m),
        Function.update (Fin.cons (α := fun _ ↦ Bool) b x) k.succ
          (!(Fin.cons (α := fun _ ↦ Bool) b x k.succ)) =
          Fin.cons b (Function.update x k (!x k)) := by
      intro b x k; ext i; refine Fin.cases ?_ ?_ i
      · rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        exact @Fin.cons_zero _ (fun _ ↦ Bool) b x
      · intro j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hs_ne : j.succ ≠ k.succ := Fin.succ_injective _ |>.ne hjk
          simp [hjk, hs_ne]
    -- Decompose `boolEdgeBoundary (m + 1) A` into `boolEdgeBoundary m A₀ + boolEdgeBoundary m A₁`
    -- plus the symmetric-difference crossings `|A₀ \ A₁| + |A₁ \ A₀|`:
    have hbd_split :
        boolEdgeBoundary (m + 1) A =
          boolEdgeBoundary m A₀ + boolEdgeBoundary m A₁ +
            (A₀ \ A₁).card + (A₁ \ A₀).card := by
      have hexp_all : ∀ (n : ℕ) (B : Finset (Fin n → Bool)),
          boolEdgeBoundary n B =
            ∑ τ : Fin n → Bool,
              if τ ∈ B then
                ∑ i : Fin n, (if Function.update τ i (!τ i) ∉ B then 1 else 0)
              else 0 := by
        intro n B
        unfold boolEdgeBoundary
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          simp only [hτ, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        · intro τ _ hτn; simp [hτn]
      rw [hexp_all (m + 1) A, hexp_all m A₀, hexp_all m A₁,
        ← consEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have hf_sum : ∀ x : Fin m → Bool,
          (if Fin.cons false x ∈ A then
            ∑ i : Fin (m + 1),
              if Function.update (Fin.cons (α := fun _ ↦ Bool) false x) i
                  (!(Fin.cons (α := fun _ ↦ Bool) false x i)) ∉ A then 1 else 0
           else 0) =
          (if x ∈ A₀ ∧ x ∉ A₁ then 1 else 0) +
            (if x ∈ A₀ then ∑ k : Fin m, if Function.update x k (!x k) ∉ A₀ then 1 else 0
             else 0) := by
        intro x
        by_cases hx0 : Fin.cons false x ∈ A
        · have hxA0 : x ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
          simp only [hx0, hxA0, true_and, ↓reduceIte]
          rw [Fin.sum_univ_succ, hupd_zero_f]
          congr 1
          · simp [A₁]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hupd_succ]; simp [A₀]
        · have hnx0 : x ∉ A₀ := fun h ↦ hx0 (Finset.mem_filter.mp h).2
          simp [hx0, hnx0]
      have ht_sum : ∀ x : Fin m → Bool,
          (if Fin.cons true x ∈ A then
            ∑ i : Fin (m + 1),
              if Function.update (Fin.cons (α := fun _ ↦ Bool) true x) i
                  (!(Fin.cons (α := fun _ ↦ Bool) true x i)) ∉ A then 1 else 0
           else 0) =
          (if x ∈ A₁ ∧ x ∉ A₀ then 1 else 0) +
            (if x ∈ A₁ then ∑ k : Fin m, if Function.update x k (!x k) ∉ A₁ then 1 else 0
             else 0) := by
        intro x
        by_cases hx1 : Fin.cons true x ∈ A
        · have hxA1 : x ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
          simp only [hx1, hxA1, true_and, ↓reduceIte]
          rw [Fin.sum_univ_succ, hupd_zero_t]
          congr 1
          · simp [A₀]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hupd_succ]; simp [A₁]
        · have hnx1 : x ∉ A₁ := fun h ↦ hx1 (Finset.mem_filter.mp h).2
          simp [hx1, hnx1]
      have hsdiff0 : (A₀ \ A₁).card = ∑ x : Fin m → Bool, if x ∈ A₀ ∧ x ∉ A₁ then 1 else 0 := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x ↦ x ∈ A₀ ∧ x ∉ A₁) = A₀ \ A₁ := by
          ext x; simp [Finset.mem_sdiff]
        rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
      have hsdiff1 : (A₁ \ A₀).card = ∑ x : Fin m → Bool, if x ∈ A₁ ∧ x ∉ A₀ then 1 else 0 := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x ↦ x ∈ A₁ ∧ x ∉ A₀) = A₁ \ A₀ := by
          ext x; simp [Finset.mem_sdiff]
        rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
      simp only [consEquiv, Equiv.coe_fn_mk]
      rw [Finset.sum_congr rfl fun x _ ↦ ht_sum x, Finset.sum_congr rfl fun x _ ↦ hf_sum x,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsdiff0, ← hsdiff1]
      omega
    -- Complement symmetry `boolEdgeBoundary m (Finset.univ \ B) = boolEdgeBoundary m B`:
    have hcompl_symm : ∀ B : Finset (Fin m → Bool),
        boolEdgeBoundary m (Finset.univ \ B) = boolEdgeBoundary m B := by
      intro B
      have hpair : ∀ C : Finset (Fin m → Bool),
          boolEdgeBoundary m C =
            ∑ i : Fin m, ∑ x : Fin m → Bool,
              if x ∈ C ∧ Function.update x i (!x i) ∉ C then 1 else 0 := by
        intro C
        unfold boolEdgeBoundary
        have h1 : (∑ x ∈ C,
            (Finset.univ.filter fun i : Fin m ↦ Function.update x i (!x i) ∉ C).card) =
            ∑ x : Fin m → Bool,
              ∑ i : Fin m, if x ∈ C ∧ Function.update x i (!x i) ∉ C then 1 else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ C)]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [hx, true_and]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          · intro x _ hxn
            simp [hxn]
        rw [h1, Finset.sum_comm]
      rw [hpair (Finset.univ \ B), hpair B]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let flip_i : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun x ↦ Function.update x i (!x i)
          invFun := fun x ↦ Function.update x i (!x i)
          left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
          right_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h] }
      rw [← flip_i.sum_comp (fun x ↦
        if x ∈ Finset.univ \ B ∧ Function.update x i (!x i) ∉ Finset.univ \ B then 1 else 0)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hinv : Function.update (flip_i x) i (!(flip_i x i)) = x := flip_i.left_inv x
      dsimp only [flip_i] at hinv ⊢
      rw [hinv]
      by_cases hxB : x ∈ B <;> by_cases hyB : Function.update x i (!x i) ∈ B <;>
        simp [hxB, hyB]
    have hsdiff_card0 : A₀.card ≤ A₁.card + (A₀ \ A₁).card := by
      have hsub : A₀ ⊆ A₁ ∪ (A₀ \ A₁) := fun x hx ↦ by
        by_cases hx1 : x ∈ A₁
        · exact Finset.mem_union_left _ hx1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiff_card1 : A₁.card ≤ A₀.card + (A₁ \ A₀).card := by
      have hsub : A₁ ⊆ A₀ ∪ (A₁ \ A₀) := fun x hx ↦ by
        by_cases hx0 : x ∈ A₀
        · exact Finset.mem_union_left _ hx0
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have huniv_m : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    by_cases h0_le : 2 * A₀.card ≤ 2 ^ m
    · by_cases h1_le : 2 * A₁.card ≤ 2 ^ m
      · have ih0 := boolEdgeBoundary_ge_card m A₀ h0_le
        have ih1 := boolEdgeBoundary_ge_card m A₁ h1_le
        omega
      · have hc1_card : (Finset.univ \ A₁).card = 2 ^ m - A₁.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₁), huniv_m]
        have hc1_le : 2 * (Finset.univ \ A₁).card ≤ 2 ^ m := by omega
        have ih0 := boolEdgeBoundary_ge_card m A₀ h0_le
        have ih1 := boolEdgeBoundary_ge_card m (Finset.univ \ A₁) hc1_le
        rw [hcompl_symm A₁, hc1_card] at ih1
        omega
    · have h1_le : 2 * A₁.card ≤ 2 ^ m := by omega
      have hc0_card : (Finset.univ \ A₀).card = 2 ^ m - A₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₀), huniv_m]
      have hc0_le : 2 * (Finset.univ \ A₀).card ≤ 2 ^ m := by omega
      have ih0 := boolEdgeBoundary_ge_card m (Finset.univ \ A₀) hc0_le
      have ih1 := boolEdgeBoundary_ge_card m A₁ h1_le
      rw [hcompl_symm A₀, hc0_card] at ih0
      omega

/-- Exact edge-isoperimetric inequality $|\partial_{E(Q_d)} S| \ge |S|$ on `unitHypercube d hd` for
every cut $S \subseteq V(Q_d)$ with $|S| \le 2^{d-1}$ (`AlexandrovSpectralPolytopes-2026.tex`
L822). -/
theorem unitHypercube_edge_isoperimetry (d : ℕ) (hd : 3 ≤ d)
    (S : Finset (unitHypercube d hd).Vertex) (hS : S.card ≤ 2 ^ (d - 1)) :
    S.card ≤ edgeBoundaryCard (unitHypercube d hd) S := by
  let Q := unitHypercube d hd
  let A : Finset (Fin d → Bool) := S.map (unitVertexEquiv d hd).symm.toEmbedding
  have hcard_eq : A.card = S.card := Finset.card_map _
  have h2A : 2 * A.card ≤ 2 ^ d := by
    have hd_pow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      ring
    omega
  have hiso := boolEdgeBoundary_ge_card d A h2A
  suffices hbd_eq : boolEdgeBoundary d A = edgeBoundaryCard Q S by
    dsimp only [Q] at hbd_eq
    rw [← hcard_eq, ← hbd_eq]
    exact hiso
  unfold boolEdgeBoundary edgeBoundaryCard
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let τ := (unitVertexEquiv d hd).symm u
  have hu_eq : u = unitVertexEquiv d hd τ := ((unitVertexEquiv d hd).apply_symm_apply u).symm
  -- Bijection between `{i : Fin d | flip_i τ ∉ A}` and `neighborFinset u \ S`:
  let flipV : Fin d → Q.Vertex := fun i ↦ unitVertexEquiv d hd (Function.update τ i (!τ i))
  have hinj : Function.Injective flipV := by
    intro i₁ i₂ heq
    have hfn := (unitVertexEquiv d hd).injective heq
    by_contra hne
    have hv := congrArg (· i₁) hfn
    simp [Function.update_self, Function.update_of_ne hne] at hv
  have himg_eq :
      (Finset.univ.filter fun i : Fin d ↦ Function.update τ i (!τ i) ∉ A).image flipV =
        Q.oneSkeleton.neighborFinset u \ S := by
    apply Finset.Subset.antisymm
    · rintro _ himg
      obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp himg
      have hnot_A : Function.update τ i (!τ i) ∉ A := (Finset.mem_filter.mp hi_f).2
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [Q.oneSkeleton.mem_neighborFinset, hu_eq]
        dsimp only [flipV]
        rw [unitHypercube_adj_iff_card_diff_eq_one]
        have hdiff : boolDiffFinset τ (Function.update τ i (!τ i)) = {i} := by
          ext k
          simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          by_cases hk : k = i <;> simp [hk]
        rw [hdiff, Finset.card_singleton]
      · intro hmS
        apply hnot_A
        dsimp only [A, flipV] at hmS ⊢
        exact Finset.mem_map.mpr ⟨unitVertexEquiv d hd (Function.update τ i (!τ i)), hmS,
          (unitVertexEquiv d hd).symm_apply_apply _⟩
    · intro v hv
      obtain ⟨hv_nb, hv_notS⟩ := Finset.mem_sdiff.mp hv
      let σ := (unitVertexEquiv d hd).symm v
      have hv_eq : v = unitVertexEquiv d hd σ := ((unitVertexEquiv d hd).apply_symm_apply v).symm
      rw [Q.oneSkeleton.mem_neighborFinset, hu_eq, hv_eq,
        unitHypercube_adj_iff_card_diff_eq_one] at hv_nb
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv_nb
      have hσ : σ = Function.update τ i (!τ i) := by
        ext k
        by_cases hk : k = i
        · rw [hk]
          have hm : i ∈ boolDiffFinset τ σ := hi ▸ Finset.mem_singleton_self i
          have hne_b : τ i ≠ σ i := (Finset.mem_filter.mp hm).2
          rw [Function.update_self]
          cases h1 : τ i <;> cases h2 : σ i <;> simp_all
        · rw [Function.update_of_ne hk]
          by_contra hne_b
          have hm : k ∈ boolDiffFinset τ σ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne_b⟩
          rw [hi] at hm
          exact hk (Finset.mem_singleton.mp hm)
      rw [hv_eq, hσ]
      refine Finset.mem_image_of_mem flipV (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      intro hmA
      obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp hmA
      have hw_v : w = v := by
        change (unitVertexEquiv d hd).symm w = Function.update τ i (!τ i) at hw_eq
        have h1 := congrArg (unitVertexEquiv d hd) hw_eq
        rw [(unitVertexEquiv d hd).apply_symm_apply, ← hσ, ← hv_eq] at h1
        exact h1
      exact hv_notS (hw_v ▸ hwS)
  change (Finset.univ.filter fun i : Fin d ↦ Function.update τ i (!τ i) ∉ A).card = _
  rw [← himg_eq, Finset.card_image_of_injective _ hinj]

/-- **Proposition `prop:hypercube-d5-loss` (`AlexandrovSpectralPolytopes-2026.tex` L808–869)**:
On the unit hypercube $Q_d = [0, 1]^d$ (`d ≥ 3`) equipped with the
$\operatorname{Aut}(Q_d)$-averaged Kuhn pulling triangulation $(\bar{c}, \bar{m}_{\mathrm{bar}})$:
1. Continuum boundary spectral gap sandwich:
   $(8 / 9 + \pi^{-2})^{-1} \le \lambda_1(\partial Q_d, d_{\partial Q_d}, \mu) \le
   12(d - 1)/(d + 2) < 12$;
2. Exact discrete quantities:
   $\bar{m}_{\mathrm{bar}}(\{v\}) = 2^{-d}$,
   $\bar{c}_{uv} = \frac{(d - 1)(d^2 - 1)}{3 \cdot 2^d}$,
   $M_{\mathrm{deg}}(Q_d) = \frac{d(d - 1)(d^2 - 1)}{3}$,
   $\lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}}) = \frac{2(d - 1)(d^2 - 1)}{3}$,
   $\gamma(K_{\mathrm{std}}) = \gamma(K_{\mathrm{RW}}) = \frac{2}{d}$, and
   $D_{\partial Q_d} = \sqrt{d + 2}$;
3. Unweighted Cheeger cut loss vs. exact edge-isoperimetry: for every $S \subseteq V(Q_d)$ with
   $0 < |S| \le 2^{d-1}$,
   $|\partial_{E(Q_d)} S| \ge \frac{3\pi^2}{2(d + 1)(d + 2)(d - 1)(d^2 - 1)}\,|S|$ and
   $|\partial_{E(Q_d)} S| \ge |S|$;
4. Exact $\Theta(d^5)$ spectral gap ratio:
   $\frac{\lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}})}{\pi^2 / ((d + 1)(d + 2))} =
   \frac{2(d - 1)(d^2 - 1)(d + 1)(d + 2)}{3\pi^2}$ (evaluating to $\frac{640}{3\pi^2}$ at $d = 3$
   and $\frac{900}{\pi^2}$ at $d = 4$). -/
theorem prop_hypercube_d5_loss (d : ℕ) (hd : 3 ≤ d) :
    let Q := unitHypercube d hd
    let T := kuhnPullingTriangulation d hd
    let c_bar := orbitAvgConductance Q T
    let m_bar := orbitAvgBaryWeight Q T
    let lb := Real.pi ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))
    ((8 / 9 + Real.pi⁻¹ ^ 2)⁻¹ ≤ continuumSpectralGap Q ∧
      continuumSpectralGap Q ≤ 12 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧
      12 * ((d : ℝ) - 1) / ((d : ℝ) + 2) < 12) ∧
    (∀ v : Q.Vertex, m_bar v = ((2 : ℝ) ^ d)⁻¹) ∧
    (∀ u v : Q.Vertex, c_bar u v =
      if Q.oneSkeleton.Adj u v
      then ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d) else 0) ∧
    maxConductanceDegOf Q c_bar m_bar = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 ∧
    graphSpectralGap Q c_bar m_bar = 2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 ∧
    spectralGapStdOf Q c_bar m_bar = 2 / (d : ℝ) ∧
    spectralGapRW Q = 2 / (d : ℝ) ∧
    boundaryDiam Q = Real.sqrt ((d : ℝ) + 2) ∧
    (∀ S : Finset Q.Vertex, 0 < S.card → S.card ≤ 2 ^ (d - 1) →
      (3 * Real.pi ^ 2 /
          (2 * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1))) *
        (S.card : ℝ) ≤ (edgeBoundaryCard Q S : ℝ) ∧
      S.card ≤ edgeBoundaryCard Q S) ∧
    graphSpectralGap Q c_bar m_bar / lb =
      2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 2) /
        (3 * Real.pi ^ 2) := by
  intro Q T c_bar m_bar lb
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hgap, hstd, hrw⟩ := graphSpectralGap_and_walk_gaps_kuhn d hd
  refine ⟨thm_hypercube_boundary_lambda1_sandwich d hd,
    orbitAvgBaryWeight_kuhn d hd,
    orbitAvgConductance_kuhn d hd,
    maxConductanceDeg_kuhn d hd,
    hgap, hstd, hrw,
    (unitHypercube_boundaryDiam d hd).2, ?_, ?_⟩
  · intro S hS_pos hS_le
    refine ⟨?_, unitHypercube_edge_isoperimetry d hd S hS_le⟩
    have hm_S : setMass m_bar S = ((2 : ℝ) ^ d)⁻¹ * (S.card : ℝ) := by
      unfold setMass
      dsimp only [m_bar, Q, T]
      simp_rw [orbitAvgBaryWeight_kuhn d hd]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc_S : cutConductance Q c_bar S =
        (((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d)) *
          (edgeBoundaryCard Q S : ℝ) := by
      unfold cutConductance edgeBoundaryCard
      have hrow : ∀ u ∈ S,
          (∑ v ∈ Q.oneSkeleton.neighborFinset u \ S, c_bar u v) =
          (((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d)) *
            ((Q.oneSkeleton.neighborFinset u \ S).card : ℝ) := by
        intro u _
        have h1 : ∀ v ∈ Q.oneSkeleton.neighborFinset u \ S,
            c_bar u v = ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ d) := by
          intro v hv
          have hadj : (unitHypercube d hd).oneSkeleton.Adj u v :=
            (Q.oneSkeleton.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hv).1
          dsimp only [c_bar, Q, T]
          rw [orbitAvgConductance_kuhn d hd u v, ite_eq_left hadj]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, Nat.cast_sum]
    have h2_pos : 0 < (2 : ℝ) ^ d := by positivity
    have hS_real_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    have hm_pos_S : 0 < setMass m_bar S := by rw [hm_S]; positivity
    have hm_half_S : setMass m_bar S ≤ 1 / 2 := by
      rw [hm_S]
      have hcast_le : (S.card : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hS_le
      have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        ring
      rw [hpow]
      have h2d1_pos : 0 < (2 : ℝ) ^ (d - 1) := by positivity
      calc (2 * (2 : ℝ) ^ (d - 1))⁻¹ * (S.card : ℝ)
          ≤ (2 * (2 : ℝ) ^ (d - 1))⁻¹ * (2 : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hcast_le (by positivity)
        _ = 1 / 2 := by field_simp [h2d1_pos.ne']
    -- Apply `cor_cheeger_conductance_of` to `(c_bar, m_bar)`:
    have hcheeger := (cor_cheeger_conductance_of Q hd1
      (orbitAvgConductance_symm Q T)
      (fun _ _ hadj ↦ orbitAvgConductance_pos Q T hadj)
      (orbitAvgBaryWeight_pos Q T)
      (sum_orbitAvgBaryWeight_eq_one Q T)).2 S hm_pos_S hm_half_S |>.1
    -- Also `lb ≤ graphSpectralGap Q c_bar m_bar`:
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    have hpi_sq_lt : Real.pi ^ 2 < 16 := by nlinarith
    have hlb_lt_one : lb < 1 := by
      dsimp only [lb]
      rw [div_lt_one (by positivity)]
      nlinarith
    have hgap_ge_lb : lb ≤ graphSpectralGap Q c_bar m_bar := by
      rw [hgap]
      have hge10 : 10 ≤ 2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by nlinarith
      linarith
    have hcut_lb : (1 / 2 : ℝ) * lb ≤ cutConductance Q c_bar S / setMass m_bar S :=
      (mul_le_mul_of_nonneg_left hgap_ge_lb (by positivity)).trans hcheeger
    rw [hc_S, hm_S] at hcut_lb
    have hd_sub : 0 < (d : ℝ) - 1 := by linarith
    have hd_sq : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
    have hd2_pos : 0 < (d : ℝ) + 2 := by linarith
    have hratio : cutConductance Q c_bar S / setMass m_bar S =
        (((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3) *
          ((edgeBoundaryCard Q S : ℝ) / (S.card : ℝ)) := by
      rw [hc_S, hm_S]
      field_simp [h2_pos.ne', hS_real_pos.ne']
    have hcut_lb' : (1 / 2 : ℝ) * lb ≤
        (((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3) *
          ((edgeBoundaryCard Q S : ℝ) / (S.card : ℝ)) := by
      rw [← hc_S, ← hm_S, ← hratio] at *
      exact (mul_le_mul_of_nonneg_left hgap_ge_lb (by positivity)).trans hcheeger
    dsimp only [lb] at hcut_lb'
    have hfac_pos : 0 < ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by positivity
    have hdiv_le :
        ((1 / 2 : ℝ) * (Real.pi ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)))) /
          (((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3) ≤
        (edgeBoundaryCard Q S : ℝ) / (S.card : ℝ) :=
      (div_le_iff₀' hfac_pos).mpr hcut_lb'
    have hmul_S := (le_div_iff₀ hS_real_pos).mp hdiv_le
    refine le_trans (le_of_eq ?_) hmul_S
    field_simp [hd1_pos.ne', hd2_pos.ne', hd_sub.ne', hd_sq.ne']
  · dsimp only [lb]
    rw [hgap]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
    field_simp [hpi_ne, hd1_ne, hd2_ne]

end KuhnPullingTriangulation

end RoughRicciPolytopes

end
