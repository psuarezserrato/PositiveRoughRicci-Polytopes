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

public import RoughRicciPolytopes.RoughTransport.PerturbedWasserstein
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Voronoi Discretization Stability (`thm_BS_Stability` & `roughCD_of_metricCoupling_partition`)

This module proves the continuous-to-discrete rough Ricci curvature stability theorems for `M1`:

1. **Sturm $\mathbb{D}$-distance bound** (`sturmEDist_voronoiDiscretization_le_mul`,
   `sturmEDist_voronoiDiscretization_le`, `sturmEDist_voronoiDiscretization_le_two_mul`):
   for `(D : VoronoiDiscretization M)`, `𝔻(M, M_h) ≤ R` on normalized spaces (and
   `≤ R · m(X)^{1/2}` for general finite measures).
2. **Theorem 2 (`thm_BS_Stability`, Bonciocat–Sturm 2009 Thm. 4.1(iii))**:
   if `M.CurvatureDimensionInfinity K` holds and `D.radius ≤ h / 4` (`0 ≤ h`), then
   `RoughCurv D.discreteMMS h K` holds on the Voronoi discretization.
3. **Master Metric-Coupling Rényi Stability (`roughCD_of_metricCoupling_partition`, generalizing
   Bonciocat 2014 Thm. 6.1)**: transfers `M.CurvatureDimension K N` (`1 ≤ N`) across any
   finite measurable partition `A : Y → Set X` with additive lift/push distance defects
   `c_lift + c_push ≤ h₀` to `RoughCD M_Y h₀ K N`, together with its direct Voronoi specialization
   `roughCD_of_voronoiDiscretization` (`4 * D.radius ≤ h₀ → RoughCD D.discreteMMS h₀ K N`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem rough_intermediate_step_bound {dx dy clift cpush h₀ s : ℝ}
    (hclift : 0 ≤ clift) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hh₀ : clift + cpush ≤ h₀)
    (hdx : dx ≤ s * (dy + clift) + cpush) :
    dx ≤ s * dy + h₀ := by
  have _ := hs₀
  nlinarith

-- tier: T0
theorem roughTheta_le_of_nonneg_K {K h₀ cpush dx dy : ℝ}
    (hK : 0 ≤ K) (hdx : 0 ≤ dx) (hc : cpush ≤ h₀) (hxy : dy ≤ dx + cpush) :
    roughTheta K h₀ dy ≤ dx := by
  rw [roughTheta_of_nonneg hK]
  exact max_le (by linarith) hdx

-- tier: T0
theorem le_roughTheta_of_neg_K {K h₀ clift dx dy : ℝ}
    (hK : K < 0) (hc : clift ≤ h₀) (hxy : dx ≤ dy + clift) :
    dx ≤ roughTheta K h₀ dy := by
  rw [roughTheta_of_neg hK]
  linarith

-- tier: T0
theorem voronoi_two_radius_le {R h : ℝ} (hR₀ : 0 ≤ R) (hRh : R ≤ h / 4) :
    2 * R ≤ h := by
  linarith

-- tier: T0
theorem voronoi_four_radius_le {R h : ℝ} (hRh : R ≤ h / 4) :
    2 * R + 2 * R ≤ h :=
  by
    linarith

/-! ### 2. Finite Partition Projection, Uniform Lift, and Entropy Data Processing -/

section PartitionToolkit

/-- Finiteness of a finite sum of finite-mass weighted Dirac measures. -/
theorem isFiniteMeasure_sum_smul_dirac {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (m : Measure X) [IsFiniteMeasure m] (A : Y → Set X) :
    IsFiniteMeasure (∑ y : Y, m (A y) • Measure.dirac y) := by
  refine ⟨?_⟩
  rw [VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun y _ ↦ measure_lt_top m (A y)

private theorem lintegral_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_m : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left ha_m, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem measure_eq_of_forall_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) :
    μ = ν := by
  classical
  ext S _
  have hS_eq : S = ⋃ a ∈ Finset.univ.filter (· ∈ S), ({a} : Set α) := by
    ext a
    simp
  rw [hS_eq,
    measure_biUnion_finset (fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset (fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private theorem sum_smul_dirac_apply_singleton {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (m : Measure X) (A : Y → Set X) (y : Y) :
    (∑ y' : Y, m (A y') • Measure.dirac y') {y} = m (A y) := by
  classical
  rw [VoronoiDiscretization.measure_finset_sum_apply, Finset.sum_eq_single y]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton y)]
  · intro y' _ hy'
    simp [Measure.dirac_apply' _ (measurableSet_singleton y), hy']
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- Canonical measurable projection `X → Y` sending each cell `A y` of a covering partition to `y`.
-/
def partProj {X Y : Type*} (A : Y → Set X) (hAu : (⋃ y, A y) = Set.univ) (x : X) : Y :=
  Classical.choose (Set.mem_iUnion.mp (hAu ▸ Set.mem_univ x))

theorem partProj_mem {X Y : Type*} {A : Y → Set X} (hAu : (⋃ y, A y) = Set.univ) (x : X) :
    x ∈ A (partProj A hAu x) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hAu ▸ Set.mem_univ x))

theorem partProj_eq_of_mem {X Y : Type*} {A : Y → Set X}
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ)
    {x : X} {y : Y} (hx : x ∈ A y) :
    partProj A hAu x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (hAd hne) (partProj_mem hAu x) hx

theorem preimage_partProj_singleton {X Y : Type*} {A : Y → Set X}
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ) (y : Y) :
    partProj A hAu ⁻¹' {y} = A y := by
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ h ▸ partProj_mem hAu x, partProj_eq_of_mem hAd hAu⟩

theorem measurable_partProj {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ) :
    Measurable (partProj A hAu) := by
  classical
  intro S _
  have hpre : partProj A hAu ⁻¹' S = ⋃ y ∈ Finset.univ.filter (· ∈ S), A y := by
    ext x
    simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨partProj A hAu x, hx, partProj_mem hAu x⟩,
      fun ⟨y, hyS, hxy⟩ ↦ (partProj_eq_of_mem hAd hAu hxy).symm ▸ hyS⟩
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun y _ ↦ hAm y

theorem map_partProj_eq_sum_smul_dirac {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (m : Measure X) {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ) :
    m.map (partProj A hAu) = ∑ y : Y, m (A y) • Measure.dirac y := by
  refine measure_eq_of_forall_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_partProj hAm hAd hAu) (measurableSet_singleton y),
    preimage_partProj_singleton hAd hAu y, sum_smul_dirac_apply_singleton]

/-- Data-processing inequality for `InformationTheory.klDiv` under measurable pushforward of finite
measures, proved directly from `TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one`. -/
theorem klDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Φ : α → β} (hΦ : Measurable Φ) :
    InformationTheory.klDiv (μ.map Φ) (ν.map Φ) ≤ InformationTheory.klDiv μ ν := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hfΦ : Measurable (f ∘ Φ) := hf.comp hΦ
  have hCΦ : ∀ x, |(f ∘ Φ) x| ≤ C := fun x ↦ hC (Φ x)
  have hint_μ : Integrable (f ∘ Φ) μ :=
    Integrable.of_bound hfΦ.aestronglyMeasurable C (.of_forall hCΦ)
  have hint_ν : Integrable (fun x ↦ Real.exp ((f ∘ Φ) x)) ν :=
    Integrable.of_bound hfΦ.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_of_abs_le (hCΦ x)))
  have hexp_sub : Measurable fun y ↦ Real.exp (f y) - 1 := by fun_prop
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable,
    integral_map hΦ.aemeasurable hexp_sub.aestronglyMeasurable]
  exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hint_μ hint_ν

/-- Data-processing monotonicity of Boltzmann entropy under measurable pushforward of finite
measures. -/
theorem boltzmannEntropy_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m μ : Measure α) [IsFiniteMeasure m] [IsFiniteMeasure μ]
    {Φ : α → β} (hΦ : Measurable Φ) :
    TauCeti.boltzmannEntropy (m.map Φ) (μ.map Φ) ≤ TauCeti.boltzmannEntropy m μ := by
  have hkl : (InformationTheory.klDiv (μ.map Φ) (m.map Φ) : EReal) ≤
      (InformationTheory.klDiv μ m : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (klDiv_map_le μ m hΦ)
  have hm_mass : (m.map Φ).real Set.univ = m.real Set.univ := by
    simp [Measure.real, Measure.map_apply hΦ MeasurableSet.univ]
  have hμ_mass : (μ.map Φ).real Set.univ = μ.real Set.univ := by
    simp [Measure.real, Measure.map_apply hΦ MeasurableSet.univ]
  rw [TauCeti.klDiv_eq_boltzmannEntropy_add_sub, TauCeti.klDiv_eq_boltzmannEntropy_add_sub,
    hm_mass, hμ_mass] at hkl
  generalize TauCeti.boltzmannEntropy (m.map Φ) (μ.map Φ) = a,
    TauCeti.boltzmannEntropy m μ = b at hkl ⊢
  induction a <;> induction b
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · simp [← EReal.coe_add, ← EReal.coe_sub] at hkl
  · simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hkl ⊢
    linarith
  · exact le_top
  · simp at hkl
  · simp [← EReal.coe_add, ← EReal.coe_sub] at hkl
  · exact le_top

/-- Cell-wise constant density on `X` lifting a discrete measure `ν : Measure Y`. -/
def liftDensity {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (m : Measure X) (A : Y → Set X) (ν : Measure Y) (x : X) : ℝ≥0∞ :=
  ∑ y : Y, (A y).indicator (fun _ ↦ ν {y} / m (A y)) x

/-- Cell-wise uniform lift `∑ y, (ν {y} / m (A y)) • m|_{A y}` on `X`. -/
def liftMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (m : Measure X) (A : Y → Set X) (ν : Measure Y) : Measure X :=
  m.withDensity (liftDensity m A ν)

section FixedPartition

private theorem liftDensity_eq_of_mem {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X} (hAd : Pairwise (Disjoint on A))
    (ν : Measure Y) {x : X} {y : Y} (hx : x ∈ A y) :
    liftDensity m A ν x = ν {y} / m (A y) := by
  classical
  unfold liftDensity
  rw [Finset.sum_eq_single y]
  · exact Set.indicator_of_mem hx _
  · intro y' _ hy'
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (hAd hy'.symm) hx) _
  · intro hy; exact (hy (Finset.mem_univ y)).elim

private theorem liftDensity_eq_comp_partProj {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X} (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (ν : Measure Y) (x : X) :
    liftDensity m A ν x = ν {partProj A hAu x} / m (A (partProj A hAu x)) :=
  liftDensity_eq_of_mem hAd ν (partProj_mem hAu x)

private theorem measurable_liftDensity {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X}
    (hAm : ∀ y, MeasurableSet (A y)) (ν : Measure Y) :
    Measurable (liftDensity m A ν) :=
  Finset.measurable_sum Finset.univ fun y _ ↦ measurable_const.indicator (hAm y)

private theorem liftMeasure_eq_sum_smul_restrict {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y))
    (ν : Measure Y) :
    liftMeasure m A ν = ∑ y : Y, (ν {y} / m (A y)) • m.restrict (A y) := by
  ext S hS
  rw [liftMeasure, withDensity_apply _ hS, VoronoiDiscretization.measure_finset_sum_apply]
  unfold liftDensity
  rw [lintegral_finset_sum_apply (m.restrict S) Finset.univ
    (fun y _ ↦ measurable_const.indicator (hAm y))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← withDensity_apply _ hS, withDensity_indicator (hAm y), withDensity_const, smul_apply,
    smul_eq_mul]

private theorem liftMeasure_absolutelyContinuous {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X} (ν : Measure Y) :
    liftMeasure m A ν ≪ m :=
  withDensity_absolutelyContinuous m (liftDensity m A ν)

private theorem liftMeasure_apply_cell {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {m : Measure X} {A : Y → Set X} [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hApos : ∀ y, 0 < m (A y)) (ν : Measure Y) (y : Y) :
    liftMeasure m A ν (A y) = ν {y} := by
  rw [liftMeasure, withDensity_apply _ (hAm y),
    setLIntegral_congr_fun (hAm y) (fun x hx ↦ liftDensity_eq_of_mem hAd ν hx),
    setLIntegral_const, ENNReal.div_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]

private theorem ennreal_div_mul_rpow_neg_mul {a b : ℝ≥0∞} {N' : ℝ}
    (ha0 : a ≠ 0) (hatop : a ≠ ∞) (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    b ^ N'⁻¹ * a ^ (1 - N'⁻¹) = (a / b) * (a / b) ^ (-N'⁻¹) * b := by
  have hab0 : a / b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ha0, hbtop⟩
  have habtop : a / b ≠ ∞ := ENNReal.div_ne_top hatop hb0
  have h1 : (a / b) * (a / b) ^ (-N'⁻¹) = (a / b) ^ (1 - N'⁻¹) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hab0 habtop, ENNReal.rpow_one]
  have h2 : (a / b) ^ (1 - N'⁻¹) = a ^ (1 - N'⁻¹) * (b⁻¹) ^ (1 - N'⁻¹) := by
    rw [div_eq_mul_inv, ENNReal.mul_rpow_of_ne_top hatop (ENNReal.inv_ne_top.mpr hb0)]
  have h3 : (b⁻¹) ^ (1 - N'⁻¹) * b = b ^ N'⁻¹ := by
    have hexp : -(1 - N'⁻¹) + 1 = N'⁻¹ := by ring
    conv_lhs =>
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      rhs
      rw [← ENNReal.rpow_one b]
    rw [← ENNReal.rpow_add _ _ hb0 hbtop, hexp]
  rw [h1, h2, mul_assoc, h3, mul_comm]

private theorem isProbabilityMeasure_normRestrict {X Y : Type*} [MeasurableSpace X]
    {m : Measure X} {A : Y → Set X} [IsFiniteMeasure m]
    (hApos : ∀ y, 0 < m (A y)) (y : Y) :
    IsProbabilityMeasure ((m (A y))⁻¹ • m.restrict (A y)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]

variable {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y]
  {m : Measure X} {A : Y → Set X}

private theorem map_partProj_liftMeasure [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y)) (ν : Measure Y) :
    (liftMeasure m A ν).map (partProj A hAu) = ν := by
  refine measure_eq_of_forall_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_partProj hAm hAd hAu) (measurableSet_singleton y),
    preimage_partProj_singleton hAd hAu y, liftMeasure_apply_cell hAm hAd hApos ν y]

private theorem isProbabilityMeasure_liftMeasure [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (liftMeasure m A ν) := by
  refine ⟨?_⟩
  have hmap := map_partProj_liftMeasure (m := m) hAm hAd hAu hApos ν
  have huniv : ((liftMeasure m A ν).map (partProj A hAu)) Set.univ = ν Set.univ :=
    congrArg (· Set.univ) hmap
  rw [Measure.map_apply (measurable_partProj hAm hAd hAu) MeasurableSet.univ,
    preimage_univ, measure_univ (μ := ν)] at huniv
  exact huniv

private theorem ae_rnDeriv_liftMeasure [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsFiniteMeasure ν] :
    (liftMeasure m A ν).rnDeriv m =ᵐ[m]
      fun x ↦ ν.rnDeriv (∑ y : Y, m (A y) • Measure.dirac y) (partProj A hAu x) := by
  have : IsFiniteMeasure (∑ y : Y, m (A y) • Measure.dirac y) :=
    isFiniteMeasure_sum_smul_dirac m A
  unfold liftMeasure
  filter_upwards [Measure.rnDeriv_withDensity₀ m
    (measurable_liftDensity (m := m) hAm ν).aemeasurable] with x hx
  rw [hx, liftDensity_eq_comp_partProj hAd hAu ν x]
  have hmY : (∑ y : Y, m (A y) • Measure.dirac y) {partProj A hAu x} =
      m (A (partProj A hAu x)) := sum_smul_dirac_apply_singleton m A _
  rw [Measure.rnDeriv_eq_measure_singleton_div
    (hmY ▸ (hApos _).ne') (hmY ▸ measure_ne_top m _), hmY]

private theorem boltzmannEntropy_liftMeasure_eq [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsFiniteMeasure ν] :
    TauCeti.boltzmannEntropy m (liftMeasure m A ν) =
      TauCeti.boltzmannEntropy (∑ y : Y, m (A y) • Measure.dirac y) ν := by
  set m_Y := ∑ y : Y, m (A y) • Measure.dirac y
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  have hac_Y : ν ≪ m_Y := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
    rw [sum_smul_dirac_apply_singleton]
    exact (hApos y).ne'
  have hΦ := measurable_partProj hAm hAd hAu
  have hm_map : m.map (partProj A hAu) = m_Y := map_partProj_eq_sum_smul_dirac m hAm hAd hAu
  have hrn := ae_rnDeriv_liftMeasure hAm hAd hAu hApos ν
  rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (liftMeasure_absolutelyContinuous ν),
    TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_Y]
  let g_pos : Y → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal)
  let g_neg : Y → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (-((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal))
  have hg_pos : Measurable g_pos := by
    have := Measure.measurable_rnDeriv ν m_Y
    fun_prop
  have hg_neg : Measurable g_neg := by
    have := Measure.measurable_rnDeriv ν m_Y
    fun_prop
  have hpos : ∫⁻ x, ENNReal.ofReal
      (((liftMeasure m A ν).rnDeriv m x).toReal *
        Real.log ((liftMeasure m A ν).rnDeriv m x).toReal) ∂m =
      ∫⁻ y, g_pos y ∂m_Y := by
    calc _ = ∫⁻ x, g_pos (partProj A hAu x) ∂m :=
          lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_pos]; rw [hx])
      _ = ∫⁻ y, g_pos y ∂(m.map (partProj A hAu)) := (lintegral_map hg_pos hΦ).symm
      _ = ∫⁻ y, g_pos y ∂m_Y := by rw [hm_map]
  have hneg : ∫⁻ x, ENNReal.ofReal
      (-(((liftMeasure m A ν).rnDeriv m x).toReal *
        Real.log ((liftMeasure m A ν).rnDeriv m x).toReal)) ∂m =
      ∫⁻ y, g_neg y ∂m_Y := by
    calc _ = ∫⁻ x, g_neg (partProj A hAu x) ∂m :=
          lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_neg]; rw [hx])
      _ = ∫⁻ y, g_neg y ∂(m.map (partProj A hAu)) := (lintegral_map hg_neg hΦ).symm
      _ = ∫⁻ y, g_neg y ∂m_Y := by rw [hm_map]
  by_cases htop : ∫⁻ y, ENNReal.ofReal
      ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal) ∂m_Y = ∞
  · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
      TauCeti.potentialEnergy_eq_top_iff.mpr htop]
  · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
      TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]

/-- Cell-by-cell Hölder / Jensen Rényi entropy monotonicity under partition pushforward, valid for
all `1 ≤ N'` (including `N' = 1`). -/
theorem renyiEntropy_map_partProj_le [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {N' : ℝ} (hN' : 1 ≤ N') (η_X : Measure X) [IsFiniteMeasure η_X] (hη_ac : η_X ≪ m) :
    TauCeti.renyiEntropy N' (∑ y : Y, m (A y) • Measure.dirac y)
        (η_X.map (partProj A hAu)) ≤
      TauCeti.renyiEntropy N' m η_X := by
  have hN'0 : 0 < N' := one_pos.trans_le hN'
  set m_Y := ∑ y : Y, m (A y) • Measure.dirac y
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  set η_Y := η_X.map Φ
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0, TauCeti.renyiEntropy_eq_neg_lintegral hN'0,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  -- Split LHS over the finite partition `A y` and RHS over `y : Y`.
  set g : X → ℝ≥0∞ := fun x ↦ η_X.rnDeriv m x * η_X.rnDeriv m x ^ (-N'⁻¹)
  have hg_meas : Measurable g := by
    have := Measure.measurable_rnDeriv η_X m
    fun_prop
  have hg_sum : ∀ x, g x = ∑ y : Y, (A y).indicator g x := fun x ↦ by
    rw [Finset.sum_eq_single (Φ x)]
    · exact (Set.indicator_of_mem (partProj_mem hAu x) g).symm
    · intro y _ hy
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (hAd hy.symm) (partProj_mem hAu x)) g
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hlhs : ∫⁻ x, g x ∂m = ∑ y : Y, ∫⁻ x in A y, g x ∂m := by
    calc ∫⁻ x, g x ∂m = ∫⁻ x, ∑ y : Y, (A y).indicator g x ∂m :=
          lintegral_congr hg_sum
      _ = ∑ y : Y, ∫⁻ x, (A y).indicator g x ∂m :=
          lintegral_finset_sum_apply m Finset.univ fun y _ ↦ hg_meas.indicator (hAm y)
      _ = ∑ y : Y, ∫⁻ x in A y, g x ∂m :=
          Finset.sum_congr rfl fun y _ ↦ lintegral_indicator (hAm y) g
  rw [hlhs, lintegral_fintype]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hmY_y : m_Y {y} = m (A y) := sum_smul_dirac_apply_singleton m A y
  have hηY_y : η_Y {y} = η_X (A y) := by
    rw [Measure.map_apply hΦ (measurableSet_singleton y), preimage_partProj_singleton hAd hAu y]
  rw [Measure.rnDeriv_eq_measure_singleton_div (hmY_y ▸ (hApos y).ne')
    (hmY_y ▸ measure_ne_top m (A y)), hmY_y, hηY_y]
  rcases eq_or_ne (η_X (A y)) 0 with h0 | hne0
  · have hae0 := Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := m) h0
    have hzero : ∫⁻ x in A y, g x ∂m = 0 := by
      rw [← lintegral_indicator (hAm y)]
      refine (lintegral_eq_zero_iff (hg_meas.indicator (hAm y))).mpr ?_
      filter_upwards [hae0] with x hx
      by_cases hxA : x ∈ A y <;> simp [hxA, g, hx]
    rw [hzero]
    exact bot_le
  · -- Restrict `η_X` to `A y` and apply `TauCeti.neg_rpow_mul_rpow_le_renyiEntropy`.
    have hrest_eq : η_X.restrict (A y) =
        m.withDensity ((A y).indicator (η_X.rnDeriv m)) := by
      rw [withDensity_indicator (hAm y), ← restrict_withDensity (hAm y),
        Measure.withDensity_rnDeriv_eq η_X m hη_ac]
    have hren_cell : TauCeti.renyiEntropy N' m (η_X.restrict (A y)) =
        -((∫⁻ x in A y, g x ∂m : ℝ≥0∞) : EReal) := by
      rw [hrest_eq, TauCeti.renyiEntropy_withDensity
        ((Measure.measurable_rnDeriv η_X m).indicator (hAm y)).aemeasurable (Or.inl hN'0)]
      congr 2
      have hind_eq : (fun x ↦ (A y).indicator (η_X.rnDeriv m) x *
          (A y).indicator (η_X.rnDeriv m) x ^ (-N'⁻¹)) = (A y).indicator g := by
        ext x
        by_cases hx : x ∈ A y <;> simp [hx, g]
      rw [hind_eq, lintegral_indicator (hAm y)]
    have hcompl : (η_X.restrict (A y)) (A y)ᶜ = 0 := by
      simp [Measure.restrict_apply (hAm y).compl]
    have hholder := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (m := m) hN' hcompl
    rw [hren_cell, Measure.restrict_apply_univ, EReal.neg_le_neg_iff,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hholder
    exact hholder.trans_eq (ennreal_div_mul_rpow_neg_mul hne0 (measure_ne_top η_X (A y))
      (hApos y).ne' (measure_ne_top m (A y)))

/-- Cell-wise product lift of a discrete coupling `q_Y : Measure (Y × Y)` to `Measure (X × X)`. -/
def liftCoupling {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (m : Measure X) (A : Y → Set X) (q_Y : Measure (Y × Y)) : Measure (X × X) :=
  ∑ p : Y × Y, q_Y {p} •
    (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod ((m (A p.2))⁻¹ • m.restrict (A p.2)))

private theorem isCoupling_liftCoupling [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hApos : ∀ y, 0 < m (A y))
    {ν₀ ν₁ : Measure Y} {q_Y : Measure (Y × Y)} (hq : TauCeti.IsCoupling q_Y ν₀ ν₁) :
    TauCeti.IsCoupling (liftCoupling m A q_Y) (liftMeasure m A ν₀) (liftMeasure m A ν₁) := by
  have (y : Y) : IsProbabilityMeasure ((m (A y))⁻¹ • m.restrict (A y)) :=
    isProbabilityMeasure_normRestrict hApos y
  have hsum_fst (y₁ : Y) : (∑ y₂ : Y, q_Y {(y₁, y₂)}) = ν₀ {y₁} := by
    have hprod : ({y₁} : Set Y) ×ˢ (Set.univ : Set Y) =
        ⋃ y₂ ∈ (Finset.univ : Finset Y), ({(y₁, y₂)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [← hq.measure_prod_univ (measurableSet_singleton y₁), hprod,
      measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        (fun b _ ↦ measurableSet_singleton _)]
  have hsum_snd (y₂ : Y) : (∑ y₁ : Y, q_Y {(y₁, y₂)}) = ν₁ {y₂} := by
    have hprod : (Set.univ : Set Y) ×ˢ ({y₂} : Set Y) =
        ⋃ y₁ ∈ (Finset.univ : Finset Y), ({(y₁, y₂)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [← hq.measure_univ_prod (measurableSet_singleton y₂), hprod,
      measure_biUnion_finset (fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        (fun a _ ↦ measurableSet_singleton _)]
  constructor
  · rw [liftCoupling, liftMeasure_eq_sum_smul_restrict hAm ν₀]
    ext S hS
    rw [Measure.fst_apply hS, VoronoiDiscretization.measure_finset_sum_apply,
      VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    have hfst_prod (y₂ : Y) :
        ((((m (A y₁))⁻¹ • m.restrict (A y₁)).prod ((m (A y₂))⁻¹ • m.restrict (A y₂))))
          (Prod.fst ⁻¹' S) = ((m (A y₁))⁻¹ • m.restrict (A y₁)) S := by
      rw [← Measure.fst_apply hS, Measure.fst_prod]
    simp_rw [hfst_prod, ← Finset.sum_mul, hsum_fst y₁, smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]
  · rw [liftCoupling, liftMeasure_eq_sum_smul_restrict hAm ν₁]
    ext S hS
    rw [Measure.snd_apply hS, VoronoiDiscretization.measure_finset_sum_apply,
      VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    have hsnd_prod (y₁ : Y) :
        ((((m (A y₁))⁻¹ • m.restrict (A y₁)).prod ((m (A y₂))⁻¹ • m.restrict (A y₂))))
          (Prod.snd ⁻¹' S) = ((m (A y₂))⁻¹ • m.restrict (A y₂)) S := by
      rw [← Measure.snd_apply hS, Measure.snd_prod]
    simp_rw [hsnd_prod, ← Finset.sum_mul, hsum_snd y₂, smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]

private theorem map_partProj_liftCoupling [IsFiniteMeasure m]
    (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    (q_Y : Measure (Y × Y)) :
    (liftCoupling m A q_Y).map (Prod.map (partProj A hAu) (partProj A hAu)) = q_Y := by
  have (y : Y) : IsProbabilityMeasure ((m (A y))⁻¹ • m.restrict (A y)) :=
    isProbabilityMeasure_normRestrict hApos y
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  refine measure_eq_of_forall_singleton fun ⟨y₁, y₂⟩ ↦ ?_
  rw [Measure.map_apply (hΦ.prodMap hΦ) (measurableSet_singleton (y₁, y₂))]
  have hpre : Prod.map Φ Φ ⁻¹' {(y₁, y₂)} = A y₁ ×ˢ A y₂ := by
    ext ⟨x₁, x₂⟩
    simp only [mem_preimage, Prod.map_apply, mem_singleton_iff, Prod.mk.injEq, mem_prod]
    rw [← mem_singleton_iff, ← mem_preimage, preimage_partProj_singleton hAd hAu y₁,
      ← mem_singleton_iff, ← mem_preimage, preimage_partProj_singleton hAd hAu y₂]
  rw [hpre, liftCoupling, VoronoiDiscretization.measure_finset_sum_apply]
  rw [Finset.sum_eq_single (y₁, y₂)]
  · have hcell (y : Y) : ((m (A y))⁻¹ • m.restrict (A y)) (A y) = 1 := by
      rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul,
        ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
    rw [smul_apply, Measure.prod_prod, hcell y₁, hcell y₂, smul_eq_mul, mul_one, mul_one]
  · rintro ⟨y₁', y₂'⟩ _ hne
    rw [smul_apply, Measure.prod_prod, smul_eq_mul]
    by_cases h1 : y₁' = y₁
    · subst h1
      have h2 : y₂' ≠ y₂ := fun h2 ↦ hne (congrArg _ h2)
      have h0 : ((m (A y₂'))⁻¹ • m.restrict (A y₂')) (A y₂) = 0 := by
        rw [smul_apply, Measure.restrict_apply (hAm y₂),
          Set.disjoint_iff_inter_eq_empty.mp (hAd (Ne.symm h2)), measure_empty, smul_eq_mul,
          mul_zero]
      rw [h0, mul_zero, mul_zero]
    · have h0 : ((m (A y₁'))⁻¹ • m.restrict (A y₁')) (A y₁) = 0 := by
        rw [smul_apply, Measure.restrict_apply (hAm y₁),
          Set.disjoint_iff_inter_eq_empty.mp (hAd (Ne.symm h1)), measure_empty, smul_eq_mul,
          mul_zero]
      rw [h0, zero_mul, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end FixedPartition

end PartitionToolkit

/-! ### 3. Metric-Coupling Wasserstein Bounds for Lifts and Pushforwards -/

section MetricPartitionBounds

private theorem isBounded_univ_of_partition_lift {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MetricSpace Y] {m : Measure X}
    {A : Y → Set X} (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {c_lift : ℝ}
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist x₁ x₂ ≤ dist y₁ y₂ + c_lift) :
    Bornology.IsBounded (Set.univ : Set X) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  obtain ⟨D_Y, hD_Y⟩ :=
    Metric.isBounded_iff.mp (Set.finite_univ : (Set.univ : Set Y).Finite).isBounded
  refine Metric.isBounded_iff_subset_closedBall x₀ |>.mpr ⟨D_Y + c_lift, fun x _ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact (hlift_dist y₀ (partProj A hAu x) x₀ hx₀ x (partProj_mem hAu x)).trans
    (add_le_add (hD_Y (mem_univ y₀) (mem_univ _)) le_rfl)

private theorem wassersteinEDist_liftMeasure_le_add {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [Fintype Y] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {m : Measure X} [IsFiniteMeasure m]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ) (hApos : ∀ y, 0 < m (A y))
    {c_lift : ℝ} (hc_lift : 0 ≤ c_lift)
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist x₁ x₂ ≤ dist y₁ y₂ + c_lift)
    (ν₀ ν₁ : Measure Y) [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁) ≤
      TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal c_lift := by
  rw [← tsub_le_iff_right]
  refine TauCeti.le_wassersteinEDist fun q_Y hq_Y ↦ tsub_le_iff_right.mpr ?_
  have hcoup := isCoupling_liftCoupling hAm hApos hq_Y
  have : IsProbabilityMeasure (liftMeasure m A ν₀) :=
    isProbabilityMeasure_liftMeasure hAm hAd hAu hApos ν₀
  have : IsProbabilityMeasure (liftCoupling m A q_Y) := hcoup.isProbabilityMeasure
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 (liftCoupling m A q_Y) =
      ENNReal.ofReal c_lift := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  have hmap_norm : eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 (liftCoupling m A q_Y) =
      eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 q_Y := by
    conv_rhs => rw [← map_partProj_liftCoupling hAm hAd hAu hApos q_Y]
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
    rfl
  calc TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁)
      ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (liftCoupling m A q_Y) :=
        TauCeti.wassersteinEDist_le hcoup 2
    _ ≤ eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 (liftCoupling m A q_Y) +
          eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 (liftCoupling m A q_Y) := by
        refine (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ ?_).trans
          (eLpNorm_add_le one_le_two)
        simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
        rw [← ENNReal.ofReal_add dist_nonneg hc_lift]
        exact ENNReal.ofReal_le_ofReal
          (hlift_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
    _ = eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 q_Y + ENNReal.ofReal c_lift := by
        rw [hmap_norm, hconst]

private theorem wassersteinEDist_map_partProj_le_add {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [Fintype Y] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Y → Set X} (hAm : ∀ y, MeasurableSet (A y)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ y, A y) = Set.univ)
    {c_push : ℝ} (hc_push : 0 ≤ c_push)
    (hpush_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂, dist y₁ y₂ ≤ dist x₁ x₂ + c_push)
    (μ ν : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 (μ.map (partProj A hAu)) (ν.map (partProj A hAu)) ≤
      TauCeti.wassersteinEDist 2 μ ν + ENNReal.ofReal c_push := by
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  rw [← tsub_le_iff_right]
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ tsub_le_iff_right.mpr ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_push) 2 π = ENNReal.ofReal c_push := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]
    simp
  calc TauCeti.wassersteinEDist 2 (μ.map Φ) (ν.map Φ)
      ≤ eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 (π.map (Prod.map Φ Φ)) :=
        TauCeti.wassersteinEDist_le (hπ.map hΦ hΦ) 2
    _ = eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 π := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
        rfl
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π +
          eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_push) 2 π := by
        refine (eLpNorm_mono_eNorm
          (measurable_edist.comp (hΦ.prodMap hΦ)).aestronglyMeasurable fun z ↦ ?_).trans
          (eLpNorm_add_le one_le_two)
        simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
        rw [← ENNReal.ofReal_add dist_nonneg hc_push]
        exact ENNReal.ofReal_le_ofReal
          (hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
    _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π + ENNReal.ofReal c_push := by
        rw [hconst]

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  [Fintype Y] [Nonempty Y] [MetricSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Master Metric-Coupling Rényi Stability Theorem** (generalizing Bonciocat 2014, Thm. 6.1):
transfers exact `M.CurvatureDimension K N` (`1 ≤ N`) across any measurable partition `A : Y → Set X`
with positive cell masses and pairwise lift/push distance defects `c_lift + c_push ≤ h₀` to weak
`RoughCD M_Y h₀ K N` on `Y` equipped with `m_Y = ∑ y, m (A y) • δ_y`. -/
theorem roughCD_of_metricCoupling_partition
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference]
    {K N : ℝ} (hN : 1 ≤ N) (hCD : M.CurvatureDimension K N)
    (A : Y → Set X) (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ)
    (hApos : ∀ y, 0 < M.reference (A y))
    {c_lift c_push h₀ : ℝ} (hc_lift : 0 ≤ c_lift) (hc_push : 0 ≤ c_push)
    (hh₀ : c_lift + c_push ≤ h₀)
    (hlift_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂,
      dist x₁ x₂ ≤ dist y₁ y₂ + c_lift)
    (hpush_dist : ∀ y₁ y₂ : Y, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂,
      dist y₁ y₂ ≤ dist x₁ x₂ + c_push) :
    let m_Y : Measure Y := ∑ y : Y, M.reference (A y) • Measure.dirac y
    haveI : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac M.reference A
    RoughCD (TauCeti.MetricMeasureSpace.ofFinite m_Y) h₀ K N := by
  dsimp only
  set m := M.reference
  set m_Y : Measure Y := ∑ y : Y, m (A y) • Measure.dirac y
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  set M_Y := TauCeti.MetricMeasureSpace.ofFinite m_Y
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have hX_bdd : Bornology.IsBounded (Set.univ : Set X) :=
    isBounded_univ_of_partition_lift hAu hApos hlift_dist
  have hY_bdd : Bornology.IsBounded (Set.univ : Set Y) :=
    (Set.finite_univ : (Set.univ : Set Y).Finite).isBounded
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  intro μ₀ μ₁ _ _ _ _
  -- Lift `μ₀, μ₁` to cell-wise uniform laws `μ0_X, μ1_X` in `WassersteinSpace 2 X`.
  have : IsProbabilityMeasure (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)) :=
    isProbabilityMeasure_liftMeasure hAm hAd hAu hApos _
  have : IsProbabilityMeasure (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)) :=
    isProbabilityMeasure_liftMeasure hAm hAd hAu hApos _
  let p0_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let p1_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let μ0_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p0_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  let μ1_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p1_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  have hμ0_X_coe : ((μ0_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    simp [μ0_X, p0_X]
  have hμ1_X_coe : ((μ1_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    simp [μ1_X, p1_X]
  have hac_lift₀ : ((μ0_X : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ0_X_coe]
    exact liftMeasure_absolutelyContinuous _
  have hac_lift₁ : ((μ1_X : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ1_X_coe]
    exact liftMeasure_absolutelyContinuous _
  obtain ⟨q_X, hq_X_opt, γ, hγ, hall⟩ :=
    M.curvatureDimension_iff.mp hCD hac_lift₀ hac_lift₁
    (hX_bdd.subset (subset_univ _)) (hX_bdd.subset (subset_univ _))
  have hq_X := hq_X_opt.toIsCoupling
  -- Push the `X × X` coupling forward to `Y × Y`.
  set q_Y : Measure (Y × Y) := q_X.map (Prod.map Φ Φ)
  have hmap_μ₀ : ((μ0_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ0_X_coe]
    exact map_partProj_liftMeasure hAm hAd hAu hApos _
  have hmap_μ₁ : ((μ1_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ1_X_coe]
    exact map_partProj_liftMeasure hAm hAd hAu hApos _
  have hq_Y : TauCeti.IsCoupling q_Y
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    simpa only [hmap_μ₀, hmap_μ₁] using hq_X.map hΦ hΦ
  -- Lift distance bound `dist μ0_X μ1_X ≤ dist μ₀ μ₁ + c_lift`.
  have hdist_lift : dist μ0_X μ1_X ≤ dist μ₀ μ₁ + c_lift := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, hμ0_X_coe, hμ1_X_coe]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_liftMeasure_le_add hAm hAd hAu hApos hc_lift hlift_dist
        ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_lift] at hle
  refine ⟨q_Y, hq_Y, fun t ht ↦ ?_⟩
  obtain ⟨hac_γt, _, hS_γt⟩ := hall t ht
  -- Project midpoint `(γ t)` along `Φ` to `η_t : WassersteinSpace 2 Y`.
  let p_η : ProbabilityMeasure Y :=
    (((γ t : ProbabilityMeasure X) : Measure X).map Φ).toProbabilityMeasure
  let η : TauCeti.WassersteinSpace 2 Y := TauCeti.WassersteinSpace.mk p_η
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ hY_bdd (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure Y) : Measure Y) =
      ((γ t : ProbabilityMeasure X) : Measure X).map Φ := by
    simp [η, p_η]
  have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite, sum_smul_dirac_apply_singleton]
      exact (hApos y).ne'
  -- Helper for pushforward distance `dist (α.map Φ) (β.map Φ) ≤ dist α β + c_push`.
  have hpush_W (α β : TauCeti.WassersteinSpace 2 X)
      (α_Y β_Y : TauCeti.WassersteinSpace 2 Y)
      (hα : ((α : ProbabilityMeasure X) : Measure X).map Φ =
        ((α_Y : ProbabilityMeasure Y) : Measure Y))
      (hβ : ((β : ProbabilityMeasure X) : Measure X).map Φ =
        ((β_Y : ProbabilityMeasure Y) : Measure Y)) :
      dist α_Y β_Y ≤ dist α β + c_push := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, ← hα, ← hβ]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist α β
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_map_partProj_le_add hAm hAd hAu hc_push hpush_dist
        ((α : ProbabilityMeasure X) : Measure X) ((β : ProbabilityMeasure X) : Measure X))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_push] at hle
  have hrough : IsRoughIntermediate h₀ μ₀ μ₁ t η := by
    refine ⟨?_, ?_⟩
    · have h1 := hpush_W μ0_X (γ t) μ₀ η hmap_μ₀ hη_coe.symm
      rw [hγ.dist_source_apply ht] at h1
      exact rough_intermediate_step_bound hc_lift ht.1 ht.2 hh₀
        (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht.1) c_push))
    · have h2 := hpush_W (γ t) μ1_X η μ₁ hη_coe.symm hmap_μ₁
      rw [hγ.dist_apply_target ht] at h2
      have ht'₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht'₁ : 1 - t ≤ 1 := sub_le_self 1 ht.1
      exact rough_intermediate_step_bound hc_lift ht'₀ ht'₁ hh₀
        (h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht'₀) c_push))
  refine ⟨η, hac_η, hY_bdd.subset (subset_univ _), hrough, fun N' hN' ↦ ?_⟩
  have hN'1 : 1 ≤ N' := hN.trans hN'
  -- Step 1: Rényi data processing `S_{N'}(η | m_Y) ≤ S_{N'}(γ t | m)`.
  have hren_push : TauCeti.renyiEntropy N' M_Y.reference
      ((η : ProbabilityMeasure Y) : Measure Y) ≤
      TauCeti.renyiEntropy N' m ((γ t : ProbabilityMeasure X) : Measure X) := by
    rw [hη_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact renyiEntropy_map_partProj_le hAm hAd hAu hApos hN'1 _ hac_γt
  -- Step 2: Compare the distorted Rényi integral on `q_X` against `q_Y = q_X.map (Prod.map Φ Φ)`.
  refine (hren_push.trans (hS_γt N' hN')).trans ?_
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hmeas_int_Y : Measurable fun w : Y × Y ↦
      TauCeti.distortionTau K N' (1 - t) (roughTheta K h₀ (dist w.1 w.2)) *
          ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference w.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' t (roughTheta K h₀ (dist w.1 w.2)) *
          ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference w.2 ^ (-N'⁻¹) :=
    Measurable.of_discrete
  rw [lintegral_map hmeas_int_Y (hΦ.prodMap hΦ)]
  have hrn₀_q : ∀ᵐ z ∂q_X,
      ((μ0_X : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 =
        ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference (Φ z.1) := by
    rw [hμ0_X_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact hq_X.measurePreserving_fst.quasiMeasurePreserving.ae
      (hac_lift₀.ae_le (ae_rnDeriv_liftMeasure hAm hAd hAu hApos _))
  have hrn₁_q : ∀ᵐ z ∂q_X,
      ((μ1_X : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 =
        ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference (Φ z.2) := by
    rw [hμ1_X_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact hq_X.measurePreserving_snd.quasiMeasurePreserving.ae
      (hac_lift₁.ae_le (ae_rnDeriv_liftMeasure hAm hAd hAu hApos _))
  have hh₀_nonneg : 0 ≤ h₀ := (add_nonneg hc_lift hc_push).trans hh₀
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono_ae ((hrn₀_q.and hrn₁_q).mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)
  rw [hz₀, hz₁]
  have htau (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      TauCeti.distortionTau K N' s (roughTheta K h₀ (dist (Φ z.1) (Φ z.2))) ≤
        TauCeti.distortionTau K N' s (dist z.1 z.2) := by
    rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN'1 hs
        (roughTheta_nonneg hh₀_nonneg dist_nonneg)
        (roughTheta_le_of_nonneg_K hK dist_nonneg (by linarith)
          (hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2)))
    · exact distortionTau_anti_theta_of_nonpos hK.le hN'1 hs dist_nonneg
        (le_roughTheta_of_neg_K hK (by linarith)
          (hlift_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2)))
  exact add_le_add (mul_le_mul_left (htau (1 - t) ht') _) (mul_le_mul_left (htau t ht) _)

end MetricPartitionBounds

/-! ### 4. Voronoi Discretizations: Sturm Distance, `roughCD`, and `thm_BS_Stability` -/

section VoronoiStability

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {M : TauCeti.MetricMeasureSpace X} [IsFiniteMeasure M.reference]

namespace VoronoiDiscretization

/-- Indexed cell family on `D.NetCarrier` via `D.netEquiv.symm`. -/
def carrierCell (D : VoronoiDiscretization M) (y : D.NetCarrier) : Set X :=
  D.cell (D.netEquiv.symm y)

theorem measurableSet_carrierCell (D : VoronoiDiscretization M) (y : D.NetCarrier) :
    MeasurableSet (D.carrierCell y) :=
  D.measurableSet_cell _

theorem pairwise_disjoint_carrierCell (D : VoronoiDiscretization M) :
    Pairwise (Disjoint on D.carrierCell) :=
  fun _ _ hne ↦ D.pairwise_disjoint_cell (D.netEquiv.symm.injective.ne hne)

theorem iUnion_carrierCell (D : VoronoiDiscretization M) :
    (⋃ y : D.NetCarrier, D.carrierCell y) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.iUnion_cell ▸ mem_univ x)
  exact ⟨D.netEquiv i, by simpa [carrierCell] using hi⟩

theorem dist_carrierCell_le_radius (D : VoronoiDiscretization M) (y : D.NetCarrier)
    {x : X} (hx : x ∈ D.carrierCell y) :
    dist (y : X) x ≤ D.radius := by
  have hy : (D.pts (D.netEquiv.symm y) : X) = (y : X) :=
    congrArg Subtype.val (D.netEquiv.apply_symm_apply y)
  rw [← hy]
  exact D.dist_le_radius (D.netEquiv.symm y) x hx

theorem discreteMeasure_eq_sum_carrierCell (D : VoronoiDiscretization M) :
    D.discreteMeasure =
      ∑ y : D.NetCarrier, M.reference (D.carrierCell y) • Measure.dirac y := by
  rw [discreteMeasure, ← D.netEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : D.netEquiv i = D.netPoint i := rfl
  simp only [carrierCell, cellMass]
  rw [D.netEquiv.symm_apply_apply, heq]

instance instNonemptyNetCarrier (D : VoronoiDiscretization M) : Nonempty D.NetCarrier :=
  ⟨D.netPoint ⟨0, D.hk⟩⟩

theorem cellMass_pos_of_support_eq_univ (D : VoronoiDiscretization M)
    (hsupp : M.support = Set.univ) (i : Fin D.k) :
    0 < D.cellMass i := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_voronoiCell D.pts i
  have hmem : D.pts i ∈ M.support := hsupp ▸ mem_univ _
  have hpos := (M.mem_support_iff (D.pts i)).mp hmem _ (Metric.ball_mem_nhds (D.pts i) hr)
  exact lt_of_lt_of_le hpos (measure_mono hsub)

end VoronoiDiscretization

/-- General unnormalized Sturm transportation distance bound for any Voronoi discretization:
`𝔻(M, M_h) ≤ R · m(X)^{1/2}`. -/
theorem sturmEDist_voronoiDiscretization_le_mul (D : VoronoiDiscretization M) :
    TauCeti.sturmEDist 2 M.reference D.discreteMeasure ≤
      ENNReal.ofReal D.radius * M.reference Set.univ ^ (1 / 2 : ℝ) := by
  have hf : TauCeti.IsMetricCoupling (fun x (y : D.NetCarrier) ↦ edist x (y : X)) :=
    TauCeti.IsMetricCoupling.of_isometry isometry_id isometry_subtype_coe
  set Φ := partProj D.carrierCell D.iUnion_carrierCell
  have hΦ : Measurable Φ :=
    measurable_partProj D.measurableSet_carrierCell D.pairwise_disjoint_carrierCell
      D.iUnion_carrierCell
  have hmap : M.reference.map Φ = D.discreteMeasure := by
    rw [D.discreteMeasure_eq_sum_carrierCell]
    exact map_partProj_eq_sum_smul_dirac M.reference D.measurableSet_carrierCell
      D.pairwise_disjoint_carrierCell D.iUnion_carrierCell
  have hπ : TauCeti.IsCoupling (M.reference.map fun x ↦ (x, Φ x))
      M.reference D.discreteMeasure :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id hΦ.aemeasurable
      Measure.map_id hmap
  calc TauCeti.sturmEDist 2 M.reference D.discreteMeasure
      ≤ eLpNorm (fun z : X × D.NetCarrier ↦ edist z.1 (z.2 : X)) 2
          (M.reference.map fun x ↦ (x, Φ x)) :=
        TauCeti.sturmEDist_le hf hπ 2
    _ = eLpNorm (fun x : X ↦ edist x (Φ x : X)) 2 M.reference := by
        rw [eLpNorm_map_measure hf.continuous.aestronglyMeasurable
          (Measurable.prodMk measurable_id' hΦ).aemeasurable]
        rfl
    _ ≤ ENNReal.ofReal D.radius • M.reference Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
        refine eLpNorm_le_of_ae_eNorm_bound
          (hf.continuous.measurable.comp (Measurable.prodMk measurable_id' hΦ)).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [eNorm_eq_self, edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (D.dist_carrierCell_le_radius (Φ x) (partProj_mem D.iUnion_carrierCell x))
    _ = ENNReal.ofReal D.radius * M.reference Set.univ ^ (1 / 2 : ℝ) := by
        simp [one_div]

/-- Sturm transportation distance bound on sub-probability reference spaces (`m(X) ≤ 1`):
`𝔻(M, M_h) ≤ R`. -/
theorem sturmEDist_voronoiDiscretization_le_of_measure_univ_le_one
    (D : VoronoiDiscretization M) (hmass : M.reference Set.univ ≤ 1) :
    TauCeti.sturmEDist 2 M.reference D.discreteMeasure ≤ ENNReal.ofReal D.radius := by
  calc TauCeti.sturmEDist 2 M.reference D.discreteMeasure
      ≤ ENNReal.ofReal D.radius * M.reference Set.univ ^ (1 / 2 : ℝ) :=
        sturmEDist_voronoiDiscretization_le_mul D
    _ ≤ ENNReal.ofReal D.radius * (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal D.radius := by simp

/-- **Sturm $\mathbb{D}$-distance bound** for normalized metric-measure spaces:
`𝔻(M, M_h) ≤ R`. -/
theorem sturmEDist_voronoiDiscretization_le [IsProbabilityMeasure M.reference]
    (D : VoronoiDiscretization M) :
    TauCeti.sturmEDist 2 M.reference D.discreteMeasure ≤ ENNReal.ofReal D.radius :=
  sturmEDist_voronoiDiscretization_le_of_measure_univ_le_one D (by simp)

/-- Corollary Sturm $\mathbb{D}$-distance bound `𝔻(M, M_h) ≤ 2 R` on normalized spaces. -/
theorem sturmEDist_voronoiDiscretization_le_two_mul [IsProbabilityMeasure M.reference]
    (D : VoronoiDiscretization M) :
    TauCeti.sturmEDist 2 M.reference D.discreteMeasure ≤ ENNReal.ofReal (2 * D.radius) :=
  (sturmEDist_voronoiDiscretization_le D).trans
    (ENNReal.ofReal_le_ofReal (by linarith [D.radius_nonneg]))

private theorem ofFinite_congr {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [CompleteSpace α] [SecondCountableTopology α] [BorelSpace α]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    TauCeti.MetricMeasureSpace.ofFinite μ₁ = TauCeti.MetricMeasureSpace.ofFinite μ₂ := by
  subst h
  rfl

private theorem voronoi_carrierCell_lift_dist (D : VoronoiDiscretization M)
    (y₁ y₂ : D.NetCarrier) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ D.carrierCell y₁) (hx₂ : x₂ ∈ D.carrierCell y₂) :
    dist x₁ x₂ ≤ dist y₁ y₂ + 2 * D.radius := by
  have h1 := D.dist_carrierCell_le_radius y₁ hx₁
  have h2 := D.dist_carrierCell_le_radius y₂ hx₂
  have htri := dist_triangle4 x₁ (y₁ : X) (y₂ : X) x₂
  rw [dist_comm x₁ (y₁ : X)] at htri
  have hsub : dist (y₁ : X) (y₂ : X) = dist y₁ y₂ := rfl
  linarith

private theorem voronoi_carrierCell_push_dist (D : VoronoiDiscretization M)
    (y₁ y₂ : D.NetCarrier) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ D.carrierCell y₁) (hx₂ : x₂ ∈ D.carrierCell y₂) :
    dist y₁ y₂ ≤ dist x₁ x₂ + 2 * D.radius := by
  have h1 := D.dist_carrierCell_le_radius y₁ hx₁
  have h2 := D.dist_carrierCell_le_radius y₂ hx₂
  have htri := dist_triangle4 (y₁ : X) x₁ x₂ (y₂ : X)
  rw [dist_comm x₂ (y₂ : X)] at htri
  have hsub : dist (y₁ : X) (y₂ : X) = dist y₁ y₂ := rfl
  linarith

/-- Direct Voronoi corollary of `roughCD_of_metricCoupling_partition` (Bonciocat 2014, Thm. 6.1):
if `M` satisfies `CD(K, N)` (`1 ≤ N`, `[M.reference.IsOpenPosMeasure]`) and `4 * D.radius ≤ h₀`,
then `D.discreteMMS` satisfies weak `RoughCD D.discreteMMS h₀ K N`. -/
theorem roughCD_of_voronoiDiscretization [M.reference.IsOpenPosMeasure]
    {K N : ℝ} (hN : 1 ≤ N) (hCD : M.CurvatureDimension K N)
    (D : VoronoiDiscretization M) {h₀ : ℝ} (hh₀ : 4 * D.radius ≤ h₀) :
    RoughCD D.discreteMMS h₀ K N := by
  have : IsFiniteMeasure
      (∑ y : D.NetCarrier, M.reference (D.carrierCell y) • Measure.dirac y) :=
    isFiniteMeasure_sum_smul_dirac M.reference D.carrierCell
  have hMMS : D.discreteMMS = TauCeti.MetricMeasureSpace.ofFinite
      (∑ y : D.NetCarrier, M.reference (D.carrierCell y) • Measure.dirac y) :=
    ofFinite_congr D.discreteMeasure_eq_sum_carrierCell
  rw [hMMS]
  exact roughCD_of_metricCoupling_partition M hN hCD D.carrierCell
    D.measurableSet_carrierCell D.pairwise_disjoint_carrierCell D.iUnion_carrierCell
    (fun y ↦ D.cellMass_pos (D.netEquiv.symm y))
    (mul_nonneg zero_le_two D.radius_nonneg) (mul_nonneg zero_le_two D.radius_nonneg)
    (by linarith)
    (fun y₁ y₂ _ hx₁ _ hx₂ ↦ voronoi_carrierCell_lift_dist D y₁ y₂ hx₁ hx₂)
    (fun y₁ y₂ _ hx₁ _ hx₂ ↦ voronoi_carrierCell_push_dist D y₁ y₂ hx₁ hx₂)

end VoronoiStability

/-- **Theorem 2 (`thm_BS_Stability`, Bonciocat–Sturm 2009 Thm. 4.1(iii))**:
if `M.CurvatureDimensionInfinity K` ($CD(K, \infty)$) holds on `(M : TauCeti.MetricMeasureSpace X)`
(`[IsFiniteMeasure M.reference]`) and `D : VoronoiDiscretization M` satisfies `D.radius ≤ h / 4`
(`0 ≤ h`), then the discretized space `D.discreteMMS` satisfies `RoughCurv D.discreteMMS h K`. -/
theorem thm_BS_Stability {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference]
    {K h : ℝ} (hh : 0 ≤ h) (hM : M.CurvatureDimensionInfinity K)
    (D : VoronoiDiscretization M) (hR : D.radius ≤ h / 4) :
    RoughCurv D.discreteMMS h K := by
  set m := M.reference
  set A := D.carrierCell
  have hAm := D.measurableSet_carrierCell
  have hAd := D.pairwise_disjoint_carrierCell
  have hAu := D.iUnion_carrierCell
  have hApos : ∀ y : D.NetCarrier, 0 < m (A y) :=
    fun y ↦ D.cellMass_pos_of_support_eq_univ hM.support_eq_univ (D.netEquiv.symm y)
  set Φ := partProj A hAu
  have hΦ : Measurable Φ := measurable_partProj hAm hAd hAu
  have h2R_nonneg : 0 ≤ 2 * D.radius := mul_nonneg zero_le_two D.radius_nonneg
  have h2R_le_h : 2 * D.radius ≤ h := voronoi_two_radius_le D.radius_nonneg hR
  have h4R_le_h : 2 * D.radius + 2 * D.radius ≤ h := voronoi_four_radius_le hR
  have hlift_d : ∀ y₁ y₂ : D.NetCarrier, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂,
      dist x₁ x₂ ≤ dist y₁ y₂ + 2 * D.radius :=
    fun y₁ y₂ _ hx₁ _ hx₂ ↦ voronoi_carrierCell_lift_dist D y₁ y₂ hx₁ hx₂
  have hpush_d : ∀ y₁ y₂ : D.NetCarrier, ∀ x₁ ∈ A y₁, ∀ x₂ ∈ A y₂,
      dist y₁ y₂ ≤ dist x₁ x₂ + 2 * D.radius :=
    fun y₁ y₂ _ hx₁ _ hx₂ ↦ voronoi_carrierCell_push_dist D y₁ y₂ hx₁ hx₂
  have hX_bdd : Bornology.IsBounded (Set.univ : Set X) :=
    isBounded_univ_of_partition_lift hAu hApos hlift_d
  have hY_bdd : Bornology.IsBounded (Set.univ : Set D.NetCarrier) :=
    (Set.finite_univ : (Set.univ : Set D.NetCarrier).Finite).isBounded
  let y₀ : D.NetCarrier := D.netPoint ⟨0, D.hk⟩
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  intro μ₀ μ₁ _ _ _ _ hEnt₀ hEnt₁ t ht
  -- Lift `μ₀, μ₁` to cell-wise uniform laws `μ0_X, μ1_X` in `WassersteinSpace 2 X`.
  have : IsProbabilityMeasure
      (liftMeasure m A ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)) :=
    isProbabilityMeasure_liftMeasure hAm hAd hAu hApos _
  have : IsProbabilityMeasure
      (liftMeasure m A ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)) :=
    isProbabilityMeasure_liftMeasure hAm hAd hAu hApos _
  let p0_X : ProbabilityMeasure X :=
    (liftMeasure m A
      ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)).toProbabilityMeasure
  let p1_X : ProbabilityMeasure X :=
    (liftMeasure m A
      ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)).toProbabilityMeasure
  let μ0_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p0_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  let μ1_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p1_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  have hμ0_X_coe : ((μ0_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    simp [μ0_X, p0_X]
  have hμ1_X_coe : ((μ1_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    simp [μ1_X, p1_X]
  have hEnt_lift₀ :
      TauCeti.boltzmannEntropy m ((μ0_X : ProbabilityMeasure X) : Measure X) =
        TauCeti.boltzmannEntropy D.discreteMMS.reference
          ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    rw [hμ0_X_coe, VoronoiDiscretization.discreteMMS,
      TauCeti.MetricMeasureSpace.reference_ofFinite, D.discreteMeasure_eq_sum_carrierCell]
    exact boltzmannEntropy_liftMeasure_eq hAm hAd hAu hApos _
  have hEnt_lift₁ :
      TauCeti.boltzmannEntropy m ((μ1_X : ProbabilityMeasure X) : Measure X) =
        TauCeti.boltzmannEntropy D.discreteMMS.reference
          ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    rw [hμ1_X_coe, VoronoiDiscretization.discreteMMS,
      TauCeti.MetricMeasureSpace.reference_ofFinite, D.discreteMeasure_eq_sum_carrierCell]
    exact boltzmannEntropy_liftMeasure_eq hAm hAd hAu hApos _
  obtain ⟨γ, hγ, hconv⟩ := hM.exists_isGeodesicSegment_convexAlong
    (hEnt_lift₀.trans_ne hEnt₀) (hEnt_lift₁.trans_ne hEnt₁)
  -- Project `γ t` to `η : WassersteinSpace 2 D.NetCarrier`.
  let p_η : ProbabilityMeasure D.NetCarrier :=
    (((γ t : ProbabilityMeasure X) : Measure X).map Φ).toProbabilityMeasure
  let η : TauCeti.WassersteinSpace 2 D.NetCarrier := TauCeti.WassersteinSpace.mk p_η
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ hY_bdd (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) =
      ((γ t : ProbabilityMeasure X) : Measure X).map Φ := by
    simp [η, p_η]
  have hac_η : ((η : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) ≪
      D.discreteMMS.reference :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
      rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
        D.discreteMeasure_eq_sum_carrierCell, sum_smul_dirac_apply_singleton]
      exact (hApos y).ne'
  have hmap_μ₀ : ((μ0_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    rw [hμ0_X_coe]
    exact map_partProj_liftMeasure hAm hAd hAu hApos _
  have hmap_μ₁ : ((μ1_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
    rw [hμ1_X_coe]
    exact map_partProj_liftMeasure hAm hAd hAu hApos _
  have hdist_lift : dist μ0_X μ1_X ≤ dist μ₀ μ₁ + 2 * D.radius := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, hμ0_X_coe, hμ1_X_coe]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_liftMeasure_le_add hAm hAd hAu hApos h2R_nonneg hlift_d
        ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)
        ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2R_nonneg] at hle
  have hpush_W (α β : TauCeti.WassersteinSpace 2 X)
      (α_Y β_Y : TauCeti.WassersteinSpace 2 D.NetCarrier)
      (hα : ((α : ProbabilityMeasure X) : Measure X).map Φ =
        ((α_Y : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier))
      (hβ : ((β : ProbabilityMeasure X) : Measure X).map Φ =
        ((β_Y : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)) :
      dist α_Y β_Y ≤ dist α β + 2 * D.radius := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, ← hα, ← hβ]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist α β
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_map_partProj_le_add hAm hAd hAu h2R_nonneg hpush_d
        ((α : ProbabilityMeasure X) : Measure X) ((β : ProbabilityMeasure X) : Measure X))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2R_nonneg] at hle
  have hrough : IsRoughIntermediate h μ₀ μ₁ t η := by
    refine ⟨?_, ?_⟩
    · have h1 := hpush_W μ0_X (γ t) μ₀ η hmap_μ₀ hη_coe.symm
      rw [hγ.dist_source_apply ht] at h1
      exact rough_intermediate_step_bound h2R_nonneg ht.1 ht.2 h4R_le_h
        (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht.1) (2 * D.radius)))
    · have h2 := hpush_W (γ t) μ1_X η μ₁ hη_coe.symm hmap_μ₁
      rw [hγ.dist_apply_target ht] at h2
      have ht'₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht'₁ : 1 - t ≤ 1 := sub_le_self 1 ht.1
      exact rough_intermediate_step_bound h2R_nonneg ht'₀ ht'₁ h4R_le_h
        (h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdist_lift ht'₀) (2 * D.radius)))
  refine ⟨η, hac_η, hY_bdd.subset (subset_univ _), hrough, ?_⟩
  -- Data-processing inequality on Boltzmann entropy + `CD(K, ∞)` along `γ`.
  have hm_map : m.map Φ = D.discreteMMS.reference := by
    rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
      D.discreteMeasure_eq_sum_carrierCell]
    exact map_partProj_eq_sum_smul_dirac m hAm hAd hAu
  have hEnt_push : TauCeti.boltzmannEntropy D.discreteMMS.reference
      ((η : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) ≤
      TauCeti.boltzmannEntropy m ((γ t : ProbabilityMeasure X) : Measure X) := by
    rw [← hm_map, hη_coe]
    exact boltzmannEntropy_map_le m ((γ t : ProbabilityMeasure X) : Measure X) hΦ
  have hconv_t := hγ.convexAlong_iff.mp hconv t ht
  rw [hEnt_lift₀, hEnt_lift₁] at hconv_t
  refine (hEnt_push.trans hconv_t).trans (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr ?_))
  -- Compare `perturbedWassersteinSigned K h μ₀ μ₁ ^ 2` with `dist μ0_X μ1_X ^ 2`.
  have ht_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  unfold perturbedWassersteinSigned
  split_ifs with hK
  · -- Case `0 ≤ K`: prove `perturbedWassersteinPlus h μ₀ μ₁ ≤ dist μ0_X μ1_X`.
    have hplus_le : perturbedWassersteinPlus h
        ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)
        ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) ≤ dist μ0_X μ1_X := by
      rw [perturbedWassersteinPlus, TauCeti.WassersteinSpace.dist_def]
      refine ENNReal.toReal_mono
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ0_X μ1_X) ?_
      rw [perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
      refine TauCeti.le_wassersteinEDist fun π_X hπ_X ↦ ?_
      have hcoup_Y : TauCeti.IsCoupling (π_X.map (Prod.map Φ Φ))
          ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)
          ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
        simpa only [hmap_μ₀, hmap_μ₁] using hπ_X.map hΦ hΦ
      have hmeas_Y : Measurable fun p : D.NetCarrier × D.NetCarrier ↦
          ENNReal.ofReal (max (dist p.1 p.2 - h) 0) :=
        Measurable.of_discrete
      calc (⨅ (q : Measure (D.NetCarrier × D.NetCarrier))
              (_ : TauCeti.IsCoupling q
                ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)
                ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)),
              eLpNorm (fun p ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 2 q)
          ≤ eLpNorm (fun p ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 2
              (π_X.map (Prod.map Φ Φ)) :=
            (iInf_le _ (π_X.map (Prod.map Φ Φ))).trans (iInf_le _ hcoup_Y)
        _ = eLpNorm (fun z : X × X ↦ ENNReal.ofReal (max (dist (Φ z.1) (Φ z.2) - h) 0)) 2 π_X := by
            rw [eLpNorm_map_measure hmeas_Y.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
            rfl
        _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π_X := by
            refine eLpNorm_mono_eNorm
              (hmeas_Y.comp (hΦ.prodMap hΦ)).aestronglyMeasurable fun z ↦ ?_
            simp only [eNorm_eq_self, edist_dist]
            refine ENNReal.ofReal_le_ofReal (max_le ?_ dist_nonneg)
            have hd := hpush_d (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2)
            linarith
    have hK_fac : 0 ≤ K / 2 * t * (1 - t) := by
      have : K / 2 * t * (1 - t) = (K / 2) * (t * (1 - t)) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg hK zero_le_two) ht_nonneg
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (perturbedWassersteinPlus_nonneg _ _ _) hplus_le 2) hK_fac
  · -- Case `K < 0`: prove `dist μ0_X μ1_X ≤ perturbedWassersteinMinus h μ₀ μ₁`.
    have hK : K < 0 := lt_of_not_ge hK
    have hminus_ge : dist μ0_X μ1_X ≤ perturbedWassersteinMinus h
        ((μ₀ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier)
        ((μ₁ : ProbabilityMeasure D.NetCarrier) : Measure D.NetCarrier) := by
      rw [perturbedWassersteinMinus, TauCeti.WassersteinSpace.dist_def]
      refine ENNReal.toReal_mono (perturbedWassersteinEDistMinus_ne_top hh μ₀ μ₁) ?_
      rw [perturbedWassersteinEDistMinus_eq_iInf_eLpNorm]
      refine le_iInf₂ fun q_Y hq_Y ↦ ?_
      have hcoup_X := isCoupling_liftCoupling hAm hApos hq_Y
      have hmeas_Y : Measurable fun p : D.NetCarrier × D.NetCarrier ↦
          ENNReal.ofReal (max (dist p.1 p.2 + h) 0) :=
        Measurable.of_discrete
      calc TauCeti.wassersteinEDist 2
            ((μ0_X : ProbabilityMeasure X) : Measure X)
            ((μ1_X : ProbabilityMeasure X) : Measure X)
          ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (liftCoupling m A q_Y) := by
            rw [hμ0_X_coe, hμ1_X_coe]
            exact TauCeti.wassersteinEDist_le hcoup_X 2
        _ ≤ eLpNorm (fun z : X × X ↦ ENNReal.ofReal (max (dist (Φ z.1) (Φ z.2) + h) 0)) 2
              (liftCoupling m A q_Y) := by
            refine eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ ?_
            simp only [eNorm_eq_self, edist_dist]
            refine ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_)
            have hd := hlift_d (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2)
            linarith
        _ = eLpNorm (fun p : D.NetCarrier × D.NetCarrier ↦
              ENNReal.ofReal (max (dist p.1 p.2 + h) 0)) 2 q_Y := by
            conv_rhs => rw [← map_partProj_liftCoupling hAm hAd hAu hApos q_Y]
            rw [eLpNorm_map_measure hmeas_Y.aestronglyMeasurable (hΦ.prodMap hΦ).aemeasurable]
            rfl
    have hK_fac : K / 2 * t * (1 - t) ≤ 0 := by
      have : K / 2 * t * (1 - t) = (K / 2) * (t * (1 - t)) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hK.le zero_le_two)
        ht_nonneg
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ dist_nonneg hminus_ge 2) hK_fac

end RoughRicciPolytopes

end
