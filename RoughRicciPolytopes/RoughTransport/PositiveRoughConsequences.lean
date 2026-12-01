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

public import RoughRicciPolytopes.RoughTransport.GeneralLambdaRoughCD
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Consequences of Positive Rough Curvature (`thm:BS-B-positive-consequences`, `V7-W1`)

This module formalizes Theorem 8 of `AlexandrovSpectralPolytopes-V7-2026.tex` (L700–765) on
complete separable metric-measure spaces `M` with probability reference measure `m` of bounded
support (no extra geometric typeclasses; every finite space, round sphere and polytope boundary
qualifies):

1. `thm_BS_rough_talagrand`: $h$-Talagrand inequality
   $d_W^{+h}(\nu, m) \le \sqrt{2\,\mathrm{Ent}(\nu \mid m) / K}$ under `RoughCurv M h K`.
2. `thm_BS_rough_concentration`: Marton-type measure concentration
   $1 - m(B_r^\circ(A)) \le \exp(-\tfrac K2 (r - 2h - \sqrt{2\log 2 / K})_+^2)$ and the
   Gaussian specialization $e^{-K r^2 / 8}$.
3. `thm_BS_rough_lipschitz_mgf`: Bobkov–Götze exponential integrability of Lipschitz functions,
   via the ODE-free completing-the-square argument of Board `#99`.
4. `thm_Bonciocat_rough_brunn_minkowski`: Bonciocat's rough Brunn–Minkowski inequality.
5. `thm_BS_B_positive_consequences`: bundled master theorem (with `thm_Bonciocat_BM`).

The Kantorovich-type test-function bound `integral_sub_integral_sub_le_perturbedWassersteinPlus`
($\int f\,d\mu_0 - \int f\,d\mu_1 - h \le d_W^{+h}(\mu_0, \mu_1)$ for $1$-Lipschitz $f$) replaces
both the gluing step of Marton's argument and Kantorovich duality in Bobkov–Götze.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem v7_talagrand_limit_alg {c E : ℝ} (hE : 0 ≤ E)
    (hkey : ∀ t : ℝ, 0 < t → t < 1 → t * c ≤ E) : c ≤ E := by
  by_contra hlt
  push Not at hlt
  have hc : 0 < c := lt_of_le_of_lt hE hlt
  have h1 : (c + E) / (2 * c) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h0 : 0 < (c + E) / (2 * c) := by positivity
  have h2 := hkey _ h0 h1
  have h3 : (c + E) / (2 * c) * c = (c + E) / 2 := by
    field_simp
  linarith

-- tier: T0
theorem v7_bobkov_gotze_alg {K s h d E H : ℝ} (hK : 0 < K) (hs : 0 < s)
    (hH : H ≤ s * E) (hEd : E - h ≤ d) (hent : K / 2 * d ^ 2 ≤ s * E - H) :
    H ≤ s * h + s ^ 2 / (2 * K) := by
  have hsq : 0 ≤ s ^ 2 / (2 * K) := by positivity
  rcases le_or_gt E h with hEh | hEh
  · nlinarith
  · have ha : 0 < E - h := sub_pos.mpr hEh
    have had : (E - h) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ ha.le hEd 2
    have hcs : s * (E - h) - K / 2 * (E - h) ^ 2 ≤ s ^ 2 / (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (K * (E - h) - s)]
    nlinarith

-- tier: T0
theorem v7_marton_gauss_alg {K r h g : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hr : 2 * g + 4 * h ≤ r) :
    -(K / 2) * (max 0 (r - 2 * h - g)) ^ 2 ≤ -K * r ^ 2 / 8 := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : r / 2 ≤ r - 2 * h - g := by linarith
  have h2 : r / 2 ≤ max 0 (r - 2 * h - g) := h1.trans (le_max_right _ _)
  have h3 : (r / 2) ^ 2 ≤ (max 0 (r - 2 * h - g)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  nlinarith

/-! ### 2. Measure-Theoretic Helpers -/

section Helpers

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

omit [CompleteSpace X] [SecondCountableTopology X] in
/-- A probability measure carried by a bounded set is a point of `WassersteinSpace 2 X`. -/
theorem exists_wassersteinSpace_coe_eq (ν : Measure X) [IsProbabilityMeasure ν] {s : Set X}
    (hs : Bornology.IsBounded s) (hν : ∀ᵐ y ∂ν, y ∈ s) :
    ∃ μ : TauCeti.WassersteinSpace 2 X, ((μ : ProbabilityMeasure X) : Measure X) = ν := by
  obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (by simp : ν Set.univ ≠ 0)
  exact ⟨TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x hs hν), by simp⟩

/-- Absolutely continuous measures are carried by the support of the reference measure. -/
theorem ae_mem_support_of_absolutelyContinuous (M : TauCeti.MetricMeasureSpace X)
    {ν : Measure X} (hac : ν ≪ M.reference) : ∀ᵐ x ∂ν, x ∈ M.support :=
  mem_ae_iff.mpr (hac M.measure_compl_support)

/-- The support of an absolutely continuous measure lies in the support of the reference. -/
theorem support_subset_of_absolutelyContinuous (M : TauCeti.MetricMeasureSpace X)
    {ν : Measure X} (hac : ν ≪ M.reference) : ν.support ⊆ M.support := by
  intro x hx
  rw [M.mem_support_iff]
  intro U hU
  have hν := (Measure.mem_support_iff_forall x).mp hx U hU
  exact pos_iff_ne_zero.mpr fun h0 ↦ hν.ne' (hac h0)

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Relative Boltzmann entropy between probability measures is nonnegative (Gibbs). -/
theorem boltzmannEntropy_nonneg_of_isProbabilityMeasure (m μ : Measure X)
    [IsProbabilityMeasure m] [IsProbabilityMeasure μ] :
    0 ≤ TauCeti.boltzmannEntropy m μ := by
  rw [← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (μ := μ) (m := m) (by simp)]
  exact EReal.coe_ennreal_nonneg _

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The conditional measure `m[|A]` has density `m(A)⁻¹ 𝟙_A` with respect to `m`. -/
theorem cond_eq_withDensity_indicator (m : Measure X) {A : Set X} (hA : MeasurableSet A)
    (hA0 : m A ≠ 0) (hAt : m A ≠ ∞) :
    m[|A] = m.withDensity
      (fun x ↦ ((A.indicator (fun _ ↦ (m A).toNNReal⁻¹) x : ℝ≥0) : ℝ≥0∞)) := by
  ext s hs
  rw [ProbabilityTheory.cond_apply hA, withDensity_apply _ hs]
  have hfun : (fun x ↦ ((A.indicator (fun _ ↦ (m A).toNNReal⁻¹) x : ℝ≥0) : ℝ≥0∞)) =
      A.indicator (fun _ ↦ (m A)⁻¹) := by
    funext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ENNReal.coe_inv (ENNReal.toNNReal_pos hA0 hAt).ne', ENNReal.coe_toNNReal hAt]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.coe_zero]
  rw [hfun, lintegral_indicator_const hA, Measure.restrict_apply hA]

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Boltzmann entropy of a conditional measure: `Ent(m[|A] | m) = -log m(A)`. -/
theorem boltzmannEntropy_cond (m : Measure X) [IsFiniteMeasure m] {A : Set X}
    (hA : MeasurableSet A) (hA0 : m A ≠ 0) :
    TauCeti.boltzmannEntropy m (m[|A]) = ((-Real.log (m A).toReal : ℝ) : EReal) := by
  have hAt : m A ≠ ∞ := measure_ne_top m A
  set c : ℝ≥0 := (m A).toNNReal⁻¹ with hc
  rw [cond_eq_withDensity_indicator m hA hA0 hAt,
    TauCeti.boltzmannEntropy_withDensity ((measurable_const.indicator hA).aemeasurable)]
  have hfun : (fun x ↦ ((A.indicator (fun _ ↦ c) x : ℝ≥0) : ℝ) *
      Real.log ((A.indicator (fun _ ↦ c) x : ℝ≥0) : ℝ)) =
      A.indicator (fun _ ↦ (c : ℝ) * Real.log c) := by
    funext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  rw [hfun, TauCeti.potentialEnergy_of_integrable ((integrable_const _).indicator hA),
    integral_indicator_const _ hA]
  have hpos : 0 < (m A).toReal := ENNReal.toReal_pos hA0 hAt
  have hcR : (c : ℝ) = ((m A).toReal)⁻¹ := by
    rw [hc, NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal]
  rw [hcR, measureReal_def, smul_eq_mul, Real.log_inv, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul]

omit [CompleteSpace X] in
/-- **Kantorovich-type test-function bound**: for every `1`-Lipschitz `f` integrable against
`μ₀, μ₁ ∈ WassersteinSpace 2 X` and `0 ≤ h`,
`∫ f dμ₀ - ∫ f dμ₁ - h ≤ d_W^{+h}(μ₀, μ₁)`. -/
theorem integral_sub_integral_sub_le_perturbedWassersteinPlus {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hf₀ : Integrable f ((μ₀ : ProbabilityMeasure X) : Measure X))
    (hf₁ : Integrable f ((μ₁ : ProbabilityMeasure X) : Measure X)) :
    ∫ x, f x ∂((μ₀ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((μ₁ : ProbabilityMeasure X) : Measure X) - h ≤
      perturbedWassersteinPlus h ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  have hgm : Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0) :=
    (((continuous_fst.dist continuous_snd).sub continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  have hkey : ENNReal.ofReal (∫ x, f x ∂((μ₀ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((μ₁ : ProbabilityMeasure X) : Measure X) - h) ≤
      perturbedWassersteinEDistPlus h ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
    refine le_iInf₂ fun q hq ↦ ?_
    have : IsProbabilityMeasure q := hq.isProbabilityMeasure
    have hi₀ : Integrable (fun z : X × X ↦ f z.1) q := hq.integrable_comp_fst hf₀
    have hi₁ : Integrable (fun z : X × X ↦ f z.2) q := hq.integrable_comp_snd hf₁
    have hs : Integrable (fun z : X × X ↦ f z.1 - f z.2) q := hi₀.sub hi₁
    have hs' : Integrable (fun z : X × X ↦ f z.1 - f z.2 - h) q := hs.sub (integrable_const h)
    have hF : ∫ z, (f z.1 - f z.2 - h) ∂q =
        ∫ x, f x ∂((μ₀ : ProbabilityMeasure X) : Measure X) -
          ∫ x, f x ∂((μ₁ : ProbabilityMeasure X) : Measure X) - h := by
      rw [integral_sub hs (integrable_const h), integral_sub hi₀ hi₁, integral_const,
        probReal_univ, one_smul, hq.integral_comp_fst hf₀.aestronglyMeasurable,
        hq.integral_comp_snd hf₁.aestronglyMeasurable]
    rw [← hF]
    have hle1 : eLpNorm (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 1 q ≤
        eLpNorm (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 2 q :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have hone : eLpNorm (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 1 q =
        ∫⁻ z, ENNReal.ofReal (max (dist z.1 z.2 - h) 0) ∂q := by
      rw [eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable]
      simp
    by_cases hfin : ∫⁻ z, ENNReal.ofReal (max (dist z.1 z.2 - h) 0) ∂q = ∞
    · rw [hone, hfin, top_le_iff] at hle1
      rw [hle1]
      exact le_top
    · have hG : Integrable (fun z : X × X ↦ max (dist z.1 z.2 - h) 0) q := by
        refine (integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin).congr ?_
        exact Filter.Eventually.of_forall fun z ↦ ENNReal.toReal_ofReal (le_max_right _ _)
      refine le_trans ?_ (hone ▸ hle1)
      calc ENNReal.ofReal (∫ z, (f z.1 - f z.2 - h) ∂q)
          ≤ ENNReal.ofReal (∫ z, max (dist z.1 z.2 - h) 0 ∂q) := by
            refine ENNReal.ofReal_le_ofReal (integral_mono hs' hG fun z ↦ ?_)
            have hlip : f z.1 - f z.2 ≤ dist z.1 z.2 := by
              have h1 := hf.dist_le_mul z.1 z.2
              rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
              exact (le_abs_self _).trans h1
            exact le_max_of_le_left (by linarith)
        _ = ∫⁻ z, ENNReal.ofReal (max (dist z.1 z.2 - h) 0) ∂q :=
            ofReal_integral_eq_lintegral_ofReal hG
              (Filter.Eventually.of_forall fun z ↦ le_max_right _ _)
  exact (ENNReal.ofReal_le_iff_le_toReal (perturbedWassersteinEDistPlus_ne_top hh μ₀ μ₁)).mp hkey

omit [CompleteSpace X] [SecondCountableTopology X] in
/-- A Lipschitz function is integrable against any probability measure carried by a bounded set. -/
theorem integrable_of_lipschitzWith_of_ae_mem {ν : Measure X} [IsProbabilityMeasure ν]
    {s : Set X} (hs : Bornology.IsBounded s) (hν : ∀ᵐ y ∂ν, y ∈ s)
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) : Integrable f ν := by
  obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (by simp : ν Set.univ ≠ 0)
  obtain ⟨R, hR⟩ := hs.subset_closedBall x
  refine Integrable.of_bound hf.continuous.aestronglyMeasurable (|f x| + L * R) ?_
  filter_upwards [hν] with y hy
  have hyR : dist y x ≤ R := Metric.mem_closedBall.mp (hR hy)
  have h1 := hf.dist_le_mul y x
  rw [Real.dist_eq] at h1
  rw [Real.norm_eq_abs]
  have h2 : (L : ℝ) * dist y x ≤ L * R := mul_le_mul_of_nonneg_left hyR L.coe_nonneg
  have h3 : |f y| ≤ |f y - f x| + |f x| := by
    have := abs_add_le (f y - f x) (f x)
    rwa [sub_add_cancel] at this
  linarith

end Helpers

/-! ### 3. Part (1): $h$-Talagrand Inequality -/

section Talagrand

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **$h$-Talagrand inequality, extended-real form** (`[BS:09]` Prop. 6.1): under
`RoughCurv M h K` with `0 ≤ K` on a probability space with bounded support, every
`ν ∈ WassersteinSpace 2 X` with `ν ≪ m` and bounded support satisfies
`(K / 2) d_W^{+h}(ν, m)² ≤ Ent(ν | m)` in `EReal` (trivial when `Ent = ⊤`). -/
theorem rough_talagrand_ereal (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 ≤ K) (hCurv : RoughCurv M h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hbν : Bornology.IsBounded ((ν : ProbabilityMeasure X) : Measure X).support) :
    ((K / 2 * perturbedWassersteinPlus h ((ν : ProbabilityMeasure X) : Measure X)
        M.reference ^ 2 : ℝ) : EReal) ≤
      TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) := by
  set ν' := ((ν : ProbabilityMeasure X) : Measure X)
  by_cases hE : TauCeti.boltzmannEntropy M.reference ν' = ⊤
  · rw [hE]
    exact le_top
  obtain ⟨μ₁, hμ₁⟩ := exists_wassersteinSpace_coe_eq M.reference hbdd
    (ae_mem_support_of_absolutelyContinuous M (Measure.AbsolutelyContinuous.refl _))
  have hEbot : TauCeti.boltzmannEntropy M.reference ν' ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
  set E := (TauCeti.boltzmannEntropy M.reference ν').toReal with hE_def
  have hEeq : TauCeti.boltzmannEntropy M.reference ν' = (E : EReal) :=
    (EReal.coe_toReal hE hEbot).symm
  have hE0 : 0 ≤ E := by
    have := boltzmannEntropy_nonneg_of_isProbabilityMeasure M.reference ν'
    rw [hEeq] at this
    exact EReal.coe_nonneg.mp this
  have hm0 : TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) =
      0 := by
    rw [hμ₁]
    exact TauCeti.boltzmannEntropy_self _
  set d := perturbedWassersteinPlus h ν' M.reference with hd_def
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference := by
    rw [hμ₁]
  have hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    rw [hμ₁, ← TauCeti.MetricMeasureSpace.support_def]
    exact hbdd
  have hkey : ∀ t : ℝ, 0 < t → t < 1 → t * (K / 2 * d ^ 2) ≤ E := by
    intro t ht0 ht1
    obtain ⟨η, -, -, -, hent⟩ := hCurv hac hac₁ hbν hb₁ hE (by rw [hm0]; exact EReal.zero_ne_top)
      t ⟨ht0.le, ht1.le⟩
    have hsigned : perturbedWassersteinSigned K h ν' ((μ₁ : ProbabilityMeasure X) : Measure X) =
        d := by
      rw [perturbedWassersteinSigned, ite_eq_left hK, hμ₁]
    rw [hm0, hEeq, hsigned, mul_zero, add_zero] at hent
    have hη0 := boltzmannEntropy_nonneg_of_isProbabilityMeasure M.reference
      ((η : ProbabilityMeasure X) : Measure X)
    have hcast : ((1 - t : ℝ) : EReal) * (E : EReal) - ((K / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) =
        (((1 - t) * E - K / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) := by
      norm_cast
    have h0 : (0 : EReal) ≤ (((1 - t) * E - K / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) :=
      hη0.trans (hent.trans_eq hcast)
    have h1 : 0 ≤ (1 - t) * E - K / 2 * t * (1 - t) * d ^ 2 := EReal.coe_nonneg.mp h0
    have h2 : 0 ≤ (1 - t) * (E - t * (K / 2 * d ^ 2)) := by linarith
    have h3 := (mul_nonneg_iff_of_pos_left (sub_pos.mpr ht1)).mp h2
    linarith
  have hlim : K / 2 * d ^ 2 ≤ E := v7_talagrand_limit_alg hE0 hkey
  rw [hEeq]
  exact EReal.coe_le_coe_iff.mpr hlim

/-- **$h$-Talagrand inequality** (`thm:BS-B-positive-consequences` (1), `[BS:09]` Prop. 6.1):
under `RoughCurv M h K` (`0 < K`) on a probability space with bounded support, every
`ν ∈ WassersteinSpace 2 X` with `ν ≪ m`, bounded support and finite entropy satisfies
`d_W^{+h}(ν, m) ≤ √(2 Ent(ν | m) / K)`. -/
theorem thm_BS_rough_talagrand (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hCurv : RoughCurv M h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hbν : Bornology.IsBounded ((ν : ProbabilityMeasure X) : Measure X).support)
    (hE : TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) ≠ ⊤) :
    perturbedWassersteinPlus h ((ν : ProbabilityMeasure X) : Measure X) M.reference ≤
      Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference
        ((ν : ProbabilityMeasure X) : Measure X)).toReal / K) := by
  have hT := rough_talagrand_ereal M hbdd hK.le hCurv ν hac hbν
  have hEbot :
      TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  rw [← EReal.coe_toReal hE hEbot, EReal.coe_le_coe_iff] at hT
  have hd0 := perturbedWassersteinPlus_nonneg h ((ν : ProbabilityMeasure X) : Measure X)
    M.reference
  rw [← Real.sqrt_sq hd0]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ hK]
  linarith

/-- **$h$-Talagrand inequality for arbitrary probability measures** (`[BS:09]` Prop. 6.1):
when `M.support` is bounded, finite entropy `Ent(ν | m) ≠ ⊤` automatically forces `ν ≪ m` and
bounded support of `ν`, yielding `d_W^{+h}(ν, m) ≤ √(2 Ent(ν | m) / K)`. -/
theorem thm_BS_rough_talagrand_measure (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hCurv : RoughCurv M h K)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    perturbedWassersteinPlus h ν M.reference ≤
      Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K) := by
  have : ν.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν M.reference
  have hac : ν ≪ M.reference := by
    by_contra hnac
    exact hE (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac)
  obtain ⟨μ, hμ⟩ := exists_wassersteinSpace_coe_eq ν hbdd
    (ae_mem_support_of_absolutelyContinuous M hac)
  have hbμ : Bornology.IsBounded ((μ : ProbabilityMeasure X) : Measure X).support := by
    rw [hμ]
    exact hbdd.subset (support_subset_of_absolutelyContinuous M hac)
  simpa only [hμ] using
    thm_BS_rough_talagrand M hbdd hK hCurv μ (hμ ▸ hac) hbμ (hμ ▸ hE)

end Talagrand

/-! ### 4. Part (3): Bobkov–Götze Exponential Integrability -/

section BobkovGotze

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Bobkov–Götze for `1`-Lipschitz functions**: under `RoughCurv M h K` (`0 < K`, `0 ≤ h`) on a
probability space with bounded support, every `1`-Lipschitz `ψ` and `0 < s` satisfy
`∫ exp(s ψ) dm ≤ exp(s ∫ ψ dm + s² / (2K) + h s)`. -/
theorem rough_lipschitz_mgf_one (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {ψ : X → ℝ} (hψ : LipschitzWith 1 ψ) {s : ℝ} (hs : 0 < s) :
    ∫ x, Real.exp (s * ψ x) ∂M.reference ≤
      Real.exp (s * ∫ x, ψ x ∂M.reference + s ^ 2 / (2 * K) + h * s) := by
  set m := M.reference with hm_def
  have hmS : ∀ᵐ x ∂m, x ∈ M.support :=
    ae_mem_support_of_absolutelyContinuous M (Measure.AbsolutelyContinuous.refl _)
  have hψm : Integrable ψ m := integrable_of_lipschitzWith_of_ae_mem hbdd hmS hψ
  set a := ∫ x, ψ x ∂m with ha_def
  set ψ₀ : X → ℝ := fun x ↦ ψ x - a with hψ₀_def
  have hψ₀ : LipschitzWith 1 ψ₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [ψ₀, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
    rw [← Real.dist_eq]
    simpa using hψ.dist_le_mul x y
  have hψ₀m : Integrable ψ₀ m := hψm.sub (integrable_const a)
  have hψ₀int : ∫ x, ψ₀ x ∂m = 0 := by
    rw [integral_sub hψm (integrable_const a), integral_const, probReal_univ, one_smul, sub_self]
  set F : X → ℝ := fun x ↦ s * ψ₀ x with hF_def
  have hFlip : LipschitzWith (Real.toNNReal s) F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [F, Real.dist_eq, Real.coe_toNNReal _ hs.le]
    rw [← mul_sub, abs_mul, abs_of_pos hs, ← Real.dist_eq]
    have := hψ₀.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    exact mul_le_mul_of_nonneg_left this hs.le
  have hexpLip : ∃ C : ℝ, ∀ᵐ x ∂m, ‖Real.exp (F x)‖ ≤ C := by
    obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : m Set.univ ≠ 0)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
    refine ⟨Real.exp (|F x₀| + s * R), ?_⟩
    filter_upwards [hmS] with y hy
    have hyR : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hR hy)
    have h1 := hFlip.dist_le_mul y x₀
    rw [Real.dist_eq, Real.coe_toNNReal _ hs.le] at h1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h2 : s * dist y x₀ ≤ s * R := mul_le_mul_of_nonneg_left hyR hs.le
    have h3 : F y ≤ |F y - F x₀| + |F x₀| := by
      have := abs_add_le (F y - F x₀) (F x₀)
      rw [sub_add_cancel] at this
      exact (le_abs_self _).trans this
    linarith
  obtain ⟨C, hC⟩ := hexpLip
  have hexpint : Integrable (fun x ↦ Real.exp (F x)) m :=
    Integrable.of_bound (hFlip.continuous.rexp.aestronglyMeasurable) C hC
  set Z := ∫ x, Real.exp (F x) ∂m with hZ_def
  have hZpos : 0 < Z := integral_exp_pos hexpint
  set ν := m.tilted F with hν_def
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexpint
  have hνac : ν ≪ m := tilted_absolutelyContinuous m F
  have hνS : ∀ᵐ x ∂ν, x ∈ M.support := ae_mem_support_of_absolutelyContinuous M hνac
  obtain ⟨μ, hμ⟩ := exists_wassersteinSpace_coe_eq ν hbdd hνS
  obtain ⟨μm, hμm⟩ := exists_wassersteinSpace_coe_eq m hbdd hmS
  have hψ₀ν : Integrable ψ₀ ν := integrable_of_lipschitzWith_of_ae_mem hbdd hνS hψ₀
  have hFν : Integrable F ν := hψ₀ν.const_mul s
  set E := ∫ x, ψ₀ x ∂ν with hE_def
  set H := Real.log Z with hH_def
  -- Entropy of the Gibbs measure: `Ent(ν | m) = s E - H`.
  have hEnt : TauCeti.boltzmannEntropy m ν = ((s * E - H : ℝ) : EReal) := by
    have h1 := TauCeti.boltzmannEntropy_tilted (μ := ν) hexpint hFν
    rw [← hν_def, TauCeti.boltzmannEntropy_self, probReal_univ, one_mul] at h1
    have hFint : ∫ x, F x ∂ν = s * E := integral_const_mul s ψ₀
    rw [hFint] at h1
    have hne_top : TauCeti.boltzmannEntropy m ν ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at h1
      exact EReal.zero_ne_top h1
    have hne_bot : TauCeti.boltzmannEntropy m ν ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
    rw [← EReal.coe_toReal hne_top hne_bot] at h1 ⊢
    have h2 : (0 : ℝ) = (TauCeti.boltzmannEntropy m ν).toReal - s * E + H := by
      exact_mod_cast h1
    congr 1
    linarith
  have hEnt0 : 0 ≤ s * E - H := by
    have := boltzmannEntropy_nonneg_of_isProbabilityMeasure m ν
    rw [hEnt] at this
    exact EReal.coe_nonneg.mp this
  -- Talagrand: `(K / 2) d² ≤ Ent`.
  have hacμ : ((μ : ProbabilityMeasure X) : Measure X) ≪ M.reference := by rw [hμ]; exact hνac
  have hbμ : Bornology.IsBounded ((μ : ProbabilityMeasure X) : Measure X).support := by
    rw [hμ]
    exact hbdd.subset (support_subset_of_absolutelyContinuous M hνac)
  have hT := rough_talagrand_ereal M hbdd hK.le hCurv μ hacμ hbμ
  rw [hμ, hEnt, EReal.coe_le_coe_iff] at hT
  -- Kantorovich test-function bound: `E - h ≤ d`.
  have hKR := integral_sub_integral_sub_le_perturbedWassersteinPlus hh μ μm hψ₀
    (by rw [hμ]; exact hψ₀ν) (by rw [hμm]; exact hψ₀m)
  rw [hμ, hμm, hψ₀int, sub_zero] at hKR
  have hH : H ≤ s * h + s ^ 2 / (2 * K) :=
    v7_bobkov_gotze_alg hK hs (by linarith) hKR hT
  -- Exponentiate.
  have hZle : Z ≤ Real.exp (s * h + s ^ 2 / (2 * K)) := by
    rw [← Real.exp_log hZpos]
    exact Real.exp_le_exp.mpr hH
  have hsplit : ∫ x, Real.exp (s * ψ x) ∂m = Real.exp (s * a) * Z := by
    rw [hZ_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [F, ψ₀]
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  calc Real.exp (s * a) * Z ≤ Real.exp (s * a) * Real.exp (s * h + s ^ 2 / (2 * K)) :=
        mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le
    _ = Real.exp (s * a + s ^ 2 / (2 * K) + h * s) := by
        rw [← Real.exp_add]
        ring_nf

/-- **Bobkov–Götze exponential integrability** (`thm:BS-B-positive-consequences` (3),
`[BS:09]` Thm. 6.3): under `RoughCurv M h K` (`0 < K`, `0 ≤ h`) on a probability space with bounded
support, every `L`-Lipschitz `φ` and `0 < ξ` satisfy
`∫ exp(ξ φ) dm ≤ exp(ξ ∫ φ dm + ξ² L² / (2K) + h ξ L)`. -/
theorem thm_BS_rough_lipschitz_mgf (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {φ : X → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
      Real.exp (ξ * ∫ x, φ x ∂M.reference + ξ ^ 2 / (2 * K) * (L : ℝ) ^ 2 +
        h * ξ * (L : ℝ)) := by
  rcases eq_or_ne L 0 with hL | hL
  · -- `L = 0`: `φ` is constant.
    subst hL
    obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0)
    have hconst : ∀ x, φ x = φ x₀ := fun x ↦ by
      have := hφ.dist_le_mul x x₀
      rw [NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.mp this
    simp only [hconst, integral_const, probReal_univ, one_smul, NNReal.coe_zero]
    simp
  · have hLpos : (0 : ℝ) < L :=
      lt_of_le_of_ne L.coe_nonneg (fun h0 ↦ hL (NNReal.coe_eq_zero.mp h0.symm))
    set ψ : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * φ x with hψ_def
    have hψ : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [ψ, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hLpos), inv_mul_le_iff₀ hLpos,
        ← Real.dist_eq]
      exact hφ.dist_le_mul x y
    have hmain := rough_lipschitz_mgf_one M hbdd hK hh hCurv hψ (mul_pos hξ hLpos)
    have hφψ : ∀ x, ξ * φ x = ξ * L * ψ x := fun x ↦ by
      simp only [ψ]
      field_simp
    have hint : ∫ x, ψ x ∂M.reference = (L : ℝ)⁻¹ * ∫ x, φ x ∂M.reference :=
      integral_const_mul _ _
    simp_rw [hφψ]
    refine hmain.trans_eq ?_
    rw [hint]
    congr 1
    field_simp

/-- Real-constant `L`-Lipschitz formulation of `thm_BS_rough_lipschitz_mgf` (`0 ≤ L`). -/
theorem thm_BS_rough_lipschitz_mgf_real (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {φ : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y : X, |φ x - φ y| ≤ L * dist x y)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
      Real.exp (ξ * ∫ x, φ x ∂M.reference + ξ ^ 2 / (2 * K) * L ^ 2 + h * ξ * L) := by
  have hlip : LipschitzWith (Real.toNNReal L) φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal L hL, Real.dist_eq]
    exact hφ x y
  simpa only [Real.coe_toNNReal L hL] using
    thm_BS_rough_lipschitz_mgf M hbdd hK hh hCurv hlip hξ

end BobkovGotze

/-! ### 5. Part (2): Marton-Type Measure Concentration -/

section Concentration

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Measure concentration** (`thm:BS-B-positive-consequences` (2), `[BS:09]` Prop. 6.2):
under `RoughCurv M h K` (`0 < K`, `0 ≤ h`) on a probability space with bounded support, every
measurable `A` with `m(A) ≥ 1/2` and every `r` satisfy
`1 - m(B_r°(A)) ≤ exp(-(K/2) (r - 2h - √(2 log 2 / K))₊²)`, where
`B_r°(A) = Metric.thickening r A`. -/
theorem thm_BS_rough_concentration (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) (r : ℝ) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤
      Real.exp (-(K / 2) * (max 0 (r - 2 * h - Real.sqrt (2 * Real.log 2 / K))) ^ 2) := by
  set m := M.reference with hm_def
  set S := M.support with hS_def
  have hSmeas : MeasurableSet S := M.isClosed_support.measurableSet
  have hmSc : m Sᶜ = 0 := M.measure_compl_support
  set A' := A ∩ S with hA'_def
  have hA'meas : MeasurableSet A' := hA.inter hSmeas
  have hmA' : m A' = m A := measure_inter_conull hmSc
  have hA'pos : 0 < (m A').toReal := by rw [hmA']; linarith
  have hA'ne : A'.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty, ENNReal.toReal_zero] at hA'pos
    exact lt_irrefl 0 hA'pos
  set B := (Metric.thickening r A')ᶜ ∩ S with hB_def
  have hBmeas : MeasurableSet B :=
    (Metric.isOpen_thickening.measurableSet.compl).inter hSmeas
  have hmB : m B = m (Metric.thickening r A')ᶜ := measure_inter_conull hmSc
  -- Reduce to bounding `m(B)`.
  have hred : 1 - (m (Metric.thickening r A)).toReal ≤ (m B).toReal := by
    rw [hmB, prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hmono : m (Metric.thickening r A') ≤ m (Metric.thickening r A) :=
      measure_mono (Metric.thickening_subset_of_subset r Set.inter_subset_left)
    have := ENNReal.toReal_mono (measure_ne_top m _) hmono
    linarith
  refine hred.trans ?_
  set g := Real.sqrt (2 * Real.log 2 / K) with hg_def
  by_cases hB0 : m B = 0
  · rw [hB0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  by_cases hgap : r - 2 * h - g ≤ 0
  · rw [max_eq_left hgap]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  push Not at hgap
  rw [max_eq_right hgap.le]
  -- Conditional laws `ν_A = m[|A']`, `ν_B = m[|B]`.
  have hBS : B ⊆ S := Set.inter_subset_right
  have hA'S : A' ⊆ S := Set.inter_subset_right
  have hmA'0 : m A' ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hA'pos
    exact lt_irrefl 0 hA'pos
  have : IsProbabilityMeasure (m[|A']) := cond_isProbabilityMeasure hmA'0
  have : IsProbabilityMeasure (m[|B]) := cond_isProbabilityMeasure hB0
  obtain ⟨νA, hνA⟩ := exists_wassersteinSpace_coe_eq (m[|A']) (hbdd.subset hA'S)
    (ae_cond_mem hA'meas)
  obtain ⟨νB, hνB⟩ := exists_wassersteinSpace_coe_eq (m[|B]) (hbdd.subset hBS)
    (ae_cond_mem hBmeas)
  have hmS : ∀ᵐ x ∂m, x ∈ S :=
    ae_mem_support_of_absolutelyContinuous M (Measure.AbsolutelyContinuous.refl _)
  obtain ⟨μm, hμm⟩ := exists_wassersteinSpace_coe_eq m hbdd hmS
  have hacA : ((νA : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνA]; exact cond_absolutelyContinuous
  have hacB : ((νB : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνB]; exact cond_absolutelyContinuous
  have hbA : Bornology.IsBounded ((νA : ProbabilityMeasure X) : Measure X).support :=
    hbdd.subset (support_subset_of_absolutelyContinuous M hacA)
  have hbB : Bornology.IsBounded ((νB : ProbabilityMeasure X) : Measure X).support :=
    hbdd.subset (support_subset_of_absolutelyContinuous M hacB)
  -- Talagrand bounds.
  have hTA := rough_talagrand_ereal M hbdd hK.le hCurv νA hacA hbA
  have hTB := rough_talagrand_ereal M hbdd hK.le hCurv νB hacB hbB
  rw [hνA, boltzmannEntropy_cond m hA'meas hmA'0, EReal.coe_le_coe_iff] at hTA
  rw [hνB, boltzmannEntropy_cond m hBmeas hB0, EReal.coe_le_coe_iff] at hTB
  set dA := perturbedWassersteinPlus h (m[|A']) m with hdA_def
  set dB := perturbedWassersteinPlus h (m[|B]) m with hdB_def
  have hdA0 : 0 ≤ dA := perturbedWassersteinPlus_nonneg _ _ _
  have hdB0 : 0 ≤ dB := perturbedWassersteinPlus_nonneg _ _ _
  -- `dA ≤ √(2 log 2 / K)` since `-log m(A') ≤ log 2`.
  have hlogA : -Real.log (m A').toReal ≤ Real.log 2 := by
    rw [neg_le, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [hmA']
    rw [hmA'] at hA'pos
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hA2
  have hdA : dA ≤ g := by
    rw [hg_def, ← Real.sqrt_sq hdA0]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hK]
    linarith
  -- Test function `f = d(·, A')`.
  set f : X → ℝ := fun x ↦ Metric.infDist x A' with hf_def
  have hf : LipschitzWith 1 f := Metric.lipschitz_infDist_pt A'
  have hfA : ∀ᵐ x ∂((νA : ProbabilityMeasure X) : Measure X), f x = 0 := by
    rw [hνA]
    filter_upwards [ae_cond_mem hA'meas] with x hx
    exact Metric.infDist_zero_of_mem hx
  have hfB : ∀ᵐ x ∂((νB : ProbabilityMeasure X) : Measure X), r ≤ f x := by
    rw [hνB]
    filter_upwards [ae_cond_mem hBmeas] with x hx
    have hx' : x ∉ Metric.thickening r A' := hx.1
    rw [Metric.mem_thickening_iff_infDist_lt hA'ne, not_lt] at hx'
    exact hx'
  have hiA : Integrable f ((νA : ProbabilityMeasure X) : Measure X) :=
    integrable_of_lipschitzWith_of_ae_mem hbdd
      (ae_mem_support_of_absolutelyContinuous M hacA) hf
  have hiB : Integrable f ((νB : ProbabilityMeasure X) : Measure X) :=
    integrable_of_lipschitzWith_of_ae_mem hbdd
      (ae_mem_support_of_absolutelyContinuous M hacB) hf
  have him : Integrable f ((μm : ProbabilityMeasure X) : Measure X) := by
    rw [hμm]
    exact integrable_of_lipschitzWith_of_ae_mem hbdd hmS hf
  have hfneg : LipschitzWith 1 (fun x ↦ -f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    exact hf.dist_le_mul x y
  have hKA := integral_sub_integral_sub_le_perturbedWassersteinPlus hh νA μm hfneg
    hiA.neg him.neg
  have hKB := integral_sub_integral_sub_le_perturbedWassersteinPlus hh νB μm hf hiB him
  rw [hμm, hνA, integral_neg, integral_neg] at hKA
  rw [hμm, hνB] at hKB
  have hIA : ∫ x, f x ∂(m[|A']) = 0 := by
    rw [← hνA]
    rw [integral_congr_ae hfA, integral_zero]
  have hIB : r ≤ ∫ x, f x ∂(m[|B]) := by
    rw [← hνB]
    have := integral_mono_ae (integrable_const r) hiB hfB
    rwa [integral_const, probReal_univ, one_smul] at this
  rw [hIA] at hKA
  -- Combine: `r - 2h - g ≤ dB`.
  have hgapB : r - 2 * h - g ≤ dB := by linarith
  have hsq : (r - 2 * h - g) ^ 2 ≤ dB ^ 2 := pow_le_pow_left₀ hgap.le hgapB 2
  have hBpos : 0 < (m B).toReal := ENNReal.toReal_pos hB0 (measure_ne_top m B)
  have hlogB : Real.log (m B).toReal ≤ -(K / 2) * (r - 2 * h - g) ^ 2 := by nlinarith
  calc (m B).toReal = Real.exp (Real.log (m B).toReal) := (Real.exp_log hBpos).symm
    _ ≤ Real.exp (-(K / 2) * (r - 2 * h - g) ^ 2) := Real.exp_le_exp.mpr hlogB

/-- **Gaussian concentration specialization** (`thm:BS-B-positive-consequences` (2)): for
`r ≥ 2√(2 log 2 / K) + 4h`, `1 - m(B_r°(A)) ≤ exp(-K r² / 8)`. -/
theorem thm_BS_rough_concentration_gaussian (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) {r : ℝ}
    (hr : 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤ Real.exp (-K * r ^ 2 / 8) :=
  (thm_BS_rough_concentration M hbdd hK hh hCurv hA hA2 r).trans
    (Real.exp_le_exp.mpr (v7_marton_gauss_alg hK hh (Real.sqrt_nonneg _) hr))

/-- Closed-thickening corollary of `thm_BS_rough_concentration` (`Metric.cthickening r A`). -/
theorem thm_BS_rough_concentration_cthickening (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) (r : ℝ) :
    1 - (M.reference (Metric.cthickening r A)).toReal ≤
      Real.exp (-(K / 2) * (max 0 (r - 2 * h - Real.sqrt (2 * Real.log 2 / K))) ^ 2) := by
  have hle : (M.reference (Metric.thickening r A)).toReal ≤
      (M.reference (Metric.cthickening r A)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.thickening_subset_cthickening r A))
  exact (sub_le_sub_left hle 1).trans (thm_BS_rough_concentration M hbdd hK hh hCurv hA hA2 r)

/-- Concentration function $\alpha_{(M, d, m)}(r) := \sup\{1 - m(B_r^\circ(A)) :
A \text{ measurable},\ m(A) \ge 1/2\}$ (V7 L714–716). -/
def roughConcentrationFn (M : TauCeti.MetricMeasureSpace X) (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ A : Set X, MeasurableSet A ∧ 1 / 2 ≤ (M.reference A).toReal ∧
    x = 1 - (M.reference (Metric.thickening r A)).toReal}

/-- Gaussian bound $\alpha_{(M, d, m)}(r) \le e^{-K r^2 / 8}$ for
$r \ge 2\sqrt{(2/K)\log 2} + 4h$ (V7 L717). -/
theorem roughConcentrationFn_le_exp (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hbdd : Bornology.IsBounded M.support)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurv M h K) {r : ℝ}
    (hr : 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r) :
    roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / 8) := by
  refine csSup_le ?_ ?_
  · refine ⟨1 - (M.reference (Metric.thickening r Set.univ)).toReal,
      Set.univ, MeasurableSet.univ, ?_, rfl⟩
    rw [measure_univ, ENNReal.toReal_one]
    norm_num
  · rintro _ ⟨A, hA, hA2, rfl⟩
    exact thm_BS_rough_concentration_gaussian M hbdd hK hh hCurv hA hA2 hr

end Concentration

/-! ### 6. Part (4): Bonciocat's Rough Brunn–Minkowski Inequality -/

-- tier: T0
theorem v7_strong_defect_nonneg {t a b w : ℝ} (ht0 : 0 ≤ t)
    (hab : |w - a| ≤ b) (hb : 0 ≤ b) :
    0 ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * w ^ 2 := by
  have hab_sq : (w - a) ^ 2 ≤ b ^ 2 := by
    have h1 := sq_abs (w - a)
    nlinarith [abs_nonneg (w - a)]
  have hid : (a - t * w) ^ 2 + t * (1 - t) * w ^ 2 = (1 - t) * a ^ 2 + t * (w - a) ^ 2 := by
    ring
  nlinarith [mul_le_mul_of_nonneg_left hab_sq ht0, sq_nonneg (a - t * w)]

-- tier: T0
theorem v7_bm_budget_le {t W₀ W₁ W h δ : ℝ}
    (hs : (1 - t) * W₀ ^ 2 + t * W₁ ^ 2 ≤ t * (1 - t) * W ^ 2 + h ^ 2) :
    (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ) - t * (1 - t) * W ^ 2 ≤ h ^ 2 + δ := by
  nlinarith

section BrunnMinkowski

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- The closed rough midpoint set
$A_t^\zeta(A_0, A_1) = \{y : \exists (x_0, x_1) \in A_0 \times A_1,\ (1 - t) d(x_0, y)^2 +
t d(y, x_1)^2 \le t(1 - t) d(x_0, x_1)^2 + \zeta^2\}$ (V7 L734–737). -/
def roughIntermediateSet (t ζ : ℝ) (A₀ A₁ : Set X) : Set X :=
  {y | ∃ x₀ ∈ A₀, ∃ x₁ ∈ A₁,
    (1 - t) * dist x₀ y ^ 2 + t * dist y x₁ ^ 2 ≤ t * (1 - t) * dist x₀ x₁ ^ 2 + ζ ^ 2}

/-- The rough set distance $\Theta_h(A_0, A_1)$ (V7 L727–732): the infimum of $(d - h)_+$ over
$A_0 \times A_1$ if $K \ge 0$, and the supremum of $d + h$ if $K < 0$. -/
def roughThetaSet (K h : ℝ) (A₀ A₁ : Set X) : ℝ :=
  if 0 ≤ K then sInf ((fun p : X × X ↦ max (dist p.1 p.2 - h) 0) '' (A₀ ×ˢ A₁))
  else sSup ((fun p : X × X ↦ dist p.1 p.2 + h) '' (A₀ ×ˢ A₁))

omit [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- For compact `A₀, A₁`, the rough midpoint set `A_t^ζ(A₀, A₁)` is closed. -/
theorem isClosed_roughIntermediateSet {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (t ζ : ℝ) : IsClosed (roughIntermediateSet t ζ A₀ A₁) := by
  have : CompactSpace ↥(A₀ ×ˢ A₁) := isCompact_iff_compactSpace.mp (hA₀.prod hA₁)
  have c1 : Continuous fun q : ↥(A₀ ×ˢ A₁) × X ↦ q.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have c2 : Continuous fun q : ↥(A₀ ×ˢ A₁) × X ↦ q.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have c3 : Continuous fun q : ↥(A₀ ×ˢ A₁) × X ↦ q.2 := continuous_snd
  have hC : IsClosed {q : ↥(A₀ ×ˢ A₁) × X |
      (1 - t) * dist q.1.1.1 q.2 ^ 2 + t * dist q.2 q.1.1.2 ^ 2 ≤
        t * (1 - t) * dist q.1.1.1 q.1.1.2 ^ 2 + ζ ^ 2} :=
    isClosed_le ((continuous_const.mul ((c1.dist c3).pow 2)).add
        (continuous_const.mul ((c3.dist c2).pow 2)))
      ((continuous_const.mul ((c1.dist c2).pow 2)).add continuous_const)
  have heq : roughIntermediateSet t ζ A₀ A₁ = Prod.snd '' {q : ↥(A₀ ×ˢ A₁) × X |
      (1 - t) * dist q.1.1.1 q.2 ^ 2 + t * dist q.2 q.1.1.2 ^ 2 ≤
        t * (1 - t) * dist q.1.1.1 q.1.1.2 ^ 2 + ζ ^ 2} := by
    ext y
    constructor
    · rintro ⟨x₀, hx₀, x₁, hx₁, hle⟩
      exact ⟨(⟨(x₀, x₁), hx₀, hx₁⟩, y), hle, rfl⟩
    · rintro ⟨⟨⟨⟨x₀, x₁⟩, hx₀, hx₁⟩, y'⟩, hq, rfl⟩
      exact ⟨x₀, hx₀, x₁, hx₁, hq⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ hC

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- A measure vanishing off a closed set is supported in it. -/
theorem support_subset_of_measure_compl_eq_zero {ν : Measure X} {A : Set X}
    (hA : IsClosed A) (h : ν Aᶜ = 0) : ν.support ⊆ A := by
  intro x hx
  by_contra hxA
  have := (Measure.mem_support_iff_forall x).mp hx Aᶜ (hA.isOpen_compl.mem_nhds hxA)
  rw [h] at this
  exact lt_irrefl 0 this

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The density of a conditional measure is `m(A)⁻¹` almost everywhere on `A`. -/
theorem ae_rnDeriv_cond_eq (m : Measure X) [IsFiniteMeasure m] {A : Set X}
    (hA : MeasurableSet A) (hA0 : m A ≠ 0) :
    ∀ᵐ x ∂(m[|A]), (m[|A]).rnDeriv m x = (m A)⁻¹ := by
  have hAt : m A ≠ ∞ := measure_ne_top m A
  have hmeas : Measurable fun x ↦
      ((A.indicator (fun _ ↦ (m A).toNNReal⁻¹) x : ℝ≥0) : ℝ≥0∞) :=
    (measurable_const.indicator hA).coe_nnreal_ennreal
  have h1 : (m[|A]).rnDeriv m =ᵐ[m] fun x ↦
      ((A.indicator (fun _ ↦ (m A).toNNReal⁻¹) x : ℝ≥0) : ℝ≥0∞) := by
    rw [cond_eq_withDensity_indicator m hA hA0 hAt]
    exact Measure.rnDeriv_withDensity m hmeas
  filter_upwards [cond_absolutelyContinuous.ae_le h1, ae_cond_mem hA] with x hx hxA
  rw [hx, Set.indicator_of_mem hxA, ENNReal.coe_inv (ENNReal.toNNReal_pos hA0 hAt).ne',
    ENNReal.coe_toNNReal hAt]

omit [CompleteSpace X] in
/-- `‖d‖_{L²(q)} = (∫⁻ d² dq)^{1/2}` for the ground distance on `X × X`. -/
theorem eLpNorm_edist_two_eq (q : Measure (X × X)) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 q =
      (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q) ^ (1 / 2 : ℝ) := by
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
    measurable_edist.aemeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 2
  funext z
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]

/-- `W₂(μ, ν)² ≤ ∫⁻ d² dq` for every coupling `q` of `μ, ν ∈ WassersteinSpace 2 X`. -/
theorem ofReal_dist_sq_le_lintegral {μ ν : TauCeti.WassersteinSpace 2 X} {q : Measure (X × X)}
    (hq : TauCeti.IsCoupling q ((μ : ProbabilityMeasure X) : Measure X)
      ((ν : ProbabilityMeasure X) : Measure X)) :
    ENNReal.ofReal (dist μ ν ^ 2) ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q := by
  have hW : TauCeti.wassersteinEDist 2 ((μ : ProbabilityMeasure X) : Measure X)
      ((ν : ProbabilityMeasure X) : Measure X) = ENNReal.ofReal (dist μ ν) := by
    rw [TauCeti.WassersteinSpace.dist_def,
      ENNReal.ofReal_toReal (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)]
  have h1 := TauCeti.wassersteinEDist_le hq 2
  rw [hW, eLpNorm_edist_two_eq] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (zero_le_two : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two] at h2

/-- Near-optimal couplings: for every `0 < δ` there is a coupling with
`∫⁻ d² dq < W₂(μ, ν)² + δ`. -/
theorem exists_isCoupling_lintegral_lt (μ ν : TauCeti.WassersteinSpace 2 X) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ q : Measure (X × X), TauCeti.IsCoupling q ((μ : ProbabilityMeasure X) : Measure X)
        ((ν : ProbabilityMeasure X) : Measure X) ∧
      ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q < ENNReal.ofReal (dist μ ν ^ 2 + δ) := by
  by_contra hne
  push Not at hne
  have hW : TauCeti.wassersteinEDist 2 ((μ : ProbabilityMeasure X) : Measure X)
      ((ν : ProbabilityMeasure X) : Measure X) = ENNReal.ofReal (dist μ ν) := by
    rw [TauCeti.WassersteinSpace.dist_def,
      ENNReal.ofReal_toReal (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)]
  have hle : ENNReal.ofReal (dist μ ν ^ 2 + δ) ^ (1 / 2 : ℝ) ≤
      TauCeti.wassersteinEDist 2 ((μ : ProbabilityMeasure X) : Measure X)
        ((ν : ProbabilityMeasure X) : Measure X) := by
    refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
    rw [eLpNorm_edist_two_eq]
    exact ENNReal.rpow_le_rpow (hne q hq) (by norm_num)
  rw [hW, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hle
  have hlt : dist μ ν < Real.sqrt (dist μ ν ^ 2 + δ) :=
    (Real.lt_sqrt dist_nonneg).mpr (by linarith)
  linarith

/-- **Markov step of the rough Brunn–Minkowski inequality** (V7 L756–762): if `η` is a strong
`h`-rough `t`-intermediate point between `μ₀, μ₁` carried by compact `A₀, A₁`, then
`η(X ∖ A_t^ζ(A₀, A₁)) ≤ (h / ζ)²`, by gluing near-optimal couplings and sending `ε ↓ 0`. -/
theorem measure_compl_roughIntermediateSet_le {μ₀ μ₁ η : TauCeti.WassersteinSpace 2 X}
    {h t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hζ : 0 < ζ) {A₀ A₁ : Set X}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (h₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) A₀ᶜ = 0)
    (h₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) A₁ᶜ = 0)
    (hs : IsStrongRoughIntermediate h μ₀ μ₁ t η) :
    ((η : ProbabilityMeasure X) : Measure X) (roughIntermediateSet t ζ A₀ A₁)ᶜ ≤
      ENNReal.ofReal ((h / ζ) ^ 2) := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  set ηm := ((η : ProbabilityMeasure X) : Measure X)
  set A := roughIntermediateSet t ζ A₀ A₁ with hA_def
  have hAmeas : MeasurableSet A := (isClosed_roughIntermediateSet hA₀ hA₁ t ζ).measurableSet
  have hζ2 : 0 < ζ ^ 2 := by positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hmain : ∀ δ : ℝ, 0 < δ → ηm Aᶜ ≤ ENNReal.ofReal ((h ^ 2 + δ) / ζ ^ 2) := by
    intro δ hδ
    obtain ⟨q₀, hq₀, hq₀lt⟩ := exists_isCoupling_lintegral_lt μ₀ η hδ
    obtain ⟨q₁, hq₁, hq₁lt⟩ := exists_isCoupling_lintegral_lt η μ₁ hδ
    have : IsProbabilityMeasure q₁ := hq₁.isProbabilityMeasure
    obtain ⟨γ, hγ₀, hγ₁⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right
      (π := q₀) (σ := q₁) (by rw [hq₀.snd_eq, hq₁.fst_eq])
    have hm_id_fst : Measurable (Prod.map (id : X → X) (Prod.fst : X × X → X)) :=
      measurable_id.prodMap measurable_fst
    have hγ1 : γ.map (fun p : X × X × X ↦ p.1) = ν₀ := by
      have : (fun p : X × X × X ↦ p.1) = Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_fst hm_id_fst, hγ₀]
      exact hq₀.fst_eq
    have hγ2 : γ.map (fun p : X × X × X ↦ p.2.1) = ηm := by
      have : (fun p : X × X × X ↦ p.2.1) = Prod.snd ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_snd hm_id_fst, hγ₀]
      exact hq₀.snd_eq
    have hγ3 : γ.map (fun p : X × X × X ↦ p.2.2) = ν₁ := by
      have : (fun p : X × X × X ↦ p.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map measurable_snd measurable_snd]
      change γ.snd.map Prod.snd = ν₁
      rw [hγ₁]
      exact hq₁.snd_eq
    have : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      have h1 := congrArg (fun μ : Measure X ↦ μ Set.univ) hγ1
      change (γ.map fun p : X × X × X ↦ p.1) Set.univ = ν₀ Set.univ at h1
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
      exact h1.trans measure_univ
    have hg13 : Measurable fun p : X × X × X ↦ (p.1, p.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hq₀₁ : TauCeti.IsCoupling (γ.map fun p : X × X × X ↦ (p.1, p.2.2)) ν₀ ν₁ := by
      refine ⟨?_, ?_⟩
      · change (γ.map fun p : X × X × X ↦ (p.1, p.2.2)).map Prod.fst = ν₀
        rw [Measure.map_map measurable_fst hg13]
        exact hγ1
      · change (γ.map fun p : X × X × X ↦ (p.1, p.2.2)).map Prod.snd = ν₁
        rw [Measure.map_map measurable_snd hg13]
        exact hγ3
    -- Measurability of the three costs.
    have hc01 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.1 p.2.1 ^ 2) :=
      ((continuous_fst.dist (continuous_fst.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hc12 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) :=
      (((continuous_fst.comp continuous_snd).dist
        (continuous_snd.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hc02 : Measurable fun p : X × X × X ↦ ENNReal.ofReal (dist p.1 p.2.2 ^ 2) :=
      ((continuous_fst.dist (continuous_snd.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    have hcd : Measurable fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2) :=
      ((continuous_fst.dist continuous_snd).pow 2).measurable.ennreal_ofReal
    have hIa : ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.1 ^ 2) ∂γ =
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₀ := by
      rw [← hγ₀, lintegral_map hcd hm_id_fst]
      rfl
    have hIb : ∫⁻ p, ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) ∂γ =
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₁ := by
      rw [← hγ₁]
      change _ = ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂(γ.map Prod.snd)
      rw [lintegral_map hcd measurable_snd]
    have hIc : ENNReal.ofReal (dist μ₀ μ₁ ^ 2) ≤
        ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.2 ^ 2) ∂γ := by
      have := ofReal_dist_sq_le_lintegral hq₀₁
      rwa [lintegral_map hcd hg13] at this
    -- The defect `Φ ≥ 0` and the pointwise identity `Φ + c = a + b`.
    set Φ : X × X × X → ℝ := fun p ↦ (1 - t) * dist p.1 p.2.1 ^ 2 + t * dist p.2.1 p.2.2 ^ 2 -
      t * (1 - t) * dist p.1 p.2.2 ^ 2 with hΦ_def
    have hΦ0 : ∀ p, 0 ≤ Φ p := by
      intro p
      refine v7_strong_defect_nonneg ht.1 ?_ dist_nonneg
      rw [abs_sub_le_iff]
      constructor
      · have := dist_triangle p.1 p.2.1 p.2.2
        linarith
      · have := dist_triangle p.1 p.2.2 p.2.1
        rw [dist_comm p.2.2 p.2.1] at this
        linarith
    have hΦm : Measurable fun p ↦ ENNReal.ofReal (Φ p) := by
      refine Measurable.ennreal_ofReal ?_
      exact (((continuous_const.mul ((continuous_fst.dist
        (continuous_fst.comp continuous_snd)).pow 2)).add (continuous_const.mul
          (((continuous_fst.comp continuous_snd).dist
            (continuous_snd.comp continuous_snd)).pow 2))).sub
        (continuous_const.mul ((continuous_fst.dist
          (continuous_snd.comp continuous_snd)).pow 2))).measurable
    have hpt : ∀ p : X × X × X, ENNReal.ofReal (1 - t) * ENNReal.ofReal (dist p.1 p.2.1 ^ 2) +
        ENNReal.ofReal t * ENNReal.ofReal (dist p.2.1 p.2.2 ^ 2) =
        ENNReal.ofReal (Φ p) +
          ENNReal.ofReal (t * (1 - t)) * ENNReal.ofReal (dist p.1 p.2.2 ^ 2) := by
      intro p
      rw [← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_mul ht.1,
        ← ENNReal.ofReal_mul (mul_nonneg ht.1 ht'),
        ← ENNReal.ofReal_add (mul_nonneg ht' (sq_nonneg _)) (mul_nonneg ht.1 (sq_nonneg _)),
        ← ENNReal.ofReal_add (hΦ0 p) (mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg _))]
      congr 1
      simp only [Φ]
      ring
    have hint := lintegral_congr (μ := γ) hpt
    rw [lintegral_add_left (hc01.const_mul _), lintegral_add_left hΦm,
      lintegral_const_mul _ hc01, lintegral_const_mul _ hc12, lintegral_const_mul _ hc02,
      hIa, hIb] at hint
    set W₀ := dist μ₀ η
    set W₁ := dist η μ₁
    set W := dist μ₀ μ₁
    set R := (1 - t) * (W₀ ^ 2 + δ) + t * (W₁ ^ 2 + δ) with hR_def
    have hab : ENNReal.ofReal (1 - t) * ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₀ +
        ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂q₁ ≤ ENNReal.ofReal R := by
      rw [hR_def, ENNReal.ofReal_add (mul_nonneg ht' (by positivity))
        (mul_nonneg ht.1 (by positivity)), ENNReal.ofReal_mul ht', ENNReal.ofReal_mul ht.1]
      gcongr
    have hX : ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ + ENNReal.ofReal (t * (1 - t) * W ^ 2) ≤
        ENNReal.ofReal R := by
      calc ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ + ENNReal.ofReal (t * (1 - t) * W ^ 2)
          ≤ ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ +
              ENNReal.ofReal (t * (1 - t)) * ∫⁻ p, ENNReal.ofReal (dist p.1 p.2.2 ^ 2) ∂γ := by
            rw [ENNReal.ofReal_mul (mul_nonneg ht.1 ht')]
            gcongr
        _ = _ := hint.symm
        _ ≤ ENNReal.ofReal R := hab
    have hXle : ∫⁻ p, ENNReal.ofReal (Φ p) ∂γ ≤ ENNReal.ofReal (h ^ 2 + δ) := by
      have h1 := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hX
      rw [← ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg _))] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (v7_bm_budget_le hs))
    -- Markov's inequality on the glued plan.
    have hmarkov :=
      mul_meas_ge_le_lintegral₀ (μ := γ) hΦm.aemeasurable (ENNReal.ofReal (ζ ^ 2))
    have hae0 : ∀ᵐ p ∂γ, p.1 ∈ A₀ := by
      have : γ ((fun p : X × X × X ↦ p.1) ⁻¹' A₀ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst hA₀.isClosed.measurableSet.compl, hγ1]
        exact h₀
      exact mem_ae_iff.mpr this
    have hae1 : ∀ᵐ p ∂γ, p.2.2 ∈ A₁ := by
      have h3 : (γ.map (Prod.snd ∘ Prod.snd)) A₁ᶜ = 0 := by
        change (γ.map fun p : X × X × X ↦ p.2.2) A₁ᶜ = 0
        rw [hγ3]
        exact h₁
      rw [Measure.map_apply (measurable_snd.comp measurable_snd)
        hA₁.isClosed.measurableSet.compl] at h3
      exact mem_ae_iff.mpr h3
    have hsub : (fun p : X × X × X ↦ p.2.1) ⁻¹' Aᶜ ≤ᵐ[γ]
        {p | ENNReal.ofReal (ζ ^ 2) ≤ ENNReal.ofReal (Φ p)} := by
      filter_upwards [hae0, hae1] with p hp0 hp1 hpA
      simp only [Set.mem_preimage, Set.mem_compl_iff] at hpA
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      exact hpA ⟨p.1, hp0, p.2.2, hp1, by simp only [Φ] at hlt; linarith⟩
    have hηA : ηm Aᶜ = γ ((fun p : X × X × X ↦ p.2.1) ⁻¹' Aᶜ) := by
      rw [← hγ2]
      exact Measure.map_apply (measurable_fst.comp measurable_snd) hAmeas.compl
    have hfin : ENNReal.ofReal (ζ ^ 2) * ηm Aᶜ ≤ ENNReal.ofReal (h ^ 2 + δ) := by
      rw [hηA]
      exact (mul_le_mul_of_nonneg_left (measure_mono_ae hsub) zero_le).trans
        (hmarkov.trans hXle)
    rw [ENNReal.ofReal_div_of_pos hζ2, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hζ2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hfin
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h1 := hmain ((ε : ℝ) * ζ ^ 2) (by positivity)
  have h2 : (h ^ 2 + ε * ζ ^ 2) / ζ ^ 2 = (h / ζ) ^ 2 + ε := by
    field_simp
  rw [h2, ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1
  exact h1

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- **Hölder split of the Rényi integral**: for `N' > 1`, a probability law `η`, a probability
reference `m` and a measurable set `A`,
`∫⁻ ρ^{1-1/N'} dm ≤ m(A)^{1/N'} η(A)^{1-1/N'} + m(Aᶜ)^{1/N'} η(Aᶜ)^{1-1/N'}`. -/
theorem lintegral_rnDeriv_rpow_le_split (m η : Measure X) {N' : ℝ} (hN' : 1 < N')
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ x, η.rnDeriv m x ^ (1 - N'⁻¹) ∂m ≤
      m A ^ N'⁻¹ * η A ^ (1 - N'⁻¹) + m Aᶜ ^ N'⁻¹ * η Aᶜ ^ (1 - N'⁻¹) := by
  have hpq := (Real.HolderConjugate.conjExponent hN').symm
  set p := N'.conjExponent
  have hp : p⁻¹ = 1 - N'⁻¹ := eq_sub_of_add_eq hpq.inv_add_inv_eq_one
  have hqp : (1 - N'⁻¹) * p = 1 := by rw [← hp, inv_mul_cancel₀ hpq.ne_zero]
  have hN0 : 0 < N' := one_pos.trans hN'
  have hq0 : 0 ≤ 1 - N'⁻¹ := (sub_pos.2 (inv_lt_one_of_one_lt₀ hN')).le
  have hpiece : ∀ S : Set X, MeasurableSet S →
      ∫⁻ x in S, η.rnDeriv m x ^ (1 - N'⁻¹) ∂m ≤ m S ^ N'⁻¹ * η S ^ (1 - N'⁻¹) := by
    intro S hS
    calc ∫⁻ x in S, η.rnDeriv m x ^ (1 - N'⁻¹) ∂m
        = ∫⁻ x in S, ((fun x ↦ η.rnDeriv m x ^ (1 - N'⁻¹)) * (1 : X → ℝ≥0∞)) x ∂m := by
          simp
      _ ≤ (∫⁻ x in S, (η.rnDeriv m x ^ (1 - N'⁻¹)) ^ p ∂m) ^ (1 / p) *
            (∫⁻ x in S, (1 : X → ℝ≥0∞) x ^ N' ∂m) ^ (1 / N') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
            ((Measure.measurable_rnDeriv η m).pow_const _).aemeasurable aemeasurable_one
      _ = (∫⁻ x in S, η.rnDeriv m x ∂m) ^ (1 - N'⁻¹) * m S ^ N'⁻¹ := by
          simp only [← ENNReal.rpow_mul, hqp, ENNReal.rpow_one, Pi.one_apply, ENNReal.one_rpow,
            lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul,
            one_div, hp]
      _ ≤ η S ^ (1 - N'⁻¹) * m S ^ N'⁻¹ := by
          gcongr
          exact Measure.setLIntegral_rnDeriv_le S
      _ = m S ^ N'⁻¹ * η S ^ (1 - N'⁻¹) := mul_comm _ _
  rw [← lintegral_add_compl _ hA]
  exact add_le_add (hpiece A hA) (hpiece Aᶜ hA.compl)

/-- **Rough Brunn–Minkowski inequality** (`thm:BS-B-positive-consequences` (4), Bonciocat 2014,
Thm. 4.3, V7 L723–743 & L754–763): if `m(M) = 1` and `(M, d, m)` satisfies strong
`h-CD^s(K, N)` (`0 ≤ h`, `K ∈ ℝ`, `1 ≤ N`), then for compact `A₀, A₁` with positive mass,
`t ∈ [0, 1]`, `N' ≥ N` and `ζ > h`,
`τ^{(1-t)}_{K,N'}(Θ_h) m(A₀)^{1/N'} + τ^{(t)}_{K,N'}(Θ_h) m(A₁)^{1/N'} ≤
  m(A_t^ζ)^{1/N'} + (h/ζ)^{2(1-1/N')}`. -/
theorem thm_Bonciocat_rough_brunn_minkowski (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] {h K N : ℝ} (hh : 0 ≤ h) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N) {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : M.reference A₀ ≠ 0) (hm₁ : M.reference A₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {N' : ℝ} (hN' : N ≤ N') {ζ : ℝ} (hζ : h < ζ) :
    TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h A₀ A₁) * M.reference A₀ ^ N'⁻¹ +
        TauCeti.distortionTau K N' t (roughThetaSet K h A₀ A₁) * M.reference A₁ ^ N'⁻¹ ≤
      M.reference (roughIntermediateSet t ζ A₀ A₁) ^ N'⁻¹ +
        ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) := by
  set m := M.reference with hm_def
  have hN'1 : 1 ≤ N' := hN.trans hN'
  have hN'0 : 0 < N' := one_pos.trans_le hN'1
  have hζ0 : 0 < ζ := lt_of_le_of_lt hh hζ
  have hA₀m : MeasurableSet A₀ := hA₀.isClosed.measurableSet
  have hA₁m : MeasurableSet A₁ := hA₁.isClosed.measurableSet
  have : IsProbabilityMeasure (m[|A₀]) := cond_isProbabilityMeasure hm₀
  have : IsProbabilityMeasure (m[|A₁]) := cond_isProbabilityMeasure hm₁
  obtain ⟨μ₀, hμ₀⟩ := exists_wassersteinSpace_coe_eq (m[|A₀]) hA₀.isBounded (ae_cond_mem hA₀m)
  obtain ⟨μ₁, hμ₁⟩ := exists_wassersteinSpace_coe_eq (m[|A₁]) hA₁.isBounded (ae_cond_mem hA₁m)
  have hc₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) A₀ᶜ = 0 := by
    rw [hμ₀]; exact (mem_ae_iff.mp (ae_cond_mem hA₀m))
  have hc₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) A₁ᶜ = 0 := by
    rw [hμ₁]; exact (mem_ae_iff.mp (ae_cond_mem hA₁m))
  have hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ₀]; exact cond_absolutelyContinuous
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hμ₁]; exact cond_absolutelyContinuous
  have hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support :=
    hA₀.isBounded.subset (support_subset_of_measure_compl_eq_zero hA₀.isClosed hc₀)
  have hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support :=
    hA₁.isBounded.subset (support_subset_of_measure_compl_eq_zero hA₁.isClosed hc₁)
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  obtain ⟨η, -, -, hstrong, hS⟩ := hall t ht
  have hSN := hS N' hN'
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  set Θ := roughThetaSet K h A₀ A₁ with hΘ_def
  set LB := TauCeti.distortionTau K N' (1 - t) Θ * m A₀ ^ N'⁻¹ +
    TauCeti.distortionTau K N' t Θ * m A₁ ^ N'⁻¹ with hLB_def
  set UB := m (roughIntermediateSet t ζ A₀ A₁) ^ N'⁻¹ +
    ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) with hUB_def
  -- (a) Lower bound on the distorted Rényi integral.
  have hs₀ : (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : X × X, z.1 ∈ A₀ → z.2 ∈ A₁ →
      TauCeti.distortionTau K N' s Θ ≤
        TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) := by
    intro s hs z hz₀ hz₁
    have hz : z ∈ A₀ ×ˢ A₁ := ⟨hz₀, hz₁⟩
    by_cases hK : 0 ≤ K
    · have hΘeq : Θ = sInf ((fun p : X × X ↦ max (dist p.1 p.2 - h) 0) '' (A₀ ×ˢ A₁)) := by
        rw [hΘ_def, roughThetaSet, ite_eq_left hK]
      have hΘ0 : 0 ≤ Θ := by
        rw [hΘeq]
        exact Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; exact le_max_right _ _)
      have hΘle : Θ ≤ roughTheta K h (dist z.1 z.2) := by
        rw [hΘeq, roughTheta_of_nonneg hK]
        exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact le_max_right _ _⟩ ⟨z, hz, rfl⟩
      exact distortionTau_mono_theta hK hN'1 hs hΘ0 hΘle
    · push Not at hK
      have hΘeq : Θ = sSup ((fun p : X × X ↦ dist p.1 p.2 + h) '' (A₀ ×ˢ A₁)) := by
        rw [hΘ_def, roughThetaSet, ite_eq_right (not_le.mpr hK)]
      have hbdd : BddAbove ((fun p : X × X ↦ dist p.1 p.2 + h) '' (A₀ ×ˢ A₁)) :=
        ((hA₀.prod hA₁).image
          ((continuous_fst.dist continuous_snd).add continuous_const)).bddAbove
      have hle : roughTheta K h (dist z.1 z.2) ≤ Θ := by
        rw [hΘeq, roughTheta_of_neg hK]
        exact le_csSup hbdd ⟨z, hz, rfl⟩
      exact distortionTau_anti_theta_of_nonpos hK.le hN'1 hs
        (by rw [roughTheta_of_neg hK]; exact add_nonneg dist_nonneg hh) hle
  have hρ₀ := ae_rnDeriv_cond_eq m hA₀m hm₀
  have hρ₁ := ae_rnDeriv_cond_eq m hA₁m hm₁
  rw [← hμ₀] at hρ₀
  rw [← hμ₁] at hρ₁
  have hq₀ : ∀ᵐ z ∂q, z.1 ∈ A₀ ∧
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 = (m A₀)⁻¹ :=
    hq.measurePreserving_fst.quasiMeasurePreserving.ae
      ((by rw [hμ₀]; exact ae_cond_mem hA₀m : ∀ᵐ x ∂((μ₀ : ProbabilityMeasure X) : Measure X),
        x ∈ A₀).and hρ₀)
  have hq₁ : ∀ᵐ z ∂q, z.2 ∈ A₁ ∧
      ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 = (m A₁)⁻¹ :=
    hq.measurePreserving_snd.quasiMeasurePreserving.ae
      ((by rw [hμ₁]; exact ae_cond_mem hA₁m : ∀ᵐ x ∂((μ₁ : ProbabilityMeasure X) : Measure X),
        x ∈ A₁).and hρ₁)
  have hinvpow : ∀ a : ℝ≥0∞, (a⁻¹) ^ (-N'⁻¹) = a ^ N'⁻¹ := fun a ↦ by
    rw [ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv]
  have hlower : LB ≤ ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N'⁻¹)) ∂q := by
    calc LB = ∫⁻ _z, LB ∂q := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hq₀, hq₁] with z ⟨hz₀, hr₀⟩ ⟨hz₁, hr₁⟩
        rw [hr₀, hr₁, hinvpow, hinvpow, hLB_def]
        gcongr
        · exact hτ _ hs₀ z hz₀ hz₁
        · exact hτ _ ht z hz₀ hz₁
  -- (b) Upper bound on `-S_{N'}(η)`.
  have hupper : -((UB : ℝ≥0∞) : EReal) ≤
      TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure X) : Measure X) := by
    rcases hN'1.eq_or_lt with hN1 | hN1
    · subst hN1
      have h1 := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (m := m)
        (μ := ((η : ProbabilityMeasure X) : Measure X)) le_rfl (A := Set.univ) (by simp)
      refine le_trans ?_ h1
      rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      simp only [measure_univ, ENNReal.one_rpow, one_mul, hUB_def, inv_one, ENNReal.rpow_one,
        sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
      exact le_add_self
    · rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN1, EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      set A := roughIntermediateSet t ζ A₀ A₁
      have hAmeas : MeasurableSet A := (isClosed_roughIntermediateSet hA₀ hA₁ t ζ).measurableSet
      have hq0 : 0 ≤ 1 - N'⁻¹ := (sub_pos.2 (inv_lt_one_of_one_lt₀ hN1)).le
      refine (lintegral_rnDeriv_rpow_le_split m _ hN1 hAmeas).trans ?_
      have hηA : ((η : ProbabilityMeasure X) : Measure X) A ^ (1 - N'⁻¹) ≤ 1 :=
        ENNReal.rpow_le_one prob_le_one hq0
      have hmAc : m Aᶜ ^ N'⁻¹ ≤ 1 := ENNReal.rpow_le_one prob_le_one (inv_nonneg.mpr hN'0.le)
      have hηAc : ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹) ≤
          ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) := by
        have hmk := measure_compl_roughIntermediateSet_le ht hζ0 hA₀ hA₁ hc₀ hc₁ hstrong
        calc ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹)
            ≤ ENNReal.ofReal ((h / ζ) ^ 2) ^ (1 - N'⁻¹) := ENNReal.rpow_le_rpow hmk hq0
          _ = ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, Real.rpow_mul
                (div_nonneg hh hζ0.le), Real.rpow_two]
      calc m A ^ N'⁻¹ * ((η : ProbabilityMeasure X) : Measure X) A ^ (1 - N'⁻¹) +
            m Aᶜ ^ N'⁻¹ * ((η : ProbabilityMeasure X) : Measure X) Aᶜ ^ (1 - N'⁻¹)
          ≤ m A ^ N'⁻¹ * 1 + 1 * ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) := by
            gcongr
        _ = UB := by rw [mul_one, one_mul]
  have hfinal := hupper.trans hSN
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hfinal
  exact hlower.trans hfinal

/-- Real-valued `.toReal` corollary of **Bonciocat's rough Brunn–Minkowski inequality**
(V7 L740–743), proving simultaneously that both distortion coefficients are finite (`≠ ∞`). -/
theorem thm_Bonciocat_rough_brunn_minkowski_toReal (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] {h K N : ℝ} (hh : 0 ≤ h) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N) {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : M.reference A₀ ≠ 0) (hm₁ : M.reference A₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {N' : ℝ} (hN' : N ≤ N') {ζ : ℝ} (hζ : h < ζ) :
    TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h A₀ A₁) ≠ ∞ ∧
      TauCeti.distortionTau K N' t (roughThetaSet K h A₀ A₁) ≠ ∞ ∧
      (TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h A₀ A₁)).toReal *
          (M.reference A₀).toReal ^ (1 / N') +
        (TauCeti.distortionTau K N' t (roughThetaSet K h A₀ A₁)).toReal *
          (M.reference A₁).toReal ^ (1 / N') ≤
        (M.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
          (h / ζ) ^ (2 * (1 - 1 / N')) := by
  have hBM := thm_Bonciocat_rough_brunn_minkowski M hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ
  have hN'0 : 0 < N' := one_pos.trans_le (hN.trans hN')
  have hζ0 : 0 < ζ := lt_of_le_of_lt hh hζ
  set A := roughIntermediateSet t ζ A₀ A₁
  set Θ := roughThetaSet K h A₀ A₁
  have ha_fin : M.reference A ^ N'⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hN'0.le) (measure_ne_top _ _)
  have hb_fin : ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) ≠ ∞ := ENNReal.ofReal_ne_top
  have hrhs_fin : M.reference A ^ N'⁻¹ + ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ha_fin, hb_fin⟩
  have hlhs_fin := ne_top_of_le_ne_top hrhs_fin hBM
  obtain ⟨ht1_fin, ht2_fin⟩ := ENNReal.add_ne_top.mp hlhs_fin
  have hm₀_pow_ne : M.reference A₀ ^ N'⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm₀) (measure_ne_top _ _)).ne'
  have hm₁_pow_ne : M.reference A₁ ^ N'⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm₁) (measure_ne_top _ _)).ne'
  have hτ₀_fin : TauCeti.distortionTau K N' (1 - t) Θ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul hm₀_pow_ne] at ht1_fin
    exact ht1_fin rfl
  have hτ₁_fin : TauCeti.distortionTau K N' t Θ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul hm₁_pow_ne] at ht2_fin
    exact ht2_fin rfl
  refine ⟨hτ₀_fin, hτ₁_fin, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hBM
  rw [ENNReal.toReal_add ht1_fin ht2_fin, ENNReal.toReal_add ha_fin hb_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hh hζ0.le) _), ← one_div] at hreal
  exact hreal

/-- Weak linear rough midpoint set
$\{z : \exists x_0 \in A_0, \exists x_1 \in A_1,\ d(x_0, z) \le t d(x_0, x_1) + \zeta \land
d(z, x_1) \le (1 - t) d(x_0, x_1) + \zeta\}$. -/
def roughLinearIntermediateSet (t ζ : ℝ) (A₀ A₁ : Set X) : Set X :=
  {y | ∃ x₀ ∈ A₀, ∃ x₁ ∈ A₁, IsRoughIntermediate ζ x₀ x₁ t y}

omit [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem roughIntermediateSet_subset_linear {t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hζ : 0 ≤ ζ)
    (A₀ A₁ : Set X) :
    roughIntermediateSet t ζ A₀ A₁ ⊆ roughLinearIntermediateSet t ζ A₀ A₁ := by
  rintro y ⟨x₀, hx₀, x₁, hx₁, hs⟩
  exact ⟨x₀, hx₀, x₁, hx₁, IsStrongRoughIntermediate.toIsRoughIntermediate hζ ht hs⟩

/-- Linear-midpoint-set corollary of `thm_Bonciocat_rough_brunn_minkowski`. -/
theorem thm_Bonciocat_rough_brunn_minkowski_linear (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] {h K N : ℝ} (hh : 0 ≤ h) (hN : 1 ≤ N)
    (hCDs : RoughCDs M h K N) {A₀ A₁ : Set X} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hm₀ : M.reference A₀ ≠ 0) (hm₁ : M.reference A₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {N' : ℝ} (hN' : N ≤ N') {ζ : ℝ} (hζ : h < ζ) :
    TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h A₀ A₁) * M.reference A₀ ^ N'⁻¹ +
        TauCeti.distortionTau K N' t (roughThetaSet K h A₀ A₁) * M.reference A₁ ^ N'⁻¹ ≤
      M.reference (roughLinearIntermediateSet t ζ A₀ A₁) ^ N'⁻¹ +
        ENNReal.ofReal ((h / ζ) ^ (2 * (1 - N'⁻¹))) := by
  refine (thm_Bonciocat_rough_brunn_minkowski M hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ).trans ?_
  have hsub := roughIntermediateSet_subset_linear ht (hh.trans hζ.le) A₀ A₁
  have hN'0 : 0 ≤ N'⁻¹ := inv_nonneg.mpr (zero_le_one.trans (hN.trans hN'))
  gcongr

end BrunnMinkowski

/-! ### 7. Master Bundled Theorem (`thm_BS_B_positive_consequences`, Parts 1–5) -/

section MasterTheorem

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Consequences of Positive Rough Curvature (`thm:BS-B-positive-consequences`, V7 Theorem 8,
L700–765)**, bundling Parts (1)–(5) of Bonciocat–Sturm (`[BS:09]` Props. 6.1–6.2, Thm. 6.3) and
Bonciocat (`[B:14]` Thm. 4.3, Cor. 4.5). -/
theorem thm_BS_B_positive_consequences (M : TauCeti.MetricMeasureSpace X) :
    -- (1) h-Talagrand inequality ([BS:09] Prop. 6.1)
    (∀ [IsProbabilityMeasure M.reference], Bornology.IsBounded M.support →
      ∀ {h K : ℝ}, 0 < K → RoughCurv M h K →
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        TauCeti.boltzmannEntropy M.reference ν ≠ ⊤ →
        perturbedWassersteinPlus h ν M.reference ≤
          Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K)) ∧
    -- (2) Marton measure concentration & Gaussian specialization ([BS:09] Prop. 6.2)
    (∀ [IsProbabilityMeasure M.reference], Bornology.IsBounded M.support →
      ∀ {h K : ℝ}, 0 < K → 0 ≤ h → RoughCurv M h K →
      (∀ {A : Set X}, MeasurableSet A → 1 / 2 ≤ (M.reference A).toReal → ∀ r : ℝ,
        1 - (M.reference (Metric.thickening r A)).toReal ≤
          Real.exp (-(K / 2) * (max 0 (r - 2 * h - Real.sqrt (2 * Real.log 2 / K))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r →
        roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / 8))) ∧
    -- (3) Bobkov–Götze exponential integrability of Lipschitz functions ([BS:09] Thm. 6.3)
    (∀ [IsProbabilityMeasure M.reference], Bornology.IsBounded M.support →
      ∀ {h K : ℝ}, 0 < K → 0 ≤ h → RoughCurv M h K →
      ∀ {φ : X → ℝ} {L : ℝ}, 0 ≤ L → (∀ x y : X, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
          Real.exp (ξ * ∫ x, φ x ∂M.reference + ξ ^ 2 / (2 * K) * L ^ 2 + h * ξ * L)) ∧
    -- (4) Bonciocat rough Brunn–Minkowski inequality ([B:14] Thm. 4.3)
    (∀ [IsProbabilityMeasure M.reference] {h K N : ℝ}, 0 ≤ h → 1 ≤ N → RoughCDs M h K N →
      ∀ {A₀ A₁ : Set X}, IsCompact A₀ → IsCompact A₁ →
      M.reference A₀ ≠ 0 → M.reference A₁ ≠ 0 →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, N ≤ N' → ∀ {ζ : ℝ}, h < ζ →
        (TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h A₀ A₁)).toReal *
            (M.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K N' t (roughThetaSet K h A₀ A₁)).toReal *
            (M.reference A₁).toReal ^ (1 / N') ≤
          (M.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (h / ζ) ^ (2 * (1 - 1 / N'))) ∧
    -- (5) Bonciocat rough Bonnet–Myers diameter bound ([B:14] Cor. 4.5)
    (∀ {h K N : ℝ}, 0 < h → 0 < K → 1 ≤ N → RoughCDs M h K N →
      Metric.diam M.support ≤ Real.sqrt ((N - 1) / K) * Real.pi + h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ hbdd _ _ hK hCurv ν _ hE
    exact thm_BS_rough_talagrand_measure M hbdd hK hCurv ν hE
  · intro _ hbdd _ _ hK hh hCurv
    exact ⟨fun hA hA2 r ↦ thm_BS_rough_concentration M hbdd hK hh hCurv hA hA2 r,
      fun hr ↦ roughConcentrationFn_le_exp M hbdd hK hh hCurv hr⟩
  · intro _ hbdd _ _ hK hh hCurv _ _ hL hφ _ hξ
    exact thm_BS_rough_lipschitz_mgf_real M hbdd hK hh hCurv hL hφ hξ
  · intro _ _ _ _ hh hN hCDs _ _ hA₀ hA₁ hm₀ hm₁ _ ht _ hN' _ hζ
    exact (thm_Bonciocat_rough_brunn_minkowski_toReal M hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ).2.2
  · intro _ _ _ hh hK hN hCDs
    exact thm_Bonciocat_BM M hh hK hN hCDs

end MasterTheorem

end RoughRicciPolytopes

end
