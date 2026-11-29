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

public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.Curvature.NonnegPolytopalGraphs
public import RoughRicciPolytopes.Doubling.TheoremC
public import RoughRicciPolytopes.Polytopes.RadialAndSchlegel
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Multiplicative-Additive Transfer to $G(P)$ and $L^2$ Strip Obstruction (`W3`)

This module formalizes Section 6.4 (`cor:graph-multiplicative-rough-cd` and
`lem:strip-sturm-defect`, `AlexandrovSpectralPolytopes-2026.tex` L2150–2230):

1. **Finite Bi-Lipschitz $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ Transfer
   (`roughLambdaCD_of_equiv_bilipschitz`)**:
   transfers weak `RoughCD M_X h₀ 0 N` across any bijection `e : X ≃ Y` between finite discrete
   metric-measure spaces preserving reference weights $m_Y(\{e(x)\}) = m_X(\{x\})$ with
   $d_X(e^{-1}(y_1), e^{-1}(y_2)) \le a\,d_Y(y_1, y_2)$ and
   $d_Y(e(x_1), e(x_2)) \le b\,d_X(x_1, x_2)$
   to `RoughLambdaCD M_Y (a * b) (b * h₀) N`.
2. **`cor_graph_multiplicative_rough_cd` (Parts 1–2, L2154–2174)**:
   * Part (1): $(V, d_G^{\mathrm{path}}, m_V)$ (`skeletonPathVertexMMS P`) satisfies weak
     $(\varsigma_{\partial P}(P),
     4\,\varsigma_{\partial P}(P)\,R_{\partial P}(P))\text{-}\mathsf{CD}(0, d - 1)$,
     lying strictly below the $K = 0$ vacuity threshold of `thm_sharp_vacuity_calibration` iff
     $16\,\varsigma_{\partial P}(P)^2 R_{\partial P}(P) <
     \operatorname{diam}(V, d_G^{\mathrm{path}})$.
   * Part (2): $(V, d_G, m_V)$ (`combSkeletonVertexMMS P`) satisfies weak
     $(\Lambda_G, h_G)\text{-}\mathsf{CD}(0, d - 1)$ with
     $\Lambda_G = (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)$ and
     $h_G = 4\,\varsigma_{\partial P}(P)\,R_{\partial P}(P) / \ell_{\min}$, together with the
     calibrated vacuity ratio $\kappa_{\Lambda, G}(P) = 4\,\Lambda_G\,h_G / \Delta(P)$ and its
     simplicial Jung bound.
3. **`lem_strip_sturm_defect_const` (`lem:strip-sturm-defect`, L2198–2230)**:
   sharpened $L^2$ Sturm transportation defect
   $\mathbb{D}((Q, d_{\mathbb{R}^2}, \mu_Q), (P_q, d_{\mathrm{cyc}}, m_q)) \ge
   \tau_{\mathrm{strip}} := (3 / 2 - \sqrt{2}) / 256 > 0$ for every integer $q \ge 2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Topology
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Escalated `T0` Algebraic Helpers -/

-- tier: T0
theorem v3_graph_transfer_kappa_pos {s lmax R lmin diam : ℝ}
    (hs : 0 < s) (hlmax : 0 < lmax) (hR : 0 < R) (hlmin : 0 < lmin) (hdiam : 0 < diam) :
    0 < 16 * s ^ 2 * lmax * R / (lmin ^ 2 * diam) := by
  positivity

-- tier: T0
theorem v3_strip_l2_sq_sum_ge {a b : ℝ} (h : (3 : ℝ) / 2 ≤ Real.sqrt 2 + a + b) :
    (3 / 2 - Real.sqrt 2) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsub : 3 / 2 - Real.sqrt 2 ≤ a + b := by linarith
  have hnn : 0 ≤ 3 / 2 - Real.sqrt 2 := by linarith
  have hsq : (3 / 2 - Real.sqrt 2) ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ hnn hsub 2
  nlinarith [sq_nonneg (a - b)]

-- tier: T0
theorem v3_strip_sturm_tau_pos : (0 : ℝ) < (3 / 2 - Real.sqrt 2) / 256 := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-! ### 2. Topological/Measurable Instances on `EuclideanSkeletonVertex` & Finite Pushforwards -/

namespace EuclideanSkeletonVertex

variable {d : ℕ} {P : ConvexPolytope d}

instance instDiscreteTopology : DiscreteTopology (EuclideanSkeletonVertex P) :=
  Finite.instDiscreteTopology

instance instMeasurableSpace : MeasurableSpace (EuclideanSkeletonVertex P) :=
  borel (EuclideanSkeletonVertex P)

instance instBorelSpace : BorelSpace (EuclideanSkeletonVertex P) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (EuclideanSkeletonVertex P) :=
  inferInstance

instance instCompactSpace : CompactSpace (EuclideanSkeletonVertex P) :=
  ⟨(Set.toFinite (Set.univ : Set (EuclideanSkeletonVertex P))).isCompact⟩

instance instCompleteSpace : CompleteSpace (EuclideanSkeletonVertex P) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology : SecondCountableTopology (EuclideanSkeletonVertex P) :=
  letI : TopologicalSpace.SeparableSpace (EuclideanSkeletonVertex P) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable (EuclideanSkeletonVertex P)

instance instBoundedSpace : BoundedSpace (EuclideanSkeletonVertex P) :=
  ⟨isCompact_univ.isBounded⟩

end EuclideanSkeletonVertex

section FiniteBiLipschitzTransfer

/-- Pushforward of a `2`-Wasserstein probability measure along a map between finite discrete
metric spaces. -/
def mapFiniteWasserstein {α β : Type*}
    [Nonempty α] [Fintype α] [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [DiscreteMeasurableSpace α] [BoundedSpace α]
    [Nonempty β] [Fintype β] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [DiscreteMeasurableSpace β] [BoundedSpace β]
    (f : α → β) (μ : TauCeti.WassersteinSpace 2 α) :
    TauCeti.WassersteinSpace 2 β :=
  let ν : Measure α := ((μ : ProbabilityMeasure α) : Measure α)
  have hf_meas : Measurable f := measurable_of_countable f
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let y₀ : β := Classical.arbitrary β
  TauCeti.WassersteinSpace.mk (ν.map f).toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ BoundedSpace.bounded_univ
      (.of_forall mem_univ))

@[simp]
theorem coe_mapFiniteWasserstein {α β : Type*}
    [Nonempty α] [Fintype α] [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [DiscreteMeasurableSpace α] [BoundedSpace α]
    [Nonempty β] [Fintype β] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [DiscreteMeasurableSpace β] [BoundedSpace β]
    (f : α → β) (μ : TauCeti.WassersteinSpace 2 α) :
    ((mapFiniteWasserstein f μ : ProbabilityMeasure β) : Measure β) =
      (((μ : ProbabilityMeasure α) : Measure α)).map f := by
  simp [mapFiniteWasserstein]

/-- Lipschitz pushforward bound on `TauCeti.WassersteinSpace 2` between finite discrete spaces:
if `0 < C` and `dist (f x₁) (f x₂) ≤ C * dist x₁ x₂` for all `x₁, x₂`, then
`dist (mapFiniteWasserstein f μ₀) (mapFiniteWasserstein f μ₁) ≤ C * dist μ₀ μ₁`. -/
theorem dist_mapFiniteWasserstein_le {α β : Type*}
    [Nonempty α] [Fintype α] [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [DiscreteMeasurableSpace α] [BoundedSpace α]
    [Nonempty β] [Fintype β] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [DiscreteMeasurableSpace β] [BoundedSpace β]
    {f : α → β} {C : ℝ} (hC : 0 < C)
    (hf_lip : ∀ x₁ x₂ : α, dist (f x₁) (f x₂) ≤ C * dist x₁ x₂)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 α) :
    dist (mapFiniteWasserstein f μ₀) (mapFiniteWasserstein f μ₁) ≤ C * dist μ₀ μ₁ := by
  set ν₀ : Measure α := ((μ₀ : ProbabilityMeasure α) : Measure α)
  set ν₁ : Measure α := ((μ₁ : ProbabilityMeasure α) : Measure α)
  set c : ℝ≥0∞ := ENNReal.ofReal C
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hf_meas : Measurable f := measurable_of_countable f
  have hff_meas : Measurable (Prod.map f f) := hf_meas.prodMap hf_meas
  -- Bound `wassersteinEDist 2 (ν₀.map f) (ν₁.map f) ≤ c * wassersteinEDist 2 ν₀ ν₁`:
  have hed_le :
      TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f) ≤
        c * TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
    have hinv_le :
        c⁻¹ * TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f) ≤
          TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
      refine TauCeti.le_wassersteinEDist fun q hq ↦ ?_
      let q' : Measure (β × β) := q.map (Prod.map f f)
      have hq' : TauCeti.IsCoupling q' (ν₀.map f) (ν₁.map f) := by
        refine ⟨?_, ?_⟩
        · change (q.map (Prod.map f f)).map Prod.fst = ν₀.map f
          rw [Measure.map_map measurable_fst hff_meas]
          have hcomp : Prod.fst ∘ Prod.map f f = f ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map hf_meas measurable_fst]
          exact congrArg (Measure.map f) hq.fst_eq
        · change (q.map (Prod.map f f)).map Prod.snd = ν₁.map f
          rw [Measure.map_map measurable_snd hff_meas]
          have hcomp : Prod.snd ∘ Prod.map f f = f ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map hf_meas measurable_snd]
          exact congrArg (Measure.map f) hq.snd_eq
      have hstep :
          TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f) ≤
            c * eLpNorm (fun z : α × α ↦ edist z.1 z.2) 2 q := by
        calc TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f)
            ≤ eLpNorm (fun w : β × β ↦ edist w.1 w.2) 2 q' :=
              TauCeti.wassersteinEDist_le hq' 2
          _ = (∫⁻ w : β × β, edist w.1 w.2 ^ (2 : ℝ) ∂q') ^ (1 / 2 : ℝ) := by
              rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
                measurable_edist.aemeasurable]
              simp [one_div]
          _ = (∫⁻ z : α × α, edist (f z.1) (f z.2) ^ (2 : ℝ) ∂q) ^ (1 / 2 : ℝ) := by
              rw [lintegral_map (measurable_edist.pow_const (2 : ℝ)) hff_meas]
              rfl
          _ ≤ (∫⁻ z : α × α, (c ^ (2 : ℝ) * edist z.1 z.2 ^ (2 : ℝ)) ∂q) ^ (1 / 2 : ℝ) := by
              refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (by positivity)
              rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
              refine ENNReal.rpow_le_rpow ?_ zero_le_two
              rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC.le]
              exact ENNReal.ofReal_le_ofReal (hf_lip z.1 z.2)
          _ = c * (∫⁻ z : α × α, edist z.1 z.2 ^ (2 : ℝ) ∂q) ^ (1 / 2 : ℝ) := by
              rw [lintegral_const_mul _ (measurable_edist.pow_const (2 : ℝ)),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, ENNReal.rpow_one]
          _ = c * eLpNorm (fun z : α × α ↦ edist z.1 z.2) 2 q := by
              rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
                measurable_edist.aemeasurable]
              simp [one_div]
      calc c⁻¹ * TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f)
          ≤ c⁻¹ * (c * eLpNorm (fun z : α × α ↦ edist z.1 z.2) 2 q) := by gcongr
        _ = eLpNorm (fun z : α × α ↦ edist z.1 z.2) 2 q := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    calc TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f)
        = c * (c⁻¹ * TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ ≤ c * TauCeti.wassersteinEDist 2 ν₀ ν₁ := by gcongr
  have hW_fin : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
  have hrhs_fin : c * TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
    ENNReal.mul_ne_top hctop hW_fin
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
    coe_mapFiniteWasserstein, coe_mapFiniteWasserstein]
  calc (TauCeti.wassersteinEDist 2 (ν₀.map f) (ν₁.map f)).toReal
      ≤ (c * TauCeti.wassersteinEDist 2 ν₀ ν₁).toReal := ENNReal.toReal_mono hrhs_fin hed_le
    _ = C * (TauCeti.wassersteinEDist 2 ν₀ ν₁).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]

/-- Rényi entropy invariance along a weight-preserving bijection `e : α ≃ β` between finite
discrete spaces (`L2178`). -/
theorem renyiEntropy_map_equiv_eq {α β : Type*}
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {m_α : Measure α} {m_β : Measure β} [IsFiniteMeasure m_α] [IsFiniteMeasure m_β]
    (hm_α : ∀ x : α, 0 < m_α {x})
    (e : α ≃ β) (he_mass : ∀ x : α, m_β {e x} = m_α {x})
    (ν : Measure α) [IsProbabilityMeasure ν] {N' : ℝ} (hN' : 0 < N') :
    TauCeti.renyiEntropy N' m_β (ν.map e) = TauCeti.renyiEntropy N' m_α ν := by
  have he_meas : Measurable e := measurable_of_countable e
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm_β : ∀ y : β, 0 < m_β {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_α (e.symm y)
  rw [(finite_discrete_entropies m_β (ν.map e) hm_β).2.2.1 hN',
    (finite_discrete_entropies m_α ν hm_α).2.2.1 hN']
  congr 3
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpre : e ⁻¹' ({e x} : Set β) = {x} := by
    ext z
    simp [e.injective.eq_iff]
  have hν_eq : (ν.map e) {e x} = ν {x} := by
    rw [Measure.map_apply he_meas (measurableSet_singleton _), hpre]
  rw [hν_eq, he_mass x]

/-- **Finite Bi-Lipschitz `RoughCD → RoughLambdaCD` Transfer Theorem
(`AlexandrovSpectralPolytopes-2026.tex` L2177–2193)**:
if `e : X ≃ Y` is a bijection between finite discrete metric-measure spaces preserving positive
reference weights $m_Y(\{e(x)\}) = m_X(\{x\})$ with
$d_X(e^{-1}(y_1), e^{-1}(y_2)) \le a\,d_Y(y_1, y_2)$ and
$d_Y(e(x_1), e(x_2)) \le b\,d_X(x_1, x_2)$ ($a, b > 0$), then weak `RoughCD M_X h₀ 0 N`
(`1 ≤ N`) implies weak `RoughLambdaCD M_Y (a * b) (b * h₀) N`. -/
theorem roughLambdaCD_of_equiv_bilipschitz
    {X Y : Type*}
    [Nonempty X] [Fintype X] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [DiscreteMeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
    [Nonempty Y] [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [DiscreteMeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y]
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    (hm_X : ∀ x : X, 0 < M_X.reference {x})
    (e : X ≃ Y) (he_mass : ∀ x : X, M_Y.reference {e x} = M_X.reference {x})
    {a b h₀ N : ℝ} (ha : 0 < a) (hb : 0 < b) (hN : 1 ≤ N)
    (hdist_inv : ∀ y₁ y₂ : Y, dist (e.symm y₁) (e.symm y₂) ≤ a * dist y₁ y₂)
    (hdist_fwd : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ b * dist x₁ x₂)
    (hCD : RoughCD M_X h₀ 0 N) :
    RoughLambdaCD M_Y (a * b) (b * h₀) N := by
  have hLCD_X : RoughLambdaCD M_X 1 h₀ N :=
    (roughLambdaCD_one_iff_roughCD_zero M_X hN).mpr hCD
  have hm_Y : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    rw [← e.apply_symm_apply y, he_mass]
    exact hm_X (e.symm y)
  have hmap_left_inv : ∀ μ : TauCeti.WassersteinSpace 2 Y,
      mapFiniteWasserstein e (mapFiniteWasserstein e.symm μ) = μ := by
    intro μ
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_mapFiniteWasserstein, coe_mapFiniteWasserstein,
      Measure.map_map (measurable_of_countable e) (measurable_of_countable e.symm),
      e.self_comp_symm, Measure.map_id]
  intro μ₀ μ₁ _ _ _ _ t ht
  set μ₀_X := mapFiniteWasserstein e.symm μ₀
  set μ₁_X := mapFiniteWasserstein e.symm μ₁
  have hac₀_X : ((μ₀_X : ProbabilityMeasure X) : Measure X) ≪ M_X.reference :=
    (finite_discrete_entropies M_X.reference _ hm_X).1
  have hac₁_X : ((μ₁_X : ProbabilityMeasure X) : Measure X) ≪ M_X.reference :=
    (finite_discrete_entropies M_X.reference _ hm_X).1
  have hb₀_X : Bornology.IsBounded ((μ₀_X : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁_X : Bornology.IsBounded ((μ₁_X : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  obtain ⟨η_X, _, _, hrough_X, hS_X⟩ := hLCD_X hac₀_X hac₁_X hb₀_X hb₁_X t ht
  set η_Y := mapFiniteWasserstein e η_X
  have hac_ηY : ((η_Y : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference :=
    (finite_discrete_entropies M_Y.reference _ hm_Y).1
  have hb_ηY : Bornology.IsBounded ((η_Y : ProbabilityMeasure Y) : Measure Y).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hd01_inv : dist μ₀_X μ₁_X ≤ a * dist μ₀ μ₁ :=
    dist_mapFiniteWasserstein_le ha hdist_inv μ₀ μ₁
  have hd_left : dist μ₀ η_Y ≤ t * (a * b) * dist μ₀ μ₁ + b * h₀ := by
    calc dist μ₀ η_Y
        = dist (mapFiniteWasserstein e μ₀_X) (mapFiniteWasserstein e η_X) := by
            rw [hmap_left_inv μ₀]
      _ ≤ b * dist μ₀_X η_X := dist_mapFiniteWasserstein_le hb hdist_fwd μ₀_X η_X
      _ ≤ b * (t * 1 * dist μ₀_X μ₁_X + h₀) :=
          mul_le_mul_of_nonneg_left hrough_X.1 hb.le
      _ ≤ b * (t * (a * dist μ₀ μ₁) + h₀) := by
          have ht_mul : t * 1 * dist μ₀_X μ₁_X ≤ t * (a * dist μ₀ μ₁) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hd01_inv ht.1
          linarith [mul_le_mul_of_nonneg_left ht_mul hb.le]
      _ = t * (a * b) * dist μ₀ μ₁ + b * h₀ := by ring
  have hd_right : dist η_Y μ₁ ≤ (1 - t) * (a * b) * dist μ₀ μ₁ + b * h₀ := by
    calc dist η_Y μ₁
        = dist (mapFiniteWasserstein e η_X) (mapFiniteWasserstein e μ₁_X) := by
            rw [hmap_left_inv μ₁]
      _ ≤ b * dist η_X μ₁_X := dist_mapFiniteWasserstein_le hb hdist_fwd η_X μ₁_X
      _ ≤ b * ((1 - t) * 1 * dist μ₀_X μ₁_X + h₀) :=
          mul_le_mul_of_nonneg_left hrough_X.2 hb.le
      _ ≤ b * ((1 - t) * (a * dist μ₀ μ₁) + h₀) := by
          have ht_mul : (1 - t) * 1 * dist μ₀_X μ₁_X ≤ (1 - t) * (a * dist μ₀ μ₁) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hd01_inv (sub_nonneg.mpr ht.2)
          linarith [mul_le_mul_of_nonneg_left ht_mul hb.le]
      _ = (1 - t) * (a * b) * dist μ₀ μ₁ + b * h₀ := by ring
  refine ⟨η_Y, hac_ηY, hb_ηY, ⟨hd_left, hd_right⟩, fun N' hN' ↦ ?_⟩
  have hN'0 : 0 < N' := zero_lt_one.trans_le (hN.trans hN')
  have hS_η : TauCeti.renyiEntropy N' M_Y.reference
      ((η_Y : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.renyiEntropy N' M_X.reference ((η_X : ProbabilityMeasure X) : Measure X) := by
    rw [coe_mapFiniteWasserstein]
    exact renyiEntropy_map_equiv_eq hm_X e he_mass _ hN'0
  have hS_0 : TauCeti.renyiEntropy N' M_Y.reference
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.renyiEntropy N' M_X.reference ((μ₀_X : ProbabilityMeasure X) : Measure X) := by
    conv_lhs => rw [← hmap_left_inv μ₀, coe_mapFiniteWasserstein]
    exact renyiEntropy_map_equiv_eq hm_X e he_mass _ hN'0
  have hS_1 : TauCeti.renyiEntropy N' M_Y.reference
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.renyiEntropy N' M_X.reference ((μ₁_X : ProbabilityMeasure X) : Measure X) := by
    conv_lhs => rw [← hmap_left_inv μ₁, coe_mapFiniteWasserstein]
    exact renyiEntropy_map_equiv_eq hm_X e he_mass _ hN'0
  rw [hS_η, hS_0, hS_1]
  exact hS_X N' hN'

end FiniteBiLipschitzTransfer

/-! ### 3. Discrete Graph Metric-Measure Spaces & `cor_graph_multiplicative_rough_cd` -/

section GraphCurvatureTransfer

variable {d : ℕ} (P : ConvexPolytope d)

/-- Canonical bijection between `(boundaryVoronoiDiscretization P hd).NetCarrier` and
`EuclideanSkeletonVertex P`. -/
def boundaryNetEquivSkeletonPath (hd : 1 ≤ d) :
    (boundaryVoronoiDiscretization P hd).NetCarrier ≃ EuclideanSkeletonVertex P :=
  (vertexEquivBoundaryNetCarrier P hd).symm.trans
    { toFun := EuclideanSkeletonVertex.ofVertex
      invFun := EuclideanSkeletonVertex.toVertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical bijection between `(boundaryVoronoiDiscretization P hd).NetCarrier` and
`CombGraphVertex P`. -/
def boundaryNetEquivCombGraph (hd : 1 ≤ d) :
    (boundaryVoronoiDiscretization P hd).NetCarrier ≃ CombGraphVertex P :=
  (vertexEquivBoundaryNetCarrier P hd).symm.trans
    { toFun := CombGraphVertex.ofVertex
      invFun := CombGraphVertex.toVertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem boundaryNetEquivSkeletonPath_symm_toVertex (hd : 1 ≤ d)
    (y : EuclideanSkeletonVertex P) :
    (vertexEquivBoundaryNetCarrier P hd).symm ((boundaryNetEquivSkeletonPath P hd).symm y) =
      y.toVertex := by
  change (vertexEquivBoundaryNetCarrier P hd).symm
    (vertexEquivBoundaryNetCarrier P hd y.toVertex) = y.toVertex
  exact Equiv.symm_apply_apply _ _

theorem boundaryNetEquivCombGraph_symm_toVertex (hd : 1 ≤ d)
    (y : CombGraphVertex P) :
    (vertexEquivBoundaryNetCarrier P hd).symm ((boundaryNetEquivCombGraph P hd).symm y) =
      y.toVertex := by
  change (vertexEquivBoundaryNetCarrier P hd).symm
    (vertexEquivBoundaryNetCarrier P hd y.toVertex) = y.toVertex
  exact Equiv.symm_apply_apply _ _

/-- Discrete boundary Voronoi measure $m_V = \sum_{u \in V} \mu(A_u)\,\delta_u$ on
`EuclideanSkeletonVertex P`. -/
def skeletonPathVoronoiMeasure (hd : 1 ≤ d) : Measure (EuclideanSkeletonVertex P) :=
  ∑ u : EuclideanSkeletonVertex P,
    boundaryMeasure P (vertexVoronoiCell P hd u) • Measure.dirac u

instance instIsFiniteMeasureSkeletonPathVoronoiMeasure (hd : 1 ≤ d) :
    IsFiniteMeasure (skeletonPathVoronoiMeasure P hd) :=
  isFiniteMeasure_sum_smul_dirac (boundaryMeasure P)
    (fun u : EuclideanSkeletonVertex P ↦ vertexVoronoiCell P hd u)

/-- Bundled weighted $1$-skeleton path metric-measure space $(V, d_G^{\mathrm{path}}, m_V)$
(`cor:graph-multiplicative-rough-cd`(1), `L2158`). -/
def skeletonPathVertexMMS (hd : 1 ≤ d) :
    TauCeti.MetricMeasureSpace (EuclideanSkeletonVertex P) :=
  TauCeti.MetricMeasureSpace.ofFinite (skeletonPathVoronoiMeasure P hd)

/-- Discrete boundary Voronoi measure $m_V = \sum_{u \in V} \mu(A_u)\,\delta_u$ on
`CombGraphVertex P`. -/
def combSkeletonVoronoiMeasure (hd : 1 ≤ d) : Measure (CombGraphVertex P) :=
  ∑ u : CombGraphVertex P,
    boundaryMeasure P (vertexVoronoiCell P hd u) • Measure.dirac u

instance instIsFiniteMeasureCombSkeletonVoronoiMeasure (hd : 1 ≤ d) :
    IsFiniteMeasure (combSkeletonVoronoiMeasure P hd) :=
  isFiniteMeasure_sum_smul_dirac (boundaryMeasure P)
    (fun u : CombGraphVertex P ↦ vertexVoronoiCell P hd u)

/-- Bundled unweighted combinatorial $1$-skeleton metric-measure space $(V, d_G, m_V)$
(`cor:graph-multiplicative-rough-cd`(2), `L2160`). -/
def combSkeletonVertexMMS (hd : 1 ≤ d) :
    TauCeti.MetricMeasureSpace (CombGraphVertex P) :=
  TauCeti.MetricMeasureSpace.ofFinite (combSkeletonVoronoiMeasure P hd)

theorem skeletonPathVertexMMS_singleton_eq (hd : 1 ≤ d) (u : EuclideanSkeletonVertex P) :
    (skeletonPathVertexMMS P hd).reference {u} =
      boundaryMeasure P (vertexVoronoiCell P hd u) := by
  classical
  rw [skeletonPathVertexMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
    skeletonPathVoronoiMeasure, VoronoiDiscretization.measure_finset_sum_apply,
    Finset.sum_eq_single u]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton u)]
  · intro w _ hwu
    simp [Measure.dirac_apply' _ (measurableSet_singleton u), hwu]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

theorem combSkeletonVertexMMS_singleton_eq (hd : 1 ≤ d) (u : CombGraphVertex P) :
    (combSkeletonVertexMMS P hd).reference {u} =
      boundaryMeasure P (vertexVoronoiCell P hd u) := by
  classical
  rw [combSkeletonVertexMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
    combSkeletonVoronoiMeasure, VoronoiDiscretization.measure_finset_sum_apply,
    Finset.sum_eq_single u]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton u)]
  · intro w _ hwu
    simp [Measure.dirac_apply' _ (measurableSet_singleton u), hwu]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

theorem skeletonPathVertexMMS_mass_eq_boundary (hd : 1 ≤ d)
    (x : (boundaryVoronoiDiscretization P hd).NetCarrier) :
    (skeletonPathVertexMMS P hd).reference {boundaryNetEquivSkeletonPath P hd x} =
      (boundaryVertexMMS P hd).reference {x} := by
  rw [skeletonPathVertexMMS_singleton_eq]
  change boundaryMeasure P (vertexVoronoiCell P hd ((vertexEquivBoundaryNetCarrier P hd).symm x)) =
    (boundaryVertexMMS P hd).reference {x}
  rw [← boundaryVertexMMS_singleton_eq_cell P hd ((vertexEquivBoundaryNetCarrier P hd).symm x),
    Equiv.apply_symm_apply]

theorem combSkeletonVertexMMS_mass_eq_boundary (hd : 1 ≤ d)
    (x : (boundaryVoronoiDiscretization P hd).NetCarrier) :
    (combSkeletonVertexMMS P hd).reference {boundaryNetEquivCombGraph P hd x} =
      (boundaryVertexMMS P hd).reference {x} := by
  rw [combSkeletonVertexMMS_singleton_eq]
  change boundaryMeasure P (vertexVoronoiCell P hd ((vertexEquivBoundaryNetCarrier P hd).symm x)) =
    (boundaryVertexMMS P hd).reference {x}
  rw [← boundaryVertexMMS_singleton_eq_cell P hd ((vertexEquivBoundaryNetCarrier P hd).symm x),
    Equiv.apply_symm_apply]

/-- Unconditional full support $\operatorname{supp} m_V = V$ of `skeletonPathVertexMMS P`
(`2 ≤ d`). -/
theorem support_skeletonPathVertexMMS_eq_univ (hd : 2 ≤ d) :
    (skeletonPathVertexMMS P (by omega)).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def]
  refine Set.eq_univ_of_forall fun u ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have huU : ({u} : Set (EuclideanSkeletonVertex P)) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  let x := (boundaryNetEquivSkeletonPath P (by omega)).symm u
  have hpos : 0 < (skeletonPathVertexMMS P (by omega)).reference {u} := by
    have heq : boundaryNetEquivSkeletonPath P (by omega) x = u :=
      Equiv.apply_symm_apply _ u
    rw [← heq, skeletonPathVertexMMS_mass_eq_boundary]
    exact boundaryVertexMMS_singleton_pos P hd x
  exact hpos.trans_le (measure_mono huU)

/-- Unconditional full support $\operatorname{supp} m_V = V$ of `combSkeletonVertexMMS P`
(`2 ≤ d`). -/
theorem support_combSkeletonVertexMMS_eq_univ (hd : 2 ≤ d) :
    (combSkeletonVertexMMS P (by omega)).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def]
  refine Set.eq_univ_of_forall fun u ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have huU : ({u} : Set (CombGraphVertex P)) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  let x := (boundaryNetEquivCombGraph P (by omega)).symm u
  have hpos : 0 < (combSkeletonVertexMMS P (by omega)).reference {u} := by
    have heq : boundaryNetEquivCombGraph P (by omega) x = u :=
      Equiv.apply_symm_apply _ u
    rw [← heq, combSkeletonVertexMMS_mass_eq_boundary]
    exact boundaryVertexMMS_singleton_pos P hd x
  exact hpos.trans_le (measure_mono huU)

/-- The discrete Voronoi measure on `skeletonPathVertexMMS P` is a probability measure (`2 ≤ d`).
-/
theorem isProbabilityMeasure_skeletonPathVertexMMS (hd : 2 ≤ d) :
    IsProbabilityMeasure (skeletonPathVertexMMS P (by omega)).reference := by
  have : IsProbabilityMeasure (boundaryVertexMMS P (by omega)).reference :=
    isProbabilityMeasure_boundaryVertexMMS P hd
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (EuclideanSkeletonVertex P)) =
      ⋃ u ∈ (Finset.univ : Finset (EuclideanSkeletonVertex P)), ({u} : Set _) :=
    (Set.eq_univ_of_forall fun z ↦ mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, mem_singleton z⟩).symm
  have huniv_X : (Set.univ : Set (boundaryVoronoiDiscretization P (by omega)).NetCarrier) =
      ⋃ x ∈ (Finset.univ : Finset _), ({x} : Set _) :=
    (Set.eq_univ_of_forall fun z ↦ mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, mem_singleton z⟩).symm
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a),
    ← Equiv.sum_comp (boundaryNetEquivSkeletonPath P (by omega))]
  simp_rw [skeletonPathVertexMMS_mass_eq_boundary]
  rw [← measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a), ← huniv_X]
  exact measure_univ

/-- The discrete Voronoi measure on `combSkeletonVertexMMS P` is a probability measure (`2 ≤ d`).
-/
theorem isProbabilityMeasure_combSkeletonVertexMMS (hd : 2 ≤ d) :
    IsProbabilityMeasure (combSkeletonVertexMMS P (by omega)).reference := by
  have : IsProbabilityMeasure (boundaryVertexMMS P (by omega)).reference :=
    isProbabilityMeasure_boundaryVertexMMS P hd
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (CombGraphVertex P)) =
      ⋃ u ∈ (Finset.univ : Finset (CombGraphVertex P)), ({u} : Set _) :=
    (Set.eq_univ_of_forall fun z ↦ mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, mem_singleton z⟩).symm
  have huniv_X : (Set.univ : Set (boundaryVoronoiDiscretization P (by omega)).NetCarrier) =
      ⋃ x ∈ (Finset.univ : Finset _), ({x} : Set _) :=
    (Set.eq_univ_of_forall fun z ↦ mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, mem_singleton z⟩).symm
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a),
    ← Equiv.sum_comp (boundaryNetEquivCombGraph P (by omega))]
  simp_rw [combSkeletonVertexMMS_mass_eq_boundary]
  rw [← measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a), ← huniv_X]
  exact measure_univ

/-- Upper bound `euclideanWalkLen P w ≤ maxEdgeLength P * w.length` along every $1$-skeleton walk.
-/
theorem euclideanWalkLen_le_maxEdgeLength_mul_length {u v : P.Vertex}
    (w : P.oneSkeleton.Walk u v) :
    euclideanWalkLen P w ≤ maxEdgeLength P * (w.length : ℝ) := by
  induction w with
  | nil => simp [euclideanWalkLen]
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, euclideanWalkLen]
    linarith [edge_le_maxEdgeLength P hadj]

/-- Pairwise sandwich $\ell_{\min}\,d_G(u, v) \le d_G^{\mathrm{path}}(u, v) \le
\ell_{\max}\,d_G(u, v)$ between combinatorial and Euclidean $1$-skeleton distances (`L2191`). -/
theorem combDist_sandwich_euclideanSkeletonPathDist (hd : 1 ≤ d) (u v : P.Vertex) :
    minEdgeLength P * (P.oneSkeleton.dist u v : ℝ) ≤ euclideanSkeletonPathDist P u v ∧
      euclideanSkeletonPathDist P u v ≤ maxEdgeLength P * (P.oneSkeleton.dist u v : ℝ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
    have hlen : (P.oneSkeleton.dist u v : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast SimpleGraph.dist_le w
    calc minEdgeLength P * (P.oneSkeleton.dist u v : ℝ)
        ≤ minEdgeLength P * (w.length : ℝ) :=
          mul_le_mul_of_nonneg_left hlen (minEdgeLength_pos P hd).le
      _ ≤ euclideanWalkLen P w := minEdgeLength_mul_length_le_euclideanWalkLen P w
      _ = euclideanSkeletonPathDist P u v := hw
  · obtain ⟨w, hw⟩ := P.oneSkeleton_connected.exists_walk_length_eq_dist u v
    calc euclideanSkeletonPathDist P u v
        ≤ euclideanWalkLen P w := euclideanSkeletonPathDist_le_walk P w
      _ ≤ maxEdgeLength P * (w.length : ℝ) := euclideanWalkLen_le_maxEdgeLength_mul_length P w
      _ = maxEdgeLength P * (P.oneSkeleton.dist u v : ℝ) := by rw [hw]

/-- Multiplicative distortion parameter
$\Lambda_G(P) := (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)$ on $(V, d_G, m_V)$
(`L2162`). -/
def graphLambdaScale : ℝ :=
  maxEdgeLength P / minEdgeLength P * boundaryStretchFactor P

/-- Additive roughness scale
$h_G(P) := 4\,\varsigma_{\partial P}(P)\,R_{\partial P}(P) / \ell_{\min}$ on $(V, d_G, m_V)$
(`L2163`). -/
def graphAdditiveScale (hd : 1 ≤ d) : ℝ :=
  4 * boundaryStretchFactor P * boundaryVoronoiRadius P hd / minEdgeLength P

/-- Calibrated $K = 0$ vacuity ratio
$\kappa_{\Lambda, G}(P) := 4\,\Lambda_G(P)\,h_G(P) / \Delta(P)$ on $(V, d_G, m_V)$ (`L2167`). -/
def graphCalibratedRatio (hd : 1 ≤ d) : ℝ :=
  4 * graphLambdaScale P * graphAdditiveScale P hd / (P.combDiam : ℝ)

/-- **Corollary (`cor_graph_multiplicative_rough_cd`, `cor:graph-multiplicative-rough-cd`,
Parts 1–2, `AlexandrovSpectralPolytopes-2026.tex` L2154–2174)**:
let $P \subset \mathbb{R}^d$ ($d \ge 3$) be a full-dimensional compact convex $d$-polytope with
edge-length bounds $\ell_{\min} = \text{`minEdgeLength P`}$,
$\ell_{\max} = \text{`maxEdgeLength P`}$, stretch factor
$\varsigma_{\partial P}(P) = \text{`boundaryStretchFactor P`}$, and Voronoi covering radius
$R_{\partial P}(P) = \text{`boundaryVoronoiRadius P`}$.
1. *Weighted $1$-skeleton path metric*: $(V, d_G^{\mathrm{path}}, m_V)$ (`skeletonPathVertexMMS P`)
   satisfies weak $(\varsigma_{\partial P}(P),
   4\,\varsigma_{\partial P}(P)\,R_{\partial P}(P))\text{-}\mathsf{CD}(0, d - 1)$,
   lying strictly below the $K = 0$ vacuity threshold of `thm_sharp_vacuity_calibration` iff
   $16\,\varsigma_{\partial P}(P)^2 R_{\partial P}(P) <
   \operatorname{diam}(V, d_G^{\mathrm{path}})$.
2. *Unweighted combinatorial graph metric*: $(V, d_G, m_V)$ (`combSkeletonVertexMMS P`) satisfies
   weak $(\Lambda_G, h_G)\text{-}\mathsf{CD}(0, d - 1)$ with
   $\Lambda_G = (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)$ and
   $h_G = 4\,\varsigma_{\partial P}(P)\,R_{\partial P}(P) / \ell_{\min}$, whose calibrated
   $K = 0$ vacuity ratio satisfies
   $\kappa_{\Lambda, G}(P) = 16\,\varsigma_{\partial P}(P)^2\,\ell_{\max}\,R_{\partial P}(P) /
   (\ell_{\min}^2\,\Delta(P)) > 0$,
   $\kappa_{\Lambda, G}(P) < 1 \iff
   h_G < \operatorname{diam}(\operatorname{supp}[m_V], d_G) / (4\,\Lambda_G)$,
   and for simplicial $P$ obeys
   $\kappa_{\Lambda, G}(P) \le 16\sqrt{\frac{d - 1}{2 d}}\,\varsigma_{\partial P}(P)^2
   (\ell_{\max} / \ell_{\min})^2 / \Delta(P)$. -/
theorem cor_graph_multiplicative_rough_cd {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    let hd1 : 1 ≤ d := by omega
    let ς := boundaryStretchFactor P
    let R := boundaryVoronoiRadius P hd1
    let h_path := 4 * ς * R
    let Λ_G := graphLambdaScale P
    let h_G := graphAdditiveScale P hd1
    -- Part (1): Weighted `1`-skeleton path metric `(V, d_G^{path}, m_V)`
    (RoughLambdaCD (skeletonPathVertexMMS P hd1) ς h_path ((d : ℝ) - 1) ∧
      Metric.diam (skeletonPathVertexMMS P hd1).support =
        Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ∧
      (h_path < Metric.diam (skeletonPathVertexMMS P hd1).support / (4 * ς) ↔
        16 * ς ^ 2 * R < Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)))) ∧
    -- Part (2): Unweighted combinatorial graph metric `(V, d_G, m_V)`
    (RoughLambdaCD (combSkeletonVertexMMS P hd1) Λ_G h_G ((d : ℝ) - 1) ∧
      Metric.diam (combSkeletonVertexMMS P hd1).support = (P.combDiam : ℝ) ∧
      graphCalibratedRatio P hd1 =
        16 * ς ^ 2 * maxEdgeLength P * R / (minEdgeLength P ^ 2 * (P.combDiam : ℝ)) ∧
      0 < graphCalibratedRatio P hd1 ∧
      (graphCalibratedRatio P hd1 < 1 ↔
        h_G < Metric.diam (combSkeletonVertexMMS P hd1).support / (4 * Λ_G)) ∧
      (IsSimplicialPolytope P →
        graphCalibratedRatio P hd1 ≤
          16 * Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * ς ^ 2 *
            (maxEdgeLength P / minEdgeLength P) ^ 2 / (P.combDiam : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set ς := boundaryStretchFactor P
  set R := boundaryVoronoiRadius P hd1
  set h_path := 4 * ς * R
  set Λ_G := graphLambdaScale P
  set h_G := graphAdditiveScale P hd1
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hς_ge1 : 1 ≤ ς := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < ς := zero_lt_one.trans_le hς_ge1
  have hR_pos : 0 < R := boundaryVoronoiRadius_pos P hd2
  have hl_min_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hl_max_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hΔ_pos : 0 < (P.combDiam : ℝ) := by
    exact_mod_cast CombGraphVertex.combDiam_pos P hd2
  have : IsProbabilityMeasure (boundaryVertexMMS P hd1).reference :=
    isProbabilityMeasure_boundaryVertexMMS P hd2
  have : IsProbabilityMeasure (skeletonPathVertexMMS P hd1).reference :=
    isProbabilityMeasure_skeletonPathVertexMMS P hd2
  have : IsProbabilityMeasure (combSkeletonVertexMMS P hd1).reference :=
    isProbabilityMeasure_combSkeletonVertexMMS P hd2
  -- Extract Part (1) of MainTheorem D (`thm_calibrated_rough_curvature`):
  have hCD_V : RoughCD (boundaryVertexMMS P hd1) (4 * R) 0 ((d : ℝ) - 1) :=
    (thm_calibrated_rough_curvature P hd).1
  have hm_V_pos : ∀ x : (boundaryVoronoiDiscretization P hd1).NetCarrier,
      0 < (boundaryVertexMMS P hd1).reference {x} :=
    boundaryVertexMMS_singleton_pos P hd2
  -- Helper identifying `dist x₁ x₂` on `NetCarrier` with intrinsic vertex distance:
  have hdist_net : ∀ x₁ x₂ : (boundaryVoronoiDiscretization P hd1).NetCarrier,
      dist x₁ x₂ = dist
        (vertexBoundaryPoint P hd1 ((vertexEquivBoundaryNetCarrier P hd1).symm x₁))
        (vertexBoundaryPoint P hd1 ((vertexEquivBoundaryNetCarrier P hd1).symm x₂)) := by
    intro x₁ x₂
    change dist x₁.1 x₂.1 = _
    have hx₁ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivBoundaryNetCarrier P hd1).symm x₁)
    have hx₂ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivBoundaryNetCarrier P hd1).symm x₂)
    rw [Equiv.apply_symm_apply] at hx₁ hx₂
    rw [hx₁, hx₂]
  -- Part (1): Transfer along `boundaryNetEquivSkeletonPath P hd1` (`a = 1`, `b = ς`):
  have hLCD_path : RoughLambdaCD (skeletonPathVertexMMS P hd1) ς h_path ((d : ℝ) - 1) := by
    have hraw := roughLambdaCD_of_equiv_bilipschitz
      (boundaryVertexMMS P hd1) (skeletonPathVertexMMS P hd1) hm_V_pos
      (boundaryNetEquivSkeletonPath P hd1) (skeletonPathVertexMMS_mass_eq_boundary P hd1)
      zero_lt_one hς_pos hN_ge1
      (fun y₁ y₂ ↦ by
        rw [one_mul, hdist_net,
          boundaryNetEquivSkeletonPath_symm_toVertex P hd1 y₁,
          boundaryNetEquivSkeletonPath_symm_toVertex P hd1 y₂]
        exact boundaryDist_le_euclideanSkeletonPathDist P hd2 y₁ y₂)
      (fun x₁ x₂ ↦ by
        rw [hdist_net]
        exact euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 _ _)
      hCD_V
    have hab : 1 * ς = ς := one_mul ς
    have hbh : ς * (4 * R) = h_path := by dsimp [h_path]; ring
    rwa [hab, hbh] at hraw
  have hdiam_path :
      Metric.diam (skeletonPathVertexMMS P hd1).support =
        Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) := by
    rw [support_skeletonPathVertexMMS_eq_univ P hd2]
  have hcalib_path :
      h_path < Metric.diam (skeletonPathVertexMMS P hd1).support / (4 * ς) ↔
        16 * ς ^ 2 * R < Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) := by
    rw [hdiam_path, lt_div_iff₀ (mul_pos (by norm_num) hς_pos)]
    have hmul : h_path * (4 * ς) = 16 * ς ^ 2 * R := by dsimp [h_path]; ring
    rw [hmul]
  -- Part (2): Transfer along `boundaryNetEquivCombGraph P hd1` (`a = ℓ_max`, `b = ς / ℓ_min`):
  have hLCD_comb : RoughLambdaCD (combSkeletonVertexMMS P hd1) Λ_G h_G ((d : ℝ) - 1) := by
    have hb_pos : 0 < ς / minEdgeLength P := div_pos hς_pos hl_min_pos
    have hraw := roughLambdaCD_of_equiv_bilipschitz
      (boundaryVertexMMS P hd1) (combSkeletonVertexMMS P hd1) hm_V_pos
      (boundaryNetEquivCombGraph P hd1) (combSkeletonVertexMMS_mass_eq_boundary P hd1)
      hl_max_pos hb_pos hN_ge1
      (fun y₁ y₂ ↦ by
        rw [hdist_net,
          boundaryNetEquivCombGraph_symm_toVertex P hd1 y₁,
          boundaryNetEquivCombGraph_symm_toVertex P hd1 y₂]
        exact (boundaryDist_le_euclideanSkeletonPathDist P hd2 y₁ y₂).trans
          (combDist_sandwich_euclideanSkeletonPathDist P hd1 y₁ y₂).2)
      (fun x₁ x₂ ↦ by
        rw [hdist_net]
        set u₁ := (vertexEquivBoundaryNetCarrier P hd1).symm x₁
        set u₂ := (vertexEquivBoundaryNetCarrier P hd1).symm x₂
        have h1 : minEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) ≤
            euclideanSkeletonPathDist P u₁ u₂ :=
          (combDist_sandwich_euclideanSkeletonPathDist P hd1 u₁ u₂).1
        have h2 : euclideanSkeletonPathDist P u₁ u₂ ≤
            ς * dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) :=
          euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 u₁ u₂
        have hle := h1.trans h2
        change (P.oneSkeleton.dist u₁ u₂ : ℝ) ≤
          (ς / minEdgeLength P) *
            dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂)
        rw [div_mul_eq_mul_div, le_div_iff₀ hl_min_pos, mul_comm]
        exact hle)
      hCD_V
    have hab : maxEdgeLength P * (ς / minEdgeLength P) = Λ_G := by
      dsimp [Λ_G, graphLambdaScale]
      ring
    have hbh : ς / minEdgeLength P * (4 * R) = h_G := by
      dsimp [h_G, graphAdditiveScale]
      ring
    rwa [hab, hbh] at hraw
  have hdiam_comb :
      Metric.diam (combSkeletonVertexMMS P hd1).support = (P.combDiam : ℝ) := by
    rw [support_combSkeletonVertexMMS_eq_univ P hd2, CombGraphVertex.diam_univ_eq_combDiam]
  have hκ_eq :
      graphCalibratedRatio P hd1 =
        16 * ς ^ 2 * maxEdgeLength P * R / (minEdgeLength P ^ 2 * (P.combDiam : ℝ)) := by
    unfold graphCalibratedRatio graphLambdaScale graphAdditiveScale
    dsimp only [ς, R]
    field_simp [hl_min_pos.ne', hΔ_pos.ne']
    ring
  have hκ_pos : 0 < graphCalibratedRatio P hd1 := by
    rw [hκ_eq]
    exact v3_graph_transfer_kappa_pos hς_pos hl_max_pos hR_pos hl_min_pos hΔ_pos
  have hΛ_pos : 0 < Λ_G := mul_pos (div_pos hl_max_pos hl_min_pos) hς_pos
  have hcalib_comb :
      graphCalibratedRatio P hd1 < 1 ↔
        h_G < Metric.diam (combSkeletonVertexMMS P hd1).support / (4 * Λ_G) := by
    rw [hdiam_comb]
    unfold graphCalibratedRatio
    dsimp only [Λ_G, h_G]
    rw [div_lt_one hΔ_pos, lt_div_iff₀ (mul_pos (by norm_num) hΛ_pos)]
    constructor <;> intro h <;> linarith
  have hjung_comb : IsSimplicialPolytope P →
      graphCalibratedRatio P hd1 ≤
        16 * Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * ς ^ 2 *
          (maxEdgeLength P / minEdgeLength P) ^ 2 / (P.combDiam : ℝ) := by
    intro hS
    have hR_jung : R ≤ Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P :=
      (lem_jung_voronoi_radius_simplicial P hd2 hS).1
    rw [hκ_eq]
    calc 16 * ς ^ 2 * maxEdgeLength P * R / (minEdgeLength P ^ 2 * (P.combDiam : ℝ))
        ≤ 16 * ς ^ 2 * maxEdgeLength P *
            (Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * maxEdgeLength P) /
            (minEdgeLength P ^ 2 * (P.combDiam : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hR_jung (by positivity)
      _ = 16 * Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * ς ^ 2 *
            (maxEdgeLength P / minEdgeLength P) ^ 2 / (P.combDiam : ℝ) := by
          field_simp [hl_min_pos.ne', hΔ_pos.ne']
  exact ⟨⟨hLCD_path, hdiam_path, hcalib_path⟩,
    ⟨hLCD_comb, hdiam_comb, hκ_eq, hκ_pos, hcalib_comb, hjung_comb⟩⟩

end GraphCurvatureTransfer

/-! ### 4. Sharpened $L^2$ Transversal Strip $\mathbb{D}$-Defect (`lem_strip_sturm_defect_const`) -/

section StripSturmDefectL2

/-- Sharpened $L^2$ Sturm transportation defect constant
$\tau_{\mathrm{strip}} := \frac{3 / 2 - \sqrt{2}}{256} > 0$
(`lem:strip-sturm-defect`, `AlexandrovSpectralPolytopes-2026.tex` L2204). -/
def stripSturmDefectConst : ℝ :=
  (3 / 2 - Real.sqrt 2) / 256

theorem stripSturmDefectConst_pos : 0 < stripSturmDefectConst :=
  v3_strip_sturm_tau_pos

private theorem gt_measurableSet_rect2 (a₁ b₁ a₂ b₂ : ℝ) :
    MeasurableSet {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} :=
  ((isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurableSet

private theorem gt_volume_rect2 {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (_h₂ : a₂ ≤ b₂) :
    volume {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  let R_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Icc a₁ b₁ else Set.Icc a₂ b₂
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' R_pi =
      {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := by
    ext x
    simp only [R_pi, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq]
  have hm_pi : MeasurableSet R_pi := MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm_pi.nullMeasurableSet]
  dsimp only [R_pi]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

/-- **Lemma (`lem_strip_sturm_defect_const`, `lem:strip-sturm-defect`,
`AlexandrovSpectralPolytopes-2026.tex` L2198–2230)**:
on $Q := [0, 1]^2 \subset \mathbb{R}^2$ equipped with the Euclidean metric and Lebesgue probability
measure `unitSquareMeasure`, the inward radial strip discretization `transversalStripMeasure q`
supported on the $4q$-bin perimeter cycle $P_q$ (`StripSubdivIndex q`) satisfies
$\mathbb{D}((Q, d_{\mathbb{R}^2}, \mu_Q), (P_q, d_{\mathrm{cyc}}, m_q)) \ge
\tau_{\mathrm{strip}} = (3 / 2 - \sqrt{2}) / 256 > 0$ for every integer $q \ge 2$. -/
theorem lem_strip_sturm_defect_const :
    0 < stripSturmDefectConst ∧
      ∀ ⦃q : ℕ⦄, 2 ≤ q →
        ENNReal.ofReal stripSturmDefectConst ≤
          TauCeti.sturmEDist 2 unitSquareMeasure (transversalStripMeasure q) := by
  refine ⟨stripSturmDefectConst_pos, fun q hq ↦ ?_⟩
  have hm : max q 1 = q := max_eq_left (by omega)
  -- Local bin-index and cycle-distance helpers:
  have hbin_bounds : ∀ {s : ℝ}, 3 / 8 ≤ s → s ≤ 5 / 8 →
      8 * stripBinIdx q s ≤ 5 * q ∧ 3 * q < 8 * stripBinIdx q s + 8 ∧ stripBinIdx q s < q := by
    intro s hs1 hs2
    have hs_nonneg : 0 ≤ s := by linarith
    have hmax : max s 0 = s := max_eq_left hs_nonneg
    have hprod_nonneg : 0 ≤ (q : ℝ) * s := mul_nonneg (Nat.cast_nonneg q) hs_nonneg
    have hlt_q : Nat.floor ((q : ℝ) * s) < q := by
      refine (Nat.floor_lt hprod_nonneg).mpr ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      nlinarith
    have hbin_eq : stripBinIdx q s = Nat.floor ((q : ℝ) * s) := by
      simp only [stripBinIdx, hmax]
      exact min_eq_left (by omega)
    rw [hbin_eq]
    set k := Nat.floor ((q : ℝ) * s)
    have hk_le : (k : ℝ) ≤ (q : ℝ) * s := Nat.floor_le hprod_nonneg
    have hk_gt : (q : ℝ) * s < (k : ℝ) + 1 := Nat.lt_floor_add_one ((q : ℝ) * s)
    have h1_real : (8 * k : ℝ) ≤ (5 * q : ℝ) := by nlinarith
    have h2_real : (3 * q : ℝ) < (8 * k + 8 : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast h1_real, by exact_mod_cast h2_real, hlt_q⟩
  have hdist_bot_top : ∀ {i j : StripSubdivIndex q} {kb kt : ℕ},
      8 * kb ≤ 5 * q → 3 * q < 8 * kb + 8 → kb < q →
      8 * kt ≤ 5 * q → 3 * q < 8 * kt + 8 → kt < q →
      i.val.1 = kb → j.val.1 = 2 * q + kt → (3 : ℝ) / 2 ≤ dist i j := by
    intro i j kb kt hkb1 hkb2 hkb_lt hkt1 hkt2 hkt_lt hi hj
    let ai : ℕ := i.val.1
    let aj : ℕ := j.val.1
    have hai : ai = kb := hi
    have haj : aj = 2 * q + kt := hj
    have hcyc : 3 * q ≤ 2 * cycleNatDist (4 * max q 1) ai aj := by
      rw [hm, hai, haj]
      unfold cycleNatDist
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    change (3 : ℝ) / 2 ≤ (cycleNatDist (4 * max q 1) ai aj : ℝ) / (max q 1 : ℝ)
    have hm_real : (max q 1 : ℝ) = (q : ℝ) := by exact_mod_cast hm
    rw [hm_real, div_le_div_iff₀ two_pos hq_pos]
    have hcyc' : 3 * q ≤ cycleNatDist (4 * max q 1) ai aj * 2 := by omega
    exact_mod_cast hcyc'
  -- Bound `sturmEDist 2` directly in `L²` (`L2216–2230`):
  refine TauCeti.le_sturmEDist fun f hf π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let S_bot : Set (StripSubdivIndex q) :=
    {i | ∃ k : ℕ, 8 * k ≤ 5 * q ∧ 3 * q < 8 * k + 8 ∧ k < q ∧ i.val.1 = k}
  let S_top : Set (StripSubdivIndex q) :=
    {i | ∃ k : ℕ, 8 * k ≤ 5 * q ∧ 3 * q < 8 * k + 8 ∧ k < q ∧ i.val.1 = 2 * q + k}
  let R_bot : Set (Euc 2) :=
    {x : Euc 2 | x 0 ∈ Set.Icc (7 / 16) (9 / 16) ∧ x 1 ∈ Set.Icc 0 (1 / 16)}
  let R_top : Set (Euc 2) :=
    {x : Euc 2 | x 0 ∈ Set.Icc (7 / 16) (9 / 16) ∧ x 1 ∈ Set.Icc (15 / 16) 1}
  have hR_bot_sub_sq : R_bot ⊆ unitSquare2 := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hR_top_sub_sq : R_top ⊆ unitSquare2 := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], hx.2.2⟩⟩
  have hR_bot_vol : volume R_bot = ENNReal.ofReal (1 / 128) := by
    rw [gt_volume_rect2 (by norm_num) (by norm_num)]
    norm_num
  have hR_top_vol : volume R_top = ENNReal.ofReal (1 / 128) := by
    rw [gt_volume_rect2 (by norm_num) (by norm_num)]
    norm_num
  have hR_bot_maps : R_bot ⊆ stripClassifier q ⁻¹' S_bot := by
    intro x hx
    have hc1 : x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1 :=
      ⟨by linarith [hx.2.2], abs_le.mpr ⟨by linarith [hx.1.1, hx.2.2],
        by linarith [hx.1.2, hx.2.2]⟩⟩
    set s := 1 / 2 + (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) with hs_def
    have hden_pos : 0 < 2 * (1 / 2 - x 1) := by linarith [hx.2.2]
    have hs1 : 3 / 8 ≤ s := by
      have : -(1 / 8) ≤ (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) := by
        rw [le_div_iff₀ hden_pos]; linarith [hx.1.1, hx.2.2]
      linarith [hs_def]
    have hs2 : s ≤ 5 / 8 := by
      have : (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hden_pos]; linarith [hx.1.2, hx.2.2]
      linarith [hs_def]
    obtain ⟨hb1, hb2, hblt⟩ := hbin_bounds hs1 hs2
    refine ⟨stripBinIdx q s, hb1, hb2, hblt, ?_⟩
    have hcls : (stripClassifier q x).val.1 = stripBinIdx (max q 1) s := by
      unfold stripClassifier
      simp only [hc1, and_self, ↓reduceIte]
      rw [← hs_def]
    rw [hcls, hm]
  have hR_top_maps : R_top ⊆ stripClassifier q ⁻¹' S_top := by
    intro x hx
    have hnc1 : ¬ (x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1) :=
      fun h ↦ by linarith [h.1, hx.2.1]
    have hnc2 : ¬ (1 / 2 < x 0 ∧ |x 1 - 1 / 2| < x 0 - 1 / 2) := by
      rintro ⟨_, hlt⟩
      have habs : 7 / 16 ≤ |x 1 - 1 / 2| :=
        le_trans (by linarith [hx.2.1]) (le_abs_self _)
      linarith [hx.1.2]
    have hc3 : 1 / 2 < x 1 ∧ |x 0 - 1 / 2| ≤ x 1 - 1 / 2 :=
      ⟨by linarith [hx.2.1], abs_le.mpr ⟨by linarith [hx.1.1, hx.2.1],
        by linarith [hx.1.2, hx.2.1]⟩⟩
    set s := 1 / 2 - (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) with hs_def
    have hden_pos : 0 < 2 * (x 1 - 1 / 2) := by linarith [hx.2.1]
    have hs1 : 3 / 8 ≤ s := by
      have : (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hden_pos]; linarith [hx.1.2, hx.2.1]
      linarith [hs_def]
    have hs2 : s ≤ 5 / 8 := by
      have : -(1 / 8) ≤ (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) := by
        rw [le_div_iff₀ hden_pos]; linarith [hx.1.1, hx.2.1]
      linarith [hs_def]
    obtain ⟨hb1, hb2, hblt⟩ := hbin_bounds hs1 hs2
    refine ⟨stripBinIdx q s, hb1, hb2, hblt, ?_⟩
    have hcls : (stripClassifier q x).val.1 = 2 * max q 1 + stripBinIdx (max q 1) s := by
      unfold stripClassifier
      simp only [hnc1, hnc2, hc3, and_self, ↓reduceIte]
      rw [← hs_def]
    rw [hcls, hm]
  have hm_bot : ENNReal.ofReal (1 / 128) ≤ transversalStripMeasure q S_bot := by
    rw [transversalStripMeasure_eq_map,
      Measure.map_apply (measurable_stripClassifier q)
        (DiscreteMeasurableSpace.forall_measurableSet S_bot),
      ← hR_bot_vol]
    calc volume R_bot
        = unitSquareMeasure R_bot := by
            rw [unitSquareMeasure, Measure.restrict_apply (gt_measurableSet_rect2 _ _ _ _),
              Set.inter_eq_self_of_subset_left hR_bot_sub_sq]
      _ ≤ unitSquareMeasure (stripClassifier q ⁻¹' S_bot) := measure_mono hR_bot_maps
  have hm_top : ENNReal.ofReal (1 / 128) ≤ transversalStripMeasure q S_top := by
    rw [transversalStripMeasure_eq_map,
      Measure.map_apply (measurable_stripClassifier q)
        (DiscreteMeasurableSpace.forall_measurableSet S_top),
      ← hR_top_vol]
    calc volume R_top
        = unitSquareMeasure R_top := by
            rw [unitSquareMeasure, Measure.restrict_apply (gt_measurableSet_rect2 _ _ _ _),
              Set.inter_eq_self_of_subset_left hR_top_sub_sq]
      _ ≤ unitSquareMeasure (stripClassifier q ⁻¹' S_top) := measure_mono hR_top_maps
  have hπ_compl_zero : π (unitSquare2ᶜ ×ˢ Set.univ) = 0 := by
    rw [hπ.measure_prod_univ measurableSet_unitSquare2.compl, unitSquareMeasure,
      Measure.restrict_apply measurableSet_unitSquare2.compl,
      Set.compl_inter_self, measure_empty]
  have hπ_marginal (S : Set (StripSubdivIndex q)) :
      transversalStripMeasure q S ≤ π (unitSquare2 ×ˢ S) := by
    have huniv_eq : π (Set.univ ×ˢ S) = transversalStripMeasure q S :=
      hπ.measure_univ_prod (DiscreteMeasurableSpace.forall_measurableSet S)
    have hsub : (Set.univ : Set (Euc 2)) ×ˢ S ⊆
        (unitSquare2 ×ˢ S) ∪ (unitSquare2ᶜ ×ˢ Set.univ) := by
      rintro ⟨x, i⟩ ⟨_, hi⟩
      by_cases hx : x ∈ unitSquare2
      · exact Or.inl ⟨hx, hi⟩
      · exact Or.inr ⟨hx, trivial⟩
    calc transversalStripMeasure q S
        = π (Set.univ ×ˢ S) := huniv_eq.symm
      _ ≤ π ((unitSquare2 ×ˢ S) ∪ (unitSquare2ᶜ ×ˢ Set.univ)) := measure_mono hsub
      _ ≤ π (unitSquare2 ×ˢ S) + π (unitSquare2ᶜ ×ˢ Set.univ) := measure_union_le _ _
      _ = π (unitSquare2 ×ˢ S) := by rw [hπ_compl_zero, add_zero]
  let U_bot : Set (Euc 2 × StripSubdivIndex q) := unitSquare2 ×ˢ S_bot
  let U_top : Set (Euc 2 × StripSubdivIndex q) := unitSquare2 ×ˢ S_top
  have hU_bot_meas : MeasurableSet U_bot :=
    measurableSet_unitSquare2.prod (DiscreteMeasurableSpace.forall_measurableSet S_bot)
  have hU_top_meas : MeasurableSet U_top :=
    measurableSet_unitSquare2.prod (DiscreteMeasurableSpace.forall_measurableSet S_top)
  have hprod_mass : ENNReal.ofReal (1 / 16384) ≤ (π.prod π) (U_bot ×ˢ U_top) := by
    have hmul : ENNReal.ofReal (1 / 16384) =
        ENNReal.ofReal (1 / 128) * ENNReal.ofReal (1 / 128) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [Measure.prod_prod, hmul]
    exact mul_le_mul' (hm_bot.trans (hπ_marginal S_bot)) (hm_top.trans (hπ_marginal S_top))
  -- Pointwise squared-distance lower bound on `U_bot ×ˢ U_top` via `v3_strip_l2_sq_sum_ge`:
  let F_cross : Euc 2 × StripSubdivIndex q → ℝ≥0∞ := fun z ↦ f z.1 z.2
  have hF_meas : Measurable F_cross := hf.continuous.measurable
  have hF_sq_meas : Measurable (fun z ↦ F_cross z ^ (2 : ℝ)) := hF_meas.pow_const (2 : ℝ)
  have hsq_gap_pt : ∀ p ∈ U_bot ×ˢ U_top,
      ENNReal.ofReal ((3 / 2 - Real.sqrt 2) ^ 2 / 2) ≤
        F_cross p.1 ^ (2 : ℝ) + F_cross p.2 ^ (2 : ℝ) := by
    rintro ⟨⟨x₁, i₁⟩, ⟨x₂, i₂⟩⟩ ⟨⟨hx₁, kb, hkb1, hkb2, hkb_lt, hi₁⟩,
      ⟨hx₂, kt, hkt1, hkt2, hkt_lt, hi₂⟩⟩
    have hd_ij : ENNReal.ofReal (3 / 2) ≤ edist i₁ i₂ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (hdist_bot_top hkb1 hkb2 hkb_lt hkt1 hkt2 hkt_lt hi₁ hi₂)
    have hd_xy : edist x₁ x₂ ≤ ENNReal.ofReal (Real.sqrt 2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_le_sqrt_two_of_mem_unitSquare2 hx₁ hx₂)
    have htri : edist i₁ i₂ ≤ edist x₁ x₂ + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) := by
      have hstep : f x₁ i₂ ≤ edist x₁ x₂ + f x₂ i₂ := hf.le_edist_add_left x₁ x₂ i₂
      calc edist i₁ i₂
          ≤ f x₁ i₁ + f x₁ i₂ := hf.edist_right_le x₁ i₁ i₂
        _ ≤ f x₁ i₁ + (edist x₁ x₂ + f x₂ i₂) := by gcongr
        _ = edist x₁ x₂ + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) := by ac_rfl
    have hbound : ENNReal.ofReal (3 / 2) ≤
        ENNReal.ofReal (Real.sqrt 2) + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) :=
      hd_ij.trans (htri.trans (by gcongr))
    rcases eq_or_ne (F_cross (x₁, i₁)) ∞ with ha_top | ha_fin
    · dsimp only
      rw [ha_top, ENNReal.top_rpow_of_pos two_pos, top_add]
      exact le_top
    · rcases eq_or_ne (F_cross (x₂, i₂)) ∞ with hb_top | hb_fin
      · dsimp only
        rw [hb_top, ENNReal.top_rpow_of_pos two_pos, add_top]
        exact le_top
      · set a := (F_cross (x₁, i₁)).toReal
        set b := (F_cross (x₂, i₂)).toReal
        have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
        have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
        have ha_eq : F_cross (x₁, i₁) = ENNReal.ofReal a := (ENNReal.ofReal_toReal ha_fin).symm
        have hb_eq : F_cross (x₂, i₂) = ENNReal.ofReal b := (ENNReal.ofReal_toReal hb_fin).symm
        have hsum_enn :
            ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal (Real.sqrt 2 + a + b) := by
          calc ENNReal.ofReal (3 / 2)
              ≤ ENNReal.ofReal (Real.sqrt 2) + (ENNReal.ofReal a + ENNReal.ofReal b) := by
                rwa [← ha_eq, ← hb_eq]
            _ = ENNReal.ofReal (Real.sqrt 2 + a + b) := by
                rw [← ENNReal.ofReal_add ha_nn hb_nn,
                  ← ENNReal.ofReal_add (Real.sqrt_nonneg 2) (add_nonneg ha_nn hb_nn), add_assoc]
        have hreal : (3 : ℝ) / 2 ≤ Real.sqrt 2 + a + b :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_enn
        have hsq_real : (3 / 2 - Real.sqrt 2) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 :=
          v3_strip_l2_sq_sum_ge hreal
        dsimp only
        rw [ha_eq, hb_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg hb_nn zero_le_two, Real.rpow_two, Real.rpow_two,
          ← ENNReal.ofReal_add (sq_nonneg a) (sq_nonneg b)]
        exact ENNReal.ofReal_le_ofReal hsq_real
  -- Integrate over `π.prod π` and divide by `2` before taking square roots (`L2224–2230`):
  have hint_fst : ∫⁻ p, F_cross p.1 ^ (2 : ℝ) ∂(π.prod π) = ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π := by
    rw [lintegral_prod (fun p ↦ F_cross p.1 ^ (2 : ℝ))
      (hF_sq_meas.comp measurable_fst).aemeasurable]
    simp [lintegral_const, measure_univ]
  have hint_snd : ∫⁻ p, F_cross p.2 ^ (2 : ℝ) ∂(π.prod π) = ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π := by
    rw [lintegral_prod (fun p ↦ F_cross p.2 ^ (2 : ℝ))
      (hF_sq_meas.comp measurable_snd).aemeasurable]
    simp [lintegral_const, measure_univ]
  let P2 := (Euc 2 × StripSubdivIndex q) × (Euc 2 × StripSubdivIndex q)
  have htwo_int : 2 * ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π =
      ∫⁻ p : P2, (F_cross p.1 ^ (2 : ℝ) + F_cross p.2 ^ (2 : ℝ)) ∂(π.prod π) := by
    rw [lintegral_add_left (f := fun p : P2 ↦ F_cross p.1 ^ (2 : ℝ))
      (hF_sq_meas.comp measurable_fst), hint_fst, hint_snd, two_mul]
  have htwo_lb : 2 * ENNReal.ofReal (stripSturmDefectConst ^ 2) ≤
      2 * ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π := by
    have hconst : 2 * ENNReal.ofReal (stripSturmDefectConst ^ 2) =
        ENNReal.ofReal ((3 / 2 - Real.sqrt 2) ^ 2 / 2) * ENNReal.ofReal (1 / 16384) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) zero_le_two)]
      unfold stripSturmDefectConst
      congr 1
      ring
    rw [hconst, htwo_int]
    calc ENNReal.ofReal ((3 / 2 - Real.sqrt 2) ^ 2 / 2) * ENNReal.ofReal (1 / 16384)
        ≤ ENNReal.ofReal ((3 / 2 - Real.sqrt 2) ^ 2 / 2) * (π.prod π) (U_bot ×ˢ U_top) := by
          gcongr
      _ = ∫⁻ _ in U_bot ×ˢ U_top,
            ENNReal.ofReal ((3 / 2 - Real.sqrt 2) ^ 2 / 2) ∂(π.prod π) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ p in U_bot ×ˢ U_top,
            (F_cross p.1 ^ (2 : ℝ) + F_cross p.2 ^ (2 : ℝ)) ∂(π.prod π) :=
          setLIntegral_mono' (hU_bot_meas.prod hU_top_meas) hsq_gap_pt
      _ ≤ ∫⁻ p, (F_cross p.1 ^ (2 : ℝ) + F_cross p.2 ^ (2 : ℝ)) ∂(π.prod π) :=
          setLIntegral_le_lintegral _ _
  have hsq_lb : ENNReal.ofReal (stripSturmDefectConst ^ 2) ≤ ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π := by
    calc ENNReal.ofReal (stripSturmDefectConst ^ 2)
        = (2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (stripSturmDefectConst ^ 2)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π) := by gcongr
      _ = ∫⁻ z, F_cross z ^ (2 : ℝ) ∂π := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have htau_nn : 0 ≤ stripSturmDefectConst := stripSturmDefectConst_pos.le
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hF_meas.aemeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  calc ENNReal.ofReal stripSturmDefectConst
      = ENNReal.ofReal ((stripSturmDefectConst ^ 2) ^ (2 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast stripSturmDefectConst 2, Nat.cast_ofNat,
          ← Real.rpow_mul htau_nn, mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
    _ = ENNReal.ofReal (stripSturmDefectConst ^ 2) ^ (2 : ℝ)⁻¹ :=
        (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)).symm
    _ ≤ (∫⁻ z, F_cross z ^ (2 : ℝ) ∂π) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hsq_lb (by positivity)

end StripSturmDefectL2

end RoughRicciPolytopes

end
