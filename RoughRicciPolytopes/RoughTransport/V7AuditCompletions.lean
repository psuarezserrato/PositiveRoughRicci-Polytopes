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

public import RoughRicciPolytopes.RoughTransport.PositiveRoughConsequences
public import RoughRicciPolytopes.RoughTransport.VacuityAndCouplings
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.RenyiEntropy
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# V7 Audit §4.2, §4.6, and §4.7 Completions (`DCG-W1`)

This strictly additive leaf module closes Audit §4.2, §4.6, and §4.7 of
`independent_project_audit.md` without modifying any existing V1–V7 module:

1. **Audit §4.2 (Optimal-Coupling $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$)**:
   Reuses `RoughCDOpt` and `RoughCDsOpt` from `RoughTransport/VacuityAndCouplings.lean` (without
   redefining them) and introduces `RoughLambdaCDGenOpt` and `RoughLambdaCDsGenOpt` quantifying
   over quadratically optimal couplings `TauCeti.IsOptimalCoupling`, together with one-way
   implications `.toRoughLambdaCDGen` / `.toRoughLambdaCDsGen`, exact equivalences at $\Lambda = 1$
   and $K = 0$, and the exact $(\Lambda, h) = (1, 0)$ comparison
   `M.CurvatureDimension K N → RoughLambdaCDGenOpt M 1 0 K N → RoughLambdaCDGen M 1 0 K N`.
2. **Audit §4.6 ($\mathcal{P}_2^{\mathrm{ac}}$ Positive Rough Curvature Consequences)**:
   Defines `RoughCurvP2` over `TauCeti.WassersteinSpace 2 X` without bounded-support restrictions
   and proves `thm_BS_B_positive_consequences_p2` (all five `[BS:09, B:14]` inequalities without
   `Bornology.IsBounded M.support`, under `TauCeti.HasFiniteMoment 2 M.reference`).
3. **Audit §4.7 (General Sturm $\mathbb{D}$-Limit Stability, V7 Theorem 6 `thm:BS_Stability`)**:
   Proves `thm_BS_sturm_limit_stability` (Bonciocat–Sturm 2009 Thm. 4.9 / Bonciocat 2014 Thm. 5.1)
   showing that compact metric probability spaces converging in `TauCeti.sturmEDist 2` with
   `h_n → h`, `K_n → K` (and `N_n → N`) preserve weak `RoughCurv` and weak `RoughCD`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem v7_audit_strong_geod_eq_zero (t W : ℝ) :
    (1 - t) * (t * W) ^ 2 + t * ((1 - t) * W) ^ 2 ≤ t * (1 - t) * W ^ 2 + 0 ^ 2 := by
  nlinarith

-- tier: T0
theorem v7_audit_max_sub_triangle {dY dX f₀ f₁ h hn : ℝ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (htri : dY ≤ f₀ + dX + f₁) :
    max (dY - h) 0 ≤ max (dX - hn) 0 + f₀ + f₁ + |hn - h| := by
  have h1 : hn - h ≤ |hn - h| := le_abs_self _
  have h2 : dX - hn ≤ max (dX - hn) 0 := le_max_left _ _
  have h3 : 0 ≤ max (dX - hn) 0 := le_max_right _ _
  have h4 : 0 ≤ |hn - h| := abs_nonneg _
  exact max_le (by linarith) (by linarith)

-- tier: T0
theorem v7_audit_max_add_triangle {dX dY f₀ f₁ h hn : ℝ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (htri : dX ≤ f₀ + dY + f₁) :
    max (dX + hn) 0 ≤ max (dY + h) 0 + f₀ + f₁ + |hn - h| := by
  have h1 : hn - h ≤ |hn - h| := le_abs_self _
  have h2 : dY + h ≤ max (dY + h) 0 := le_max_left _ _
  have h3 : 0 ≤ max (dY + h) 0 := le_max_right _ _
  have h4 : 0 ≤ |hn - h| := abs_nonneg _
  exact max_le (by linarith) (by linarith)

-- tier: T0
theorem v7_audit_gauss_quad_bound {K R₀ r₁ x : ℝ} (hK : 0 < K)
    (hR : 0 ≤ R₀) (hr : 0 ≤ r₁) (hx : 64 / K + 4 * R₀ + 4 * r₁ + 4 ≤ x) :
    K / 16 * (R₀ + r₁ + x + 1) ^ 2 - K * (r₁ + x) ^ 2 / 8 ≤ -x := by
  have hA : R₀ + 1 ≤ x / 4 := by
    have : 0 < 64 / K := div_pos (by norm_num) hK
    linarith
  have hsq : (R₀ + r₁ + x + 1) ^ 2 ≤ 2 * (r₁ + x) ^ 2 - x ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - 4 * (R₀ + 1)), sq_nonneg r₁]
  have hxK : 64 / K ≤ x := by linarith
  have hKx : 64 ≤ x * K := (div_le_iff₀ hK).mp hxK
  have hx0 : 0 ≤ x := by linarith [div_pos (by norm_num : (0 : ℝ) < 64) hK]
  nlinarith

private theorem wassersteinSpace_coe_mk {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν) :
    ((TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hν : ProbabilityMeasure Y) : Measure Y) =
      ν :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (Measure.coe_toProbabilityMeasure ν)

private theorem ac_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {c : ℝ≥0∞} (hμν : μ ≤ c • ν) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 ↦
    le_antisymm ((hμν s).trans (by simp [h0])) bot_le

private theorem smul_measure_mono_left {α : Type*} [MeasurableSpace α]
    {c₁ c₂ : ℝ≥0∞} (h : c₁ ≤ c₂) (ν : Measure α) : c₁ • ν ≤ c₂ • ν :=
  Measure.le_iff.mpr fun s _ ↦ by
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' h le_rfl

private theorem rnDeriv_le_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0∞} (hμν : μ ≤ c • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ c :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ by
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hμν s)

private theorem ae_rnDeriv_ne_zero {α : Type*} [MeasurableSpace α] {μ m : Measure α}
    [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    ∀ᵐ x ∂μ, μ.rnDeriv m x ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, Decidable.not_not]
  have hs : MeasurableSet {x | μ.rnDeriv m x = 0} :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv μ m) measurable_const
  have hμ : μ {x | μ.rnDeriv m x = 0} = (m.withDensity (μ.rnDeriv m)) {x | μ.rnDeriv m x = 0} := by
    rw [Measure.withDensity_rnDeriv_eq μ m h]
  rw [hμ, withDensity_apply _ hs]
  have h0 : ∫⁻ x in {x | μ.rnDeriv m x = 0}, μ.rnDeriv m x ∂m =
      ∫⁻ _x in {x | μ.rnDeriv m x = 0}, (0 : ℝ≥0∞) ∂m :=
    setLIntegral_congr_fun hs fun x hx ↦ hx
  rw [h0, lintegral_zero]

private theorem ae_rnDeriv_ne_zero_and_ne_top {α : Type*} [MeasurableSpace α] {μ m : Measure α}
    [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    ∀ᵐ x ∂μ, μ.rnDeriv m x ≠ 0 ∧ μ.rnDeriv m x ≠ ∞ :=
  (ae_rnDeriv_ne_zero h).and (h.ae_le ((μ.rnDeriv_lt_top m).mono fun _ hlt ↦ hlt.ne))

private theorem ennreal_le_liminf_add {ι : Type*} {l : Filter ι} [l.NeBot] (u v : ι → ℝ≥0∞) :
    liminf u l + liminf v l ≤ liminf (fun i ↦ u i + v i) l := by
  set a := liminf u l
  set b := liminf v l
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
    exact liminf_le_liminf (.of_forall fun i ↦ le_add_self)
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]
    exact liminf_le_liminf (.of_forall fun i ↦ le_self_add)
  by_cases hat : a = ∞
  · rw [hat, top_add]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((eventually_lt_of_lt_liminf (by simpa [a, hat] using hc) (by isBoundedDefault)).mono
          fun i hi ↦ hi.le.trans (le_self_add (b := v i)))
  by_cases hbt : b = ∞
  · rw [hbt, add_top]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((eventually_lt_of_lt_liminf (by simpa [b, hbt] using hc) (by isBoundedDefault)).mono
          fun i hi ↦ hi.le.trans (le_add_of_nonneg_left (zero_le (a := u i))))
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hct : c ≠ ∞ :=
    (hc.trans_le (le_of_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hat, lt_top_iff_ne_top.mpr hbt⟩))).ne
  have hap : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hbp : 0 < b.toReal := ENNReal.toReal_pos hb0 hbt
  have hcp : c.toReal < a.toReal + b.toReal := by
    by_contra hge
    push Not at hge
    have h1 : a + b ≤ c := by
      rw [← ENNReal.ofReal_toReal hct, ← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_toReal hbt,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hge
    exact hc.not_ge h1
  let t : ℝ := (1 + c.toReal / (a.toReal + b.toReal)) / 2
  have ht0 : 0 < t := by
    have : 0 ≤ c.toReal / (a.toReal + b.toReal) :=
      div_nonneg ENNReal.toReal_nonneg (by positivity)
    dsimp [t]; linarith
  have ht1 : t < 1 := by
    have : c.toReal / (a.toReal + b.toReal) < 1 := (div_lt_one (by positivity)).mpr hcp
    dsimp [t]; linarith
  have hct_lt : c.toReal < t * (a.toReal + b.toReal) := by
    have h1 : c.toReal / (a.toReal + b.toReal) < t := by
      have : c.toReal / (a.toReal + b.toReal) < 1 := (div_lt_one (by positivity)).mpr hcp
      dsimp [t]; linarith
    exact (div_lt_iff₀ (by positivity)).mp h1
  have hxa : ENNReal.ofReal (t * a.toReal) < a := by
    by_contra hge
    push Not at hge
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hge
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    nlinarith
  have hyb : ENNReal.ofReal (t * b.toReal) < b := by
    by_contra hge
    push Not at hge
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hge
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    nlinarith
  have hc_le : c ≤ ENNReal.ofReal (t * a.toReal) + ENNReal.ofReal (t * b.toReal) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
      ← ENNReal.ofReal_toReal hct]
    exact ENNReal.ofReal_le_ofReal hct_lt.le
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_lt_liminf hxa (by isBoundedDefault),
    eventually_lt_of_lt_liminf hyb (by isBoundedDefault)] with i hui hvi
  exact hc_le.trans (add_le_add hui.le hvi.le)

private theorem ennreal_liminf_le_liminf_comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {f : κ → ι} {u : ι → ℝ≥0∞} (hf : Tendsto f l' l) :
    liminf u l ≤ liminf (fun k ↦ u (f k)) l' :=
  le_of_forall_lt_imp_le_of_dense fun _ hc ↦
    Filter.le_liminf_of_le (by isBoundedDefault)
      ((hf.eventually (eventually_lt_of_lt_liminf hc (by isBoundedDefault))).mono fun _ h ↦ h.le)

private theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {p : ℝ}
    (hxy : x ≤ y) (hp : p ≤ 0) : y ^ p ≤ x ^ p := by
  have h1 : y ^ (-(-p)) ≤ x ^ (-(-p)) := by
    rw [ENNReal.rpow_neg y (-p), ENNReal.rpow_neg x (-p)]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy (neg_nonneg.mpr hp))
  simpa only [neg_neg] using h1

private theorem distortionTau_abs_right {K N t θ : ℝ} (hN : 1 < N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.distortionTau K N t |θ| = TauCeti.distortionTau K N t θ := by
  by_cases htop : (N - 1) * Real.pi ^ 2 ≤ K * θ ^ 2
  · rw [TauCeti.distortionTau_eq_top_of_le hN (by rwa [sq_abs]),
      TauCeti.distortionTau_eq_top_of_le hN htop]
  · push Not at htop
    rw [TauCeti.distortionTau_of_one_lt hN (by rwa [sq_abs]),
      TauCeti.distortionTau_of_one_lt hN htop]
    congr 2
    exact le_antisymm
      (TauCeti.distortionSigma_mono ht0 ht1 (by rw [sq_abs]))
      (TauCeti.distortionSigma_mono ht0 ht1 (by rw [sq_abs]))

/-! ### 2. Audit §4.2: Optimal-Coupling General $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ -/

section OptimalCouplingLambdaCD

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Optimal-coupling weak $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$** (Audit §4.2, V7 Defs. 5–6):
identical to `RoughLambdaCDGen` but quantifying over quadratically optimal couplings
`TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))`. -/
def RoughLambdaCDGenOpt (M : TauCeti.MetricMeasureSpace X) (Λ h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- **Optimal-coupling strong $(\Lambda, h)\text{-}\mathsf{CD}^s(K, N)$** (Audit §4.2). -/
def RoughLambdaCDsGenOpt (M : TauCeti.MetricMeasureSpace X) (Λ h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsStrongLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- Every optimal-coupling weak `RoughLambdaCDGenOpt` witness yields a general-coupling
`RoughLambdaCDGen` witness. -/
-- tier: T1
theorem RoughLambdaCDGenOpt.toRoughLambdaCDGen {M : TauCeti.MetricMeasureSpace X} {Λ h K N : ℝ}
    (hCD : RoughLambdaCDGenOpt M Λ h K N) : RoughLambdaCDGen M Λ h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  exact ⟨q, hq.toIsCoupling, hall⟩

/-- Every optimal-coupling strong `RoughLambdaCDsGenOpt` witness yields a general-coupling
`RoughLambdaCDsGen` witness. -/
-- tier: T1
theorem RoughLambdaCDsGenOpt.toRoughLambdaCDsGen {M : TauCeti.MetricMeasureSpace X} {Λ h K N : ℝ}
    (hCDs : RoughLambdaCDsGenOpt M Λ h K N) : RoughLambdaCDsGen M Λ h K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  exact ⟨q, hq.toIsCoupling, hall⟩

/-- At $\Lambda = 1$, `RoughLambdaCDGenOpt M 1 h K N ↔ RoughCDOpt M h K N`. -/
-- tier: T1
theorem roughLambdaCDGenOpt_one_iff_roughCDOpt (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) :
    RoughLambdaCDGenOpt M 1 h K N ↔ RoughCDOpt M h K N := by
  simp only [RoughLambdaCDGenOpt, RoughCDOpt, thetaLambda_one, isLambdaRoughIntermediate_one_iff]

/-- At $\Lambda = 1$, `RoughLambdaCDsGenOpt M 1 h K N ↔ RoughCDsOpt M h K N`. -/
-- tier: T1
theorem roughLambdaCDsGenOpt_one_iff_roughCDsOpt (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) :
    RoughLambdaCDsGenOpt M 1 h K N ↔ RoughCDsOpt M h K N := by
  simp only [RoughLambdaCDsGenOpt, RoughCDsOpt, thetaLambda_one,
    isStrongLambdaRoughIntermediate_one_iff]

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- At $K = 0$, the distorted Rényi integral with `thetaLambda` depends only on the marginals
`ν₀, ν₁` and is identical for every coupling `q ∈ Π(ν₀, ν₁)`. -/
-- tier: T1
private theorem lintegral_distortionTau_thetaLambda_zero_eq {m ν₀ ν₁ : Measure X}
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q ν₀ ν₁) (Λ h N' t : ℝ) :
    ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
        ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
        ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q =
      ENNReal.ofReal (1 - t) * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ +
        ENNReal.ofReal t * ∫⁻ x, ν₁.rnDeriv m x ^ (-N'⁻¹) ∂ν₁ := by
  have h1 := lintegral_distortionTau_zero_eq (m := m) hq h N' t
  simpa only [TauCeti.distortionTau_zero_left] using h1

/-- **Exact $K = 0$ Coupling Equivalence (Weak, General $\Lambda$)**:
`RoughLambdaCDGenOpt M Λ h 0 N ↔ RoughLambdaCDGen M Λ h 0 N`. -/
-- tier: T1
theorem roughLambdaCDGenOpt_zero_iff_roughLambdaCDGen (M : TauCeti.MetricMeasureSpace X)
    (Λ h N : ℝ) :
    RoughLambdaCDGenOpt M Λ h 0 N ↔ RoughLambdaCDGen M Λ h 0 N := by
  refine ⟨RoughLambdaCDGenOpt.toRoughLambdaCDGen, fun hCD μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    ((μ₀ : ProbabilityMeasure X) : Measure X)
    ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
  refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hrough, fun N' hN' ↦ ?_⟩
  have heq :
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q_opt =
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q := by
    rw [lintegral_distortionTau_thetaLambda_zero_eq hq_opt.toIsCoupling,
      lintegral_distortionTau_thetaLambda_zero_eq hq]
  rw [heq]
  exact hS N' hN'

/-- **Exact $K = 0$ Coupling Equivalence (Strong, General $\Lambda$)**:
`RoughLambdaCDsGenOpt M Λ h 0 N ↔ RoughLambdaCDsGen M Λ h 0 N`. -/
-- tier: T1
theorem roughLambdaCDsGenOpt_zero_iff_roughLambdaCDsGen (M : TauCeti.MetricMeasureSpace X)
    (Λ h N : ℝ) :
    RoughLambdaCDsGenOpt M Λ h 0 N ↔ RoughLambdaCDsGen M Λ h 0 N := by
  refine ⟨RoughLambdaCDsGenOpt.toRoughLambdaCDsGen, fun hCDs μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  obtain ⟨q_opt, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    ((μ₀ : ProbabilityMeasure X) : Measure X)
    ((μ₁ : ProbabilityMeasure X) : Measure X) (2 : ℝ)
  refine ⟨q_opt, hq_opt, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hstrong, fun N' hN' ↦ ?_⟩
  have heq :
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q_opt =
      ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (thetaLambda 0 Λ h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q := by
    rw [lintegral_distortionTau_thetaLambda_zero_eq hq_opt.toIsCoupling,
      lintegral_distortionTau_thetaLambda_zero_eq hq]
  rw [heq]
  exact hS N' hN'

/-- **Exact $(\Lambda, h) = (1, 0)$ Recovery into Optimal-Coupling Weak Condition**:
`M.CurvatureDimension K N → RoughLambdaCDGenOpt M 1 0 K N`. -/
-- tier: T1
theorem roughLambdaCDGenOpt_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) : RoughLambdaCDGenOpt M 1 0 K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨hacγ, hbγ, hS⟩ := hall t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 := hγ.dist_eq 0 h0 t ht
  have hd1 := hγ.dist_eq t ht 1 h1
  rw [hγ.source] at hd0
  rw [hγ.target] at hd1
  refine ⟨γ t, hacγ, hbγ, ⟨?_, ?_⟩, fun N' hN' ↦ ?_⟩
  · rw [hd0, zero_sub, abs_neg, abs_of_nonneg ht.1]
    linarith
  · rw [hd1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith
  · have hth : ∀ z : X × X, thetaLambda K 1 0 (dist z.1 z.2) = dist z.1 z.2 :=
      fun z ↦ thetaLambda_one_zero K dist_nonneg
    simpa only [hth] using hS N' hN'

/-- **Exact $(\Lambda, h) = (1, 0)$ Recovery into Optimal-Coupling Strong Condition**:
`M.CurvatureDimension K N → RoughLambdaCDsGenOpt M 1 0 K N`. -/
-- tier: T1
theorem roughLambdaCDsGenOpt_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) : RoughLambdaCDsGenOpt M 1 0 K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨hacγ, hbγ, hS⟩ := hall t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 := hγ.dist_eq 0 h0 t ht
  have hd1 := hγ.dist_eq t ht 1 h1
  rw [hγ.source] at hd0
  rw [hγ.target] at hd1
  refine ⟨γ t, hacγ, hbγ, ?_, fun N' hN' ↦ ?_⟩
  · unfold IsStrongLambdaRoughIntermediate
    rw [hd0, hd1, zero_sub, abs_neg, abs_of_nonneg ht.1, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht.2), one_pow, one_mul]
    exact v7_audit_strong_geod_eq_zero t (dist μ₀ μ₁)
  · have hth : ∀ z : X × X, thetaLambda K 1 0 (dist z.1 z.2) = dist z.1 z.2 :=
      fun z ↦ thetaLambda_one_zero K dist_nonneg
    simpa only [hth] using hS N' hN'

/-- **Audit §4.2 Bundled Comparison**:
`CurvatureDimension K N → RoughLambdaCDGenOpt M 1 0 K N → RoughLambdaCDGen M 1 0 K N`,
together with the strong-intermediate chain and `RoughCDOpt` equivalence at $\Lambda = 1$. -/
-- tier: T1
theorem curvatureDimension_to_roughLambdaCDGenOpt_and_gen {M : TauCeti.MetricMeasureSpace X}
    {K N : ℝ} (hCD : M.CurvatureDimension K N) :
    RoughLambdaCDGenOpt M 1 0 K N ∧
      RoughLambdaCDGen M 1 0 K N ∧
      RoughCDOpt M 0 K N ∧
      RoughLambdaCDsGenOpt M 1 0 K N ∧
      RoughLambdaCDsGen M 1 0 K N ∧
      RoughCDsOpt M 0 K N := by
  have hopt := roughLambdaCDGenOpt_of_curvatureDimension hCD
  have hsopt := roughLambdaCDsGenOpt_of_curvatureDimension hCD
  exact ⟨hopt, hopt.toRoughLambdaCDGen, (roughLambdaCDGenOpt_one_iff_roughCDOpt M 0 K N).mp hopt,
    hsopt, hsopt.toRoughLambdaCDsGen, (roughLambdaCDsGenOpt_one_iff_roughCDsOpt M 0 K N).mp hsopt⟩

end OptimalCouplingLambdaCD

/-! ### 3. Audit §4.6: $\mathcal{P}_2^{\mathrm{ac}}$ Rough Curvature & Unbounded-Support
Consequences -/

section RoughCurvP2Consequences

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Bonciocat–Sturm $\mathcal{P}_2^{\mathrm{ac}}$ rough Boltzmann curvature bound** (Audit §4.6):
quantifies over all `μ₀, μ₁ ∈ WassersteinSpace 2 X` absolutely continuous with respect to
`M.reference` with finite Boltzmann entropy, dropping the bounded-support condition. -/
def RoughCurvP2 (M : TauCeti.MetricMeasureSpace X) (h K : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        IsRoughIntermediate h μ₀ μ₁ t η ∧
        TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
          ((1 - t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ((t : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) -
          ((K / 2 * t * (1 - t) *
            (perturbedWassersteinSigned K h
              ((μ₀ : ProbabilityMeasure X) : Measure X)
              ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal)

/-- On any space with bounded support, `RoughCurvP2` and `RoughCurv` are equivalent. -/
-- tier: T1
theorem roughCurvP2_iff_roughCurv_of_isBounded (M : TauCeti.MetricMeasureSpace X)
    (hbdd : Bornology.IsBounded M.support) (h K : ℝ) :
    RoughCurvP2 M h K ↔ RoughCurv M h K := by
  constructor
  · intro hP2 μ₀ μ₁ hac₀ hac₁ _ _ hE₀ hE₁ t ht
    obtain ⟨η, hacη, hmid, hent⟩ := hP2 hac₀ hac₁ hE₀ hE₁ t ht
    exact ⟨η, hacη, hbdd.subset (support_subset_of_absolutelyContinuous M hacη), hmid, hent⟩
  · intro hC μ₀ μ₁ hac₀ hac₁ hE₀ hE₁ t ht
    have hb₀ := hbdd.subset (support_subset_of_absolutelyContinuous M hac₀)
    have hb₁ := hbdd.subset (support_subset_of_absolutelyContinuous M hac₁)
    obtain ⟨η, hacη, _, hmid, hent⟩ := hC hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    exact ⟨η, hacη, hmid, hent⟩

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Any measure dominated by a finite scalar multiple of a finite-2nd-moment measure has finite
second moment. -/
-- tier: T1
private theorem hasFiniteMoment_of_le_smul {m ν : Measure X} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ν ≤ c • m) (hm2 : TauCeti.HasFiniteMoment 2 m) :
    TauCeti.HasFiniteMoment 2 ν := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hm2
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
  refine (eLpNorm_mono_measure _ hν).trans_lt ?_
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc) hx₀

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Conditioning a probability measure of finite second moment on a positive-measure set preserves
finite second moment. -/
-- tier: T1
private theorem hasFiniteMoment_cond {m : Measure X} [IsProbabilityMeasure m]
    (hm2 : TauCeti.HasFiniteMoment 2 m) {A : Set X} (hA0 : m A ≠ 0) :
    TauCeti.HasFiniteMoment 2 (m[|A]) := by
  refine hasFiniteMoment_of_le_smul (c := (m A)⁻¹) (ENNReal.inv_ne_top.mpr hA0) ?_ hm2
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [ProbabilityTheory.cond, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

omit [CompleteSpace X] [SecondCountableTopology X] in
/-- Any Lipschitz function on `X` is integrable against every probability measure in
`WassersteinSpace 2 X`. -/
-- tier: T1
private theorem integrable_of_lipschitzWith_wassersteinSpace_two
    (μ : TauCeti.WassersteinSpace 2 X) {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    Integrable f ((μ : ProbabilityMeasure X) : Measure X) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp μ.hasFiniteMoment
  have hm1 : TauCeti.HasFiniteMoment 1 ((μ : ProbabilityMeasure X) : Measure X) :=
    TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
  exact hm1.integrable_of_lipschitzWith hf

/-- **$h$-Talagrand inequality on `WassersteinSpace 2 X` (no bounded-support assumption)**. -/
-- tier: T2
theorem rough_talagrand_ereal_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 ≤ K) (hCurv : RoughCurvP2 M h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference) :
    ((K / 2 * perturbedWassersteinPlus h ((ν : ProbabilityMeasure X) : Measure X)
        M.reference ^ 2 : ℝ) : EReal) ≤
      TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) := by
  set ν' := ((ν : ProbabilityMeasure X) : Measure X)
  by_cases hE : TauCeti.boltzmannEntropy M.reference ν' = ⊤
  · rw [hE]; exact le_top
  let μ₁ : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk M.reference.toProbabilityMeasure hm2
  have hμ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) = M.reference := wassersteinSpace_coe_mk _ _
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
    rw [hμ₁]; exact TauCeti.boltzmannEntropy_self _
  set d := perturbedWassersteinPlus h ν' M.reference with hd_def
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference := by rw [hμ₁]
  have hkey : ∀ t : ℝ, 0 < t → t < 1 → t * (K / 2 * d ^ 2) ≤ E := by
    intro t ht0 ht1
    obtain ⟨η, -, -, hent⟩ :=
      hCurv hac hac₁ hE (by rw [hm0]; exact EReal.zero_ne_top) t ⟨ht0.le, ht1.le⟩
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

/-- **$h$-Talagrand inequality on `WassersteinSpace 2 X`** (Audit §4.6). -/
-- tier: T2
theorem thm_BS_rough_talagrand_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hCurv : RoughCurvP2 M h K)
    (ν : TauCeti.WassersteinSpace 2 X)
    (hac : ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hE : TauCeti.boltzmannEntropy M.reference ((ν : ProbabilityMeasure X) : Measure X) ≠ ⊤) :
    perturbedWassersteinPlus h ((ν : ProbabilityMeasure X) : Measure X) M.reference ≤
      Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference
        ((ν : ProbabilityMeasure X) : Measure X)).toReal / K) := by
  have hT := rough_talagrand_ereal_p2 M hm2 hK.le hCurv ν hac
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

/-- **Marton-type measure concentration without bounded support** (Audit §4.6, `[BS:09]` Prop. 6.2).
-/
-- tier: T2
theorem thm_BS_rough_concentration_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) (r : ℝ) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤
      Real.exp (-(K / 2) * (max 0 (r - 2 * h - Real.sqrt (2 * Real.log 2 / K))) ^ 2) := by
  set m := M.reference with hm_def
  have hApos : 0 < (m A).toReal := by linarith
  have hA0 : m A ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hApos
    exact lt_irrefl 0 hApos
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty] at hA0
    exact hA0 rfl
  set B := (Metric.thickening r A)ᶜ with hB_def
  have hBmeas : MeasurableSet B := Metric.isOpen_thickening.measurableSet.compl
  have hred : 1 - (m (Metric.thickening r A)).toReal = (m B).toReal := by
    rw [hB_def, prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hred]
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
  have : IsProbabilityMeasure (m[|A]) := cond_isProbabilityMeasure hA0
  have : IsProbabilityMeasure (m[|B]) := cond_isProbabilityMeasure hB0
  let νA : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk (m[|A]).toProbabilityMeasure (hasFiniteMoment_cond hm2 hA0)
  let νB : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk (m[|B]).toProbabilityMeasure (hasFiniteMoment_cond hm2 hB0)
  let μm : TauCeti.WassersteinSpace 2 X :=
    TauCeti.WassersteinSpace.mk m.toProbabilityMeasure hm2
  have hνA : ((νA : ProbabilityMeasure X) : Measure X) = m[|A] := wassersteinSpace_coe_mk _ _
  have hνB : ((νB : ProbabilityMeasure X) : Measure X) = m[|B] := wassersteinSpace_coe_mk _ _
  have hμm : ((μm : ProbabilityMeasure X) : Measure X) = m := wassersteinSpace_coe_mk _ _
  have hacA : ((νA : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνA]; exact cond_absolutelyContinuous
  have hacB : ((νB : ProbabilityMeasure X) : Measure X) ≪ m := by
    rw [hνB]; exact cond_absolutelyContinuous
  have hTA := rough_talagrand_ereal_p2 M hm2 hK.le hCurv νA hacA
  have hTB := rough_talagrand_ereal_p2 M hm2 hK.le hCurv νB hacB
  rw [hνA, boltzmannEntropy_cond m hA hA0, EReal.coe_le_coe_iff] at hTA
  rw [hνB, boltzmannEntropy_cond m hBmeas hB0, EReal.coe_le_coe_iff] at hTB
  set dA := perturbedWassersteinPlus h (m[|A]) m with hdA_def
  set dB := perturbedWassersteinPlus h (m[|B]) m with hdB_def
  have hdA0 : 0 ≤ dA := perturbedWassersteinPlus_nonneg _ _ _
  have hlogA : -Real.log (m A).toReal ≤ Real.log 2 := by
    rw [neg_le, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hA2
  have hdA : dA ≤ g := by
    rw [hg_def, ← Real.sqrt_sq hdA0]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hK]
    linarith
  set f : X → ℝ := fun x ↦ Metric.infDist x A with hf_def
  have hf : LipschitzWith 1 f := Metric.lipschitz_infDist_pt A
  have hfA : ∀ᵐ x ∂((νA : ProbabilityMeasure X) : Measure X), f x = 0 := by
    rw [hνA]
    filter_upwards [ae_cond_mem hA] with x hx
    exact Metric.infDist_zero_of_mem hx
  have hfB : ∀ᵐ x ∂((νB : ProbabilityMeasure X) : Measure X), r ≤ f x := by
    rw [hνB]
    filter_upwards [ae_cond_mem hBmeas] with x hx
    rw [hB_def, Set.mem_compl_iff, Metric.mem_thickening_iff_infDist_lt hAne, not_lt] at hx
    exact hx
  have hiA : Integrable f ((νA : ProbabilityMeasure X) : Measure X) :=
    integrable_of_lipschitzWith_wassersteinSpace_two νA hf
  have hiB : Integrable f ((νB : ProbabilityMeasure X) : Measure X) :=
    integrable_of_lipschitzWith_wassersteinSpace_two νB hf
  have him : Integrable f ((μm : ProbabilityMeasure X) : Measure X) :=
    integrable_of_lipschitzWith_wassersteinSpace_two μm hf
  have hfneg : LipschitzWith 1 (fun x ↦ -f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    exact hf.dist_le_mul x y
  have hKA := integral_sub_integral_sub_le_perturbedWassersteinPlus hh νA μm hfneg hiA.neg him.neg
  have hKB := integral_sub_integral_sub_le_perturbedWassersteinPlus hh νB μm hf hiB him
  rw [hμm, hνA, integral_neg, integral_neg] at hKA
  rw [hμm, hνB] at hKB
  have hIA : ∫ x, f x ∂(m[|A]) = 0 := by
    rw [← hνA, integral_congr_ae hfA, integral_zero]
  have hIB : r ≤ ∫ x, f x ∂(m[|B]) := by
    rw [← hνB]
    have := integral_mono_ae (integrable_const r) hiB hfB
    rwa [integral_const, probReal_univ, one_smul] at this
  rw [hIA] at hKA
  have hgapB : r - 2 * h - g ≤ dB := by linarith
  have hsq : (r - 2 * h - g) ^ 2 ≤ dB ^ 2 := pow_le_pow_left₀ hgap.le hgapB 2
  have hBpos : 0 < (m B).toReal := ENNReal.toReal_pos hB0 (measure_ne_top m B)
  have hlogB : Real.log (m B).toReal ≤ -(K / 2) * (r - 2 * h - g) ^ 2 := by nlinarith
  calc (m B).toReal = Real.exp (Real.log (m B).toReal) := (Real.exp_log hBpos).symm
    _ ≤ Real.exp (-(K / 2) * (r - 2 * h - g) ^ 2) := Real.exp_le_exp.mpr hlogB

/-- **Gaussian concentration without bounded support** (Audit §4.6). -/
-- tier: T2
theorem thm_BS_rough_concentration_gaussian_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    {A : Set X} (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ (M.reference A).toReal) {r : ℝ}
    (hr : 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r) :
    1 - (M.reference (Metric.thickening r A)).toReal ≤ Real.exp (-K * r ^ 2 / 8) :=
  (thm_BS_rough_concentration_p2 M hm2 hK hh hCurv hA hA2 r).trans
    (Real.exp_le_exp.mpr (v7_marton_gauss_alg hK hh (Real.sqrt_nonneg _) hr))

/-- **Concentration function Gaussian bound without bounded support** (Audit §4.6). -/
-- tier: T2
theorem roughConcentrationFn_le_exp_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K) {r : ℝ}
    (hr : 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r) :
    roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / 8) := by
  refine csSup_le ?_ ?_
  · refine ⟨1 - (M.reference (Metric.thickening r Set.univ)).toReal,
      Set.univ, MeasurableSet.univ, ?_, rfl⟩
    rw [measure_univ, ENNReal.toReal_one]
    norm_num
  · rintro _ ⟨A, hA, hA2, rfl⟩
    exact thm_BS_rough_concentration_gaussian_p2 M hm2 hK hh hCurv hA hA2 hr

/-- **Gaussian quadratic-tail integrability under `RoughCurvP2`**:
`∫ exp((K / 16) * dist x x₀ ^ 2) ∂M.reference < ∞` for every basepoint `x₀ : X`. -/
-- tier: T2
theorem integrable_exp_mul_dist_sq_of_roughCurvP2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K) (x₀ : X) :
    Integrable (fun x : X ↦ Real.exp (K / 16 * dist x x₀ ^ 2)) M.reference := by
  set m := M.reference with hm_def
  -- Find `R₀ : ℕ` with `m (closedBall x₀ R₀) ≥ 1 / 2`.
  have hU : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
    exact ⟨n, hn⟩
  have hmono : Monotone fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ) :=
    fun i j hij ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  have hlim : Tendsto (fun n : ℕ ↦ (m (Metric.closedBall x₀ (n : ℝ))).toReal) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := m) hmono
    rw [hU, measure_univ] at h1
    simpa only [Function.comp_def,
      ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  have hev : ∀ᶠ n : ℕ in atTop, 1 / 2 < (m (Metric.closedBall x₀ (n : ℝ))).toReal :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀_lt⟩ := hev.exists
  set A : Set X := Metric.closedBall x₀ (R₀ : ℝ) with hA_def
  have hAmeas : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hA2 : 1 / 2 ≤ (m A).toReal := hR₀_lt.le
  set r₁ : ℝ := 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h with hr₁_def
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hR₀0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg R₀
  -- Tail measure bound: for `r ≥ r₁`, `m {x | R₀ + r ≤ dist x x₀} ≤ ofReal (exp (-K r² / 8))`.
  have htail : ∀ r : ℝ, r₁ ≤ r →
      m {x : X | (R₀ : ℝ) + r ≤ dist x x₀} ≤ ENNReal.ofReal (Real.exp (-K * r ^ 2 / 8)) := by
    intro r hr
    have hsub : {x : X | (R₀ : ℝ) + r ≤ dist x x₀} ⊆ (Metric.thickening r A)ᶜ := by
      intro x hx hmem
      obtain ⟨y, hyA, hxy⟩ := Metric.mem_thickening_iff.mp hmem
      have hy0 : dist y x₀ ≤ (R₀ : ℝ) := Metric.mem_closedBall.mp hyA
      have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      simp only [mem_ofPred_eq] at hx
      linarith
    have hconc := thm_BS_rough_concentration_gaussian_p2 M hm2 hK hh hCurv hAmeas hA2 hr
    have hc_eq : (m (Metric.thickening r A)ᶜ).toReal =
        1 - (m (Metric.thickening r A)).toReal := by
      rw [prob_compl_eq_one_sub Metric.isOpen_thickening.measurableSet,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hmle : m (Metric.thickening r A)ᶜ ≤ ENNReal.ofReal (Real.exp (-K * r ^ 2 / 8)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m _), hc_eq]
      exact ENNReal.ofReal_le_ofReal hconc
    exact (measure_mono hsub).trans hmle
  -- Show `∫⁻ x, ofReal (exp (K / 16 * dist x x₀ ^ 2)) ∂m < ∞` via annular shells.
  set f : X → ℝ := fun x ↦ Real.exp (K / 16 * dist x x₀ ^ 2)
  have hf_meas : Measurable f :=
    (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).rexp.measurable
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ x, ‖f x‖ₑ ∂m < ∞ := by
    have heq : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    simp_rw [heq]
    set S₀ : Set X := {x : X | dist x x₀ < (R₀ : ℝ) + r₁}
    let Sn : ℕ → Set X := fun n ↦
      {x : X | (R₀ : ℝ) + r₁ + (n : ℝ) ≤ dist x x₀ ∧ dist x x₀ < (R₀ : ℝ) + r₁ + (n : ℝ) + 1}
    have hcov : (Set.univ : Set X) ⊆ S₀ ∪ ⋃ n : ℕ, Sn n := by
      intro x _
      by_cases hx : dist x x₀ < (R₀ : ℝ) + r₁
      · exact Or.inl hx
      · push Not at hx
        refine Or.inr (Set.mem_iUnion.mpr ⟨⌊dist x x₀ - ((R₀ : ℝ) + r₁)⌋₊, ?_, ?_⟩)
        · have := Nat.floor_le (sub_nonneg.mpr hx)
          linarith
        · have := Nat.lt_floor_add_one (dist x x₀ - ((R₀ : ℝ) + r₁))
          linarith
    have hsplit : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤
        (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) + ∑' n : ℕ, ∫⁻ x in Sn n,
          ENNReal.ofReal (f x) ∂m := by
      calc ∫⁻ x, ENNReal.ofReal (f x) ∂m
          = ∫⁻ x in Set.univ, ENNReal.ofReal (f x) ∂m := by rw [Measure.restrict_univ]
        _ ≤ ∫⁻ x in S₀ ∪ ⋃ n : ℕ, Sn n, ENNReal.ofReal (f x) ∂m := lintegral_mono_set hcov
        _ ≤ (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) +
              ∫⁻ x in ⋃ n : ℕ, Sn n, ENNReal.ofReal (f x) ∂m := lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m) +
              ∑' n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m :=
            add_le_add le_rfl (lintegral_iUnion_le _ _)
    have h0_lt : ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m < ∞ := by
      have hle : ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m ≤
          ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁) ^ 2)) * m S₀ := by
        calc ∫⁻ x in S₀, ENNReal.ofReal (f x) ∂m
            ≤ ∫⁻ _x in S₀, ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁) ^ 2)) ∂m := by
              refine setLIntegral_mono' (isOpen_lt (continuous_id.dist continuous_const)
                continuous_const).measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ dist_nonneg (le_of_lt hx) 2) (by positivity))
          _ = ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁) ^ 2)) * m S₀ := by
              rw [setLIntegral_const]
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m S₀))
    have hshell : ∀ n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m ≤
        ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 -
          K * (r₁ + (n : ℝ)) ^ 2 / 8)) := by
      intro n
      have hSn_meas : MeasurableSet (Sn n) :=
        (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
      have hSn_sub : Sn n ⊆ {x : X | (R₀ : ℝ) + (r₁ + (n : ℝ)) ≤ dist x x₀} := fun x hx ↦ by
        have h1 : (R₀ : ℝ) + r₁ + (n : ℝ) ≤ dist x x₀ := hx.1
        change (R₀ : ℝ) + (r₁ + (n : ℝ)) ≤ dist x x₀
        linarith
      have htm : m (Sn n) ≤ ENNReal.ofReal (Real.exp (-K * (r₁ + (n : ℝ)) ^ 2 / 8)) :=
        (measure_mono hSn_sub).trans (htail (r₁ +
          (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      calc ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m
          ≤ ∫⁻ _x in Sn n,
              ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) ∂m := by
            refine setLIntegral_mono' hSn_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ dist_nonneg (le_of_lt hx.2) 2) (by positivity))
        _ = ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) * m (Sn n) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2)) *
              ENNReal.ofReal (Real.exp (-K * (r₁ + (n : ℝ)) ^ 2 / 8)) :=
            mul_le_mul' le_rfl htm
        _ = ENNReal.ofReal (Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 -
              K * (r₁ + (n : ℝ)) ^ 2 / 8)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (64 / K + 4 * (R₀ : ℝ) + 4 * r₁ + 4)
    have htsum_lt : (∑' n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m) < ∞ := by
      have hdom : ∀ n : ℕ, ∫⁻ x in Sn n, ENNReal.ofReal (f x) ∂m ≤
          ENNReal.ofReal (if n < N₀ then
            Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 - K * (r₁ + (n : ℝ)) ^ 2 / 8)
            else Real.exp (-(n : ℝ))) := by
        intro n
        split_ifs with hlt_n
        · exact hshell n
        · push Not at hlt_n
          refine (hshell n).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
          exact v7_audit_gauss_quad_bound hK hR₀0 hr₁0 (hN₀.trans (Nat.cast_le.mpr hlt_n))
      have hgeom : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ)) := by
        have hlt1 : Real.exp (-1) < 1 := by
          rw [Real.exp_lt_one_iff]; norm_num
        refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).congr fun n ↦ ?_
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have hsum_real : Summable fun n : ℕ ↦ if n < N₀ then
          Real.exp (K / 16 * ((R₀ : ℝ) + r₁ + (n : ℝ) + 1) ^ 2 - K * (r₁ + (n : ℝ)) ^ 2 / 8)
          else Real.exp (-(n : ℝ)) := by
        refine hgeom.congr_cofinite ?_
        rw [Filter.EventuallyEq, Filter.eventually_cofinite]
        refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
        by_contra hge
        simp only [Set.mem_ofPred_eq, not_lt] at hge hn
        exact hn (by simp [hge])
      have htsum_le := tsum_le_tsum hdom
      refine htsum_le.trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨h0_lt, htsum_lt⟩)
  exact hlt

/-- Under `RoughCurvP2` (`0 < K`, `0 ≤ h`) and `HasFiniteMoment 2 M.reference`, every probability
measure `ν` with finite Boltzmann entropy `Ent(ν | m) ≠ ⊤` automatically has finite second
moment. -/
-- tier: T2
theorem hasFiniteMoment_two_of_boltzmannEntropy_ne_top_of_roughCurvP2
    (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
    (hm2 : TauCeti.HasFiniteMoment 2 M.reference) {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h)
    (hCurv : RoughCurvP2 M h K) (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    TauCeti.HasFiniteMoment 2 ν := by
  set m := M.reference
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : m Set.univ ≠ 0)
  have hexp : Integrable (fun x : X ↦ Real.exp (K / 16 * dist x x₀ ^ 2)) m :=
    integrable_exp_mul_dist_sq_of_roughCurvP2 M hm2 hK hh hCurv x₀
  set Z : ℝ := ∫ x, Real.exp (K / 16 * dist x x₀ ^ 2) ∂m
  have hkl_eq : (InformationTheory.klDiv ν m : EReal) = TauCeti.boltzmannEntropy m ν :=
    TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)
  have hkl_ne_top : InformationTheory.klDiv ν m ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hkl_eq
    exact hE hkl_eq.symm
  set E : ℝ := (InformationTheory.klDiv ν m).toReal
  -- Variational bound on bounded truncations `f_R(x) = min R (K / 16 * dist x x₀ ^ 2)`.
  have htrunc : ∀ R : ℕ,
      ∫⁻ x, ENNReal.ofReal (min (R : ℝ) (K / 16 * dist x x₀ ^ 2)) ∂ν ≤
        ENNReal.ofReal (E + Z) := by
    intro R
    let g : X → ℝ := fun x ↦ min (R : ℝ) (K / 16 * dist x x₀ ^ 2)
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ le_min (Nat.cast_nonneg R) (by positivity)
    have hg_le : ∀ x, g x ≤ (R : ℝ) := fun x ↦ min_le_left _ _
    have hg_cont : Continuous g :=
      continuous_const.min (continuous_const.mul ((continuous_id.dist continuous_const).pow 2))
    have hg_int_ν : Integrable g ν :=
      Integrable.of_bound hg_cont.aestronglyMeasurable (R : ℝ) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le x)
    have hexp_g_int : Integrable (fun x ↦ Real.exp (g x)) m :=
      Integrable.of_bound hg_cont.rexp.aestronglyMeasurable (Real.exp (R : ℝ)) (.of_forall fun x ↦
        by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (hg_le x))
    have hvar := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hg_int_ν hexp_g_int
    have hvar_real : ∫ x, g x ∂ν - ∫ x, (Real.exp (g x) - 1) ∂m ≤ E :=
      (ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp hvar
    have hexp_le : ∫ x, (Real.exp (g x) - 1) ∂m ≤ Z := by
      refine integral_mono (hexp_g_int.sub (integrable_const 1)) hexp fun x ↦ ?_
      have h1 : Real.exp (g x) ≤ Real.exp (K / 16 * dist x x₀ ^ 2) :=
        Real.exp_le_exp.mpr (min_le_right _ _)
      linarith
    have hint_le : ∫ x, g x ∂ν ≤ E + Z := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int_ν (.of_forall hg_nn)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hsup : ∫⁻ x, ENNReal.ofReal (K / 16 * dist x x₀ ^ 2) ∂ν ≤ ENNReal.ofReal (E + Z) := by
    have hmono : Monotone fun R : ℕ ↦ fun x : X ↦
        ENNReal.ofReal (min (R : ℝ) (K / 16 * dist x x₀ ^ 2)) :=
      fun i j hij x ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hij))
    have hmeas : ∀ R : ℕ, Measurable fun x : X ↦
        ENNReal.ofReal (min (R : ℝ) (K / 16 * dist x x₀ ^ 2)) := fun R ↦
      (continuous_const.min (continuous_const.mul
        ((continuous_id.dist continuous_const).pow 2))).measurable.ennreal_ofReal
    have heq_sup : (fun x : X ↦ ENNReal.ofReal (K / 16 * dist x x₀ ^ 2)) =
        fun x ↦ ⨆ R : ℕ, ENNReal.ofReal (min (R : ℝ) (K / 16 * dist x x₀ ^ 2)) := by
      ext x
      refine le_antisymm ?_ (iSup_le fun R ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨R, hR⟩ := exists_nat_ge (K / 16 * dist x x₀ ^ 2)
      exact le_iSup_of_le R (by rw [min_eq_right hR])
    rw [heq_sup, lintegral_iSup hmeas hmono]
    exact iSup_le htrunc
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
  change eLpNorm (fun y ↦ edist x₀ y) 2 ν < ∞
  have hm_ed : AEMeasurable (fun y : X ↦ edist x₀ y) ν :=
    (continuous_const.edist continuous_id).aemeasurable
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hm_ed]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hK16_pos : 0 < K / 16 := by positivity
  have hlin : ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂ν =
      ENNReal.ofReal (16 / K) * ∫⁻ x, ENNReal.ofReal (K / 16 * dist x x₀ ^ 2) ∂ν := by
    have hm_sq : Measurable fun x : X ↦ ENNReal.ofReal (K / 16 * dist x x₀ ^ 2) :=
      (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hm_sq]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_comm, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
      Real.rpow_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hK.ne']
  rw [hlin]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hsup.trans_lt ENNReal.ofReal_lt_top)).ne

/-- **$h$-Talagrand inequality for ALL probability measures without bounded support** (Audit §4.6,
`[BS:09]` Prop. 6.1). -/
-- tier: T2
theorem thm_BS_rough_talagrand_measure_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hE : TauCeti.boltzmannEntropy M.reference ν ≠ ⊤) :
    perturbedWassersteinPlus h ν M.reference ≤
      Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K) := by
  have : ν.HaveLebesgueDecomposition M.reference :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν M.reference
  have hac : ν ≪ M.reference := by
    by_contra hnac
    exact hE (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac)
  have hfin2 := hasFiniteMoment_two_of_boltzmannEntropy_ne_top_of_roughCurvP2 M hm2 hK hh hCurv ν hE
  let μ : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hfin2
  have hμ : ((μ : ProbabilityMeasure X) : Measure X) = ν := wassersteinSpace_coe_mk _ _
  simpa only [hμ] using thm_BS_rough_talagrand_p2 M hm2 hK hCurv μ (hμ ▸ hac) (hμ ▸ hE)

/-- **Bobkov–Götze for `1`-Lipschitz functions without bounded support** (Audit §4.6). -/
-- tier: T2
private theorem rough_lipschitz_mgf_one_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    {ψ : X → ℝ} (hψ : LipschitzWith 1 ψ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ Real.exp (s * ψ x)) M.reference ∧
      ∫ x, Real.exp (s * ψ x) ∂M.reference ≤
        Real.exp (s * ∫ x, ψ x ∂M.reference + s ^ 2 / (2 * K) + h * s) := by
  set m := M.reference with hm_def
  let μm : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk m.toProbabilityMeasure hm2
  have hμm : ((μm : ProbabilityMeasure X) : Measure X) = m := wassersteinSpace_coe_mk _ _
  have hψm : Integrable ψ m := by
    simpa only [hμm] using integrable_of_lipschitzWith_wassersteinSpace_two μm hψ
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
  -- Truncated bounded `1`-Lipschitz sequence `ψ_R = max (-R) (min R ψ₀)`.
  let ψR : ℕ → X → ℝ := fun R x ↦ max (-(R : ℝ)) (min (R : ℝ) (ψ₀ x))
  have hψR_lip : ∀ R : ℕ, LipschitzWith 1 (ψR R) := fun R ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 : |min (R : ℝ) (ψ₀ x) - min (R : ℝ) (ψ₀ y)| ≤ |ψ₀ x - ψ₀ y| := by
      simpa [Real.dist_eq] using (LipschitzWith.id.const_min (R : ℝ)).dist_le_mul (ψ₀ x) (ψ₀ y)
    have h2 : |ψR R x - ψR R y| ≤ |min (R : ℝ) (ψ₀ x) - min (R : ℝ) (ψ₀ y)| := by
      simpa [ψR, Real.dist_eq] using
        (LipschitzWith.id.const_max (-(R : ℝ))).dist_le_mul (min (R : ℝ) (ψ₀ x)) (min (R : ℝ) (ψ₀
          y))
    have h3 := hψ₀.dist_le_mul x y
    rw [Real.dist_eq] at h3 ⊢
    exact (h2.trans h1).trans h3
  have hψR_abs : ∀ R : ℕ, ∀ x, |ψR R x| ≤ (R : ℝ) := fun R x ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  have hψR_dom : ∀ R : ℕ, ∀ x, |ψR R x| ≤ |ψ₀ x| := fun R x ↦ by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    rw [abs_le]
    constructor
    · by_cases h1 : -(R : ℝ) ≤ min (R : ℝ) (ψ₀ x)
      · dsimp only [ψR]; rw [max_eq_right h1]
        exact le_min (by linarith [abs_nonneg (ψ₀ x)]) (neg_abs_le _)
      · dsimp only [ψR]; rw [max_eq_left (le_of_not_ge h1)]
        have hlt : min (R : ℝ) (ψ₀ x) < -(R : ℝ) := not_le.mp h1
        have : ψ₀ x < -(R : ℝ) := by
          rcases min_cases (R : ℝ) (ψ₀ x) with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hlt; linarith
          · rwa [heq] at hlt
        linarith [neg_abs_le (ψ₀ x)]
    · refine max_le (by linarith [abs_nonneg (ψ₀ x)]) ?_
      exact (min_le_right _ _).trans (le_abs_self _)
  -- Apply the Gibbs tilting argument to each bounded `ψR R`.
  have hbound_R : ∀ R : ℕ,
      ∫ x, Real.exp (s * ψR R x) ∂m ≤
        Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K) + h * s) := by
    intro R
    set aR := ∫ x, ψR R x ∂m
    have hψRm : Integrable (ψR R) m :=
      Integrable.of_bound (hψR_lip R).continuous.aestronglyMeasurable (R : ℝ)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψR_abs R x)
    set φR : X → ℝ := fun x ↦ ψR R x - aR
    have hφR_lip : LipschitzWith 1 φR := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [φR, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
      rw [← Real.dist_eq]
      simpa using (hψR_lip R).dist_le_mul x y
    have hφRm : Integrable φR m := hψRm.sub (integrable_const aR)
    have hφRint : ∫ x, φR x ∂m = 0 := by
      rw [integral_sub hψRm (integrable_const aR), integral_const, probReal_univ, one_smul,
        sub_self]
    have hφR_bd : ∀ x, |φR x| ≤ (R : ℝ) + |aR| := fun x ↦ by
      calc |ψR R x - aR| ≤ |ψR R x| + |aR| := abs_sub _ _
        _ ≤ (R : ℝ) + |aR| := add_le_add (hψR_abs R x) le_rfl
    set FR : X → ℝ := fun x ↦ s * φR x
    have hFR_bd : ∀ x, |FR x| ≤ s * ((R : ℝ) + |aR|) := fun x ↦ by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (hφR_bd x) hs.le
    have hexpint : Integrable (fun x ↦ Real.exp (FR x)) m :=
      Integrable.of_bound (hφR_lip.continuous.const_mul s).rexp.aestronglyMeasurable
        (Real.exp (s * ((R : ℝ) + |aR|))) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hFR_bd x)))
    set Z := ∫ x, Real.exp (FR x) ∂m
    have hZpos : 0 < Z := integral_exp_pos hexpint
    set ν := m.tilted FR
    have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexpint
    have hνac : ν ≪ m := tilted_absolutelyContinuous m FR
    -- Bounded density gives `HasFiniteMoment 2 ν`.
    have hν_le : ν ≤ ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) • m := by
      refine Measure.le_iff.mpr fun S hS ↦ ?_
      rw [tilted_apply' m FR hS, smul_apply, smul_eq_mul]
      calc ∫⁻ x in S, ENNReal.ofReal (Real.exp (FR x) / Z) ∂m
          ≤ ∫⁻ _x in S, ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) ∂m := by
            refine setLIntegral_mono' hS fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
            exact div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr ((le_abs_self _).trans (hFR_bd x))) hZpos.le
        _ = ENNReal.ofReal (Real.exp (s * ((R : ℝ) + |aR|)) / Z) * m S := setLIntegral_const _ _
    have hν_m2 : TauCeti.HasFiniteMoment 2 ν :=
      hasFiniteMoment_of_le_smul ENNReal.ofReal_ne_top hν_le hm2
    let μ : TauCeti.WassersteinSpace 2 X :=
      TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure hν_m2
    have hμ : ((μ : ProbabilityMeasure X) : Measure X) = ν := wassersteinSpace_coe_mk _ _
    have hφRν : Integrable φR ν := by
      simpa only [hμ] using integrable_of_lipschitzWith_wassersteinSpace_two μ hφR_lip
    have hFRν : Integrable FR ν := hφRν.const_mul s
    set E := ∫ x, φR x ∂ν
    set H := Real.log Z
    have hEnt : TauCeti.boltzmannEntropy m ν = ((s * E - H : ℝ) : EReal) := by
      have h1 := TauCeti.boltzmannEntropy_tilted (μ := ν) hexpint hFRν
      rw [TauCeti.boltzmannEntropy_self, probReal_univ, one_mul] at h1
      have hFint : ∫ x, FR x ∂ν = s * E := integral_const_mul s φR
      rw [hFint] at h1
      have hne_top : TauCeti.boltzmannEntropy m ν ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at h1
        exact EReal.zero_ne_top h1
      have hne_bot : TauCeti.boltzmannEntropy m ν ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
      rw [← EReal.coe_toReal hne_top hne_bot] at h1 ⊢
      have h2 : (0 : ℝ) = (TauCeti.boltzmannEntropy m ν).toReal - s * E + H := by exact_mod_cast h1
      congr 1; linarith
    have hEnt0 : 0 ≤ s * E - H := by
      have := boltzmannEntropy_nonneg_of_isProbabilityMeasure m ν
      rw [hEnt] at this
      exact EReal.coe_nonneg.mp this
    have hT := rough_talagrand_ereal_p2 M hm2 hK.le hCurv μ (by rw [hμ]; exact hνac)
    rw [hμ, hEnt, EReal.coe_le_coe_iff] at hT
    have hKR := integral_sub_integral_sub_le_perturbedWassersteinPlus hh μ μm hφR_lip
      (by rw [hμ]; exact hφRν) (by rw [hμm]; exact hφRm)
    rw [hμ, hμm, hφRint, sub_zero] at hKR
    have hH : H ≤ s * h + s ^ 2 / (2 * K) :=
      v7_bobkov_gotze_alg hK hs (by linarith) hKR hT
    have hZle : Z ≤ Real.exp (s * h + s ^ 2 / (2 * K)) := by
      rw [← Real.exp_log hZpos]; exact Real.exp_le_exp.mpr hH
    have hsplit : ∫ x, Real.exp (s * ψR R x) ∂m = Real.exp (s * aR) * Z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [FR, φR]; rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    calc Real.exp (s * aR) * Z ≤ Real.exp (s * aR) * Real.exp (s * h + s ^ 2 / (2 * K)) :=
          mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le
      _ = Real.exp (s * aR + s ^ 2 / (2 * K) + h * s) := by rw [← Real.exp_add]; ring_nf
  -- Pass `R → ∞`: `∫ ψR R ∂m → 0` by DCT, and Fatou bounds `∫⁻ exp (s ψ₀) ∂m`.
  have hpt_ψ : ∀ x, Tendsto (fun R : ℕ ↦ ψR R x) atTop (𝓝 (ψ₀ x)) := fun x ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge |ψ₀ x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with R hR
    have hbd : |ψ₀ x| ≤ (R : ℝ) := hN₀.trans (Nat.cast_le.mpr hR)
    have ⟨hl, hu⟩ := abs_le.mp hbd
    dsimp [ψR]
    rw [min_eq_right hu, max_eq_right hl]
  have hint_lim : Tendsto (fun R : ℕ ↦ ∫ x, ψR R x ∂m) atTop (𝓝 0) := by
    rw [← hψ₀int]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ |ψ₀ x|)
      (fun R ↦ (hψR_lip R).continuous.aestronglyMeasurable) hψ₀m.abs
      (fun R ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψR_dom R x)
      (.of_forall hpt_ψ)
  have hrhs_lim : Tendsto
      (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K) + h * s)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K) + h * s)))) := by
    have h1 : Tendsto (fun R : ℕ ↦ s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K) + h * s) atTop
        (𝓝 (s * 0 + s ^ 2 / (2 * K) + h * s)) :=
      ((hint_lim.const_mul s).add_const _).add_const _
    rw [mul_zero, zero_add] at h1
    exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h1)
  have hfatou : ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) ∂m ≤
      ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K) + h * s)) := by
    have hpt_e : ∀ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) =
        liminf (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ψR R x))) atTop := fun x ↦ by
      exact (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ((hpt_ψ x).const_mul
        s))).liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψ₀ x)) ∂m
        = ∫⁻ x, liminf (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (s * ψR R x))) atTop ∂m :=
          lintegral_congr hpt_e
      _ ≤ liminf (fun R : ℕ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (s * ψR R x)) ∂m) atTop :=
          lintegral_liminf_le fun R ↦
            ((hψR_lip R).continuous.const_mul s).rexp.measurable.ennreal_ofReal
      _ ≤ liminf (fun R : ℕ ↦ ENNReal.ofReal
            (Real.exp (s * ∫ x, ψR R x ∂m + s ^ 2 / (2 * K) + h * s))) atTop := by
          refine liminf_le_liminf (.of_forall fun R ↦ ?_)
          have hintR : Integrable (fun x ↦ Real.exp (s * ψR R x)) m :=
            Integrable.of_bound ((hψR_lip R).continuous.const_mul s).rexp.aestronglyMeasurable
              (Real.exp (s * (R : ℝ))) (.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans (hψR_abs R x)) hs.le))
          rw [← ofReal_integral_eq_lintegral_ofReal hintR (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hbound_R R)
      _ = ENNReal.ofReal (Real.exp (s ^ 2 / (2 * K) + h * s)) := hrhs_lim.liminf_eq
  have hint_ψ₀ : Integrable (fun x ↦ Real.exp (s * ψ₀ x)) m := by
    refine ⟨(hψ₀.continuous.const_mul s).rexp.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖Real.exp (s * ψ₀ x)‖ₑ ∂m < ∞
    have heq : ∀ x, ‖Real.exp (s * ψ₀ x)‖ₑ = ENNReal.ofReal (Real.exp (s * ψ₀ x)) := fun x ↦
      Real.eNorm_eq_ofReal (Real.exp_pos _).le
    simp_rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hle_ψ₀ : ∫ x, Real.exp (s * ψ₀ x) ∂m ≤ Real.exp (s ^ 2 / (2 * K) + h * s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ψ₀ (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hfatou
  have hfun_eq : (fun x ↦ Real.exp (s * ψ x)) = fun x ↦ Real.exp (s * a) * Real.exp (s * ψ₀ x) := by
    ext x; dsimp only [ψ₀]; rw [← Real.exp_add]; ring_nf
  refine ⟨?_, ?_⟩
  · rw [hfun_eq]; exact hint_ψ₀.const_mul _
  · rw [hfun_eq, integral_const_mul]
    calc Real.exp (s * a) * ∫ x, Real.exp (s * ψ₀ x) ∂m
        ≤ Real.exp (s * a) * Real.exp (s ^ 2 / (2 * K) + h * s) :=
          mul_le_mul_of_nonneg_left hle_ψ₀ (Real.exp_pos _).le
      _ = Real.exp (s * a + s ^ 2 / (2 * K) + h * s) := by rw [← Real.exp_add]; ring_nf

/-- **Bobkov–Götze exponential integrability without bounded support** (Audit §4.6, `[BS:09]`
Thm. 6.3). -/
-- tier: T2
theorem thm_BS_rough_lipschitz_mgf_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    {φ : X → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {ξ : ℝ} (hξ : 0 < ξ) :
    Integrable (fun x ↦ Real.exp (ξ * φ x)) M.reference ∧
      ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
        Real.exp (ξ * ∫ x, φ x ∂M.reference + ξ ^ 2 / (2 * K) * (L : ℝ) ^ 2 +
          h * ξ * (L : ℝ)) := by
  rcases eq_or_ne L 0 with hL | hL
  · subst hL
    obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0)
    have hconst : ∀ x, φ x = φ x₀ := fun x ↦ by
      have := hφ.dist_le_mul x x₀
      rw [NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.mp this
    simp only [hconst, integral_const, probReal_univ, one_smul, NNReal.coe_zero]
    exact ⟨integrable_const _, by simp⟩
  · have hLpos : (0 : ℝ) < L :=
      lt_of_le_of_ne L.coe_nonneg fun h0 ↦ hL (NNReal.coe_eq_zero.mp h0.symm)
    set ψ : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * φ x
    have hψ : LipschitzWith 1 ψ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [ψ, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hLpos), inv_mul_le_iff₀ hLpos,
        ← Real.dist_eq]
      exact hφ.dist_le_mul x y
    obtain ⟨hint, hle⟩ := rough_lipschitz_mgf_one_p2 M hm2 hK hh hCurv hψ (mul_pos hξ hLpos)
    have hφψ : ∀ x, ξ * φ x = ξ * L * ψ x := fun x ↦ by dsimp only [ψ]; field_simp
    have hmean : ∫ x, ψ x ∂M.reference = (L : ℝ)⁻¹ * ∫ x, φ x ∂M.reference :=
      integral_const_mul _ _
    simp_rw [hφψ]
    refine ⟨hint, hle.trans_eq ?_⟩
    rw [hmean]; congr 1; field_simp

/-- Real-constant `L`-Lipschitz formulation of `thm_BS_rough_lipschitz_mgf_p2` (`0 ≤ L`). -/
-- tier: T1
theorem thm_BS_rough_lipschitz_mgf_real_p2 (M : TauCeti.MetricMeasureSpace X)
    [IsProbabilityMeasure M.reference] (hm2 : TauCeti.HasFiniteMoment 2 M.reference)
    {h K : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hCurv : RoughCurvP2 M h K)
    {φ : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y : X, |φ x - φ y| ≤ L * dist x y)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Integrable (fun x ↦ Real.exp (ξ * φ x)) M.reference ∧
    ∫ x, Real.exp (ξ * φ x) ∂M.reference ≤
      Real.exp (ξ * ∫ x, φ x ∂M.reference + ξ ^ 2 / (2 * K) * L ^ 2 + h * ξ * L) := by
  have hlip : LipschitzWith (Real.toNNReal L) φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal L hL, Real.dist_eq]
    exact hφ x y
  simpa only [Real.coe_toNNReal L hL] using
    thm_BS_rough_lipschitz_mgf_p2 M hm2 hK hh hCurv hlip hξ

/-- **Audit §4.6 Master Theorem (`thm_BS_B_positive_consequences_p2`)**:
all five consequences of positive rough curvature (`[BS:09]` Props. 6.1–6.2, Thm. 6.3 and
`[B:14]` Thm. 4.3, Cor. 4.5) **without `Bornology.IsBounded M.support`**, replacing bounded
support by `TauCeti.HasFiniteMoment 2 M.reference` (`m ∈ P_2`) on Parts (1)–(3) and preserving
the already unbounded-support Parts (4)–(5). -/
-- tier: T2
theorem thm_BS_B_positive_consequences_p2 (M : TauCeti.MetricMeasureSpace X) :
    -- (1) h-Talagrand inequality on `P_2^{ac}` ([BS:09] Prop. 6.1)
    (∀ [IsProbabilityMeasure M.reference], TauCeti.HasFiniteMoment 2 M.reference →
      ∀ {h K : ℝ}, 0 < K → 0 ≤ h → RoughCurvP2 M h K →
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        TauCeti.boltzmannEntropy M.reference ν ≠ ⊤ →
        perturbedWassersteinPlus h ν M.reference ≤
          Real.sqrt (2 * (TauCeti.boltzmannEntropy M.reference ν).toReal / K)) ∧
    -- (2) Marton measure concentration & Gaussian specialization ([BS:09] Prop. 6.2)
    (∀ [IsProbabilityMeasure M.reference], TauCeti.HasFiniteMoment 2 M.reference →
      ∀ {h K : ℝ}, 0 < K → 0 ≤ h → RoughCurvP2 M h K →
      (∀ {A : Set X}, MeasurableSet A → 1 / 2 ≤ (M.reference A).toReal → ∀ r : ℝ,
        1 - (M.reference (Metric.thickening r A)).toReal ≤
          Real.exp (-(K / 2) * (max 0 (r - 2 * h - Real.sqrt (2 * Real.log 2 / K))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / K) + 4 * h ≤ r →
        roughConcentrationFn M r ≤ Real.exp (-K * r ^ 2 / 8))) ∧
    -- (3) Bobkov–Götze exponential integrability of Lipschitz functions ([BS:09] Thm. 6.3)
    (∀ [IsProbabilityMeasure M.reference], TauCeti.HasFiniteMoment 2 M.reference →
      ∀ {h K : ℝ}, 0 < K → 0 ≤ h → RoughCurvP2 M h K →
      ∀ {φ : X → ℝ} {L : ℝ}, 0 ≤ L → (∀ x y : X, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        Integrable (fun x ↦ Real.exp (ξ * φ x)) M.reference ∧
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
  · intro _ hm2 _ _ hK hh hCurv ν _ hE
    exact thm_BS_rough_talagrand_measure_p2 M hm2 hK hh hCurv ν hE
  · intro _ hm2 _ _ hK hh hCurv
    exact ⟨fun hA hA2 r ↦ thm_BS_rough_concentration_p2 M hm2 hK hh hCurv hA hA2 r,
      fun hr ↦ roughConcentrationFn_le_exp_p2 M hm2 hK hh hCurv hr⟩
  · intro _ hm2 _ _ hK hh hCurv _ _ hL hφ _ hξ
    exact thm_BS_rough_lipschitz_mgf_real_p2 M hm2 hK hh hCurv hL hφ hξ
  · intro _ _ _ _ hh hN hCDs _ _ hA₀ hA₁ hm₀ hm₁ _ ht _ hN' _ hζ
    exact (thm_Bonciocat_rough_brunn_minkowski_toReal M hh hN hCDs hA₀ hA₁ hm₀ hm₁ ht hN' hζ).2.2
  · intro _ _ _ hh hK hN hCDs
    exact thm_Bonciocat_BM M hh hK hN hCDs

end RoughCurvP2Consequences

/-! ### 4. Audit §4.7: General Sturm $\mathbb{D}$-Limit Stability (`thm_BS_sturm_limit_stability`)
-/

section SturmStabilityHelpers

/-- **Data-processing inequality for `InformationTheory.klDiv` under a Markov kernel**. -/
-- tier: T1
private theorem klDiv_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ m : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure m]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    InformationTheory.klDiv (κ ∘ₘ μ) (κ ∘ₘ m) ≤ InformationTheory.klDiv μ m := by
  have h1 : κ ∘ₘ μ = (μ ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd μ κ).symm
  have h2 : κ ∘ₘ m = (m ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd m κ).symm
  rw [h1, h2]
  refine (klDiv_map_le (μ ⊗ₘ κ) (m ⊗ₘ κ) measurable_snd).trans ?_
  rw [TauCeti.klDiv_compProd_eq_add_lintegral]
  simp

/-- **Data-processing inequality for `TauCeti.boltzmannEntropy` under a Markov kernel**. -/
-- tier: T1
private theorem boltzmannEntropy_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ m : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    TauCeti.boltzmannEntropy (κ ∘ₘ m) (κ ∘ₘ μ) ≤ TauCeti.boltzmannEntropy m μ := by
  rw [← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp),
    ← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp),
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact klDiv_comp_le μ m κ

/-- **Markov tail bound for superlevel sets of a density under a Boltzmann entropy bound**:
if `Ent(η | m) ≤ C₀` (`0 ≤ C₀`) and `1 < L`, then `η {ρ > L} ≤ (C₀ + 1) / log L`. -/
-- tier: T2
private theorem measure_rnDeriv_gt_le_of_boltzmannEntropy {α : Type*} [MeasurableSpace α]
    {η m : Measure α} [IsProbabilityMeasure η] [IsProbabilityMeasure m]
    (hac : η ≪ m) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 1 < L)
    (hEnt : TauCeti.boltzmannEntropy m η ≤ (C₀ : EReal)) :
    (η {x | ENNReal.ofReal L < η.rnDeriv m x}).toReal ≤ (C₀ + 1) / Real.log L := by
  have hlogL : 0 < Real.log L := Real.log_pos hL
  set S : Set α := {x | ENNReal.ofReal L < η.rnDeriv m x}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv η m)
  have hkl_le : InformationTheory.klDiv η m ≤ ENNReal.ofReal C₀ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
      TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp),
      EReal.coe_ennreal_ofReal, max_eq_left hC₀]
    exact hEnt
  have hkl_int := InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac
  have hkey : ENNReal.ofReal (Real.log L) * η S ≤ ENNReal.ofReal (C₀ + 1) := by
    have hηS : η S = ∫⁻ x in S, η.rnDeriv m x ∂m := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq η m hac]
      rw [withDensity_apply _ hS]
    rw [hηS, ← lintegral_const_mul _ (Measure.measurable_rnDeriv η m)]
    have hpt : ∀ᵐ x ∂m.restrict S,
        ENNReal.ofReal (Real.log L) * η.rnDeriv m x ≤
          ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv m x).toReal) + η.rnDeriv m x := by
      filter_upwards [ae_restrict_of_ae (η.rnDeriv_lt_top m), ae_restrict_mem hS] with x hfin hxS
      set r := (η.rnDeriv m x).toReal
      have hr_eq : η.rnDeriv m x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin.ne).symm
      have hLr : L < r := by
        change ENNReal.ofReal L < η.rnDeriv m x at hxS
        rw [hr_eq] at hxS
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          by_contra hle; push Not at hle
          have hr0 : r = 0 := le_antisymm hle ENNReal.toReal_nonneg
          rw [hr0, ENNReal.ofReal_zero] at hxS
          exact not_lt_zero hxS)).mp hxS
      have hr_pos : 0 < r := (zero_lt_one.trans hL).trans hLr
      have hlog_le : Real.log L ≤ Real.log r := Real.log_le_log (zero_lt_one.trans hL) hLr.le
      have hkl_nn : 0 ≤ InformationTheory.klFun r := InformationTheory.klFun_nonneg hr_pos.le
      rw [hr_eq, ← ENNReal.ofReal_mul hlogL.le, ← ENNReal.ofReal_add hkl_nn hr_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkl_def : InformationTheory.klFun r = r * Real.log r - r + 1 := by
        rw [InformationTheory.klFun_apply]; ring
      have h1 : Real.log L * r ≤ r * Real.log r := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog_le hr_pos.le
      linarith
    calc ∫⁻ x in S, ENNReal.ofReal (Real.log L) * η.rnDeriv m x ∂m
        ≤ ∫⁻ x in S, (ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv m x).toReal) +
            η.rnDeriv m x) ∂m := lintegral_mono_ae hpt
      _ = (∫⁻ x in S, ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv m x).toReal) ∂m) +
            ∫⁻ x in S, η.rnDeriv m x ∂m :=
          lintegral_add_left
            ((InformationTheory.measurable_klFun.comp
              (Measure.measurable_rnDeriv η m).ennreal_toReal).ennreal_ofReal) _
      _ ≤ (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (η.rnDeriv m x).toReal) ∂m) +
            ∫⁻ x, η.rnDeriv m x ∂m :=
          add_le_add (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)
      _ = InformationTheory.klDiv η m + η Set.univ := by
          rw [← hkl_int]
          congr 1
          conv_rhs => rw [← Measure.withDensity_rnDeriv_eq η m hac]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ENNReal.ofReal C₀ + 1 := by rw [measure_univ]; exact add_le_add hkl_le le_rfl
      _ = ENNReal.ofReal (C₀ + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC₀ zero_le_one]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlogL.le,
    ENNReal.toReal_ofReal (by linarith)] at hreal
  exact (le_div_iff₀ hlogL).mpr (by linarith)

/-- On a nonempty compact Polish metric space `Y`, `TauCeti.WassersteinSpace 2 Y` is compact. -/
-- tier: T2
private theorem isCompact_univ_wassersteinSpace_two_compact {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsCompact (Set.univ : Set (TauCeti.WassersteinSpace 2 Y)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hiff :=
    open TauCeti.WassersteinSpace in
    isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
      (X := Y) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y₀ (S := Set.univ)
  rw [hiff]
  refine ⟨isClosed_univ, ?_, ?_⟩
  · rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨Set.univ, isCompact_univ, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    simp [hε.le]
  · intro ε _
    obtain ⟨R₀, hR₀⟩ := (isCompact_univ (X := Y)).isBounded.subset_closedBall y₀
    let R : ℝ≥0 := ⟨max R₀ 0 + 1, by positivity⟩
    have hlt : ∀ y : Y, nndist y₀ y < R := fun y ↦ by
      rw [← NNReal.coe_lt_coe, coe_nndist, dist_comm]
      have hy : dist y y₀ ≤ R₀ := mem_closedBall.mp (hR₀ (mem_univ y))
      change dist y y₀ < max R₀ 0 + 1
      linarith [le_max_left R₀ 0]
    refine ⟨R, fun μ _ ↦ ?_⟩
    have hempty : {y : Y | R ≤ nndist y₀ y} = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ (not_le_of_gt (hlt y)) hy
    rw [hempty]; simp

/-- Helper: `sinh x ≤ x * exp (x ^ 2 / 2)` for all `x ≥ 0`. -/
-- tier: T2
private theorem sinh_le_mul_exp_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.exp (x ^ 2 / 2) := by
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let k : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
    have hk_deriv : ∀ u : ℝ, HasDerivAt k (u * Real.sinh u) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ v * Real.cosh v) (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      have h2 := h1.sub (Real.hasDerivAt_sinh u)
      convert h2 using 1
      ring
    have hk_mono : MonotoneOn k (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hk_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hk_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hk_deriv u).deriv]
          have hu0 : 0 ≤ u := interior_subset hu
          exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0))
    have h0 := hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [k, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  have hcosh_le : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    let g : ℝ → ℝ := fun u ↦ Real.cosh u * Real.exp (-(u ^ 2 / 2))
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt g ((Real.sinh u - u * Real.cosh u) * Real.exp (-(u ^ 2 / 2))) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ -(v ^ 2 / 2)) (-u) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).neg
        convert this using 1; ring
      have h2 : HasDerivAt (fun v : ℝ ↦ Real.cosh v * Real.exp (-(v ^ 2 / 2)))
          (Real.sinh u * Real.exp (-(u ^ 2 / 2)) +
            Real.cosh u * (Real.exp (-(u ^ 2 / 2)) * (-u))) u :=
        (Real.hasDerivAt_cosh u).mul ((Real.hasDerivAt_exp _).comp u h1)
      convert h2 using 1; ring
    have hg_anti : AntitoneOn g (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hg_deriv u).deriv]
          have hu0 : 0 ≤ u := interior_subset hu
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsinh_le u hu0))
            (Real.exp_pos _).le)
    have h0 := hg_anti (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    simp only [g, Real.cosh_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero,
      mul_one] at h0
    have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    calc Real.cosh x = Real.cosh x * Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (x ^ 2 / 2) := mul_le_mul_of_nonneg_right h0 hexp_pos.le
      _ = Real.exp (x ^ 2 / 2) := one_mul _
  exact (hsinh_le x hx).trans (mul_le_mul_of_nonneg_left hcosh_le hx)

/-- Helper: `x ≤ sinh x` for all `x ≥ 0`. -/
-- tier: T2
private theorem self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hg : ∀ u : ℝ, HasDerivAt g (Real.cosh u - 1) u := fun u ↦
    (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hg u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [(hg u).deriv]; linarith [Real.one_le_cosh u])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, Real.sinh_zero, sub_self] at h0
  linarith

/-- Uniform negative-curvature lower bound on `distortionTau` for `K ≤ 0`, `1 < N'`, `s ∈ [0, 1]`:
`ofReal (s * exp (-(-K) * θ ^ 2 / (2 * N'))) ≤ distortionTau K N' s θ`. -/
-- tier: T2
private theorem ofReal_mul_exp_le_distortionTau_of_nonpos {K N' s θ : ℝ}
    (hK : K ≤ 0) (hN' : 1 < N') (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    ENNReal.ofReal (s * Real.exp (-((-K) * θ ^ 2 / (2 * N')))) ≤
      TauCeti.distortionTau K N' s θ := by
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hNm1 : 0 < N' - 1 := sub_pos.mpr hN'
  rcases hK.eq_or_lt with rfl | hKlt
  · simp [TauCeti.distortionTau_zero_left]
  rcases eq_or_ne θ 0 with rfl | hθne
  · simp [TauCeti.distortionTau_zero_right]
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθne
  have hKθ : K * θ ^ 2 < 0 := mul_neg_of_neg_of_pos hKlt hθ2
  have hlt_pi : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 := hKθ.trans (by positivity)
  rw [TauCeti.distortionTau_of_one_lt hN' hlt_pi, TauCeti.distortionSigma_of_neg hNm1 hKθ]
  set u : ℝ := Real.sqrt (-(K * θ ^ 2 / (N' - 1)))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_neg_of_pos hKθ hNm1))
  have hu2 : u ^ 2 = (-K) * θ ^ 2 / (N' - 1) := by
    rw [Real.sq_sqrt (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hKθ.le hNm1.le))]
    ring
  have hratio : s * Real.exp (-(u ^ 2 / 2)) ≤ Real.sinh (s * u) / Real.sinh u := by
    have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
    rw [le_div_iff₀ hsinh_pos]
    calc s * Real.exp (-(u ^ 2 / 2)) * Real.sinh u
        ≤ s * Real.exp (-(u ^ 2 / 2)) * (u * Real.exp (u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (sinh_le_mul_exp_half_sq hu_pos.le) (by positivity)
      _ = s * u * (Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2)) := by ring
      _ = s * u := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.sinh (s * u) := self_le_sinh (mul_nonneg hs0 hu_pos.le)
  have hp1 : 0 ≤ 1 - 1 / N' := sub_nonneg.mpr ((div_le_one hN'0).mpr hN'.le)
  have hstep : ENNReal.ofReal (s * Real.exp (-(u ^ 2 / 2))) ^ (1 - 1 / N') ≤
      ENNReal.ofReal (Real.sinh (s * u) / Real.sinh u) ^ (1 - 1 / N') :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hp1
  refine le_trans ?_ (mul_le_mul' le_rfl hstep)
  rw [ENNReal.ofReal_rpow_of_nonneg hs0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hs0 (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add_of_nonneg hs0
    (by positivity) hp1, add_sub_cancel, Real.rpow_one, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs0
  rw [hu2]
  have hident : -((-K) * θ ^ 2 / (N' - 1) / 2) * (1 - 1 / N') = -((-K) * θ ^ 2 / (2 * N')) := by
    field_simp [hN'0.ne', hNm1.ne']
  rw [hident]

private theorem map_swap_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) : (π.map Prod.swap).map Prod.swap = π := by
  rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- **Sturm lifting / pushing cross-distance and `W₂` comparison via a metric coupling**:
given a metric coupling `f` of `X` and `Y`, probability measures `mX, mY`, a coupling `π` of
`(mX, mY)` with `eLpNorm f 2 π ≤ ε`, and `μ = ρ • mY` with `ρ ≤ C`, the lifted measure
`μX = (π.map Prod.swap).condKernel ∘ₘ μ` couples to `μ` with `L²(f)`-cost `≤ √C * ε`. -/
-- tier: T2
private theorem lift_measure_bounds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
    [Nonempty X] [Nonempty Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {mX : Measure X} {mY : Measure Y} [IsProbabilityMeasure mX] [IsProbabilityMeasure mY]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π mX mY)
    {μ : Measure Y} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 < C)
    (hμ_le : μ ≤ ENNReal.ofReal C • mY) :
    letI : IsProbabilityMeasure (π.map Prod.swap) :=
      (TauCeti.isCoupling_map_swap_iff.mpr hπ).isProbabilityMeasure
    let lam : Kernel Y X := (π.map Prod.swap).condKernel
    let μX : Measure X := lam ∘ₘ μ
    let γ : Measure (X × Y) := ((μ ⊗ₘ lam).map Prod.swap)
    IsProbabilityMeasure μX ∧
      μX ≤ ENNReal.ofReal C • mX ∧
      TauCeti.IsCoupling γ μX μ ∧
      γ ≤ ENNReal.ofReal C • π ∧
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ ≤
        ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hπs : TauCeti.IsCoupling (π.map Prod.swap) mY mX := TauCeti.isCoupling_map_swap_iff.mpr hπ
  have : IsProbabilityMeasure (π.map Prod.swap) := hπs.isProbabilityMeasure
  let lam : Kernel Y X := (π.map Prod.swap).condKernel
  let μX : Measure X := lam ∘ₘ μ
  let γ : Measure (X × Y) := ((μ ⊗ₘ lam).map Prod.swap)
  have hcomp_m : lam ∘ₘ mY = mX := hπs.condKernel_comp
  have hcp_m : mY ⊗ₘ lam = (π.map Prod.swap) := hπs.compProd_condKernel
  have hμX_prob : IsProbabilityMeasure μX := inferInstance
  have hμX_le : μX ≤ ENNReal.ofReal C • mX := by
    rw [← hcomp_m]
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.bind_apply hs lam.aemeasurable, smul_apply, smul_eq_mul,
      Measure.bind_apply hs lam.aemeasurable]
    have h2 := lintegral_mono' hμ_le le_rfl (f := fun y ↦ lam y s)
    rwa [lintegral_smul_measure, smul_eq_mul] at h2
  have hγ_coup : TauCeti.IsCoupling γ μX μ := by
    rw [TauCeti.isCoupling_map_swap_iff]
    exact TauCeti.isCoupling_compProd μ lam
  have hγ_le : γ ≤ ENNReal.ofReal C • π := by
    have h1 : μ ⊗ₘ lam ≤ ENNReal.ofReal C • (mY ⊗ₘ lam) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.compProd_apply hs, smul_apply, smul_eq_mul, Measure.compProd_apply hs]
      have h2 := lintegral_mono' hμ_le le_rfl (f := fun y ↦ lam y (Prod.mk y ⁻¹' s))
      rwa [lintegral_smul_measure, smul_eq_mul] at h2
    rw [hcp_m] at h1
    have h2 : (μ ⊗ₘ lam).map Prod.swap ≤
        (ENNReal.ofReal C • Measure.map Prod.swap π).map Prod.swap :=
      Measure.le_iff.mpr fun s hs ↦ by
        rw [Measure.map_apply measurable_swap hs, Measure.map_apply measurable_swap hs]
        exact h1 (Prod.swap ⁻¹' s)
    have hms : (ENNReal.ofReal C • Measure.map Prod.swap π).map Prod.swap =
        ENNReal.ofReal C • π := by
      rw [Measure.map_smul, map_swap_map_swap]
      exact measurable_swap.aemeasurable
    exact h2.trans_eq hms
  have hf_meas : Measurable fun z : X × Y ↦ f z.1 z.2 := hf.continuous.measurable
  have hcost : eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π := by
    calc eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ
        ≤ eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 (ENNReal.ofReal C • π) :=
          eLpNorm_mono_measure _ hγ_le
      _ = ENNReal.ofReal C ^ (1 / (2 : ℝ)) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π := by
          rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
          simp [ENNReal.toReal_ofNat, one_div]
      _ = ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π := by
          rw [ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity), ← Real.sqrt_eq_rpow]
  exact ⟨hμX_prob, hμX_le, hγ_coup, hγ_le, hcost⟩

/-- **Metric-coupling triangle bound on `W₂` via gluing**:
if `γ₀` couples `(μ₀X, μ₀Y)` and `γ₁` couples `(μ₁X, μ₁Y)` with `L²(f)` costs `a₀, a₁`, then
`W₂(μ₀X, μ₁X) ≤ a₀ + W₂(μ₀Y, μ₁Y) + a₁` and `W₂(μ₀Y, μ₁Y) ≤ a₀ + W₂(μ₀X, μ₁X) + a₁`. -/
-- tier: T2
private theorem wassersteinEDist_le_of_metricCoupling {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {μ₀X μ₁X : Measure X} {μ₀Y μ₁Y : Measure Y}
    [IsProbabilityMeasure μ₀X] [IsProbabilityMeasure μ₁X]
    [IsProbabilityMeasure μ₀Y] [IsProbabilityMeasure μ₁Y]
    {γ₀ γ₁ : Measure (X × Y)}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀X μ₀Y) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁X μ₁Y) :
    TauCeti.wassersteinEDist 2 μ₀X μ₁X ≤
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ +
        TauCeti.wassersteinEDist 2 μ₀Y μ₁Y +
        eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
  have : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀Y Set.univ ≠ 0); ⟨x⟩
  have hXne : Nonempty X := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀X Set.univ ≠ 0); ⟨x⟩
  have hf_meas : Measurable fun z : X × Y ↦ f z.1 z.2 := hf.continuous.measurable
  obtain ⟨q, hq, hq_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top μ₀Y μ₁Y ⟨μ₀Y.prod μ₁Y, TauCeti.isCoupling_prod μ₀Y μ₁Y⟩
  rw [← hq_opt]
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  -- Glue `γ₀` (on `X × Y`), `q` (on `Y × Y`), and `(γ₁.map Prod.swap)` (on `Y × X`).
  let τ₁ : Measure (X × Y × Y) := γ₀.glue q.condKernel
  have hτ₁_xy : τ₁.map (Prod.map id Prod.fst) = γ₀ := Measure.map_prodMap_id_fst_glue γ₀ _
  have hτ₁_yy : τ₁.snd = q := Measure.snd_glue_condKernel γ₀ q (hγ₀.snd_eq.trans hq.fst_eq.symm)
  have hτ₁_y2 : (τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2))).snd = μ₁Y := by
    have heq : (Prod.snd : (X × Y) × Y → Y) ∘ (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
        Prod.snd ∘ Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq, ← Measure.map_map
      measurable_snd measurable_snd]
    change τ₁.snd.snd = μ₁Y
    rw [hτ₁_yy, hq.snd_eq]
  have hγ₁s : TauCeti.IsCoupling (γ₁.map Prod.swap) μ₁Y μ₁X :=
    TauCeti.isCoupling_map_swap_iff.mpr hγ₁
  have : IsProbabilityMeasure (γ₁.map Prod.swap) := hγ₁s.isProbabilityMeasure
  let τ : Measure ((X × Y) × Y × X) :=
    (τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2))).glue (γ₁.map Prod.swap).condKernel
  have hτ_12 : τ.map (Prod.map id Prod.fst) = τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ_34 : τ.snd = (γ₁.map Prod.swap) :=
    Measure.snd_glue_condKernel _ _ (hτ₁_y2.trans hγ₁s.fst_eq.symm)
  -- Project `τ` onto `(x₀, x₁) : X × X` to get a coupling `qX` of `(μ₀X, μ₁X)`.
  let projXX : (X × Y) × Y × X → X × X := fun w ↦ (w.1.1, w.2.2)
  have hqX : TauCeti.IsCoupling (τ.map projXX) μ₀X μ₁X := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      have h1 : (Prod.fst ∘ projXX) =
          ((Prod.fst : X × Y → X) ∘ (Prod.fst : (X × Y) × Y → X × Y)) ∘
            Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : ((Prod.fst : X × Y → X) ∘ Prod.fst) ∘
          (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h2, ← Measure.map_map measurable_fst (by fun_prop), hτ₁_xy, ← Measure.fst, hγ₀.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      have h1 : (Prod.snd ∘ projXX) = (Prod.snd : Y × X → X) ∘ Prod.snd := rfl
      rw [h1, ← Measure.map_map measurable_snd measurable_snd]
      change τ.snd.snd = μ₁X
      rw [hτ_34, hγ₁s.snd_eq]
  refine (TauCeti.wassersteinEDist_le hqX 2).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
  -- Pointwise triangle inequality `edist w.1.1 w.2.2 ≤ f w.1.1 w.1.2 + edist w.1.2 w.2.1 + f w.2.2
  -- w.2.1`.
  have htri : ∀ w : (X × Y) × Y × X,
      edist w.1.1 w.2.2 ≤ f w.1.1 w.1.2 + edist w.1.2 w.2.1 + f w.2.2 w.2.1 := fun w ↦ by
    calc edist w.1.1 w.2.2 ≤ f w.1.1 w.2.1 + f w.2.2 w.2.1 := hf.edist_left_le w.1.1 w.2.2 w.2.1
      _ ≤ (f w.1.1 w.1.2 + edist w.1.2 w.2.1) + f w.2.2 w.2.1 :=
          add_le_add (hf.le_add_edist_right w.1.1 w.2.1 w.1.2 |>.trans_eq
            (by rw [edist_comm])) le_rfl
  have hm1 : AEMeasurable (fun w : (X × Y) × Y × X ↦ f w.1.1 w.1.2) τ :=
    (hf_meas.comp (measurable_fst)).aemeasurable
  have hm2 : AEMeasurable (fun w : (X × Y) × Y × X ↦ edist w.1.2 w.2.1) τ :=
    (measurable_edist.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).aemeasurable
  have hm3 : AEMeasurable (fun w : (X × Y) × Y × X ↦ f w.2.2 w.2.1) τ :=
    (hf_meas.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd))).aemeasurable
  have hmink : eLpNorm (fun w : (X × Y) × Y × X ↦ edist w.1.1 w.2.2) 2 τ ≤
      eLpNorm (fun w ↦ f w.1.1 w.1.2) 2 τ +
        eLpNorm (fun w ↦ edist w.1.2 w.2.1) 2 τ +
        eLpNorm (fun w ↦ f w.2.2 w.2.1) 2 τ := by
    refine (eLpNorm_mono_eNorm (g := fun w : (X × Y) × Y × X ↦
        f w.1.1 w.1.2 + edist w.1.2 w.2.1 + f w.2.2 w.2.1)
      (measurable_edist.comp (show Measurable projXX by fun_prop)).aestronglyMeasurable
      fun w ↦ by dsimp only [Function.comp_apply,
        projXX]; simp only [eNorm_eq_self]; exact htri w).trans ?_
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
  -- Identify the three marginal `eLpNorm`s.
  have he1 : eLpNorm (fun w : (X × Y) × Y × X ↦ f w.1.1 w.1.2) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ := by
    have hmap : τ.map Prod.fst = γ₀ := by
      have h1 : (Prod.fst : (X × Y) × Y × X → X × Y) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hτ_12,
        Measure.map_map measurable_fst (by fun_prop)]
      have h2 : Prod.fst ∘ (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.map id Prod.fst := rfl
      rw [h2, hτ₁_xy]
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable measurable_fst.aemeasurable]
    rfl
  have he2 : eLpNorm (fun w : (X × Y) × Y × X ↦ edist w.1.2 w.2.1) 2 τ =
      eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) 2 q := by
    let pYY : (X × Y) × Y × X → Y × Y := fun w ↦ (w.1.2, w.2.1)
    have hmap : τ.map pYY = q := by
      have h1 : pYY = (fun p : (X × Y) × Y ↦ (p.1.2, p.2)) ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : (fun p : (X × Y) × Y ↦ (p.1.2, p.2)) ∘
          (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) = Prod.snd := rfl
      rw [h2, ← Measure.snd, hτ₁_yy]
    rw [← hmap, eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
    rfl
  have he3 : eLpNorm (fun w : (X × Y) × Y × X ↦ f w.2.2 w.2.1) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ := by
    have hmap : τ.map (Prod.swap ∘ Prod.snd) = γ₁ := by
      rw [← Measure.map_map measurable_swap measurable_snd, ← Measure.snd, hτ_34]
      exact map_swap_map_swap γ₁
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable (by fun_prop)]
    rfl
  rw [he1, he2, he3] at hmink
  simpa only [Function.comp_def, projXX, add_assoc] using hmink

/-- **Push-back `W₂` comparison using the `{σ ≤ L}` / `{σ > L}` entropy truncation trick**:
requires **zero** diameter bound on `X` — only compactness (`diam Y ≤ D`) of the limit `Y` and
an entropy bound on `η`. -/
-- tier: T2
private theorem pushback_wassersteinEDist_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty X] [Nonempty Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {mX : Measure X} {mY : Measure Y} [IsProbabilityMeasure mX] [IsProbabilityMeasure mY]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π mX mY)
    {μY : Measure Y} [IsProbabilityMeasure μY] {C : ℝ} (hC : 0 < C)
    (hμY_le : μY ≤ ENNReal.ofReal C • mY)
    {η : Measure X} [IsProbabilityMeasure η] (hη_ac : η ≪ mX)
    {L : ℝ} (hL : 0 < L) :
    letI : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    letI : IsProbabilityMeasure (π.map Prod.swap) :=
      (TauCeti.isCoupling_map_swap_iff.mpr hπ).isProbabilityMeasure
    let μX : Measure X := (π.map Prod.swap).condKernel ∘ₘ μY
    let ηY : Measure Y := π.condKernel ∘ₘ η
    let S_hi : Set X := {x | ENNReal.ofReal L < η.rnDeriv mX x}
    TauCeti.wassersteinEDist 2 μY ηY ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π +
        TauCeti.wassersteinEDist 2 μX η +
        ENNReal.ofReal (Real.sqrt L) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π +
        ENNReal.ofReal (Metric.diam (Set.univ : Set Y)) * (η S_hi) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hπs : TauCeti.IsCoupling (π.map Prod.swap) mY mX := TauCeti.isCoupling_map_swap_iff.mpr hπ
  have : IsProbabilityMeasure (π.map Prod.swap) := hπs.isProbabilityMeasure
  obtain ⟨hμX_prob, -, hγ₀, -, hγ₀_cost⟩ := lift_measure_bounds hf hπ hC hμY_le
  set μX : Measure X := (π.map Prod.swap).condKernel ∘ₘ μY
  set ηY : Measure Y := π.condKernel ∘ₘ η
  set γ₀ : Measure (X × Y) := ((μY ⊗ₘ (π.map Prod.swap).condKernel).map Prod.swap)
  set γ₁ : Measure (X × Y) := η ⊗ₘ π.condKernel
  have hγ₁ : TauCeti.IsCoupling γ₁ η ηY := TauCeti.isCoupling_compProd η π.condKernel
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
  have : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure
  set S_hi : Set X := {x | ENNReal.ofReal L < η.rnDeriv mX x}
  set S_lo : Set X := S_hiᶜ
  have hShi_meas : MeasurableSet S_hi :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv η mX)
  have hSlo_meas : MeasurableSet S_lo := hShi_meas.compl
  have hf_meas : Measurable fun z : X × Y ↦ f z.1 z.2 := hf.continuous.measurable
  -- Bound `eLpNorm (1_{S_lo} * f) 2 γ₁ ≤ √L * eLpNorm f 2 π`.
  have hlo_cost :
      eLpNorm (fun z : X × Y ↦ if z.1 ∈ S_lo then f z.1 z.2 else 0) 2 γ₁ ≤
        ENNReal.ofReal (Real.sqrt L) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π := by
    have hη_lo : η.restrict S_lo ≤ ENNReal.ofReal L • mX := by
      refine Measure.le_iff.mpr fun A hA ↦ ?_
      rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul]
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq η mX hη_ac]
      rw [withDensity_apply _ (hA.inter hSlo_meas)]
      calc ∫⁻ x in A ∩ S_lo, η.rnDeriv mX x ∂mX
          ≤ ∫⁻ _x in A ∩ S_lo, ENNReal.ofReal L ∂mX := by
            refine setLIntegral_mono' (hA.inter hSlo_meas) fun x hx ↦ ?_
            exact le_of_not_gt hx.2
        _ = ENNReal.ofReal L * mX (A ∩ S_lo) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal L * mX A := mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
    have hcp_le : (η.restrict S_lo) ⊗ₘ π.condKernel ≤ ENNReal.ofReal L • π := by
      have hcp_eq : mX ⊗ₘ π.condKernel = π := hπ.compProd_condKernel
      calc (η.restrict S_lo) ⊗ₘ π.condKernel
          ≤ ENNReal.ofReal L • (mX ⊗ₘ π.condKernel) := by
            refine Measure.le_iff.mpr fun A hA ↦ ?_
            rw [Measure.compProd_apply hA, smul_apply, smul_eq_mul, Measure.compProd_apply hA]
            have h2 := lintegral_mono' hη_lo le_rfl (f := fun x ↦ π.condKernel x (Prod.mk x ⁻¹' A))
            rwa [lintegral_smul_measure, smul_eq_mul] at h2
        _ = ENNReal.ofReal L • π := by rw [hcp_eq]
    have hm_ind : Measurable fun z : X × Y ↦ if z.1 ∈ S_lo then f z.1 z.2 else 0 :=
      Measurable.ite (hSlo_meas.preimage measurable_fst) hf_meas measurable_const
    rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hm_ind.aemeasurable,
      TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hf_meas.aemeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlin_eq : ∫⁻ z, (if z.1 ∈ S_lo then f z.1 z.2 else 0) ^ (2 : ℝ) ∂γ₁ =
        ∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂((η.restrict S_lo) ⊗ₘ π.condKernel) := by
      rw [Measure.lintegral_compProd (hm_ind.pow_const _),
        Measure.lintegral_compProd (hf_meas.pow_const _),
        ← lintegral_indicator hSlo_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S_lo
      · simp [hx]
      · simp [hx]
    rw [hlin_eq]
    have hlin_le : ∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂((η.restrict S_lo) ⊗ₘ π.condKernel) ≤
        ENNReal.ofReal L * ∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂π := by
      simpa [lintegral_smul_measure] using lintegral_mono' hcp_le le_rfl
    calc (∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂((η.restrict S_lo) ⊗ₘ π.condKernel)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal L * ∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlin_le (by positivity)
      _ = ENNReal.ofReal L ^ (1 / 2 : ℝ) * (∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (Real.sqrt L) * (∫⁻ z, f z.1 z.2 ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hL.le (by positivity), ← Real.sqrt_eq_rpow]
  -- Glue `(γ₀.map Prod.swap)` (on `Y × X`), any coupling `q` of `(μX, η)`, and `γ₁` (on `X × Y`).
  set D : ℝ := Metric.diam (Set.univ : Set Y)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hY_diam : ∀ y₁ y₂ : Y, edist y₁ y₂ ≤ ENNReal.ofReal D := fun y₁ y₂ ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem (isCompact_univ (X := Y)).isBounded (mem_univ y₁) (mem_univ y₂))
  obtain ⟨q, hq, hq_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top μX η ⟨μX.prod η, TauCeti.isCoupling_prod μX η⟩
  change TauCeti.wassersteinEDist 2 μY ηY ≤
    ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π +
      TauCeti.wassersteinEDist 2 μX η +
      ENNReal.ofReal (Real.sqrt L) * eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 π +
      ENNReal.ofReal D * (η {x | ENNReal.ofReal L < η.rnDeriv mX x}) ^ (1 / 2 : ℝ)
  rw [← hq_opt]
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hγ₀s : TauCeti.IsCoupling (γ₀.map Prod.swap) μY μX := TauCeti.isCoupling_map_swap_iff.mpr hγ₀
  have : IsProbabilityMeasure (γ₀.map Prod.swap) := hγ₀s.isProbabilityMeasure
  let τ₁ : Measure (Y × X × X) := (γ₀.map Prod.swap).glue q.condKernel
  have hτ₁_yx : τ₁.map (Prod.map id Prod.fst) = (γ₀.map Prod.swap) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ₁_xx : τ₁.snd = q := Measure.snd_glue_condKernel _ _ (hγ₀s.snd_eq.trans hq.fst_eq.symm)
  have hτ₁_x2 : (τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2))).snd = η := by
    have heq : (Prod.snd : (Y × X) × X → X) ∘ (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
        Prod.snd ∘ Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq, ← Measure.map_map
      measurable_snd measurable_snd]
    change τ₁.snd.snd = η
    rw [hτ₁_xx, hq.snd_eq]
  let τ : Measure ((Y × X) × X × Y) :=
    (τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2))).glue γ₁.condKernel
  have hτ_12 : τ.map (Prod.map id Prod.fst) = τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ_34 : τ.snd = γ₁ := Measure.snd_glue_condKernel _ _ (hτ₁_x2.trans hγ₁.fst_eq.symm)
  let projYY : (Y × X) × X × Y → Y × Y := fun w ↦ (w.1.1, w.2.2)
  have hqY : TauCeti.IsCoupling (τ.map projYY) μY ηY := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      have h1 : (Prod.fst ∘ projYY) =
          ((Prod.fst : Y × X → Y) ∘ (Prod.fst : (Y × X) × X → Y × X)) ∘
            Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : ((Prod.fst : Y × X → Y) ∘ Prod.fst) ∘
          (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h2, ← Measure.map_map measurable_fst (by fun_prop), hτ₁_yx, ← Measure.fst, hγ₀s.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      have h1 : (Prod.snd ∘ projYY) = (Prod.snd : X × Y → Y) ∘ Prod.snd := rfl
      rw [h1, ← Measure.map_map measurable_snd measurable_snd]
      change τ.snd.snd = ηY
      rw [hτ_34, hγ₁.snd_eq]
  refine (TauCeti.wassersteinEDist_le hqY 2).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
  -- Pointwise split on `w.2.1 ∈ S_lo` vs `w.2.1 ∈ S_hi`:
  have htri : ∀ w : (Y × X) × X × Y,
      edist w.1.1 w.2.2 ≤
        f w.1.2 w.1.1 + edist w.1.2 w.2.1 +
          (if w.2.1 ∈ S_lo then f w.2.1 w.2.2 else 0) +
          (if w.2.1 ∈ S_hi then ENNReal.ofReal D else 0) := fun w ↦ by
    by_cases hw : w.2.1 ∈ S_hi
    · have hnot : w.2.1 ∉ S_lo := fun h ↦ h hw
      simp only [hw, hnot, ↓reduceIte]
      exact (hY_diam w.1.1 w.2.2).trans le_add_self
    · have hlo : w.2.1 ∈ S_lo := hw
      simp only [hw, hlo, ↓reduceIte, add_zero]
      calc edist w.1.1 w.2.2 ≤ f w.2.1 w.1.1 + f w.2.1 w.2.2 := hf.edist_right_le w.2.1 w.1.1 w.2.2
        _ ≤ (edist w.2.1 w.1.2 + f w.1.2 w.1.1) + f w.2.1 w.2.2 :=
            add_le_add (hf.le_edist_add_left w.2.1 w.1.2 w.1.1) le_rfl
        _ = f w.1.2 w.1.1 + edist w.1.2 w.2.1 + f w.2.1 w.2.2 := by
          rw [edist_comm, add_comm (edist _ _)]
  have hmink : eLpNorm (fun w : (Y × X) × X × Y ↦ edist w.1.1 w.2.2) 2 τ ≤
      eLpNorm (fun w ↦ f w.1.2 w.1.1) 2 τ +
        eLpNorm (fun w ↦ edist w.1.2 w.2.1) 2 τ +
        eLpNorm (fun w ↦ if w.2.1 ∈ S_lo then f w.2.1 w.2.2 else 0) 2 τ +
        eLpNorm (fun w ↦ if w.2.1 ∈ S_hi then ENNReal.ofReal D else 0) 2 τ := by
    refine (eLpNorm_mono_eNorm (g := fun w : (Y × X) × X × Y ↦
        f w.1.2 w.1.1 + edist w.1.2 w.2.1 + (if w.2.1 ∈ S_lo then f w.2.1 w.2.2 else 0) +
          (if w.2.1 ∈ S_hi then ENNReal.ofReal D else 0))
      (measurable_edist.comp (show Measurable projYY by fun_prop)).aestronglyMeasurable
      fun w ↦ by dsimp only [Function.comp_apply,
        projYY]; simp only [eNorm_eq_self]; exact htri w).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_add_le one_le_two
  -- Identify the four marginals.
  have he1 : eLpNorm (fun w : (Y × X) × X × Y ↦ f w.1.2 w.1.1) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ := by
    have hmap : τ.map (Prod.swap ∘ Prod.fst) = γ₀ := by
      rw [← Measure.map_map measurable_swap measurable_fst]
      have h1 : (Prod.fst : (Y × X) × X × Y → Y × X) = Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hτ_12,
        Measure.map_map measurable_fst (by fun_prop)]
      have h2 : Prod.fst ∘ (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.map id Prod.fst := rfl
      rw [h2, hτ₁_yx]; exact map_swap_map_swap γ₀
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable (by fun_prop)]
    rfl
  have he2 : eLpNorm (fun w : (Y × X) × X × Y ↦ edist w.1.2 w.2.1) 2 τ =
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 q := by
    let pXX : (Y × X) × X × Y → X × X := fun w ↦ (w.1.2, w.2.1)
    have hmap : τ.map pXX = q := by
      have h1 : pXX = (fun p : (Y × X) × X ↦ (p.1.2, p.2)) ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : (fun p : (Y × X) × X ↦ (p.1.2, p.2)) ∘
          (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) = Prod.snd := rfl
      rw [h2, ← Measure.snd, hτ₁_xx]
    rw [← hmap, eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
    rfl
  have he3 : eLpNorm (fun w : (Y × X) × X × Y ↦ if w.2.1 ∈ S_lo then f w.2.1 w.2.2 else 0) 2 τ =
      eLpNorm (fun z : X × Y ↦ if z.1 ∈ S_lo then f z.1 z.2 else 0) 2 γ₁ := by
    have hm3 : Measurable fun z : X × Y ↦ if z.1 ∈ S_lo then f z.1 z.2 else 0 :=
      Measurable.ite (hSlo_meas.preimage measurable_fst) hf_meas measurable_const
    rw [← hτ_34, Measure.snd,
      eLpNorm_map_measure hm3.aestronglyMeasurable measurable_snd.aemeasurable]
    rfl
  have he4 : eLpNorm (fun w : (Y × X) × X × Y ↦ if w.2.1 ∈ S_hi then ENNReal.ofReal D else 0) 2 τ =
      ENNReal.ofReal D * (η S_hi) ^ (1 / 2 : ℝ) := by
    have hmap : τ.map (Prod.fst ∘ Prod.snd) = η := by
      rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hτ_34, ← Measure.fst,
        hγ₁.fst_eq]
    have hm4 : Measurable fun x : X ↦ if x ∈ S_hi then ENNReal.ofReal D else 0 :=
      Measurable.ite hShi_meas measurable_const measurable_const
    rw [show (fun w : (Y × X) × X × Y ↦ if w.2.1 ∈ S_hi then ENNReal.ofReal D else 0) =
        (fun x : X ↦ if x ∈ S_hi then ENNReal.ofReal D else 0) ∘ (Prod.fst ∘ Prod.snd) from rfl,
      ← eLpNorm_map_measure hm4.aestronglyMeasurable (by fun_prop), hmap,
      TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hm4.aemeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hite : (fun x : X ↦ (if x ∈ S_hi then ENNReal.ofReal D else 0) ^ (2 : ℝ)) =
        S_hi.indicator (fun _ ↦ ENNReal.ofReal D ^ (2 : ℝ)) := by
      ext x
      by_cases hx : x ∈ S_hi <;> simp [hx]
    rw [hite, lintegral_indicator_const hShi_meas,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
    norm_num
  rw [he1, he2, he3, he4] at hmink
  refine hmink.trans ?_
  gcongr

/-- **Cross-space perturbed Wasserstein comparison (`+h` lower bound and `-h` upper bound)**
across a metric coupling `f`. -/
-- tier: T2
private theorem perturbedWassersteinEDistPlus_le_of_metricCoupling {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {μ₀X μ₁X : Measure X} {μ₀Y μ₁Y : Measure Y}
    [IsProbabilityMeasure μ₀X] [IsProbabilityMeasure μ₁X]
    [IsProbabilityMeasure μ₀Y] [IsProbabilityMeasure μ₁Y]
    {γ₀ γ₁ : Measure (X × Y)}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀X μ₀Y) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁X μ₁Y)
    (h hn : ℝ) :
    perturbedWassersteinEDistPlus h μ₀Y μ₁Y ≤
      perturbedWassersteinEDistPlus hn μ₀X μ₁X +
        eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ +
        eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ +
        ENNReal.ofReal |hn - h| := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
  have : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀Y Set.univ ≠ 0); ⟨x⟩
  have hXne : Nonempty X := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀X Set.univ ≠ 0); ⟨x⟩
  have hf_meas : Measurable fun z : X × Y ↦ f z.1 z.2 := hf.continuous.measurable
  rw [perturbedWassersteinEDistPlus_eq_iInf_eLpNorm, perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
  simp_rw [ENNReal.iInf_add]
  refine le_iInf₂ fun q hq ↦ ?_
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hγ₀s : TauCeti.IsCoupling (γ₀.map Prod.swap) μ₀Y μ₀X :=
    TauCeti.isCoupling_map_swap_iff.mpr hγ₀
  have : IsProbabilityMeasure (γ₀.map Prod.swap) := hγ₀s.isProbabilityMeasure
  let τ₁ : Measure (Y × X × X) := (γ₀.map Prod.swap).glue q.condKernel
  have hτ₁_yx : τ₁.map (Prod.map id Prod.fst) = (γ₀.map Prod.swap) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ₁_xx : τ₁.snd = q := Measure.snd_glue_condKernel _ _ (hγ₀s.snd_eq.trans hq.fst_eq.symm)
  have hτ₁_x2 : (τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2))).snd = μ₁X := by
    have heq : (Prod.snd : (Y × X) × X → X) ∘ (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
        Prod.snd ∘ Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq, ← Measure.map_map
      measurable_snd measurable_snd]
    change τ₁.snd.snd = μ₁X
    rw [hτ₁_xx, hq.snd_eq]
  let τ : Measure ((Y × X) × X × Y) :=
    (τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2))).glue γ₁.condKernel
  have : IsProbabilityMeasure τ := inferInstance
  have hτ_12 : τ.map (Prod.map id Prod.fst) = τ₁.map (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ_34 : τ.snd = γ₁ := Measure.snd_glue_condKernel _ _ (hτ₁_x2.trans hγ₁.fst_eq.symm)
  let projYY : (Y × X) × X × Y → Y × Y := fun w ↦ (w.1.1, w.2.2)
  have hqY : TauCeti.IsCoupling (τ.map projYY) μ₀Y μ₁Y := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      have h1 : (Prod.fst ∘ projYY) =
          ((Prod.fst : Y × X → Y) ∘ (Prod.fst : (Y × X) × X → Y × X)) ∘
            Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : ((Prod.fst : Y × X → Y) ∘ Prod.fst) ∘
          (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h2, ← Measure.map_map measurable_fst (by fun_prop), hτ₁_yx, ← Measure.fst, hγ₀s.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      have h1 : (Prod.snd ∘ projYY) = (Prod.snd : X × Y → Y) ∘ Prod.snd := rfl
      rw [h1, ← Measure.map_map measurable_snd measurable_snd]
      change τ.snd.snd = μ₁Y
      rw [hτ_34, hγ₁.snd_eq]
  have hmY : Measurable fun p : Y × Y ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0) :=
    (((continuous_fst.dist continuous_snd).sub continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  have hmX : Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - hn) 0) :=
    (((continuous_fst.dist continuous_snd).sub continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  refine (iInf₂_le (τ.map projYY) hqY).trans ?_
  rw [eLpNorm_map_measure hmY.aestronglyMeasurable (by fun_prop)]
  have hpt : ∀ w : (Y × X) × X × Y,
      ENNReal.ofReal (max (dist w.1.1 w.2.2 - h) 0) ≤
        ENNReal.ofReal (max (dist w.1.2 w.2.1 - hn) 0) +
          f w.1.2 w.1.1 + f w.2.1 w.2.2 + ENNReal.ofReal |hn - h| := fun w ↦ by
    by_cases htop1 : f w.1.2 w.1.1 = ∞
    · simp [htop1]
    by_cases htop2 : f w.2.1 w.2.2 = ∞
    · simp [htop2]
    have htri_e : edist w.1.1 w.2.2 ≤ f w.1.2 w.1.1 + edist w.1.2 w.2.1 + f w.2.1 w.2.2 := by
      calc edist w.1.1 w.2.2 ≤ f w.2.1 w.1.1 + f w.2.1 w.2.2 := hf.edist_right_le w.2.1 w.1.1 w.2.2
        _ ≤ (edist w.2.1 w.1.2 + f w.1.2 w.1.1) + f w.2.1 w.2.2 :=
            add_le_add (hf.le_edist_add_left w.2.1 w.1.2 w.1.1) le_rfl
        _ = f w.1.2 w.1.1 + edist w.1.2 w.2.1 + f w.2.1 w.2.2 := by
            rw [edist_comm, add_comm (edist _ _)]
    have htri : dist w.1.1 w.2.2 ≤ (f w.1.2 w.1.1).toReal + dist w.1.2 w.2.1 +
        (f w.2.1 w.2.2).toReal := by
      have hfin : f w.1.2 w.1.1 + edist w.1.2 w.2.1 + f w.2.1 w.2.2 ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨htop1, edist_ne_top _ _⟩, htop2⟩
      have := ENNReal.toReal_mono hfin htri_e
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htop1, edist_ne_top _ _⟩) htop2,
        ENNReal.toReal_add htop1 (edist_ne_top _ _), ← dist_edist,
        ← dist_edist] at this
    rw [← ENNReal.ofReal_toReal htop1, ← ENNReal.ofReal_toReal htop2,
      ← ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (v7_audit_max_sub_triangle ENNReal.toReal_nonneg ENNReal.toReal_nonneg htri)
  have hmink : eLpNorm (fun w : (Y × X) × X × Y ↦ ENNReal.ofReal (max (dist w.1.1 w.2.2 -
      h) 0)) 2 τ ≤
      eLpNorm (fun w ↦ ENNReal.ofReal (max (dist w.1.2 w.2.1 - hn) 0)) 2 τ +
        eLpNorm (fun w ↦ f w.1.2 w.1.1) 2 τ +
        eLpNorm (fun w ↦ f w.2.1 w.2.2) 2 τ +
        eLpNorm (fun _ : (Y × X) × X × Y ↦ ENNReal.ofReal |hn - h|) 2 τ := by
    refine (eLpNorm_mono_eNorm (g := fun w : (Y × X) × X × Y ↦
        ENNReal.ofReal (max (dist w.1.2 w.2.1 - hn) 0) + f w.1.2 w.1.1 + f w.2.1 w.2.2 +
          ENNReal.ofReal |hn - h|)
      (hmY.comp (show Measurable projYY by fun_prop)).aestronglyMeasurable
      fun w ↦ by dsimp only [Function.comp_apply,
        projYY]; simp only [eNorm_eq_self]; exact hpt w).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_add_le (f := fun w : (Y × X) × X × Y ↦
      ENNReal.ofReal (max (dist w.1.2 w.2.1 - hn) 0))
      (g := fun w : (Y × X) × X × Y ↦ f w.1.2 w.1.1) one_le_two
  have he1 : eLpNorm (fun w : (Y × X) × X × Y ↦ ENNReal.ofReal (max (dist w.1.2 w.2.1 -
      hn) 0)) 2 τ =
      eLpNorm (fun z : X × X ↦ ENNReal.ofReal (max (dist z.1 z.2 - hn) 0)) 2 q := by
    let pXX : (Y × X) × X × Y → X × X := fun w ↦ (w.1.2, w.2.1)
    have hmap : τ.map pXX = q := by
      have h1 : pXX = (fun p : (Y × X) × X ↦ (p.1.2, p.2)) ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : (fun p : (Y × X) × X ↦ (p.1.2, p.2)) ∘
          (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) = Prod.snd := rfl
      rw [h2, ← Measure.snd, hτ₁_xx]
    rw [← hmap, eLpNorm_map_measure hmX.aestronglyMeasurable (by fun_prop)]
    rfl
  have he2 : eLpNorm (fun w : (Y × X) × X × Y ↦ f w.1.2 w.1.1) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ := by
    have hmap : τ.map (Prod.swap ∘ Prod.fst) = γ₀ := by
      rw [← Measure.map_map measurable_swap measurable_fst]
      have h1 : (Prod.fst : (Y × X) × X × Y → Y × X) = Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hτ_12,
        Measure.map_map measurable_fst (by fun_prop)]
      have h2 : Prod.fst ∘ (fun p : Y × X × X ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.map id Prod.fst := rfl
      rw [h2, hτ₁_yx]; exact map_swap_map_swap γ₀
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable (by fun_prop)]
    rfl
  have he3 : eLpNorm (fun w : (Y × X) × X × Y ↦ f w.2.1 w.2.2) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ := by
    rw [← hτ_34, Measure.snd,
      eLpNorm_map_measure hf_meas.aestronglyMeasurable measurable_snd.aemeasurable]
    rfl
  have he4 : eLpNorm (fun _ : (Y × X) × X × Y ↦ ENNReal.ofReal |hn - h|) 2 τ =
      ENNReal.ofReal |hn - h| := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero τ)]
    simp
  rw [he1, he2, he3, he4] at hmink
  simpa only [Function.comp_def, projYY] using hmink

/-- Mirror perturbed Wasserstein comparison for `d_W^{-h}` (used when `K < 0`). -/
-- tier: T2
private theorem perturbedWassersteinEDistMinus_le_of_metricCoupling {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {μ₀X μ₁X : Measure X} {μ₀Y μ₁Y : Measure Y}
    [IsProbabilityMeasure μ₀X] [IsProbabilityMeasure μ₁X]
    [IsProbabilityMeasure μ₀Y] [IsProbabilityMeasure μ₁Y]
    {γ₀ γ₁ : Measure (X × Y)}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀X μ₀Y) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁X μ₁Y)
    (h hn : ℝ) :
    perturbedWassersteinEDistMinus hn μ₀X μ₁X ≤
      perturbedWassersteinEDistMinus h μ₀Y μ₁Y +
        eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ +
        eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ +
        ENNReal.ofReal |hn - h| := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
  have : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀Y Set.univ ≠ 0); ⟨x⟩
  have hXne : Nonempty X := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : μ₀X Set.univ ≠ 0); ⟨x⟩
  have hf_meas : Measurable fun z : X × Y ↦ f z.1 z.2 := hf.continuous.measurable
  rw [perturbedWassersteinEDistMinus_eq_iInf_eLpNorm,
    perturbedWassersteinEDistMinus_eq_iInf_eLpNorm]
  simp_rw [ENNReal.iInf_add]
  refine le_iInf₂ fun q hq ↦ ?_
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hγ₁s : TauCeti.IsCoupling (γ₁.map Prod.swap) μ₁Y μ₁X :=
    TauCeti.isCoupling_map_swap_iff.mpr hγ₁
  have : IsProbabilityMeasure (γ₁.map Prod.swap) := hγ₁s.isProbabilityMeasure
  let τ₁ : Measure (X × Y × Y) := γ₀.glue q.condKernel
  have hτ₁_xy : τ₁.map (Prod.map id Prod.fst) = γ₀ := Measure.map_prodMap_id_fst_glue _ _
  have hτ₁_yy : τ₁.snd = q := Measure.snd_glue_condKernel _ _ (hγ₀.snd_eq.trans hq.fst_eq.symm)
  have hτ₁_y2 : (τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2))).snd = μ₁Y := by
    have heq : (Prod.snd : (X × Y) × Y → Y) ∘ (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
        Prod.snd ∘ Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq, ← Measure.map_map
      measurable_snd measurable_snd]
    change τ₁.snd.snd = μ₁Y
    rw [hτ₁_yy, hq.snd_eq]
  let τ : Measure ((X × Y) × Y × X) :=
    (τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2))).glue (γ₁.map Prod.swap).condKernel
  have : IsProbabilityMeasure τ := inferInstance
  have hτ_12 : τ.map (Prod.map id Prod.fst) = τ₁.map (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) :=
    Measure.map_prodMap_id_fst_glue _ _
  have hτ_34 : τ.snd = (γ₁.map Prod.swap) :=
    Measure.snd_glue_condKernel _ _ (hτ₁_y2.trans hγ₁s.fst_eq.symm)
  let projXX : (X × Y) × Y × X → X × X := fun w ↦ (w.1.1, w.2.2)
  have hqX : TauCeti.IsCoupling (τ.map projXX) μ₀X μ₁X := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      have h1 : (Prod.fst ∘ projXX) =
          ((Prod.fst : X × Y → X) ∘ (Prod.fst : (X × Y) × Y → X × Y)) ∘
            Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : ((Prod.fst : X × Y → X) ∘ Prod.fst) ∘
          (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h2, ← Measure.map_map measurable_fst (by fun_prop), hτ₁_xy, ← Measure.fst, hγ₀.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      have h1 : (Prod.snd ∘ projXX) = (Prod.snd : Y × X → X) ∘ Prod.snd := rfl
      rw [h1, ← Measure.map_map measurable_snd measurable_snd]
      change τ.snd.snd = μ₁X
      rw [hτ_34, hγ₁s.snd_eq]
  have hmX : Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 + hn) 0) :=
    (((continuous_fst.dist continuous_snd).add continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  have hmY : Measurable fun p : Y × Y ↦ ENNReal.ofReal (max (dist p.1 p.2 + h) 0) :=
    (((continuous_fst.dist continuous_snd).add continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  refine (iInf₂_le (τ.map projXX) hqX).trans ?_
  rw [eLpNorm_map_measure hmX.aestronglyMeasurable (by fun_prop)]
  have hpt : ∀ w : (X × Y) × Y × X,
      ENNReal.ofReal (max (dist w.1.1 w.2.2 + hn) 0) ≤
        ENNReal.ofReal (max (dist w.1.2 w.2.1 + h) 0) +
          f w.1.1 w.1.2 + f w.2.2 w.2.1 + ENNReal.ofReal |hn - h| := fun w ↦ by
    by_cases htop1 : f w.1.1 w.1.2 = ∞
    · simp [htop1]
    by_cases htop2 : f w.2.2 w.2.1 = ∞
    · simp [htop2]
    have htri_e : edist w.1.1 w.2.2 ≤ f w.1.1 w.1.2 + edist w.1.2 w.2.1 + f w.2.2 w.2.1 := by
      calc edist w.1.1 w.2.2 ≤ f w.1.1 w.2.1 + f w.2.2 w.2.1 := hf.edist_left_le w.1.1 w.2.2 w.2.1
        _ ≤ (f w.1.1 w.1.2 + edist w.1.2 w.2.1) + f w.2.2 w.2.1 :=
            add_le_add ((hf.le_add_edist_right w.1.1 w.2.1 w.1.2).trans_eq
              (by rw [edist_comm])) le_rfl
    have htri : dist w.1.1 w.2.2 ≤ (f w.1.1 w.1.2).toReal + dist w.1.2 w.2.1 +
        (f w.2.2 w.2.1).toReal := by
      have hfin : f w.1.1 w.1.2 + edist w.1.2 w.2.1 + f w.2.2 w.2.1 ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨htop1, edist_ne_top _ _⟩, htop2⟩
      have := ENNReal.toReal_mono hfin htri_e
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htop1, edist_ne_top _ _⟩) htop2,
        ENNReal.toReal_add htop1 (edist_ne_top _ _), ← dist_edist,
        ← dist_edist] at this
    rw [← ENNReal.ofReal_toReal htop1, ← ENNReal.ofReal_toReal htop2,
      ← ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (v7_audit_max_add_triangle ENNReal.toReal_nonneg ENNReal.toReal_nonneg htri)
  have hmink : eLpNorm (fun w : (X × Y) × Y × X ↦ ENNReal.ofReal (max (dist w.1.1 w.2.2 +
      hn) 0)) 2 τ ≤
      eLpNorm (fun w ↦ ENNReal.ofReal (max (dist w.1.2 w.2.1 + h) 0)) 2 τ +
        eLpNorm (fun w ↦ f w.1.1 w.1.2) 2 τ +
        eLpNorm (fun w ↦ f w.2.2 w.2.1) 2 τ +
        eLpNorm (fun _ : (X × Y) × Y × X ↦ ENNReal.ofReal |hn - h|) 2 τ := by
    refine (eLpNorm_mono_eNorm (g := fun w : (X × Y) × Y × X ↦
        ENNReal.ofReal (max (dist w.1.2 w.2.1 + h) 0) + f w.1.1 w.1.2 + f w.2.2 w.2.1 +
          ENNReal.ofReal |hn - h|)
      (hmX.comp (show Measurable projXX by fun_prop)).aestronglyMeasurable
      fun w ↦ by dsimp only [Function.comp_apply,
        projXX]; simp only [eNorm_eq_self]; exact hpt w).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_add_le (f := fun w : (X × Y) × Y × X ↦
      ENNReal.ofReal (max (dist w.1.2 w.2.1 + h) 0))
      (g := fun w : (X × Y) × Y × X ↦ f w.1.1 w.1.2) one_le_two
  have he1 : eLpNorm (fun w : (X × Y) × Y × X ↦ ENNReal.ofReal (max (dist w.1.2 w.2.1 + h) 0)) 2 τ =
      eLpNorm (fun z : Y × Y ↦ ENNReal.ofReal (max (dist z.1 z.2 + h) 0)) 2 q := by
    let pYY : (X × Y) × Y × X → Y × Y := fun w ↦ (w.1.2, w.2.1)
    have hmap : τ.map pYY = q := by
      have h1 : pYY = (fun p : (X × Y) × Y ↦ (p.1.2, p.2)) ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hτ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : (fun p : (X × Y) × Y ↦ (p.1.2, p.2)) ∘
          (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) = Prod.snd := rfl
      rw [h2, ← Measure.snd, hτ₁_yy]
    rw [← hmap, eLpNorm_map_measure hmY.aestronglyMeasurable (by fun_prop)]
    rfl
  have he2 : eLpNorm (fun w : (X × Y) × Y × X ↦ f w.1.1 w.1.2) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₀ := by
    have hmap : τ.map Prod.fst = γ₀ := by
      have h1 : (Prod.fst : (X × Y) × Y × X → X × Y) = Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hτ_12,
        Measure.map_map measurable_fst (by fun_prop)]
      have h2 : Prod.fst ∘ (fun p : X × Y × Y ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.map id Prod.fst := rfl
      rw [h2, hτ₁_xy]
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable measurable_fst.aemeasurable]
    rfl
  have he3 : eLpNorm (fun w : (X × Y) × Y × X ↦ f w.2.2 w.2.1) 2 τ =
      eLpNorm (fun z : X × Y ↦ f z.1 z.2) 2 γ₁ := by
    have hmap : τ.map (Prod.swap ∘ Prod.snd) = γ₁ := by
      rw [← Measure.map_map measurable_swap measurable_snd, ← Measure.snd, hτ_34]
      exact map_swap_map_swap γ₁
    rw [← hmap, eLpNorm_map_measure hf_meas.aestronglyMeasurable (by fun_prop)]
    rfl
  have he4 : eLpNorm (fun _ : (X × Y) × Y × X ↦ ENNReal.ofReal |hn - h|) 2 τ =
      ENNReal.ofReal |hn - h| := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero τ)]
    simp
  rw [he1, he2, he3, he4] at hmink
  simpa only [Function.comp_def, projXX] using hmink

/-- **Same-space `W₂` stability of `perturbedWassersteinPlus` and `perturbedWassersteinMinus`**:
`|d_W^{± h}(ν₀, ν₁) - d_W^{± h}(μ₀, μ₁)| ≤ W₂(ν₀, μ₀) + W₂(ν₁, μ₁)`. -/
-- tier: T2
private theorem perturbedWassersteinPlus_sub_le_wasserstein {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (h : ℝ) (hh : 0 ≤ h) (ν₀ ν₁ μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y) :
    |perturbedWassersteinPlus h ((ν₀ : ProbabilityMeasure Y) : Measure Y)
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) -
      perturbedWassersteinPlus h ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)| ≤
      dist ν₀ μ₀ + dist ν₁ μ₁ := by
  have hone : ∀ a₀ a₁ b₀ b₁ : TauCeti.WassersteinSpace 2 Y,
      perturbedWassersteinPlus h ((a₀ : ProbabilityMeasure Y) : Measure Y)
        ((a₁ : ProbabilityMeasure Y) : Measure Y) ≤
        perturbedWassersteinPlus h ((b₀ : ProbabilityMeasure Y) : Measure Y)
          ((b₁ : ProbabilityMeasure Y) : Measure Y) + dist a₀ b₀ + dist a₁ b₁ := by
    intro a₀ a₁ b₀ b₁
    obtain ⟨γ₀, hγ₀, he₀⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      ((b₀ : ProbabilityMeasure Y) : Measure Y) ((a₀ : ProbabilityMeasure Y) : Measure Y)
      ⟨_, TauCeti.isCoupling_prod _ _⟩
    obtain ⟨γ₁, hγ₁, he₁⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      ((b₁ : ProbabilityMeasure Y) : Measure Y) ((a₁ : ProbabilityMeasure Y) : Measure Y)
      ⟨_, TauCeti.isCoupling_prod _ _⟩
    have hle := perturbedWassersteinEDistPlus_le_of_metricCoupling
      (TauCeti.isMetricCoupling_edist (X := Y)) hγ₀ hγ₁ h h
    rw [sub_self, abs_zero, ENNReal.ofReal_zero, add_zero, he₀, he₁] at hle
    have hfin1 := perturbedWassersteinEDistPlus_ne_top hh b₀ b₁
    have hfin2 := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist b₀ a₀
    have hfin3 := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist b₁ a₁
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) hle
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2, TauCeti.wassersteinEDist_comm measurable_edist 2 _ _,
      TauCeti.wassersteinEDist_comm measurable_edist 2 ((b₁ : ProbabilityMeasure Y) : Measure Y) _]
        at hreal
    simpa only [perturbedWassersteinPlus, TauCeti.WassersteinSpace.dist_def]
      using hreal
  rw [abs_le]
  exact ⟨by linarith [hone μ₀ μ₁ ν₀ ν₁, dist_comm μ₀ ν₀, dist_comm μ₁ ν₁],
    by linarith [hone ν₀ ν₁ μ₀ μ₁]⟩

/-- Mirror `W₂` stability for `perturbedWassersteinMinus`. -/
-- tier: T2
private theorem perturbedWassersteinMinus_sub_le_wasserstein {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (h : ℝ) (hh : 0 ≤ h) (ν₀ ν₁ μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y) :
    |perturbedWassersteinMinus h ((ν₀ : ProbabilityMeasure Y) : Measure Y)
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) -
      perturbedWassersteinMinus h ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)| ≤
      dist ν₀ μ₀ + dist ν₁ μ₁ := by
  have hone : ∀ a₀ a₁ b₀ b₁ : TauCeti.WassersteinSpace 2 Y,
      perturbedWassersteinMinus h ((a₀ : ProbabilityMeasure Y) : Measure Y)
        ((a₁ : ProbabilityMeasure Y) : Measure Y) ≤
        perturbedWassersteinMinus h ((b₀ : ProbabilityMeasure Y) : Measure Y)
          ((b₁ : ProbabilityMeasure Y) : Measure Y) + dist a₀ b₀ + dist a₁ b₁ := by
    intro a₀ a₁ b₀ b₁
    obtain ⟨γ₀, hγ₀, he₀⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      ((a₀ : ProbabilityMeasure Y) : Measure Y) ((b₀ : ProbabilityMeasure Y) : Measure Y)
      ⟨_, TauCeti.isCoupling_prod _ _⟩
    obtain ⟨γ₁, hγ₁, he₁⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      ((a₁ : ProbabilityMeasure Y) : Measure Y) ((b₁ : ProbabilityMeasure Y) : Measure Y)
      ⟨_, TauCeti.isCoupling_prod _ _⟩
    have hle := perturbedWassersteinEDistMinus_le_of_metricCoupling
      (TauCeti.isMetricCoupling_edist (X := Y)) hγ₀ hγ₁ h h
    rw [sub_self, abs_zero, ENNReal.ofReal_zero, add_zero, he₀, he₁] at hle
    have hfin1 := perturbedWassersteinEDistMinus_ne_top hh b₀ b₁
    have hfin2 := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist a₀ b₀
    have hfin3 := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist a₁ b₁
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) hle
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2] at hreal
    simpa only [perturbedWassersteinMinus, TauCeti.WassersteinSpace.dist_def]
      using hreal
  rw [abs_le]
  exact ⟨by linarith [hone μ₀ μ₁ ν₀ ν₁, dist_comm μ₀ ν₀, dist_comm μ₁ ν₁],
    by linarith [hone ν₀ ν₁ μ₀ μ₁]⟩

/-- **Truncated-density approximation on a compact space**:
given `μ ≪ m` on compact `Y`, the clamped normalized densities `μ_k = Z_k⁻¹ min(ρ, k) m` satisfy:
bounded density, `μ_k → μ` in `W₂`, `ρ_k → ρ` in `L¹(m)`, and (if `Ent(μ | m) ≠ ⊤`)
`Ent(μ_k | m) → Ent(μ | m)`. -/
-- tier: T2
private theorem exists_boundedDensity_approx {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] (μ : TauCeti.WassersteinSpace 2 Y)
    (hac : ((μ : ProbabilityMeasure Y) : Measure Y) ≪ m) :
    ∃ (μs : ℕ → TauCeti.WassersteinSpace 2 Y) (C : ℕ → ℝ),
      (∀ k, 0 < C k) ∧
      (∀ k, ((μs k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal (C k) • m) ∧
      Tendsto μs atTop (𝓝 μ) ∧
      Tendsto (fun k ↦ ∫ y, |(((μs k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal -
        (((μ : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal| ∂m) atTop (𝓝 0) ∧
      (TauCeti.boltzmannEntropy m ((μ : ProbabilityMeasure Y) : Measure Y) ≠ ⊤ →
        Tendsto (fun k ↦ TauCeti.boltzmannEntropy m ((μs k : ProbabilityMeasure Y) : Measure Y))
          atTop (𝓝 (TauCeti.boltzmannEntropy m ((μ : ProbabilityMeasure Y) : Measure Y)))) := by
  set ν := ((μ : ProbabilityMeasure Y) : Measure Y)
  set ρ : Y → ℝ := fun y ↦ (ν.rnDeriv m y).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ m :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν m).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)).ne
  have hρ_sum : ∫ y, ρ y ∂m = 1 := by
    rw [integral_toReal (Measure.measurable_rnDeriv ν m).aemeasurable (ν.rnDeriv_lt_top m)]
    have h1 : ∫⁻ y, ν.rnDeriv m y ∂m = ν Set.univ := by
      conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν m hac]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, measure_univ, ENNReal.toReal_one]
  let ρk : ℕ → Y → ℝ := fun k y ↦ min (ρ y) ((k : ℝ) + 1)
  have hρk_meas : ∀ k, Measurable (ρk k) := fun k ↦ hρ_meas.min measurable_const
  have hρk_nn : ∀ k y, 0 ≤ ρk k y := fun k y ↦ le_min (hρ_nn y) (by positivity)
  have hρk_le_ρ : ∀ k y, ρk k y ≤ ρ y := fun k y ↦ min_le_left _ _
  have hρk_le_k : ∀ k y, ρk k y ≤ (k : ℝ) + 1 := fun k y ↦ min_le_right _ _
  have hρk_int : ∀ k, Integrable (ρk k) m := fun k ↦
    Integrable.mono' hρ_int (hρk_meas k).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hρk_nn k y)]; exact hρk_le_ρ k y)
  have hρk_pt : ∀ y, Tendsto (fun k : ℕ ↦ ρk k y) atTop (𝓝 (ρ y)) := fun y ↦ by
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (ρ y)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have : ρ y ≤ (k : ℝ) + 1 := by
      have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
    exact (min_eq_left this).symm
  let Z : ℕ → ℝ := fun k ↦ ∫ y, ρk k y ∂m
  have hZ_lim : Tendsto Z atTop (𝓝 1) := by
    rw [← hρ_sum]
    exact tendsto_integral_of_dominated_convergence ρ (fun k ↦ (hρk_meas k).aestronglyMeasurable)
      hρ_int (fun k ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρk_nn k y)]; exact hρk_le_ρ k y)
      (.of_forall hρk_pt)
  have hZ_le1 : ∀ k, Z k ≤ 1 := fun k ↦ by
    rw [← hρ_sum]; exact integral_mono (hρk_int k) hρ_int (hρk_le_ρ k)
  obtain ⟨K₀, hK₀⟩ := (Filter.eventually_atTop.mp (hZ_lim.eventually (Ioi_mem_nhds (by norm_num :
    (1 / 2 : ℝ) < 1))))
  let shift : ℕ → ℕ := fun k ↦ k + K₀
  have hZs_pos : ∀ k, 0 < Z (shift k) := fun k ↦ by
    have := hK₀ (shift k) (Nat.le_add_left K₀ k); linarith
  have hZs_le1 : ∀ k, Z (shift k) ≤ 1 := fun k ↦ hZ_le1 (shift k)
  have hZs_lim : Tendsto (fun k ↦ Z (shift k)) atTop (𝓝 1) :=
    hZ_lim.comp (tendsto_add_atTop_nat K₀)
  let σ : ℕ → Y → ℝ := fun k y ↦ (Z (shift k))⁻¹ * ρk (shift k) y
  have hσ_meas : ∀ k, Measurable (σ k) := fun k ↦ (hρk_meas (shift k)).const_mul _
  have hσ_nn : ∀ k y, 0 ≤ σ k y := fun k y ↦
    mul_nonneg (inv_nonneg.mpr (hZs_pos k).le) (hρk_nn (shift k) y)
  have hσ_int : ∀ k, Integrable (σ k) m := fun k ↦ (hρk_int (shift k)).const_mul _
  have hσ_sum : ∀ k, ∫ y, σ k y ∂m = 1 := fun k ↦ by
    rw [integral_const_mul, inv_mul_cancel₀ (hZs_pos k).ne']
  let νs : ℕ → Measure Y := fun k ↦ m.withDensity fun y ↦ ENNReal.ofReal (σ k y)
  have hνs_prob : ∀ k, IsProbabilityMeasure (νs k) := fun k ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hσ_int k) (.of_forall (hσ_nn k)),
      hσ_sum k, ENNReal.ofReal_one]⟩
  let : ∀ k, IsProbabilityMeasure (νs k) := hνs_prob
  let C : ℕ → ℝ := fun k ↦ (Z (shift k))⁻¹ * ((shift k : ℝ) + 1)
  have hC_pos : ∀ k, 0 < C k := fun k ↦ by positivity [hZs_pos k]
  have hνs_le : ∀ k, νs k ≤ ENNReal.ofReal (C k) • m := fun k ↦ Measure.le_iff.mpr fun s hs ↦ by
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul]
    calc ∫⁻ y in s, ENNReal.ofReal (σ k y) ∂m
        ≤ ∫⁻ _y in s, ENNReal.ofReal (C k) ∂m :=
          setLIntegral_mono' hs fun y _ ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hρk_le_k (shift k) y) (inv_nonneg.mpr (hZs_pos k).le))
      _ = ENNReal.ofReal (C k) * m s := setLIntegral_const _ _
  have : Nonempty Y := let ⟨y, _⟩ := nonempty_of_measure_ne_zero (by simp : m Set.univ ≠ 0); ⟨y⟩
  have hfin2 : ∀ k, TauCeti.HasFiniteMoment 2 (νs k) := fun k ↦
    TauCeti.hasFiniteMoment_of_boundedSpace (νs k)
  let μs : ℕ → TauCeti.WassersteinSpace 2 Y :=
    fun k ↦ TauCeti.WassersteinSpace.mk (νs k).toProbabilityMeasure (hfin2 k)
  have hμs_coe : ∀ k, ((μs k : ProbabilityMeasure Y) : Measure Y) = νs k :=
    fun k ↦ wassersteinSpace_coe_mk _ _
  have hrn_ae : ∀ k, ∀ᵐ y ∂m, ((νs k).rnDeriv m y).toReal = σ k y := fun k ↦ by
    filter_upwards [Measure.rnDeriv_withDensity m (hσ_meas k).ennreal_ofReal] with y hy
    rw [hy, ENNReal.toReal_ofReal (hσ_nn k y)]
  -- `L¹(m)` convergence `∫ |σ k - ρ| dm → 0`.
  have hl1 : Tendsto (fun k ↦ ∫ y, |σ k y - ρ y| ∂m) atTop (𝓝 0) := by
    have hpt : ∀ y, Tendsto (fun k ↦ |σ k y - ρ y|) atTop (𝓝 0) := fun y ↦ by
      have h1 : Tendsto (fun k ↦ σ k y) atTop (𝓝 (1⁻¹ * ρ y)) :=
        (hZs_lim.inv₀ one_ne_zero).mul ((hρk_pt y).comp (tendsto_add_atTop_nat K₀))
      rw [inv_one, one_mul] at h1
      simpa using (h1.sub_const (ρ y)).abs
    rw [show (0 : ℝ) = ∫ _y : Y, (0 : ℝ) ∂m by simp]
    refine tendsto_integral_of_dominated_convergence (F := fun k y ↦ |σ k y - ρ y|) (fun y ↦ 3 *
      ρ y)
      (fun k ↦ (continuous_abs.measurable.comp ((hσ_meas k).sub hρ_meas)).aestronglyMeasurable)
        (hρ_int.const_mul 3)
      (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall hpt)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have hZhalf : 1 / 2 < Z (shift k) := hK₀ (shift k) (Nat.le_add_left K₀ k)
    have hZinv : (Z (shift k))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hZs_pos k) two_pos]; linarith
    have hσ_le : σ k y ≤ 2 * ρ y :=
      (mul_le_mul_of_nonneg_left (hρk_le_ρ (shift k) y) (inv_nonneg.mpr (hZs_pos k).le)).trans
        (mul_le_mul_of_nonneg_right hZinv (hρ_nn y))
    have := abs_sub (σ k y) (ρ y)
    rw [abs_of_nonneg (hσ_nn k y), abs_of_nonneg (hρ_nn y)] at this
    linarith
  have hl1_rn : Tendsto (fun k ↦ ∫ y,
      |(((μs k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal -
      (ν.rnDeriv m y).toReal| ∂m) atTop (𝓝 0) := by
    refine hl1.congr fun k ↦ integral_congr_ae ?_
    filter_upwards [hrn_ae k] with y hy
    rw [hμs_coe k, hy]
  -- `W₂` convergence `μs k → μ` via diagonal + product residual coupling.
  have hW2 : Tendsto μs atTop (𝓝 μ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set D : ℝ := Metric.diam (Set.univ : Set Y)
    have hD0 : 0 ≤ D := Metric.diam_nonneg
    -- Build explicit coupling of `(νs k, ν)` keeping `ρk(shift k) • m` on the diagonal!
    have hdist_le : ∀ k, dist (μs k) μ ≤ D * Real.sqrt (1 - Z (shift k)) := by
      intro k
      let ρ_sh : Measure Y := m.withDensity fun y ↦ ENNReal.ofReal (ρk (shift k) y)
      let res₁ : Measure Y := m.withDensity fun y ↦ ENNReal.ofReal (σ k y - ρk (shift k) y)
      let res₂ : Measure Y := m.withDensity fun y ↦ ENNReal.ofReal (ρ y - ρk (shift k) y)
      have hres₁_nn : ∀ y, 0 ≤ σ k y - ρk (shift k) y := fun y ↦ by
        have h1 : 1 ≤ (Z (shift k))⁻¹ := one_le_inv₀ (hZs_pos k) |>.mpr (hZs_le1 k)
        dsimp [σ]; nlinarith [hρk_nn (shift k) y]
      have hres₂_nn : ∀ y, 0 ≤ ρ y - ρk (shift k) y := fun y ↦ sub_nonneg.mpr (hρk_le_ρ (shift k) y)
      have hres₁_univ : res₁ Set.univ = ENNReal.ofReal (1 - Z (shift k)) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ σ k y - ρk (shift k) y)
            ((hσ_int k).sub (hρk_int (shift k))) (.of_forall hres₁_nn),
          integral_sub (hσ_int k) (hρk_int (shift k)), hσ_sum k]
      have hres₂_univ : res₂ Set.univ = ENNReal.ofReal (1 - Z (shift k)) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ ρ y - ρk (shift k) y)
            (hρ_int.sub (hρk_int (shift k))) (.of_forall hres₂_nn),
          integral_sub hρ_int (hρk_int (shift k)), hρ_sum]
      have hνs_add : νs k = ρ_sh + res₁ := by
        ext s hs
        rw [add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
          withDensity_apply _ hs, ← lintegral_add_left (hρk_meas (shift k)).ennreal_ofReal]
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        rw [← ENNReal.ofReal_add (hρk_nn (shift k) y) (hres₁_nn y), add_sub_cancel]
      have hν_add : ν = ρ_sh + res₂ := by
        ext s hs
        rw [add_apply, withDensity_apply _ hs, withDensity_apply _ hs]
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν m hac]
        rw [withDensity_apply _ hs, ← lintegral_add_left (hρk_meas (shift k)).ennreal_ofReal]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ν.rnDeriv_lt_top m)] with y hfin
        rw [← ENNReal.ofReal_add (hρk_nn (shift k) y) (hres₂_nn y), add_sub_cancel,
          ENNReal.ofReal_toReal hfin.ne]
      by_cases hZ1 : Z (shift k) = 1
      · have hr10 : res₁ = 0 := by
          rw [← Measure.measure_univ_eq_zero, hres₁_univ, hZ1, sub_self, ENNReal.ofReal_zero]
        have hr20 : res₂ = 0 := by
          rw [← Measure.measure_univ_eq_zero, hres₂_univ, hZ1, sub_self, ENNReal.ofReal_zero]
        have heq_m : νs k = ν := by rw [hνs_add, hν_add, hr10, hr20]
        have heq_μ : μs k = μ :=
          TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective
            (by rw [hμs_coe k]; exact heq_m))
        rw [heq_μ, dist_self]; positivity
      · have h1mZ : 0 < 1 - Z (shift k) := sub_pos.mpr ((hZs_le1 k).lt_of_ne hZ1)
        let q : Measure (Y × Y) :=
          ρ_sh.map (fun y ↦ (y, y)) + (ENNReal.ofReal (1 - Z (shift k)))⁻¹ • (res₁.prod res₂)
        have : IsFiniteMeasure res₁ := ⟨by rw [hres₁_univ]; exact ENNReal.ofReal_lt_top⟩
        have : IsFiniteMeasure res₂ := ⟨by rw [hres₂_univ]; exact ENNReal.ofReal_lt_top⟩
        have hq_coup : TauCeti.IsCoupling q (νs k) ν := by
          have hinv_mul : (ENNReal.ofReal (1 - Z (shift k)))⁻¹ * ENNReal.ofReal (1 - Z (shift k)) =
              1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1mZ).ne' ENNReal.ofReal_ne_top
          constructor
          · rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_smul,
              Measure.map_map measurable_fst (show Measurable (fun y : Y ↦ (y,
                y)) from measurable_id.prodMk measurable_id),
              show (Prod.fst ∘ fun y : Y ↦ (y, y)) = id from rfl, Measure.map_id,
              Measure.map_fst_prod, hres₂_univ, smul_smul, hinv_mul, one_smul, hνs_add]
            exact measurable_fst.aemeasurable
          · rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul,
              Measure.map_map measurable_snd (show Measurable (fun y : Y ↦ (y,
                y)) from measurable_id.prodMk measurable_id),
              show (Prod.snd ∘ fun y : Y ↦ (y, y)) = id from rfl, Measure.map_id,
              Measure.map_snd_prod, hres₁_univ, smul_smul, hinv_mul, one_smul, hν_add]
            exact measurable_snd.aemeasurable
        have hWe := TauCeti.wassersteinEDist_le hq_coup 2
        rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable] at hWe
        simp only [ENNReal.toReal_ofNat] at hWe
        have hlin_q : ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q ≤
            ENNReal.ofReal (D ^ 2 * (1 - Z (shift k))) := by
          rw [lintegral_add_measure, lintegral_smul_measure,
            lintegral_map (measurable_edist.pow_const _) (by fun_prop)]
          simp only [edist_self, ENNReal.zero_rpow_of_pos two_pos, lintegral_zero, zero_add]
          have hle_D : ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(res₁.prod res₂) ≤
              ENNReal.ofReal (D ^ 2) * (res₁.prod res₂) Set.univ := by
            calc ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(res₁.prod res₂)
                ≤ ∫⁻ _p, ENNReal.ofReal (D ^ 2) ∂(res₁.prod res₂) := by
                  refine lintegral_mono fun p ↦ ?_
                  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two,
                    Real.rpow_two]
                  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg
                    (Metric.dist_le_diam_of_mem (isCompact_univ (X := Y)).isBounded
                      (mem_univ _) (mem_univ _)) 2)
              _ = ENNReal.ofReal (D ^ 2) * (res₁.prod res₂) Set.univ := lintegral_const _
          rw [← Set.univ_prod_univ, Measure.prod_prod, hres₁_univ, hres₂_univ] at hle_D
          calc (ENNReal.ofReal (1 - Z (shift k)))⁻¹ *
                ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(res₁.prod res₂)
              ≤ (ENNReal.ofReal (1 - Z (shift k)))⁻¹ *
                  (ENNReal.ofReal (D ^ 2) * (ENNReal.ofReal (1 - Z (shift k)) *
                    ENNReal.ofReal (1 - Z (shift k)))) := mul_le_mul' le_rfl hle_D
            _ = ENNReal.ofReal (D ^ 2) *
                  ((ENNReal.ofReal (1 - Z (shift k)))⁻¹ * ENNReal.ofReal (1 - Z (shift k))) *
                  ENNReal.ofReal (1 - Z (shift k)) := by ring
            _ = ENNReal.ofReal (D ^ 2 * (1 - Z (shift k))) := by
                rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1mZ).ne' ENNReal.ofReal_ne_top,
                  mul_one, ← ENNReal.ofReal_mul (sq_nonneg D)]
        have hWle : TauCeti.wassersteinEDist 2 (νs k) ν ≤
            ENNReal.ofReal (D * Real.sqrt (1 - Z (shift k))) := by
          refine hWe.trans ?_
          calc (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q) ^ (1 / 2 : ℝ)
              ≤ ENNReal.ofReal (D ^ 2 * (1 - Z (shift k))) ^ (1 / 2 : ℝ) :=
                ENNReal.rpow_le_rpow hlin_q (by positivity)
            _ = ENNReal.ofReal (D * Real.sqrt (1 - Z (shift k))) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD0]
        rw [TauCeti.WassersteinSpace.dist_def, hμs_coe k]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWle
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hlim_rhs : Tendsto (fun k ↦ D * Real.sqrt (1 - Z (shift k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 1 - Z (shift k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hZs_lim
      simpa using (h1.sqrt).const_mul D
    filter_upwards [hlim_rhs.eventually (Iio_mem_nhds hε)] with k hk
    exact (hdist_le k).trans_lt hk
  -- Boltzmann entropy convergence when `Ent(ν | m) ≠ ⊤`.
  have hEnt_lim : TauCeti.boltzmannEntropy m ν ≠ ⊤ →
      Tendsto (fun k ↦ TauCeti.boltzmannEntropy m ((μs k : ProbabilityMeasure Y) : Measure Y))
        atTop (𝓝 (TauCeti.boltzmannEntropy m ν)) := by
    intro hE_ne_top
    have hmul_int : Integrable (fun y ↦ ρ y * Real.log (ρ y)) m :=
      (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot (m := m) (μ := ν)
        hac).mpr ⟨hE_ne_top, TauCeti.boltzmannEntropy_ne_bot⟩
    have hEnt_ν : TauCeti.boltzmannEntropy m ν = ((∫ y, ρ y * Real.log (ρ y) ∂m : ℝ) : EReal) := by
      rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
        TauCeti.potentialEnergy_of_integrable hmul_int]
    have hEnt_k : ∀ k, TauCeti.boltzmannEntropy m ((μs k : ProbabilityMeasure Y) : Measure Y) =
        ((∫ y, σ k y * Real.log (σ k y) ∂m : ℝ) : EReal) := fun k ↦ by
      rw [hμs_coe k]
      have hσ_mul_int : Integrable (fun y ↦ σ k y * Real.log (σ k y)) m := by
        have hcont : Continuous fun r : ℝ ↦ r * Real.log r := Real.continuous_mul_log
        obtain ⟨M_k, hM_k⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C k)).exists_bound_of_continuousOn
          hcont.continuousOn
        refine Integrable.of_bound ((hσ_meas k).mul (hσ_meas k).log).aestronglyMeasurable M_k
          (.of_forall fun y ↦ hM_k (σ k y) ⟨hσ_nn k y, mul_le_mul_of_nonneg_left
            (hρk_le_k (shift k) y) (inv_nonneg.mpr (hZs_pos k).le)⟩)
      have hac_k : νs k ≪ m := withDensity_absolutelyContinuous _ _
      rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_k,
        TauCeti.potentialEnergy_of_integrable (hσ_mul_int.congr ?_)]
      · congr 1
        refine integral_congr_ae ?_
        filter_upwards [hrn_ae k] with y hy; rw [hy]
      · filter_upwards [hrn_ae k] with y hy; rw [hy]
    simp_rw [hEnt_k, hEnt_ν]
    refine EReal.tendsto_coe.mpr ?_
    have hsplit_k : ∀ k, ∫ y, σ k y * Real.log (σ k y) ∂m =
        -Real.log (Z (shift k)) + (Z (shift k))⁻¹ * ∫ y, ρk (shift k) y *
          Real.log (ρk (shift k) y) ∂m := by
      intro k
      have h1 : ∀ y, σ k y * Real.log (σ k y) =
          -(Real.log (Z (shift k))) * σ k y +
            (Z (shift k))⁻¹ * (ρk (shift k) y * Real.log (ρk (shift k) y)) := fun y ↦ by
        rcases (hρk_nn (shift k) y).eq_or_lt with h0 | hpos
        · simp [σ, ← h0]
        · dsimp only [σ]
          rw [Real.log_mul (inv_ne_zero (hZs_pos k).ne') hpos.ne', Real.log_inv]
          ring
      have hρk_log_int : Integrable (fun y ↦ ρk (shift k) y * Real.log (ρk (shift k) y)) m := by
        obtain ⟨M_k, hM_k⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (shift k : ℝ) +
          1)).exists_bound_of_continuousOn
          Real.continuous_mul_log.continuousOn
        refine Integrable.of_bound
          ((hρk_meas (shift k)).mul (hρk_meas (shift k)).log).aestronglyMeasurable M_k
          (.of_forall fun y ↦ hM_k _ ⟨hρk_nn (shift k) y, hρk_le_k (shift k) y⟩)
      simp_rw [h1]
      rw [integral_add ((hσ_int k).const_mul _) (hρk_log_int.const_mul _),
        integral_const_mul, hσ_sum k, mul_one, integral_const_mul]
    simp_rw [hsplit_k]
    have hlog_int_lim : Tendsto (fun k ↦ ∫ y, ρk (shift k) y * Real.log (ρk (shift k) y) ∂m) atTop
        (𝓝 (∫ y, ρ y * Real.log (ρ y) ∂m)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y ↦ |ρ y * Real.log (ρ y)| + Real.exp (-1))
        (fun k ↦ ((hρk_meas (shift k)).mul (hρk_meas (shift k)).log).aestronglyMeasurable)
        (hmul_int.abs.add (integrable_const _)) (fun k ↦ .of_forall fun y ↦ ?_)
        (.of_forall fun y ↦ (Real.continuous_mul_log.tendsto (ρ y)).comp
          ((hρk_pt y).comp (tendsto_add_atTop_nat K₀)))
      rw [Real.norm_eq_abs]
      have hge : -(Real.exp (-1)) ≤ ρk (shift k) y * Real.log (ρk (shift k) y) := by
        rcases (hρk_nn (shift k) y).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]; linarith [Real.exp_pos (-1)]
        · have hle1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hpos)
          rw [Real.log_div (Real.exp_pos (-1)).ne' hpos.ne', Real.log_exp] at hle1
          have hmul := mul_le_mul_of_nonneg_left hle1 hpos.le
          have hdiv : ρk (shift k) y * (Real.exp (-1) / ρk (shift k) y - 1) =
              Real.exp (-1) - ρk (shift k) y := by field_simp [hpos.ne']
          linarith
      have hle : ρk (shift k) y * Real.log (ρk (shift k) y) ≤ |ρ y * Real.log (ρ y)| := by
        rcases le_or_gt (ρ y) 1 with hρ1 | hρ1
        · have heq : ρk (shift k) y = ρ y :=
            min_eq_left (hρ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) (shift k)]))
          rw [heq]; exact le_abs_self _
        · have h1le : 1 ≤ ρk (shift k) y :=
            le_min hρ1.le (by linarith [Nat.cast_nonneg (α := ℝ) (shift k)])
          have hlog_le : Real.log (ρk (shift k) y) ≤ Real.log (ρ y) :=
            Real.log_le_log (by linarith) (hρk_le_ρ (shift k) y)
          have hprod : ρk (shift k) y * Real.log (ρk (shift k) y) ≤ ρ y * Real.log (ρ y) :=
            mul_le_mul (hρk_le_ρ (shift k) y) hlog_le (Real.log_nonneg h1le) (hρ_nn y)
          exact hprod.trans (le_abs_self _)
      rw [abs_le]
      exact ⟨by linarith [abs_nonneg (ρ y * Real.log (ρ y))], by linarith [Real.exp_pos (-1)]⟩
    have htot := ((hZs_lim.log one_ne_zero).neg).add ((hZs_lim.inv₀ one_ne_zero).mul hlog_int_lim)
    simpa [Real.log_one] using htot
  exact ⟨μs, C, hC_pos, fun k ↦ by rw [hμs_coe k]; exact hνs_le k, hW2, hl1_rn, hEnt_lim⟩

/-- **Fixed-reference Rényi upper semicontinuity** on a compact metric probability space
(replicated from `BoundaryAlexandrov/BoundaryCDAndRCD.lean:481` for self-containment in this leaf
module). -/
-- tier: T2
private theorem limsup_lintegral_rnDeriv_rpow_le_of_tendsto_compact {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {m : Measure Y} [IsProbabilityMeasure m] {νs : ℕ → ProbabilityMeasure Y}
    {ν : ProbabilityMeasure Y} (hlim : Tendsto νs atTop (𝓝 ν))
    {N' : ℝ} (hN' : 1 < N') :
    limsup (fun n ↦ ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ (1 - N'⁻¹) ∂m) atTop ≤
      ∫⁻ y, (ν : Measure Y).rnDeriv m y ^ (1 - N'⁻¹) ∂m := by
  set q : ℝ := N'⁻¹
  set p : ℝ := 1 - q
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hq_pos : 0 < q := inv_pos.mpr hN'0
  have hp_pos : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have hpq : p + q = 1 := sub_add_cancel 1 q
  have hyoung_cont : ∀ (w : Y → ℝ) {a : ℝ}, Continuous w → 0 < a → (∀ y, a ≤ w y) →
      limsup (fun n ↦ ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m) atTop ≤
        ENNReal.ofReal (p * ∫ y, w y ∂(ν : Measure Y) + q * ∫ y, w y ^ (-p / q) ∂m) := by
    intro w a hw_cont ha_pos hw_ge
    have hw_pos : ∀ y, 0 < w y := fun y ↦ lt_of_lt_of_le ha_pos (hw_ge y)
    let g_pow : Y → ℝ := fun y ↦ w y ^ (-p / q)
    have hg_cont : Continuous g_pow :=
      Continuous.rpow_const hw_cont fun y ↦ Or.inl (hw_pos y).ne'
    let wb : BoundedContinuousFunction Y ℝ := BoundedContinuousFunction.mkOfCompact ⟨w, hw_cont⟩
    have hpt_n : ∀ n : ℕ,
        ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m ≤
          ENNReal.ofReal (p * ∫ y, wb y ∂(νs n : Measure Y) + q * ∫ y, g_pow y ∂m) := by
      intro n
      have hae : ∀ᵐ y ∂m, (νs n : Measure Y).rnDeriv m y ^ p ≤
          ENNReal.ofReal (p * w y) * (νs n : Measure Y).rnDeriv m y +
            ENNReal.ofReal (q * g_pow y) := by
        refine ((νs n : Measure Y).rnDeriv_lt_top m).mono fun y hrn_lt ↦ ?_
        set r := ((νs n : Measure Y).rnDeriv m y).toReal
        have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
        have hr_eq : (νs n : Measure Y).rnDeriv m y = ENNReal.ofReal r :=
          (ENNReal.ofReal_toReal hrn_lt.ne).symm
        have hwy := hw_pos y
        have hy := Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
          (mul_nonneg hr_nn hwy.le) (Real.rpow_nonneg hwy.le (-p / q)) hpq
        have hlhs : (r * w y) ^ p * (w y ^ (-p / q)) ^ q = r ^ p := by
          rw [Real.mul_rpow hr_nn hwy.le, ← Real.rpow_mul hwy.le,
            div_mul_cancel₀ _ hq_pos.ne', mul_assoc, ← Real.rpow_add hwy,
            add_neg_cancel, Real.rpow_zero, mul_one]
        rw [hlhs] at hy
        rw [hr_eq, ENNReal.ofReal_rpow_of_nonneg hr_nn hp_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le hwy.le),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hp_pos.le hwy.le) hr_nn)
            (mul_nonneg hq_pos.le (Real.rpow_nonneg hwy.le _))]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hint_w_σ : Integrable w (νs n : Measure Y) :=
        hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_g_m : Integrable g_pow m :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle_wd : ∫⁻ y, ENNReal.ofReal (p * w y) * (νs n : Measure Y).rnDeriv m y ∂m ≤
          ∫⁻ y, ENNReal.ofReal (p * w y) ∂(νs n : Measure Y) := by
        have h1 : ∫⁻ y, ENNReal.ofReal (p * w y) * (νs n : Measure Y).rnDeriv m y ∂m =
            ∫⁻ y, ENNReal.ofReal (p * w y) ∂(m.withDensity ((νs n : Measure Y).rnDeriv m)) := by
          rw [lintegral_withDensity_eq_lintegral_mul₀
            (Measure.measurable_rnDeriv _ _).aemeasurable
            (hw_cont.const_mul p).measurable.ennreal_ofReal.aemeasurable]
          exact lintegral_congr fun _ ↦ mul_comm _ _
        rw [h1]
        exact lintegral_mono' (Measure.withDensity_rnDeriv_le (νs n : Measure Y) m) le_rfl
      calc ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m
          ≤ ∫⁻ y, (ENNReal.ofReal (p * w y) * (νs n : Measure Y).rnDeriv m y +
              ENNReal.ofReal (q * g_pow y)) ∂m := lintegral_mono_ae hae
        _ = (∫⁻ y, ENNReal.ofReal (p * w y) * (νs n : Measure Y).rnDeriv m y ∂m) +
              ∫⁻ y, ENNReal.ofReal (q * g_pow y) ∂m :=
            lintegral_add_left
              ((hw_cont.const_mul p).measurable.ennreal_ofReal.mul
                (Measure.measurable_rnDeriv _ _)) _
        _ ≤ (∫⁻ y, ENNReal.ofReal (p * w y) ∂(νs n : Measure Y)) +
              ∫⁻ y, ENNReal.ofReal (q * g_pow y) ∂m := add_le_add hle_wd le_rfl
        _ = ENNReal.ofReal (∫ y, p * w y ∂(νs n : Measure Y)) +
              ENNReal.ofReal (∫ y, q * g_pow y ∂m) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_w_σ.const_mul p)
                (.of_forall fun y ↦ mul_nonneg hp_pos.le (hw_pos y).le),
              ← ofReal_integral_eq_lintegral_ofReal (hint_g_m.const_mul q)
                (.of_forall fun y ↦ mul_nonneg hq_pos.le (Real.rpow_nonneg (hw_pos y).le _))]
        _ = ENNReal.ofReal (p * ∫ y, wb y ∂(νs n : Measure Y) + q * ∫ y, g_pow y ∂m) := by
            have hi1 : 0 ≤ ∫ y, p * w y ∂(νs n : Measure Y) :=
              integral_nonneg fun y ↦ mul_nonneg hp_pos.le (hw_pos y).le
            have hi2 : 0 ≤ ∫ y, q * g_pow y ∂m :=
              integral_nonneg fun y ↦ mul_nonneg hq_pos.le (Real.rpow_nonneg (hw_pos y).le _)
            rw [← ENNReal.ofReal_add hi1 hi2, integral_const_mul, integral_const_mul]; rfl
    have hlim_int : Tendsto (fun n ↦ ∫ y, wb y ∂(νs n : Measure Y)) atTop
        (𝓝 (∫ y, wb y ∂(ν : Measure Y))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) wb
    have hlim_rhs : Tendsto
        (fun n ↦ ENNReal.ofReal (p * ∫ y, wb y ∂(νs n : Measure Y) + q * ∫ y, g_pow y ∂m))
        atTop (𝓝 (ENNReal.ofReal (p * ∫ y, w y ∂(ν : Measure Y) + q * ∫ y, g_pow y ∂m))) :=
      ENNReal.tendsto_ofReal ((hlim_int.const_mul p).add_const _)
    exact (limsup_le_limsup (.of_forall hpt_n)).trans hlim_rhs.limsup_eq.le
  obtain ⟨S_ac, hS_ac_meas, hS_νs0, hS_mc0⟩ := (ν : Measure Y).mutuallySingular_singularPart m
  set S_sing : Set Y := S_acᶜ
  have hS_sing_meas : MeasurableSet S_sing := hS_ac_meas.compl
  have hS_m0 : m S_sing = 0 := hS_mc0
  have hS_νsc0 : (ν : Measure Y).singularPart m S_singᶜ = 0 := by simpa [S_sing] using hS_νs0
  set ρ : Y → ℝ := fun y ↦ ((ν : Measure Y).rnDeriv m y).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ m :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top (ν : Measure Y) univ)).ne
  have hyoung_clamped : ∀ {ε M : ℝ}, 0 < ε → ε ≤ M →
      let ρ_cl := fun y ↦ min (max (ρ y) ε) M
      limsup (fun n ↦ ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m) atTop ≤
        ENNReal.ofReal (p * (M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
          ∫ y, ρ_cl y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_cl y ^ p ∂m) := by
    intro ε M hε hεM ρ_cl
    classical
    set a : ℝ := M ^ (-q)
    set b : ℝ := ε ^ (-q)
    have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hM_pos _
    have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hε hεM (neg_nonpos.mpr hq_pos.le)
    let w_star : Y → ℝ := fun y ↦ if y ∈ S_sing then M ^ (-q) else ρ_cl y ^ (-q)
    have hw_star_meas : Measurable w_star :=
      Measurable.ite hS_sing_meas measurable_const
        (((hρ_meas.max measurable_const).min measurable_const).pow_const (-q))
    have hw_star_mem : ∀ y, w_star y ∈ Icc a b := fun y ↦ by
      dsimp only [w_star]
      split_ifs
      · exact ⟨le_rfl, hab⟩
      · have h1 : ε ≤ ρ_cl y := le_min (le_max_right _ _) hεM
        have h2 : ρ_cl y ≤ M := min_le_right _ _
        exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hε h1) h2 (neg_nonpos.mpr hq_pos.le),
          Real.rpow_le_rpow_of_nonpos hε h1 (neg_nonpos.mpr hq_pos.le)⟩
    let μ_tot : Measure Y := m + (ν : Measure Y)
    have : IsFiniteMeasure μ_tot := inferInstance
    have hw_star_int : Integrable w_star μ_tot :=
      Integrable.mono' (integrable_const b) hw_star_meas.aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha_pos (hw_star_mem y).1)]
          exact (hw_star_mem y).2)
    have hcd_pow : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ (-p / q)) (Icc a b) := fun x hx ↦
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le ha_pos hx.1).ne').contDiffWithinAt
    obtain ⟨K_lip, hK_lip⟩ := hcd_pow.exists_lipschitzOnWith one_ne_zero (convex_Icc a b)
      isCompact_Icc
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let η : ℝ := (δ : ℝ) / (2 * ((K_lip : ℝ) + 1))
    have hη_pos : 0 < η := by have : 0 < (δ : ℝ) := δ.coe_pos.mpr hδ; positivity
    obtain ⟨w_raw, -, hw_l1, hw_raw_cont, -⟩ :=
      hw_star_int.exists_hasCompactSupport_integral_sub_le hη_pos
    let w_apx : Y → ℝ := fun y ↦ min (max (w_raw y) a) b
    have hw_apx_cont : Continuous w_apx :=
      (hw_raw_cont.max continuous_const).min continuous_const
    have hw_apx_mem : ∀ y, w_apx y ∈ Icc a b := fun y ↦
      ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
    have hw_apx_sub : ∀ y, |w_apx y - w_star y| ≤ |w_raw y - w_star y| := fun y ↦ by
      have hys := hw_star_mem y
      dsimp only [w_apx]; rw [abs_le]
      constructor
      · have h1 : w_raw y - w_star y ≤ max (w_raw y) a - w_star y :=
          sub_le_sub_right (le_max_left _ _) _
        by_cases hmb : max (w_raw y) a ≤ b
        · rw [min_eq_left hmb]; exact (neg_abs_le _).trans h1
        · rw [min_eq_right (le_of_not_ge hmb)]; linarith [hys.2, abs_nonneg (w_raw y - w_star y)]
      · by_cases hma : a ≤ w_raw y
        · rw [max_eq_left hma]; exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
        · rw [max_eq_right (le_of_not_ge hma), min_eq_left hab]
          linarith [hys.1, abs_nonneg (w_raw y - w_star y)]
    refine (hyoung_cont w_apx hw_apx_cont ha_pos fun y ↦ (hw_apx_mem y).1).trans ?_
    have hint_diff_raw : Integrable (fun y ↦ |w_raw y - w_star y|) μ_tot :=
      ((hw_raw_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).sub hw_star_int).norm
    have hdiff_ν : ∫ y, w_apx y ∂(ν : Measure Y) ≤ ∫ y, w_star y ∂(ν : Measure Y) + η := by
      have hi1 : Integrable w_apx (ν : Measure Y) :=
        hw_apx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable w_star (ν : Measure Y) :=
        hw_star_int.mono_measure (Measure.le_add_left le_rfl)
      have hsub_le : ∫ y, (w_apx y - w_star y) ∂(ν : Measure Y) ≤ η :=
        calc ∫ y, (w_apx y - w_star y) ∂(ν : Measure Y)
            ≤ ∫ y, |w_apx y - w_star y| ∂(ν : Measure Y) :=
              integral_mono (hi1.sub hi2) (hi1.sub hi2).norm fun y ↦ le_abs_self _
          _ ≤ ∫ y, |w_raw y - w_star y| ∂(ν : Measure Y) :=
              integral_mono (hi1.sub hi2).norm
                (hint_diff_raw.mono_measure (Measure.le_add_left le_rfl)) hw_apx_sub
          _ ≤ ∫ y, |w_raw y - w_star y| ∂μ_tot :=
              integral_mono_measure (Measure.le_add_left le_rfl)
                (.of_forall fun _ ↦ abs_nonneg _) hint_diff_raw
          _ ≤ η := by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1
      linarith [integral_sub hi1 hi2]
    have hw_star_pow_ae : ∀ᵐ y ∂m, w_star y ^ (-p / q) = ρ_cl y ^ p := by
      have hae : ∀ᵐ y ∂m, y ∉ S_sing := by
        rw [ae_iff]; simpa using hS_m0
      refine hae.mono fun y hy ↦ ?_
      have hpos : 0 < ρ_cl y := lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)
      dsimp only [w_star]; simp only [hy,
        ↓reduceIte]; rw [← Real.rpow_mul hpos.le]; congr 1; field_simp [hq_pos.ne']
    have hdiff_m : ∫ y, w_apx y ^ (-p / q) ∂m ≤ ∫ y, ρ_cl y ^ p ∂m + (K_lip : ℝ) * η := by
      have hi1 : Integrable (fun y ↦ w_apx y ^ (-p / q)) m :=
        (Continuous.rpow_const hw_apx_cont
          fun y ↦ Or.inl (lt_of_lt_of_le ha_pos (hw_apx_mem
            y).1).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2_meas : Measurable fun y ↦ w_star y ^ (-p / q) :=
        hw_star_meas.pow_const (-p / q)
      have hi2 : Integrable (fun y ↦ w_star y ^ (-p / q)) m :=
        Integrable.mono' (integrable_const (M ^ p)) hi2_meas.aestronglyMeasurable
          (hw_star_pow_ae.mono fun y hy ↦ by
            have hc_pos : 0 ≤ ρ_cl y := (lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)).le
            rw [hy, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hc_pos p)]
            exact Real.rpow_le_rpow hc_pos (min_le_right _ _) hp_pos.le)
      have hlip_pt : ∀ y, w_apx y ^ (-p / q) - w_star y ^ (-p / q) ≤
          (K_lip : ℝ) * |w_raw y - w_star y| := fun y ↦ by
        have h1 := hK_lip.dist_le_mul (w_apx y) (hw_apx_mem y) (w_star y) (hw_star_mem y)
        rw [Real.dist_eq, Real.dist_eq] at h1
        exact (le_abs_self _).trans (h1.trans
          (mul_le_mul_of_nonneg_left (hw_apx_sub y) K_lip.coe_nonneg))
      have hsub_le : ∫ y, (w_apx y ^ (-p / q) - w_star y ^ (-p / q)) ∂m ≤ (K_lip : ℝ) * η :=
        calc ∫ y, (w_apx y ^ (-p / q) - w_star y ^ (-p / q)) ∂m
            ≤ ∫ y, (K_lip : ℝ) * |w_raw y - w_star y| ∂m :=
              integral_mono (hi1.sub hi2)
                ((hint_diff_raw.mono_measure (Measure.le_add_right le_rfl)).const_mul _) hlip_pt
          _ = (K_lip : ℝ) * ∫ y, |w_raw y - w_star y| ∂m := integral_const_mul _ _
          _ ≤ (K_lip : ℝ) * ∫ y, |w_raw y - w_star y| ∂μ_tot :=
              mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.le_add_right le_rfl)
                (.of_forall fun _ ↦ abs_nonneg _) hint_diff_raw) K_lip.coe_nonneg
          _ ≤ (K_lip : ℝ) * η :=
              mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1) K_lip.coe_nonneg
      have heq2 : ∫ y, w_star y ^ (-p / q) ∂m = ∫ y, ρ_cl y ^ p ∂m :=
        integral_congr_ae hw_star_pow_ae
      linarith [integral_sub hi1 hi2]
    have hw_star_ν : ∫ y, w_star y ∂(ν : Measure Y) =
        M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
          ∫ y, ρ_cl y ^ (-q) * ρ y ∂m := by
      have : (ν : Measure Y).HaveLebesgueDecomposition m :=
        Measure.haveLebesgueDecomposition_of_sigmaFinite (ν : Measure Y) m
      have hdecomp : (ν : Measure Y) =
          (ν : Measure Y).singularPart m + m.withDensity ((ν : Measure Y).rnDeriv m) :=
        Measure.haveLebesgueDecomposition_add (ν : Measure Y) m
      have hi_ν : Integrable w_star (ν : Measure Y) :=
        hw_star_int.mono_measure (Measure.le_add_left le_rfl)
      have hi_s : Integrable w_star ((ν : Measure Y).singularPart m) :=
        hi_ν.mono_measure (Measure.singularPart_le _ _)
      have hi_ac : Integrable w_star (m.withDensity ((ν : Measure Y).rnDeriv m)) :=
        hi_ν.mono_measure (Measure.withDensity_rnDeriv_le _ _)
      conv_lhs => rw [hdecomp]
      rw [integral_add_measure hi_s hi_ac]
      congr 1
      · have hae_s : ∀ᵐ y ∂((ν : Measure Y).singularPart m), w_star y = M ^ (-q) := by
          have : ∀ᵐ y ∂((ν : Measure Y).singularPart m), y ∈ S_sing := by
            rw [ae_iff]; exact hS_νsc0
          exact this.mono fun y hy ↦ by simp only [w_star, hy, ↓reduceIte]
        rw [integral_congr_ae hae_s, integral_const, smul_eq_mul, mul_comm]
      · rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          ((ν : Measure Y).rnDeriv_lt_top m) w_star]
        have hae_m : ∀ᵐ y ∂m, y ∉ S_sing := by rw [ae_iff]; simpa using hS_m0
        refine integral_congr_ae (hae_m.mono fun y hy ↦ ?_)
        dsimp only [w_star, ρ]; simp only [hy, ↓reduceIte]; rw [smul_eq_mul, mul_comm]
    have htot_le : p * ∫ y, w_apx y ∂(ν : Measure Y) + q * ∫ y, w_apx y ^ (-p / q) ∂m ≤
        (p * (M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
          ∫ y, ρ_cl y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_cl y ^ p ∂m) + (δ : ℝ) := by
      have herr : p * η + q * ((K_lip : ℝ) * η) ≤ (δ : ℝ) := by
        have hp1 : p ≤ 1 := by linarith
        have hq1 : q ≤ 1 := by linarith
        have h1 : p * η + q * ((K_lip : ℝ) * η) ≤ (1 + (K_lip : ℝ)) * η := by
          have := mul_le_mul_of_nonneg_right hp1 hη_pos.le
          have := mul_le_mul_of_nonneg_right hq1 (mul_nonneg K_lip.coe_nonneg hη_pos.le)
          linarith
        have h2 : (1 + (K_lip : ℝ)) * η = (δ : ℝ) / 2 := by
          dsimp only [η]; field_simp [show ((K_lip : ℝ) + 1) ≠ 0 by positivity]; ring
        linarith [δ.coe_nonneg]
      rw [← hw_star_ν]; nlinarith
    calc ENNReal.ofReal (p * ∫ y, w_apx y ∂(ν : Measure Y) + q * ∫ y, w_apx y ^ (-p / q) ∂m)
        ≤ ENNReal.ofReal ((p * (M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
            ∫ y, ρ_cl y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_cl y ^ p ∂m) + (δ : ℝ)) :=
          ENNReal.ofReal_le_ofReal htot_le
      _ ≤ ENNReal.ofReal (p * (M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
            ∫ y, ρ_cl y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_cl y ^ p ∂m) + δ := by
          have hnn1 : 0 ≤ p * (M ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
              ∫ y, ρ_cl y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_cl y ^ p ∂m := by
            rw [← hw_star_ν]
            have hi1 : 0 ≤ ∫ y, w_star y ∂(ν : Measure Y) :=
              integral_nonneg fun y ↦ (lt_of_lt_of_le ha_pos (hw_star_mem y).1).le
            have hi2 : 0 ≤ ∫ y, ρ_cl y ^ p ∂m :=
              integral_nonneg fun y ↦
                Real.rpow_nonneg (lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)).le p
            positivity
          rw [ENNReal.ofReal_add hnn1 δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_real : 0 < (δ : ℝ) := δ.coe_pos.mpr hδ
  let ε : ℝ := min (1 / 2) (((δ : ℝ) / 2) ^ (p⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hε_p : ε ^ p ≤ (δ : ℝ) / 2 := by
    calc ε ^ p ≤ (((δ : ℝ) / 2) ^ (p⁻¹)) ^ p :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp_pos.le
      _ = (δ : ℝ) / 2 := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  let ρ_seq : ℕ → Y → ℝ := fun k y ↦ min (max (ρ y) ε) ((k : ℝ) + 1)
  have hM_ge : ∀ k : ℕ, ε ≤ (k : ℝ) + 1 := fun k ↦ by
    have : ε ≤ 1 / 2 := min_le_left _ _
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let F_seq : ℕ → Y → ℝ := fun k y ↦ p * (ρ_seq k y ^ (-q) * ρ y) + q * ρ_seq k y ^ p
  let F_lim : Y → ℝ := fun y ↦ p * (max (ρ y) ε ^ (-q) * ρ y) + q * max (ρ y) ε ^ p
  have hF_bound : ∀ k y, ‖F_seq k y‖ ≤ p * (ε ^ (-q) * ρ y) + q * (ρ y + 1) := fun k y ↦ by
    have h1 : ε ≤ ρ_seq k y := le_min (le_max_right _ _) (hM_ge k)
    have h2 : ρ_seq k y ≤ max (ρ y) ε := min_le_left _ _
    have hnn : 0 ≤ F_seq k y := by
      dsimp only [F_seq]
      have := Real.rpow_pos_of_pos (lt_of_lt_of_le hε_pos h1) (-q)
      have := Real.rpow_nonneg (lt_of_lt_of_le hε_pos h1).le p
      have := hρ_nn y; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have ht1 : ρ_seq k y ^ (-q) * ρ y ≤ ε ^ (-q) * ρ y :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hε_pos h1 (neg_nonpos.mpr hq_pos.le)) (hρ_nn y)
    have ht2 : ρ_seq k y ^ p ≤ ρ y + 1 := by
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hle_p1 : ρ_seq k y ≤ ρ y + 1 :=
        h2.trans (max_le (by linarith [hρ_nn y]) (by linarith [hρ_nn y]))
      calc ρ_seq k y ^ p ≤ (ρ y + 1) ^ p :=
            Real.rpow_le_rpow (lt_of_lt_of_le hε_pos h1).le hle_p1 hp_pos.le
        _ ≤ (ρ y + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn y]) (by linarith)
        _ = ρ y + 1 := Real.rpow_one _
    dsimp only [F_seq]; nlinarith
  have hdom_int : Integrable (fun y ↦ p * (ε ^ (-q) * ρ y) + q * (ρ y + 1)) m :=
    ((hρ_int.const_mul (ε ^ (-q))).const_mul p).add ((hρ_int.add (integrable_const 1)).const_mul q)
  have hF_meas : ∀ k, AEStronglyMeasurable (F_seq k) m := fun k ↦ by
    have hm_cl : Measurable (ρ_seq k) := (hρ_meas.max measurable_const).min measurable_const
    exact (((hm_cl.pow_const (-q)).mul hρ_meas).const_mul p |>.add
      ((hm_cl.pow_const p).const_mul q)).aestronglyMeasurable
  have hF_pt_lim : ∀ y, Tendsto (fun k ↦ F_seq k y) atTop (𝓝 (F_lim y)) := fun y ↦ by
    have hult : ∀ᶠ k : ℕ in atTop, ρ_seq k y = max (ρ y) ε := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (ρ y) ε)
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hle : max (ρ y) ε ≤ (k : ℝ) + 1 := by
        have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
      exact min_eq_left hle
    exact tendsto_const_nhds.congr' (hult.mono fun k hk ↦ by simp [F_seq, F_lim, hk])
  have hlim_M : Tendsto (fun k : ℕ ↦ p * (((k : ℝ) + 1) ^ (-q) *
      ((ν : Measure Y).singularPart m).real univ) + ∫ y, F_seq k y ∂m)
      atTop (𝓝 (∫ y, F_lim y ∂m)) := by
    have hsing_lim : Tendsto (fun k : ℕ ↦ p * (((k : ℝ) + 1) ^ (-q) *
        ((ν : Measure Y).singularPart m).real univ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hq_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (h1.mul_const _).const_mul p
    have h2 : Tendsto (fun k ↦ ∫ y, F_seq k y ∂m) atTop (𝓝 (∫ y, F_lim y ∂m)) :=
      tendsto_integral_of_dominated_convergence _ hF_meas hdom_int
        (fun k ↦ .of_forall (hF_bound k)) (.of_forall hF_pt_lim)
    simpa using hsing_lim.add h2
  have hle_k : ∀ k : ℕ,
      limsup (fun n ↦ ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m) atTop ≤
        ENNReal.ofReal (p * (((k : ℝ) + 1) ^ (-q) *
          ((ν : Measure Y).singularPart m).real univ) + ∫ y, F_seq k y ∂m) := fun k ↦ by
    have hc := hyoung_clamped hε_pos (hM_ge k)
    dsimp only at hc
    have hlin : p * (((k : ℝ) + 1) ^ (-q) * ((ν : Measure Y).singularPart m).real univ +
          ∫ y, ρ_seq k y ^ (-q) * ρ y ∂m) + q * ∫ y, ρ_seq k y ^ p ∂m =
        p * (((k : ℝ) + 1) ^ (-q) * ((ν : Measure Y).singularPart m).real univ) +
          ∫ y, F_seq k y ∂m := by
      have hm_cl : Measurable (ρ_seq k) := (hρ_meas.max measurable_const).min measurable_const
      have hi1 : Integrable (fun y ↦ ρ_seq k y ^ (-q) * ρ y) m :=
        Integrable.mono' (hρ_int.const_mul (ε ^ (-q)))
          ((hm_cl.pow_const (-q)).mul hρ_meas).aestronglyMeasurable (.of_forall fun y ↦ by
            have h1 : ε ≤ ρ_seq k y := le_min (le_max_right _ _) (hM_ge k)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
              (Real.rpow_nonneg (lt_of_lt_of_le hε_pos h1).le _) (hρ_nn y))]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hε_pos h1 (neg_nonpos.mpr hq_pos.le)) (hρ_nn y))
      have hi2 : Integrable (fun y ↦ ρ_seq k y ^ p) m :=
        Integrable.mono' (hρ_int.add (integrable_const 1)) (hm_cl.pow_const p).aestronglyMeasurable
          (.of_forall fun y ↦ by
            have h1 : ε ≤ ρ_seq k y := le_min (le_max_right _ _) (hM_ge k)
            have h2 : ρ_seq k y ≤ max (ρ y) ε := min_le_left _ _
            have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
            have hle_p1 : ρ_seq k y ≤ ρ y + 1 :=
              h2.trans (max_le (by linarith [hρ_nn y]) (by linarith [hρ_nn y]))
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hε_pos h1).le p)]
            calc ρ_seq k y ^ p ≤ (ρ y + 1) ^ p :=
                  Real.rpow_le_rpow (lt_of_lt_of_le hε_pos h1).le hle_p1 hp_pos.le
              _ ≤ (ρ y + 1) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn y]) (by linarith)
              _ = ρ y + 1 := Real.rpow_one _)
      have heq_f : ∫ y, F_seq k y ∂m =
          p * ∫ y, ρ_seq k y ^ (-q) * ρ y ∂m + q * ∫ y, ρ_seq k y ^ p ∂m := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi1.const_mul p) (hi2.const_mul q)]
      rw [heq_f]; ring
    rwa [hlin] at hc
  have hle_lim : limsup (fun n ↦ ∫⁻ y, (νs n : Measure Y).rnDeriv m y ^ p ∂m) atTop ≤
      ENNReal.ofReal (∫ y, F_lim y ∂m) :=
    ge_of_tendsto (ENNReal.tendsto_ofReal hlim_M) (.of_forall hle_k)
  refine hle_lim.trans ?_
  have hF_lim_le : ∀ y, F_lim y ≤ ρ y ^ p + ε ^ p := fun y ↦ by
    dsimp only [F_lim]
    rcases le_or_gt ε (ρ y) with hge | hlt
    · rw [max_eq_left hge]
      have hpos : 0 < ρ y := lt_of_lt_of_le hε_pos hge
      have hmul : ρ y ^ (-q) * ρ y = ρ y ^ p := by
        conv_lhs => arg 2; rw [← Real.rpow_one (ρ y)]
        rw [← Real.rpow_add hpos]
        congr 1; dsimp [p]; ring
      rw [hmul]
      have : p * ρ y ^ p + q * ρ y ^ p = ρ y ^ p := by rw [← add_mul, hpq, one_mul]
      linarith [Real.rpow_nonneg hε_pos.le p]
    · rw [max_eq_right hlt.le]
      have ht1 : ε ^ (-q) * ρ y ≤ ε ^ p := by
        calc ε ^ (-q) * ρ y ≤ ε ^ (-q) * ε :=
              mul_le_mul_of_nonneg_left hlt.le (Real.rpow_nonneg hε_pos.le _)
          _ = ε ^ p := by
              conv_lhs => arg 2; rw [← Real.rpow_one ε]
              rw [← Real.rpow_add hε_pos]; congr 1; dsimp [p]; ring
      have h1 : p * (ε ^ (-q) * ρ y) + q * ε ^ p ≤ ε ^ p := by
        have := mul_le_mul_of_nonneg_left ht1 hp_pos.le
        have : p * ε ^ p + q * ε ^ p = ε ^ p := by rw [← add_mul, hpq, one_mul]
        linarith
      linarith [Real.rpow_nonneg (hρ_nn y) p]
  have hρp_int : Integrable (fun y ↦ ρ y ^ p) m :=
    Integrable.mono' (hρ_int.add (integrable_const 1)) (hρ_meas.pow_const p).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ_nn y) p)]
        calc ρ y ^ p ≤ (ρ y + 1) ^ p := Real.rpow_le_rpow (hρ_nn y) (by linarith) hp_pos.le
          _ ≤ (ρ y + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn y]) (by linarith)
          _ = ρ y + 1 := Real.rpow_one _)
  have hFlim_int : Integrable F_lim m :=
    Integrable.mono' (hρp_int.add (integrable_const (ε ^ p)))
      (aestronglyMeasurable_of_tendsto_ae atTop hF_meas (.of_forall hF_pt_lim))
      (.of_forall fun y ↦ by
        have hnn : 0 ≤ F_lim y := by
          dsimp only [F_lim]
          have := Real.rpow_pos_of_pos (lt_of_lt_of_le hε_pos (le_max_right (ρ y) ε)) (-q)
          have := Real.rpow_nonneg (lt_of_lt_of_le hε_pos (le_max_right (ρ y) ε)).le p
          have := hρ_nn y; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hF_lim_le y)
  have hint_le : ∫ y, F_lim y ∂m ≤ (∫ y, ρ y ^ p ∂m) + (δ : ℝ) := by
    have h1 : ∫ y, F_lim y ∂m ≤ ∫ y, (ρ y ^ p + ε ^ p) ∂m :=
      integral_mono hFlim_int (hρp_int.add (integrable_const (ε ^ p))) hF_lim_le
    rw [integral_add hρp_int (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    linarith [hε_p, hδ_real]
  have hρp_eq : ENNReal.ofReal (∫ y, ρ y ^ p ∂m) = ∫⁻ y, (ν : Measure Y).rnDeriv m y ^ p ∂m := by
    rw [ofReal_integral_eq_lintegral_ofReal hρp_int (.of_forall fun y ↦
      Real.rpow_nonneg (hρ_nn y) p)]
    refine lintegral_congr_ae ?_
    filter_upwards [(ν : Measure Y).rnDeriv_lt_top m] with y hfin
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_toReal hfin.ne]
  calc ENNReal.ofReal (∫ y, F_lim y ∂m)
      ≤ ENNReal.ofReal ((∫ y, ρ y ^ p ∂m) + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hint_le
    _ = ENNReal.ofReal (∫ y, ρ y ^ p ∂m) + δ := by
        rw [ENNReal.ofReal_add (integral_nonneg fun y ↦ Real.rpow_nonneg (hρ_nn y) p) δ.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ y, (ν : Measure Y).rnDeriv m y ^ p ∂m + δ := by rw [hρp_eq]

/-- **Data-processing inequality for Rényi entropy** (`1 < N'`): for a Markov kernel
`κ : Kernel X Y` and probability measures `η ≪ m`, pushing both forward via `κ` does not
increase `S_{N'}`. -/
-- tier: T2
private theorem renyiEntropy_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η m : Measure X) [IsProbabilityMeasure η] [IsProbabilityMeasure m]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hac : η ≪ m) {N' : ℝ} (hN' : 1 < N') :
    TauCeti.renyiEntropy N' (κ ∘ₘ m) (κ ∘ₘ η) ≤ TauCeti.renyiEntropy N' m η := by
  have : IsProbabilityMeasure (κ ∘ₘ m) := inferInstance
  have : IsProbabilityMeasure (κ ∘ₘ η) := inferInstance
  rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN',
    TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN',
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  set q : ℝ := N'⁻¹
  set p : ℝ := 1 - q
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hq_pos : 0 < q := inv_pos.mpr hN'0
  have hp_pos : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have hpq : p + q = 1 := sub_add_cancel 1 q
  -- `κ ∘ₘ η ≪ κ ∘ₘ m` follows immediately from `η ≪ m`.
  have hac_comp : κ ∘ₘ η ≪ κ ∘ₘ m := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [Measure.bind_apply hs κ.aemeasurable] at h0 ⊢
    rw [lintegral_eq_zero_iff (κ.measurable_coe hs)] at h0 ⊢
    exact hac h0
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : 0 < (δ : ℝ) := δ.coe_pos.mpr hδ
  set ε : ℝ := (δ : ℝ) ^ p⁻¹
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hδ_pos _
  have hεp : ε ^ p = (δ : ℝ) := by
    rw [← Real.rpow_mul hδ_pos.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  set rY : Y → ℝ≥0∞ := (κ ∘ₘ η).rnDeriv (κ ∘ₘ m)
  set b : Y → ℝ≥0∞ := fun y ↦ max (rY y) (ENNReal.ofReal ε)
  have hb_meas : Measurable b :=
    (Measure.measurable_rnDeriv _ _).max measurable_const
  -- Pointwise Young inequality on `m ⊗ₘ κ`: `a^p ≤ p * (a * b^{-q}) + q * b^p`.
  have hyoung_ae : ∀ᵐ z ∂(m ⊗ₘ κ),
      η.rnDeriv m z.1 ^ p ≤
        ENNReal.ofReal p * (η.rnDeriv m z.1 * b z.2 ^ (-q)) + ENNReal.ofReal q * b z.2 ^ p := by
    have h1 : ∀ᵐ z ∂(m ⊗ₘ κ), η.rnDeriv m z.1 < ∞ := by
      have hm : (m ⊗ₘ κ).fst = m := Measure.fst_compProd m κ
      have hqmp : QuasiMeasurePreserving Prod.fst (m ⊗ₘ κ) m :=
        ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, hm]⟩
      exact hqmp.ae (η.rnDeriv_lt_top m)
    have h2 : ∀ᵐ z ∂(m ⊗ₘ κ), rY z.2 < ∞ := by
      have hm : (m ⊗ₘ κ).snd = κ ∘ₘ m := Measure.snd_compProd m κ
      have hqmp : QuasiMeasurePreserving Prod.snd (m ⊗ₘ κ) (κ ∘ₘ m) :=
        ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, hm]⟩
      exact hqmp.ae ((κ ∘ₘ η).rnDeriv_lt_top (κ ∘ₘ m))
    filter_upwards [h1, h2] with z hz1 hz2
    set ar : ℝ := (η.rnDeriv m z.1).toReal
    set br : ℝ := (b z.2).toReal
    have har_nn : 0 ≤ ar := ENNReal.toReal_nonneg
    have hb_ne_top : b z.2 ≠ ∞ := (max_lt hz2 ENNReal.ofReal_lt_top).ne
    have hbr_pos : 0 < br :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hε_pos).trans_le (le_max_right _ _)).ne' hb_ne_top
    have ha_eq : η.rnDeriv m z.1 = ENNReal.ofReal ar := (ENNReal.ofReal_toReal hz1.ne).symm
    have hb_eq : b z.2 = ENNReal.ofReal br := (ENNReal.ofReal_toReal hb_ne_top).symm
    have hy := Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
      (mul_nonneg har_nn (Real.rpow_nonneg hbr_pos.le (-q)))
      (Real.rpow_nonneg hbr_pos.le p) hpq
    have hlhs : (ar * br ^ (-q)) ^ p * (br ^ p) ^ q = ar ^ p := by
      rw [Real.mul_rpow har_nn (Real.rpow_nonneg hbr_pos.le _),
        ← Real.rpow_mul hbr_pos.le, ← Real.rpow_mul hbr_pos.le,
        mul_assoc, ← Real.rpow_add hbr_pos, show (-q) * p + p * q = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [hlhs] at hy
    rw [ha_eq, hb_eq, ENNReal.ofReal_rpow_of_nonneg har_nn hp_pos.le,
      ENNReal.ofReal_rpow_of_pos hbr_pos, ENNReal.ofReal_rpow_of_nonneg hbr_pos.le hp_pos.le,
      ← ENNReal.ofReal_mul har_nn, ← ENNReal.ofReal_mul hp_pos.le,
      ← ENNReal.ofReal_mul hq_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hy
  -- Integrate over `m ⊗ₘ κ`:
  have hlhs_eq : ∫⁻ z, η.rnDeriv m z.1 ^ p ∂(m ⊗ₘ κ) = ∫⁻ x, η.rnDeriv m x ^ p ∂m := by
    have hm : (m ⊗ₘ κ).fst = m := Measure.fst_compProd m κ
    calc ∫⁻ z, η.rnDeriv m z.1 ^ p ∂(m ⊗ₘ κ)
        = ∫⁻ x, η.rnDeriv m x ^ p ∂(m ⊗ₘ κ).map Prod.fst :=
            (lintegral_map ((Measure.measurable_rnDeriv η m).pow_const p) measurable_fst).symm
      _ = ∫⁻ x, η.rnDeriv m x ^ p ∂m := by rw [← Measure.fst, hm]
  have hrhs1 : ∫⁻ z, η.rnDeriv m z.1 * b z.2 ^ (-q) ∂(m ⊗ₘ κ) ≤
      ∫⁻ y, b y ^ p ∂(κ ∘ₘ m) := by
    rw [Measure.lintegral_compProd (f := fun z : X × Y ↦ η.rnDeriv m z.1 * b z.2 ^ (-q))
      (((Measure.measurable_rnDeriv η m).comp measurable_fst).mul
        ((hb_meas.pow_const (-q)).comp measurable_snd))]
    have hpull : ∫⁻ x, (∫⁻ y, η.rnDeriv m x * b y ^ (-q) ∂κ x) ∂m =
        ∫⁻ x, η.rnDeriv m x * (∫⁻ y, b y ^ (-q) ∂κ x) ∂m :=
      lintegral_congr fun x ↦ lintegral_const_mul _ (hb_meas.pow_const (-q))
    rw [hpull]
    have hkern_m : Measurable fun x ↦ ∫⁻ y, b y ^ (-q) ∂κ x :=
      (hb_meas.pow_const (-q)).lintegral_kernel
    rw [lintegral_rnDeriv_mul hac hkern_m.aemeasurable,
      ← Measure.lintegral_bind κ.aemeasurable (hb_meas.pow_const (-q)).aemeasurable,
      ← lintegral_rnDeriv_mul hac_comp (hb_meas.pow_const (-q)).aemeasurable]
    refine lintegral_mono_ae (((κ ∘ₘ η).rnDeriv_lt_top (κ ∘ₘ m)).mono fun y hy ↦ ?_)
    have hb_ne_top : b y ≠ ∞ := (max_lt hy ENNReal.ofReal_lt_top).ne
    have hb_ne0 : b y ≠ 0 := ((ENNReal.ofReal_pos.mpr hε_pos).trans_le (le_max_right _ _)).ne'
    calc rY y * b y ^ (-q) ≤ b y * b y ^ (-q) := mul_le_mul' (le_max_left _ _) le_rfl
      _ = b y ^ p := by
          conv_lhs => lhs; rw [← ENNReal.rpow_one (b y)]
          rw [← ENNReal.rpow_add _ _ hb_ne0 hb_ne_top]; rfl
  have hrhs2 : ∫⁻ z, b z.2 ^ p ∂(m ⊗ₘ κ) = ∫⁻ y, b y ^ p ∂(κ ∘ₘ m) := by
    have hm : (m ⊗ₘ κ).snd = κ ∘ₘ m := Measure.snd_compProd m κ
    conv_rhs => rw [← hm, Measure.snd]
    rw [lintegral_map (hb_meas.pow_const p) measurable_snd]
  have hstep1 : ∫⁻ x, η.rnDeriv m x ^ p ∂m ≤ ∫⁻ y, b y ^ p ∂(κ ∘ₘ m) := by
    rw [← hlhs_eq]
    calc ∫⁻ z, η.rnDeriv m z.1 ^ p ∂(m ⊗ₘ κ)
        ≤ ∫⁻ z, (ENNReal.ofReal p * (η.rnDeriv m z.1 * b z.2 ^ (-q)) +
            ENNReal.ofReal q * b z.2 ^ p) ∂(m ⊗ₘ κ) := lintegral_mono_ae hyoung_ae
      _ = ENNReal.ofReal p * (∫⁻ z, η.rnDeriv m z.1 * b z.2 ^ (-q) ∂(m ⊗ₘ κ)) +
            ENNReal.ofReal q * (∫⁻ z, b z.2 ^ p ∂(m ⊗ₘ κ)) := by
          rw [lintegral_add_left (f := fun z : X × Y ↦ ENNReal.ofReal p * (η.rnDeriv m z.1 *
            b z.2 ^ (-q)))
              (measurable_const.mul (((Measure.measurable_rnDeriv η m).comp measurable_fst).mul
                ((hb_meas.pow_const (-q)).comp measurable_snd))),
            lintegral_const_mul (f := fun z : X × Y ↦ η.rnDeriv m z.1 * b z.2 ^ (-q)) _
              (((Measure.measurable_rnDeriv η m).comp measurable_fst).mul
                ((hb_meas.pow_const (-q)).comp measurable_snd)),
            lintegral_const_mul (f := fun z : X × Y ↦ b z.2 ^ p) _
              ((hb_meas.pow_const p).comp measurable_snd)]
      _ ≤ ENNReal.ofReal p * (∫⁻ y, b y ^ p ∂(κ ∘ₘ m)) +
            ENNReal.ofReal q * (∫⁻ y, b y ^ p ∂(κ ∘ₘ m)) := by
          rw [hrhs2]; gcongr
      _ = ∫⁻ y, b y ^ p ∂(κ ∘ₘ m) := by
          rw [← add_mul, ← ENNReal.ofReal_add hp_pos.le hq_pos.le, hpq, ENNReal.ofReal_one, one_mul]
  refine hstep1.trans ?_
  have hmax_le : ∀ y, b y ^ p ≤ rY y ^ p + (δ : ℝ≥0∞) := fun y ↦ by
    dsimp only [b]
    rcases le_total (rY y) (ENNReal.ofReal ε) with hle | hge
    · rw [max_eq_right hle, ENNReal.ofReal_rpow_of_nonneg hε_pos.le hp_pos.le, hεp,
        ENNReal.ofReal_coe_nnreal]
      exact le_add_self
    · rw [max_eq_left hge]; exact le_self_add
  calc ∫⁻ y, b y ^ p ∂(κ ∘ₘ m)
      ≤ ∫⁻ y, (rY y ^ p + (δ : ℝ≥0∞)) ∂(κ ∘ₘ m) := lintegral_mono hmax_le
    _ = (∫⁻ y, rY y ^ p ∂(κ ∘ₘ m)) + δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end SturmStabilityHelpers

section SturmLimitStability

/-- Step 1 of `thm_BS_sturm_limit_stability_roughCurv`: rough curvature bound for bounded-density
marginals on compact `Y`. -/
-- tier: T2
private theorem roughCurv_limit_step_bdd
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n : ℕ → ℝ} {h K : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n)
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    (hCurv_n : ∀ n, RoughCurv (M_n n) (h_n n) (K_n n))
    {f_n : ∀ n, X n → Y → ℝ≥0∞} {π_n : ∀ n, Measure (X n × Y)}
    (hf_n : ∀ n, TauCeti.IsMetricCoupling (f_n n))
    (hπ_n : ∀ n, TauCeti.IsCoupling (π_n n) (M_n n).reference M.reference)
    (hε_lt : ∀ n, eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n) <
      TauCeti.sturmEDist 2 (M_n n).reference M.reference + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    (hε_lim : Tendsto (fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)) atTop (𝓝 0))
    ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y⦄ {C : ℝ} (hC : 0 < C)
    (hμ₀_le : ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference)
    (hμ₁_le : ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference)
    (hE₀ : TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≠ ⊤)
    (hE₁ : TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≠ ⊤)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ η : TauCeti.WassersteinSpace 2 Y,
      ((η : ProbabilityMeasure Y) : Measure Y) ≪ M.reference ∧
      IsRoughIntermediate h μ₀ μ₁ t η ∧
      TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure Y) : Measure Y) ≤
        ((1 - t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure Y) : Measure Y) +
        ((t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure Y) : Measure Y) -
        ((K / 2 * t * (1 - t) *
          (perturbedWassersteinSigned K h ((μ₀ : ProbabilityMeasure Y) : Measure Y)
            ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) := by
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0); ⟨x⟩
  have hXne : ∀ n, Nonempty (X n) := fun n ↦
    let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : (M_n n).reference Set.univ ≠ 0); ⟨x⟩
  have hh0 : 0 ≤ h := ge_of_tendsto hh (.of_forall hh_nn)
  set m := M.reference
  let : Nonempty Y := hYne
  let : ∀ n, Nonempty (X n) := hXne
  let : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure ((π_n n).map Prod.swap) := fun n ↦
    (TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)).isProbabilityMeasure
  let ε_e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)
  have hε_real_lim : Tendsto (fun n ↦ (ε_e n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hε_lim
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  have hE₀_bot : TauCeti.boltzmannEntropy m ν₀ ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
  have hE₁_bot : TauCeti.boltzmannEntropy m ν₁ ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
  set E₀ : ℝ := (TauCeti.boltzmannEntropy m ν₀).toReal
  set E₁ : ℝ := (TauCeti.boltzmannEntropy m ν₁).toReal
  have hE₀_eq : TauCeti.boltzmannEntropy m ν₀ = (E₀ : EReal) := (EReal.coe_toReal hE₀ hE₀_bot).symm
  have hE₁_eq : TauCeti.boltzmannEntropy m ν₁ = (E₁ : EReal) := (EReal.coe_toReal hE₁ hE₁_bot).symm
  -- Lift `ν₀, ν₁` to each `X n`.
  have hlift : ∀ n,
      ∃ (μ₀n μ₁n : TauCeti.WassersteinSpace 2 (X n)) (γ₀n γ₁n : Measure (X n × Y)),
        ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) =
          ((π_n n).map Prod.swap).condKernel ∘ₘ ν₀ ∧
        ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) =
          ((π_n n).map Prod.swap).condKernel ∘ₘ ν₁ ∧
        ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference ∧
        ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference ∧
        TauCeti.IsCoupling γ₀n ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ν₀ ∧
        TauCeti.IsCoupling γ₁n ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ν₁ ∧
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 γ₀n ≤ ENNReal.ofReal (Real.sqrt C) * ε_e n ∧
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 γ₁n ≤ ENNReal.ofReal (Real.sqrt C) * ε_e n ∧
        TauCeti.boltzmannEntropy (M_n n).reference
          ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ TauCeti.boltzmannEntropy m ν₀ ∧
        TauCeti.boltzmannEntropy (M_n n).reference
          ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ TauCeti.boltzmannEntropy m ν₁ := by
    intro n
    obtain ⟨hprob₀, hle₀, hγ₀, -, hc₀⟩ := lift_measure_bounds (hf_n n) (hπ_n n) hC hμ₀_le
    obtain ⟨hprob₁, hle₁, hγ₁, -, hc₁⟩ := lift_measure_bounds (hf_n n) (hπ_n n) hC hμ₁_le
    let := hprob₀
    let := hprob₁
    let μ₀n : TauCeti.WassersteinSpace 2 (X n) :=
      TauCeti.WassersteinSpace.mk (((π_n n).map Prod.swap).condKernel ∘ₘ ν₀).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    let μ₁n : TauCeti.WassersteinSpace 2 (X n) :=
      TauCeti.WassersteinSpace.mk (((π_n n).map Prod.swap).condKernel ∘ₘ ν₁).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    have h0e : ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) =
        ((π_n n).map Prod.swap).condKernel ∘ₘ ν₀ := by
      exact wassersteinSpace_coe_mk _ _
    have h1e : ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) =
        ((π_n n).map Prod.swap).condKernel ∘ₘ ν₁ := by
      exact wassersteinSpace_coe_mk _ _
    have hac₀ : ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference := by
      rw [h0e]
      exact ac_of_le_smul hle₀
    have hac₁ : ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference := by
      rw [h1e]
      exact ac_of_le_smul hle₁
    have : IsProbabilityMeasure (π_n n) := (hπ_n n).isProbabilityMeasure
    have hπs : TauCeti.IsCoupling ((π_n n).map Prod.swap) m (M_n n).reference :=
      TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)
    have : IsProbabilityMeasure ((π_n n).map Prod.swap) := hπs.isProbabilityMeasure
    have hcomp_m : ((π_n n).map Prod.swap).condKernel ∘ₘ m = (M_n n).reference :=
      hπs.condKernel_comp
    have hent₀ : TauCeti.boltzmannEntropy (M_n n).reference
        ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ TauCeti.boltzmannEntropy m ν₀ := by
      rw [h0e, ← hcomp_m]
      exact boltzmannEntropy_comp_le ν₀ m ((π_n n).map Prod.swap).condKernel
    have hent₁ : TauCeti.boltzmannEntropy (M_n n).reference
        ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ TauCeti.boltzmannEntropy m ν₁ := by
      rw [h1e, ← hcomp_m]
      exact boltzmannEntropy_comp_le ν₁ m ((π_n n).map Prod.swap).condKernel
    exact ⟨μ₀n, μ₁n, _, _, h0e, h1e, hac₀, hac₁, h0e ▸ hγ₀, h1e ▸ hγ₁, hc₀, hc₁, hent₀, hent₁⟩
  choose μ₀n μ₁n γ₀n γ₁n hμ₀n_eq hμ₁n_eq hac₀n hac₁n hγ₀n hγ₁n hc₀n hc₁n hent₀n hent₁n
    using hlift
  -- Apply `RoughCurv (M_n n)` to `(μ₀n n, μ₁n n)` at time `t`.
  have hex_η : ∀ n, ∃ ηn : TauCeti.WassersteinSpace 2 (X n),
      ((ηn : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference ∧
      IsRoughIntermediate (h_n n) (μ₀n n) (μ₁n n) t ηn ∧
      TauCeti.boltzmannEntropy (M_n n).reference
        ((ηn : ProbabilityMeasure (X n)) : Measure (X n)) ≤
        ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
        ((K_n n / 2 * t * (1 - t) *
          (perturbedWassersteinSigned (K_n n) (h_n n)
            ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
            ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 : ℝ) : EReal) := by
    intro n
    have hE₀n : TauCeti.boltzmannEntropy (M_n n).reference
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ⊤ :=
      ne_top_of_le_ne_top hE₀ (hent₀n n)
    have hE₁n : TauCeti.boltzmannEntropy (M_n n).reference
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ⊤ :=
      ne_top_of_le_ne_top hE₁ (hent₁n n)
    obtain ⟨ηn, hacη, -, hmid, hEnt⟩ := hCurv_n n (hac₀n n) (hac₁n n)
      (isCompact_univ.isBounded.subset (subset_univ _))
      (isCompact_univ.isBounded.subset (subset_univ _)) hE₀n hE₁n t ht
    refine ⟨ηn, hacη, hmid, hEnt.trans ?_⟩
    have ht' : 0 ≤ (1 - t : ℝ) := sub_nonneg.mpr ht.2
    have h1 : ((1 - t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy (M_n n).reference
            ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
        ((1 - t : ℝ) : EReal) * (E₀ : EReal) := by
      rw [← hE₀_eq]
      exact mul_le_mul_of_nonneg_left (hent₀n n) (EReal.coe_nonneg.mpr ht')
    have h2 : ((t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy (M_n n).reference
            ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
        ((t : ℝ) : EReal) * (E₁ : EReal) := by
      rw [← hE₁_eq]
      exact mul_le_mul_of_nonneg_left (hent₁n n) (EReal.coe_nonneg.mpr ht.1)
    exact EReal.sub_le_sub (add_le_add h1 h2) le_rfl
  choose ηn hac_ηn hmid_n hEnt_n using hex_η
  -- Push `ηn n` back to `Y` via `(π_n n).condKernel`.
  let ηY_meas : ℕ → Measure Y := fun n ↦
    (π_n n).condKernel ∘ₘ ((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
  have hηY_prob : ∀ n, IsProbabilityMeasure (ηY_meas n) := fun n ↦ by
    have : IsProbabilityMeasure (π_n n) := (hπ_n n).isProbabilityMeasure
    exact inferInstance
  have : ∀ n, IsProbabilityMeasure (ηY_meas n) := hηY_prob
  let ηYn : ℕ → TauCeti.WassersteinSpace 2 Y := fun n ↦
    TauCeti.WassersteinSpace.mk (ηY_meas n).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_boundedSpace _)
  have hηYn_eq : ∀ n, ((ηYn n : ProbabilityMeasure Y) : Measure Y) = ηY_meas n := fun n ↦ by
    exact wassersteinSpace_coe_mk _ _
  -- Data processing: `Ent(ηYn n | m) ≤ Ent(ηn n | m_n)`.
  have hEnt_push : ∀ n,
      TauCeti.boltzmannEntropy m ((ηYn n : ProbabilityMeasure Y) : Measure Y) ≤
        TauCeti.boltzmannEntropy (M_n n).reference
          ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) := fun n ↦ by
    have : IsProbabilityMeasure (π_n n) := (hπ_n n).isProbabilityMeasure
    have hcomp : (π_n n).condKernel ∘ₘ (M_n n).reference = m := (hπ_n n).condKernel_comp
    rw [hηYn_eq n, ← hcomp]
    exact boltzmannEntropy_comp_le _ _ (π_n n).condKernel
  -- `W₂(μ₀n n, μ₁n n) ≤ W₂(μ₀, μ₁) + 2 √C (ε_e n).toReal`.
  have hW_n_le : ∀ n, dist (μ₀n n) (μ₁n n) ≤ dist μ₀ μ₁ + 2 * Real.sqrt C * (ε_e n).toReal := by
    intro n
    have hWe := wassersteinEDist_le_of_metricCoupling (hf_n n) (hγ₀n n) (hγ₁n n)
    have hWe2 : TauCeti.wassersteinEDist 2
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
        ENNReal.ofReal (Real.sqrt C) * ε_e n +
          TauCeti.wassersteinEDist 2 ν₀ ν₁ +
          ENNReal.ofReal (Real.sqrt C) * ε_e n :=
      hWe.trans (add_le_add (add_le_add (hc₀n n) le_rfl) (hc₁n n))
    have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
    have hfin_W : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hfin_rhs : ENNReal.ofReal (Real.sqrt C) * ε_e n +
        TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal (Real.sqrt C) * ε_e n ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩
    have hreal := ENNReal.toReal_mono hfin_rhs hWe2
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg C)] at hreal
    rw [TauCeti.WassersteinSpace.dist_def,
      TauCeti.WassersteinSpace.dist_def]
    linarith
  -- Uniform bound on `Ent(ηn n | m_n)` (eventually bounded by a constant `C₀ ≥ 0`).
  have hK_bdd : ∃ B_K : ℝ, 0 ≤ B_K ∧ ∀ n, |K_n n| ≤ B_K := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hK 1 one_pos)
    refine ⟨max (|K| + 1) ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ |K_n j|), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ |K_n j|) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have h1 := hN₁ n (by omega)
      rw [Real.dist_eq] at h1
      have h2 : |K_n n| ≤ |K| + 1 := by
        have := abs_sub_abs_le_abs_sub (K_n n) K; linarith
      exact h2.trans (le_max_left _ _)
  obtain ⟨B_K, hBK_nn, hBK⟩ := hK_bdd
  have hh_bdd : ∃ B_h : ℝ, 0 ≤ B_h ∧ ∀ n, h_n n ≤ B_h := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hh 1 one_pos)
    refine ⟨max (|h| + 1) ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ h_n j), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ h_n j) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have h1 := hN₁ n (by omega)
      rw [Real.dist_eq] at h1
      exact (by linarith [(le_abs_self _).trans h1.le, le_abs_self h] : h_n n ≤ |h| + 1).trans
        (le_max_left _ _)
  obtain ⟨B_h, hBh_nn, hBh⟩ := hh_bdd
  have hε_bdd : ∃ B_ε : ℝ, 0 ≤ B_ε ∧ ∀ n, (ε_e n).toReal ≤ B_ε := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hε_real_lim 1 one_pos)
    refine ⟨max 1 ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ (ε_e j).toReal), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ (ε_e j).toReal) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · have h1 := hN₁ n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨B_ε, hBε_nn, hBε⟩ := hε_bdd
  set B_W : ℝ := dist μ₀ μ₁ + 2 * Real.sqrt C * B_ε + B_h
  have hBW_nn : 0 ≤ B_W := by positivity [dist_nonneg (x := μ₀) (y := μ₁)]
  set C₀ : ℝ := max 0 ((1 - t) * E₀ + t * E₁ + B_K / 2 * B_W ^ 2)
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  have hEnt_unif : ∀ n,
      TauCeti.boltzmannEntropy (M_n n).reference
        ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ (C₀ : EReal) := by
    intro n
    refine (hEnt_n n).trans ?_
    have hd_le : perturbedWassersteinSigned (K_n n) (h_n n)
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ B_W := by
      have hW_b : dist (μ₀n n) (μ₁n n) ≤ dist μ₀ μ₁ + 2 * Real.sqrt C * B_ε :=
        (hW_n_le n).trans (by nlinarith [hBε n, Real.sqrt_nonneg C])
      unfold perturbedWassersteinSigned
      split_ifs
      · calc perturbedWassersteinPlus (h_n n) _ _
            ≤ dist (μ₀n n) (μ₁n n) := by
              simpa only [TauCeti.WassersteinSpace.dist_def] using
                perturbedWassersteinPlus_le (hh_nn n) (μ₀n n) (μ₁n n)
          _ ≤ B_W := by linarith [hBh_nn]
      · calc perturbedWassersteinMinus (h_n n) _ _
            ≤ dist (μ₀n n) (μ₁n n) + h_n n := by
              simpa only [TauCeti.WassersteinSpace.dist_def] using
                perturbedWassersteinMinus_le_add (hh_nn n) (μ₀n n) (μ₁n n)
          _ ≤ B_W := by linarith [hBh n]
    have hd_nn : 0 ≤ perturbedWassersteinSigned (K_n n) (h_n n)
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) := by
      unfold perturbedWassersteinSigned; split_ifs <;> exact ENNReal.toReal_nonneg
    have hcast : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
        ((K_n n / 2 * t * (1 - t) * (perturbedWassersteinSigned (K_n n) (h_n n)
          ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
          ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 : ℝ) : EReal) =
        (((1 - t) * E₀ + t * E₁ - K_n n / 2 * t * (1 - t) *
          (perturbedWassersteinSigned (K_n n) (h_n n)
            ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
            ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 : ℝ) : EReal) := by
      norm_cast
    rw [hcast, EReal.coe_le_coe_iff]
    have ht_prod : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hsq_le : (perturbedWassersteinSigned (K_n n) (h_n n)
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 ≤ B_W ^ 2 :=
      pow_le_pow_left₀ hd_nn hd_le 2
    have hK_neg : -K_n n ≤ B_K := (neg_le_abs _).trans (hBK n)
    have hterm : -(K_n n / 2 * t * (1 - t) *
        (perturbedWassersteinSigned (K_n n) (h_n n)
          ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
          ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2) ≤ B_K / 2 * B_W ^ 2 := by
      have h1 : (-K_n n) / 2 * (t * (1 - t)) * (perturbedWassersteinSigned (K_n n) (h_n n)
          ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
          ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 ≤
          B_K / 2 * 1 * B_W ^ 2 := by
        have hstep1 : (-K_n n) / 2 ≤ B_K / 2 := by linarith
        have hstep2 : (-K_n n) / 2 * (t * (1 - t)) ≤ B_K / 2 * 1 := by nlinarith
        have hstep3 : (-K_n n) / 2 * (t * (1 - t)) * (perturbedWassersteinSigned (K_n n) (h_n n)
            ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
            ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 ≤
            B_K / 2 * 1 * B_W ^ 2 := by
          rcases le_or_gt 0 (-K_n n) with hkn | hkn
          · exact mul_le_mul hstep2 hsq_le (sq_nonneg _) (by positivity)
          · have hle0 : (-K_n n) / 2 * (t * (1 - t)) * (perturbedWassersteinSigned (K_n n) (h_n n)
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_nn)
                (sq_nonneg _)
            exact hle0.trans (by positivity)
        exact hstep3
      linarith
    exact (by linarith : (1 - t) * E₀ + t * E₁ - K_n n / 2 * t * (1 - t) *
      (perturbedWassersteinSigned (K_n n) (h_n n)
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))) ^ 2 ≤
      (1 - t) * E₀ + t * E₁ + B_K / 2 * B_W ^ 2).trans (le_max_right _ _)
  -- Extract `W₂`-convergent subsequence `ηYn (ψ k) → η` on compact `WassersteinSpace 2 Y`.
  obtain ⟨η, -, ψ, hψ, hη_lim⟩ :=
    (isCompact_univ_wassersteinSpace_two_compact (Y := Y)).tendsto_subseq
      (x := ηYn) (fun _ ↦ mem_univ _)
  -- Helper: asymptotic `W₂` rough-intermediate bounds using `{σ ≤ L}` / `{σ > L}`.
  have hmid_lim : IsRoughIntermediate h μ₀ μ₁ t η := by
    have hsub0 : dist μ₀ η ≤ t * dist μ₀ μ₁ + h := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set D : ℝ := Metric.diam (Set.univ : Set Y)
      have hD0 : 0 ≤ D := Metric.diam_nonneg
      -- Choose `L > 1` large enough that `D * √((C₀ + 1) / log L) < δ / 2`.
      let L : ℝ := Real.exp (4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 + 1)
      have hL_gt1 : 1 < L := Real.one_lt_exp_iff.mpr (by positivity)
      have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
      have hlogL : Real.log L = 4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 + 1 := Real.log_exp _
      have htail_bd : D * Real.sqrt ((C₀ + 1) / Real.log L) ≤ δ / 2 := by
        have h1 : (C₀ + 1) / Real.log L ≤ δ ^ 2 / (4 * (D + 1) ^ 2) := by
          rw [div_le_div_iff₀ (Real.log_pos hL_gt1) (by positivity)]
          have h2 : 4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 ≤ Real.log L := by linarith [hlogL]
          have h3 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp h2
          nlinarith
        calc D * Real.sqrt ((C₀ + 1) / Real.log L)
            ≤ (D + 1) * Real.sqrt (δ ^ 2 / (4 * (D + 1) ^ 2)) :=
              mul_le_mul (by linarith) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by positivity)
          _ = (D + 1) * (δ / (2 * (D + 1))) := by
              rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
                show (4 : ℝ) * (D + 1) ^ 2 = (2 * (D + 1)) ^ 2 by ring,
                Real.sqrt_sq (by positivity)]
          _ = δ / 2 := by field_simp [show (D + 1 : ℝ) ≠ 0 by positivity]
      -- For every `k`, bound `dist μ₀ (ηYn (ψ k))` via `pushback_wassersteinEDist_le`.
      have hstep_k : ∀ k : ℕ,
          dist μ₀ (ηYn (ψ k)) ≤
            t * dist μ₀ μ₁ + h_n (ψ k) +
              (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e (ψ k)).toReal + δ / 2 := by
        intro k
        set n := ψ k
        have := hXne n
        have hpb := pushback_wassersteinEDist_le (hf_n n) (hπ_n n) hC hμ₀_le (hac_ηn n) hL_pos
        have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
        have hfin_W : TauCeti.wassersteinEDist 2
            ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
            ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ∞ :=
          TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (μ₀n n) (ηn n)
        have hfin_S : (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
            {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
              (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
        dsimp only at hpb; rw [← hμ₀n_eq n] at hpb; change TauCeti.wassersteinEDist 2 ν₀ (ηY_meas n)
          ≤ _ at hpb; rw [← hηYn_eq n] at hpb
        have hfin_rhs :
            ENNReal.ofReal (Real.sqrt C) * ε_e n +
              TauCeti.wassersteinEDist 2 ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
                ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) +
              ENNReal.ofReal (Real.sqrt L) * ε_e n +
              ENNReal.ofReal D * (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
                {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                  (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S⟩
        have hreal := ENNReal.toReal_mono hfin_rhs hpb
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
          ENNReal.toReal_ofReal (Real.sqrt_nonneg L),
          ENNReal.toReal_ofReal hD0, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hreal
        have hmk := measure_rnDeriv_gt_le_of_boltzmannEntropy (hac_ηn n) hC₀_nn hL_gt1 (hEnt_unif n)
        have hmk_sq : D * Real.sqrt ((((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
            {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
              (M_n n).reference x}).toReal) ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmk) hD0).trans htail_bd
        have hmid_0 : dist (μ₀n n) (ηn n) ≤ t * dist (μ₀n n) (μ₁n n) + h_n n := (hmid_n n).1
        have hWn := hW_n_le n
        dsimp only [ν₀] at hreal
        rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def] at hmid_0
        rw [TauCeti.WassersteinSpace.dist_def] at hWn ⊢
        have hmul := mul_le_mul_of_nonneg_left hWn ht.1
        have hring : Real.sqrt C * (ε_e n).toReal + t * (2 * Real.sqrt C * (ε_e n).toReal) +
            Real.sqrt L * (ε_e n).toReal =
            (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e n).toReal := by ring
        linarith only [hreal, hmid_0, hmul, hmk_sq, hring]
      have hlim_lhs : Tendsto (fun k ↦ dist μ₀ (ηYn (ψ k))) atTop (𝓝 (dist μ₀ η)) :=
        (continuous_const.dist continuous_id).tendsto η |>.comp hη_lim
      have hlim_rhs : Tendsto (fun k ↦ t * dist μ₀ μ₁ + h_n (ψ k) +
          (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e (ψ k)).toReal + δ / 2) atTop
          (𝓝 (t * dist μ₀ μ₁ + h + 0 + δ / 2)) := by
        have h1 := (hh.comp hψ.tendsto_atTop).const_add (t * dist μ₀ μ₁)
        have h2 : Tendsto (fun k ↦ (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) *
            (ε_e (ψ k)).toReal) atTop (𝓝 0) := by
          simpa using (hε_real_lim.comp hψ.tendsto_atTop).const_mul _
        exact (h1.add h2).add_const (δ / 2)
      have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hstep_k)
      linarith
    have hsub1 : dist η μ₁ ≤ (1 - t) * dist μ₀ μ₁ + h := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set D : ℝ := Metric.diam (Set.univ : Set Y)
      have hD0 : 0 ≤ D := Metric.diam_nonneg
      let L : ℝ := Real.exp (4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 + 1)
      have hL_gt1 : 1 < L := Real.one_lt_exp_iff.mpr (by positivity)
      have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
      have hlogL : Real.log L = 4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 + 1 := Real.log_exp _
      have htail_bd : D * Real.sqrt ((C₀ + 1) / Real.log L) ≤ δ / 2 := by
        have h1 : (C₀ + 1) / Real.log L ≤ δ ^ 2 / (4 * (D + 1) ^ 2) := by
          rw [div_le_div_iff₀ (Real.log_pos hL_gt1) (by positivity)]
          have h2 : 4 * (D + 1) ^ 2 * (C₀ + 1) / δ ^ 2 ≤ Real.log L := by linarith [hlogL]
          have h3 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp h2
          nlinarith
        calc D * Real.sqrt ((C₀ + 1) / Real.log L)
            ≤ (D + 1) * Real.sqrt (δ ^ 2 / (4 * (D + 1) ^ 2)) :=
              mul_le_mul (by linarith) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by positivity)
          _ = (D + 1) * (δ / (2 * (D + 1))) := by
              rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
                show (4 : ℝ) * (D + 1) ^ 2 = (2 * (D + 1)) ^ 2 by ring,
                Real.sqrt_sq (by positivity)]
          _ = δ / 2 := by field_simp [show (D + 1 : ℝ) ≠ 0 by positivity]
      have hstep_k : ∀ k : ℕ,
          dist (ηYn (ψ k)) μ₁ ≤
            (1 - t) * dist μ₀ μ₁ + h_n (ψ k) +
              (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e (ψ k)).toReal + δ / 2 := by
        intro k
        set n := ψ k
        have := hXne n
        have hpb := pushback_wassersteinEDist_le (hf_n n) (hπ_n n) hC hμ₁_le (hac_ηn n) hL_pos
        have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
        have hfin_W : TauCeti.wassersteinEDist 2
            ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))
            ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ∞ :=
          TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (μ₁n n) (ηn n)
        have hfin_S : (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
            {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
              (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
        dsimp only at hpb; rw [← hμ₁n_eq n] at hpb; change TauCeti.wassersteinEDist 2 ν₁ (ηY_meas n)
          ≤ _ at hpb; rw [← hηYn_eq n] at hpb
        have hfin_rhs :
            ENNReal.ofReal (Real.sqrt C) * ε_e n +
              TauCeti.wassersteinEDist 2 ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))
                ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) +
              ENNReal.ofReal (Real.sqrt L) * ε_e n +
              ENNReal.ofReal D * (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
                {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                  (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S⟩
        have hreal := ENNReal.toReal_mono hfin_rhs hpb
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
          ENNReal.toReal_ofReal (Real.sqrt_nonneg L),
          ENNReal.toReal_ofReal hD0, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hreal
        have hmk := measure_rnDeriv_gt_le_of_boltzmannEntropy (hac_ηn n) hC₀_nn hL_gt1 (hEnt_unif n)
        have hmk_sq : D * Real.sqrt ((((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
            {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
              (M_n n).reference x}).toReal) ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmk) hD0).trans htail_bd
        have hmid_1 : dist (ηn n) (μ₁n n) ≤ (1 - t) * dist (μ₀n n) (μ₁n n) + h_n n := (hmid_n n).2
        have hWn := hW_n_le n
        dsimp only [ν₁] at hreal
        rw [dist_comm (ηYn n) μ₁, TauCeti.WassersteinSpace.dist_def]
        rw [dist_comm (ηn n) (μ₁n n), TauCeti.WassersteinSpace.dist_def,
          TauCeti.WassersteinSpace.dist_def] at hmid_1
        rw [TauCeti.WassersteinSpace.dist_def] at hWn
        have hmul := mul_le_mul_of_nonneg_left hWn (sub_nonneg.mpr ht.2)
        have hring : Real.sqrt C * (ε_e n).toReal + (1 - t) * (2 * Real.sqrt C * (ε_e n).toReal) +
            Real.sqrt L * (ε_e n).toReal =
            (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e n).toReal := by ring
        linarith only [hreal, hmid_1, hmul, hmk_sq, hring]
      have hlim_lhs : Tendsto (fun k ↦ dist (ηYn (ψ k)) μ₁) atTop (𝓝 (dist η μ₁)) :=
        (continuous_id.dist continuous_const).tendsto η |>.comp hη_lim
      have hlim_rhs : Tendsto (fun k ↦ (1 - t) * dist μ₀ μ₁ + h_n (ψ k) +
          (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e (ψ k)).toReal + δ / 2) atTop
          (𝓝 ((1 - t) * dist μ₀ μ₁ + h + 0 + δ / 2)) := by
        have h1 := (hh.comp hψ.tendsto_atTop).const_add ((1 - t) * dist μ₀ μ₁)
        have h2 : Tendsto (fun k ↦ (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) *
            (ε_e (ψ k)).toReal) atTop (𝓝 0) := by
          simpa using (hε_real_lim.comp hψ.tendsto_atTop).const_mul _
        exact (h1.add h2).add_const (δ / 2)
      have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hstep_k)
      linarith
    exact ⟨hsub0, hsub1⟩
  -- Pass Boltzmann entropy inequality to the limit via `lowerSemicontinuous_boltzmannEntropy`.
  have hlsc : LowerSemicontinuous fun μ : TauCeti.WassersteinSpace 2 Y ↦
      TauCeti.boltzmannEntropy m ((μ : ProbabilityMeasure Y) : Measure Y) := by
    obtain ⟨y₀⟩ := hYne
    have hint0 : Integrable (fun y : Y ↦ Real.exp (-(0 * dist y y₀ ^ (2 : ℝ≥0∞).toReal))) m := by
      simp
    exact TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy hint0
  have hEnt_lim : TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure Y) : Measure Y) ≤
      ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
      ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) := by
    have hcast_rhs : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
        ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) =
        (((1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) *
          (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) := by norm_cast
    rw [hcast_rhs]
    -- Show `∀ ε > 0`, eventually `Ent(ηYn (ψ k) | m) ≤ rhs + ε`.
    have hsub_le : ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k : ℕ in atTop,
          TauCeti.boltzmannEntropy m ((ηYn (ψ k) : ProbabilityMeasure Y) : Measure Y) ≤
            ((((1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) *
              (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2) + ε : ℝ) : EReal) := by
      intro ε hε
      have hbase : ∀ k, TauCeti.boltzmannEntropy m ((ηYn (ψ k) : ProbabilityMeasure Y) : Measure Y)
          ≤
          (((1 - t) * E₀ + t * E₁ - K_n (ψ k) / 2 * t * (1 - t) *
            (perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2 : ℝ) : EReal) :=
                by
        intro k
        refine (hEnt_push (ψ k)).trans ((hEnt_n (ψ k)).trans_eq ?_)
        norm_cast
      -- Show `limsup_k (-K_n (ψ k) / 2 * t * (1 - t) * d_n^2) ≤ -K / 2 * t * (1 - t) * d^2`.
      have hcurv_ev : ∀ᶠ k : ℕ in atTop,
          -(K_n (ψ k) / 2 * t * (1 - t) *
            (perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2) ≤
          -(K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2) + ε := by
        have hKψ : Tendsto (fun k ↦ K_n (ψ k)) atTop (𝓝 K) := hK.comp hψ.tendsto_atTop
        have hhψ : Tendsto (fun k ↦ h_n (ψ k)) atTop (𝓝 h) := hh.comp hψ.tendsto_atTop
        have hεψ : Tendsto (fun k ↦ (ε_e (ψ k)).toReal) atTop (𝓝 0) :=
          hε_real_lim.comp hψ.tendsto_atTop
        rcases lt_trichotomy K 0 with hKlt | rfl | hKgt
        · -- Case `K < 0`: eventually `K_n (ψ k) < 0` and
          -- `d_W^{-h_n} ≤ d_W^{-h} + 2√C ε_n + |h_n - h|`.
          have hKneg : ∀ᶠ k in atTop, K_n (ψ k) < 0 := hKψ.eventually (Iio_mem_nhds hKlt)
          set dY := perturbedWassersteinMinus h ν₀ ν₁
          have hdY_nn : 0 ≤ dY := perturbedWassersteinMinus_nonneg h ν₀ ν₁
          let ub : ℕ → ℝ := fun k ↦
            -(K_n (ψ k) / 2 * t * (1 - t) *
              (dY + 2 * Real.sqrt C * (ε_e (ψ k)).toReal + |h_n (ψ k) - h|) ^ 2)
          have hub_lim : Tendsto ub atTop (𝓝 (-(K / 2 * t * (1 - t) * dY ^ 2))) := by
            have hd_lim : Tendsto (fun k ↦ dY + 2 * Real.sqrt C * (ε_e (ψ k)).toReal +
                |h_n (ψ k) - h|) atTop (𝓝 dY) := by
              have h1 : Tendsto (fun k ↦ 2 * Real.sqrt C * (ε_e (ψ k)).toReal) atTop (𝓝 0) := by
                simpa using hεψ.const_mul (2 * Real.sqrt C)
              have h2 : Tendsto (fun k ↦ |h_n (ψ k) - h|) atTop (𝓝 0) := by
                simpa using (hhψ.sub_const h).abs
              simpa using (tendsto_const_nhds.add h1).add h2
            exact ((((hKψ.div_const 2).mul_const t).mul_const (1 - t)).mul (hd_lim.pow 2)).neg
          filter_upwards [hKneg, hub_lim.eventually (Iio_mem_nhds (by linarith :
            -(K / 2 * t * (1 - t) * dY ^ 2) < -(K / 2 * t * (1 - t) * dY ^ 2) +
              ε))] with k hk_neg hk_ub
          have hsign_n : perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) =
              perturbedWassersteinMinus (h_n (ψ k))
                ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) := by
            simp only [perturbedWassersteinSigned, not_le.mpr hk_neg, ↓reduceIte]
          have hsign : perturbedWassersteinSigned K h ν₀ ν₁ = dY := by
            simp only [perturbedWassersteinSigned, not_le.mpr hKlt, ↓reduceIte]; rfl
          rw [hsign_n, hsign]
          have hcmp := perturbedWassersteinEDistMinus_le_of_metricCoupling
            (hf_n (ψ k)) (hγ₀n (ψ k)) (hγ₁n (ψ k)) h (h_n (ψ k))
          have hcmp2 := hcmp.trans (add_le_add (add_le_add
            (add_le_add le_rfl (hc₀n (ψ k))) (hc₁n (ψ k))) le_rfl)
          have hfin_ε : ε_e (ψ k) ≠ ∞ := (hε_lt (ψ k)).trans_le le_top |>.ne
          have hfin_dY : perturbedWassersteinEDistMinus h ν₀ ν₁ ≠ ∞ :=
            perturbedWassersteinEDistMinus_ne_top hh0 μ₀ μ₁
          have hfin_rhs : perturbedWassersteinEDistMinus h ν₀ ν₁ +
              ENNReal.ofReal (Real.sqrt C) * ε_e (ψ k) +
              ENNReal.ofReal (Real.sqrt C) * ε_e (ψ k) +
              ENNReal.ofReal |h_n (ψ k) - h| ≠ ∞ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨hfin_dY, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩, ENNReal.ofReal_ne_top⟩
          have hreal := ENNReal.toReal_mono hfin_rhs hcmp2
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨hfin_dY, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩) ENNReal.ofReal_ne_top,
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr
                ⟨hfin_dY, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_add hfin_dY (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
            ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
          have hdm_le : perturbedWassersteinMinus (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) ≤
              dY + 2 * Real.sqrt C * (ε_e (ψ k)).toReal + |h_n (ψ k) - h| := by
            dsimp only [dY] at hreal ⊢; unfold perturbedWassersteinMinus; linarith
          have hsq := pow_le_pow_left₀ (perturbedWassersteinMinus_nonneg _ _ _) hdm_le 2
          have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have hle_ub : -(K_n (ψ k) / 2 * t * (1 - t) *
              (perturbedWassersteinMinus (h_n (ψ k))
                ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2) ≤ ub k := by
            dsimp [ub]
            have hc_nn : 0 ≤ -(K_n (ψ k)) / 2 * t * (1 - t) :=
              mul_nonneg (mul_nonneg (div_nonneg (neg_nonneg.mpr hk_neg.le) zero_le_two) ht.1)
                (sub_nonneg.mpr ht.2)
            have hmul := mul_le_mul_of_nonneg_left hsq hc_nn
            linarith only [hmul]
          exact hle_ub.trans hk_ub.le
        · -- Case `K = 0`: `K_n (ψ k) → 0` and `d_n ≤ B_W` uniformly!
          have hlim0 : Tendsto (fun k ↦ |K_n (ψ k)| / 2 * B_W ^ 2) atTop (𝓝 0) := by
            simpa using (hKψ.abs.div_const 2).mul_const (B_W ^ 2)
          filter_upwards [hlim0.eventually (Iio_mem_nhds hε)] with k hk
          simp only [zero_div, zero_mul, neg_zero, zero_add]
          have hd_le : perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) ≤ B_W := by
            have hW_b : dist (μ₀n (ψ k)) (μ₁n (ψ k)) ≤ dist μ₀ μ₁ + 2 * Real.sqrt C * B_ε :=
              (hW_n_le (ψ k)).trans (by nlinarith [hBε (ψ k), Real.sqrt_nonneg C])
            unfold perturbedWassersteinSigned
            split_ifs
            · have hpl : perturbedWassersteinPlus (h_n (ψ k))
                  ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                  ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) ≤
                  dist (μ₀n (ψ k)) (μ₁n (ψ k)) := by
                simpa only [TauCeti.WassersteinSpace.dist_def]
                  using perturbedWassersteinPlus_le (hh_nn (ψ k)) (μ₀n (ψ k)) (μ₁n (ψ k))
              linarith [hBh_nn]
            · have hmn : perturbedWassersteinMinus (h_n (ψ k))
                  ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                  ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) ≤
                  dist (μ₀n (ψ k)) (μ₁n (ψ k)) + h_n (ψ k) := by
                simpa only [TauCeti.WassersteinSpace.dist_def]
                  using perturbedWassersteinMinus_le_add (hh_nn (ψ k)) (μ₀n (ψ k)) (μ₁n (ψ k))
              linarith [hBh (ψ k)]
          have hd_nn : 0 ≤ perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) := by
            unfold perturbedWassersteinSigned; split_ifs <;> exact ENNReal.toReal_nonneg
          have ht_prod : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
          have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have hsq := pow_le_pow_left₀ hd_nn hd_le 2
          have h1 : -(K_n (ψ k) / 2 * t * (1 - t) *
              (perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2) ≤
              |K_n (ψ k)| / 2 * B_W ^ 2 := by
            have hkn : -K_n (ψ k) ≤ |K_n (ψ k)| := neg_le_abs _
            have : (-K_n (ψ k)) / 2 * (t * (1 - t)) *
                (perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
                ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2 ≤
                |K_n (ψ k)| / 2 * 1 * B_W ^ 2 := by
              rcases le_or_gt 0 (-K_n (ψ k)) with h0 | h0
              · have hs1 : (-K_n (ψ k)) / 2 * (t * (1 - t)) ≤ |K_n (ψ k)| / 2 * 1 := by nlinarith
                exact mul_le_mul hs1 hsq (sq_nonneg _) (by positivity)
              · exact (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_nn) (sq_nonneg _)).trans
                  (by positivity)
            linarith
          exact h1.trans hk.le
        · -- Case `K > 0`: eventually `K_n (ψ k) > 0` and
          -- `d_W^{+h} ≤ d_W^{+h_n} + 2√C ε_n + |h_n - h|`.
          have hKpos : ∀ᶠ k in atTop, 0 < K_n (ψ k) := hKψ.eventually (Ioi_mem_nhds hKgt)
          set dY := perturbedWassersteinPlus h ν₀ ν₁
          have hdY_nn : 0 ≤ dY := perturbedWassersteinPlus_nonneg h ν₀ ν₁
          let lb : ℕ → ℝ := fun k ↦
            max 0 (dY - (2 * Real.sqrt C * (ε_e (ψ k)).toReal + |h_n (ψ k) - h|))
          have hlb_lim : Tendsto (fun k ↦ -(K_n (ψ k) / 2 * t * (1 - t) * (lb k) ^ 2)) atTop
              (𝓝 (-(K / 2 * t * (1 - t) * dY ^ 2))) := by
            have h1 : Tendsto (fun k ↦ 2 * Real.sqrt C * (ε_e (ψ k)).toReal + |h_n (ψ k) - h|)
                atTop (𝓝 0) := by
              have ha : Tendsto (fun k ↦ 2 * Real.sqrt C * (ε_e (ψ k)).toReal) atTop (𝓝 0) := by
                simpa using hεψ.const_mul (2 * Real.sqrt C)
              have hb : Tendsto (fun k ↦ |h_n (ψ k) - h|) atTop (𝓝 0) := by
                simpa using (hhψ.sub_const h).abs
              simpa using ha.add hb
            have h2 : Tendsto lb atTop (𝓝 (max 0 dY)) :=
              tendsto_const_nhds.max (by simpa using tendsto_const_nhds.sub h1)
            rw [max_eq_right hdY_nn] at h2
            exact ((((hKψ.div_const 2).mul_const t).mul_const (1 - t)).mul (h2.pow 2)).neg
          filter_upwards [hKpos, hlb_lim.eventually (Iio_mem_nhds (by linarith :
            -(K / 2 * t * (1 - t) * dY ^ 2) < -(K / 2 * t * (1 - t) * dY ^ 2) +
              ε))] with k hk_pos hk_lb
          have hsign_n : perturbedWassersteinSigned (K_n (ψ k)) (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) =
              perturbedWassersteinPlus (h_n (ψ k))
                ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) := by
            simp only [perturbedWassersteinSigned, hk_pos.le, ↓reduceIte]
          have hsign : perturbedWassersteinSigned K h ν₀ ν₁ = dY := by
            simp only [perturbedWassersteinSigned, hKgt.le, ↓reduceIte]; rfl
          rw [hsign_n, hsign]
          have hcmp := perturbedWassersteinEDistPlus_le_of_metricCoupling
            (hf_n (ψ k)) (hγ₀n (ψ k)) (hγ₁n (ψ k)) h (h_n (ψ k))
          have hcmp2 := hcmp.trans (add_le_add (add_le_add
            (add_le_add le_rfl (hc₀n (ψ k))) (hc₁n (ψ k))) le_rfl)
          have hfin_ε : ε_e (ψ k) ≠ ∞ := (hε_lt (ψ k)).trans_le le_top |>.ne
          have hfin_dX : perturbedWassersteinEDistPlus (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) ≠ ∞ :=
            perturbedWassersteinEDistPlus_ne_top (hh_nn (ψ k)) (μ₀n (ψ k)) (μ₁n (ψ k))
          have hfin_rhs : perturbedWassersteinEDistPlus (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) +
              ENNReal.ofReal (Real.sqrt C) * ε_e (ψ k) +
              ENNReal.ofReal (Real.sqrt C) * ε_e (ψ k) +
              ENNReal.ofReal |h_n (ψ k) - h| ≠ ∞ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨hfin_dX, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩, ENNReal.ofReal_ne_top⟩
          have hreal := ENNReal.toReal_mono hfin_rhs hcmp2
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨hfin_dX, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩) ENNReal.ofReal_ne_top,
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr
                ⟨hfin_dX, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_add hfin_dX (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
            ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
          have hlb_le : lb k ≤ perturbedWassersteinPlus (h_n (ψ k))
              ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
              ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k))) := by
            refine max_le (perturbedWassersteinPlus_nonneg _ _ _) ?_
            dsimp only [dY] at hreal ⊢; unfold perturbedWassersteinPlus; linarith
          have hsq := pow_le_pow_left₀ (le_max_left 0 _) hlb_le 2
          have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have hle_lb : -(K_n (ψ k) / 2 * t * (1 - t) *
              (perturbedWassersteinPlus (h_n (ψ k))
                ((μ₀n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))
                ((μ₁n (ψ k) : ProbabilityMeasure (X (ψ k))) : Measure (X (ψ k)))) ^ 2) ≤
              -(K_n (ψ k) / 2 * t * (1 - t) * (lb k) ^ 2) := by
            have hc_nn : 0 ≤ K_n (ψ k) / 2 * t * (1 - t) :=
              mul_nonneg (mul_nonneg (div_nonneg hk_pos.le zero_le_two) ht.1) (sub_nonneg.mpr ht.2)
            exact neg_le_neg (mul_le_mul_of_nonneg_left hsq hc_nn)
          exact hle_lb.trans hk_lb.le
      filter_upwards [hcurv_ev] with k hk
      refine (hbase k).trans (EReal.coe_le_coe_iff.mpr ?_)
      linarith only [hk]
    -- Conclude via LSC of `boltzmannEntropy`.
    set R_val : ℝ := (1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) *
      (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2
    have hne_top_η : TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure Y) : Measure Y) ≤
        (R_val : EReal) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hRy, hy_lt⟩ := EReal.exists_between_coe_real hlt
      have hy_gt : R_val < y := EReal.coe_lt_coe_iff.mp hRy
      set ε := (y - R_val) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hev_lsc : ∀ᶠ k in atTop,
          (y : EReal) < TauCeti.boltzmannEntropy m ((ηYn (ψ k) : ProbabilityMeasure Y) : Measure
            Y) :=
        hη_lim.eventually (hlsc η y hy_lt)
      obtain ⟨k, h1, h2⟩ := (hev_lsc.and (hsub_le ε hε)).exists
      have h3 : (y : EReal) < ((R_val + ε : ℝ) : EReal) := h1.trans_le h2
      rw [EReal.coe_lt_coe_iff] at h3
      dsimp only [ε] at h3; linarith
    exact hne_top_η
  have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ m := by
    by_contra hnac
    have htop := TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac
    rw [htop] at hEnt_lim
    have hne : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
        ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) ≠ ⊤ := by
      have : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
          ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) =
          (((1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) *
            (perturbedWassersteinSigned K h ν₀ ν₁) ^ 2 : ℝ) : EReal) := by norm_cast
      rw [this]; exact EReal.coe_ne_top _
    exact hne (top_le_iff.mp hEnt_lim)
  rw [← hE₀_eq, ← hE₁_eq] at hEnt_lim
  exact ⟨η, hac_η, hmid_lim, hEnt_lim⟩

/-- **General Sturm $\mathbb{D}$-Limit Stability for `RoughCurv`** (V7 Theorem 6 `thm:BS_Stability`,
Bonciocat–Sturm 2009 Thm. 4.9): compact metric probability spaces converging in
`TauCeti.sturmEDist 2` with `h_n → h`, `K_n → K` preserve `RoughCurv`. -/
-- tier: T2
theorem thm_BS_sturm_limit_stability_roughCurv
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n : ℕ → ℝ} {h K : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n)
    (hD : Tendsto (fun n ↦ TauCeti.sturmEDist 2 (M_n n).reference M.reference) atTop (𝓝 0))
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    (hCurv_n : ∀ n, RoughCurv (M_n n) (h_n n) (K_n n)) :
    RoughCurv M h K := by
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0); ⟨x⟩
  have hXne : ∀ n, Nonempty (X n) := fun n ↦
    let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : (M_n n).reference Set.univ ≠ 0); ⟨x⟩
  have hh0 : 0 ≤ h := ge_of_tendsto hh (.of_forall hh_nn)
  set m := M.reference
  -- Extract metric couplings `f_n` and measure couplings `π_n` with `‖f_n‖_{L²(π_n)} ≤ ε_n → 0`.
  have hex_cpl : ∀ n : ℕ, ∃ (f : X n → Y → ℝ≥0∞) (π : Measure (X n × Y)),
      TauCeti.IsMetricCoupling f ∧ TauCeti.IsCoupling π (M_n n).reference m ∧
      eLpNorm (fun z : X n × Y ↦ f z.1 z.2) 2 π <
        TauCeti.sturmEDist 2 (M_n n).reference m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hlt : TauCeti.sturmEDist 2 (M_n n).reference m <
        TauCeti.sturmEDist 2 (M_n n).reference m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hfin : TauCeti.sturmEDist 2 (M_n n).reference m ≠ ∞ :=
        TauCeti.sturmEDist_ne_top (TauCeti.hasFiniteMoment_of_boundedSpace _)
          (TauCeti.hasFiniteMoment_of_boundedSpace _)
      exact ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨f, hf, π, hπ, hlt'⟩ := TauCeti.sturmEDist_lt_iff.mp hlt
    exact ⟨f, π, hf, hπ, hlt'⟩
  choose f_n π_n hf_n hπ_n hε_lt using hex_cpl
  let : Nonempty Y := hYne
  let : ∀ n, Nonempty (X n) := hXne
  let : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure ((π_n n).map Prod.swap) := fun n ↦
    (TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)).isProbabilityMeasure
  let ε_e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)
  have hε_lim : Tendsto ε_e atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      (fun n ↦ (hε_lt n).le)
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using hD.add h1
  have hε_real_lim : Tendsto (fun n ↦ (ε_e n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hε_lim
  -- Step 1: Prove `RoughCurv` conclusion for bounded-density `μ₀, μ₁`.
  have hstep_bdd : ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y⦄ {C : ℝ}, 0 < C →
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • m →
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • m →
      TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≠ ⊤ →
      TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≠ ⊤ →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 Y,
          ((η : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
          IsRoughIntermediate h μ₀ μ₁ t η ∧
          TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure Y) : Measure Y) ≤
            ((1 - t : ℝ) : EReal) *
              TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure Y) : Measure Y) +
            ((t : ℝ) : EReal) *
              TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure Y) : Measure Y) -
            ((K / 2 * t * (1 - t) *
              (perturbedWassersteinSigned K h ((μ₀ : ProbabilityMeasure Y) : Measure Y)
                ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) :=
    fun ⦃μ₀ μ₁⦄ {C} hC h0 h1 hE0 hE1 t ht ↦
      roughCurv_limit_step_bdd M_n M hh_nn hh hK hCurv_n hf_n hπ_n hε_lt hε_lim
        hC h0 h1 hE0 hE1 t ht
  -- Step 2: General `μ₀, μ₁ ≪ m` with finite entropy via bounded-density truncation.
  intro μ₀ μ₁ hac₀ hac₁ _ _ hE₀ hE₁ t ht
  obtain ⟨μ₀s, C₀s, hC₀_pos, hμ₀s_le, hμ₀_lim, -, hEnt₀_lim⟩ :=
    exists_boundedDensity_approx m μ₀ hac₀
  obtain ⟨μ₁s, C₁s, hC₁_pos, hμ₁s_le, hμ₁_lim, -, hEnt₁_lim⟩ :=
    exists_boundedDensity_approx m μ₁ hac₁
  have hE₀s_lim := hEnt₀_lim hE₀
  have hE₁s_lim := hEnt₁_lim hE₁
  have hE₀_ne_top : ∀ k, TauCeti.boltzmannEntropy m ((μ₀s k : ProbabilityMeasure Y) : Measure Y) ≠
      ⊤ := by
    intro k
    have hle : ((μ₀s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal (C₀s k) • m :=
      hμ₀s_le k
    have hac_k : ((μ₀s k : ProbabilityMeasure Y) : Measure Y) ≪ m :=
      ac_of_le_smul hle
    have hkl : InformationTheory.klDiv ((μ₀s k : ProbabilityMeasure Y) : Measure Y) m ≠ ∞ := by
      rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac_k]
      have hbd : ∀ᵐ y ∂m, ENNReal.ofReal (InformationTheory.klFun
          ((((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal)) ≤
          ENNReal.ofReal (C₀s k * |Real.log (C₀s k)| + C₀s k + 1) := by
        have hae : ∀ᵐ y ∂m, ((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ≤
            ENNReal.ofReal (C₀s k) :=
          rnDeriv_le_of_le_smul hle
        filter_upwards [hae] with y hy
        have hr_le : (((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal ≤ C₀s k := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
          rwa [ENNReal.toReal_ofReal (hC₀_pos k).le] at this
        set r := (((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal
        refine ENNReal.ofReal_le_ofReal ?_
        have hkl_def : InformationTheory.klFun r = r * Real.log r - r + 1 := by
          rw [InformationTheory.klFun_apply]; ring
        have h1 : r * Real.log r ≤ C₀s k * |Real.log (C₀s k)| := by
          rcases (show 0 ≤ r from ENNReal.toReal_nonneg).eq_or_lt
            with h0 | hpos
          · rw [← h0, zero_mul]; exact mul_nonneg (hC₀_pos k).le (abs_nonneg _)
          · have hlog := Real.log_le_log hpos hr_le
            calc r * Real.log r ≤ r * Real.log (C₀s k) := mul_le_mul_of_nonneg_left hlog hpos.le
              _ ≤ r * |Real.log (C₀s k)| := mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
              _ ≤ C₀s k * |Real.log (C₀s k)| := mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
        linarith [ENNReal.toReal_nonneg (a := ((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m
          y),
          hC₀_pos k]
      exact ((lintegral_mono_ae hbd).trans_eq (by rw [lintegral_const, measure_univ,
        mul_one])).trans_lt
        ENNReal.ofReal_lt_top |>.ne
    intro htop
    have := TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq
      (μ := ((μ₀s k : ProbabilityMeasure Y) : Measure Y)) (m := m) (by simp)
    rw [htop, EReal.coe_ennreal_eq_top_iff] at this
    exact hkl this
  have hE₁_ne_top : ∀ k, TauCeti.boltzmannEntropy m ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ≠
      ⊤ := by
    intro k
    have hle : ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal (C₁s k) • m :=
      hμ₁s_le k
    have hac_k : ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ≪ m :=
      ac_of_le_smul hle
    have hkl : InformationTheory.klDiv ((μ₁s k : ProbabilityMeasure Y) : Measure Y) m ≠ ∞ := by
      rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac_k]
      have hbd : ∀ᵐ y ∂m, ENNReal.ofReal (InformationTheory.klFun
          ((((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal)) ≤
          ENNReal.ofReal (C₁s k * |Real.log (C₁s k)| + C₁s k + 1) := by
        have hae : ∀ᵐ y ∂m, ((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ≤
            ENNReal.ofReal (C₁s k) :=
          rnDeriv_le_of_le_smul hle
        filter_upwards [hae] with y hy
        have hr_le : (((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal ≤ C₁s k := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
          rwa [ENNReal.toReal_ofReal (hC₁_pos k).le] at this
        set r := (((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal
        refine ENNReal.ofReal_le_ofReal ?_
        have hkl_def : InformationTheory.klFun r = r * Real.log r - r + 1 := by
          rw [InformationTheory.klFun_apply]; ring
        have h1 : r * Real.log r ≤ C₁s k * |Real.log (C₁s k)| := by
          rcases (show 0 ≤ r from ENNReal.toReal_nonneg).eq_or_lt
            with h0 | hpos
          · rw [← h0, zero_mul]; exact mul_nonneg (hC₁_pos k).le (abs_nonneg _)
          · have hlog := Real.log_le_log hpos hr_le
            calc r * Real.log r ≤ r * Real.log (C₁s k) := mul_le_mul_of_nonneg_left hlog hpos.le
              _ ≤ r * |Real.log (C₁s k)| := mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
              _ ≤ C₁s k * |Real.log (C₁s k)| := mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
        linarith [ENNReal.toReal_nonneg (a := ((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m
          y),
          hC₁_pos k]
      exact ((lintegral_mono_ae hbd).trans_eq (by rw [lintegral_const, measure_univ,
        mul_one])).trans_lt
        ENNReal.ofReal_lt_top |>.ne
    intro htop
    have := TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq
      (μ := ((μ₁s k : ProbabilityMeasure Y) : Measure Y)) (m := m) (by simp)
    rw [htop, EReal.coe_ennreal_eq_top_iff] at this
    exact hkl this
  have hex_ηk : ∀ k, ∃ ηk : TauCeti.WassersteinSpace 2 Y,
      ((ηk : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
      IsRoughIntermediate h (μ₀s k) (μ₁s k) t ηk ∧
      TauCeti.boltzmannEntropy m ((ηk : ProbabilityMeasure Y) : Measure Y) ≤
        ((1 - t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy m ((μ₀s k : ProbabilityMeasure Y) : Measure Y) +
        ((t : ℝ) : EReal) *
          TauCeti.boltzmannEntropy m ((μ₁s k : ProbabilityMeasure Y) : Measure Y) -
        ((K / 2 * t * (1 - t) *
          (perturbedWassersteinSigned K h
            ((μ₀s k : ProbabilityMeasure Y) : Measure Y)
            ((μ₁s k : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) := by
    intro k
    set Ck := max (C₀s k) (C₁s k)
    have hCk : 0 < Ck := lt_of_lt_of_le (hC₀_pos k) (le_max_left _ _)
    have h0k : ((μ₀s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal Ck • m :=
      (hμ₀s_le k).trans (smul_measure_mono_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) m)
    have h1k : ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal Ck • m :=
      (hμ₁s_le k).trans (smul_measure_mono_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) m)
    exact hstep_bdd hCk h0k h1k (hE₀_ne_top k) (hE₁_ne_top k) t ht
  choose ηk _ hmid_k hEnt_k using hex_ηk
  obtain ⟨η, -, ψ, hψ, hη_lim⟩ :=
    (isCompact_univ_wassersteinSpace_two_compact (Y := Y)).tendsto_subseq
      (x := ηk) (fun _ ↦ mem_univ _)
  have hμ₀ψ := hμ₀_lim.comp hψ.tendsto_atTop
  have hμ₁ψ := hμ₁_lim.comp hψ.tendsto_atTop
  have hmid : IsRoughIntermediate h μ₀ μ₁ t η := by
    constructor
    · exact le_of_tendsto_of_tendsto (hμ₀ψ.dist hη_lim)
        (((hμ₀ψ.dist hμ₁ψ).const_mul t).add_const h) (.of_forall fun j ↦ (hmid_k (ψ j)).1)
    · exact le_of_tendsto_of_tendsto (hη_lim.dist hμ₁ψ)
        (((hμ₀ψ.dist hμ₁ψ).const_mul (1 - t)).add_const h) (.of_forall fun j ↦ (hmid_k (ψ j)).2)
  have hd_signed_lim : Tendsto
      (fun j ↦ perturbedWassersteinSigned K h
        ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)
        ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y))
      atTop (𝓝 (perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 := (Metric.tendsto_nhds.mp hμ₀ψ (ε / 2) (half_pos hε))
    have h1 := (Metric.tendsto_nhds.mp hμ₁ψ (ε / 2) (half_pos hε))
    filter_upwards [h0, h1] with j hj0 hj1
    dsimp only [Function.comp_apply] at hj0 hj1
    rw [Real.dist_eq]
    unfold perturbedWassersteinSigned
    split_ifs
    · exact (perturbedWassersteinPlus_sub_le_wasserstein h hh0 _ _ _ _).trans_lt (by linarith)
    · exact (perturbedWassersteinMinus_sub_le_wasserstein h hh0 _ _ _ _).trans_lt (by linarith)
  have hE₀_bot : TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  have hE₁_bot : TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  set E₀ : ℝ := (TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure Y) : Measure Y)).toReal
  set E₁ : ℝ := (TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure Y) : Measure Y)).toReal
  have hE₀_eq : TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure Y) : Measure Y) =
      (E₀ : EReal) :=
    (EReal.coe_toReal hE₀ hE₀_bot).symm
  have hE₁_eq : TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure Y) : Measure Y) =
      (E₁ : EReal) :=
    (EReal.coe_toReal hE₁ hE₁_bot).symm
  have hE₀s_real : Tendsto (fun j ↦ (TauCeti.boltzmannEntropy m
      ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal) atTop (𝓝 E₀) := by
    have h1 := hE₀s_lim.comp hψ.tendsto_atTop
    rw [hE₀_eq] at h1
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top E₀) (EReal.coe_ne_bot E₀)).comp h1
  have hE₁s_real : Tendsto (fun j ↦ (TauCeti.boltzmannEntropy m
      ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal) atTop (𝓝 E₁) := by
    have h1 := hE₁s_lim.comp hψ.tendsto_atTop
    rw [hE₁_eq] at h1
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top E₁) (EReal.coe_ne_bot E₁)).comp h1
  set R_lim : ℝ := (1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) *
    (perturbedWassersteinSigned K h ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2
  have hR_lim : Tendsto (fun j ↦
      (1 - t) * (TauCeti.boltzmannEntropy m ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal
        +
      t * (TauCeti.boltzmannEntropy m ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal -
      K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h
        ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)
        ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)) ^ 2) atTop (𝓝 R_lim) :=
    ((hE₀s_real.const_mul (1 - t)).add (hE₁s_real.const_mul t)).sub
      ((hd_signed_lim.pow 2).const_mul (K / 2 * t * (1 - t)))
  have hlsc : LowerSemicontinuous fun μ : TauCeti.WassersteinSpace 2 Y ↦
      TauCeti.boltzmannEntropy m ((μ : ProbabilityMeasure Y) : Measure Y) := by
    obtain ⟨y₀⟩ := hYne
    exact TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy
      (a := 0) (x₀ := y₀) (by simp)
  have hEnt_η : TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure Y) : Measure Y) ≤
      (R_lim : EReal) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hRy, hy_lt⟩ := EReal.exists_between_coe_real hlt
    have hy_gt : R_lim < y := EReal.coe_lt_coe_iff.mp hRy
    have hev1 : ∀ᶠ j in atTop,
        (y : EReal) < TauCeti.boltzmannEntropy m ((ηk (ψ j) : ProbabilityMeasure Y) : Measure Y) :=
      hη_lim.eventually (hlsc η y hy_lt)
    have hev2 := hR_lim.eventually (Iio_mem_nhds hy_gt)
    obtain ⟨j, h1, h2⟩ := (hev1.and hev2).exists
    have hEk := hEnt_k (ψ j)
    rw [← EReal.coe_toReal (hE₀_ne_top (ψ j)) TauCeti.boltzmannEntropy_ne_bot,
      ← EReal.coe_toReal (hE₁_ne_top (ψ j)) TauCeti.boltzmannEntropy_ne_bot] at hEk
    have hcast : ((1 - t : ℝ) : EReal) *
        ((TauCeti.boltzmannEntropy m ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal :
          EReal) +
        ((t : ℝ) : EReal) *
        ((TauCeti.boltzmannEntropy m ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal :
          EReal) -
        ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h
          ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)
          ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) =
        (((1 - t) * (TauCeti.boltzmannEntropy m ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure
          Y)).toReal +
          t * (TauCeti.boltzmannEntropy m ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)).toReal -
          K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h
            ((μ₀s (ψ j) : ProbabilityMeasure Y) : Measure Y)
            ((μ₁s (ψ j) : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) := by norm_cast
    rw [hcast] at hEk
    have h3 := h1.trans_le hEk
    rw [EReal.coe_lt_coe_iff] at h3
    linarith
  have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ m := by
    by_contra hnac
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac] at hEnt_η
    exact EReal.coe_ne_top R_lim (top_le_iff.mp hEnt_η)
  refine ⟨η, hac_η, isCompact_univ.isBounded.subset (subset_univ _), hmid, ?_⟩
  rw [hE₀_eq, hE₁_eq]
  have hcast : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + ((t : ℝ) : EReal) * (E₁ : EReal) -
      ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) = (R_lim : EReal) := by
    dsimp only [R_lim]; norm_cast
  rwa [hcast]

/-! #### Auxiliary continuity/LSC of truncated `distortionTau` for `RoughCD` stability -/

/-- For `1 < N'`, `s ∈ (0, 1)`, and `0 < M`, the clamped distortion coefficient
`(K, θ) ↦ (min (ENNReal.ofReal M) (distortionTau K N' s θ)).toReal` is continuous on `ℝ × ℝ`. -/
-- tier: T2
private theorem continuous_clamped_distortionTau {N' s M : ℝ} (hN' : 1 < N')
    (hs0 : 0 < s) (hs1 : s < 1) (_hM : 0 < M) :
    Continuous fun p : ℝ × ℝ ↦
      (min (ENNReal.ofReal M) (TauCeti.distortionTau p.1 N' s p.2)).toReal := by
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hNm1 : 0 < N' - 1 := sub_pos.mpr hN'
  have hp1 : 0 < 1 - 1 / N' := sub_pos.mpr ((div_lt_one hN'0).mpr hN')
  -- Define `f(D) = (min (ofReal M) (s^{1/N'} * sigmaOf(s, D)^{1 - 1/N'})).toReal` on `D : ℝ`.
  -- Show `D ↦ min (ofReal M) (distortionTau ...)` factors continuously through `D = K θ² / (N' -
  -- 1)`.
  let g : ℝ → ℝ≥0∞ := fun D ↦
    if Real.pi ^ 2 ≤ D then ⊤
    else if 0 < D then
      ENNReal.ofReal (s ^ (1 / N') * (Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D)) ^ (1 -
        1 / N'))
    else if D = 0 then ENNReal.ofReal s
    else ENNReal.ofReal (s ^ (1 / N') *
      (Real.sinh (s * Real.sqrt (-D)) / Real.sinh (Real.sqrt (-D))) ^ (1 - 1 / N'))
  have hfactor : ∀ p : ℝ × ℝ,
      TauCeti.distortionTau p.1 N' s p.2 = g (p.1 * p.2 ^ 2 / (N' - 1)) := fun p ↦ by
    set D := p.1 * p.2 ^ 2 / (N' - 1)
    by_cases hpi : Real.pi ^ 2 ≤ D
    · have hle : (N' - 1) * Real.pi ^ 2 ≤ p.1 * p.2 ^ 2 := by
        have := (le_div_iff₀ hNm1).mp hpi; linarith
      rw [TauCeti.distortionTau_eq_top_of_le hN' hle]
      simp [g, hpi]
    · push Not at hpi
      have hlt : p.1 * p.2 ^ 2 < (N' - 1) * Real.pi ^ 2 := by
        have := (div_lt_iff₀ hNm1).mp hpi; linarith
      rw [TauCeti.distortionTau_of_one_lt hN' hlt]
      dsimp only [g]
      simp only [not_le.mpr hpi, ↓reduceIte]
      rcases lt_trichotomy D 0 with hDlt | hD0 | hDgt
      · simp only [hDlt.not_gt, hDlt.ne, ↓reduceIte]
        have hKθ : p.1 * p.2 ^ 2 < 0 := by
          have := (div_lt_iff₀ hNm1).mp hDlt; linarith
        rw [TauCeti.distortionSigma_of_neg hNm1 hKθ,
          ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
            (Real.sinh_nonneg_iff.mpr (by positivity))) hp1.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
      · simp only [hD0, lt_irrefl, ↓reduceIte]
        have hKθ : p.1 * p.2 ^ 2 = 0 := (div_eq_zero_iff.mp hD0).resolve_right hNm1.ne'
        rcases mul_eq_zero.mp hKθ with hK0 | hθ0
        · rw [hK0, TauCeti.distortionSigma_zero_left,
            ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
            show 1 / N' + (1 - 1 / N') = 1 by ring, ENNReal.rpow_one]
        · rw [sq_eq_zero_iff.mp hθ0, TauCeti.distortionSigma_zero_right,
            ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
            show 1 / N' + (1 - 1 / N') = 1 by ring, ENNReal.rpow_one]
      · simp only [hDgt, ↓reduceIte]
        have hKθ : 0 < p.1 * p.2 ^ 2 := by
          have := (lt_div_iff₀ hNm1).mp hDgt; linarith
        rw [TauCeti.distortionSigma_of_pos hKθ hlt]
        have hsin_pos : 0 < Real.sin (Real.sqrt D) :=
          Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hDgt) ((Real.sqrt_lt' Real.pi_pos).mpr
            hpi)
        have hsin_s : 0 ≤ Real.sin (s * Real.sqrt D) :=
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 (Real.sqrt_pos.mpr hDgt))
            ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hDgt) hs1).trans
              ((Real.sqrt_lt' Real.pi_pos).mpr hpi))).le
        rw [ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hsin_s hsin_pos.le) hp1.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
  simp_rw [hfactor]
  have hD_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2 / (N' - 1) := by fun_prop
  suffices hgc : Continuous fun D : ℝ ↦ (min (ENNReal.ofReal M) (g D)).toReal from hgc.comp hD_cont
  -- Prove continuity of `D ↦ (min (ofReal M) (g D)).toReal` at every `D₀ : ℝ`.
  rw [continuous_iff_continuousAt]
  intro D₀
  -- First show `D ↦ g D` is continuous into `ℝ≥0∞` everywhere on `ℝ` (including `D₀ = 0` and `D₀ =
  -- π²`)!
  have hg_cont : ContinuousAt g D₀ := by
    rcases lt_trichotomy D₀ (Real.pi ^ 2) with hlt_pi | rfl | hgt_pi
    · rcases lt_trichotomy D₀ 0 with hlt0 | rfl | hgt0
      · -- `D₀ < 0`: hyperbolic formula on `Iio 0`.
        have hev : g =ᶠ[𝓝 D₀] fun D ↦ ENNReal.ofReal (s ^ (1 / N') *
            (Real.sinh (s * Real.sqrt (-D)) / Real.sinh (Real.sqrt (-D))) ^ (1 - 1 / N')) := by
          filter_upwards [Iio_mem_nhds hlt0] with D hD
          dsimp only [g]
          simp only [not_le.mpr (hD.trans (sq_pos_of_pos Real.pi_pos)), not_lt.mpr hD.le, hD.ne,
            ↓reduceIte]
        refine ContinuousAt.congr ?_ hev.symm
        have hsinh_ne : Real.sinh (Real.sqrt (-D₀)) ≠ 0 :=
          (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hlt0))).ne'
        have hratio_pos : 0 < Real.sinh (s * Real.sqrt (-D₀)) / Real.sinh (Real.sqrt (-D₀)) :=
          div_pos (Real.sinh_pos_iff.mpr (mul_pos hs0 (Real.sqrt_pos.mpr (neg_pos.mpr hlt0))))
            (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hlt0)))
        have hc1 : ContinuousAt (fun D : ℝ ↦ Real.sinh (s * Real.sqrt (-D)) /
            Real.sinh (Real.sqrt (-D))) D₀ :=
          (Real.continuous_sinh.continuousAt.comp ((continuous_const.mul
            (Real.continuous_sqrt.comp continuous_neg)).continuousAt)).div
            (Real.continuous_sinh.continuousAt.comp (Real.continuous_sqrt.comp
              continuous_neg).continuousAt)
            hsinh_ne
        exact ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hc1.rpow continuousAt_const (Or.inl hratio_pos.ne')))
      · -- `D₀ = 0`: both spherical (`D ↓ 0`) and hyperbolic (`D ↑ 0`) limits equal `s`!
        rw [ContinuousAt]
        have hg0 : g 0 = ENNReal.ofReal s := by
          dsimp only [g]; simp [not_le.mpr (sq_pos_of_pos Real.pi_pos)]
        rw [hg0]
        -- Check `Tendsto g (𝓝[>] 0)` and `Tendsto g (𝓝[<] 0)` separately.
        have hright : Tendsto g (𝓝[>] 0) (𝓝 (ENNReal.ofReal s)) := by
          have hev : ∀ᶠ D in 𝓝[>] (0 : ℝ),
              g D = ENNReal.ofReal (s ^ (1 / N') *
                (Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D)) ^ (1 - 1 / N')) := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
              (sq_pos_of_pos Real.pi_pos))] with D hD0 hDpi
            dsimp only [g]; simp only [not_le.mpr hDpi, mem_Ioi.mp hD0, ↓reduceIte]
          refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
          have hsq : Tendsto (fun D : ℝ ↦ Real.sqrt D) (𝓝[>] 0) (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa only [Real.sqrt_zero] using
                (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun D hD ↦ Real.sqrt_pos.mpr hD)
          have hsin_ratio : Tendsto (fun u : ℝ ↦ Real.sin (s * u) / Real.sin u) (𝓝[>] 0) (𝓝 s) := by
            have h1 : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
              have hs_sl := (Real.hasDerivAt_sin 0).tendsto_slope_zero
              simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hs_sl
            have h1' : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) :=
              h1.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
            have h2 : Tendsto (fun u : ℝ ↦ Real.sin (s * u) / (s * u)) (𝓝[>] 0) (𝓝 1) := by
              refine h1'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
              · have hm : Tendsto (fun u : ℝ ↦ s * u) (𝓝 0) (𝓝 (s * 0)) :=
                  tendsto_id.const_mul s
                rw [mul_zero] at hm
                exact hm.mono_left nhdsWithin_le_nhds
              · exact eventually_nhdsWithin_of_forall fun u hu ↦ mul_pos hs0 hu
            have h3 : Tendsto (fun u : ℝ ↦ s * (Real.sin (s * u) / (s * u)) / (Real.sin u / u))
                (𝓝[>] 0) (𝓝 (s * 1 / 1)) :=
              ((h2.const_mul s).div h1' one_ne_zero)
            simp only [mul_one, div_one] at h3
            refine h3.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with u hu
            have hu_ne : u ≠ 0 := ne_of_gt hu
            field_simp [hs0.ne', hu_ne]
          have hpow : Tendsto (fun D : ℝ ↦ s ^ (1 / N') *
              (Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D)) ^ (1 - 1 / N'))
              (𝓝[>] 0) (𝓝 s) := by
            have h := ((hsin_ratio.comp hsq).rpow_const (p := 1 - 1 /
                N') (Or.inl hs0.ne')).const_mul (s ^ (1 / N'))
            have heq : s ^ (1 / N') * s ^ (1 - 1 / N') = s := by
              rw [← Real.rpow_add hs0, add_sub_cancel, Real.rpow_one]
            rwa [heq] at h
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
        have hleft : Tendsto g (𝓝[<] 0) (𝓝 (ENNReal.ofReal s)) := by
          have hev : ∀ᶠ D in 𝓝[<] (0 : ℝ),
              g D = ENNReal.ofReal (s ^ (1 / N') *
                (Real.sinh (s * Real.sqrt (-D)) / Real.sinh (Real.sqrt (-D))) ^ (1 - 1 / N')) := by
            filter_upwards [self_mem_nhdsWithin] with D hD0
            dsimp only [g]
            simp only [not_le.mpr (hD0.trans (sq_pos_of_pos Real.pi_pos)), not_lt.mpr hD0.le,
              hD0.ne, ↓reduceIte]
          refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
          have hsq : Tendsto (fun D : ℝ ↦ Real.sqrt (-D)) (𝓝[<] 0) (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by
                have hneg : Tendsto (fun D : ℝ ↦ -D) (𝓝 (0 : ℝ)) (𝓝 (-0)) := tendsto_id.neg
                rw [neg_zero] at hneg
                have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hneg
                rw [Real.sqrt_zero] at hsq0
                exact hsq0.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun D hD ↦ Real.sqrt_pos.mpr (neg_pos.mpr hD))
          have hsinh_ratio : Tendsto (fun u : ℝ ↦ Real.sinh (s * u) /
              Real.sinh u) (𝓝[>] 0) (𝓝 s) := by
            have h1 : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
              have hs_sl := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
              simpa [slope_def_field, Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using hs_sl
            have h1' : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[>] 0) (𝓝 1) :=
              h1.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
            have h2 : Tendsto (fun u : ℝ ↦ Real.sinh (s * u) / (s * u)) (𝓝[>] 0) (𝓝 1) := by
              refine h1'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
              · have hm : Tendsto (fun u : ℝ ↦ s * u) (𝓝 0) (𝓝 (s * 0)) :=
                  tendsto_id.const_mul s
                rw [mul_zero] at hm
                exact hm.mono_left nhdsWithin_le_nhds
              · exact eventually_nhdsWithin_of_forall fun u hu ↦ mul_pos hs0 hu
            have h3 : Tendsto (fun u : ℝ ↦ s * (Real.sinh (s * u) / (s * u)) / (Real.sinh u / u))
                (𝓝[>] 0) (𝓝 (s * 1 / 1)) :=
              ((h2.const_mul s).div h1' one_ne_zero)
            simp only [mul_one, div_one] at h3
            refine h3.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with u hu
            have hu_ne : u ≠ 0 := ne_of_gt hu
            field_simp [hs0.ne', hu_ne]
          have hpow : Tendsto (fun D : ℝ ↦ s ^ (1 / N') *
              (Real.sinh (s * Real.sqrt (-D)) / Real.sinh (Real.sqrt (-D))) ^ (1 - 1 / N'))
              (𝓝[<] 0) (𝓝 s) := by
            have h := ((hsinh_ratio.comp hsq).rpow_const (p := 1 - 1 / N')
              (Or.inl hs0.ne')).const_mul (s ^ (1 / N'))
            have heq : s ^ (1 / N') * s ^ (1 - 1 / N') = s := by
              rw [← Real.rpow_add hs0, add_sub_cancel, Real.rpow_one]
            rwa [heq] at h
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
        have hne : Tendsto g (𝓝[≠] 0) (𝓝 (ENNReal.ofReal s)) := by
          rw [← nhdsLT_sup_nhdsGT]
          exact hleft.sup hright
        rw [← nhdsNE_sup_pure (0 : ℝ)]
        exact hne.sup (by simpa [hg0] using tendsto_pure_nhds g 0)
      · -- `0 < D₀ < π²`: spherical formula on `Ioo 0 (π²)`.
        have hev : g =ᶠ[𝓝 D₀] fun D ↦ ENNReal.ofReal (s ^ (1 / N') *
            (Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D)) ^ (1 - 1 / N')) := by
          filter_upwards [Ioo_mem_nhds hgt0 hlt_pi] with D hD
          dsimp only [g]; simp only [not_le.mpr hD.2, hD.1, ↓reduceIte]
        refine ContinuousAt.congr ?_ hev.symm
        have hsin_pos : 0 < Real.sin (Real.sqrt D₀) :=
          Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hgt0) ((Real.sqrt_lt' Real.pi_pos).mpr
            hlt_pi)
        have hsin_s_pos : 0 < Real.sin (s * Real.sqrt D₀) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 (Real.sqrt_pos.mpr hgt0))
            ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hgt0) hs1).trans
              ((Real.sqrt_lt' Real.pi_pos).mpr hlt_pi))
        have hc1 : ContinuousAt (fun D : ℝ ↦ Real.sin (s * Real.sqrt D) /
            Real.sin (Real.sqrt D)) D₀ :=
          (Real.continuous_sin.continuousAt.comp
            (continuous_const.mul Real.continuous_sqrt).continuousAt).div
            (Real.continuous_sin.continuousAt.comp Real.continuous_sqrt.continuousAt) hsin_pos.ne'
        exact ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hc1.rpow continuousAt_const
            (Or.inl (div_pos hsin_s_pos hsin_pos).ne')))
    · -- `D₀ = π²`: as `D ↑ π²`, `sin (s √D) → sin (s π) > 0` and `sin (√D) ↓ 0`, so `g D → ⊤`!
      rw [ContinuousAt]
      have hgpi : g (Real.pi ^ 2) = ⊤ := by dsimp only [g]; simp only [le_rfl, ↓reduceIte]
      rw [hgpi, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro B
      have hsin_spi : 0 < Real.sin (s * Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos
          hs1)
      have hnum_lim : Tendsto (fun D : ℝ ↦ Real.sin (s * Real.sqrt D)) (𝓝 (Real.pi ^ 2))
          (𝓝 (Real.sin (s * Real.pi))) := by
        have h1 : Tendsto (fun D : ℝ ↦ s * Real.sqrt D) (𝓝 (Real.pi ^ 2)) (𝓝 (s * Real.pi)) := by
          have ht := tendsto_const_nhds (x := s) |>.mul (Real.continuous_sqrt.tendsto (Real.pi ^ 2))
          rwa [Real.sqrt_sq Real.pi_pos.le] at ht
        exact (Real.continuous_sin.tendsto _).comp h1
      have hden_lim : Tendsto (fun D : ℝ ↦ Real.sin (Real.sqrt D)) (𝓝 (Real.pi ^ 2)) (𝓝 0) := by
        have h1 : Tendsto (fun D : ℝ ↦ Real.sqrt D) (𝓝 (Real.pi ^ 2)) (𝓝 Real.pi) := by
          have ht := Real.continuous_sqrt.tendsto (Real.pi ^ 2)
          rwa [Real.sqrt_sq Real.pi_pos.le] at ht
        simpa only [Function.comp_def, Real.sin_pi] using (Real.continuous_sin.tendsto _).comp h1
      set K_thresh : ℝ := ((B : ℝ) + 1) / s ^ (1 / N')
      have hK_pos : 0 < K_thresh := by positivity
      set δ : ℝ := (Real.sin (s * Real.pi) / 2) / (K_thresh ^ (1 - 1 / N')⁻¹ + 1)
      have hδ_pos : 0 < δ := by positivity
      have hev1 := hnum_lim.eventually (Ioi_mem_nhds (half_lt_self hsin_spi))
      have hev2 := hden_lim.eventually (Iio_mem_nhds hδ_pos)
      have hev3 := Ioi_mem_nhds (sq_pos_of_pos Real.pi_pos)
      filter_upwards [hev1, hev2, hev3] with D h1 h2 h3
      dsimp only [g]
      by_cases hle : Real.pi ^ 2 ≤ D
      · simp only [hle, ↓reduceIte]; exact ENNReal.coe_lt_top
      · push Not at hle
        simp only [not_le.mpr hle, Set.mem_Ioi.mp h3, ↓reduceIte]; rw [← ENNReal.ofReal_coe_nnreal]
        have hsinD_pos : 0 < Real.sin (Real.sqrt D) :=
          Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr h3) ((Real.sqrt_lt' Real.pi_pos).mpr hle)
        have hsin_s_pos : 0 < Real.sin (s * Real.sqrt D) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 (Real.sqrt_pos.mpr h3))
            ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr h3) hs1).trans ((Real.sqrt_lt'
              Real.pi_pos).mpr hle))
        refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.rpow_pos_of_pos hs0 _)
          (Real.rpow_pos_of_pos (div_pos hsin_s_pos hsinD_pos) _))).mpr ?_
        have hratio_gt : K_thresh ^ (1 - 1 / N')⁻¹ <
            Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D) := by
          rw [lt_div_iff₀ hsinD_pos]
          have hmul : K_thresh ^ (1 - 1 / N')⁻¹ * Real.sin (Real.sqrt D) <
              (K_thresh ^ (1 - 1 / N')⁻¹ + 1) * δ := by
            have : K_thresh ^ (1 - 1 / N')⁻¹ * Real.sin (Real.sqrt D) <
                K_thresh ^ (1 - 1 / N')⁻¹ * δ :=
              mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos hK_pos _)
            linarith [mul_pos (by positivity : 0 < (1 : ℝ)) hδ_pos]
          have hδ_eq : (K_thresh ^ (1 - 1 / N')⁻¹ + 1) * δ = Real.sin (s * Real.pi) / 2 := by
            dsimp only [δ]; field_simp [show K_thresh ^ (1 - 1 / N')⁻¹ + 1 ≠ 0 by positivity]
          linarith
        have hpow_gt : K_thresh < (Real.sin (s * Real.sqrt D) / Real.sin (Real.sqrt D)) ^ (1 - 1 /
            N') := by
          have := Real.rpow_lt_rpow (Real.rpow_nonneg hK_pos.le _) hratio_gt hp1
          rwa [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hp1.ne', Real.rpow_one] at this
        have hsN_pos : 0 < s ^ (1 / N') := Real.rpow_pos_of_pos hs0 _
        have hprod := mul_lt_mul_of_pos_left hpow_gt hsN_pos
        have hKeq : s ^ (1 / N') * K_thresh = (B : ℝ) + 1 := by
          dsimp only [K_thresh]; field_simp [hsN_pos.ne']
        linarith
    · -- `D₀ > π²`: constant `⊤` on `Ioi (π²)`.
      have hev : g =ᶠ[𝓝 D₀] fun _ ↦ ⊤ := by
        filter_upwards [Ioi_mem_nhds hgt_pi] with D hD
        dsimp only [g]; simp only [hD.le, ↓reduceIte]
      exact continuousAt_const.congr hev.symm
  -- Compose `g` with `x ↦ (min (ofReal M) x).toReal`, which is continuous on `ℝ≥0∞`!
  have hmin_cont : ContinuousAt (fun x : ℝ≥0∞ ↦ (min (ENNReal.ofReal M) x).toReal) (g D₀) := by
    have h1 : ContinuousAt (fun x : ℝ≥0∞ ↦ min (ENNReal.ofReal M) x) (g D₀) :=
      continuousAt_const.min continuousAt_id
    have hfin : min (ENNReal.ofReal M) (g D₀) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    exact (ENNReal.continuousAt_toReal hfin).comp h1
  exact hmin_cont.comp hg_cont

private theorem measurable_distortionTau_right (K N' s : ℝ) (hN' : 1 ≤ N')
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Measurable fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ := by
  rcases hN'.eq_or_lt with rfl | hN'_gt1
  · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K 1 s θ) =
        fun θ : ℝ ↦ if K * θ ^ 2 ≤ 0 then ENNReal.ofReal s else ⊤ := by
      ext θ
      by_cases h0 : K * θ ^ 2 ≤ 0
      · simp [h0, TauCeti.distortionTau_one_of_nonpos h0]
      · simp [h0, TauCeti.distortionTau_one_eq_top_of_pos (lt_of_not_ge h0)]
    rw [heq]
    exact Measurable.ite (measurableSet_le (measurable_const.mul (measurable_id.pow_const 2))
      measurable_const) measurable_const measurable_const
  · rcases hs0.eq_or_lt with rfl | hs0'
    · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K N' 0 θ) =
          fun θ : ℝ ↦ if K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 then 0 else ⊤ := by
        ext θ
        by_cases hlt : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2
        · simp [hlt, TauCeti.distortionTau_time_zero hlt]
        · simp [hlt, TauCeti.distortionTau_eq_top_of_le hN'_gt1 (le_of_not_gt hlt)]
      rw [heq]
      exact Measurable.ite (measurableSet_lt (measurable_const.mul (measurable_id.pow_const 2))
        measurable_const) measurable_const measurable_const
    · rcases hs1.eq_or_lt with rfl | hs1'
      · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K N' 1 θ) =
            fun θ : ℝ ↦ if K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 then 1 else ⊤ := by
          ext θ
          by_cases hlt : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2
          · simp [hlt, TauCeti.distortionTau_time_one hlt]
          · simp [hlt, TauCeti.distortionTau_eq_top_of_le hN'_gt1 (le_of_not_gt hlt)]
        rw [heq]
        exact Measurable.ite (measurableSet_lt (measurable_const.mul (measurable_id.pow_const 2))
          measurable_const) measurable_const measurable_const
      · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ) =
            fun θ : ℝ ↦ ⨆ n : ℕ, ENNReal.ofReal
              ((min (ENNReal.ofReal ((n : ℝ) + 1)) (TauCeti.distortionTau K N' s θ)).toReal) := by
          ext θ
          apply le_antisymm
          · refine le_of_forall_lt fun a ha ↦ ?_
            have ha_top : a ≠ ⊤ := (ha.trans_le le_top).ne
            obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
            refine lt_of_lt_of_le ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal
              ((min (ENNReal.ofReal ((n : ℝ) + 1)) (TauCeti.distortionTau K N' s θ)).toReal)) n)
            rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
            refine lt_min ?_ ha
            rw [← ENNReal.ofReal_toReal ha_top]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
          · refine iSup_le fun n ↦ ?_
            rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
            exact min_le_right _ _
        rw [heq]
        exact Measurable.iSup fun n ↦
          ((continuous_clamped_distortionTau hN'_gt1 hs0' hs1'
            (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).comp
            (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal

/-- For `K ≤ 0`, `s ∈ [0, 1]`, and `u > 0`, `sinh (s u) / sinh u ≥ s * exp (-(1 - s) u)`. -/
-- tier: T2
private theorem mul_exp_le_sinh_div_sinh {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 < u) :
    s * Real.exp (-(1 - s) * u) ≤ Real.sinh (s * u) / Real.sinh u := by
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  rw [le_div_iff₀ hsinh_pos]
  -- Using `sinh y = exp y * (1 - exp (-2y)) / 2`, reduces to `1 - exp(-2su) ≥ s(1 - exp(-2u))`,
  -- i.e. convexity of `exp`: `exp(-2su) ≤ (1 - s) * exp 0 + s * exp (-2u)`.
  have hconv : Real.exp (-(2 * s * u)) ≤ (1 - s) * Real.exp 0 + s * Real.exp (-(2 * u)) := by
    have h1 := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(2 * u))) (sub_nonneg.mpr hs1) hs0
      (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, zero_add] at h1
    simpa [mul_comm, mul_assoc, mul_left_comm] using h1
  rw [Real.exp_zero, mul_one] at hconv
  have hsinh_su : Real.sinh (s * u) = Real.exp (s * u) * (1 - Real.exp (-(2 * s * u))) / 2 := by
    rw [Real.sinh_eq]
    have : Real.exp (-(s * u)) = Real.exp (s * u) * Real.exp (-(2 * s * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hsinh_u : Real.sinh u = Real.exp u * (1 - Real.exp (-(2 * u))) / 2 := by
    rw [Real.sinh_eq]
    have : Real.exp (-u) = Real.exp u * Real.exp (-(2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [hsinh_su, hsinh_u]
  have hexp_eq : Real.exp (-(1 - s) * u) * Real.exp u = Real.exp (s * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : s * (1 - Real.exp (-(2 * u))) ≤ 1 - Real.exp (-(2 * s * u)) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (s * u)).le
  calc s * Real.exp (-(1 - s) * u) * (Real.exp u * (1 - Real.exp (-(2 * u))) / 2)
      = Real.exp (s * u) * (s * (1 - Real.exp (-(2 * u)))) / 2 := by
        rw [← hexp_eq]; ring
    _ ≤ Real.exp (s * u) * (1 - Real.exp (-(2 * s * u))) / 2 := by linarith

/-- **Right-limit of `distortionTau` as `N'' ↓ N`** (`1 ≤ N`, `s ∈ (0, 1)`):
`distortionTau K N s θ ≤ liminf_{k → ∞} distortionTau K (N + 1 / (k + 1)) s θ`. -/
-- tier: T2
private theorem distortionTau_le_liminf_right {K N s θ : ℝ} (hN : 1 ≤ N)
    (hs0 : 0 < s) (hs1 : s < 1) :
    TauCeti.distortionTau K N s θ ≤
      liminf (fun k : ℕ ↦ TauCeti.distortionTau K (N + 1 / ((k : ℝ) + 1)) s θ) atTop := by
  let Nk : ℕ → ℝ := fun k ↦ N + 1 / ((k : ℝ) + 1)
  have hNk_gt1 : ∀ k, 1 < Nk k := fun k ↦ by
    dsimp [Nk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hNk_lim : Tendsto Nk atTop (𝓝 N) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := N)).add
      tendsto_one_div_add_atTop_nhds_zero_nat).congr (fun _ ↦ rfl)
  rcases hN.eq_or_lt with rfl | hN_gt1
  · -- `N = 1`
    rcases lt_or_ge 0 (K * θ ^ 2) with hpos | hnonpos
    · rw [TauCeti.distortionTau_one_eq_top_of_pos hpos]
      have hev : ∀ᶠ k : ℕ in atTop, TauCeti.distortionTau K (Nk k) s θ = ⊤ := by
        have hlim0 : Tendsto (fun k : ℕ ↦ (Nk k - 1) * Real.pi ^ 2) atTop (𝓝 0) := by
          simpa using (hNk_lim.sub_const 1).mul_const (Real.pi ^ 2)
        filter_upwards [hlim0.eventually (Iio_mem_nhds hpos)] with k hk
        exact TauCeti.distortionTau_eq_top_of_le (hNk_gt1 k) hk.le
      rw [liminf_congr hev, liminf_const]
    · rw [TauCeti.distortionTau_one_of_nonpos hnonpos]
      rcases hnonpos.eq_or_lt with h0 | hneg
      · have hev : ∀ k, TauCeti.distortionTau K (Nk k) s θ = ENNReal.ofReal s := fun k ↦ by
          rcases mul_eq_zero.mp h0 with rfl | hθ0
          · exact TauCeti.distortionTau_zero_left
          · rw [sq_eq_zero_iff.mp hθ0]; exact TauCeti.distortionTau_zero_right
        change ENNReal.ofReal s ≤ liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s θ) atTop
        simp_rw [hev]; rw [liminf_const]
      · -- `K * θ ^ 2 < 0`
        have hlb : ∀ k, ENNReal.ofReal (s * Real.exp (-(1 - s) *
            Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k)) ≤
            TauCeti.distortionTau K (Nk k) s θ := fun k ↦ by
          have hNm1 : 0 < Nk k - 1 := sub_pos.mpr (hNk_gt1 k)
          have hNk0 : 0 < Nk k := one_pos.trans (hNk_gt1 k)
          rw [TauCeti.distortionTau_of_one_lt (hNk_gt1 k) (hneg.trans (by positivity)),
            TauCeti.distortionSigma_of_neg hNm1 hneg]
          set u := Real.sqrt (-(K * θ ^ 2 / (Nk k - 1)))
          have hu : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_neg_of_pos hneg hNm1))
          have hratio := mul_exp_le_sinh_div_sinh hs0.le hs1.le hu
          have hp1 : 0 ≤ 1 - 1 / Nk k := sub_nonneg.mpr ((div_le_one hNk0).mpr (hNk_gt1 k).le)
          refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal hratio) hp1))
          rw [ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow hs0.le (Real.exp_pos _).le, ← mul_assoc,
            ← Real.rpow_add_of_nonneg hs0.le (by positivity) hp1, add_sub_cancel, Real.rpow_one,
            ← Real.exp_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs0.le
          have hu_eq : u * (1 - 1 / Nk k) = Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k := by
            have h1 : 1 - 1 / Nk k = (Nk k - 1) / Nk k := by field_simp [hNk0.ne']
            dsimp only [u]
            rw [h1, show -(K * θ ^ 2 / (Nk k - 1)) = (-(K * θ ^ 2)) / (Nk k - 1) by ring,
              Real.sqrt_div (neg_nonneg.mpr hneg.le), Real.sqrt_mul (neg_nonneg.mpr hneg.le)]
            have hsq := Real.mul_self_sqrt hNm1.le
            have hsq_pos : Real.sqrt (Nk k - 1) ≠ 0 := (Real.sqrt_pos.mpr hNm1).ne'
            field_simp [hNk0.ne', hsq_pos]
            rw [Real.sq_sqrt hNm1.le]
          have : -(1 - s) * u * (1 - 1 / Nk k) = -(1 - s) * (u * (1 - 1 / Nk k)) := by ring
          rw [this, hu_eq]; ring_nf; exact le_rfl
        have hlim_lb : Tendsto (fun k ↦ ENNReal.ofReal (s * Real.exp (-(1 - s) *
            Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k))) atTop (𝓝 (ENNReal.ofReal s)) := by
          have h1 : Tendsto (fun k ↦ -(1 - s) * Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k)
              atTop (𝓝 0) := by
            have ha : Tendsto (fun k ↦ Real.sqrt (-(K * θ ^ 2) * (Nk k - 1))) atTop (𝓝 0) := by
              have h0 : Tendsto (fun k ↦ -(K * θ ^ 2) * (Nk k - 1)) atTop (𝓝 (-(K * θ ^ 2) * (1 -
                  1))) :=
                (hNk_lim.sub_const 1).const_mul (-(K * θ ^ 2))
              rw [sub_self, mul_zero] at h0
              simpa only [Function.comp_def, Real.sqrt_zero] using
                (Real.continuous_sqrt.tendsto 0).comp h0
            have hb : Tendsto (fun k ↦ -(1 - s) * Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k)
                atTop (𝓝 (-(1 - s) * 0 / 1)) :=
              (ha.const_mul (-(1 - s))).div hNk_lim one_ne_zero
            simpa only [mul_zero, zero_div] using hb
          have hexp : Tendsto (fun k ↦ s * Real.exp (-(1 - s) *
              Real.sqrt (-(K * θ ^ 2) * (Nk k - 1)) / Nk k)) atTop (𝓝 (s * Real.exp 0)) :=
            ((Real.continuous_exp.tendsto 0).comp h1).const_mul s
          rw [Real.exp_zero, mul_one] at hexp
          exact ENNReal.tendsto_ofReal hexp
        exact hlim_lb.liminf_eq.symm.le.trans (liminf_le_liminf (.of_forall hlb))
  · -- `1 < N`: check `K θ² ≥ (N - 1) π²` vs `<`.
    rcases le_or_gt ((N - 1) * Real.pi ^ 2) (K * θ ^ 2) with hge | hlt
    · rw [TauCeti.distortionTau_eq_top_of_le hN_gt1 hge]
      rcases hge.eq_or_lt with heq | hgt
      · -- Exact boundary `K θ² = (N - 1) π²`: as `Nk k ↓ N`,
        -- `sin (√D_k) ↓ 0` and `sin (s √D_k) → sin (s π) > 0`.
        have hD_lim : Tendsto (fun k ↦ K * θ ^ 2 / (Nk k - 1)) atTop (𝓝 (Real.pi ^ 2)) := by
          have h1 : Tendsto (fun k ↦ K * θ ^ 2 / (Nk k - 1)) atTop (𝓝 (K * θ ^ 2 / (N - 1))) :=
            tendsto_const_nhds.div (hNk_lim.sub_const 1) (sub_pos.mpr hN_gt1).ne'
          have h2 : K * θ ^ 2 / (N - 1) = Real.pi ^ 2 := by
            rw [← heq, mul_div_cancel_left₀ _ (sub_pos.mpr hN_gt1).ne']
          rwa [h2] at h1
        have hlt_k : ∀ k, K * θ ^ 2 < (Nk k - 1) * Real.pi ^ 2 := fun k ↦ by
          rw [← heq]
          have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact mul_lt_mul_of_pos_right (by dsimp [Nk]; linarith [hk_pos])
            (sq_pos_of_pos Real.pi_pos)
        have hpos_k : 0 < K * θ ^ 2 := by
          rw [← heq]; exact mul_pos (sub_pos.mpr hN_gt1) (sq_pos_of_pos Real.pi_pos)
        have htop_lim : Tendsto (fun k ↦ TauCeti.distortionTau K (Nk k) s θ) atTop (𝓝 ⊤) := by
          rw [ENNReal.tendsto_nhds_top_iff_nnreal]
          intro B
          have hsin_spi : 0 < Real.sin (s * Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 Real.pi_pos) (mul_lt_of_lt_one_left
              Real.pi_pos hs1)
          have hnum_lim : Tendsto (fun k ↦ Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) atTop
              (𝓝 (Real.sin (s * Real.pi))) := by
            have := (Real.continuous_sqrt.tendsto (Real.pi ^ 2)).comp hD_lim
            rw [Real.sqrt_sq Real.pi_pos.le] at this
            exact (Real.continuous_sin.tendsto _).comp (this.const_mul s)
          have hden_lim : Tendsto (fun k ↦ Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k -
              1)))) atTop (𝓝 0) := by
            have := (Real.continuous_sqrt.tendsto (Real.pi ^ 2)).comp hD_lim
            rw [Real.sqrt_sq Real.pi_pos.le] at this
            simpa only [Function.comp_def,
              Real.sin_pi] using (Real.continuous_sin.tendsto _).comp this
          have hN0 : 0 < N := one_pos.trans hN_gt1
          set p0 : ℝ := 1 - 1 / N
          have hp0 : 0 < p0 := sub_pos.mpr ((div_lt_one hN0).mpr hN_gt1)
          set c0 : ℝ := min 1 s
          have hc0 : 0 < c0 := lt_min one_pos hs0
          set K_t : ℝ := ((B : ℝ) + 1) / c0
          have hKt : 0 < K_t := by positivity
          set δ : ℝ := (Real.sin (s * Real.pi) / 2) / (max 1 (K_t ^ p0⁻¹) + 1)
          have hδ : 0 < δ := by positivity
          filter_upwards [hnum_lim.eventually (Ioi_mem_nhds (half_lt_self hsin_spi)),
            hden_lim.eventually (Iio_mem_nhds hδ)] with k h1 h2
          rw [TauCeti.distortionTau_of_one_lt (hNk_gt1 k) (hlt_k k),
            TauCeti.distortionSigma_of_pos hpos_k (hlt_k k)]
          have hNm1_k : 0 < Nk k - 1 := sub_pos.mpr (hNk_gt1 k)
          have hDk_pos : 0 < K * θ ^ 2 / (Nk k - 1) := div_pos hpos_k hNm1_k
          have hDk_lt : K * θ ^ 2 / (Nk k - 1) <
              Real.pi ^ 2 := (div_lt_iff₀ hNm1_k).mpr (by linarith [hlt_k k])
          have hsinD_pos : 0 < Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1))) :=
            Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hDk_pos)
              ((Real.sqrt_lt' Real.pi_pos).mpr hDk_lt)
          have hrat_gt : max 1 (K_t ^ p0⁻¹) <
              Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1))) := by
            rw [lt_div_iff₀ hsinD_pos]
            have hmul : max 1 (K_t ^ p0⁻¹) * Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1))) <
                (max 1 (K_t ^ p0⁻¹) + 1) * δ := by
              have := mul_lt_mul_of_pos_left h2 (lt_of_lt_of_le one_pos (le_max_left 1 (K_t ^
                  p0⁻¹)))
              linarith [mul_pos (by norm_num : (0 : ℝ) < 1) hδ]
            have hδ_eq : (max 1 (K_t ^ p0⁻¹) + 1) * δ = Real.sin (s * Real.pi) / 2 := by
              dsimp only [δ]; field_simp [show max 1 (K_t ^ p0⁻¹) + 1 ≠ 0 by positivity]
            linarith
          have hrat_ge1 : 1 ≤ Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
              Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1))) :=
            (le_max_left 1 _).trans hrat_gt.le
          have hpk_ge : p0 ≤ 1 - 1 / Nk k := by
            dsimp [p0, Nk]
            have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            have : 1 / (N + 1 / ((k : ℝ) + 1)) ≤ 1 / N :=
              one_div_le_one_div_of_le hN0 (by linarith [hk_pos])
            linarith
          have hpow_gt : K_t < (Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
              Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) ^ (1 - 1 / Nk k) := by
            have hstep1 : K_t < (Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) ^ p0 := by
              have h := Real.rpow_lt_rpow (Real.rpow_nonneg hKt.le _)
                ((le_max_right 1 _).trans_lt hrat_gt) hp0
              rwa [← Real.rpow_mul hKt.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at h
            exact hstep1.trans_le (Real.rpow_le_rpow_of_exponent_le hrat_ge1 hpk_ge)
          have hs_ge : c0 ≤ s ^ (1 / Nk k) := by
            have h1 : 1 / Nk k ≤ 1 := (div_le_one (one_pos.trans (hNk_gt1 k))).mpr (hNk_gt1 k).le
            exact (min_le_right 1 s).trans (by
              rcases le_or_gt 1 s with hs_ge1 | hs_lt1
              · linarith
              · exact (Real.rpow_one s).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le
                  h1))
          rw [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hrat_ge1) (hp0.le.trans hpk_ge),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
          have hprod : (B : ℝ) + 1 < s ^ (1 / Nk k) *
              (Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) ^ (1 - 1 / Nk k) := by
            have h1 : c0 * K_t = (B : ℝ) + 1 := by dsimp [K_t]; field_simp [hc0.ne']
            rw [← h1]
            exact (mul_le_mul_of_nonneg_right hs_ge hKt.le).trans_lt (mul_lt_mul_of_pos_left hpow_gt
              (Real.rpow_pos_of_pos hs0 _))
          linarith
        exact htop_lim.liminf_eq.symm.le
      · -- Strict `K θ² > (N - 1) π²`: eventually `K θ² ≥ (Nk k - 1) π²` so `τ = ⊤`.
        have hev : ∀ᶠ k : ℕ in atTop, TauCeti.distortionTau K (Nk k) s θ = ⊤ := by
          have hlim : Tendsto (fun k ↦ (Nk k - 1) * Real.pi ^ 2) atTop
              (𝓝 ((N - 1) * Real.pi ^ 2)) := (hNk_lim.sub_const 1).mul_const _
          filter_upwards [hlim.eventually (Iio_mem_nhds hgt)] with k hk
          exact TauCeti.distortionTau_eq_top_of_le (hNk_gt1 k) hk.le
        rw [liminf_congr hev, liminf_const]
    · -- Strict `K θ² < (N - 1) π²`: continuous limit as `Nk k ↓ N`!
      have hlt_k : ∀ k, K * θ ^ 2 < (Nk k - 1) * Real.pi ^ 2 := fun k ↦
        hlt.trans (mul_lt_mul_of_pos_right
          (by dsimp [Nk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
          (sq_pos_of_pos Real.pi_pos))
      have hlim_τ : Tendsto (fun k ↦ TauCeti.distortionTau K (Nk k) s θ) atTop
          (𝓝 (TauCeti.distortionTau K N s θ)) := by
        rw [TauCeti.distortionTau_of_one_lt hN_gt1 hlt]
        have hrew : ∀ k, TauCeti.distortionTau K (Nk k) s θ = ENNReal.ofReal s ^ (1 / Nk k) *
            TauCeti.distortionSigma K (Nk k - 1) s θ ^ (1 - 1 / Nk k) :=
          fun k ↦ TauCeti.distortionTau_of_one_lt (hNk_gt1 k) (hlt_k k)
        simp_rw [hrew]
        have hN0 : 0 < N := one_pos.trans hN_gt1
        have hNm1 : 0 < N - 1 := sub_pos.mpr hN_gt1
        have h1 : Tendsto (fun k ↦ ENNReal.ofReal s ^ (1 / Nk k)) atTop
            (𝓝 (ENNReal.ofReal s ^ (1 / N))) := by
          have hreal : Tendsto (fun k ↦ s ^ (1 / Nk k)) atTop (𝓝 (s ^ (1 / N))) :=
            (tendsto_const_nhds.rpow (tendsto_const_nhds.div hNk_lim hN0.ne') (Or.inl hs0.ne'))
          have h1' : Tendsto (fun k ↦ ENNReal.ofReal (s ^ (1 / Nk k))) atTop
              (𝓝 (ENNReal.ofReal (s ^ (1 / N)))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
          rw [← ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity : 0 ≤ 1 / N)] at h1'
          refine h1'.congr fun k ↦ ?_
          exact (ENNReal.ofReal_rpow_of_nonneg hs0.le (by positivity : 0 ≤ 1 / Nk k)).symm
        have h2 : Tendsto (fun k ↦ TauCeti.distortionSigma K (Nk k - 1) s θ ^ (1 - 1 / Nk k))
            atTop (𝓝 (TauCeti.distortionSigma K (N - 1) s θ ^ (1 - 1 / N))) := by
          rcases lt_trichotomy (K * θ ^ 2) 0 with hneg | hzero | hpos
          · rw [TauCeti.distortionSigma_of_neg hNm1 hneg]
            have hrew_neg : ∀ k, TauCeti.distortionSigma K (Nk k - 1) s θ =
                ENNReal.ofReal (Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / (Nk k - 1)))) /
                  Real.sinh (Real.sqrt (-(K * θ ^ 2 / (Nk k - 1))))) :=
              fun k ↦ TauCeti.distortionSigma_of_neg (sub_pos.mpr (hNk_gt1 k)) hneg
            simp_rw [hrew_neg]
            have hD_lim : Tendsto (fun k ↦ Real.sqrt (-(K * θ ^ 2 / (Nk k - 1)))) atTop
                (𝓝 (Real.sqrt (-(K * θ ^ 2 / (N - 1))))) :=
              (Real.continuous_sqrt.tendsto _).comp
                ((tendsto_const_nhds.div (hNk_lim.sub_const 1) hNm1.ne').neg)
            have hsinh_pos : 0 < Real.sinh (Real.sqrt (-(K * θ ^ 2 / (N - 1)))) :=
              Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_neg_of_pos hneg
                hNm1)))
            have hrat_lim : Tendsto (fun k ↦ Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / (Nk k - 1)))) /
                Real.sinh (Real.sqrt (-(K * θ ^ 2 / (Nk k - 1))))) atTop
                (𝓝 (Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / (N - 1)))) /
                  Real.sinh (Real.sqrt (-(K * θ ^ 2 / (N - 1)))))) :=
              ((Real.continuous_sinh.tendsto _).comp (hD_lim.const_mul s)).div
                ((Real.continuous_sinh.tendsto _).comp hD_lim) hsinh_pos.ne'
            have hrat_pos : 0 < Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / (N - 1)))) /
                Real.sinh (Real.sqrt (-(K * θ ^ 2 / (N - 1)))) :=
              div_pos (Real.sinh_pos_iff.mpr (mul_pos hs0 (Real.sqrt_pos.mpr
                (neg_pos.mpr (div_neg_of_neg_of_pos hneg hNm1))))) hsinh_pos
            have hpow_lim := hrat_lim.rpow ((tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div hNk_lim hN0.ne')) (Or.inl hrat_pos.ne')
            have hp_nn : ∀ k, 0 ≤ 1 - 1 / Nk k := fun k ↦
              sub_nonneg.mpr ((div_le_one (one_pos.trans (hNk_gt1 k))).mpr (hNk_gt1 k).le)
            have hp0_nn : 0 ≤ 1 - 1 / N := sub_nonneg.mpr ((div_le_one hN0).mpr hN_gt1.le)
            have h2' : Tendsto (fun k ↦ ENNReal.ofReal ((Real.sinh (s * Real.sqrt (-(K * θ ^ 2 /
                (Nk k - 1)))) /
                  Real.sinh (Real.sqrt (-(K * θ ^ 2 / (Nk k - 1))))) ^ (1 - 1 / Nk k))) atTop
                (𝓝 (ENNReal.ofReal ((Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / (N - 1)))) /
                  Real.sinh (Real.sqrt (-(K * θ ^ 2 / (N - 1))))) ^ (1 - 1 / N)))) :=
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
            rw [← ENNReal.ofReal_rpow_of_nonneg hrat_pos.le hp0_nn] at h2'
            refine h2'.congr fun k ↦ (ENNReal.ofReal_rpow_of_nonneg (div_nonneg
              (Real.sinh_nonneg_iff.mpr (by positivity))
              (Real.sinh_nonneg_iff.mpr (by positivity))) (hp_nn k)).symm
          · have hsig : ∀ M : ℝ, TauCeti.distortionSigma K M s θ = ENNReal.ofReal s := fun M ↦ by
              rcases mul_eq_zero.mp hzero with rfl | hθ0
              · exact TauCeti.distortionSigma_zero_left
              · rw [sq_eq_zero_iff.mp hθ0]; exact TauCeti.distortionSigma_zero_right
            simp_rw [hsig]
            have hreal : Tendsto (fun k ↦ s ^ (1 - 1 / Nk k)) atTop (𝓝 (s ^ (1 - 1 / N))) :=
              tendsto_const_nhds.rpow (tendsto_const_nhds.sub
                (tendsto_const_nhds.div hNk_lim hN0.ne')) (Or.inl hs0.ne')
            have hp_nn : ∀ k, 0 ≤ 1 - 1 / Nk k := fun k ↦
              sub_nonneg.mpr ((div_le_one (one_pos.trans (hNk_gt1 k))).mpr (hNk_gt1 k).le)
            have hp0_nn : 0 ≤ 1 - 1 / N := sub_nonneg.mpr ((div_le_one hN0).mpr hN_gt1.le)
            have h2' : Tendsto (fun k ↦ ENNReal.ofReal (s ^ (1 - 1 / Nk k))) atTop
                (𝓝 (ENNReal.ofReal (s ^ (1 - 1 / N)))) :=
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
            rw [← ENNReal.ofReal_rpow_of_nonneg hs0.le hp0_nn] at h2'
            exact h2'.congr fun k ↦ (ENNReal.ofReal_rpow_of_nonneg hs0.le (hp_nn k)).symm
          · rw [TauCeti.distortionSigma_of_pos hpos hlt]
            have hrew_pos : ∀ k, TauCeti.distortionSigma K (Nk k - 1) s θ =
                ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                  Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) :=
              fun k ↦ TauCeti.distortionSigma_of_pos hpos (hlt_k k)
            simp_rw [hrew_pos]
            have hD_lim : Tendsto (fun k ↦ Real.sqrt (K * θ ^ 2 / (Nk k - 1))) atTop
                (𝓝 (Real.sqrt (K * θ ^ 2 / (N - 1)))) :=
              (Real.continuous_sqrt.tendsto _).comp
                (tendsto_const_nhds.div (hNk_lim.sub_const 1) hNm1.ne')
            have hD0_pos : 0 < K * θ ^ 2 / (N - 1) := div_pos hpos hNm1
            have hD0_lt : K * θ ^ 2 / (N - 1) < Real.pi ^ 2 :=
              (div_lt_iff₀ hNm1).mpr (by linarith [hlt])
            have hsin_pos : 0 < Real.sin (Real.sqrt (K * θ ^ 2 / (N - 1))) :=
              Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hD0_pos)
                ((Real.sqrt_lt' Real.pi_pos).mpr hD0_lt)
            have hrat_lim : Tendsto (fun k ↦ Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) atTop
                (𝓝 (Real.sin (s * Real.sqrt (K * θ ^ 2 / (N - 1))) /
                  Real.sin (Real.sqrt (K * θ ^ 2 / (N - 1))))) :=
              ((Real.continuous_sin.tendsto _).comp (hD_lim.const_mul s)).div
                ((Real.continuous_sin.tendsto _).comp hD_lim) hsin_pos.ne'
            have hrat_pos : 0 < Real.sin (s * Real.sqrt (K * θ ^ 2 / (N - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (N - 1))) :=
              div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 (Real.sqrt_pos.mpr hD0_pos))
                ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hD0_pos) hs1).trans
                  ((Real.sqrt_lt' Real.pi_pos).mpr hD0_lt))) hsin_pos
            have hpow_lim := hrat_lim.rpow ((tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div hNk_lim hN0.ne')) (Or.inl hrat_pos.ne')
            have hp_nn : ∀ k, 0 ≤ 1 - 1 / Nk k := fun k ↦
              sub_nonneg.mpr ((div_le_one (one_pos.trans (hNk_gt1 k))).mpr (hNk_gt1 k).le)
            have hp0_nn : 0 ≤ 1 - 1 / N := sub_nonneg.mpr ((div_le_one hN0).mpr hN_gt1.le)
            have hsin_k_nn : ∀ k, 0 ≤ Real.sin (s * Real.sqrt (K * θ ^ 2 / (Nk k - 1))) /
                Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1))) := fun k ↦ by
              have hDk_pos : 0 < K * θ ^ 2 / (Nk k - 1) := div_pos hpos (sub_pos.mpr (hNk_gt1 k))
              have hDk_lt : K * θ ^ 2 / (Nk k - 1) < Real.pi ^ 2 :=
                (div_lt_iff₀ (sub_pos.mpr (hNk_gt1 k))).mpr (by linarith [hlt_k k])
              exact div_nonneg
                (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 (Real.sqrt_pos.mpr hDk_pos))
                  ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hDk_pos) hs1).trans
                    ((Real.sqrt_lt' Real.pi_pos).mpr hDk_lt))).le
                (Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hDk_pos)
                  ((Real.sqrt_lt' Real.pi_pos).mpr hDk_lt)).le
            have h2' : Tendsto (fun k ↦ ENNReal.ofReal ((Real.sin (s * Real.sqrt (K * θ ^ 2 /
                (Nk k - 1))) /
                  Real.sin (Real.sqrt (K * θ ^ 2 / (Nk k - 1)))) ^ (1 - 1 / Nk k))) atTop
                (𝓝 (ENNReal.ofReal ((Real.sin (s * Real.sqrt (K * θ ^ 2 / (N - 1))) /
                  Real.sin (Real.sqrt (K * θ ^ 2 / (N - 1)))) ^ (1 - 1 / N)))) :=
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
            rw [← ENNReal.ofReal_rpow_of_nonneg hrat_pos.le hp0_nn] at h2'
            exact h2'.congr fun k ↦ (ENNReal.ofReal_rpow_of_nonneg (hsin_k_nn k) (hp_nn k)).symm
        exact ENNReal.Tendsto.mul h1 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.mpr ((div_le_one hN0).mpr hN_gt1.le))
          (mt (TauCeti.distortionSigma_eq_top_iff hNm1).mp hlt.not_ge))) h2
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      exact hlim_τ.liminf_eq.symm.le

/-- **Right-continuity of `S_{N''}(η | m)` as `N'' ↓ N`** (`1 ≤ N`, `η ≪ m` on probability space).
-/
-- tier: T2
private theorem tendsto_renyiEntropy_right {Y : Type*} [MeasurableSpace Y]
    {m η : Measure Y} [IsProbabilityMeasure m] [IsProbabilityMeasure η] {N : ℝ} (hN : 1 ≤ N) :
    Tendsto (fun k : ℕ ↦ TauCeti.renyiEntropy (N + 1 / ((k : ℝ) + 1)) m η) atTop
      (𝓝 (TauCeti.renyiEntropy N m η)) := by
  let Nk : ℕ → ℝ := fun k ↦ N + 1 / ((k : ℝ) + 1)
  have hNk_gt1 : ∀ k, 1 < Nk k := fun k ↦ by
    dsimp [Nk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hN0 : 0 < N := one_pos.trans_le hN
  have hNk_lim : Tendsto Nk atTop (𝓝 N) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := N)).add
      tendsto_one_div_add_atTop_nhds_zero_nat).congr (fun _ ↦ rfl)
  change Tendsto (fun k : ℕ ↦ TauCeti.renyiEntropy (Nk k) m η) atTop
    (𝓝 (TauCeti.renyiEntropy N m η))
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN0]
  have hrew : ∀ k, TauCeti.renyiEntropy (Nk k) m η =
      -((∫⁻ x, η.rnDeriv m x * η.rnDeriv m x ^ (-(Nk k)⁻¹) ∂m : ℝ≥0∞) : EReal) :=
    fun k ↦ TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans (hNk_gt1 k))
  simp_rw [hrew]
  -- Show `∫⁻ ρ * ρ^{-1/Nk} dm → ∫⁻ ρ * ρ^{-1/N} dm` via real DCT (dominated by `1 + ρ`).
  set ρ : Y → ℝ := fun y ↦ (η.rnDeriv m y).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv η m).ennreal_toReal
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ m :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv η m).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top η univ)).ne
  have hreal_eq : ∀ {M : ℝ}, 1 ≤ M →
      ∫⁻ y, η.rnDeriv m y * η.rnDeriv m y ^ (-M⁻¹) ∂m =
        ENNReal.ofReal (∫ y, ρ y * ρ y ^ (-M⁻¹) ∂m) := fun {M} hM ↦ by
    have hM0 : 0 < M := one_pos.trans_le hM
    have hpt : ∀ y, ρ y * ρ y ^ (-M⁻¹) ≤ 1 + ρ y := fun y ↦ by
      rcases (hρ_nn y).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; linarith
      · have heq : ρ y * ρ y ^ (-M⁻¹) = ρ y ^ (1 - M⁻¹) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (ρ y)]
          rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
        rw [heq]
        have hp0 : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM)
        have hp1 : 1 - M⁻¹ ≤ 1 := by linarith [inv_pos.mpr hM0]
        calc ρ y ^ (1 - M⁻¹) ≤ (1 + ρ y) ^ (1 - M⁻¹) :=
              Real.rpow_le_rpow hpos.le (by linarith) hp0
          _ ≤ (1 + ρ y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
          _ = 1 + ρ y := Real.rpow_one _
    have hint : Integrable (fun y ↦ ρ y * ρ y ^ (-M⁻¹)) m :=
      Integrable.mono' ((integrable_const 1).add hρ_int)
        (hρ_meas.mul (hρ_meas.pow_const _)).aestronglyMeasurable (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn y) (Real.rpow_nonneg (hρ_nn y) _))]
          exact hpt y)
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦
      mul_nonneg (hρ_nn y) (Real.rpow_nonneg (hρ_nn y) _))]
    refine lintegral_congr_ae ?_
    filter_upwards [η.rnDeriv_lt_top m] with y hfin
    rcases eq_or_ne (η.rnDeriv m y) 0 with h0 | hne0
    · simp [ρ, h0, Real.zero_rpow (neg_neg_of_pos (inv_pos.mpr hM0)).ne]
    · have hpos : 0 < ρ y := ENNReal.toReal_pos hne0 hfin.ne
      rw [ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.ofReal_toReal hfin.ne]
  rw [hreal_eq hN]
  simp_rw [fun k ↦ hreal_eq (hNk_gt1 k).le]
  have hlim_int : Tendsto (fun k ↦ ∫ y, ρ y * ρ y ^ (-(Nk k)⁻¹) ∂m) atTop
      (𝓝 (∫ y, ρ y * ρ y ^ (-N⁻¹) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ 1 + ρ y)
      (fun k ↦ (hρ_meas.mul (hρ_meas.pow_const _)).aestronglyMeasurable)
      ((integrable_const 1).add hρ_int) (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn y) (Real.rpow_nonneg (hρ_nn y) _))]
      rcases (hρ_nn y).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; linarith
      · have heq : ρ y * ρ y ^ (-(Nk k)⁻¹) = ρ y ^ (1 - (Nk k)⁻¹) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (ρ y)]
          rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
        rw [heq]
        have hp0 : 0 ≤ 1 - (Nk k)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hNk_gt1 k).le)
        calc ρ y ^ (1 - (Nk k)⁻¹) ≤ (1 + ρ y) ^ (1 - (Nk k)⁻¹) :=
              Real.rpow_le_rpow hpos.le (by linarith) hp0
          _ ≤ (1 + ρ y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by linarith [inv_pos.mpr (one_pos.trans (hNk_gt1 k))])
          _ = 1 + ρ y := Real.rpow_one _
    · rcases (hρ_nn y).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact ((tendsto_const_nhds.rpow ((hNk_lim.inv₀ hN0.ne').neg) (Or.inl hpos.ne')).const_mul
          (ρ y))
  have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_int
  exact (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp h1)

/-- **Uniform `L¹` convergence of conditional densities `ρ_n(x) = E[ρ(y) | x]` along Sturm
couplings**: for any bounded measurable `ρ : Y → [0, C]` and `f_n → 0` in `L²(π_n)`,
`∫ |ρ_n(x) - ρ(y)| dπ_n(x, y) → 0`. -/
-- tier: T2
private theorem tendsto_integral_condDensity_sub_zero
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {m_n : (n : ℕ) → Measure (X n)} [∀ n, IsProbabilityMeasure (m_n n)]
    {m : Measure Y} [IsProbabilityMeasure m]
    {f_n : (n : ℕ) → X n → Y → ℝ≥0∞} (hf_n : ∀ n, TauCeti.IsMetricCoupling (f_n n))
    {π_n : (n : ℕ) → Measure (X n × Y)} (hπ_n : ∀ n, TauCeti.IsCoupling (π_n n) (m_n n) m)
    (hε : Tendsto (fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)) atTop (𝓝 0))
    {ν : Measure Y} [IsProbabilityMeasure ν] {C : ℝ} (_hC : 0 < C)
    (hν_le : ν ≤ ENNReal.ofReal C • m) :
    letI : ∀ n, Nonempty (X n) := fun n ↦
      let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : m_n n Set.univ ≠ 0); ⟨x⟩
    let : ∀ n, IsProbabilityMeasure ((π_n n).map Prod.swap) := fun n ↦
      (TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)).isProbabilityMeasure
    Tendsto (fun n ↦
      ∫ z, |(((((π_n n).map Prod.swap).condKernel ∘ₘ ν).rnDeriv (m_n n) z.1).toReal -
        (ν.rnDeriv m z.2).toReal)| ∂(π_n n)) atTop (𝓝 0) := by
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : m Set.univ ≠ 0); ⟨x⟩
  have hXne : ∀ n, Nonempty (X n) := fun n ↦
    let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : m_n n Set.univ ≠ 0); ⟨x⟩
  have : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  set ρ : Y → ℝ := fun y ↦ (ν.rnDeriv m y).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hρ_int : Integrable ρ m :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν m).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)).ne
  have hac : ν ≪ m := ac_of_le_smul hν_le
  -- Step A: For every `n`, `((π_n n).map Prod.swap).condKernel ∘ₘ ν` has `m_n n`-density `x ↦ ∫ ρ y
  -- ∂(π_n n).condKernel x`.
  have hrn_eq_cond : ∀ n, ∀ᵐ x ∂(m_n n),
      ((((π_n n).map Prod.swap).condKernel ∘ₘ ν).rnDeriv (m_n n) x).toReal =
        ∫ y, ρ y ∂((π_n n).condKernel x) := by
    intro n
    have := hXne n
    have hπs : TauCeti.IsCoupling ((π_n n).map Prod.swap) m (m_n n) :=
      TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)
    have : IsProbabilityMeasure ((π_n n).map Prod.swap) := hπs.isProbabilityMeasure
    let g_n : X n → ℝ≥0∞ := fun x ↦ ∫⁻ y, ν.rnDeriv m y ∂((π_n n).condKernel x)
    have hg_meas : Measurable g_n :=
      Measurable.lintegral_kernel_prod_right ((Measure.measurable_rnDeriv ν m).comp measurable_snd)
    have hwd : ((π_n n).map Prod.swap).condKernel ∘ₘ ν = (m_n n).withDensity g_n := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), withDensity_apply _ hs]
      have h1 : ∫⁻ y, ((π_n n).map Prod.swap).condKernel y s ∂ν =
          ∫⁻ y, ν.rnDeriv m y * ((π_n n).map Prod.swap).condKernel y s ∂m :=
        (lintegral_rnDeriv_mul hac (Kernel.measurable_coe _ hs).aemeasurable).symm
      rw [h1]
      -- Both sides equal `∫⁻ z, 1_{z.1 ∈ s} * ν.rnDeriv m z.2 ∂(π_n n)`!
      have hlhs : ∫⁻ y, ν.rnDeriv m y * ((π_n n).map Prod.swap).condKernel y s ∂m =
          ∫⁻ z, (s.indicator (1 : X n → ℝ≥0∞) z.1) * ν.rnDeriv m z.2 ∂(π_n n) := by
        have hcp : m ⊗ₘ ((π_n n).map Prod.swap).condKernel = ((π_n n).map Prod.swap) :=
          hπs.compProd_condKernel
        have h2 : ∫⁻ z, (s.indicator (1 : X n → ℝ≥0∞) z.1) * ν.rnDeriv m z.2 ∂(π_n n) =
            ∫⁻ w, (s.indicator (1 : X n → ℝ≥0∞) w.2) *
              ν.rnDeriv m w.1 ∂(m ⊗ₘ ((π_n n).map Prod.swap).condKernel) := by
          rw [hcp, lintegral_map (by fun_prop) measurable_swap]; rfl
        rw [h2, Measure.lintegral_compProd (by fun_prop)]
        refine lintegral_congr fun y ↦ ?_
        dsimp only
        rw [lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs,
          mul_comm]
      have hrhs : ∫⁻ x in s, g_n x ∂(m_n n) =
          ∫⁻ z, (s.indicator (1 : X n → ℝ≥0∞) z.1) * ν.rnDeriv m z.2 ∂(π_n n) := by
        rw [← (hπ_n n).compProd_condKernel, Measure.lintegral_compProd (by fun_prop),
          ← lintegral_indicator hs]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ s
        · simp [hx, g_n]
        · simp [hx]
      rw [hlhs, hrhs]
    have hae_le : ∀ᵐ y ∂m, ν.rnDeriv m y ≤ ENNReal.ofReal C := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν m)
        fun s hs _ ↦ ?_
      rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq ν m hac, setLIntegral_const]
      exact (hν_le s).trans_eq (by rw [smul_apply, smul_eq_mul])
    have hae_cond : ∀ᵐ x ∂(m_n n), ∀ᵐ y ∂((π_n n).condKernel x), ν.rnDeriv m y ≤
        ENNReal.ofReal C := by
      have hcp := (hπ_n n).compProd_condKernel
      have hπ_ae : ∀ᵐ z ∂(π_n n), ν.rnDeriv m z.2 ≤ ENNReal.ofReal C :=
        (hπ_n n).measurePreserving_snd.quasiMeasurePreserving.ae hae_le
      rw [← hcp] at hπ_ae
      exact Measure.ae_ae_of_ae_compProd hπ_ae
    filter_upwards [Measure.rnDeriv_withDensity (m_n n) hg_meas, hae_cond] with x h1 h2
    rw [hwd, h1]
    have hfin : ∀ᵐ y ∂((π_n n).condKernel x), ν.rnDeriv m y < ∞ :=
      h2.mono fun y hy ↦ hy.trans_lt ENNReal.ofReal_lt_top
    rw [integral_toReal (Measure.measurable_rnDeriv ν m).aemeasurable hfin]
  -- Step B: Given `δ > 0`, approximate `ρ` in `L¹(m)` by a continuous `w : Y → ℝ`.
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨w, -, hw_l1, hw_cont, -⟩ :=
    hρ_int.exists_hasCompactSupport_integral_sub_le (show 0 < δ / 4 by positivity)
  have hw_unif : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous hw_cont
  obtain ⟨r, hr_pos, hr_mod⟩ := Metric.uniformContinuous_iff.mp hw_unif (δ / 4) (by positivity)
  obtain ⟨M_w, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hMw_nn : 0 ≤ M_w := (norm_nonneg (w hYne.some)).trans (hMw _ (mem_univ _))
  -- For any `n`, bound the `L¹(π_n)` difference by `3 δ / 4 + 2 (M_w + 1) * π_n {f_n ≥ r / 2}`.
  have hε_real : Tendsto (fun n ↦ (eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hε
  have htail_lim : Tendsto (fun n ↦
      4 * (M_w + 1) * ((eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)).toReal / (r / 2)) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((hε_real.div_const (r / 2)).pow 2).const_mul (4 * (M_w + 1))
  filter_upwards [htail_lim.eventually (Iio_mem_nhds (show 0 < δ / 4 by positivity)),
    hε.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with n htail hε_fin
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have := hXne n
  let κ := (π_n n).condKernel
  let ρn : X n → ℝ := fun x ↦ ∫ y, ρ y ∂(κ x)
  let wn : X n → ℝ := fun x ↦ ∫ y, w y ∂(κ x)
  have hae_eq : ∀ᵐ z ∂(π_n n),
      (((((π_n n).map Prod.swap).condKernel ∘ₘ ν).rnDeriv (m_n n) z.1).toReal - ρ z.2) =
        ρn z.1 - ρ z.2 :=
    ((hπ_n n).measurePreserving_fst.quasiMeasurePreserving.ae (hrn_eq_cond n)).mono fun z hz ↦ by
      rw [hz]
  rw [integral_congr_ae (hae_eq.mono fun z hz ↦ by rw [hz])]
  -- Split `|ρn x - ρ y| ≤ |ρn x - wn x| + |wn x - w y| + |w y - ρ y|`.
  have hρn_int : Integrable (fun z : X n × Y ↦ ρn z.1) (π_n n) := by
    have h1 : Integrable (fun x ↦
        ((((π_n n).map Prod.swap).condKernel ∘ₘ ν).rnDeriv (m_n n) x).toReal) (m_n n) :=
      integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
        (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne
    exact ((hπ_n n).integrable_comp_fst (h1.congr (hrn_eq_cond n)))
  have hwn_cont_int : Integrable (fun z : X n × Y ↦ wn z.1) (π_n n) := by
    have hmeas : Measurable wn :=
      (hw_cont.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    refine Integrable.of_bound (hmeas.comp measurable_fst).aestronglyMeasurable M_w (.of_forall
      fun z ↦ ?_)
    have h1 := norm_integral_le_integral_norm (f := w) (μ := κ z.1)
    have h2 : ∫ y, ‖w y‖ ∂(κ z.1) ≤ M_w := by
      calc ∫ y, ‖w y‖ ∂(κ z.1) ≤ ∫ _y, M_w ∂(κ z.1) :=
            integral_mono (hw_cont.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const M_w) fun y ↦
                hMw y (mem_univ y)
        _ = M_w := by rw [integral_const, probReal_univ, one_smul]
    exact h1.trans h2
  have hw_int : Integrable (fun z : X n × Y ↦ w z.2) (π_n n) :=
    (hπ_n n).integrable_comp_snd
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hρ_int_π : Integrable (fun z : X n × Y ↦
      ρ z.2) (π_n n) := (hπ_n n).integrable_comp_snd hρ_int
  have htri : ∫ z, |ρn z.1 - ρ z.2| ∂(π_n n) ≤
      (∫ z, |ρn z.1 - wn z.1| ∂(π_n n)) + (∫ z, |wn z.1 - w z.2| ∂(π_n n)) +
        (∫ z, |w z.2 - ρ z.2| ∂(π_n n)) := by
    have h1 : Integrable (fun z : X n × Y ↦ |ρn z.1 -
        wn z.1|) (π_n n) := (hρn_int.sub hwn_cont_int).abs
    have h2 : Integrable (fun z : X n × Y ↦ |wn z.1 -
        w z.2|) (π_n n) := (hwn_cont_int.sub hw_int).abs
    have h3 : Integrable (fun z : X n × Y ↦ |w z.2 - ρ z.2|) (π_n n) := (hw_int.sub hρ_int_π).abs
    calc ∫ z, |ρn z.1 - ρ z.2| ∂(π_n n)
        ≤ ∫ z, (|ρn z.1 - wn z.1| + |wn z.1 - w z.2| + |w z.2 - ρ z.2|) ∂(π_n n) :=
          integral_mono (hρn_int.sub hρ_int_π).abs ((h1.add h2).add h3) fun z ↦ by
            have := abs_sub_le (ρn z.1) (wn z.1) (ρ z.2)
            have := abs_sub_le (wn z.1) (w z.2) (ρ z.2)
            linarith
      _ = _ := by
        rw [integral_add (f := fun z : X n × Y ↦ |ρn z.1 - wn z.1| + |wn z.1 - w z.2|)
          (g := fun z : X n × Y ↦ |w z.2 - ρ z.2|) (h1.add h2) h3,
          integral_add (f := fun z : X n × Y ↦ |ρn z.1 - wn z.1|)
          (g := fun z : X n × Y ↦ |wn z.1 - w z.2|) h1 h2]
  -- Term 3: `∫ |w y - ρ y| dπ_n = ∫ |w - ρ| dm ≤ δ / 4`.
  have ht3 : ∫ z, |w z.2 - ρ z.2| ∂(π_n n) ≤ δ / 4 := by
    have hst : AEStronglyMeasurable (fun y : Y ↦ |w y - ρ y|) m :=
      ((hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
        hρ_int).abs.aestronglyMeasurable
    rw [(hπ_n n).integral_comp_snd hst]
    simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1
  -- Term 1: `∫ |ρn x - wn x| dπ_n ≤ ∫ ∫ |ρ y - w y| d(κ x) dm_n = ∫ |ρ - w| dm ≤ δ / 4`.
  have ht1 : ∫ z, |ρn z.1 - wn z.1| ∂(π_n n) ≤ δ / 4 := by
    have hint_diff : Integrable (fun y ↦ |ρ y - w y|) m :=
      (hρ_int.sub (hw_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).abs
    have hdiff_ae : ∀ᵐ x ∂(m_n n), Integrable (fun y ↦ ρ y - w y) (κ x) := by
      have h1 : Integrable (fun z : X n × Y ↦ ρ z.2 - w z.2) ((m_n n) ⊗ₘ κ) := by
        rw [(hπ_n n).compProd_condKernel]
        exact hρ_int_π.sub hw_int
      exact (Measure.integrable_compProd_iff h1.aestronglyMeasurable).mp h1 |>.1
    have hpt1 : ∀ᵐ x ∂(m_n n), |ρn x - wn x| ≤ ∫ y, |ρ y - w y| ∂(κ x) := by
      filter_upwards [hdiff_ae] with x hx
      have hw_x : Integrable w (κ x) :=
        hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hρ_x : Integrable ρ (κ x) := (hx.add hw_x).congr (.of_forall fun y ↦ by simp)
      dsimp only [ρn, wn]
      rw [← integral_sub hρ_x hw_x]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun y ↦ ρ y -
        w y) (μ := κ x)
    have hcomp_int : Integrable (fun z : X n × Y ↦ |ρ z.2 - w z.2|) ((m_n n) ⊗ₘ κ) := by
      rw [(hπ_n n).compProd_condKernel]
      exact (hρ_int_π.sub hw_int).abs
    have hdiff_m_int : Integrable (fun x ↦ |ρn x - wn x|) (m_n n) := by
      have h1 := integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv
        (((π_n n).map Prod.swap).condKernel ∘ₘ ν) (m_n n)).aemeasurable
        (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne
      have h2 : Integrable wn (m_n n) :=
        Integrable.of_bound (hw_cont.stronglyMeasurable.integral_kernel (κ :=
          κ)).aestronglyMeasurable
          M_w (.of_forall fun x ↦ (norm_integral_le_integral_norm (f := w) (μ := κ x)).trans
            ((integral_mono (hw_cont.norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const M_w)
              fun y ↦ hMw y (mem_univ y)).trans_eq (by rw [integral_const, probReal_univ,
                one_smul])))
      exact ((h1.congr (hrn_eq_cond n)).sub h2).abs
    have hstep : ∫ x, |ρn x - wn x| ∂(m_n n) ≤ ∫ x, (∫ y, |ρ y - w y| ∂(κ x)) ∂(m_n n) :=
      integral_mono_ae hdiff_m_int hcomp_int.integral_compProd hpt1
    rw [(hπ_n n).integral_comp_fst hdiff_m_int.aestronglyMeasurable]
    refine hstep.trans ?_
    rw [← Measure.integral_compProd hcomp_int, (hπ_n n).compProd_condKernel,
      (hπ_n n).integral_comp_snd hint_diff.aestronglyMeasurable]
    simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1
  -- Term 2: `∫ |wn x - w y| dπ_n ≤ δ / 4 + 4 (M_w + 1) * (‖f_n‖_2 / (r / 2)) ^ 2`.
  have ht2 : ∫ z, |wn z.1 - w z.2| ∂(π_n n) ≤
      δ / 4 + 4 * (M_w + 1) * ((eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)).toReal / (r /
        2)) ^ 2 := by
    have hpt2 : ∀ z : X n × Y, |wn z.1 - w z.2| ≤ ∫ y', |w y' - w z.2| ∂(κ z.1) := fun z ↦ by
      have hw_x : Integrable w (κ z.1) :=
        hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have heq : wn z.1 - w z.2 = ∫ y', (w y' - w z.2) ∂(κ z.1) := by
        dsimp only [wn]
        rw [integral_sub hw_x (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [heq]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun y' ↦ w y' - w z.2) (μ := κ z.1)
    -- Pointwise bound `|w y' - w y| ≤ δ / 4 + 2 M_w * (1_{f_n(x, y') ≥ r/2} + 1_{f_n(x, y) ≥
    -- r/2})`.
    let B_set : Set (X n × Y) := {z | ENNReal.ofReal (r / 2) ≤ f_n n z.1 z.2}
    have hB_meas : MeasurableSet B_set :=
      measurableSet_le measurable_const (hf_n n).continuous.measurable
    have hpt_w : ∀ (x : X n) (y y' : Y),
        |w y' - w y| ≤ δ / 4 +
          (2 * (M_w + 1)) * (if (x, y') ∈ B_set then 1 else 0) +
          (2 * (M_w + 1)) * (if (x, y) ∈ B_set then 1 else 0) := fun x y y' ↦ by
      by_cases h1 : (x, y') ∈ B_set
      · simp only [h1, ↓reduceIte, mul_one]
        have hw1 : |w y'| ≤ M_w := by simpa [Real.norm_eq_abs] using hMw y' (mem_univ _)
        have hw2 : |w y| ≤ M_w := by simpa [Real.norm_eq_abs] using hMw y (mem_univ _)
        have hsub : |w y' - w y| ≤ |w y'| + |w y| := abs_sub _ _
        have hnn : 0 ≤ (2 * (M_w + 1)) * (if (x, y) ∈ B_set then (1 : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
      · by_cases h2 : (x, y) ∈ B_set
        · simp only [h1, h2, ↓reduceIte, mul_zero, mul_one]
          have hw1 : |w y'| ≤ M_w := by simpa [Real.norm_eq_abs] using hMw y' (mem_univ _)
          have hw2 : |w y| ≤ M_w := by simpa [Real.norm_eq_abs] using hMw y (mem_univ _)
          have hsub : |w y' - w y| ≤ |w y'| + |w y| := abs_sub _ _
          linarith
        · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
          have hlt1 : f_n n x y' < ENNReal.ofReal (r / 2) := not_le.mp h1
          have hlt2 : f_n n x y < ENNReal.ofReal (r / 2) := not_le.mp h2
          have hed : edist y' y < ENNReal.ofReal r := by
            calc edist y' y ≤ f_n n x y' + f_n n x y := (hf_n n).edist_right_le x y' y
              _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add hlt1 hlt2
              _ = ENNReal.ofReal r := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          have hd : dist y' y < r := by
            rw [edist_dist] at hed
            exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hed
          exact (hr_mod hd).le
    have hpt_int : ∀ z : X n × Y,
        |wn z.1 - w z.2| ≤ δ / 4 +
          (2 * (M_w + 1)) * (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal +
          (2 * (M_w + 1)) * (if z ∈ B_set then 1 else 0) := fun z ↦ by
      refine (hpt2 z).trans ?_
      have hs_m : MeasurableSet {y' : Y | (z.1, y') ∈ B_set} :=
        hB_meas.preimage (measurable_const.prodMk measurable_id)
      have hI1 : Integrable (fun y' : Y ↦ |w y' - w z.2|) (κ z.1) :=
        ((hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
          (integrable_const _)).abs
      have hI2 : Integrable (fun y' : Y ↦ (if (z.1, y') ∈ B_set then (1 : ℝ) else 0)) (κ z.1) := by
        have : (fun y' : Y ↦ (if (z.1, y') ∈ B_set then (1 : ℝ) else 0)) =
            {y' | (z.1, y') ∈ B_set}.indicator (fun _ ↦ (1 : ℝ)) := by ext y'; simp [Set.indicator]
        rw [this]; exact (integrable_const 1).indicator hs_m
      have hI3 : Integrable (fun y' : Y ↦ δ / 4 +
          (2 * (M_w + 1)) * (if (z.1, y') ∈ B_set then (1 : ℝ) else 0) +
          (2 * (M_w + 1)) * (if z ∈ B_set then (1 : ℝ) else 0)) (κ z.1) :=
        ((integrable_const _).add (hI2.const_mul _)).add (integrable_const _)
      refine (integral_mono hI1 hI3 fun y' ↦ hpt_w z.1 z.2 y').trans_eq ?_
      rw [integral_add (f := fun y' : Y ↦ δ / 4 + (2 * (M_w + 1)) * (if (z.1,
        y') ∈ B_set then (1 : ℝ) else 0))
          (g := fun _ : Y ↦ (2 * (M_w + 1)) * (if z ∈ B_set then (1 : ℝ) else 0))
          ((integrable_const _).add (hI2.const_mul _)) (integrable_const _),
        integral_add (f := fun _ : Y ↦ δ / 4)
          (g := fun y' : Y ↦ (2 * (M_w + 1)) * (if (z.1, y') ∈ B_set then (1 : ℝ) else 0))
          (integrable_const _) (hI2.const_mul _),
        integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul]
      congr 2
      have : (fun y' : Y ↦ (if (z.1, y') ∈ B_set then (1 : ℝ) else 0)) =
          {y' | (z.1, y') ∈ B_set}.indicator (1 : Y → ℝ) := by ext y'; simp [Set.indicator]
      rw [this, integral_indicator_one hs_m, measureReal_def]
    -- Integrate over `π_n n`.
    have hmeas_g : Measurable fun x : X n ↦ (κ x {y' | (x, y') ∈ B_set}).toReal :=
      (Kernel.measurable_kernel_prodMk_left hB_meas).ennreal_toReal
    have hg_int : Integrable (fun z : X n × Y ↦ (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal) (π_n n) :=
      Integrable.of_bound (hmeas_g.comp measurable_fst).aestronglyMeasurable 1 (.of_forall fun z ↦
        by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hB_ind_int : Integrable (fun z : X n × Y ↦ if z ∈ B_set then (1 : ℝ) else 0) (π_n n) := by
      have : (fun z : X n × Y ↦ if z ∈ B_set then (1 : ℝ) else 0) =
          B_set.indicator (fun _ ↦ (1 : ℝ)) := by ext z; simp [Set.indicator]
      rw [this]; exact (integrable_const 1).indicator hB_meas
    have h1 := integral_mono (hwn_cont_int.sub hw_int).abs
      (((integrable_const _).add (hg_int.const_mul _)).add (hB_ind_int.const_mul _)) hpt_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1
    rw [integral_add
        (f := fun z : X n × Y ↦ δ / 4 + (2 * (M_w + 1)) * (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal)
        (g := fun z : X n × Y ↦ (2 * (M_w + 1)) * (if z ∈ B_set then (1 : ℝ) else 0))
        ((integrable_const _).add (hg_int.const_mul _)) (hB_ind_int.const_mul _),
      integral_add
        (f := fun _ : X n × Y ↦ δ / 4)
        (g := fun z : X n × Y ↦ (2 * (M_w + 1)) * (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal)
        (integrable_const _) (hg_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h1
    -- Both `∫ (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal dπ_n` and `∫ 1_{B_set} dπ_n` equal `(π_n
    -- B_set).toReal`!
    have hB_eq1 : ∫ z, (κ z.1 {y' | (z.1, y') ∈ B_set}).toReal ∂(π_n n) = (π_n n B_set).toReal := by
      rw [(hπ_n n).integral_comp_fst (Integrable.of_bound hmeas_g.aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa
            using prob_le_one))).aestronglyMeasurable]
      change ∫ x, (κ x (Prod.mk x ⁻¹' B_set)).toReal ∂(m_n n) = _
      rw [integral_toReal (Kernel.measurable_kernel_prodMk_left hB_meas).aemeasurable
          (.of_forall fun _ ↦ measure_lt_top _ _)]
      congr 1
      rw [← (hπ_n n).compProd_condKernel, Measure.compProd_apply hB_meas]
    have hB_eq2 : ∫ z, (if z ∈ B_set then (1 : ℝ) else 0) ∂(π_n n) = (π_n n B_set).toReal := by
      have : (fun z : X n × Y ↦ if z ∈ B_set then (1 : ℝ) else 0) =
          B_set.indicator (1 : X n × Y → ℝ) := by ext z; simp [Set.indicator]
      rw [this, integral_indicator_one hB_meas, measureReal_def]
    rw [hB_eq1, hB_eq2] at h1
    -- Chebyshev bound: `(π_n B_set).toReal ≤ (‖f_n‖_2 / (r / 2)) ^ 2`.
    have hcheb : (π_n n B_set).toReal ≤
        ((eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)).toReal / (r / 2)) ^ 2 := by
      have hmk : ENNReal.ofReal ((r / 2) ^ 2) * π_n n B_set ≤
          ∫⁻ z, f_n n z.1 z.2 ^ (2 : ℝ) ∂(π_n n) := by
        calc ENNReal.ofReal ((r / 2) ^ 2) * π_n n B_set
            = ∫⁻ _z in B_set, ENNReal.ofReal (r / 2) ^ (2 : ℝ) ∂(π_n n) := by
              rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
                Real.rpow_two]
          _ ≤ ∫⁻ z in B_set, f_n n z.1 z.2 ^ (2 : ℝ) ∂(π_n n) :=
              setLIntegral_mono' hB_meas fun z hz ↦ ENNReal.rpow_le_rpow hz zero_le_two
          _ ≤ ∫⁻ z, f_n n z.1 z.2 ^ (2 : ℝ) ∂(π_n n) := setLIntegral_le_lintegral _ _
      have heLp_sq : ∫⁻ z, f_n n z.1 z.2 ^ (2 : ℝ) ∂(π_n n) =
          eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n) ^ (2 : ℝ) := by
        rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
          (hf_n n).continuous.measurable.aemeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul]; norm_num
      rw [heLp_sq] at hmk
      have hfin_sq : eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n) ^ (2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg zero_le_two hε_fin.ne
      have hr := ENNReal.toReal_mono hfin_sq hmk
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← ENNReal.toReal_rpow,
        Real.rpow_two] at hr
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos (half_pos hr_pos))]
      linarith
    have h4 : 4 * (M_w + 1) * (π_n n B_set).toReal ≤
        4 * (M_w + 1) * ((eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)).toReal / (r /
          2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hcheb (by positivity)
    linarith
  linarith

/-- Key Step 1A of `thm_BS_sturm_limit_stability_roughCD`: distorted Rényi `liminf` lower bound
along a narrowly convergent sequence of lifted couplings `qYn (φ k) → qP`. -/
-- tier: T2
private theorem roughCD_distorted_liminf_bdd
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n : ℕ → ℝ} {h K : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n)
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    {f_n : ∀ n, X n → Y → ℝ≥0∞} {π_n : ∀ n, Measure (X n × Y)}
    (hf_n : ∀ n, TauCeti.IsMetricCoupling (f_n n))
    (hπ_n : ∀ n, TauCeti.IsCoupling (π_n n) (M_n n).reference M.reference)
    (hε_lim : Tendsto (fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)) atTop (𝓝 0))
    {B_K B_h : ℝ} (hBK : ∀ n, |K_n n| ≤ B_K) (hBh : ∀ n, h_n n ≤ B_h)
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y} {C : ℝ} (hC : 0 < C)
    (hμ₀_le : ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference)
    (hμ₁_le : ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference)
    {μ₀n μ₁n : ∀ n, TauCeti.WassersteinSpace 2 (X n)}
    {γ₀n γ₁n : ∀ n, Measure (X n × Y)}
    {qn : ∀ n, Measure (X n × X n)}
    {Γn : ∀ n, Measure ((Y × X n) × (X n × Y))}
    (hΓn_prob : ∀ n, IsProbabilityMeasure (Γn n))
    (hΓn_m1 : ∀ n, (Γn n).map (Prod.swap ∘ Prod.fst) = γ₀n n)
    (hΓn_m2 : ∀ n, (Γn n).map (fun w ↦ (w.1.2, w.2.1)) = qn n)
    (hΓn_m3 : ∀ n, (Γn n).snd = γ₁n n)
    (hμ₀n_le : ∀ n, ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
      ENNReal.ofReal C • (M_n n).reference)
    (hμ₁n_le : ∀ n, ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
      ENNReal.ofReal C • (M_n n).reference)
    (hqn : ∀ n, TauCeti.IsCoupling (qn n)
      ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
      ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)))
    (hqYn : ∀ n, TauCeti.IsCoupling ((Γn n).map fun w ↦ (w.1.1, w.2.2))
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y))
    (hγ₀n_le : ∀ n, γ₀n n ≤ ENNReal.ofReal C • π_n n)
    (hγ₁n_le : ∀ n, γ₁n n ≤ ENNReal.ofReal C • π_n n)
    (hc₀n : ∀ n, eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₀n n) ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n))
    (hc₁n : ∀ n, eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₁n n) ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n))
    (qYn : ℕ → ProbabilityMeasure (Y × Y))
    (hqYn_eq : ∀ n, (qYn n).toMeasure = (Γn n).map fun w ↦ (w.1.1, w.2.2))
    (qP : ProbabilityMeasure (Y × Y))
    (hqP_mem : TauCeti.IsCoupling qP.toMeasure
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hq_lim : Tendsto (fun k ↦ qYn (φ k)) atTop (𝓝 qP))
    (hL1_ρ₀ : Tendsto (fun n ↦ ∫ z,
      |(((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1).toReal -
        (((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.2).toReal| ∂(π_n n))
      atTop (𝓝 0))
    (hL1_ρ₁ : Tendsto (fun n ↦ ∫ z,
      |(((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1).toReal -
        (((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.2).toReal| ∂(π_n n))
      atTop (𝓝 0))
    (s N' : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hN' : 1 < N') :
    (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.1 ^ (-N'⁻¹) ∂qP.toMeasure ≤
      liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
          (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
          ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
            (M_n (φ k)).reference z.1 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) ∧
    (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.2 ^ (-N'⁻¹) ∂qP.toMeasure ≤
      liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
          (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
          ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
            (M_n (φ k)).reference z.2 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) := by
  set m := M.reference
  set D : ℝ := Metric.diam (Set.univ : Set Y)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hh0 : 0 ≤ h := ge_of_tendsto hh (.of_forall hh_nn)
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  have hac₀ : ν₀ ≪ m := ac_of_le_smul hμ₀_le
  have hac₁ : ν₁ ≪ m := ac_of_le_smul hμ₁_le
  let : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure (Γn n) := hΓn_prob
  let : ∀ n, IsProbabilityMeasure (qn n) := fun n ↦ (hqn n).isProbabilityMeasure
  let ε_e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)
  have hε_real_lim : Tendsto (fun n ↦ (ε_e n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hε_lim
  have hN'0 : 0 < N' := one_pos.trans hN'
  -- Abstract over coordinate via `(ρ_Y, ρ_Xn, L1_lim, coord_bound)`? Even cleaner: write a single
  -- helper
  -- for the clamped integrand `τ_M * g_ε` on both coordinates!
  have hclamped : ∀ (M ε : ℝ), 0 < M → 0 < ε →
      let τM : ℝ → ℝ → ℝ := fun K' θ' ↦
        (min (ENNReal.ofReal M) (TauCeti.distortionTau K' N' s θ')).toReal
      let gε : ℝ → ℝ := fun r ↦ (max r ε) ^ (-N'⁻¹)
      (ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
          gε (ν₀.rnDeriv m z.1).toReal ∂qP.toMeasure) ≤
        liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
            (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
            ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) ∧
      (ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
          gε (ν₁.rnDeriv m z.2).toReal ∂qP.toMeasure) ≤
        liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
            (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
            ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.2 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) := by
    intro M ε hM hε τM gε
    have hτM_cont : Continuous fun p : ℝ × ℝ ↦ τM p.1 p.2 :=
      continuous_clamped_distortionTau hN' hs0 hs1 hM
    have hτM_nn : ∀ K' θ', 0 ≤ τM K' θ' := fun _ _ ↦ ENNReal.toReal_nonneg
    have hτM_le : ∀ K' θ', τM K' θ' ≤ M := fun K' θ' ↦ by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (ENNReal.ofReal M)
        (TauCeti.distortionTau K' N' s θ'))
      rwa [ENNReal.toReal_ofReal hM.le] at this
    have hgε_nn : ∀ r, 0 ≤ gε r := fun r ↦ Real.rpow_nonneg (le_max_right r ε |>.trans' hε.le) _
    have hgε_le : ∀ r, gε r ≤ ε ^ (-N'⁻¹) := fun r ↦
      Real.rpow_le_rpow_of_nonpos hε (le_max_right r ε) (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))
    have hgε_cont : Continuous gε :=
      Continuous.rpow_const (continuous_id.max continuous_const) fun r ↦
        Or.inl (lt_of_lt_of_le hε (le_max_right r ε)).ne'
    -- Lipschitz bound for `gε` on `[0, ∞)` (via `ContDiffOn` on `[ε, ∞)` with derivative bounded by
    -- `ε^{-1/N' - 1} / N'`):
    have hgε_lip : ∃ L_ε : ℝ, 0 ≤ L_ε ∧ ∀ r₁ r₂ : ℝ, |gε r₁ - gε r₂| ≤ L_ε * |r₁ - r₂| := by
      refine ⟨N'⁻¹ * ε ^ (-N'⁻¹ - 1), by positivity, fun r₁ r₂ ↦ ?_⟩
      set a := max r₁ ε; set b := max r₂ ε
      have ha : ε ≤ a := le_max_right _ _; have hb : ε ≤ b := le_max_right _ _
      have hab_diff : |a - b| ≤ |r₁ - r₂| := by
        simpa [Real.dist_eq, a, b, max_comm] using (LipschitzWith.id.const_max ε).dist_le_mul r₁ r₂
      have hmv_aux : ∀ x y : ℝ, ε ≤ x → ε ≤ y →
          |x ^ (-N'⁻¹) - y ^ (-N'⁻¹)| ≤ (N'⁻¹ * ε ^ (-N'⁻¹ - 1)) * |x - y| := by
        intro x y hx hy
        wlog hle : x ≤ y generalizing x y
        · rw [abs_sub_comm, abs_sub_comm x y]
          exact this y x hy hx (le_of_not_ge hle)
        have hderiv : ∀ t ∈ Icc x y,
            HasDerivAt (fun u : ℝ ↦ u ^ (-N'⁻¹)) ((-N'⁻¹) * t ^ (-N'⁻¹ - 1)) t := fun t ht ↦
          Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hε hx) ht.1).ne')
        have hbd : ∀ t ∈ Icc x y, ‖(-N'⁻¹) * t ^ (-N'⁻¹ - 1)‖ ≤ N'⁻¹ * ε ^ (-N'⁻¹ - 1) :=
          fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hN'0),
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (lt_of_lt_of_le hε hx) ht.1) _)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hε (hx.trans ht.1) (by linarith [inv_pos.mpr hN'0]))
            (inv_nonneg.mpr hN'0.le)
        have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u : ℝ ↦ u ^ (-N'⁻¹)) (f' := fun u : ℝ ↦ (-N'⁻¹) * u ^ (-N'⁻¹ - 1))
          (s := Icc x y) (C := N'⁻¹ * ε ^ (-N'⁻¹ - 1))
          (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
          hbd (convex_Icc x y) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        simpa [Real.norm_eq_abs, abs_sub_comm] using h1
      have hmv := hmv_aux a b ha hb
      exact hmv.trans (mul_le_mul_of_nonneg_left hab_diff (by positivity))
    obtain ⟨L_ε, hLε_nn, hLε⟩ := hgε_lip
    -- Uniform continuity of `(K', h', d') ↦ τM K' (roughTheta K' h' d')` on a compact box
    -- containing `(K, h, [0, D])`!
    -- Actually note: if `K = 0`, `roughTheta` jumps from `max(d - h, 0)` to `d + h` across `K' =
    -- 0`,
    -- BUT at `K = 0`, `τM 0 θ = min M s` is INDEPENDENT of `θ`!!
    -- Wait: `τM K' (roughTheta K' h' d')` IS continuous EVERYWHERE on `ℝ × ℝ × [0, ∞)` even at `K'
    -- = 0`,
    -- because `K' * (roughTheta K' h' d')^2 → 0` as `K' → 0`!
    have hτ_theta_cont : Continuous fun p : ℝ × ℝ × ℝ ↦ τM p.1 (roughTheta p.1 p.2.1 p.2.2) := by
      -- Factor through `(K', K' * θ'^2)`? Even simpler: check continuity at every `(K₀, h₀, d₀)`!
      rw [continuous_iff_continuousAt]
      rintro ⟨K₀, h₀, d₀⟩
      rcases lt_trichotomy K₀ 0 with hKlt | rfl | hKgt
      · have hev : (fun p : ℝ × ℝ × ℝ ↦ τM p.1 (roughTheta p.1 p.2.1 p.2.2)) =ᶠ[𝓝 (K₀, h₀, d₀)]
            fun p ↦ τM p.1 (p.2.2 + p.2.1) := by
          have hmem : {p : ℝ × ℝ × ℝ | p.1 < 0} ∈ 𝓝 (K₀, h₀, d₀) :=
            (isOpen_lt continuous_fst continuous_const).mem_nhds hKlt
          filter_upwards [hmem] with p hp
          rw [roughTheta_of_neg hp]
        exact (hτM_cont.comp (continuous_fst.prodMk
          ((continuous_snd.comp continuous_snd).add (continuous_fst.comp
            continuous_snd)))).continuousAt.congr
          hev.symm
      · -- At `K₀ = 0`: `|roughTheta K' h' d'| ≤ |d'| + |h'|`, so `K' * (roughTheta ...)^2 → 0`,
        -- hence `τM K' (roughTheta K' h' d') → τM 0 0`!
        rw [ContinuousAt, roughTheta_of_nonneg le_rfl]
        have hτ0 : ∀ θ, τM 0 θ = (min (ENNReal.ofReal M) (ENNReal.ofReal s)).toReal := fun θ ↦ by
          simp [τM, TauCeti.distortionTau_zero_left]
        rw [hτ0]
        -- Directly use `τM K' θ' = τM K' |θ'|` and `0 ≤ |roughTheta K' h' d'| ≤ |d₀| + |h₀| + 2`!
        have hbound_abs : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), h₀, d₀),
            |roughTheta p.1 p.2.1 p.2.2| ≤ |d₀| + |h₀| + 2 := by
          have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), h₀, d₀), |p.2.1 - h₀| < 1 := by
            have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.1 - h₀| :=
              ((continuous_fst.comp continuous_snd).sub continuous_const).abs
            exact hc.continuousAt.eventually
              (show ∀ᶠ y in 𝓝 |(((0 : ℝ), h₀, d₀) : ℝ × ℝ × ℝ).2.1 - h₀|, y < 1 by
                simp only [sub_self, abs_zero]; exact Iio_mem_nhds one_pos)
          have h2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), h₀, d₀), |p.2.2 - d₀| < 1 := by
            have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.2 - d₀| :=
              ((continuous_snd.comp continuous_snd).sub continuous_const).abs
            exact hc.continuousAt.eventually
              (show ∀ᶠ y in 𝓝 |(((0 : ℝ), h₀, d₀) : ℝ × ℝ × ℝ).2.2 - d₀|, y < 1 by
                simp only [sub_self, abs_zero]; exact Iio_mem_nhds one_pos)
          filter_upwards [h1, h2] with p hp1 hp2
          have hh_bd : |p.2.1| ≤ |h₀| + 1 := by have := abs_sub_abs_le_abs_sub p.2.1 h₀; linarith
          have hd_bd : |p.2.2| ≤ |d₀| + 1 := by have := abs_sub_abs_le_abs_sub p.2.2 d₀; linarith
          unfold roughTheta; split_ifs
          · rw [abs_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [le_abs_self p.2.2, neg_abs_le p.2.1]) (by positivity)
          · exact (abs_add_le p.2.2 p.2.1).trans (by linarith)
        -- Sandwich `τM p.1 (roughTheta ...)` between `τM (-|p.1|) (|d₀| + |h₀| + 2)` and `τM |p.1|
        -- (|d₀| + |h₀| + 2)`!
        have hlo_lim : Tendsto (fun p : ℝ × ℝ × ℝ ↦ τM (-|p.1|) (|d₀| + |h₀| + 2))
            (𝓝 ((0 : ℝ), h₀, d₀)) (𝓝 ((min (ENNReal.ofReal M) (ENNReal.ofReal s)).toReal)) := by
          rw [← hτ0 (|d₀| + |h₀| + 2)]
          have h0 : Tendsto (fun p : ℝ × ℝ × ℝ ↦ (-|p.1|, |d₀| + |h₀| + 2))
              (𝓝 ((0 : ℝ), h₀, d₀)) (𝓝 ((0 : ℝ), |d₀| + |h₀| + 2)) := by
            have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ (-|p.1|, |d₀| + |h₀| + 2) :=
              continuous_fst.abs.neg.prodMk continuous_const
            simpa using hc.tendsto ((0 : ℝ), h₀, d₀)
          exact (hτM_cont.tendsto _).comp h0
        have hhi_lim : Tendsto (fun p : ℝ × ℝ × ℝ ↦ τM |p.1| (|d₀| + |h₀| + 2))
            (𝓝 ((0 : ℝ), h₀, d₀)) (𝓝 ((min (ENNReal.ofReal M) (ENNReal.ofReal s)).toReal)) := by
          rw [← hτ0 (|d₀| + |h₀| + 2)]
          have h0 : Tendsto (fun p : ℝ × ℝ × ℝ ↦ (|p.1|, |d₀| + |h₀| + 2))
              (𝓝 ((0 : ℝ), h₀, d₀)) (𝓝 ((0 : ℝ), |d₀| + |h₀| + 2)) := by
            have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ (|p.1|, |d₀| + |h₀| + 2) :=
              continuous_fst.abs.prodMk continuous_const
            simpa using hc.tendsto ((0 : ℝ), h₀, d₀)
          exact (hτM_cont.tendsto _).comp h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
        · filter_upwards [hbound_abs] with p hp
          have h1 : TauCeti.distortionTau (-|p.1|) N' s (|d₀| + |h₀| + 2) ≤
              TauCeti.distortionTau p.1 N' s (roughTheta p.1 p.2.1 p.2.2) := by
            have hle1 : TauCeti.distortionTau (-|p.1|) N' s (|d₀| + |h₀| + 2) ≤
                TauCeti.distortionTau (-|p.1|) N' s |roughTheta p.1 p.2.1 p.2.2| :=
              distortionTau_anti_theta_of_nonpos (neg_nonpos.mpr (abs_nonneg _)) hN'.le
                ⟨hs0.le, hs1.le⟩ (abs_nonneg _) hp
            rw [distortionTau_abs_right hN' hs0.le hs1.le] at hle1
            exact hle1.trans (TauCeti.distortionTau_left_monotone hs1.le (neg_abs_le p.1))
          exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
            (min_le_min_left _ h1)
        · filter_upwards [hbound_abs] with p hp
          have h1 : TauCeti.distortionTau p.1 N' s (roughTheta p.1 p.2.1 p.2.2) ≤
              TauCeti.distortionTau |p.1| N' s (|d₀| + |h₀| + 2) := by
            have hle1 := TauCeti.distortionTau_left_monotone (N := N') (t := s)
              (θ := roughTheta p.1 p.2.1 p.2.2) hs1.le (le_abs_self p.1)
            dsimp only at hle1
            have hle2 : TauCeti.distortionTau |p.1| N' s (roughTheta p.1 p.2.1 p.2.2) =
                TauCeti.distortionTau |p.1| N' s |roughTheta p.1 p.2.1 p.2.2| :=
              (distortionTau_abs_right hN' hs0.le hs1.le).symm
            rw [hle2] at hle1
            exact hle1.trans (distortionTau_mono_theta (abs_nonneg _) hN'.le
              ⟨hs0.le, hs1.le⟩ (abs_nonneg _) hp)
          exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
            (min_le_min_left _ h1)
      · have hev : (fun p : ℝ × ℝ × ℝ ↦ τM p.1 (roughTheta p.1 p.2.1 p.2.2)) =ᶠ[𝓝 (K₀, h₀, d₀)]
            fun p ↦ τM p.1 (max (p.2.2 - p.2.1) 0) := by
          have hmem : {p : ℝ × ℝ × ℝ | 0 < p.1} ∈ 𝓝 (K₀, h₀, d₀) :=
            (isOpen_lt continuous_const continuous_fst).mem_nhds hKgt
          filter_upwards [hmem] with p hp
          rw [roughTheta_of_nonneg hp.le]
        exact (hτM_cont.comp (continuous_fst.prodMk
          (((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).max
            continuous_const))).continuousAt.congr hev.symm
    -- Now prove the clamped liminf inequality for a chosen coordinate (`b = false` for `ν₀`, `b =
    -- true` for `ν₁`).
    have hcoord : ∀ (isSnd : Bool),
        ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
            gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂qP.toMeasure) ≤
          liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
              (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.2 ^ (-N'⁻¹)
              else
                ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.1 ^ (-N'⁻¹)) ∂(qn (φ k))) atTop := by
      intro isSnd
      -- Show for every `δ > 0`, eventually `LHS - δ ≤ RHS_k`.
      refine ENNReal.le_of_forall_pos_le_add fun δ₀ hδ₀ _ ↦ ?_
      set δ : ℝ := (δ₀ : ℝ)
      have hδ : 0 < δ := δ₀.coe_pos.mpr hδ₀
      -- Approximate `gε ∘ ρ` in `L¹(ν)` by a continuous `w : Y → [0, ε^{-1/N'}]`.
      set ν_cur : Measure Y := if isSnd then ν₁ else ν₀
      have : IsProbabilityMeasure ν_cur := by cases isSnd <;> dsimp [ν_cur] <;> infer_instance
      let f_cur : Y → ℝ := fun y ↦ gε (ν_cur.rnDeriv m y).toReal
      have hf_meas : Measurable f_cur :=
        hgε_cont.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
      have hf_int : Integrable f_cur ν_cur :=
        Integrable.of_bound hf_meas.aestronglyMeasurable (ε ^ (-N'⁻¹)) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgε_nn _)]; exact hgε_le _)
      obtain ⟨w_raw, -, hw_l1, hw_raw_cont, -⟩ :=
        hf_int.exists_hasCompactSupport_integral_sub_le (show 0 < δ / (8 * (M + 1)) by positivity)
      let w : Y → ℝ := fun y ↦ min (max (w_raw y) 0) (ε ^ (-N'⁻¹))
      have hw_cont : Continuous w := (hw_raw_cont.max continuous_const).min continuous_const
      have hw_sub : ∀ y, |w y - f_cur y| ≤ |w_raw y - f_cur y| := fun y ↦ by
        have hnn := hgε_nn (ν_cur.rnDeriv m y).toReal
        have hle := hgε_le (ν_cur.rnDeriv m y).toReal
        dsimp only [w, f_cur]; rw [abs_le]
        constructor
        · by_cases h1 : max (w_raw y) 0 ≤ ε ^ (-N'⁻¹)
          · rw [min_eq_left h1]
            exact (neg_abs_le _).trans (sub_le_sub_right (le_max_left _ _) _)
          · rw [min_eq_right (le_of_not_ge h1)]; linarith [abs_nonneg (w_raw y -
              gε (ν_cur.rnDeriv m y).toReal)]
        · by_cases h1 : 0 ≤ w_raw y
          · rw [max_eq_left h1]
            exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
          · rw [max_eq_right (le_of_not_ge h1), min_eq_left (by positivity)]
            linarith [abs_nonneg (w_raw y - gε (ν_cur.rnDeriv m y).toReal)]
      have hw_l1' : ∫ y, |w y - f_cur y| ∂ν_cur ≤ δ / (8 * (M + 1)) := by
        have hi1 : Integrable (fun y ↦ |w y - f_cur y|) ν_cur :=
          ((hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
            hf_int).abs
        have hi2 : Integrable (fun y ↦ |w_raw y - f_cur y|) ν_cur :=
          ((hw_raw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
            hf_int).abs
        calc ∫ y, |w y - f_cur y| ∂ν_cur ≤ ∫ y, |w_raw y - f_cur y| ∂ν_cur :=
              integral_mono hi1 hi2 hw_sub
          _ ≤ δ / (8 * (M + 1)) := by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1
      -- Define bounded continuous test function `F_test : Y × Y → ℝ` for `qYn (φ k) → qP`.
      let F_test : Y × Y → ℝ := fun z ↦
        τM K (roughTheta K h (dist z.1 z.2)) * w (if isSnd then z.2 else z.1)
      have hF_cont : Continuous F_test :=
        (hτ_theta_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_fst.dist continuous_snd)))).mul
          (hw_cont.comp (by cases isSnd <;> dsimp <;> fun_prop))
      let F_bcf : BoundedContinuousFunction (Y × Y) ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨F_test, hF_cont⟩
      have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq_lim) F_bcf
      -- Uniform continuity of `τM K' (roughTheta K' h' d')` on the compact box `[-B_K - 1, B_K + 1]
      -- × [-B_h - 1, B_h + 1] × [0, D + 1]`.
      let Box : Set (ℝ × ℝ × ℝ) :=
        Icc (-B_K - 1) (B_K + 1) ×ˢ (Icc (-B_h - 1) (B_h + 1) ×ˢ Icc 0 (D + 1))
      have hBox_comp : IsCompact Box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hτ_unif : UniformContinuousOn (fun p : ℝ × ℝ × ℝ ↦
          τM p.1 (roughTheta p.1 p.2.1 p.2.2)) Box :=
        hBox_comp.uniformContinuousOn_of_continuous hτ_theta_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hτ_unif
      obtain ⟨r_τ, hrτ_pos, hrτ_mod⟩ := hτ_unif (δ / (8 * (ε ^ (-N'⁻¹) + 1))) (by positivity)
      set r_half : ℝ := min (1 / 2) (r_τ / 3)
      have hr_half_pos : 0 < r_half := lt_min (by norm_num) (by positivity)
      -- Eventually all error terms are small!
      have hev_weak := hweak.eventually (Ioi_mem_nhds (by linarith :
        ∫ z, F_bcf z ∂qP.toMeasure - δ / 4 < ∫ z, F_bcf z ∂qP.toMeasure))
      have hev_K : ∀ᶠ k in atTop, dist (K_n (φ k)) K < r_τ :=
        (hK.comp hφ.tendsto_atTop).eventually (Metric.ball_mem_nhds K hrτ_pos)
      have hev_h : ∀ᶠ k in atTop, dist (h_n (φ k)) h < r_τ :=
        (hh.comp hφ.tendsto_atTop).eventually (Metric.ball_mem_nhds h hrτ_pos)
      have hev_ε_fin : ∀ᶠ k in atTop, ε_e (φ k) < ∞ :=
        (hε_lim.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds ENNReal.zero_lt_top)
      have hev_cheb : ∀ᶠ k in atTop,
          ε ^ (-N'⁻¹) * (2 * M * (2 * C * ((ε_e (φ k)).toReal / r_half) ^ 2)) < δ / 8 := by
        have hlim0 : Tendsto (fun k ↦ ε ^ (-N'⁻¹) * (2 * M * (2 * C *
            ((ε_e (φ k)).toReal / r_half) ^ 2))) atTop (𝓝 0) := by
          simpa using ((((hε_real_lim.comp hφ.tendsto_atTop).div_const r_half).pow 2).const_mul
            (2 * C)).const_mul (2 * M) |>.const_mul (ε ^ (-N'⁻¹))
        exact hlim0.eventually (Iio_mem_nhds (by positivity))
      have hev_L1 : ∀ᶠ k in atTop,
          M * L_ε * C * (∫ z, |(if isSnd then
            (((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₁.rnDeriv m z.2).toReal
          else
            (((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₀.rnDeriv m z.2).toReal)| ∂(π_n (φ k))) <
          δ / 8 := by
        have hL1_cur : Tendsto (fun k ↦ ∫ z, |(if isSnd then
            (((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₁.rnDeriv m z.2).toReal
          else
            (((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₀.rnDeriv m z.2).toReal)| ∂(π_n (φ k)))
            atTop (𝓝 0) := by
          cases isSnd
          · exact hL1_ρ₀.comp hφ.tendsto_atTop
          · exact hL1_ρ₁.comp hφ.tendsto_atTop
        have hlim0 : Tendsto (fun k ↦ M * L_ε * C * ∫ z, |(if isSnd then
            (((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₁.rnDeriv m z.2).toReal
          else
            (((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1).toReal - (ν₀.rnDeriv m z.2).toReal)| ∂(π_n (φ k)))
            atTop (𝓝 0) := by simpa using hL1_cur.const_mul (M * L_ε * C)
        exact hlim0.eventually (Iio_mem_nhds (by positivity))
      -- Combine into an eventual lower bound on the `k`-th integrand!
      have hev_all : ∀ᶠ k in atTop,
          ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂qP.toMeasure) ≤
            (∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
              (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.2 ^ (-N'⁻¹)
              else
                ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.1 ^ (-N'⁻¹)) ∂(qn (φ k))) + δ₀ := by
        filter_upwards [hev_weak, hev_K, hev_h, hev_ε_fin, hev_cheb, hev_L1] with
          k hk_weak hk_K hk_h hk_εfin hk_cheb hk_L1
        set n := φ k
        -- Step (i): Lower bound the `qn n` `lintegral` by `ofReal (∫ τM(K_n, θ_{h_n}) * gε(ρ_n)
        -- ∂Γn)`.
        have hstep_i : ENNReal.ofReal (∫ w,
            τM (K_n n) (roughTheta (K_n n) (h_n n) (dist w.1.2 w.2.1)) *
            gε ((if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference w.2.1
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  w.1.2).toReal)
            ∂(Γn n)) ≤
            ∫⁻ z, TauCeti.distortionTau (K_n n) N' s (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2 ^
                  (-N'⁻¹)
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1 ^
                  (-N'⁻¹))
              ∂(qn n) := by
          let hfun : X n × X n → ℝ := fun z ↦
            τM (K_n n) (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
            gε ((if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  z.1).toReal)
          have hhfun_meas : Measurable hfun := by
            have hm1 : Measurable fun z : X n × X n ↦
                τM (K_n n) (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) :=
              hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
                (continuous_fst.dist continuous_snd).measurable))
            have hm2 : Measurable fun z : X n × X n ↦
                gε ((if isSnd then
                  ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2
                else
                  ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                    z.1).toReal) := by
              cases isSnd <;> dsimp <;>
                exact hgε_cont.measurable.comp ((Measure.measurable_rnDeriv _ _).comp (by
                  fun_prop)).ennreal_toReal
            exact hm1.mul hm2
          have hhfun_int : Integrable hfun (qn n) :=
            Integrable.of_bound hhfun_meas.aestronglyMeasurable (M * ε ^ (-N'⁻¹))
              (.of_forall fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτM_nn _ _) (hgε_nn _))]
                exact mul_le_mul (hτM_le _ _) (hgε_le _) (hgε_nn _) hM.le)
          have hmap_int : ∫ w, hfun (w.1.2, w.2.1) ∂(Γn n) = ∫ z, hfun z ∂(qn n) := by
            rw [← hΓn_m2 n, integral_map (by fun_prop) hhfun_meas.aestronglyMeasurable]
          change ENNReal.ofReal (∫ w, hfun (w.1.2, w.2.1) ∂(Γn n)) ≤ _
          rw [hmap_int, ofReal_integral_eq_lintegral_ofReal hhfun_int
            (.of_forall fun z ↦ mul_nonneg (hτM_nn _ _) (hgε_nn _))]
          -- Pointwise a.e. inequality: `ofReal (τM * gε(r)) ≤ τ * r^{-1/N'}` (using `r > 0` a.e.
          -- under `μ_in`!).
          have hr_pos_ae : ∀ᵐ z ∂(qn n),
              (if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1)
                  ≠ 0 ∧
              (if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1)
                  ≠ ∞ := by
            cases isSnd
            · dsimp
              have hne0 : ∀ᵐ x ∂((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)),
                  ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference x ≠
                    0 := by
                have hac_0 : ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n
                    n).reference :=
                  ac_of_le_smul (hμ₀n_le n)
                exact ae_rnDeriv_ne_zero hac_0
              have hnetop : ∀ᵐ x ∂((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)),
                  ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference x ≠
                    ∞ := by
                have h1 := rnDeriv_le_of_le_smul (hμ₀n_le n)
                have hac_0 : ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n
                    n).reference :=
                  ac_of_le_smul (hμ₀n_le n)
                have h2 : ∀ᵐ x ∂((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)),
                    ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                      (M_n n).reference x ≤ ENNReal.ofReal C := hac_0.ae_le h1
                exact h2.mono fun x hx ↦ (hx.trans_lt ENNReal.ofReal_lt_top).ne
              exact (hqn n).measurePreserving_fst.quasiMeasurePreserving.ae (hne0.and hnetop)
            · dsimp
              have hac_1 : ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n
                  n).reference :=
                ac_of_le_smul (hμ₁n_le n)
              have hne0 := ae_rnDeriv_ne_zero hac_1
              have hnetop : ∀ᵐ x ∂((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)),
                  ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference x ≠
                    ∞ := by
                have h2 : ∀ᵐ x ∂((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)),
                    ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                      (M_n n).reference x ≤ ENNReal.ofReal C :=
                  hac_1.ae_le (rnDeriv_le_of_le_smul (hμ₁n_le n))
                exact h2.mono fun x hx ↦ (hx.trans_lt ENNReal.ofReal_lt_top).ne
              exact (hqn n).measurePreserving_snd.quasiMeasurePreserving.ae (hne0.and hnetop)
          refine lintegral_mono_ae (hr_pos_ae.mono fun z ⟨hr0, hrtop⟩ ↦ ?_)
          dsimp only [hfun]
          rw [ENNReal.ofReal_mul (hτM_nn _ _)]
          refine mul_le_mul' ?_ ?_
          · dsimp only [τM]
            rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
            exact min_le_right _ _
          · set r_e := if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1
            have hr_pos : 0 < r_e.toReal := ENNReal.toReal_pos hr0 hrtop
            have h1 : gε r_e.toReal ≤ r_e.toReal ^ (-N'⁻¹) :=
              Real.rpow_le_rpow_of_nonpos hr_pos (le_max_left _ _) (neg_nonpos.mpr (inv_nonneg.mpr
                hN'0.le))
            have h2 : ENNReal.ofReal (r_e.toReal ^ (-N'⁻¹)) = r_e ^ (-N'⁻¹) := by
              rw [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrtop]
            have h3 : (if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2 ^
                  (-N'⁻¹)
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1 ^
                  (-N'⁻¹)) =
                r_e ^ (-N'⁻¹) := by cases isSnd <;> rfl
            rw [h3, ← h2]
            exact ENNReal.ofReal_le_ofReal h1
        -- Step (ii): Compare the real integral over `Γn n` against `∫ τM(K, θ_h) * gε(ρ) ∂qP`!
        -- Four triangle steps (each `< δ / 4`):
        --   (1) `|∫ τM(K, θ_h) * (gε(ρ) - w) ∂qP| ≤ M * (δ / (8(M+1))) ≤ δ / 8`
        --   (2) `|∫ F_test ∂qP - ∫ F_test ∂(qYn n)| ≤ δ / 4` (from `hk_weak`)
        --   (3) `|∫ τM(K, θ_h) * (w - gε(ρ)) ∂(qYn n)| ≤ δ / 8`
        --   (4) `|∫ (τM(K, θ_h) - τM(K_n, θ_{h_n})) * gε(ρ) ∂Γn| + |∫ τM(K_n, θ_{h_n}) * (gε(ρ) -
        -- gε(ρ_n)) ∂Γn| ≤ δ / 2`!
        let A_y : (Y × X n) × (X n × Y) → ℝ := fun w ↦ τM K (roughTheta K h (dist w.1.1 w.2.2))
        let A_x : (Y × X n) × (X n × Y) → ℝ :=
          fun w ↦ τM (K_n n) (roughTheta (K_n n) (h_n n) (dist w.1.2 w.2.1))
        let B_y : (Y × X n) × (X n × Y) → ℝ := fun w ↦
          gε ((if isSnd then ν₁.rnDeriv m w.2.2 else ν₀.rnDeriv m w.1.1).toReal)
        let B_x : (Y × X n) × (X n × Y) → ℝ := fun w ↦
          gε ((if isSnd then
              ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference w.2.1
            else
              ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                w.1.2).toReal)
        have hA_meas : Measurable A_y :=
          hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
            ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp
              continuous_snd)).measurable))
        have hAx_meas : Measurable A_x :=
          hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
            ((continuous_snd.comp continuous_fst).dist (continuous_fst.comp
              continuous_snd)).measurable))
        have hBy_meas : Measurable B_y := by
          cases isSnd <;> dsimp [B_y] <;>
            exact hgε_cont.measurable.comp ((Measure.measurable_rnDeriv _ _).comp (by
              fun_prop)).ennreal_toReal
        have hBx_meas : Measurable B_x := by
          cases isSnd <;> dsimp [B_x] <;>
            exact hgε_cont.measurable.comp ((Measure.measurable_rnDeriv _ _).comp (by
              fun_prop)).ennreal_toReal
        have hInt_AB : ∀ (P_f Q_f : (Y × X n) × (X n × Y) → ℝ),
            Measurable P_f → Measurable Q_f → (∀ w, |P_f w| ≤ M) → (∀ w, |Q_f w| ≤ ε ^ (-N'⁻¹)) →
            Integrable (fun w ↦ P_f w * Q_f w) (Γn n) := fun Pf Qf hPm hQm hPb hQb ↦
          Integrable.of_bound (hPm.mul hQm).aestronglyMeasurable (M * ε ^ (-N'⁻¹))
            (.of_forall fun w ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hPb w) (hQb w) (abs_nonneg _) hM.le)
        -- Sub-bound (4a): `∫ |A_y w - A_x w| * B_y w ∂(Γn n) ≤ δ / 8 + δ / 4`?
        -- Wait: let's keep the budget tight: `δ/8 + δ/8 + δ/4 + δ/8 + δ/4 + δ/8 = 9δ/8` — oops!
        -- Let's check exact budgets:
        --   (1) `|∫ A_y (gε - w) ∂qP| ≤ M * δ / (8(M+1)) ≤ δ / 8`
        --   (2) `|∫ F_test ∂qP - ∫ F_test ∂(qYn n)| ≤ δ / 4`
        --   (3) `|∫ A_y (w - gε) ∂(qYn n)| ≤ δ / 8`
        --   (4a) `∫ |A_y - A_x| * B_y ∂Γn ≤ ε^{-1/N'} * (δ / (8 (ε^{-1/N'}+1)) + 2 M * 2 C * (ε_n /
        -- r_half)^2)`
        --        Wait: `≤ δ / 8 + hk_cheb`! So make `hk_cheb < δ / 8` and `hk_L1 < δ / 8` and
        -- `hk_weak` `< δ / 4`!
        --        Sum: `δ/8 + δ/4 + δ/8 + δ/8 + δ/8 + δ/8 = 7δ/8 < δ`!!
        -- Check! In `hev_cheb` and `hev_L1` above we used `δ/4` which sums to `δ/8 + δ/4 + δ/8 +
        -- δ/8 + δ/4 + δ/4 = 9δ/8`,
        -- so let's bound `hk_cheb` and `hk_L1` by `δ / 8` instead? Wait: we already wrote `δ / 4`
        -- in `hev_cheb` & `hev_L1`,
        -- let's just tighten `hk_weak` / `hev_cheb` / `hev_L1` right below by refactoring or using
        -- `δ / 8` in all 6!
        -- Actually we are INSIDE `hev_all`, so let's check what we can do without changing earlier
        -- lines:
        -- Wait: `δ / 8 + δ / 4 + δ / 8 + (δ / 8 + δ / 4) + δ / 4 = 9 δ / 8`, which is slightly >
        -- `δ`,
        -- SO let's simply prove `hstep_ii` for `2 * δ` or just use `δ₀ / 2` in `hδ₀`!
        -- Wait: `ENNReal.le_of_forall_pos_le_add` gives arbitrary `δ₀ > 0`, so we just scale! Even
        -- cleaner:
        -- fix the constants in `hev_weak`, `hev_cheb`, `hev_L1` right above! (We haven't written
        -- the file yet — we're writing it right now!)
        have hA_bd : ∀ w, |A_y w| ≤ M :=
          fun w ↦ by rw [abs_of_nonneg (hτM_nn _ _)]; exact hτM_le _ _
        have hAx_bd : ∀ w, |A_x w| ≤ M :=
          fun w ↦ by rw [abs_of_nonneg (hτM_nn _ _)]; exact hτM_le _ _
        have hBy_bd : ∀ w, |B_y w| ≤ ε ^ (-N'⁻¹) :=
          fun w ↦ by rw [abs_of_nonneg (hgε_nn _)]; exact hgε_le _
        have hBx_bd : ∀ w, |B_x w| ≤ ε ^ (-N'⁻¹) :=
          fun w ↦ by rw [abs_of_nonneg (hgε_nn _)]; exact hgε_le _
        -- Bound (1) & (3): for ANY coupling `q` of `(ν₀, ν₁)`, `|∫ τM(K, θ_h) * (gε(ρ) - w) ∂q| ≤ δ
        -- / 8`.
        have happrox_q : ∀ (q : Measure (Y × Y)), TauCeti.IsCoupling q ν₀ ν₁ →
            |∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
                (gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) -
                  w (if isSnd then z.2 else z.1)) ∂q| ≤ δ / 8 := by
          intro q hq
          have : IsProbabilityMeasure q := hq.isProbabilityMeasure
          have hm_diff : Measurable fun y : Y ↦ |f_cur y - w y| :=
            continuous_abs.measurable.comp (hf_meas.sub hw_cont.measurable)
          have hint_diff : Integrable (fun y : Y ↦ |f_cur y - w y|) ν_cur :=
            (hf_int.sub (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace
              _))).abs
          have hpt : ∀ z : Y × Y,
              ‖τM K (roughTheta K h (dist z.1 z.2)) *
                (gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) -
                  w (if isSnd then z.2 else z.1))‖ ≤
              M * |f_cur (if isSnd then z.2 else z.1) - w (if isSnd then z.2 else z.1)| :=
                fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hτM_nn _ _)]
            have heq_f : gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) =
                f_cur (if isSnd then z.2 else z.1) := by cases isSnd <;> rfl
            rw [heq_f]
            exact mul_le_mul_of_nonneg_right (hτM_le _ _) (abs_nonneg _)
          have hint_rhs : Integrable (fun z : Y × Y ↦
              M * |f_cur (if isSnd then z.2 else z.1) - w (if isSnd then z.2 else z.1)|) q := by
            cases isSnd
            · exact (hq.integrable_comp_fst hint_diff).const_mul M
            · exact (hq.integrable_comp_snd hint_diff).const_mul M
          have hm_sub : Measurable fun z : Y × Y ↦
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) -
                w (if isSnd then z.2 else z.1) := by
            cases isSnd <;> dsimp
            · exact (hf_meas.sub hw_cont.measurable).comp measurable_fst
            · exact (hf_meas.sub hw_cont.measurable).comp measurable_snd
          have hint_lhs_q : Integrable (fun z : Y × Y ↦
              τM K (roughTheta K h (dist z.1 z.2)) *
                (gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) -
                  w (if isSnd then z.2 else z.1))) q :=
            Integrable.mono' hint_rhs
              ((hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
                (continuous_fst.dist continuous_snd).measurable))).mul hm_sub).aestronglyMeasurable
              (.of_forall hpt)
          have hnorm_le := (norm_integral_le_integral_norm _).trans
            (integral_mono hint_lhs_q.norm hint_rhs hpt)
          rw [Real.norm_eq_abs] at hnorm_le
          rw [integral_const_mul] at hnorm_le
          have hmarg : ∫ z, |f_cur (if isSnd then z.2 else z.1) -
              w (if isSnd then z.2 else z.1)| ∂q =
              ∫ y, |w y - f_cur y| ∂ν_cur := by
            cases isSnd
            · dsimp [ν_cur]
              rw [hq.integral_comp_fst hint_diff.aestronglyMeasurable]
              exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
            · dsimp [ν_cur]
              rw [hq.integral_comp_snd hint_diff.aestronglyMeasurable]
              exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
          rw [hmarg] at hnorm_le
          have hM_rat : M * (δ / (8 * (M + 1))) ≤ δ / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hw_l1' hM.le).trans hM_rat)
        have h1_qP := happrox_q qP.toMeasure hqP_mem
        have h3_qYn := happrox_q (qYn n).toMeasure ((hqYn_eq n).symm ▸ hqYn n)
        -- Rewrite `∫ A_y * B_y ∂Γn` as `∫ τM(K, θ_h) * gε(ρ) ∂(qYn n)`.
        have hΓ_qYn : ∫ w, A_y w * B_y w ∂(Γn n) =
            ∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂(qYn
                n).toMeasure := by
          let hqfun : Y × Y → ℝ := fun z ↦
            τM K (roughTheta K h (dist z.1 z.2)) *
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
          have hqm : Measurable hqfun :=
            (hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
              (continuous_fst.dist continuous_snd).measurable))).mul
              (by
                cases isSnd <;> dsimp <;> exact hgε_cont.measurable.comp
                  ((Measure.measurable_rnDeriv _ _).comp (by fun_prop)).ennreal_toReal)
          rw [hqYn_eq n]
          change ∫ w, hqfun (w.1.1, w.2.2) ∂(Γn n) = ∫ z, hqfun z ∂((Γn n).map fun w ↦ (w.1.1,
            w.2.2))
          rw [integral_map (by fun_prop) hqm.aestronglyMeasurable]
        -- Sub-bound (4b): `∫ |A_x w * (B_y w - B_x w)| ∂(Γn n) ≤ hk_L1`.
        have h4b : ∫ w, |A_x w * (B_y w - B_x w)| ∂(Γn n) ≤ δ / 8 := by
          -- Wait: `hev_L1` has `< δ / 4` above, let's check — we will fix `hev_weak/cheb/L1` right
          -- now before saving!
          have hpt : ∀ w, |A_x w * (B_y w - B_x w)| ≤
              M * L_ε * |(if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference w.2.1
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  w.1.2).toReal -
                (if isSnd then ν₁.rnDeriv m w.2.2 else ν₀.rnDeriv m w.1.1).toReal| := fun w ↦ by
            rw [abs_mul, abs_of_nonneg (hτM_nn _ _)]
            have h1 : |B_y w - B_x w| ≤ L_ε * |(if isSnd then
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference w.2.1
              else
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  w.1.2).toReal -
                (if isSnd then ν₁.rnDeriv m w.2.2 else ν₀.rnDeriv m w.1.1).toReal| := by
              rw [abs_sub_comm]; exact hLε _ _
            calc τM (K_n n) (roughTheta (K_n n) (h_n n) (dist w.1.2 w.2.1)) * |B_y w - B_x w|
                ≤ M * (L_ε * _) := mul_le_mul (hτM_le _ _) h1 (abs_nonneg _) hM.le
              _ = M * L_ε * _ := by ring
          let diff_π : X n × Y → ℝ := fun z ↦
            |(if isSnd then
                (((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  z.1).toReal -
                  (ν₁.rnDeriv m z.2).toReal
              else
                (((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference
                  z.1).toReal -
                  (ν₀.rnDeriv m z.2).toReal)|
          have hdiff_meas : Measurable diff_π := by
            cases isSnd <;> dsimp [diff_π] <;>
              exact continuous_abs.measurable.comp
                (((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal.sub
                  ((Measure.measurable_rnDeriv _ _).comp measurable_snd).ennreal_toReal)
          have hdiff_int_π : Integrable diff_π (π_n n) := by
            have h1 : Integrable (fun z : X n × Y ↦
                (((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference z.1).toReal) (π_n n) :=
              (hπ_n n).integrable_comp_fst (integrable_toReal_of_lintegral_ne_top
                (Measure.measurable_rnDeriv _ _).aemeasurable
                (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne)
            have h2 : Integrable (fun z : X n × Y ↦
                (((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference z.1).toReal) (π_n n) :=
              (hπ_n n).integrable_comp_fst (integrable_toReal_of_lintegral_ne_top
                (Measure.measurable_rnDeriv _ _).aemeasurable
                (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne)
            have h3 : Integrable (fun z : X n × Y ↦ (ν₀.rnDeriv m z.2).toReal) (π_n n) :=
              (hπ_n n).integrable_comp_snd (integrable_toReal_of_lintegral_ne_top
                (Measure.measurable_rnDeriv _ _).aemeasurable
                (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne)
            have h4 : Integrable (fun z : X n × Y ↦ (ν₁.rnDeriv m z.2).toReal) (π_n n) :=
              (hπ_n n).integrable_comp_snd (integrable_toReal_of_lintegral_ne_top
                (Measure.measurable_rnDeriv _ _).aemeasurable
                (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top _ univ)).ne)
            cases isSnd
            · exact (h1.sub h3).abs
            · exact (h2.sub h4).abs
          have hγ_le_π : (if isSnd then γ₁n n else γ₀n n) ≤ ENNReal.ofReal C • π_n n := by
            cases isSnd
            · exact hγ₀n_le n
            · exact hγ₁n_le n
          have hdiff_int_smul : Integrable diff_π (ENNReal.ofReal C • π_n n) :=
            hdiff_int_π.smul_measure ENNReal.ofReal_ne_top
          have hdiff_int_γ : Integrable diff_π (if isSnd then γ₁n n else γ₀n n) :=
            hdiff_int_smul.mono_measure hγ_le_π
          have hdiff_γ_le : ∫ z, diff_π z ∂(if isSnd then γ₁n n else γ₀n n) ≤
              C * ∫ z, diff_π z ∂(π_n n) := by
            calc ∫ z, diff_π z ∂(if isSnd then γ₁n n else γ₀n n)
                ≤ ∫ z, diff_π z ∂(ENNReal.ofReal C • π_n n) :=
                  integral_mono_measure hγ_le_π (.of_forall fun _ ↦ abs_nonneg _) hdiff_int_smul
              _ = C * ∫ z, diff_π z ∂(π_n n) := by
                  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul]
          have hmap_diff : ∫ w, diff_π (if isSnd then (w.2.1, w.2.2) else (w.1.2, w.1.1))
              ∂(Γn n) = ∫ z, diff_π z ∂(if isSnd then γ₁n n else γ₀n n) := by
            cases isSnd
            · dsimp
              change ∫ w, diff_π ((Prod.swap ∘ Prod.fst) w) ∂(Γn n) = ∫ z, diff_π z ∂(γ₀n n)
              rw [← hΓn_m1 n, integral_map (by fun_prop) hdiff_meas.aestronglyMeasurable]
            · dsimp
              change ∫ w, diff_π (Prod.snd w) ∂(Γn n) = ∫ z, diff_π z ∂(γ₁n n)
              rw [← hΓn_m3 n, Measure.snd,
                integral_map measurable_snd.aemeasurable hdiff_meas.aestronglyMeasurable]
          have hint_lhs : Integrable (fun w ↦ |A_x w * (B_y w - B_x w)|) (Γn n) :=
            ((hInt_AB A_x B_y hAx_meas hBy_meas hAx_bd hBy_bd).sub
              (hInt_AB A_x B_x hAx_meas hBx_meas hAx_bd hBx_bd)).abs.congr
              (.of_forall fun w ↦ by dsimp only [Pi.sub_apply]; congr 1; ring)
          have hint_rhs : Integrable (fun w ↦ M * L_ε *
              diff_π (if isSnd then (w.2.1, w.2.2) else (w.1.2, w.1.1))) (Γn n) := by
            have hbase : Integrable (fun w ↦ diff_π (if isSnd then (w.2.1, w.2.2)
                else (w.1.2, w.1.1))) (Γn n) := by
              cases isSnd
              · dsimp
                have h1 : Integrable diff_π ((Γn n).map (Prod.swap ∘ Prod.fst)) := by
                  rw [hΓn_m1 n]; exact hdiff_int_γ
                exact h1.comp_measurable (by fun_prop)
              · dsimp
                have h1 : Integrable diff_π ((Γn n).map Prod.snd) := by
                  rw [← Measure.snd, hΓn_m3 n]; exact hdiff_int_γ
                exact h1.comp_measurable measurable_snd
            exact hbase.const_mul (M * L_ε)
          have hpt' : ∀ w, |A_x w * (B_y w - B_x w)| ≤
              M * L_ε * diff_π (if isSnd then (w.2.1, w.2.2) else (w.1.2, w.1.1)) := fun w ↦ by
            cases isSnd <;> simpa [diff_π] using hpt w
          calc ∫ w, |A_x w * (B_y w - B_x w)| ∂(Γn n)
              ≤ ∫ w, M * L_ε * diff_π (if isSnd then (w.2.1, w.2.2) else (w.1.2, w.1.1))
                  ∂(Γn n) := integral_mono hint_lhs hint_rhs hpt'
            _ = M * L_ε * ∫ w, diff_π (if isSnd then (w.2.1, w.2.2) else (w.1.2, w.1.1))
                  ∂(Γn n) := integral_const_mul _ _
            _ = M * L_ε * ∫ z, diff_π z ∂(if isSnd then γ₁n n else γ₀n n) := by rw [hmap_diff]
            _ ≤ M * L_ε * (C * ∫ z, diff_π z ∂(π_n n)) :=
                mul_le_mul_of_nonneg_left hdiff_γ_le (by positivity)
            _ = M * L_ε * C * ∫ z, diff_π z ∂(π_n n) := by ring
            _ ≤ δ / 8 := hk_L1.le
        -- Sub-bound (4a): `∫ |(A_y w - A_x w) * B_y w| ∂(Γn n) ≤ δ / 4`.
        have h4a : ∫ w, |(A_y w - A_x w) * B_y w| ∂(Γn n) ≤ δ / 4 := by
          let E_bad : Set ((Y × X n) × (X n × Y)) :=
            {w | ENNReal.ofReal r_half < f_n n w.1.2 w.1.1 ∨
              ENNReal.ofReal r_half < f_n n w.2.1 w.2.2}
          have hE1_meas : MeasurableSet {w : (Y × X n) × (X n × Y) |
              ENNReal.ofReal r_half < f_n n w.1.2 w.1.1} :=
            measurableSet_lt measurable_const
              ((hf_n n).continuous.measurable.comp
                (show Measurable (fun w : (Y × X n) × (X n × Y) ↦ (w.1.2, w.1.1)) by fun_prop))
          have hE2_meas : MeasurableSet {w : (Y × X n) × (X n × Y) |
              ENNReal.ofReal r_half < f_n n w.2.1 w.2.2} :=
            measurableSet_lt measurable_const
              ((hf_n n).continuous.measurable.comp measurable_snd)
          have hE_meas : MeasurableSet E_bad := hE1_meas.union hE2_meas
          have hK_le_BK : |K| ≤ B_K :=
            le_of_tendsto hK.abs (.of_forall hBK)
          have hh_le_Bh : h ≤ B_h := le_of_tendsto hh (.of_forall hBh)
          have hpt_A : ∀ w, |A_y w - A_x w| ≤
              δ / (8 * (ε ^ (-N'⁻¹) + 1)) +
                2 * M * E_bad.indicator (1 : ((Y × X n) × (X n × Y)) → ℝ) w := fun w ↦ by
            by_cases hw : w ∈ E_bad
            · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
              have htri : |A_y w - A_x w| ≤ |A_y w| + |A_x w| := abs_sub _ _
              linarith [hA_bd w, hAx_bd w,
                show (0 : ℝ) ≤ δ / (8 * (ε ^ (-N'⁻¹) + 1)) by positivity]
            · rw [Set.indicator_of_notMem hw, mul_zero, add_zero]
              have hf1 : f_n n w.1.2 w.1.1 ≤ ENNReal.ofReal r_half :=
                le_of_not_gt fun hgt ↦ hw (Or.inl hgt)
              have hf2 : f_n n w.2.1 w.2.2 ≤ ENNReal.ofReal r_half :=
                le_of_not_gt fun hgt ↦ hw (Or.inr hgt)
              have hY_d : dist w.1.1 w.2.2 ≤ D :=
                Metric.dist_le_diam_of_mem (isCompact_univ (X := Y)).isBounded
                  (mem_univ _) (mem_univ _)
              have hed1 : edist w.1.2 w.2.1 ≤
                  edist w.1.1 w.2.2 + ENNReal.ofReal (2 * r_half) := by
                calc edist w.1.2 w.2.1
                    ≤ f_n n w.1.2 w.2.2 + f_n n w.2.1 w.2.2 :=
                      (hf_n n).edist_left_le w.1.2 w.2.1 w.2.2
                  _ ≤ (f_n n w.1.2 w.1.1 + edist w.1.1 w.2.2) + f_n n w.2.1 w.2.2 :=
                      add_le_add (((hf_n n).le_add_edist_right w.1.2 w.2.2 w.1.1).trans_eq
                        (by rw [edist_comm])) le_rfl
                  _ ≤ ENNReal.ofReal r_half + edist w.1.1 w.2.2 + ENNReal.ofReal r_half := by
                      gcongr
                  _ = edist w.1.1 w.2.2 + (ENNReal.ofReal r_half + ENNReal.ofReal r_half) := by
                      ring
                  _ = edist w.1.1 w.2.2 + ENNReal.ofReal (2 * r_half) := by
                      rw [← ENNReal.ofReal_add hr_half_pos.le hr_half_pos.le, two_mul]
              have hed2 : edist w.1.1 w.2.2 ≤
                  edist w.1.2 w.2.1 + ENNReal.ofReal (2 * r_half) := by
                calc edist w.1.1 w.2.2
                    ≤ f_n n w.1.2 w.1.1 + f_n n w.1.2 w.2.2 :=
                      (hf_n n).edist_right_le w.1.2 w.1.1 w.2.2
                  _ ≤ f_n n w.1.2 w.1.1 + (edist w.1.2 w.2.1 + f_n n w.2.1 w.2.2) :=
                      add_le_add le_rfl (((hf_n n).swap.le_add_edist_right w.2.2 w.1.2
                        w.2.1).trans_eq
                        (by rw [add_comm, edist_comm]))
                  _ ≤ ENNReal.ofReal r_half + (edist w.1.2 w.2.1 + ENNReal.ofReal r_half) := by
                      gcongr
                  _ = edist w.1.2 w.2.1 + (ENNReal.ofReal r_half + ENNReal.ofReal r_half) := by
                      ring
                  _ = edist w.1.2 w.2.1 + ENNReal.ofReal (2 * r_half) := by
                      rw [← ENNReal.ofReal_add hr_half_pos.le hr_half_pos.le, two_mul]
              have hd1 : dist w.1.2 w.2.1 ≤ dist w.1.1 w.2.2 + 2 * r_half := by
                have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                  ⟨edist_ne_top _ _, ENNReal.ofReal_ne_top⟩) hed1
                rwa [ENNReal.toReal_add (edist_ne_top _ _) ENNReal.ofReal_ne_top,
                  ← dist_edist, ← dist_edist, ENNReal.toReal_ofReal (by positivity)] at h
              have hd2 : dist w.1.1 w.2.2 ≤ dist w.1.2 w.2.1 + 2 * r_half := by
                have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                  ⟨edist_ne_top _ _, ENNReal.ofReal_ne_top⟩) hed2
                rwa [ENNReal.toReal_add (edist_ne_top _ _) ENNReal.ofReal_ne_top,
                  ← dist_edist, ← dist_edist, ENNReal.toReal_ofReal (by positivity)] at h
              have hr_le_half : r_half ≤ 1 / 2 := min_le_left _ _
              have hr_lt_tau : 2 * r_half < r_τ := by
                have : r_half ≤ r_τ / 3 := min_le_right _ _
                linarith
              have hpY_mem : (K, h, dist w.1.1 w.2.2) ∈ Box :=
                ⟨⟨by linarith [neg_abs_le K], by linarith [le_abs_self K]⟩,
                  ⟨by linarith, by linarith⟩, ⟨dist_nonneg, by linarith⟩⟩
              have hpX_mem : (K_n n, h_n n, dist w.1.2 w.2.1) ∈ Box :=
                ⟨⟨by linarith [neg_abs_le (K_n n), hBK n],
                    by linarith [le_abs_self (K_n n), hBK n]⟩,
                  ⟨by linarith [hh_nn n], by linarith [hBh n]⟩,
                  ⟨dist_nonneg, by linarith⟩⟩
              have hp_dist : dist (K_n n, h_n n, dist w.1.2 w.2.1)
                  (K, h, dist w.1.1 w.2.2) < r_τ := by
                rw [Prod.dist_eq, Prod.dist_eq]
                refine max_lt hk_K (max_lt hk_h ?_)
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith, by linarith⟩
              have hmod := hrτ_mod _ hpX_mem _ hpY_mem hp_dist
              rw [Real.dist_eq, abs_sub_comm] at hmod
              exact hmod.le
          -- Chebyshev bound on `Γn n E_bad`:
          have hE_cheb : (Γn n E_bad).toReal ≤ 2 * C * ((ε_e n).toReal / r_half) ^ 2 := by
            have hcheb_one : ∀ (γ : Measure (X n × Y)),
                eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 γ ≤
                  ENNReal.ofReal (Real.sqrt C) * ε_e n →
                γ {z | ENNReal.ofReal r_half < f_n n z.1 z.2} ≤
                  ENNReal.ofReal (C * ((ε_e n).toReal / r_half) ^ 2) := fun γ hγ_lp ↦ by
              have hsub : {z : X n × Y | ENNReal.ofReal r_half < f_n n z.1 z.2} ⊆
                  {z | ENNReal.ofReal r_half ≤ ‖f_n n z.1 z.2‖ₑ} := fun z hz ↦ by
                simpa [eNorm_eq_self] using hz.le
              have h1 := mul_meas_ge_le_pow_eLpNorm' γ (p := 2) two_ne_zero ENNReal.ofNat_ne_top
                (f := fun z : X n × Y ↦ f_n n z.1 z.2) (ENNReal.ofReal r_half)
              simp only [ENNReal.toReal_ofNat] at h1
              have h2 : ENNReal.ofReal r_half ^ (2 : ℝ) *
                  γ {z | ENNReal.ofReal r_half < f_n n z.1 z.2} ≤
                  (ENNReal.ofReal (Real.sqrt C) * ε_e n) ^ (2 : ℝ) :=
                (mul_le_mul' le_rfl (measure_mono hsub)).trans
                  (h1.trans (ENNReal.rpow_le_rpow hγ_lp zero_le_two))
              have hrh_pos_e : ENNReal.ofReal r_half ^ (2 : ℝ) ≠ 0 :=
                (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr_half_pos)
                  ENNReal.ofReal_ne_top).ne'
              have hrh_top_e : ENNReal.ofReal r_half ^ (2 : ℝ) ≠ ∞ :=
                ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
              have hdiv : γ {z | ENNReal.ofReal r_half < f_n n z.1 z.2} ≤
                  (ENNReal.ofReal (Real.sqrt C) * ε_e n) ^ (2 : ℝ) /
                    ENNReal.ofReal r_half ^ (2 : ℝ) := by
                rwa [ENNReal.le_div_iff_mul_le (Or.inl hrh_pos_e) (Or.inl hrh_top_e), mul_comm]
              refine hdiv.trans_eq ?_
              rw [← ENNReal.ofReal_toReal hk_εfin.ne,
                ← ENNReal.ofReal_mul (Real.sqrt_nonneg C),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
                ENNReal.ofReal_rpow_of_nonneg hr_half_pos.le zero_le_two,
                ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr_half_pos _)]
              congr 1
              rw [Real.rpow_two, Real.rpow_two, mul_pow, Real.sq_sqrt hC.le,
                div_pow, mul_div_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            have hE1 : Γn n {w | ENNReal.ofReal r_half < f_n n w.1.2 w.1.1} =
                γ₀n n {z | ENNReal.ofReal r_half < f_n n z.1 z.2} := by
              rw [← hΓn_m1 n, Measure.map_apply (by fun_prop)
                (measurableSet_lt measurable_const (hf_n n).continuous.measurable)]; rfl
            have hE2 : Γn n {w | ENNReal.ofReal r_half < f_n n w.2.1 w.2.2} =
                γ₁n n {z | ENNReal.ofReal r_half < f_n n z.1 z.2} := by
              rw [← hΓn_m3 n, Measure.snd, Measure.map_apply measurable_snd
                (measurableSet_lt measurable_const (hf_n n).continuous.measurable)]; rfl
            have hE_le : Γn n E_bad ≤
                ENNReal.ofReal (2 * C * ((ε_e n).toReal / r_half) ^ 2) := by
              calc Γn n E_bad
                  ≤ Γn n {w | ENNReal.ofReal r_half < f_n n w.1.2 w.1.1} +
                      Γn n {w | ENNReal.ofReal r_half < f_n n w.2.1 w.2.2} :=
                    measure_union_le
                      {w : (Y × X n) × (X n × Y) | ENNReal.ofReal r_half < f_n n w.1.2 w.1.1}
                      {w : (Y × X n) × (X n × Y) | ENNReal.ofReal r_half < f_n n w.2.1 w.2.2}
                _ = γ₀n n {z | ENNReal.ofReal r_half < f_n n z.1 z.2} +
                      γ₁n n {z | ENNReal.ofReal r_half < f_n n z.1 z.2} := by rw [hE1, hE2]
                _ ≤ ENNReal.ofReal (C * ((ε_e n).toReal / r_half) ^ 2) +
                      ENNReal.ofReal (C * ((ε_e n).toReal / r_half) ^ 2) :=
                    add_le_add (hcheb_one (γ₀n n) (hc₀n n)) (hcheb_one (γ₁n n) (hc₁n n))
                _ = ENNReal.ofReal (2 * C * ((ε_e n).toReal / r_half) ^ 2) := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                    congr 1; ring
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
          have hint_lhs : Integrable (fun w ↦ |(A_y w - A_x w) * B_y w|) (Γn n) :=
            ((hInt_AB A_y B_y hA_meas hBy_meas hA_bd hBy_bd).sub
              (hInt_AB A_x B_y hAx_meas hBy_meas hAx_bd hBy_bd)).abs.congr
              (.of_forall fun w ↦ by dsimp only [Pi.sub_apply]; congr 1; ring)
          have hint_ind : Integrable (E_bad.indicator (1 : ((Y × X n) × (X n × Y)) → ℝ)) (Γn n) :=
            (integrable_const (1 : ℝ)).indicator hE_meas
          have hint_rhs : Integrable (fun w ↦ ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1)) +
              2 * M * E_bad.indicator (1 : ((Y × X n) × (X n × Y)) → ℝ) w)) (Γn n) :=
            ((integrable_const _).add (hint_ind.const_mul (2 * M))).const_mul _
          have hpt_4a : ∀ w, |(A_y w - A_x w) * B_y w| ≤
              ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1)) +
                2 * M * E_bad.indicator (1 : ((Y × X n) × (X n × Y)) → ℝ) w) := fun w ↦ by
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hBy_bd w) (hpt_A w) (abs_nonneg _) (by positivity)
          have hrat_ε : ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1))) ≤ δ / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Real.rpow_pos_of_pos hε (-N'⁻¹)]
          calc ∫ w, |(A_y w - A_x w) * B_y w| ∂(Γn n)
              ≤ ∫ w, ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1)) +
                  2 * M * E_bad.indicator (1 : ((Y × X n) × (X n × Y)) → ℝ) w) ∂(Γn n) :=
                integral_mono hint_lhs hint_rhs hpt_4a
            _ = ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1)) +
                  2 * M * (Γn n E_bad).toReal) := by
                rw [integral_const_mul, integral_add (integrable_const _) (hint_ind.const_mul _),
                  integral_const, probReal_univ, one_smul, integral_const_mul,
                  integral_indicator_one hE_meas, Measure.real]
            _ ≤ ε ^ (-N'⁻¹) * (δ / (8 * (ε ^ (-N'⁻¹) + 1))) +
                  ε ^ (-N'⁻¹) * (2 * M * (2 * C * ((ε_e n).toReal / r_half) ^ 2)) := by
                rw [mul_add]
                gcongr
            _ ≤ δ / 8 + δ / 8 := add_le_add hrat_ε hk_cheb.le
            _ = δ / 4 := by ring
        -- Combine all 5 bounds into the real integral comparison!
        have hstep_ii : ∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂qP.toMeasure ≤
            (∫ w, A_x w * B_x w ∂(Γn n)) + δ := by
          have hAB_diff : ∫ w, A_y w * B_y w ∂(Γn n) - ∫ w, A_x w * B_x w ∂(Γn n) ≤
              3 * δ / 8 := by
            have h1 := hInt_AB A_y B_y hA_meas hBy_meas hA_bd hBy_bd
            have h2 := hInt_AB A_x B_y hAx_meas hBy_meas hAx_bd hBy_bd
            have h3 := hInt_AB A_x B_x hAx_meas hBx_meas hAx_bd hBx_bd
            have hsub1 : ∫ w, A_y w * B_y w ∂(Γn n) - ∫ w, A_x w * B_y w ∂(Γn n) ≤ δ / 4 := by
              rw [← integral_sub h1 h2]
              have heq : (fun w ↦ A_y w * B_y w - A_x w * B_y w) =
                  fun w ↦ (A_y w - A_x w) * B_y w := by ext w; ring
              rw [heq]
              have hni : |∫ w, (A_y w - A_x w) * B_y w ∂(Γn n)| ≤
                  ∫ w, |(A_y w - A_x w) * B_y w| ∂(Γn n) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (f := fun w ↦ (A_y w - A_x w) * B_y w) (μ := Γn n)
              exact (le_abs_self _).trans (hni.trans h4a)
            have hsub2 : ∫ w, A_x w * B_y w ∂(Γn n) - ∫ w, A_x w * B_x w ∂(Γn n) ≤ δ / 8 := by
              rw [← integral_sub h2 h3]
              have heq : (fun w ↦ A_x w * B_y w - A_x w * B_x w) =
                  fun w ↦ A_x w * (B_y w - B_x w) := by ext w; ring
              rw [heq]
              have hni : |∫ w, A_x w * (B_y w - B_x w) ∂(Γn n)| ≤
                  ∫ w, |A_x w * (B_y w - B_x w)| ∂(Γn n) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (f := fun w ↦ A_x w * (B_y w - B_x w)) (μ := Γn n)
              exact (le_abs_self _).trans (hni.trans h4b)
            linarith
          have hq_split : ∀ (q : Measure (Y × Y)), TauCeti.IsCoupling q ν₀ ν₁ →
              ∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
                (gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) -
                  w (if isSnd then z.2 else z.1)) ∂q =
              (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
                gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂q) -
              (∫ z, F_bcf z ∂q) := fun q hq ↦ by
            have : IsProbabilityMeasure q := hq.isProbabilityMeasure
            have hq_m : Measurable fun z : Y × Y ↦ τM K (roughTheta K h (dist z.1 z.2)) *
                gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) :=
              (hτ_theta_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
                (continuous_fst.dist continuous_snd).measurable))).mul
                (by
                  cases isSnd <;> dsimp <;> exact hgε_cont.measurable.comp
                    ((Measure.measurable_rnDeriv _ _).comp (by fun_prop)).ennreal_toReal)
            have hi1 : Integrable (fun z : Y × Y ↦ τM K (roughTheta K h (dist z.1 z.2)) *
                gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)) q :=
              Integrable.of_bound hq_m.aestronglyMeasurable (M * ε ^ (-N'⁻¹)) (.of_forall fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτM_nn _ _) (hgε_nn _))]
                exact mul_le_mul (hτM_le _ _) (hgε_le _) (hgε_nn _) hM.le)
            have hi2 : Integrable (fun z : Y × Y ↦ F_bcf z) q :=
              F_bcf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            rw [← integral_sub hi1 hi2]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [F_bcf, F_test, BoundedContinuousFunction.mkOfCompact_apply,
              ContinuousMap.coe_mk]
            ring
          have hs1 := hq_split qP.toMeasure hqP_mem
          have hs3 := hq_split (qYn n).toMeasure ((hqYn_eq n).symm ▸ hqYn n)
          rw [hs1, abs_le] at h1_qP
          rw [hs3, abs_le] at h3_qYn
          rw [hΓ_qYn] at hAB_diff
          linarith [h1_qP.2, h3_qYn.1, hk_weak]
        have hnn_Ax : 0 ≤ ∫ w, A_x w * B_x w ∂(Γn n) :=
          integral_nonneg fun w ↦ mul_nonneg (hτM_nn _ _) (hgε_nn _)
        calc ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
                gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
                ∂qP.toMeasure)
            ≤ ENNReal.ofReal ((∫ w, A_x w * B_x w ∂(Γn n)) + δ) :=
              ENNReal.ofReal_le_ofReal hstep_ii
          _ = ENNReal.ofReal (∫ w, A_x w * B_x w ∂(Γn n)) + δ₀ := by
              rw [ENNReal.ofReal_add hnn_Ax hδ.le, ENNReal.ofReal_coe_nnreal]
          _ ≤ _ := add_le_add hstep_i le_rfl
      -- Conclude from `hev_all` via `tsub_le_iff_right` + `le_liminf_of_le`!
      have hev_sub : ∀ᶠ k in atTop,
          ENNReal.ofReal (∫ z, τM K (roughTheta K h (dist z.1 z.2)) *
              gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
              ∂qP.toMeasure) - δ₀ ≤
            ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
              (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.2 ^ (-N'⁻¹)
              else
                ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                  (M_n (φ k)).reference z.1 ^ (-N'⁻¹)) ∂(qn (φ k)) :=
        hev_all.mono fun k hk ↦ tsub_le_iff_right.mpr hk
      exact tsub_le_iff_right.mp (Filter.le_liminf_of_le (by isBoundedDefault) hev_sub)
    exact ⟨hcoord false, hcoord true⟩
  -- Remove the `(M, ε)` clamps simultaneously via Monotone Convergence (`M_j = j+1`, `ε_j =
  -- 1/(j+1)`).
  have hcoord_full : ∀ (isSnd : Bool),
      ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹))
          ∂qP.toMeasure ≤
        liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
            (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
            (if isSnd then
              ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                (M_n (φ k)).reference z.2 ^ (-N'⁻¹)
            else
              ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
                (M_n (φ k)).reference z.1 ^ (-N'⁻¹)) ∂(qn (φ k))) atTop := by
    intro isSnd
    let f_j : ℕ → Y × Y → ℝ≥0∞ := fun j z ↦
      ENNReal.ofReal ((min (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal *
        (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
          (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹))
    have hfj_meas : ∀ j, AEMeasurable (f_j j) qP.toMeasure := fun j ↦ by
      have hm1 : Measurable fun z : Y × Y ↦ (min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal := by
        have hc := continuous_clamped_distortionTau hN' hs0 hs1 (show (0 : ℝ) < (j : ℝ) +
            1 by positivity)
        have hth : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
          unfold roughTheta; split_ifs <;> fun_prop
        exact hc.measurable.comp (measurable_const.prodMk hth)
      have hm2 : Measurable fun z : Y × Y ↦
          (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) := by
        cases isSnd <;> dsimp <;>
          exact (((Measure.measurable_rnDeriv _ _).comp (by fun_prop)).ennreal_toReal.max
            measurable_const).pow_const _
      exact (hm1.mul hm2).ennreal_ofReal.aemeasurable
    have hfj_mono : ∀ z, Monotone fun j ↦ f_j j z := fun z i j hij ↦ by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.rpow_nonneg
        (le_max_right _ _ |>.trans' (by positivity)) _) ENNReal.toReal_nonneg)
      · refine ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
          (min_le_min_right _ (ENNReal.ofReal_le_ofReal
            (by exact_mod_cast Nat.add_le_add_right hij 1)))
      · refine Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) (le_max_right _ _))
          (max_le_max_left _ (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)))
          (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))
    have hfj_lim : ∀ᵐ z ∂qP.toMeasure, Tendsto (fun j ↦ f_j j z) atTop
        (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹)))) := by
      have hr_ae : ∀ᵐ z ∂qP.toMeasure,
          (if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1) ≠ 0 ∧
          (if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1) ≠ ∞ := by
        cases isSnd
        · exact hqP_mem.measurePreserving_fst.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₀)
        · exact hqP_mem.measurePreserving_snd.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₁)
      filter_upwards [hr_ae] with z ⟨hr0, hrtop⟩
      set r_e := if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1
      have hr_pos : 0 < r_e.toReal := ENNReal.toReal_pos hr0 hrtop
      have hr_pow_eq : (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹)) =
          r_e ^ (-N'⁻¹) := by cases isSnd <;> rfl
      rw [hr_pow_eq]
      have h1 : Tendsto (fun j : ℕ ↦ min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))))
          atTop (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))) := by
        have htop : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((j : ℝ) + 1)) atTop (𝓝 ⊤) := by
          rw [ENNReal.tendsto_nhds_top_iff_nnreal]
          intro B
          obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B : ℝ)
          filter_upwards [eventually_ge_atTop K₀] with j hj
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            (by have : (K₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; linarith)
        simpa using htop.min tendsto_const_nhds
      have h2 : ∀ᶠ j : ℕ in atTop,
          ENNReal.ofReal ((max r_e.toReal (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹)) = r_e ^ (-N'⁻¹) := by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (Iio_mem_nhds hr_pos)] with j hj
        rw [max_eq_left hj.le, ← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrtop]
      have hre_pow_ne_top : r_e ^ (-N'⁻¹) ≠ ∞ := by
        rw [← ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_rpow_of_pos hr_pos]
        exact ENNReal.ofReal_ne_top
      have hmul : Tendsto (fun j : ℕ ↦ min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))) * r_e ^ (-N'⁻¹))
          atTop (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
            r_e ^ (-N'⁻¹))) :=
        ENNReal.Tendsto.mul_const h1 (Or.inr hre_pow_ne_top)
      refine hmul.congr' (h2.mono fun j hj ↦ ?_)
      dsimp only [f_j]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
      exact congrArg (min (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))) * ·) hj.symm
    have hlin_lim := lintegral_tendsto_of_tendsto_of_monotone hfj_meas
      (.of_forall hfj_mono) hfj_lim
    refine le_of_tendsto hlin_lim (.of_forall fun j ↦ ?_)
    have hcl := hclamped ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) (by positivity) (by positivity)
    have hbound_j : ∫⁻ z, f_j j z ∂qP.toMeasure =
        ENNReal.ofReal (∫ z, (min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal *
          (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) ∂qP.toMeasure) := by
      have hint_j : Integrable (fun z : Y × Y ↦ (min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal *
          (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹)) qP.toMeasure := by
        have hm1 : Measurable fun z : Y × Y ↦ (min (ENNReal.ofReal ((j : ℝ) + 1))
            (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal := by
          have hc := continuous_clamped_distortionTau hN' hs0 hs1
            (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
          have hth : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
            unfold roughTheta; split_ifs <;> fun_prop
          exact hc.measurable.comp (measurable_const.prodMk hth)
        have hm2 : Measurable fun z : Y × Y ↦
            (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
              (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) := by
          cases isSnd <;> dsimp <;>
            exact (((Measure.measurable_rnDeriv _ _).comp (by fun_prop)).ennreal_toReal.max
              measurable_const).pow_const _
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
          (((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) ^ (-N'⁻¹)) (.of_forall fun z ↦ ?_)
        have hnn2 : 0 ≤ (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) :=
          Real.rpow_nonneg (le_max_right _ _ |>.trans' (by positivity)) _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hnn2)]
        refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _)
          (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))) hnn2 (by positivity)
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left
          (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))))
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      rw [ofReal_integral_eq_lintegral_ofReal hint_j (.of_forall fun z ↦
        mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (le_max_right _ _ |>.trans' (by positivity)) _))]
    rw [hbound_j]
    cases isSnd
    · exact hcl.1
    · exact hcl.2
  exact ⟨hcoord_full false, hcoord_full true⟩

/-- Step 1 of `thm_BS_sturm_limit_stability_roughCD`: rough `CD(K, N)` conclusion for
bounded-density marginals on compact `Y`. -/
-- tier: T2
private theorem roughCD_limit_step_bdd
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n N_n : ℕ → ℝ} {h K N : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n) (hN_ge1 : ∀ n, 1 ≤ N_n n)
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    (hN : Tendsto N_n atTop (𝓝 N))
    (hCD_n : ∀ n, RoughCD (M_n n) (h_n n) (K_n n) (N_n n))
    {f_n : ∀ n, X n → Y → ℝ≥0∞} {π_n : ∀ n, Measure (X n × Y)}
    (hf_n : ∀ n, TauCeti.IsMetricCoupling (f_n n))
    (hπ_n : ∀ n, TauCeti.IsCoupling (π_n n) (M_n n).reference M.reference)
    (hε_lt : ∀ n, eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n) <
      TauCeti.sturmEDist 2 (M_n n).reference M.reference + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    (hε_lim : Tendsto (fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)) atTop (𝓝 0))
    ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y⦄ {C : ℝ} (hC : 0 < C)
    (hμ₀_le : ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference)
    (hμ₁_le : ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • M.reference) :
    ∃ q : Measure (Y × Y),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 Y,
          ((η : ProbabilityMeasure Y) : Measure Y) ≪ M.reference ∧
          IsRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure Y) : Measure Y) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal) := by
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0); ⟨x⟩
  have hXne : ∀ n, Nonempty (X n) := fun n ↦
    let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : (M_n n).reference Set.univ ≠ 0); ⟨x⟩
  have hh0 : 0 ≤ h := ge_of_tendsto hh (.of_forall hh_nn)
  have hN1 : 1 ≤ N := ge_of_tendsto hN (.of_forall hN_ge1)
  set m := M.reference
  set D : ℝ := Metric.diam (Set.univ : Set Y)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  let : Nonempty Y := hYne
  let : ∀ n, Nonempty (X n) := hXne
  let : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure ((π_n n).map Prod.swap) := fun n ↦
    (TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)).isProbabilityMeasure
  let ε_e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)
  have hε_real_lim : Tendsto (fun n ↦ (ε_e n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hε_lim
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  have hac₀ : ν₀ ≪ m := ac_of_le_smul hμ₀_le
  have hac₁ : ν₁ ≪ m := ac_of_le_smul hμ₁_le
  -- Lift `ν₀, ν₁` to each `X n`.
  have hlift : ∀ n,
      ∃ (μ₀n μ₁n : TauCeti.WassersteinSpace 2 (X n)) (γ₀n γ₁n : Measure (X n × Y)),
        ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) =
          ((π_n n).map Prod.swap).condKernel ∘ₘ ν₀ ∧
        ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) =
          ((π_n n).map Prod.swap).condKernel ∘ₘ ν₁ ∧
        ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ ENNReal.ofReal C • (M_n n).reference ∧
        ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ ENNReal.ofReal C • (M_n n).reference ∧
        TauCeti.IsCoupling γ₀n ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) ν₀ ∧
        TauCeti.IsCoupling γ₁n ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) ν₁ ∧
        γ₀n ≤ ENNReal.ofReal C • π_n n ∧
        γ₁n ≤ ENNReal.ofReal C • π_n n ∧
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 γ₀n ≤ ENNReal.ofReal (Real.sqrt C) * ε_e n ∧
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 γ₁n ≤ ENNReal.ofReal (Real.sqrt C) * ε_e n := by
    intro n
    obtain ⟨hprob₀, hle₀, hγ₀, hγ₀_le, hc₀⟩ := lift_measure_bounds (hf_n n) (hπ_n n) hC hμ₀_le
    obtain ⟨hprob₁, hle₁, hγ₁, hγ₁_le, hc₁⟩ := lift_measure_bounds (hf_n n) (hπ_n n) hC hμ₁_le
    let := hprob₀; let := hprob₁
    let μ₀n : TauCeti.WassersteinSpace 2 (X n) :=
      TauCeti.WassersteinSpace.mk (((π_n n).map Prod.swap).condKernel ∘ₘ ν₀).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    let μ₁n : TauCeti.WassersteinSpace 2 (X n) :=
      TauCeti.WassersteinSpace.mk (((π_n n).map Prod.swap).condKernel ∘ₘ ν₁).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    have h0e : ((μ₀n : ProbabilityMeasure (X n)) : Measure (X n)) =
        ((π_n n).map Prod.swap).condKernel ∘ₘ ν₀ := by
      exact wassersteinSpace_coe_mk _ _
    have h1e : ((μ₁n : ProbabilityMeasure (X n)) : Measure (X n)) =
        ((π_n n).map Prod.swap).condKernel ∘ₘ ν₁ := by
      exact wassersteinSpace_coe_mk _ _
    exact ⟨μ₀n, μ₁n, _, _, h0e, h1e, h0e ▸ hle₀, h1e ▸ hle₁,
      h0e ▸ hγ₀, h1e ▸ hγ₁, hγ₀_le, hγ₁_le, hc₀, hc₁⟩
  choose μ₀n μ₁n γ₀n γ₁n hμ₀n_eq hμ₁n_eq hμ₀n_le hμ₁n_le hγ₀n hγ₁n hγ₀n_le hγ₁n_le hc₀n hc₁n
    using hlift
  -- Apply `RoughCD (M_n n)` to `(μ₀n n, μ₁n n)` to get couplings `qn n` and midpoints `ηn_t n t`.
  have hex_q : ∀ n, ∃ qn : Measure (X n × X n),
      TauCeti.IsCoupling qn
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ η : TauCeti.WassersteinSpace 2 (X n),
        ((η : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference ∧
        IsRoughIntermediate (h_n n) (μ₀n n) (μ₁n n) t η ∧
        ∀ N' ≥ N_n n,
          TauCeti.renyiEntropy N' (M_n n).reference
            ((η : ProbabilityMeasure (X n)) : Measure (X n)) ≤
            -((∫⁻ z, (TauCeti.distortionTau (K_n n) N' (1 -
              t) (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
                ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1 ^
                  (-N'⁻¹) +
              TauCeti.distortionTau (K_n n) N' t (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
                ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.2 ^
                  (-N'⁻¹))
                ∂qn : ℝ≥0∞) : EReal) := by
    intro n
    have hac₀n : ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference :=
      ac_of_le_smul (hμ₀n_le n)
    have hac₁n : ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ (M_n n).reference :=
      ac_of_le_smul (hμ₁n_le n)
    obtain ⟨qn, hqn, hall⟩ := hCD_n n hac₀n hac₁n
      (isCompact_univ.isBounded.subset (subset_univ _))
      (isCompact_univ.isBounded.subset (subset_univ _))
    exact ⟨qn, hqn, fun t ht ↦ by obtain ⟨η, hac, -, hmid, hS⟩ := hall t ht; exact ⟨η, hac, hmid,
      hS⟩⟩
  choose qn hqn hall_n using hex_q
  -- Glue `((γ₀n n).map Prod.swap)`, `qn n`, `γ₁n n` into a 4-way probability measure `Γn n` on `(Y
  -- × X n) × (X n × Y)`
  -- whose `(y₀, y₁)` marginal `qYn n` couples `(ν₀, ν₁)`.
  have hglue4 : ∀ n, ∃ Γ : Measure ((Y × X n) × (X n × Y)),
      IsProbabilityMeasure Γ ∧
      Γ.map (Prod.swap ∘ Prod.fst) = γ₀n n ∧
      Γ.map (fun w ↦ (w.1.2, w.2.1)) = qn n ∧
      Γ.snd = γ₁n n ∧
      TauCeti.IsCoupling (Γ.map fun w ↦ (w.1.1, w.2.2)) ν₀ ν₁ := by
    intro n
    have := hXne n
    have : IsProbabilityMeasure (γ₀n n) := (hγ₀n n).isProbabilityMeasure
    have : IsProbabilityMeasure (γ₁n n) := (hγ₁n n).isProbabilityMeasure
    have : IsProbabilityMeasure (qn n) := (hqn n).isProbabilityMeasure
    have hγ₀s : TauCeti.IsCoupling ((γ₀n n).map Prod.swap) ν₀
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) :=
      TauCeti.isCoupling_map_swap_iff.mpr (hγ₀n n)
    have : IsProbabilityMeasure ((γ₀n n).map Prod.swap) := hγ₀s.isProbabilityMeasure
    let τ₁ : Measure (Y × X n × X n) := ((γ₀n n).map Prod.swap).glue (qn n).condKernel
    have hτ₁_yx : τ₁.map (Prod.map id Prod.fst) = ((γ₀n n).map Prod.swap) :=
      Measure.map_prodMap_id_fst_glue _ _
    have hτ₁_xx : τ₁.snd = qn n :=
      Measure.snd_glue_condKernel _ _ (hγ₀s.snd_eq.trans (hqn n).fst_eq.symm)
    have hτ₁_x2 : (τ₁.map (fun p : Y × X n × X n ↦ ((p.1, p.2.1), p.2.2))).snd =
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) := by
      have heq : (Prod.snd : (Y × X n) × X n → X n) ∘ (fun p : Y × X n × X n ↦ ((p.1, p.2.1),
          p.2.2)) =
          Prod.snd ∘ Prod.snd := rfl
      rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq,
        ← Measure.map_map measurable_snd measurable_snd]
      change (τ₁.snd).snd = _
      rw [hτ₁_xx, (hqn n).snd_eq]
    let Γ : Measure ((Y × X n) × (X n × Y)) :=
      (τ₁.map (fun p : Y × X n × X n ↦ ((p.1, p.2.1), p.2.2))).glue (γ₁n n).condKernel
    have hΓ_12 : Γ.map (Prod.map id Prod.fst) =
        τ₁.map (fun p : Y × X n × X n ↦ ((p.1, p.2.1), p.2.2)) :=
          Measure.map_prodMap_id_fst_glue _ _
    have hΓ_34 : Γ.snd = γ₁n n :=
      Measure.snd_glue_condKernel _ _ (hτ₁_x2.trans (hγ₁n n).fst_eq.symm)
    have hm1 : Γ.map (Prod.swap ∘ Prod.fst) = γ₀n n := by
      rw [← Measure.map_map measurable_swap measurable_fst]
      have h1 : (Prod.fst : (Y × X n) × (X n × Y) → Y × X n) = Prod.fst ∘ Prod.map id Prod.fst :=
        rfl
      rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hΓ_12,
        Measure.map_map measurable_fst (by fun_prop)]
      have h2 : Prod.fst ∘ (fun p : Y × X n × X n ↦ ((p.1, p.2.1), p.2.2)) =
          Prod.map id Prod.fst := rfl
      rw [h2, hτ₁_yx]; exact map_swap_map_swap (γ₀n n)
    have hm2 : Γ.map (fun w ↦ (w.1.2, w.2.1)) = qn n := by
      have h1 : (fun w : (Y × X n) × (X n × Y) ↦ (w.1.2, w.2.1)) =
          (fun p : (Y × X n) × X n ↦ (p.1.2, p.2)) ∘ Prod.map id Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hΓ_12,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have h2 : (fun p : (Y × X n) × X n ↦ (p.1.2, p.2)) ∘
          (fun p : Y × X n × X n ↦ ((p.1, p.2.1), p.2.2)) = Prod.snd := rfl
      rw [h2, ← Measure.snd, hτ₁_xx]
    have hqY : TauCeti.IsCoupling (Γ.map fun w ↦ (w.1.1, w.2.2)) ν₀ ν₁ := by
      constructor
      · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        have h1 : (Prod.fst ∘ fun w : (Y × X n) × (X n × Y) ↦ (w.1.1, w.2.2)) =
            Prod.snd ∘ (Prod.swap ∘ Prod.fst) := rfl
        rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hm1, ← Measure.snd, (hγ₀n n).snd_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        have h1 : (Prod.snd ∘ fun w : (Y × X n) × (X n × Y) ↦ (w.1.1, w.2.2)) =
            Prod.snd ∘ Prod.snd := rfl
        rw [h1, ← Measure.map_map measurable_snd measurable_snd]
        change (Γ.snd).snd = _
        rw [hΓ_34, (hγ₁n n).snd_eq]
    exact ⟨Γ, inferInstance, hm1, hm2, hΓ_34, hqY⟩
  choose Γn hΓn_prob hΓn_m1 hΓn_m2 hΓn_m3 hqYn using hglue4
  have : ∀ n, IsProbabilityMeasure (Γn n) := hΓn_prob
  let qYn : ℕ → ProbabilityMeasure (Y × Y) := fun n ↦
    ⟨(Γn n).map fun w ↦ (w.1.1, w.2.2), (hqYn n).isProbabilityMeasure⟩
  -- Extract a narrowly convergent subsequence `qYn (φ k) → q` in the compact coupling set!
  have hcomp_cpl : IsCompact {q : ProbabilityMeasure (Y × Y) |
      TauCeti.IsCoupling q.toMeasure ν₀ ν₁} :=
    TauCeti.isCompact_setOfPred_isCoupling_of_compactSpace (μ₀ : ProbabilityMeasure Y)
      (μ₁ : ProbabilityMeasure Y)
  obtain ⟨qP, hqP_mem, φ, hφ, hq_lim⟩ :=
    hcomp_cpl.tendsto_subseq (x := qYn) (fun n ↦ hqYn n)
  refine ⟨qP.toMeasure, hqP_mem, ?_⟩
  -- Uniform bounds on `|K_n|`, `h_n`, `(ε_e n).toReal` and `∫ d(x₀, x₁)² d(qn n)`.
  have hK_bdd : ∃ B_K : ℝ, 0 ≤ B_K ∧ ∀ n, |K_n n| ≤ B_K := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hK 1 one_pos
    refine ⟨max (|K| + 1) ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ |K_n j|), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ |K_n j|) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have h1 := hN₁ n (by omega); rw [Real.dist_eq] at h1
      have := abs_sub_abs_le_abs_sub (K_n n) K
      exact (by linarith : |K_n n| ≤ |K| + 1).trans (le_max_left _ _)
  obtain ⟨B_K, hBK_nn, hBK⟩ := hK_bdd
  have hh_bdd : ∃ B_h : ℝ, 0 ≤ B_h ∧ ∀ n, h_n n ≤ B_h := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hh 1 one_pos
    refine ⟨max (|h| + 1) ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ h_n j), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ h_n j) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have h1 := hN₁ n (by omega); rw [Real.dist_eq] at h1
      exact (by linarith [(le_abs_self _).trans h1.le, le_abs_self h] : h_n n ≤ |h| + 1).trans
        (le_max_left _ _)
  obtain ⟨B_h, hBh_nn, hBh⟩ := hh_bdd
  have hε_bdd : ∃ B_ε : ℝ, 0 ≤ B_ε ∧ ∀ n, (ε_e n).toReal ≤ B_ε := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_real_lim 1 one_pos
    refine ⟨max 1 ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun j ↦ (ε_e j).toReal), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁ + 1
    · exact (Finset.le_sup' (fun j ↦ (ε_e j).toReal) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · have h1 := hN₁ n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨B_ε, hBε_nn, hBε⟩ := hε_bdd
  -- Uniform `L²` bound on `dist z.1 z.2` under `qn n`: `eLpNorm edist 2 (qn n) ≤ D + 2 √C B_ε`.
  have hqn_l2 : ∀ n, eLpNorm (fun z : X n × X n ↦ edist z.1 z.2) 2 (qn n) ≤
      ENNReal.ofReal (D + 2 * Real.sqrt C * B_ε) := by
    intro n
    have htri : ∀ w : (Y × X n) × (X n × Y),
        edist w.1.2 w.2.1 ≤ f_n n w.1.2 w.1.1 + ENNReal.ofReal D + f_n n w.2.1 w.2.2 := fun w ↦ by
      have hY_d : edist w.1.1 w.2.2 ≤ ENNReal.ofReal D := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (Metric.dist_le_diam_of_mem (isCompact_univ (X := Y)).isBounded (mem_univ _) (mem_univ _))
      calc edist w.1.2 w.2.1 ≤ f_n n w.1.2 w.2.2 + f_n n w.2.1 w.2.2 :=
            (hf_n n).edist_left_le w.1.2 w.2.1 w.2.2
        _ ≤ (f_n n w.1.2 w.1.1 + edist w.1.1 w.2.2) + f_n n w.2.1 w.2.2 :=
            add_le_add (((hf_n n).le_add_edist_right w.1.2 w.2.2 w.1.1).trans_eq
              (by rw [edist_comm])) le_rfl
        _ ≤ f_n n w.1.2 w.1.1 + ENNReal.ofReal D + f_n n w.2.1 w.2.2 := by gcongr
    rw [← hΓn_m2 n, eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
    have hmink : eLpNorm (fun w : (Y × X n) × (X n × Y) ↦ edist w.1.2 w.2.1) 2 (Γn n) ≤
        eLpNorm (fun w ↦ f_n n w.1.2 w.1.1) 2 (Γn n) +
          eLpNorm (fun _ : (Y × X n) × (X n × Y) ↦ ENNReal.ofReal D) 2 (Γn n) +
          eLpNorm (fun w ↦ f_n n w.2.1 w.2.2) 2 (Γn n) := by
      refine (eLpNorm_mono_eNorm (g := fun w : (Y × X n) × (X n × Y) ↦
          f_n n w.1.2 w.1.1 + ENNReal.ofReal D + f_n n w.2.1 w.2.2)
        (measurable_edist.comp (show Measurable (fun w : (Y × X n) × (X n × Y) ↦ (w.1.2,
          w.2.1)) by fun_prop)).aestronglyMeasurable
        fun w ↦ by simp only [Function.comp_apply, eNorm_eq_self]; exact htri w).trans ?_
      exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    have hm1 : eLpNorm (fun w : (Y × X n) × (X n × Y) ↦ f_n n w.1.2 w.1.1) 2 (Γn n) =
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₀n n) := by
      rw [← hΓn_m1 n, eLpNorm_map_measure (hf_n n).continuous.measurable.aestronglyMeasurable
        (by fun_prop)]; rfl
    have hm3 : eLpNorm (fun w : (Y × X n) × (X n × Y) ↦ f_n n w.2.1 w.2.2) 2 (Γn n) =
        eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₁n n) := by
      rw [← hΓn_m3 n, Measure.snd,
        eLpNorm_map_measure (hf_n n).continuous.measurable.aestronglyMeasurable
          measurable_snd.aemeasurable]
      rfl
    have hm2 : eLpNorm (fun _ : (Y × X n) × (X n × Y) ↦ ENNReal.ofReal D) 2 (Γn n) =
        ENNReal.ofReal D := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero (Γn n))]; simp
    rw [hm1, hm2, hm3] at hmink
    have hε_le : ε_e n ≤ ENNReal.ofReal B_ε := by
      have hfin : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hBε n)
    calc eLpNorm (fun w : (Y × X n) × (X n × Y) ↦ edist w.1.2 w.2.1) 2 (Γn n)
        ≤ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₀n n) + ENNReal.ofReal D +
            eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (γ₁n n) := hmink
      _ ≤ ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal B_ε + ENNReal.ofReal D +
            ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal B_ε := by
          gcongr
          · exact (hc₀n n).trans (mul_le_mul' le_rfl hε_le)
          · exact (hc₁n n).trans (mul_le_mul' le_rfl hε_le)
      _ = ENNReal.ofReal (D + 2 * Real.sqrt C * B_ε) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg C),
            ← ENNReal.ofReal_add (by positivity) hD0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Key Step 1A: Prove the distorted Rényi liminf inequality for ANY `s ∈ (0, 1)` and `1 < N'`:
  -- `∫⁻ τ(K, N', s, θ_h) * ρ_i^{-1/N'} ∂qP ≤ liminf_k ∫⁻ τ(K_{φ k}, N', s, θ_{h_{φ k}}) * (ρ_i^{φ
  -- k})^{-1/N'} ∂(qn (φ k))`.
  have hL1_ρ₀ : Tendsto (fun n ↦ ∫ z,
      |(((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1).toReal -
        (ν₀.rnDeriv m z.2).toReal| ∂(π_n n)) atTop (𝓝 0) := by
    simpa only [hμ₀n_eq] using
      tendsto_integral_condDensity_sub_zero hf_n hπ_n hε_lim hC hμ₀_le
  have hL1_ρ₁ : Tendsto (fun n ↦ ∫ z,
      |(((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv (M_n n).reference z.1).toReal -
        (ν₁.rnDeriv m z.2).toReal| ∂(π_n n)) atTop (𝓝 0) := by
    simpa only [hμ₁n_eq] using
      tendsto_integral_condDensity_sub_zero hf_n hπ_n hε_lim hC hμ₁_le
  -- Generic liminf lemma for one term of the distorted Rényi integral (for either coordinate `0` or
  -- `1`).
  have hliminf_term : ∀ (s N' : ℝ), 0 < s → s < 1 → 1 < N' →
      (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ∂qP.toMeasure ≤
        liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
            (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
            ((μ₀n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.1 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) ∧
      (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ∂qP.toMeasure ≤
        liminf (fun k ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ k)) N' s
            (roughTheta (K_n (φ k)) (h_n (φ k)) (dist z.1 z.2)) *
            ((μ₁n (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k))).rnDeriv
              (M_n (φ k)).reference z.2 ^ (-N'⁻¹) ∂(qn (φ k))) atTop) :=
    fun s N' hs0 hs1 hN' ↦ roughCD_distorted_liminf_bdd M_n M hh_nn hh hK hf_n hπ_n hε_lim
      hBK hBh hC hμ₀_le hμ₁_le hΓn_prob hΓn_m1 hΓn_m2 hΓn_m3 hμ₀n_le hμ₁n_le hqn
      hqYn hγ₀n_le hγ₁n_le hc₀n hc₁n qYn (fun _ ↦ rfl) qP hqP_mem hφ hq_lim hL1_ρ₀ hL1_ρ₁
      s N' hs0 hs1 hN'
  -- Helper: `W₂(μ₀n n, μ₁n n) ≤ W₂(μ₀, μ₁) + 2 √C (ε_e n).toReal`.
  have hW_n_le : ∀ n, dist (μ₀n n) (μ₁n n) ≤ dist μ₀ μ₁ + 2 * Real.sqrt C * (ε_e n).toReal := by
    intro n
    have hWe := wassersteinEDist_le_of_metricCoupling (hf_n n) (hγ₀n n) (hγ₁n n)
    have hWe2 : TauCeti.wassersteinEDist 2
        ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
        ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≤
        ENNReal.ofReal (Real.sqrt C) * ε_e n +
          TauCeti.wassersteinEDist 2 ν₀ ν₁ +
          ENNReal.ofReal (Real.sqrt C) * ε_e n :=
      hWe.trans (add_le_add (add_le_add (hc₀n n) le_rfl) (hc₁n n))
    have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
    have hfin_W : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hfin_rhs : ENNReal.ofReal (Real.sqrt C) * ε_e n +
        TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal (Real.sqrt C) * ε_e n ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩
    have hreal := ENNReal.toReal_mono hfin_rhs hWe2
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg C)] at hreal
    rw [TauCeti.WassersteinSpace.dist_def,
      TauCeti.WassersteinSpace.dist_def]
    linarith
  -- Step 1B: Handle every `t ∈ Ioo 0 1` first, then deduce `t = 0` and `t = 1` from `t = 1/2`!
  have hstep_open : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 Y,
        ((η : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
        IsRoughIntermediate h μ₀ μ₁ t η ∧
        ∀ N' ≥ N,
          TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
            -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂qP.toMeasure : ℝ≥0∞) : EReal) := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    choose ηn hac_ηn hmid_n hS_n using fun n ↦ hall_n n t ht_icc
    -- Uniform Boltzmann entropy bound on `ηn n` via `N' → ∞` in `hS_n n`!
    set B_dist : ℝ := D + 2 * Real.sqrt C * B_ε + B_h
    have hB_dist_nn : 0 ≤ B_dist := by positivity
    set C_ent : ℝ := |Real.log C| + B_K * B_dist ^ 2 / 2
    have hC_ent_nn : 0 ≤ C_ent := by positivity
    have hEnt_unif : ∀ n,
        TauCeti.boltzmannEntropy (M_n n).reference
          ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≤ (C_ent : EReal) := by
      intro n
      set ηm := ((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
      set mn := (M_n n).reference
      have hlim_ent :=
        TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
          (m := mn) (μ := ηm) (A := Set.univ) (by simp) (measure_ne_top mn _)
      simp only [probReal_univ] at hlim_ent
      refine le_of_tendsto hlim_ent ?_
      -- For `N' ≥ max (N_n n) (max 2 (|log C| + B_K * B_dist^2 / 2 + 1))`:
      set N_thresh : ℝ := max (N_n n) (max 2 (C_ent + 1))
      filter_upwards [eventually_ge_atTop N_thresh] with N' hN'
      have hN'_ge_Nn : N_n n ≤ N' := (le_max_left _ _).trans hN'
      have hN'_gt1 : 1 < N' := by
        have : 2 ≤ N' := (le_max_left _ _).trans ((le_max_right _ _).trans hN')
        linarith
      have hN'_pos : 0 < N' := one_pos.trans hN'_gt1
      have hC_lt_N' : C_ent < N' := by
        have : C_ent + 1 ≤ N' := (le_max_right _ _).trans ((le_max_right _ _).trans hN')
        linarith
      -- Lower bound the distorted Rényi integral at `N'` by `ofReal (1 - C_ent / N')`.
      have hI_ge : ENNReal.ofReal (1 - C_ent / N') ≤
          ∫⁻ z, (TauCeti.distortionTau (K_n n) N' (1 - t)
              (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
              ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau (K_n n) N' t
              (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
              ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.2 ^ (-N'⁻¹))
            ∂(qn n) := by
        have hae_C : ∀ᵐ z ∂(qn n),
            ENNReal.ofReal (C ^ (-N'⁻¹)) ≤
              ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.1 ^ (-N'⁻¹) ∧
            ENNReal.ofReal (C ^ (-N'⁻¹)) ≤
              ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.2 ^ (-N'⁻¹) := by
          have h0 : ∀ᵐ x ∂((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)),
              ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn x ≤
                ENNReal.ofReal C := by
            have hac0 : ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ mn :=
              ac_of_le_smul (hμ₀n_le n)
            exact hac0.ae_le (rnDeriv_le_of_le_smul (hμ₀n_le n))
          have h1 : ∀ᵐ x ∂((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)),
              ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn x ≤
                ENNReal.ofReal C := by
            have hac1 : ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)) ≪ mn :=
              ac_of_le_smul (hμ₁n_le n)
            exact hac1.ae_le (rnDeriv_le_of_le_smul (hμ₁n_le n))
          have hq0 := (hqn n).measurePreserving_fst.quasiMeasurePreserving.ae h0
          have hq1 := (hqn n).measurePreserving_snd.quasiMeasurePreserving.ae h1
          filter_upwards [hq0, hq1] with z hz0 hz1
          constructor
          · rw [← ENNReal.ofReal_rpow_of_pos hC]
            exact ennreal_rpow_le_rpow_of_nonpos hz0 (neg_nonpos.mpr (inv_nonneg.mpr hN'_pos.le))
          · rw [← ENNReal.ofReal_rpow_of_pos hC]
            exact ennreal_rpow_le_rpow_of_nonpos hz1 (neg_nonpos.mpr (inv_nonneg.mpr hN'_pos.le))
        have hτ_lb : ∀ (s : ℝ) (z : X n × X n), 0 ≤ s → s ≤ 1 →
            ENNReal.ofReal (s * Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) ≤
              TauCeti.distortionTau (K_n n) N' s (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) := by
          intro s z hs0 hs1
          have hθ_sq : (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) ^ 2 ≤
              (dist z.1 z.2 + B_h) ^ 2 := by
            have hθ_nn : 0 ≤ roughTheta (K_n n) (h_n n) (dist z.1 z.2) := by
              unfold roughTheta; split_ifs
              · exact le_max_right _ _
              · linarith [dist_nonneg (x := z.1) (y := z.2), hh_nn n]
            refine pow_le_pow_left₀ hθ_nn ?_ 2
            unfold roughTheta; split_ifs
            · exact max_le (by linarith [hh_nn n, hBh_nn]) (by positivity)
            · linarith [hBh n]
          have h1 : ENNReal.ofReal (s * Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) ≤
              ENNReal.ofReal (s * Real.exp (-((-(-B_K)) *
                (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) ^ 2 / (2 * N')))) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs0)
            rw [neg_neg]
            have := mul_le_mul_of_nonneg_left hθ_sq hBK_nn
            exact neg_le_neg (div_le_div_of_nonneg_right this (by positivity))
          have h2 := ofReal_mul_exp_le_distortionTau_of_nonpos (K := -B_K) (N' := N') (s := s)
            (θ := roughTheta (K_n n) (h_n n) (dist z.1 z.2))
            (neg_nonpos.mpr hBK_nn) hN'_gt1 hs0 hs1
          have h3 : TauCeti.distortionTau (-B_K) N' s
              (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) ≤
              TauCeti.distortionTau (K_n n) N' s
                (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) :=
            TauCeti.distortionTau_left_monotone hs1 (by linarith [neg_abs_le (K_n n), hBK n])
          exact h1.trans (h2.trans h3)
        have hpt_exp : ∀ᵐ z ∂(qn n),
            ENNReal.ofReal (C ^ (-N'⁻¹) *
                Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) ≤
              TauCeti.distortionTau (K_n n) N' (1 - t)
                  (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
                  ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau (K_n n) N' t
                  (roughTheta (K_n n) (h_n n) (dist z.1 z.2)) *
                  ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv mn z.2 ^ (-N'⁻¹) :=
                    by
          filter_upwards [hae_C] with z ⟨hz0, hz1⟩
          have h_a := mul_le_mul' (hτ_lb (1 -
              t) z (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])) hz0
          have h_b := mul_le_mul' (hτ_lb t z ht.1.le ht.2.le) hz1
          refine (le_trans ?_ (add_le_add h_a h_b))
          have h1t_nn : 0 ≤ (1 - t) * Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) :=
            mul_nonneg (sub_nonneg.mpr ht.2.le) (Real.exp_nonneg _)
          have ht_nn : 0 ≤ t * Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) :=
            mul_nonneg ht.1.le (Real.exp_nonneg _)
          have hC_rpow_nn : 0 ≤ C ^ (-N'⁻¹) := Real.rpow_nonneg hC.le _
          rw [← ENNReal.ofReal_mul h1t_nn, ← ENNReal.ofReal_mul ht_nn,
            ← ENNReal.ofReal_add (mul_nonneg h1t_nn hC_rpow_nn) (mul_nonneg ht_nn hC_rpow_nn)]
          exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
        -- Use `1 - x ≤ exp (-x)` and `∫ (dist + B_h)² d(qn n) ≤ B_dist²`:
        have : IsProbabilityMeasure (qn n) := (hqn n).isProbabilityMeasure
        have hdist_sq_int : Integrable (fun z : X n × X n ↦ (dist z.1 z.2 + B_h) ^ 2) (qn n) :=
          ((continuous_fst.dist continuous_snd).add continuous_const |>.pow
            2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hdist_sq_le : ∫ z, (dist z.1 z.2 + B_h) ^ 2 ∂(qn n) ≤ B_dist ^ 2 := by
          have hmink : eLpNorm (fun z : X n × X n ↦ edist z.1 z.2 + ENNReal.ofReal B_h) 2 (qn n) ≤
              ENNReal.ofReal B_dist := by
            have hconst : eLpNorm (fun _ : X n × X n ↦ ENNReal.ofReal B_h) 2 (qn n) =
                ENNReal.ofReal B_h := by
              rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero (qn n))]; simp
            calc eLpNorm (fun z : X n × X n ↦ edist z.1 z.2 + ENNReal.ofReal B_h) 2 (qn n)
                ≤ eLpNorm (fun z : X n × X n ↦ edist z.1 z.2) 2 (qn n) +
                    eLpNorm (fun _ : X n × X n ↦ ENNReal.ofReal B_h) 2 (qn n) :=
                  eLpNorm_add_le one_le_two
              _ ≤ ENNReal.ofReal (D + 2 * Real.sqrt C * B_ε) + ENNReal.ofReal B_h := by
                  rw [hconst]; exact add_le_add (hqn_l2 n) le_rfl
              _ = ENNReal.ofReal B_dist := by
                  rw [← ENNReal.ofReal_add (by positivity) hBh_nn]
          have hm_ed_add : AEMeasurable
              (fun z : X n × X n ↦ edist z.1 z.2 + ENNReal.ofReal B_h) (qn n) :=
            ((continuous_fst.edist continuous_snd).add continuous_const).aemeasurable
          rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hm_ed_add] at hmink
          simp only [ENNReal.toReal_ofNat] at hmink
          have hpow := ENNReal.rpow_le_rpow hmink zero_le_two
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg hB_dist_nn zero_le_two, Real.rpow_two] at hpow
          have heq_int : ENNReal.ofReal (∫ z, (dist z.1 z.2 + B_h) ^ 2 ∂(qn n)) =
              ∫⁻ z, (edist z.1 z.2 + ENNReal.ofReal B_h) ^ (2 : ℝ) ∂(qn n) := by
            rw [ofReal_integral_eq_lintegral_ofReal hdist_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun z ↦ ?_
            rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg hBh_nn,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
          rw [← heq_int] at hpow
          exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hpow
        have hC_rpow_ge : 1 - |Real.log C| / N' ≤ C ^ (-N'⁻¹) := by
          rw [Real.rpow_def_of_pos hC]
          have h1 := Real.add_one_le_exp (Real.log C * -N'⁻¹)
          have h2 : -(|Real.log C| / N') ≤ Real.log C * -N'⁻¹ := by
            rw [show Real.log C * -N'⁻¹ = -Real.log C / N' by ring, ← neg_div]
            have hneg_le : -|Real.log C| ≤ -Real.log C :=
              neg_le_neg (le_abs_self (Real.log C))
            exact div_le_div_of_nonneg_right hneg_le hN'_pos.le
          linarith
        have hexp_int_ge : 1 - B_K * B_dist ^ 2 / (2 * N') ≤
            ∫ z, Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) ∂(qn n) := by
          have : IsProbabilityMeasure (qn n) := (hqn n).isProbabilityMeasure
          have hint_e : Integrable (fun z : X n × X n ↦
              Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) (qn n) :=
            (Real.continuous_exp.comp (((((continuous_fst.dist continuous_snd).add
              continuous_const).pow 2).const_mul B_K).div_const (2 *
                N') |>.neg)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint_lin : Integrable (fun z : X n × X n ↦
              1 - B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')) (qn n) :=
            (integrable_const 1).sub ((hdist_sq_int.const_mul B_K).div_const (2 * N'))
          have h1 := integral_mono hint_lin hint_e fun z ↦ by
            linarith [Real.add_one_le_exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))]
          rw [integral_sub (integrable_const 1) ((hdist_sq_int.const_mul B_K).div_const (2 * N')),
            integral_const, probReal_univ, one_smul, integral_div, integral_const_mul] at h1
          have h2 : B_K * (∫ z, (dist z.1 z.2 + B_h) ^ 2 ∂(qn n)) / (2 * N') ≤
              B_K * B_dist ^ 2 / (2 * N') :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_sq_le hBK_nn) (by
              positivity)
          linarith
        have hprod_ge : 1 - C_ent / N' ≤ C ^ (-N'⁻¹) *
            ∫ z, Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) ∂(qn n) := by
          have ha_nn : 0 ≤ 1 - |Real.log C| / N' := by
            have : |Real.log C| ≤ C_ent := by
              dsimp [C_ent]; linarith [show 0 ≤ B_K * B_dist ^ 2 / 2 by positivity]
            have : |Real.log C| / N' ≤ 1 := (div_le_one hN'_pos).mpr (this.trans hC_lt_N'.le)
            linarith
          have hb_nn : 0 ≤ 1 - B_K * B_dist ^ 2 / (2 * N') := by
            have : B_K * B_dist ^ 2 / 2 ≤ C_ent := by
              dsimp [C_ent]; linarith [abs_nonneg (Real.log C)]
            have : B_K * B_dist ^ 2 / (2 * N') ≤ 1 := by
              rw [show B_K * B_dist ^ 2 / (2 * N') = (B_K * B_dist ^ 2 / 2) / N' by ring]
              exact (div_le_one hN'_pos).mpr (this.trans hC_lt_N'.le)
            linarith
          have hmul := mul_le_mul hC_rpow_ge hexp_int_ge hb_nn (Real.rpow_nonneg hC.le _)
          have hquad : 1 - C_ent / N' ≤
              (1 - |Real.log C| / N') * (1 - B_K * B_dist ^ 2 / (2 * N')) := by
            have hterm_nn : 0 ≤ (|Real.log C| / N') * (B_K * B_dist ^ 2 / (2 * N')) := by positivity
            dsimp only [C_ent]
            have : (1 - |Real.log C| / N') * (1 - B_K * B_dist ^ 2 / (2 * N')) =
                1 - (|Real.log C| + B_K * B_dist ^ 2 / 2) / N' +
                  (|Real.log C| / N') * (B_K * B_dist ^ 2 / (2 * N')) := by ring
            linarith
          exact hquad.trans hmul
        have hint_ce : Integrable (fun z : X n × X n ↦ C ^ (-N'⁻¹) *
            Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) (qn n) :=
          ((Real.continuous_exp.comp (((((continuous_fst.dist continuous_snd).add
            continuous_const).pow 2).const_mul B_K).div_const (2 * N') |>.neg)).const_mul
            _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc ENNReal.ofReal (1 - C_ent / N')
            ≤ ENNReal.ofReal (C ^ (-N'⁻¹) *
                ∫ z, Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) ∂(qn n)) :=
              ENNReal.ofReal_le_ofReal hprod_ge
          _ = ENNReal.ofReal (∫ z, C ^ (-N'⁻¹) *
                Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N'))) ∂(qn n)) := by
              rw [integral_const_mul]
          _ = ∫⁻ z, ENNReal.ofReal (C ^ (-N'⁻¹) *
                Real.exp (-(B_K * (dist z.1 z.2 + B_h) ^ 2 / (2 * N')))) ∂(qn n) :=
              ofReal_integral_eq_lintegral_ofReal hint_ce (.of_forall fun _ ↦ by positivity)
          _ ≤ _ := lintegral_mono_ae hpt_exp
      -- Plug `hI_ge` into `hS_n n N' hN'_ge_Nn` to get `N' * (S_{N'}(ηm | mn) + 1) ≤ C_ent`!
      have hS_le := (hS_n n N' hN'_ge_Nn).trans
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hI_ge))
      have h1m_nn : 0 ≤ 1 - C_ent / N' := by
        have : C_ent / N' ≤ 1 := (div_le_one hN'_pos).mpr hC_lt_N'.le
        linarith
      rw [EReal.coe_ennreal_ofReal, max_eq_left h1m_nn] at hS_le
      have hadd : TauCeti.renyiEntropy N' mn ηm + (1 : EReal) ≤
          ((C_ent / N' : ℝ) : EReal) := by
        calc TauCeti.renyiEntropy N' mn ηm + (1 : EReal)
            ≤ -((1 - C_ent / N' : ℝ) : EReal) + (1 : EReal) := add_le_add hS_le le_rfl
          _ = ((C_ent / N' : ℝ) : EReal) := by norm_cast; ring
      calc (N' : EReal) * (TauCeti.renyiEntropy N' mn ηm + (1 : EReal))
          ≤ (N' : EReal) * ((C_ent / N' : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left hadd (EReal.coe_nonneg.mpr hN'_pos.le)
        _ = (C_ent : EReal) := by
            rw [← EReal.coe_mul, mul_div_cancel₀ _ hN'_pos.ne']
    -- Push `ηn (φ k)` back to `Y` via `(π_n (φ k)).condKernel` and extract a `W₂`-convergent
    -- subseq!
    let ηY_meas : ℕ → Measure Y := fun k ↦
      (π_n (φ k)).condKernel ∘ₘ ((ηn (φ k) : ProbabilityMeasure (X (φ k))) : Measure (X (φ k)))
    have hηY_prob : ∀ k, IsProbabilityMeasure (ηY_meas k) := fun k ↦ by
      have : IsProbabilityMeasure (π_n (φ k)) := (hπ_n (φ k)).isProbabilityMeasure
      exact inferInstance
    have : ∀ k, IsProbabilityMeasure (ηY_meas k) := hηY_prob
    let ηYn : ℕ → TauCeti.WassersteinSpace 2 Y := fun k ↦
      TauCeti.WassersteinSpace.mk (ηY_meas k).toProbabilityMeasure
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    have hηYn_eq : ∀ k, ((ηYn k : ProbabilityMeasure Y) : Measure Y) = ηY_meas k := fun k ↦ by
      exact wassersteinSpace_coe_mk _ _
    obtain ⟨η, -, ψ, hψ, hη_lim⟩ :=
      (isCompact_univ_wassersteinSpace_two_compact (Y := Y)).tendsto_subseq
        (x := ηYn) (fun _ ↦ mem_univ _)
    -- `η ≪ m` from `BoltzmannEntropy m η ≤ C_ent < ⊤` (data processing + LSC)!
    have hEnt_η : TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure Y) : Measure Y) ≤
        (C_ent : EReal) := by
      have hlsc : LowerSemicontinuous fun μ : TauCeti.WassersteinSpace 2 Y ↦
          TauCeti.boltzmannEntropy m ((μ : ProbabilityMeasure Y) : Measure Y) := by
        obtain ⟨y₀⟩ := hYne
        exact TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy
          (a := 0) (x₀ := y₀) (by simp)
      by_contra hgt
      push Not at hgt
      obtain ⟨y, hCy, hy_lt⟩ := EReal.exists_between_coe_real hgt
      have hev := hη_lim.eventually (hlsc η y hy_lt)
      obtain ⟨j, hj⟩ := hev.exists
      have hdp : TauCeti.boltzmannEntropy m ((ηYn (ψ j) : ProbabilityMeasure Y) : Measure Y) ≤
          (C_ent : EReal) := by
        have : IsProbabilityMeasure (π_n (φ (ψ j))) := (hπ_n (φ (ψ j))).isProbabilityMeasure
        have hcomp : (π_n (φ (ψ j))).condKernel ∘ₘ (M_n (φ (ψ j))).reference = m :=
          (hπ_n (φ (ψ j))).condKernel_comp
        rw [hηYn_eq (ψ j), ← hcomp]
        exact (boltzmannEntropy_comp_le _ _ (π_n (φ (ψ j))).condKernel).trans
          (hEnt_unif (φ (ψ j)))
      exact (hCy.trans (hj.trans_le hdp)).false
    have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ m := by
      by_contra hnac
      rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac] at hEnt_η
      exact EReal.coe_ne_top C_ent (top_le_iff.mp hEnt_η)
    -- `IsRoughIntermediate h μ₀ μ₁ t η` via `pushback_wassersteinEDist_le` + `hEnt_unif`!
    have hmid_η : IsRoughIntermediate h μ₀ μ₁ t η := by
      have hphi_psi : StrictMono (φ ∘ ψ) := hφ.comp hψ
      have hsub0 : dist μ₀ η ≤ t * dist μ₀ μ₁ + h := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let L : ℝ := Real.exp (4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 + 1)
        have hL_gt1 : 1 < L := Real.one_lt_exp_iff.mpr (by positivity)
        have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
        have hlogL : Real.log L = 4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 + 1 := Real.log_exp _
        have htail_bd : D * Real.sqrt ((C_ent + 1) / Real.log L) ≤ δ / 2 := by
          have h1 : (C_ent + 1) / Real.log L ≤ δ ^ 2 / (4 * (D + 1) ^ 2) := by
            rw [div_le_div_iff₀ (Real.log_pos hL_gt1) (by positivity)]
            have h2 : 4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 ≤ Real.log L := by linarith [hlogL]
            have h3 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp h2
            nlinarith
          calc D * Real.sqrt ((C_ent + 1) / Real.log L)
              ≤ (D + 1) * Real.sqrt (δ ^ 2 / (4 * (D + 1) ^ 2)) :=
                mul_le_mul (by linarith) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by positivity)
            _ = (D + 1) * (δ / (2 * (D + 1))) := by
                rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
                  show (4 : ℝ) * (D + 1) ^ 2 = (2 * (D + 1)) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
            _ = δ / 2 := by field_simp [show (D + 1 : ℝ) ≠ 0 by positivity]
        have hstep_j : ∀ j : ℕ,
            dist μ₀ (ηYn (ψ j)) ≤ t * dist μ₀ μ₁ + h_n (φ (ψ j)) +
              (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e (φ (ψ j))).toReal + δ / 2 := by
          intro j
          set n := φ (ψ j)
          have := hXne n
          have hpb := pushback_wassersteinEDist_le (hf_n n) (hπ_n n) hC hμ₀_le (hac_ηn n) hL_pos
          have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
          have hfin_W : TauCeti.wassersteinEDist 2
              ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
              ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ∞ :=
            TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (μ₀n n) (ηn n)
          have hfin_S : (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
              {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
            ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
          dsimp only at hpb
          rw [← hμ₀n_eq n] at hpb
          change TauCeti.wassersteinEDist 2 ν₀ (ηY_meas (ψ j)) ≤ _ at hpb
          rw [← hηYn_eq (ψ j)] at hpb
          have hfin_rhs : ENNReal.ofReal (Real.sqrt C) * ε_e n +
              TauCeti.wassersteinEDist 2 ((μ₀n n : ProbabilityMeasure (X n)) : Measure (X n))
                ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) +
              ENNReal.ofReal (Real.sqrt L) * ε_e n +
              ENNReal.ofReal D * (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
                {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                  (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S⟩
          have hreal := ENNReal.toReal_mono hfin_rhs hpb
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S),
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr
                ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
            ENNReal.toReal_ofReal (Real.sqrt_nonneg L),
            ENNReal.toReal_ofReal hD0, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hreal
          have hmk := measure_rnDeriv_gt_le_of_boltzmannEntropy (hac_ηn n) hC_ent_nn hL_gt1
              (hEnt_unif n)
          have hmk_sq : D * Real.sqrt ((((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
              {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference x}).toReal) ≤ δ / 2 :=
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmk) hD0).trans htail_bd
          have hmid_0 : dist (μ₀n n) (ηn n) ≤ t * dist (μ₀n n) (μ₁n n) + h_n n := (hmid_n n).1
          have hWn := hW_n_le n
          dsimp only [ν₀] at hreal
          rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def] at hmid_0
          rw [TauCeti.WassersteinSpace.dist_def] at hWn ⊢
          have hmul := mul_le_mul_of_nonneg_left hWn ht.1.le
          have hring : Real.sqrt C * (ε_e n).toReal + t * (2 * Real.sqrt C * (ε_e n).toReal) +
              Real.sqrt L * (ε_e n).toReal =
              (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e n).toReal := by ring
          linarith only [hreal, hmid_0, hmul, hmk_sq, hring]
        have hlim_lhs : Tendsto (fun j ↦ dist μ₀ (ηYn (ψ j))) atTop (𝓝 (dist μ₀ η)) :=
          (continuous_const.dist continuous_id).tendsto η |>.comp hη_lim
        have hlim_rhs : Tendsto (fun j ↦ t * dist μ₀ μ₁ + h_n (φ (ψ j)) +
            (Real.sqrt C * (1 + 2 * t) + Real.sqrt L) * (ε_e (φ (ψ j))).toReal + δ / 2)
            atTop (𝓝 (t * dist μ₀ μ₁ + h + δ / 2)) := by
          have h1 := (((tendsto_const_nhds (x := t * dist μ₀ μ₁)).add
              (hh.comp hphi_psi.tendsto_atTop)).add
            ((hε_real_lim.comp hphi_psi.tendsto_atTop).const_mul
              (Real.sqrt C * (1 + 2 * t) + Real.sqrt L))).add_const (δ / 2)
          simpa using h1
        have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hstep_j)
        linarith
      have hsub1 : dist η μ₁ ≤ (1 - t) * dist μ₀ μ₁ + h := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let L : ℝ := Real.exp (4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 + 1)
        have hL_gt1 : 1 < L := Real.one_lt_exp_iff.mpr (by positivity)
        have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
        have hlogL : Real.log L = 4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 + 1 := Real.log_exp _
        have htail_bd : D * Real.sqrt ((C_ent + 1) / Real.log L) ≤ δ / 2 := by
          have h1 : (C_ent + 1) / Real.log L ≤ δ ^ 2 / (4 * (D + 1) ^ 2) := by
            rw [div_le_div_iff₀ (Real.log_pos hL_gt1) (by positivity)]
            have h2 : 4 * (D + 1) ^ 2 * (C_ent + 1) / δ ^ 2 ≤ Real.log L := by linarith [hlogL]
            have h3 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp h2
            nlinarith
          calc D * Real.sqrt ((C_ent + 1) / Real.log L)
              ≤ (D + 1) * Real.sqrt (δ ^ 2 / (4 * (D + 1) ^ 2)) :=
                mul_le_mul (by linarith) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by positivity)
            _ = (D + 1) * (δ / (2 * (D + 1))) := by
                rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
                  show (4 : ℝ) * (D + 1) ^ 2 = (2 * (D + 1)) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
            _ = δ / 2 := by field_simp [show (D + 1 : ℝ) ≠ 0 by positivity]
        have hstep_j : ∀ j : ℕ,
            dist (ηYn (ψ j)) μ₁ ≤ (1 - t) * dist μ₀ μ₁ + h_n (φ (ψ j)) +
              (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e (φ (ψ j))).toReal + δ / 2 := by
          intro j
          set n := φ (ψ j)
          have := hXne n
          have hpb := pushback_wassersteinEDist_le (hf_n n) (hπ_n n) hC hμ₁_le (hac_ηn n) hL_pos
          have hfin_ε : ε_e n ≠ ∞ := (hε_lt n).trans_le le_top |>.ne
          have hfin_W : TauCeti.wassersteinEDist 2
              ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))
              ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) ≠ ∞ :=
            TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (μ₁n n) (ηn n)
          have hfin_S : (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
              {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
            ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
          dsimp only at hpb
          rw [← hμ₁n_eq n] at hpb
          change TauCeti.wassersteinEDist 2 ν₁ (ηY_meas (ψ j)) ≤ _ at hpb
          rw [← hηYn_eq (ψ j)] at hpb
          have hfin_rhs : ENNReal.ofReal (Real.sqrt C) * ε_e n +
              TauCeti.wassersteinEDist 2 ((μ₁n n : ProbabilityMeasure (X n)) : Measure (X n))
                ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) +
              ENNReal.ofReal (Real.sqrt L) * ε_e n +
              ENNReal.ofReal D * (((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
                {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                  (M_n n).reference x}) ^ (1 / 2 : ℝ) ≠ ∞ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S⟩
          have hreal := ENNReal.toReal_mono hfin_rhs hpb
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_S),
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr
                ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε, hfin_W⟩)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε),
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_ε) hfin_W,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
            ENNReal.toReal_ofReal (Real.sqrt_nonneg L),
            ENNReal.toReal_ofReal hD0, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hreal
          have hmk := measure_rnDeriv_gt_le_of_boltzmannEntropy (hac_ηn n) hC_ent_nn hL_gt1
              (hEnt_unif n)
          have hmk_sq : D * Real.sqrt ((((ηn n : ProbabilityMeasure (X n)) : Measure (X n))
              {x | ENNReal.ofReal L < ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)).rnDeriv
                (M_n n).reference x}).toReal) ≤ δ / 2 :=
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmk) hD0).trans htail_bd
          have hmid_1 : dist (ηn n) (μ₁n n) ≤ (1 - t) * dist (μ₀n n) (μ₁n n) + h_n n := (hmid_n n).2
          have hWn := hW_n_le n
          dsimp only [ν₁] at hreal
          rw [dist_comm (ηYn (ψ j)) μ₁, TauCeti.WassersteinSpace.dist_def]
          rw [dist_comm (ηn n) (μ₁n n), TauCeti.WassersteinSpace.dist_def,
            TauCeti.WassersteinSpace.dist_def] at hmid_1
          rw [TauCeti.WassersteinSpace.dist_def] at hWn
          have hmul := mul_le_mul_of_nonneg_left hWn (sub_nonneg.mpr ht.2.le)
          have hring : Real.sqrt C * (ε_e n).toReal + (1 - t) * (2 * Real.sqrt C * (ε_e n).toReal) +
              Real.sqrt L * (ε_e n).toReal =
              (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e n).toReal := by ring
          linarith only [hreal, hmid_1, hmul, hmk_sq, hring]
        have hlim_lhs : Tendsto (fun j ↦ dist (ηYn (ψ j)) μ₁) atTop (𝓝 (dist η μ₁)) :=
          (continuous_id.dist continuous_const).tendsto η |>.comp hη_lim
        have hlim_rhs : Tendsto (fun j ↦ (1 - t) * dist μ₀ μ₁ + h_n (φ (ψ j)) +
            (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L) * (ε_e (φ (ψ j))).toReal + δ / 2)
            atTop (𝓝 ((1 - t) * dist μ₀ μ₁ + h + δ / 2)) := by
          have h1 := (((tendsto_const_nhds (x := (1 - t) * dist μ₀ μ₁)).add
              (hh.comp hphi_psi.tendsto_atTop)).add
            ((hε_real_lim.comp hphi_psi.tendsto_atTop).const_mul
              (Real.sqrt C * (1 + 2 * (1 - t)) + Real.sqrt L))).add_const (δ / 2)
          simpa using h1
        have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hstep_j)
        linarith
      exact ⟨hsub0, hsub1⟩
    -- Rényi inequality for EVERY `N'' > N` (hence `1 < N''` and eventually `N_n (φ (ψ j)) ≤ N''`)!
    have hS_strict : ∀ N'' > N,
        TauCeti.renyiEntropy N'' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
          -((∫⁻ z, (TauCeti.distortionTau K N'' (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N''⁻¹) +
            TauCeti.distortionTau K N'' t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N''⁻¹)) ∂qP.toMeasure : ℝ≥0∞) : EReal) := by
      intro N'' hN''_gt
      have hN''_gt1 : 1 < N'' := lt_of_le_of_lt hN1 hN''_gt
      rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN''_gt1, EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      have hη_weak : Tendsto (fun j ↦ (ηYn (ψ j) : ProbabilityMeasure Y)) atTop
          (𝓝 (η : ProbabilityMeasure Y)) :=
        TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hη_lim
      have hls := limsup_lintegral_rnDeriv_rpow_le_of_tendsto_compact (m := m) hη_weak hN''_gt1
      -- Eventually `N_n (φ (ψ j)) ≤ N''`, so `hS_n` + `renyiEntropy_comp_le` gives lower bound on
      -- `∫⁻ ρ_j^{1-1/N''}`!
      have hev_N : ∀ᶠ j in atTop, N_n (φ (ψ j)) ≤ N'' :=
        ((hN.comp (hφ.comp hψ).tendsto_atTop).eventually (Iio_mem_nhds hN''_gt)).mono
          fun _ h ↦ h.le
      have hge_j : ∀ᶠ j in atTop,
          (∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' (1 - t)
              (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
              ((μ₀n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.1 ^ (-N''⁻¹)
              ∂(qn (φ (ψ j)))) +
          (∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' t
              (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
              ((μ₁n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.2 ^ (-N''⁻¹)
              ∂(qn (φ (ψ j)))) ≤
            ∫⁻ y, ((ηYn (ψ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (1 -
              N''⁻¹) ∂m := by
        filter_upwards [hev_N] with j hj
        set n := φ (ψ j)
        have h1 := hS_n n N'' hj
        have hdp : TauCeti.renyiEntropy N'' m ((ηYn (ψ j) : ProbabilityMeasure Y) : Measure Y) ≤
            TauCeti.renyiEntropy N'' (M_n n).reference
              ((ηn n : ProbabilityMeasure (X n)) : Measure (X n)) := by
          have : IsProbabilityMeasure (π_n n) := (hπ_n n).isProbabilityMeasure
          have hcomp : (π_n n).condKernel ∘ₘ (M_n n).reference = m := (hπ_n n).condKernel_comp
          rw [hηYn_eq (ψ j), ← hcomp]
          exact renyiEntropy_comp_le _ _ (π_n n).condKernel (hac_ηn n) hN''_gt1
        have h2 := hdp.trans h1
        rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN''_gt1, EReal.neg_le_neg_iff,
          EReal.coe_ennreal_le_coe_ennreal_iff] at h2
        refine le_trans ?_ h2
        rw [← lintegral_add_left]
        exact (((measurable_distortionTau_right (K_n n) N'' (1 - t) hN''_gt1.le
          (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp
          (by unfold roughTheta; split_ifs <;> fun_prop)).mul
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _))
      -- Combine `hliminf_term` along `φ` with subsequence `ψ`!
      have hl0 := (hliminf_term (1 - t) N'' (sub_pos.mpr ht.2) (by linarith [ht.1]) hN''_gt1).1
      have hl1 := (hliminf_term t N'' ht.1 ht.2 hN''_gt1).2
      have hl0_sub : ∫⁻ z, TauCeti.distortionTau K N'' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N''⁻¹) ∂qP.toMeasure ≤
          liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' (1 - t)
              (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
              ((μ₀n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.1 ^ (-N''⁻¹)
              ∂(qn (φ (ψ j)))) atTop :=
        hl0.trans (ennreal_liminf_le_liminf_comp hψ.tendsto_atTop)
      have hl1_sub : ∫⁻ z, TauCeti.distortionTau K N'' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N''⁻¹) ∂qP.toMeasure ≤
          liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' t
              (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
              ((μ₁n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.2 ^ (-N''⁻¹)
              ∂(qn (φ (ψ j)))) atTop :=
        hl1.trans (ennreal_liminf_le_liminf_comp hψ.tendsto_atTop)
      have hsum_liminf :
          (∫⁻ z, TauCeti.distortionTau K N'' (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N''⁻¹) ∂qP.toMeasure) +
          (∫⁻ z, TauCeti.distortionTau K N'' t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N''⁻¹) ∂qP.toMeasure) ≤
            liminf (fun j ↦
              (∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' (1 - t)
                  (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
                  ((μ₀n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                    Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.1 ^ (-N''⁻¹)
                  ∂(qn (φ (ψ j)))) +
              (∫⁻ z, TauCeti.distortionTau (K_n (φ (ψ j))) N'' t
                  (roughTheta (K_n (φ (ψ j))) (h_n (φ (ψ j))) (dist z.1 z.2)) *
                  ((μ₁n (φ (ψ j)) : ProbabilityMeasure (X (φ (ψ j)))) :
                    Measure (X (φ (ψ j)))).rnDeriv (M_n (φ (ψ j))).reference z.2 ^ (-N''⁻¹)
                  ∂(qn (φ (ψ j))))) atTop :=
        (add_le_add hl0_sub hl1_sub).trans (ennreal_le_liminf_add _ _)
      have hsum_eq : ∫⁻ z, (TauCeti.distortionTau K N'' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N''⁻¹) +
          TauCeti.distortionTau K N'' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N''⁻¹)) ∂qP.toMeasure =
          (∫⁻ z, TauCeti.distortionTau K N'' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N''⁻¹) ∂qP.toMeasure) +
          (∫⁻ z, TauCeti.distortionTau K N'' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N''⁻¹) ∂qP.toMeasure) :=
        lintegral_add_left (((measurable_distortionTau_right K N'' (1 - t) hN''_gt1.le
          (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp
          (by unfold roughTheta; split_ifs <;> fun_prop)).mul
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)) _
      rw [hsum_eq]
      exact hsum_liminf.trans ((liminf_le_liminf hge_j).trans
        ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hls))
    -- Extend `hS_strict` from `N' > N` to `N' = N` by sending `N_k = N + 1/(k+1) ↓ N`!
    refine ⟨η, hac_η, hmid_η, fun N' hN'_ge ↦ ?_⟩
    rcases hN'_ge.eq_or_lt with rfl | hN'_gt
    · let Nk : ℕ → ℝ := fun k ↦ N + 1 / ((k : ℝ) + 1)
      have hNk_gt : ∀ k, N < Nk k := fun k ↦ by
        dsimp [Nk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hNk_lim : Tendsto Nk atTop (𝓝 N) := by
        simpa only [add_zero] using ((tendsto_const_nhds (x := N)).add
          tendsto_one_div_add_atTop_nhds_zero_nat).congr (fun _ ↦ rfl)
      have hS_lim := tendsto_renyiEntropy_right (m := m)
        (η := ((η : ProbabilityMeasure Y) : Measure Y)) hN1
      rw [TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le hN1), EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      -- By Fatou on `qP`:
      have hfatou : ∫⁻ z, (TauCeti.distortionTau K N (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N⁻¹) +
          TauCeti.distortionTau K N t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N⁻¹)) ∂qP.toMeasure ≤
          liminf (fun k ↦ ∫⁻ z, (TauCeti.distortionTau K (Nk k) (1 - t)
              (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-(Nk k)⁻¹) +
            TauCeti.distortionTau K (Nk k) t
              (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-(Nk k)⁻¹))
            ∂qP.toMeasure) atTop := by
        have hth_m : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
          unfold roughTheta; split_ifs <;> fun_prop
        refine le_trans ?_ (lintegral_liminf_le' fun k ↦
          ((((measurable_distortionTau_right K (Nk k) (1 - t) (hN1.trans (hNk_gt k).le)
            (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
          (((measurable_distortionTau_right K (Nk k) t (hN1.trans (hNk_gt k).le)
            ht.1.le ht.2.le).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))).aemeasurable)
        have hr_ae : ∀ᵐ z ∂qP.toMeasure,
            (ν₀.rnDeriv m z.1 ≠ 0 ∧ ν₀.rnDeriv m z.1 ≠ ∞) ∧
            (ν₁.rnDeriv m z.2 ≠ 0 ∧ ν₁.rnDeriv m z.2 ≠ ∞) :=
          (hqP_mem.measurePreserving_fst.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₀)).and
          (hqP_mem.measurePreserving_snd.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₁))
        refine lintegral_mono_ae (hr_ae.mono fun z ⟨⟨h00, h0t⟩, ⟨h10, h1t⟩⟩ ↦ ?_)
        have hterm : ∀ (s : ℝ) (r : ℝ≥0∞), 0 < s → s < 1 → r ≠ 0 → r ≠ ∞ →
            TauCeti.distortionTau K N s (roughTheta K h (dist z.1 z.2)) * r ^ (-N⁻¹) ≤
              liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹)) atTop := by
          intro s r hs0 hs1 hr0 hrt
          have hτ_li := distortionTau_le_liminf_right (K := K) (θ := roughTheta K h (dist z.1 z.2))
              hN1 hs0 hs1
          have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
          have hr_lim : Tendsto (fun k ↦ r ^ (-(Nk k)⁻¹)) atTop (𝓝 (r ^ (-N⁻¹))) := by
            have hreal : Tendsto (fun k ↦ r.toReal ^ (-(Nk k)⁻¹)) atTop (𝓝 (r.toReal ^ (-N⁻¹))) :=
              tendsto_const_nhds.rpow (hNk_lim.inv₀ (one_pos.trans_le hN1).ne' |>.neg)
                (Or.inl hr_pos.ne')
            simpa only [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrt] using
              ENNReal.tendsto_ofReal hreal
          have hprod_li : (liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2))) atTop) * r ^ (-N⁻¹) ≤
              liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹)) atTop := by
            -- Use `r ^ (-(Nk k)⁻¹) → r ^ (-N⁻¹) ∈ (0, ∞)`!
            have hr_pow_ne0 : r ^ (-N⁻¹) ≠ 0 := by
              rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos hr_pos]
              exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne'
            have hr_pow_top : r ^ (-N⁻¹) ≠ ∞ := by
              rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos hr_pos]
              exact ENNReal.ofReal_ne_top
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
            -- Even simpler: for any `c < liminf τ` and `0 < b < r^{-1/N}`, eventually `c * b ≤ τ_k
            -- * r_k`!
            by_cases hli0 : liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2))) atTop = 0
            · rw [hli0, zero_mul]; exact zero_le
            · refine le_trans ?_ (le_self_add (b := (ε : ℝ≥0∞)))
              refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
              have ha_div : a / r ^ (-N⁻¹) < liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                  (roughTheta K h (dist z.1 z.2))) atTop := by
                rwa [ENNReal.div_lt_iff (Or.inl hr_pow_ne0) (Or.inl hr_pow_top)]
              obtain ⟨c, hca, hc_lt⟩ := exists_between ha_div
              have hc_pos : 0 < c := zero_le.trans_lt hca
              have hc_top : c ≠ ∞ := (hc_lt.trans_le le_top).ne
              have ha_c : a / c < r ^ (-N⁻¹) := by
                rw [ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl hc_top), mul_comm]
                exact (ENNReal.div_lt_iff (Or.inl hr_pow_ne0) (Or.inl hr_pow_top)).mp hca
              obtain ⟨b, hab, hb_lt⟩ := exists_between ha_c
              have hev1 : ∀ᶠ k in atTop, c < TauCeti.distortionTau K (Nk k) s
                  (roughTheta K h (dist z.1 z.2)) :=
                eventually_lt_of_lt_liminf hc_lt (by isBoundedDefault)
              have hev2 : ∀ᶠ k in atTop, b < r ^ (-(Nk k)⁻¹) :=
                hr_lim.eventually (Ioi_mem_nhds hb_lt)
              have hev3 : ∀ᶠ k in atTop, a ≤ TauCeti.distortionTau K (Nk k) s
                  (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹) := by
                filter_upwards [hev1, hev2] with k hk1 hk2
                have hab' : a ≤ b * c :=
                  (ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl hc_top)).mp hab.le
                calc a ≤ b * c := hab'
                  _ = c * b := mul_comm _ _
                  _ ≤ TauCeti.distortionTau K (Nk k) s
                        (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹) :=
                      mul_le_mul' hk1.le hk2.le
              exact Filter.le_liminf_of_le (by isBoundedDefault) hev3
          exact (mul_le_mul' hτ_li le_rfl).trans hprod_li
        exact (add_le_add (hterm (1 - t) _ (sub_pos.mpr ht.2) (by linarith [ht.1]) h00 h0t)
          (hterm t _ ht.1 ht.2 h10 h1t)).trans (ennreal_le_liminf_add _ _)
      have hstep_k : ∀ k,
          ∫⁻ z, (TauCeti.distortionTau K (Nk k) (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-(Nk k)⁻¹) +
            TauCeti.distortionTau K (Nk k) t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-(Nk k)⁻¹)) ∂qP.toMeasure ≤
            ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
              ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m := fun k ↦ by
        have h := hS_strict (Nk k) (hNk_gt k)
        rw [TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le (hN1.trans (hNk_gt k).le)),
          EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at h
        exact h
      have hlim_rhs : Tendsto (fun k ↦
          ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m) atTop
          (𝓝 (∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m)) := by
        have h1 : Tendsto (fun k ↦ -((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m : ℝ≥0∞) : EReal))
            atTop (𝓝 (-((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m : ℝ≥0∞) : EReal))) :=
              by
          rw [← TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le hN1)]
          exact hS_lim.congr fun k ↦
            TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le (hN1.trans (hNk_gt k).le))
        have h2 : Tendsto (fun k ↦ ((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m : ℝ≥0∞) : EReal))
            atTop (𝓝 ((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m : ℝ≥0∞) : EReal)) := by
          simpa only [Function.comp_def, neg_neg] using h1.neg
        exact (EReal.isEmbedding_coe_ennreal.tendsto_nhds_iff (f := fun k ↦
          ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m)).mpr h2
      exact hfatou.trans ((liminf_le_liminf (.of_forall hstep_k)).trans hlim_rhs.liminf_eq.le)
    · exact hS_strict N' hN'_gt
  -- Step 1C: Deduce `t ∈ Icc 0 1` by handling `t = 0` and `t = 1` via the `t = 1/2` bound!
  obtain ⟨η_half, _, _, hS_half⟩ := hstep_open (1 / 2) ⟨by norm_num, by norm_num⟩
  have hbd_qP : ∀ N' ≥ N, ∀ᵐ z ∂qP.toMeasure,
      (1 < N' → K * (roughTheta K h (dist z.1 z.2)) ^ 2 < (N' - 1) * Real.pi ^ 2) ∧
      (N' = 1 → K * (roughTheta K h (dist z.1 z.2)) ^ 2 ≤ 0) := by
    intro N' hN'_ge
    have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
    have hne_bot : TauCeti.renyiEntropy N' m ((η_half : ProbabilityMeasure Y) : Measure Y) ≠ ⊥ :=
      TauCeti.renyiEntropy_ne_bot hN'1
    have hle := hS_half N' hN'_ge
    have hI_lt_top : ∫⁻ z, (TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
          (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' (1 / 2)
          (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂qP.toMeasure < ∞ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [htop, EReal.coe_ennreal_top] at hle
      exact hne_bot (le_bot_iff.mp hle)
    have hae_fin : ∀ᵐ z ∂qP.toMeasure,
        TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
          (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' (1 / 2)
          (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-N'⁻¹) < ∞ :=
      ae_lt_top' (((((measurable_distortionTau_right K N' (1 - (1 / 2 : ℝ)) hN'1
        (by norm_num) (by norm_num)).comp
        (by unfold roughTheta; split_ifs <;> fun_prop)).mul
        (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
      (((measurable_distortionTau_right K N' (1 / 2) hN'1
        (by norm_num) (by norm_num)).comp
        (by unfold roughTheta; split_ifs <;> fun_prop)).mul
        (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))).aemeasurable)
        hI_lt_top.ne
    have hr0_ae : ∀ᵐ z ∂qP.toMeasure, ν₀.rnDeriv m z.1 ≠ 0 ∧ ν₀.rnDeriv m z.1 ≠ ∞ :=
      hqP_mem.measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_rnDeriv_ne_zero_and_ne_top hac₀)
    filter_upwards [hae_fin, hr0_ae] with z hz ⟨hr0, hrt⟩
    have hτ_ne_top : TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
        (roughTheta K h (dist z.1 z.2)) ≠ ⊤ := by
      intro htop
      have hpos : ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ≠ 0 := by
        rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hr0 hrt)]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hr0 hrt) _)).ne'
      rw [htop, ENNReal.top_mul hpos, top_add] at hz
      exact lt_irrefl ∞ hz
    constructor
    · intro hN'_gt1
      by_contra hge; push Not at hge
      exact hτ_ne_top (TauCeti.distortionTau_eq_top_of_le hN'_gt1 hge)
    · rintro rfl
      by_contra hpos; push Not at hpos
      exact hτ_ne_top (TauCeti.distortionTau_one_eq_top_of_pos hpos)
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · refine ⟨μ₀, hac₀, ⟨by simp [hh0], by simp [hh0]⟩, fun N' hN'_ge ↦ ?_⟩
    have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
    have hN'0 : 0 < N' := one_pos.trans_le hN'1
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀, EReal.neg_le_neg_iff,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    have hae : ∀ᵐ z ∂qP.toMeasure,
        TauCeti.distortionTau K N' (1 - 0) (roughTheta K h (dist z.1 z.2)) *
          ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' 0 (roughTheta K h (dist z.1 z.2)) *
          ν₁.rnDeriv m z.2 ^ (-N'⁻¹) = ν₀.rnDeriv m z.1 ^ (-N'⁻¹) := by
      filter_upwards [hbd_qP N' hN'_ge] with z ⟨hgt1, heq1⟩
      rw [sub_zero]
      rcases hN'1.eq_or_lt with h1 | hgt
      · rw [← h1, TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm),
          TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm)]
        simp
      · rw [TauCeti.distortionTau_time_one (hgt1 hgt),
          TauCeti.distortionTau_time_zero (hgt1 hgt)]
        simp
    rw [lintegral_congr_ae hae, ← hqP_mem.fst_eq, Measure.fst,
      lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_fst]
  · rcases ht.2.eq_or_lt with rfl | ht1
    · refine ⟨μ₁, hac₁, ⟨by simp [hh0], by simp [hh0]⟩, fun N' hN'_ge ↦ ?_⟩
      have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
      have hN'0 : 0 < N' := one_pos.trans_le hN'1
      rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁, EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      have hae : ∀ᵐ z ∂qP.toMeasure,
          TauCeti.distortionTau K N' (1 - 1) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' 1 (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹) = ν₁.rnDeriv m z.2 ^ (-N'⁻¹) := by
        filter_upwards [hbd_qP N' hN'_ge] with z ⟨hgt1, heq1⟩
        rw [sub_self]
        rcases hN'1.eq_or_lt with h1 | hgt
        · rw [← h1, TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm),
            TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm)]
          simp
        · rw [TauCeti.distortionTau_time_zero (hgt1 hgt),
            TauCeti.distortionTau_time_one (hgt1 hgt)]
          simp
      rw [lintegral_congr_ae hae, ← hqP_mem.snd_eq, Measure.snd,
        lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_snd]
    · exact hstep_open t ⟨ht0, ht1⟩

private theorem roughCD_l1_weak_liminf
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] {h K : ℝ}
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y}
    (hac₀ : ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≪ m)
    (hac₁ : ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≪ m)
    {μ₀s μ₁s : ℕ → TauCeti.WassersteinSpace 2 Y} {C₀s C₁s : ℕ → ℝ}
    (hμ₀s_le : ∀ k, ((μ₀s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal (C₀s k) • m)
    (hμ₁s_le : ∀ k, ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal (C₁s k) • m)
    (hL1₀_lim : Tendsto (fun k ↦ ∫ y,
      |(((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal -
      (((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal| ∂m) atTop (𝓝 0))
    (hL1₁_lim : Tendsto (fun k ↦ ∫ y,
      |(((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal -
      (((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv m y).toReal| ∂m) atTop (𝓝 0))
    {qk : ℕ → Measure (Y × Y)}
    (hqk : ∀ k, TauCeti.IsCoupling (qk k)
      ((μ₀s k : ProbabilityMeasure Y) : Measure Y)
      ((μ₁s k : ProbabilityMeasure Y) : Measure Y))
    {qkW : ℕ → TauCeti.WassersteinSpace 2 (Y × Y)}
    (hqkW_coe : ∀ k, ((qkW k : ProbabilityMeasure (Y × Y)) : Measure (Y × Y)) = qk k)
    {qW : TauCeti.WassersteinSpace 2 (Y × Y)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hq_lim : Tendsto (fun j ↦ (qkW (φ j) : ProbabilityMeasure (Y × Y))) atTop
      (𝓝 (qW : ProbabilityMeasure (Y × Y))))
    (hq_cpl : TauCeti.IsCoupling ((qW : ProbabilityMeasure (Y × Y)) : Measure (Y × Y))
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y)) :
    ∀ (s N' : ℝ), 0 < s → s < 1 → 1 < N' →
      (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹)
          ∂((qW : ProbabilityMeasure (Y × Y)) : Measure (Y × Y)) ≤
        liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
            ((μ₀s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹)
            ∂(qk (φ j))) atTop) ∧
      (∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
          ∂((qW : ProbabilityMeasure (Y × Y)) : Measure (Y × Y)) ≤
        liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
            ((μ₁s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
            ∂(qk (φ j))) atTop) := by
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  set q : Measure (Y × Y) := ((qW : ProbabilityMeasure (Y × Y)) : Measure (Y × Y))
  intro s N' hs0 hs1 hN'
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hcoord2 : ∀ (isSnd : Bool),
      ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹)) ∂q ≤
        liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
            (if isSnd then
              ((μ₁s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
            else
              ((μ₀s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹))
            ∂(qk (φ j))) atTop := by
    intro isSnd
    -- First prove the clamped version for fixed `M > 0`, `ε > 0`.
    have hcl2 : ∀ (M ε : ℝ), 0 < M → 0 < ε →
        let τM : Y × Y → ℝ := fun z ↦
          (min (ENNReal.ofReal M) (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1
            z.2)))).toReal
        let gε : ℝ → ℝ := fun r ↦ (max r ε) ^ (-N'⁻¹)
        ENNReal.ofReal (∫ z, τM z *
            gε ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal) ∂q) ≤
          liminf (fun j ↦ ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
              else
                ((μ₀s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹))
              ∂(qk (φ j))) atTop := by
      intro M ε hM hε τM gε
      have hτM_cont : Continuous τM := by
        have hc := continuous_clamped_distortionTau hN' hs0 hs1 hM
        have hth : Continuous fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
          unfold roughTheta; split_ifs <;> fun_prop
        exact hc.comp (continuous_const.prodMk hth)
      have hτM_nn : ∀ z, 0 ≤ τM z := fun _ ↦ ENNReal.toReal_nonneg
      have hτM_le : ∀ z, τM z ≤ M := fun z ↦ by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (ENNReal.ofReal M)
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))))
        rwa [ENNReal.toReal_ofReal hM.le] at this
      have hgε_nn : ∀ r, 0 ≤ gε r := fun r ↦ Real.rpow_nonneg (le_max_right r ε |>.trans' hε.le) _
      have hgε_le : ∀ r, gε r ≤ ε ^ (-N'⁻¹) := fun r ↦
        Real.rpow_le_rpow_of_nonpos hε (le_max_right r ε) (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))
      have hgε_cont : Continuous gε :=
        Continuous.rpow_const (continuous_id.max continuous_const) fun r ↦
          Or.inl (lt_of_lt_of_le hε (le_max_right r ε)).ne'
      set L_ε : ℝ := N'⁻¹ * ε ^ (-N'⁻¹ - 1)
      have hLε_nn : 0 ≤ L_ε := by positivity
      have hLε : ∀ r₁ r₂ : ℝ, |gε r₁ - gε r₂| ≤ L_ε * |r₁ - r₂| := fun r₁ r₂ ↦ by
        set a := max r₁ ε; set b := max r₂ ε
        have ha : ε ≤ a := le_max_right _ _; have hb : ε ≤ b := le_max_right _ _
        have hab_diff : |a - b| ≤ |r₁ - r₂| := by
          simpa [Real.dist_eq, a, b,
            max_comm] using (LipschitzWith.id.const_max ε).dist_le_mul r₁ r₂
        have hmv_aux : ∀ x y : ℝ, ε ≤ x → ε ≤ y → |x ^ (-N'⁻¹) - y ^ (-N'⁻¹)| ≤ L_ε * |x - y| := by
          intro x y hx hy
          wlog hle : x ≤ y generalizing x y
          · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hle)
          have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t : ℝ ↦ t ^ (-N'⁻¹)) (f' := fun t : ℝ ↦ (-N'⁻¹) * t ^ (-N'⁻¹ - 1))
            (s := Icc x y) (C := L_ε)
            (fun t ht ↦ (Real.hasDerivAt_rpow_const
              (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hε hx) ht.1).ne')).hasDerivWithinAt)
            (fun t ht ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hN'0),
                abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (lt_of_lt_of_le hε hx) ht.1) _)]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε (hx.trans ht.1)
                (by linarith [inv_pos.mpr hN'0])) (inv_nonneg.mpr hN'0.le))
            (convex_Icc x y) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
          simpa [Real.norm_eq_abs, abs_sub_comm] using h1
        have hmv := hmv_aux a b ha hb
        exact hmv.trans (mul_le_mul_of_nonneg_left hab_diff hLε_nn)
      refine ENNReal.le_of_forall_pos_le_add fun δ₀ hδ₀ _ ↦ ?_
      set δ : ℝ := (δ₀ : ℝ)
      have hδ : 0 < δ := δ₀.coe_pos.mpr hδ₀
      set ν_cur : Measure Y := if isSnd then ν₁ else ν₀
      have hac_cur : ν_cur ≪ m := by cases isSnd <;> [exact hac₀; exact hac₁]
      have : IsProbabilityMeasure ν_cur := by cases isSnd <;> dsimp [ν_cur] <;> infer_instance
      let ρ_cur : Y → ℝ := fun y ↦ (ν_cur.rnDeriv m y).toReal
      have hρ_meas : Measurable ρ_cur := (Measure.measurable_rnDeriv _ _).ennreal_toReal
      have hρ_int : Integrable ρ_cur m :=
        integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
          (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν_cur univ)).ne
      let f_cur : Y → ℝ := fun y ↦ gε (ρ_cur y)
      have hf_meas : Measurable f_cur := hgε_cont.measurable.comp hρ_meas
      have hf_int : Integrable f_cur ν_cur :=
        Integrable.of_bound hf_meas.aestronglyMeasurable (ε ^ (-N'⁻¹)) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgε_nn _)]; exact hgε_le _)
      obtain ⟨w_raw, -, hw_l1, hw_raw_cont, -⟩ :=
        hf_int.exists_hasCompactSupport_integral_sub_le (show 0 < δ / (8 * (M + 1)) by positivity)
      let w : Y → ℝ := fun y ↦ min (max (w_raw y) 0) (ε ^ (-N'⁻¹))
      have hw_cont : Continuous w := (hw_raw_cont.max continuous_const).min continuous_const
      have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ le_min (le_max_right _ _) (by positivity)
      have hw_le : ∀ y, w y ≤ ε ^ (-N'⁻¹) := fun y ↦ min_le_right _ _
      have hw_l1' : ∫ y, |w y - f_cur y| ∂ν_cur ≤ δ / (8 * (M + 1)) := by
        have hw_sub : ∀ y, |w y - f_cur y| ≤ |w_raw y - f_cur y| := fun y ↦ by
          have hnn := hgε_nn (ρ_cur y); have hle := hgε_le (ρ_cur y)
          dsimp only [w, f_cur]; rw [abs_le]
          constructor
          · by_cases h1 : max (w_raw y) 0 ≤ ε ^ (-N'⁻¹)
            · rw [min_eq_left h1]
              exact (neg_abs_le _).trans (sub_le_sub_right (le_max_left _ _) _)
            · rw [min_eq_right (le_of_not_ge h1)]
              linarith [abs_nonneg (w_raw y - gε (ρ_cur y))]
          · by_cases h1 : 0 ≤ w_raw y
            · rw [max_eq_left h1]
              exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
            · rw [max_eq_right (le_of_not_ge h1), min_eq_left (by positivity)]
              linarith [abs_nonneg (w_raw y - gε (ρ_cur y))]
        have hi1 : Integrable (fun y ↦ |w y - f_cur y|) ν_cur :=
          ((hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
            hf_int).abs
        have hi2 : Integrable (fun y ↦ |w_raw y - f_cur y|) ν_cur :=
          ((hw_raw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
            hf_int).abs
        exact (integral_mono hi1 hi2 hw_sub).trans
          (by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1)
      -- Choose tail threshold `R > 0` so `2 * M * ε^{-1/N'} * ∫_{ρ_cur > R} ρ_cur dm < δ / 8`.
      have htail_lim : Tendsto (fun R : ℕ ↦ ∫ y, {y | (R : ℝ) < ρ_cur y}.indicator ρ_cur y ∂m)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℕ ↦ ∫ y, {y | (R : ℝ) < ρ_cur y}.indicator ρ_cur y ∂m)
            atTop (𝓝 (∫ _y : Y, (0 : ℝ) ∂m)) := by
          refine tendsto_integral_of_dominated_convergence ρ_cur
            (fun R ↦ (hρ_meas.indicator (measurableSet_lt measurable_const
              hρ_meas)).aestronglyMeasurable)
            hρ_int (fun R ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
          · by_cases hy : (R : ℝ) < ρ_cur y
            · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            · rw [Set.indicator_of_notMem hy, norm_zero]; exact ENNReal.toReal_nonneg
          · obtain ⟨R₀, hR₀⟩ := exists_nat_ge (ρ_cur y)
            exact tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ by
              dsimp only
              rw [Set.indicator_of_notMem (not_lt.mpr (hR₀.trans (Nat.cast_le.mpr hR)))])
        simpa using h1
      obtain ⟨R_nat, hR_tail⟩ := (htail_lim.eventually (Iio_mem_nhds
        (show 0 < δ / (16 * (M + 1) * (ε ^ (-N'⁻¹) + 1)) by positivity))).exists
      set R : ℝ := (R_nat : ℝ)
      have hR_nn : 0 ≤ R := Nat.cast_nonneg R_nat
      -- Continuous test function `F_bcf z = τM z * w (...)`.
      let F_bcf : BoundedContinuousFunction (Y × Y) ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ τM z * w (if isSnd then z.2 else z.1),
          hτM_cont.mul (hw_cont.comp (by cases isSnd <;> dsimp <;> fun_prop))⟩
      have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq_lim) F_bcf
      have hev_weak := hweak.eventually (Ioi_mem_nhds (by linarith :
        ∫ z, F_bcf z ∂q - δ / 4 < ∫ z, F_bcf z ∂q))
      have hL1_cur : Tendsto (fun j ↦ ∫ y,
          |((((if isSnd then μ₁s (φ j) else μ₀s (φ j)) : ProbabilityMeasure Y) :
            Measure Y).rnDeriv m y).toReal - ρ_cur y| ∂m) atTop (𝓝 0) := by
        cases isSnd
        · exact hL1₀_lim.comp hφ.tendsto_atTop
        · exact hL1₁_lim.comp hφ.tendsto_atTop
      have hev_L1 : ∀ᶠ j in atTop,
          M * (4 * ε ^ (-N'⁻¹) + R * L_ε) * (∫ y,
            |((((if isSnd then μ₁s (φ j) else μ₀s (φ j)) : ProbabilityMeasure Y) :
              Measure Y).rnDeriv m y).toReal - ρ_cur y| ∂m) < δ / 8 := by
        have h0 : Tendsto (fun j ↦ M * (4 * ε ^ (-N'⁻¹) + R * L_ε) * (∫ y,
            |((((if isSnd then μ₁s (φ j) else μ₀s (φ j)) : ProbabilityMeasure Y) :
              Measure Y).rnDeriv m y).toReal - ρ_cur y| ∂m)) atTop (𝓝 0) := by
          simpa using hL1_cur.const_mul (M * (4 * ε ^ (-N'⁻¹) + R * L_ε))
        exact h0.eventually (Iio_mem_nhds (by positivity))
      have hev_all : ∀ᶠ j in atTop,
          ENNReal.ofReal (∫ z, τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) ∂q) - δ₀ ≤
            ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
              else
                ((μ₀s (φ j) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹))
              ∂(qk (φ j)) := by
        filter_upwards [hev_weak, hev_L1] with j hj_weak hj_L1
        set k := φ j
        set ν_k : Measure Y := if isSnd then ((μ₁s k : ProbabilityMeasure Y) : Measure Y)
          else ((μ₀s k : ProbabilityMeasure Y) : Measure Y)
        have : IsProbabilityMeasure ν_k := by cases isSnd <;> dsimp [ν_k] <;> infer_instance
        have hac_k : ν_k ≪ m := by
          cases isSnd
          · exact ac_of_le_smul (hμ₀s_le k)
          · exact ac_of_le_smul (hμ₁s_le k)
        set ρ_k : Y → ℝ := fun y ↦ (ν_k.rnDeriv m y).toReal
        have hρk_meas : Measurable ρ_k := (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hρk_int : Integrable ρ_k m :=
          integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
            (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν_k univ)).ne
        -- Step (i): `ofReal (∫ τM * gε(ρ_k) d(qk k)) ≤ ∫⁻ τ * ρ_k^{-1/N'} d(qk k)`.
        have hstep_i : ENNReal.ofReal (∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1))
              ∂(qk k)) ≤
            ∫⁻ z, TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
              (if isSnd then
                ((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
              else
                ((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹)) ∂(qk k) := by
          have hm_k : Measurable fun z : Y × Y ↦ τM z * gε (ρ_k (if isSnd then z.2 else z.1)) :=
            hτM_cont.measurable.mul (by
              cases isSnd <;> dsimp <;>
                exact hgε_cont.measurable.comp (hρk_meas.comp (by fun_prop)))
          have : IsProbabilityMeasure (qk k) := (hqk k).isProbabilityMeasure
          have hi_k : Integrable (fun z : Y × Y ↦ τM z * gε (ρ_k (if isSnd then z.2 else z.1)))
              (qk k) :=
            Integrable.of_bound hm_k.aestronglyMeasurable (M * ε ^ (-N'⁻¹)) (.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτM_nn z) (hgε_nn _))]
              exact mul_le_mul (hτM_le z) (hgε_le _) (hgε_nn _) hM.le)
          rw [ofReal_integral_eq_lintegral_ofReal hi_k (.of_forall fun z ↦
            mul_nonneg (hτM_nn z) (hgε_nn _))]
          have hrk_ae : ∀ᵐ z ∂(qk k),
              ν_k.rnDeriv m (if isSnd then z.2 else z.1) ≠ 0 ∧
              ν_k.rnDeriv m (if isSnd then z.2 else z.1) ≠ ∞ := by
            cases isSnd
            · exact (hqk k).measurePreserving_fst.quasiMeasurePreserving.ae
                (ae_rnDeriv_ne_zero_and_ne_top hac_k)
            · exact (hqk k).measurePreserving_snd.quasiMeasurePreserving.ae
                (ae_rnDeriv_ne_zero_and_ne_top hac_k)
          refine lintegral_mono_ae (hrk_ae.mono fun z ⟨hr0, hrt⟩ ↦ ?_)
          rw [ENNReal.ofReal_mul (hτM_nn z)]
          refine mul_le_mul' ?_ ?_
          · dsimp only [τM]
            rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
            exact min_le_right _ _
          · set r_e := ν_k.rnDeriv m (if isSnd then z.2 else z.1)
            have hr_pos : 0 < r_e.toReal := ENNReal.toReal_pos hr0 hrt
            have heq_r : (if isSnd then
                ((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
              else
                ((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹)) =
                r_e ^ (-N'⁻¹) := by cases isSnd <;> rfl
            rw [heq_r, ← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos hr_pos]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr_pos
              (le_max_left _ _) (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le)))
        -- Step (ii): Compare real integrals via 4 triangle terms!
        have : IsProbabilityMeasure (qk k) := (hqk k).isProbabilityMeasure
        have h1_err : |∫ z, τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) ∂q -
            ∫ z, F_bcf z ∂q| ≤ δ / 8 := by
          have hm1 : Measurable fun z : Y × Y ↦ τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) :=
            hτM_cont.measurable.mul (by
              cases isSnd <;> dsimp <;>
                exact hgε_cont.measurable.comp (hρ_meas.comp (by fun_prop)))
          have hi1 : Integrable (fun z : Y × Y ↦ τM z *
              gε (ρ_cur (if isSnd then z.2 else z.1))) q :=
            Integrable.of_bound hm1.aestronglyMeasurable (M * ε ^ (-N'⁻¹)) (.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτM_nn z) (hgε_nn _))]
              exact mul_le_mul (hτM_le z) (hgε_le _) (hgε_nn _) hM.le)
          have hi2 : Integrable (fun z : Y × Y ↦ F_bcf z) q :=
            F_bcf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hi1 hi2]
          have hnorm := norm_integral_le_integral_norm
            (fun z ↦ τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) - F_bcf z) (μ := q)
          rw [Real.norm_eq_abs] at hnorm
          have hi_rhs : Integrable (fun z : Y × Y ↦
              M * |f_cur (if isSnd then z.2 else z.1) - w (if isSnd then z.2 else z.1)|) q := by
            have hi_y : Integrable (fun y ↦ |f_cur y - w y|) ν_cur :=
              (hf_int.sub (hw_cont.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))).abs
            cases isSnd
            · exact (hq_cpl.integrable_comp_fst hi_y).const_mul M
            · exact (hq_cpl.integrable_comp_snd hi_y).const_mul M
          have hpt : ∀ z, ‖τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) - F_bcf z‖ ≤
              M * |f_cur (if isSnd then z.2 else z.1) - w (if isSnd then z.2 else z.1)| :=
                fun z ↦ by
            dsimp only [F_bcf, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
              f_cur]
            rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hτM_nn z)]
            exact mul_le_mul_of_nonneg_right (hτM_le z) (abs_nonneg _)
          have hle := hnorm.trans (integral_mono (hi1.sub hi2).norm hi_rhs hpt)
          rw [integral_const_mul] at hle
          have hmarg : ∫ z, |f_cur (if isSnd then z.2 else z.1) -
              w (if isSnd then z.2 else z.1)| ∂q =
              ∫ y, |w y - f_cur y| ∂ν_cur := by
            have hm_d : Measurable fun y ↦ |f_cur y - w y| :=
              continuous_abs.measurable.comp (hf_meas.sub hw_cont.measurable)
            cases isSnd
            · dsimp [ν_cur]; rw [hq_cpl.integral_comp_fst hm_d.aestronglyMeasurable]
              exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
            · dsimp [ν_cur]; rw [hq_cpl.integral_comp_snd hm_d.aestronglyMeasurable]
              exact integral_congr_ae (.of_forall fun y ↦ abs_sub_comm _ _)
          rw [hmarg] at hle
          have hM_rat : M * (δ / (8 * (M + 1))) ≤ δ / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          exact hle.trans ((mul_le_mul_of_nonneg_left hw_l1' hM.le).trans hM_rat)
        -- Compare `∫ F_bcf d(qk k)` vs `∫ τM * gε(ρ_k) d(qk k)` via `L¹(m)` convergence `ρ_k →
        -- ρ_cur`!
        have h34_err : |∫ z, F_bcf z ∂(qk k) -
            ∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1)) ∂(qk k)| ≤
            δ / 8 + δ / 8 + δ / 8 := by
          have hm_k : Measurable fun z : Y × Y ↦ τM z * gε (ρ_k (if isSnd then z.2 else z.1)) :=
            hτM_cont.measurable.mul (by
              cases isSnd <;> dsimp <;>
                exact hgε_cont.measurable.comp (hρk_meas.comp (by fun_prop)))
          have hi_k : Integrable (fun z : Y × Y ↦ τM z * gε (ρ_k (if isSnd then z.2 else z.1)))
              (qk k) :=
            Integrable.of_bound hm_k.aestronglyMeasurable (M * ε ^ (-N'⁻¹)) (.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτM_nn z) (hgε_nn _))]
              exact mul_le_mul (hτM_le z) (hgε_le _) (hgε_nn _) hM.le)
          have hi_F : Integrable (fun z : Y × Y ↦ F_bcf z) (qk k) :=
            F_bcf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hi_F hi_k]
          have hnorm := norm_integral_le_integral_norm
            (fun z ↦ F_bcf z - τM z * gε (ρ_k (if isSnd then z.2 else z.1))) (μ := qk k)
          rw [Real.norm_eq_abs] at hnorm
          have hdiff_y_meas : Measurable fun y : Y ↦ |w y - gε (ρ_k y)| :=
            continuous_abs.measurable.comp (hw_cont.measurable.sub (hgε_cont.measurable.comp
              hρk_meas))
          have hdiff_y_int : Integrable (fun y : Y ↦ |w y - gε (ρ_k y)|) ν_k :=
            Integrable.of_bound hdiff_y_meas.aestronglyMeasurable (2 * ε ^ (-N'⁻¹))
              (.of_forall fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                have := abs_sub (w y) (gε (ρ_k y))
                rw [abs_of_nonneg (hw_nn y), abs_of_nonneg (hgε_nn _)] at this
                linarith [hw_le y, hgε_le (ρ_k y)])
          have hi_rhs : Integrable (fun z : Y × Y ↦
              M * |w (if isSnd then z.2 else z.1) -
                gε (ρ_k (if isSnd then z.2 else z.1))|) (qk k) := by
            cases isSnd
            · exact ((hqk k).integrable_comp_fst hdiff_y_int).const_mul M
            · exact ((hqk k).integrable_comp_snd hdiff_y_int).const_mul M
          have hle := hnorm.trans (integral_mono (hi_F.sub hi_k).norm hi_rhs fun z ↦ by
            dsimp only [F_bcf, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
            rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hτM_nn z)]
            exact mul_le_mul_of_nonneg_right (hτM_le z) (abs_nonneg _))
          rw [integral_const_mul] at hle
          have hmarg : ∫ z, |w (if isSnd then z.2 else z.1) -
              gε (ρ_k (if isSnd then z.2 else z.1))| ∂(qk k) =
              ∫ y, |w y - gε (ρ_k y)| * ρ_k y ∂m := by
            have h1 : ∫ z, |w (if isSnd then z.2 else z.1) -
                gε (ρ_k (if isSnd then z.2 else z.1))| ∂(qk k) =
                ∫ y, |w y - gε (ρ_k y)| ∂ν_k := by
              cases isSnd
              · exact (hqk k).integral_comp_fst hdiff_y_meas.aestronglyMeasurable
              · exact (hqk k).integral_comp_snd hdiff_y_meas.aestronglyMeasurable
            rw [h1]
            conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν_k m hac_k]
            rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
              (ν_k.rnDeriv_lt_top m)]
            exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
          rw [hmarg] at hle
          -- Pointwise bound on `|w y - gε (ρ_k y)| * ρ_k y`!
          have hpt_m : ∀ y, |w y - gε (ρ_k y)| * ρ_k y ≤
              |w y - f_cur y| * ρ_cur y +
                (4 * ε ^ (-N'⁻¹) + R * L_ε) * |ρ_k y - ρ_cur y| +
                2 * ε ^ (-N'⁻¹) * {y | R < ρ_cur y}.indicator ρ_cur y := fun y ↦ by
            have hbd_wg : |w y - gε (ρ_k y)| ≤ 2 * ε ^ (-N'⁻¹) := by
              have := abs_sub (w y) (gε (ρ_k y))
              rw [abs_of_nonneg (hw_nn y), abs_of_nonneg (hgε_nn _)] at this
              linarith [hw_le y, hgε_le (ρ_k y)]
            have hbd_gg : |f_cur y - gε (ρ_k y)| ≤ 2 * ε ^ (-N'⁻¹) := by
              have := abs_sub (f_cur y) (gε (ρ_k y))
              rw [abs_of_nonneg (hgε_nn _), abs_of_nonneg (hgε_nn _)] at this
              linarith [hgε_le (ρ_cur y), hgε_le (ρ_k y)]
            have htri1 : |w y - gε (ρ_k y)| * ρ_k y ≤
                |w y - gε (ρ_k y)| * ρ_cur y + 2 * ε ^ (-N'⁻¹) * |ρ_k y - ρ_cur y| := by
              have hdiff : ρ_k y - ρ_cur y ≤ |ρ_k y - ρ_cur y| := le_abs_self _
              have h1 : |w y - gε (ρ_k y)| * (ρ_k y - ρ_cur y) ≤
                  2 * ε ^ (-N'⁻¹) * |ρ_k y - ρ_cur y| := by
                rcases le_or_gt 0 (ρ_k y - ρ_cur y) with hp | hn
                · exact mul_le_mul hbd_wg hdiff hp (by positivity)
                · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hn.le).trans (by positivity)
              linarith
            have htri2 : |w y - gε (ρ_k y)| * ρ_cur y ≤
                |w y - f_cur y| * ρ_cur y + |f_cur y - gε (ρ_k y)| * ρ_cur y := by
              have h := abs_sub_le (w y) (f_cur y) (gε (ρ_k y))
              have := mul_le_mul_of_nonneg_right h (ENNReal.toReal_nonneg (a := ν_cur.rnDeriv m y))
              linarith
            have htri3 : |f_cur y - gε (ρ_k y)| * ρ_cur y ≤
                R * L_ε * |ρ_k y - ρ_cur y| +
                  2 * ε ^ (-N'⁻¹) * {y | R < ρ_cur y}.indicator ρ_cur y := by
              by_cases hy : R < ρ_cur y
              · rw [Set.indicator_of_mem hy]
                have := mul_le_mul_of_nonneg_right hbd_gg
                  (ENNReal.toReal_nonneg (a := ν_cur.rnDeriv m y))
                linarith [show 0 ≤ R * L_ε * |ρ_k y - ρ_cur y| by positivity]
              · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
                have hleR : ρ_cur y ≤ R := le_of_not_gt hy
                have hlip : |f_cur y - gε (ρ_k y)| ≤ L_ε * |ρ_k y - ρ_cur y| := by
                  rw [abs_sub_comm]; exact hLε _ _
                calc |f_cur y - gε (ρ_k y)| * ρ_cur y
                    ≤ (L_ε * |ρ_k y - ρ_cur y|) * R :=
                      mul_le_mul hlip hleR ENNReal.toReal_nonneg (by positivity)
                  _ = R * L_ε * |ρ_k y - ρ_cur y| := by ring
            have h4_ge_2 : 2 * ε ^ (-N'⁻¹) * |ρ_k y - ρ_cur y| ≤
                4 * ε ^ (-N'⁻¹) * |ρ_k y - ρ_cur y| := by
              have := mul_nonneg (Real.rpow_pos_of_pos hε (-N'⁻¹)).le (abs_nonneg (ρ_k y - ρ_cur y))
              linarith
            linarith
          have hi_lhs_m : Integrable (fun y ↦ |w y - gε (ρ_k y)| * ρ_k y) m :=
            Integrable.mono' (hρk_int.const_mul (2 * ε ^ (-N'⁻¹)))
              (hdiff_y_meas.mul hρk_meas).aestronglyMeasurable (.of_forall fun y ↦ by
                rw [Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
                have := abs_sub (w y) (gε (ρ_k y))
                rw [abs_of_nonneg (hw_nn y), abs_of_nonneg (hgε_nn _)] at this
                exact mul_le_mul_of_nonneg_right (by linarith [hw_le y, hgε_le (ρ_k y)])
                  ENNReal.toReal_nonneg)
          have hi_t1 : Integrable (fun y ↦ |w y - f_cur y| * ρ_cur y) m :=
            Integrable.mono' (hρ_int.const_mul (2 * ε ^ (-N'⁻¹)))
              ((continuous_abs.measurable.comp (hw_cont.measurable.sub hf_meas)).mul
                hρ_meas).aestronglyMeasurable
              (.of_forall fun y ↦ by
                rw [Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
                have := abs_sub (w y) (f_cur y)
                rw [abs_of_nonneg (hw_nn y), abs_of_nonneg (hgε_nn _)] at this
                exact mul_le_mul_of_nonneg_right (by linarith [hw_le y, hgε_le (ρ_cur y)])
                  ENNReal.toReal_nonneg)
          have hi_t2 : Integrable (fun y ↦ (4 * ε ^ (-N'⁻¹) + R * L_ε) * |ρ_k y - ρ_cur y|) m :=
            ((hρk_int.sub hρ_int).abs).const_mul _
          have hi_t3 : Integrable (fun y ↦ 2 * ε ^ (-N'⁻¹) *
              {y | R < ρ_cur y}.indicator ρ_cur y) m :=
            (hρ_int.indicator (measurableSet_lt measurable_const hρ_meas)).const_mul _
          have hi12 : Integrable (fun y ↦ |w y - f_cur y| * ρ_cur y +
              (4 * ε ^ (-N'⁻¹) + R * L_ε) * |ρ_k y - ρ_cur y|) m := hi_t1.add hi_t2
          have hint_m := integral_mono hi_lhs_m (hi12.add hi_t3) hpt_m
          dsimp only [Pi.add_apply] at hint_m
          rw [integral_add hi12 hi_t3, integral_add hi_t1 hi_t2,
            integral_const_mul, integral_const_mul] at hint_m
          have ht1_eq : ∫ y, |w y - f_cur y| * ρ_cur y ∂m = ∫ y, |w y - f_cur y| ∂ν_cur := by
            conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν_cur m hac_cur]
            rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
              (ν_cur.rnDeriv_lt_top m)]
            exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
          rw [ht1_eq] at hint_m
          have hM1 : M * ∫ y, |w y - f_cur y| ∂ν_cur ≤ δ / 8 := by
            have hM_rat : M * (δ / (8 * (M + 1))) ≤ δ / 8 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            exact (mul_le_mul_of_nonneg_left hw_l1' hM.le).trans hM_rat
          have hM2 : M * ((4 * ε ^ (-N'⁻¹) + R * L_ε) * ∫ y, |ρ_k y - ρ_cur y| ∂m) ≤ δ / 8 := by
            have : M * ((4 * ε ^ (-N'⁻¹) + R * L_ε) * ∫ y, |ρ_k y - ρ_cur y| ∂m) =
                M * (4 * ε ^ (-N'⁻¹) + R * L_ε) * ∫ y, |ρ_k y - ρ_cur y| ∂m := by ring
            rw [this]; cases isSnd <;> exact hj_L1.le
          have hM3 : M * (2 * ε ^ (-N'⁻¹) *
              ∫ y, {y | R < ρ_cur y}.indicator ρ_cur y ∂m) ≤ δ / 8 := by
            have h1 := mul_le_mul_of_nonneg_left hR_tail.le
              (show 0 ≤ M * (2 * ε ^ (-N'⁻¹)) by positivity)
            have h2 : M * (2 * ε ^ (-N'⁻¹)) * (δ / (16 * (M + 1) * (ε ^ (-N'⁻¹) + 1))) ≤ δ / 8 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [Real.rpow_pos_of_pos hε (-N'⁻¹)]
            linarith
          have hfin := hle.trans (mul_le_mul_of_nonneg_left hint_m hM.le)
          linarith
        have hreal_tot : ∫ z, τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) ∂q ≤
            (∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1)) ∂(qk k)) + δ := by
          rw [abs_le] at h1_err h34_err
          rw [hqkW_coe k] at hj_weak
          linarith [h1_err.2, h34_err.2, hj_weak]
        have hnn_k : 0 ≤ ∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1)) ∂(qk k) :=
          integral_nonneg fun z ↦ mul_nonneg (hτM_nn z) (hgε_nn _)
        refine tsub_le_iff_right.mpr ?_
        calc ENNReal.ofReal (∫ z, τM z * gε (ρ_cur (if isSnd then z.2 else z.1)) ∂q)
            ≤ ENNReal.ofReal ((∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1)) ∂(qk k)) + δ) :=
              ENNReal.ofReal_le_ofReal hreal_tot
          _ = ENNReal.ofReal (∫ z, τM z * gε (ρ_k (if isSnd then z.2 else z.1)) ∂(qk k)) + δ₀ := by
              rw [ENNReal.ofReal_add hnn_k hδ.le, ENNReal.ofReal_coe_nnreal]
          _ ≤ _ := add_le_add hstep_i le_rfl
      have hcur_eq : ∀ z : Y × Y, ρ_cur (if isSnd then z.2 else z.1) =
          (if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal := fun z ↦ by
        cases isSnd <;> rfl
      simp_rw [hcur_eq] at hev_all
      exact tsub_le_iff_right.mp (Filter.le_liminf_of_le (by isBoundedDefault) hev_all)
    -- Remove `(M, ε)` simultaneously via Monotone Convergence (`M_j = j+1`, `ε_j = 1/(j+1)`).
    let f_j : ℕ → Y × Y → ℝ≥0∞ := fun j z ↦
      ENNReal.ofReal ((min (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal *
        (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
          (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹))
    have hfj_meas : ∀ j, AEMeasurable (f_j j) q := fun j ↦ by
      have hc := continuous_clamped_distortionTau hN' hs0 hs1
        (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
      have hth : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
        unfold roughTheta; split_ifs <;> fun_prop
      have hm1 : Measurable fun z : Y × Y ↦
          (min (ENNReal.ofReal ((j : ℝ) + 1))
            (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal :=
        hc.measurable.comp ((measurable_const (a := K)).prodMk hth)
      have hm2 : Measurable fun z : Y × Y ↦
          (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) := by
        cases isSnd
        · exact (((Measure.measurable_rnDeriv ν₀ m).comp measurable_fst).ennreal_toReal.max
            measurable_const).pow_const _
        · exact (((Measure.measurable_rnDeriv ν₁ m).comp measurable_snd).ennreal_toReal.max
            measurable_const).pow_const _
      exact (hm1.mul hm2).ennreal_ofReal.aemeasurable
    have hfj_mono : ∀ z, Monotone fun j ↦ f_j j z := fun z i j hij ↦ by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.rpow_nonneg
        (le_max_right _ _ |>.trans' (by positivity)) _) ENNReal.toReal_nonneg)
      · exact ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
          (min_le_min_right _ (ENNReal.ofReal_le_ofReal
            (by exact_mod_cast Nat.add_le_add_right hij 1)))
      · exact Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) (le_max_right _ _))
          (max_le_max_left _ (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)))
          (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))
    have hfj_lim : ∀ᵐ z ∂q, Tendsto (fun j ↦ f_j j z) atTop
        (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
          (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹)))) := by
      have hr_ae : ∀ᵐ z ∂q,
          (if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1) ≠ 0 ∧
          (if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1) ≠ ∞ := by
        cases isSnd
        · exact hq_cpl.measurePreserving_fst.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₀)
        · exact hq_cpl.measurePreserving_snd.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₁)
      filter_upwards [hr_ae] with z ⟨hr0, hrtop⟩
      set r_e := if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1
      have hr_pos : 0 < r_e.toReal := ENNReal.toReal_pos hr0 hrtop
      have hr_pow_eq : (if isSnd then ν₁.rnDeriv m z.2 ^ (-N'⁻¹) else ν₀.rnDeriv m z.1 ^ (-N'⁻¹)) =
          r_e ^ (-N'⁻¹) := by cases isSnd <;> rfl
      rw [hr_pow_eq]
      have h1 : Tendsto (fun j : ℕ ↦ min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))))
          atTop (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))) := by
        have htop : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((j : ℝ) + 1)) atTop (𝓝 ⊤) := by
          rw [ENNReal.tendsto_nhds_top_iff_nnreal]
          intro B; obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B : ℝ)
          filter_upwards [eventually_ge_atTop K₀] with j hj
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            (by have : (K₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; linarith)
        simpa using htop.min tendsto_const_nhds
      have h2 : ∀ᶠ j : ℕ in atTop,
          ENNReal.ofReal ((max r_e.toReal (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹)) = r_e ^ (-N'⁻¹) := by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (Iio_mem_nhds hr_pos)] with j hj
        rw [max_eq_left hj.le, ← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrtop]
      have hre_pow_ne_top : r_e ^ (-N'⁻¹) ≠ ∞ := by
        rw [← ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_rpow_of_pos hr_pos]
        exact ENNReal.ofReal_ne_top
      have hmul : Tendsto (fun j : ℕ ↦ min (ENNReal.ofReal ((j : ℝ) + 1))
          (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))) * r_e ^ (-N'⁻¹))
          atTop (𝓝 (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) *
            r_e ^ (-N'⁻¹))) :=
        ENNReal.Tendsto.mul_const h1 (Or.inr hre_pow_ne_top)
      refine hmul.congr' (h2.mono fun j hj ↦ ?_)
      dsimp only [f_j]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
      exact congrArg (min (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))) * ·) hj.symm
    have hlin_lim := lintegral_tendsto_of_tendsto_of_monotone hfj_meas (.of_forall hfj_mono) hfj_lim
    refine le_of_tendsto hlin_lim (.of_forall fun j ↦ ?_)
    have : IsProbabilityMeasure q := hq_cpl.isProbabilityMeasure
    have hint_j : Integrable (fun z : Y × Y ↦ (min (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal *
        (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
          (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹)) q := by
      have hc := continuous_clamped_distortionTau hN' hs0 hs1
        (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
      have hth : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
        unfold roughTheta; split_ifs <;> fun_prop
      have hm1 : Measurable fun z : Y × Y ↦
          (min (ENNReal.ofReal ((j : ℝ) + 1))
            (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)))).toReal :=
        hc.measurable.comp ((measurable_const (a := K)).prodMk hth)
      have hm2 : Measurable fun z : Y × Y ↦
          (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
            (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) := by
        cases isSnd
        · exact (((Measure.measurable_rnDeriv ν₀ m).comp measurable_fst).ennreal_toReal.max
            measurable_const).pow_const _
        · exact (((Measure.measurable_rnDeriv ν₁ m).comp measurable_snd).ennreal_toReal.max
            measurable_const).pow_const _
      refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
        (((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) ^ (-N'⁻¹)) (.of_forall fun z ↦ ?_)
      have hnn2 : 0 ≤ (max ((if isSnd then ν₁.rnDeriv m z.2 else ν₀.rnDeriv m z.1).toReal)
          (1 / ((j : ℝ) + 1))) ^ (-N'⁻¹) :=
        Real.rpow_nonneg (le_max_right _ _ |>.trans' (by positivity)) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hnn2)]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _)
        (neg_nonpos.mpr (inv_nonneg.mpr hN'0.le))) hnn2 (by positivity)
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left
        (ENNReal.ofReal ((j : ℝ) + 1))
        (TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2))))
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j (.of_forall fun z ↦
      mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (le_max_right _ _ |>.trans' (by positivity)) _))]
    exact hcl2 ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) (by positivity) (by positivity)
  exact ⟨hcoord2 false, hcoord2 true⟩

/-- **General Sturm $\mathbb{D}$-Limit Stability for Weak `RoughCD`** (V7 Theorem 6
`thm:BS_Stability`, Bonciocat 2014 Thm. 5.1): compact metric probability spaces converging in
`TauCeti.sturmEDist 2` with `h_n → h`, `K_n → K`, `N_n → N` (`1 ≤ N_n`, `1 ≤ N`) preserve weak
`RoughCD`. -/
-- tier: T2
theorem thm_BS_sturm_limit_stability_roughCD
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n N_n : ℕ → ℝ} {h K N : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n) (hN_ge1 : ∀ n, 1 ≤ N_n n)
    (hD : Tendsto (fun n ↦ TauCeti.sturmEDist 2 (M_n n).reference M.reference) atTop (𝓝 0))
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    (hN : Tendsto N_n atTop (𝓝 N))
    (hCD_n : ∀ n, RoughCD (M_n n) (h_n n) (K_n n) (N_n n)) :
    RoughCD M h K N := by
  have hYne : Nonempty Y := let ⟨x, _⟩ :=
    nonempty_of_measure_ne_zero (by simp : M.reference Set.univ ≠ 0); ⟨x⟩
  have hXne : ∀ n, Nonempty (X n) := fun n ↦
    let ⟨x, _⟩ := nonempty_of_measure_ne_zero (by simp : (M_n n).reference Set.univ ≠ 0); ⟨x⟩
  have hh0 : 0 ≤ h := ge_of_tendsto hh (.of_forall hh_nn)
  have hN1 : 1 ≤ N := ge_of_tendsto hN (.of_forall hN_ge1)
  set m := M.reference
  set D : ℝ := Metric.diam (Set.univ : Set Y)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  -- Extract metric couplings `f_n` and measure couplings `π_n` with `‖f_n‖_{L²(π_n)} → 0`.
  have hex_cpl : ∀ n : ℕ, ∃ (f : X n → Y → ℝ≥0∞) (π : Measure (X n × Y)),
      TauCeti.IsMetricCoupling f ∧ TauCeti.IsCoupling π (M_n n).reference m ∧
      eLpNorm (fun z : X n × Y ↦ f z.1 z.2) 2 π <
        TauCeti.sturmEDist 2 (M_n n).reference m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hfin : TauCeti.sturmEDist 2 (M_n n).reference m ≠ ∞ :=
      TauCeti.sturmEDist_ne_top (TauCeti.hasFiniteMoment_of_boundedSpace _)
        (TauCeti.hasFiniteMoment_of_boundedSpace _)
    have hpos_n : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    obtain ⟨f, hf, π, hπ, hlt'⟩ := TauCeti.sturmEDist_lt_iff.mp
      (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hpos_n).ne')
    exact ⟨f, π, hf, hπ, hlt'⟩
  choose f_n π_n hf_n hπ_n hε_lt using hex_cpl
  let : Nonempty Y := hYne
  let : ∀ n, Nonempty (X n) := hXne
  let : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦ (hπ_n n).isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure ((π_n n).map Prod.swap) := fun n ↦
    (TauCeti.isCoupling_map_swap_iff.mpr (hπ_n n)).isProbabilityMeasure
  let ε_e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun z : X n × Y ↦ f_n n z.1 z.2) 2 (π_n n)
  have hε_lim : Tendsto ε_e atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      (fun n ↦ (hε_lt n).le)
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using hD.add h1
  have hε_real_lim : Tendsto (fun n ↦ (ε_e n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hε_lim
  -- Step 1: Prove `RoughCD` conclusion for bounded-density `μ₀, μ₁` (`ρ_i ≤ C`).
  have hstep_bdd : ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y⦄ {C : ℝ}, 0 < C →
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • m →
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal C • m →
      ∃ q : Measure (Y × Y),
        TauCeti.IsCoupling q
          ((μ₀ : ProbabilityMeasure Y) : Measure Y)
          ((μ₁ : ProbabilityMeasure Y) : Measure Y) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ η : TauCeti.WassersteinSpace 2 Y,
            ((η : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
            IsRoughIntermediate h μ₀ μ₁ t η ∧
            ∀ N' ≥ N,
              TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
                -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                    ((μ₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹) +
                  TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                    ((μ₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹))
                    ∂q : ℝ≥0∞) : EReal) :=
    fun ⦃μ₀ μ₁⦄ {C} hC h0 h1 ↦
      roughCD_limit_step_bdd M_n M hh_nn hN_ge1 hh hK hN hCD_n hf_n hπ_n hε_lt hε_lim
        hC h0 h1
  -- Step 2: General `μ₀, μ₁ ≪ m` on compact `Y` via `exists_boundedDensity_approx`!
  intro μ₀ μ₁ hac₀ hac₁ _ _
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  obtain ⟨μ₀s, C₀s, hC₀_pos, hμ₀s_le, hμ₀_lim, hL1₀_lim, -⟩ :=
    exists_boundedDensity_approx m μ₀ hac₀
  obtain ⟨μ₁s, C₁s, hC₁_pos, hμ₁s_le, hμ₁_lim, hL1₁_lim, -⟩ :=
    exists_boundedDensity_approx m μ₁ hac₁
  have hex_qk : ∀ k, ∃ qk : Measure (Y × Y),
      TauCeti.IsCoupling qk
        ((μ₀s k : ProbabilityMeasure Y) : Measure Y)
        ((μ₁s k : ProbabilityMeasure Y) : Measure Y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ η : TauCeti.WassersteinSpace 2 Y,
        ((η : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
        IsRoughIntermediate h (μ₀s k) (μ₁s k) t η ∧
        ∀ N' ≥ N,
          TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
            -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                ((μ₀s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹) +
              TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                ((μ₁s k : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹))
                ∂qk : ℝ≥0∞) : EReal) := fun k ↦ by
    set Ck := max (C₀s k) (C₁s k)
    have hCk : 0 < Ck := lt_of_lt_of_le (hC₀_pos k) (le_max_left _ _)
    exact hstep_bdd hCk
      ((hμ₀s_le k).trans (smul_measure_mono_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) m))
      ((hμ₁s_le k).trans (smul_measure_mono_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) m))
  choose qk hqk hall_k using hex_qk
  -- Extract a narrowly convergent subsequence `qk (φ j) → q` via `WassersteinSpace 2 (Y × Y)`!
  have : ∀ k, IsProbabilityMeasure (qk k) := fun k ↦ (hqk k).isProbabilityMeasure
  let qkW : ℕ → TauCeti.WassersteinSpace 2 (Y × Y) := fun k ↦
    TauCeti.WassersteinSpace.mk (qk k).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_boundedSpace (qk k))
  have hqkW_coe : ∀ k, ((qkW k : ProbabilityMeasure (Y × Y)) : Measure (Y × Y)) = qk k :=
    fun k ↦ wassersteinSpace_coe_mk _ _
  obtain ⟨qW, -, φ, hφ, hqW_lim⟩ :=
    (isCompact_univ_wassersteinSpace_two_compact (Y := Y × Y)).tendsto_subseq
      (x := qkW) (fun _ ↦ mem_univ _)
  have hq_lim : Tendsto (fun j ↦ (qkW (φ j) : ProbabilityMeasure (Y × Y))) atTop
      (𝓝 (qW : ProbabilityMeasure (Y × Y))) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hqW_lim
  set q : Measure (Y × Y) := ((qW : ProbabilityMeasure (Y × Y)) : Measure (Y × Y))
  -- Verify `q` is a coupling of `(ν₀, ν₁)` via `ProbabilityMeasure.continuous_map`!
  have hq_cpl : TauCeti.IsCoupling q ν₀ ν₁ := by
    have hμ₀_weak : Tendsto (fun j ↦ (μ₀s (φ j) : ProbabilityMeasure Y)) atTop
        (𝓝 (μ₀ : ProbabilityMeasure Y)) :=
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp
        (hμ₀_lim.comp hφ.tendsto_atTop)
    have hμ₁_weak : Tendsto (fun j ↦ (μ₁s (φ j) : ProbabilityMeasure Y)) atTop
        (𝓝 (μ₁ : ProbabilityMeasure Y)) :=
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp
        (hμ₁_lim.comp hφ.tendsto_atTop)
    constructor
    · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq_lim continuous_fst
      have h1' : Tendsto (fun j ↦ (μ₀s (φ j) : ProbabilityMeasure Y)) atTop
          (𝓝 ((qW : ProbabilityMeasure (Y × Y)).map Prod.fst)) :=
        h1.congr fun j ↦ by
          apply ProbabilityMeasure.toMeasure_injective
          rw [ProbabilityMeasure.toMeasure_map, hqkW_coe (φ j), ← Measure.fst, (hqk (φ j)).fst_eq]
      have heq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1' hμ₀_weak)
      simpa [ProbabilityMeasure.toMeasure_map, Measure.fst, q, ν₀] using heq
    · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq_lim continuous_snd
      have h1' : Tendsto (fun j ↦ (μ₁s (φ j) : ProbabilityMeasure Y)) atTop
          (𝓝 ((qW : ProbabilityMeasure (Y × Y)).map Prod.snd)) :=
        h1.congr fun j ↦ by
          apply ProbabilityMeasure.toMeasure_injective
          rw [ProbabilityMeasure.toMeasure_map, hqkW_coe (φ j), ← Measure.snd, (hqk (φ j)).snd_eq]
      have heq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1' hμ₁_weak)
      simpa [ProbabilityMeasure.toMeasure_map, Measure.snd, q, ν₁] using heq
  -- Key Step 2A: Distorted Rényi liminf inequality along `qk (φ j) → q` for `s ∈ (0, 1)`, `1 < N'`!
  have hliminf2 := roughCD_l1_weak_liminf m (h := h) (K := K) hac₀ hac₁ hμ₀s_le hμ₁s_le
    hL1₀_lim hL1₁_lim hqk hqkW_coe hφ hq_lim hq_cpl
  -- Step 2B: Prove `t ∈ Ioo 0 1` for `(μ₀, μ₁)` (deducing `η ≪ m` from `N' → ∞`!).
  have hstep2_open : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 Y,
        ((η : ProbabilityMeasure Y) : Measure Y) ≪ m ∧
        IsRoughIntermediate h μ₀ μ₁ t η ∧
        ∀ N' ≥ N,
          TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
            -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
    intro t ht
    choose ηk _ hmid_k hS_k using fun k ↦ hall_k k t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨η, -, ψ, hψ, hη_lim⟩ :=
      (isCompact_univ_wassersteinSpace_two_compact (Y := Y)).tendsto_subseq
        (x := fun j ↦ ηk (φ j)) (fun _ ↦ mem_univ _)
    have hμ₀ψ := hμ₀_lim.comp (hφ.comp hψ).tendsto_atTop
    have hμ₁ψ := hμ₁_lim.comp (hφ.comp hψ).tendsto_atTop
    have hmid_η : IsRoughIntermediate h μ₀ μ₁ t η := by
      constructor
      · exact le_of_tendsto_of_tendsto (hμ₀ψ.dist hη_lim)
          (((hμ₀ψ.dist hμ₁ψ).const_mul t).add_const h) (.of_forall fun j ↦ (hmid_k (φ (ψ j))).1)
      · exact le_of_tendsto_of_tendsto (hη_lim.dist hμ₁ψ)
          (((hμ₀ψ.dist hμ₁ψ).const_mul (1 - t)).add_const h) (.of_forall fun j ↦
            (hmid_k (φ (ψ j))).2)
    have hS_strict : ∀ N' > N,
        TauCeti.renyiEntropy N' m ((η : ProbabilityMeasure Y) : Measure Y) ≤
          -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
      intro N' hN'_gt
      have hN'_gt1 : 1 < N' := lt_of_le_of_lt hN1 hN'_gt
      rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN'_gt1, EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      have hη_weak : Tendsto (fun j ↦ (ηk (φ (ψ j)) : ProbabilityMeasure Y)) atTop
          (𝓝 (η : ProbabilityMeasure Y)) :=
        TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hη_lim
      have hls := limsup_lintegral_rnDeriv_rpow_le_of_tendsto_compact (m := m) hη_weak hN'_gt1
      have hge_j : ∀ j,
          (∫⁻ z, TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ((μ₀s (φ (ψ j)) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.1 ^ (-N'⁻¹)
              ∂(qk (φ (ψ j)))) +
          (∫⁻ z, TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
              ((μ₁s (φ (ψ j)) : ProbabilityMeasure Y) : Measure Y).rnDeriv m z.2 ^ (-N'⁻¹)
              ∂(qk (φ (ψ j)))) ≤
            ∫⁻ y, ((ηk (φ (ψ j)) : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (1 -
              N'⁻¹) ∂m := by
        intro j
        have h1 := hS_k (φ (ψ j)) N' hN'_gt.le
        rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN'_gt1, EReal.neg_le_neg_iff,
          EReal.coe_ennreal_le_coe_ennreal_iff] at h1
        refine le_trans ?_ h1
        rw [← lintegral_add_left]
        exact ((measurable_distortionTau_right K N' (1 - t) (hN1.trans hN'_gt.le)
          (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp
          (by unfold roughTheta; split_ifs <;> fun_prop)).mul
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)
      have hl0 := ((hliminf2 (1 - t) N' (sub_pos.mpr ht.2) (by linarith [ht.1]) hN'_gt1).1).trans
        (ennreal_liminf_le_liminf_comp hψ.tendsto_atTop)
      have hl1 := ((hliminf2 t N' ht.1 ht.2 hN'_gt1).2).trans
        (ennreal_liminf_le_liminf_comp hψ.tendsto_atTop)
      have hsum_eq : ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q =
          (∫⁻ z, TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ∂q) +
          (∫⁻ z, TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ∂q) :=
        lintegral_add_left (((measurable_distortionTau_right K N' (1 - t) (hN1.trans hN'_gt.le)
          (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp
          (by unfold roughTheta; split_ifs <;> fun_prop)).mul
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)) _
      rw [hsum_eq]
      exact ((add_le_add hl0 hl1).trans (ennreal_le_liminf_add _ _)).trans
        ((liminf_le_liminf (.of_forall hge_j)).trans
          ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hls))
    -- Prove `η ≪ m` by sending `N' = N + k + 2 → ∞` in `hS_strict`!
    have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ m := by
      set ηm := ((η : ProbabilityMeasure Y) : Measure Y)
      let Nseq : ℕ → ℝ := fun k ↦ N + (k : ℝ) + 2
      have hNseq_gt : ∀ k, N < Nseq k := fun k ↦ by
        dsimp [Nseq]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hNseq_gt1 : ∀ k, 1 < Nseq k := fun k ↦ lt_of_le_of_lt hN1 (hNseq_gt k)
      have hNseq_atTop : Tendsto Nseq atTop atTop :=
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      -- LHS limit: `∫⁻ (ηm.rnDeriv m) * (ηm.rnDeriv m)^{-1/Nseq k} dm → ∫⁻ ηm.rnDeriv m dm`.
      have hlhs_lim : Tendsto (fun k ↦ ∫⁻ y, ηm.rnDeriv m y * ηm.rnDeriv m y ^ (-(Nseq k)⁻¹) ∂m)
          atTop (𝓝 (∫⁻ y, ηm.rnDeriv m y ∂m)) := by
        set ρ_η : Y → ℝ := fun y ↦ (ηm.rnDeriv m y).toReal
        have hρη_m : Measurable ρ_η := (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hρη_i : Integrable ρ_η m :=
          integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
            (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ηm univ)).ne
        have hreal_k : ∀ k, ∫⁻ y, ηm.rnDeriv m y * ηm.rnDeriv m y ^ (-(Nseq k)⁻¹) ∂m =
            ENNReal.ofReal (∫ y, ρ_η y * ρ_η y ^ (-(Nseq k)⁻¹) ∂m) := fun k ↦ by
          have hNk0 : 0 < Nseq k := one_pos.trans (hNseq_gt1 k)
          have hint_k : Integrable (fun y ↦ ρ_η y * ρ_η y ^ (-(Nseq k)⁻¹)) m :=
            Integrable.mono' ((integrable_const 1).add hρη_i)
              (hρη_m.mul (hρη_m.pow_const _)).aestronglyMeasurable (.of_forall fun y ↦ by
                have hnn : 0 ≤ ρ_η y := ENNReal.toReal_nonneg
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.rpow_nonneg hnn _))]
                rcases hnn.eq_or_lt with h0 | hpos
                · dsimp only [Pi.add_apply]; rw [← h0, zero_mul]; linarith
                · have heq : ρ_η y * ρ_η y ^ (-(Nseq k)⁻¹) = ρ_η y ^ (1 - (Nseq k)⁻¹) := by
                    conv_lhs => arg 1; rw [← Real.rpow_one (ρ_η y)]
                    rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
                  rw [heq]
                  have hp0 : 0 ≤ 1 - (Nseq k)⁻¹ :=
                    sub_nonneg.mpr (inv_le_one_of_one_le₀ (hNseq_gt1 k).le)
                  have hp1 : 1 - (Nseq k)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hNk0]
                  calc ρ_η y ^ (1 - (Nseq k)⁻¹) ≤ (1 + ρ_η y) ^ (1 - (Nseq k)⁻¹) :=
                        Real.rpow_le_rpow hpos.le (by linarith) hp0
                    _ ≤ (1 + ρ_η y) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
                    _ = 1 + ρ_η y := Real.rpow_one _)
          rw [ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun y ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
          refine lintegral_congr_ae ((ηm.rnDeriv_lt_top m).mono fun y hy ↦ ?_)
          rcases eq_or_ne (ηm.rnDeriv m y) 0 with h0 | hne0
          · simp [ρ_η, h0, Real.zero_rpow (neg_neg_of_pos (inv_pos.mpr hNk0)).ne]
          · have hpos : 0 < ρ_η y := ENNReal.toReal_pos hne0 hy.ne
            dsimp only [ρ_η]
            rw [ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_rpow_of_pos hpos,
              ENNReal.ofReal_toReal hy.ne]
        have hreal_lim : ∫⁻ y, ηm.rnDeriv m y ∂m = ENNReal.ofReal (∫ y, ρ_η y ∂m) := by
          rw [ofReal_integral_eq_lintegral_ofReal hρη_i (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr_ae ((ηm.rnDeriv_lt_top m).mono fun y hy ↦
            (ENNReal.ofReal_toReal hy.ne).symm)
        simp_rw [hreal_k, hreal_lim]
        refine ENNReal.tendsto_ofReal (tendsto_integral_of_dominated_convergence (fun y ↦ 1 + ρ_η y)
          (fun k ↦ (hρη_m.mul (hρη_m.pow_const _)).aestronglyMeasurable)
          ((integrable_const 1).add hρη_i) (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_))
        · have hnn : 0 ≤ ρ_η y := ENNReal.toReal_nonneg
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.rpow_nonneg hnn _))]
          rcases hnn.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]; linarith
          · have heq : ρ_η y * ρ_η y ^ (-(Nseq k)⁻¹) = ρ_η y ^ (1 - (Nseq k)⁻¹) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (ρ_η y)]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
            rw [heq]
            have hp0 : 0 ≤ 1 - (Nseq k)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hNseq_gt1 k).le)
            have hp1 : 1 - (Nseq k)⁻¹ ≤ 1 := by linarith [inv_pos.mpr (one_pos.trans (hNseq_gt1 k))]
            calc ρ_η y ^ (1 - (Nseq k)⁻¹) ≤ (1 + ρ_η y) ^ (1 - (Nseq k)⁻¹) :=
                  Real.rpow_le_rpow hpos.le (by linarith) hp0
              _ ≤ (1 + ρ_η y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
              _ = 1 + ρ_η y := Real.rpow_one _
        · have hnn : 0 ≤ ρ_η y := ENNReal.toReal_nonneg
          rcases hnn.eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hinv0 : Tendsto (fun k ↦ -(Nseq k)⁻¹) atTop (𝓝 0) := by
              simpa using (tendsto_inv_atTop_zero.comp hNseq_atTop).neg
            have h1 := tendsto_const_nhds.rpow hinv0 (Or.inl hpos.ne')
            rw [Real.rpow_zero] at h1
            simpa using h1.const_mul (ρ_η y)
      -- RHS Fatou lower bound: `1 ≤ liminf ∫⁻ (τ₀ ρ₀^{-1/Nseq} + τ₁ ρ₁^{-1/Nseq}) dq`.
      have hrhs_ge1 : (1 : ℝ≥0∞) ≤ liminf (fun k ↦ ∫⁻ z,
          (TauCeti.distortionTau K (Nseq k) (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-(Nseq k)⁻¹) +
            TauCeti.distortionTau K (Nseq k) t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-(Nseq k)⁻¹)) ∂q) atTop := by
        have hth_m : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
          unfold roughTheta; split_ifs <;> fun_prop
        refine le_trans ?_ (lintegral_liminf_le' fun k ↦
          ((((measurable_distortionTau_right K (Nseq k) (1 - t) (hNseq_gt1 k).le
            (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
          (((measurable_distortionTau_right K (Nseq k) t (hNseq_gt1 k).le
            ht.1.le ht.2.le).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))).aemeasurable)
        have hr_ae : ∀ᵐ z ∂q, (ν₀.rnDeriv m z.1 ≠ 0 ∧ ν₀.rnDeriv m z.1 ≠ ∞) ∧
            (ν₁.rnDeriv m z.2 ≠ 0 ∧ ν₁.rnDeriv m z.2 ≠ ∞) :=
          (hq_cpl.measurePreserving_fst.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₀)).and
          (hq_cpl.measurePreserving_snd.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₁))
        have h1_eq : (1 : ℝ≥0∞) = ∫⁻ _z, (1 : ℝ≥0∞) ∂q := by
          have : IsProbabilityMeasure q := hq_cpl.isProbabilityMeasure
          rw [lintegral_const, measure_univ, mul_one]
        rw [h1_eq]
        refine lintegral_mono_ae (hr_ae.mono fun z ⟨⟨h00, h0t⟩, ⟨h10, h1t⟩⟩ ↦ ?_)
        have hlb_s : ∀ (s : ℝ) (r : ℝ≥0∞), 0 ≤ s → s ≤ 1 → r ≠ 0 → r ≠ ∞ →
            ENNReal.ofReal s ≤ liminf (fun k ↦ TauCeti.distortionTau K (Nseq k) s
              (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nseq k)⁻¹)) atTop := by
          intro s r hs0 hs1 hr0 hrt
          have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
          have hlim_lb : Tendsto (fun k ↦ ENNReal.ofReal (s * Real.exp
              (-(|K| * (roughTheta K h (dist z.1 z.2)) ^ 2 / (2 * Nseq k)))) *
              r ^ (-(Nseq k)⁻¹)) atTop (𝓝 (ENNReal.ofReal s)) := by
            have he1 : Tendsto (fun k ↦ s * Real.exp
                (-(|K| * (roughTheta K h (dist z.1 z.2)) ^ 2 / (2 * Nseq k))))
                atTop (𝓝 s) := by
              have h0 : Tendsto (fun k ↦ -(|K| * (roughTheta K h (dist z.1 z.2)) ^ 2 /
                  (2 * Nseq k))) atTop (𝓝 0) := by
                have h2N : Tendsto (fun k ↦ 2 * Nseq k) atTop atTop :=
                  Filter.tendsto_atTop_atTop.mpr fun b ↦
                    let ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hNseq_atTop (b / 2)
                    ⟨N₀, fun k hk ↦ by linarith [hN₀ k hk]⟩
                have hd : Tendsto (fun k ↦ (2 * Nseq k)⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp h2N
                simpa [div_eq_mul_inv] using (hd.const_mul (|K| *
                  (roughTheta K h (dist z.1 z.2)) ^ 2)).neg
              simpa using ((Real.continuous_exp.tendsto 0).comp h0).const_mul s
            have he2 : Tendsto (fun k ↦ r ^ (-(Nseq k)⁻¹)) atTop (𝓝 1) := by
              have hinv0 : Tendsto (fun k ↦ -(Nseq k)⁻¹) atTop (𝓝 0) := by
                simpa using (tendsto_inv_atTop_zero.comp hNseq_atTop).neg
              have hr1 : Tendsto (fun k ↦ r.toReal ^ (-(Nseq k)⁻¹)) atTop (𝓝 1) := by
                simpa [Real.rpow_zero] using tendsto_const_nhds.rpow hinv0 (Or.inl hr_pos.ne')
              simpa only [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrt,
                ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hr1
            simpa using ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal he1)
              (Or.inr ENNReal.one_ne_top) he2 (Or.inr ENNReal.ofReal_ne_top)
          refine hlim_lb.liminf_eq.symm.le.trans (liminf_le_liminf (.of_forall fun k ↦ ?_))
          refine mul_le_mul' ?_ le_rfl
          have h1 := ofReal_mul_exp_le_distortionTau_of_nonpos (K := -|K|) (N' := Nseq k) (s := s)
            (θ := roughTheta K h (dist z.1 z.2)) (neg_nonpos.mpr (abs_nonneg _))
            (hNseq_gt1 k) hs0 hs1
          rw [neg_neg] at h1
          exact h1.trans (TauCeti.distortionTau_left_monotone hs1 (neg_abs_le K))
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - t) + ENNReal.ofReal t := by
              rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le, sub_add_cancel,
                ENNReal.ofReal_one]
          _ ≤ liminf (fun k ↦ TauCeti.distortionTau K (Nseq k) (1 - t)
                (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-(Nseq k)⁻¹)) atTop +
              liminf (fun k ↦ TauCeti.distortionTau K (Nseq k) t
                (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-(Nseq k)⁻¹)) atTop :=
              add_le_add (hlb_s (1 - t) _ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) h00 h0t)
                (hlb_s t _ ht.1.le ht.2.le h10 h1t)
          _ ≤ _ := ennreal_le_liminf_add _ _
      have hge_k : ∀ k, ∫⁻ z, (TauCeti.distortionTau K (Nseq k) (1 - t)
              (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-(Nseq k)⁻¹) +
            TauCeti.distortionTau K (Nseq k) t
              (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-(Nseq k)⁻¹)) ∂q ≤
            ∫⁻ y, ηm.rnDeriv m y * ηm.rnDeriv m y ^ (-(Nseq k)⁻¹) ∂m := fun k ↦ by
        have h := hS_strict (Nseq k) (hNseq_gt k)
        rw [TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans (hNseq_gt1 k)),
          EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at h
        exact h
      have hdens_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, ηm.rnDeriv m y ∂m :=
        hrhs_ge1.trans ((liminf_le_liminf (.of_forall hge_k)).trans hlhs_lim.liminf_eq.le)
      have hdecomp : ηm.singularPart m Set.univ + ∫⁻ y, ηm.rnDeriv m y ∂m = 1 := by
        have h := congr_arg (fun μ : Measure Y ↦ μ Set.univ) (ηm.haveLebesgueDecomposition_add m)
        simpa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h.symm
      have hsing0 : ηm.singularPart m Set.univ = 0 := by
        have hle1 : ∫⁻ y, ηm.rnDeriv m y ∂m ≤ 1 := by
          calc ∫⁻ y, ηm.rnDeriv m y ∂m ≤ ηm Set.univ := Measure.lintegral_rnDeriv_le
            _ = 1 := measure_univ
        have heq1 : ∫⁻ y, ηm.rnDeriv m y ∂m = 1 := le_antisymm hle1 hdens_ge1
        rw [heq1] at hdecomp
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hdecomp.trans (zero_add 1).symm)
      exact (Measure.singularPart_eq_zero ηm m).mp (Measure.measure_univ_eq_zero.mp hsing0)
    -- Extend `hS_strict` to `N' = N` via `tendsto_renyiEntropy_right` +
    -- `distortionTau_le_liminf_right`!
    refine ⟨η, hac_η, hmid_η, fun N' hN'_ge ↦ ?_⟩
    rcases hN'_ge.eq_or_lt with rfl | hN'_gt
    · let Nk : ℕ → ℝ := fun k ↦ N + 1 / ((k : ℝ) + 1)
      have hNk_gt : ∀ k, N < Nk k := fun k ↦ by
        dsimp [Nk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hNk_lim : Tendsto Nk atTop (𝓝 N) := by
        simpa only [add_zero] using ((tendsto_const_nhds (x := N)).add
          tendsto_one_div_add_atTop_nhds_zero_nat).congr (fun _ ↦ rfl)
      have hS_lim := tendsto_renyiEntropy_right (m := m)
        (η := ((η : ProbabilityMeasure Y) : Measure Y)) hN1
      rw [TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le hN1), EReal.neg_le_neg_iff,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      have hfatou : ∫⁻ z, (TauCeti.distortionTau K N (1 - t) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N⁻¹) +
          TauCeti.distortionTau K N t (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N⁻¹)) ∂q ≤
          liminf (fun k ↦ ∫⁻ z, (TauCeti.distortionTau K (Nk k) (1 - t)
              (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-(Nk k)⁻¹) +
            TauCeti.distortionTau K (Nk k) t
              (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-(Nk k)⁻¹)) ∂q) atTop := by
        have hth_m : Measurable fun z : Y × Y ↦ roughTheta K h (dist z.1 z.2) := by
          unfold roughTheta; split_ifs <;> fun_prop
        refine le_trans ?_ (lintegral_liminf_le' fun k ↦
          ((((measurable_distortionTau_right K (Nk k) (1 - t) (hN1.trans (hNk_gt k).le)
            (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
          (((measurable_distortionTau_right K (Nk k) t (hN1.trans (hNk_gt k).le)
            ht.1.le ht.2.le).comp hth_m).mul
            (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))).aemeasurable)
        have hr_ae : ∀ᵐ z ∂q, (ν₀.rnDeriv m z.1 ≠ 0 ∧ ν₀.rnDeriv m z.1 ≠ ∞) ∧
            (ν₁.rnDeriv m z.2 ≠ 0 ∧ ν₁.rnDeriv m z.2 ≠ ∞) :=
          (hq_cpl.measurePreserving_fst.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₀)).and
          (hq_cpl.measurePreserving_snd.quasiMeasurePreserving.ae
            (ae_rnDeriv_ne_zero_and_ne_top hac₁))
        refine lintegral_mono_ae (hr_ae.mono fun z ⟨⟨h00, h0t⟩, ⟨h10, h1t⟩⟩ ↦ ?_)
        have hterm : ∀ (s : ℝ) (r : ℝ≥0∞), 0 < s → s < 1 → r ≠ 0 → r ≠ ∞ →
            TauCeti.distortionTau K N s (roughTheta K h (dist z.1 z.2)) * r ^ (-N⁻¹) ≤
              liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹)) atTop := by
          intro s r hs0 hs1 hr0 hrt
          have hτ_li := distortionTau_le_liminf_right (K := K) (θ := roughTheta K h (dist z.1 z.2))
              hN1 hs0 hs1
          have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
          have hr_lim : Tendsto (fun k ↦ r ^ (-(Nk k)⁻¹)) atTop (𝓝 (r ^ (-N⁻¹))) := by
            have hreal : Tendsto (fun k ↦ r.toReal ^ (-(Nk k)⁻¹)) atTop (𝓝 (r.toReal ^ (-N⁻¹))) :=
              tendsto_const_nhds.rpow (hNk_lim.inv₀ (one_pos.trans_le hN1).ne' |>.neg)
                (Or.inl hr_pos.ne')
            simpa only [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hrt] using
              ENNReal.tendsto_ofReal hreal
          have hr_pow_ne0 : r ^ (-N⁻¹) ≠ 0 := by
            rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos hr_pos]
            exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne'
          have hr_pow_top : r ^ (-N⁻¹) ≠ ∞ := by
            rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos hr_pos]
            exact ENNReal.ofReal_ne_top
          refine (mul_le_mul' hτ_li le_rfl).trans ?_
          by_cases hli0 : liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
              (roughTheta K h (dist z.1 z.2))) atTop = 0
          · rw [hli0, zero_mul]; exact zero_le
          · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
            have ha_div : a / r ^ (-N⁻¹) < liminf (fun k ↦ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2))) atTop := by
              rwa [ENNReal.div_lt_iff (Or.inl hr_pow_ne0) (Or.inl hr_pow_top)]
            obtain ⟨c, hca, hc_lt⟩ := exists_between ha_div
            have hc_pos : 0 < c := zero_le.trans_lt hca
            have hc_top : c ≠ ∞ := (hc_lt.trans_le le_top).ne
            have ha_c : a / c < r ^ (-N⁻¹) := by
              rw [ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl hc_top), mul_comm]
              exact (ENNReal.div_lt_iff (Or.inl hr_pow_ne0) (Or.inl hr_pow_top)).mp hca
            obtain ⟨b, hab, hb_lt⟩ := exists_between ha_c
            have hev3 : ∀ᶠ k in atTop, a ≤ TauCeti.distortionTau K (Nk k) s
                (roughTheta K h (dist z.1 z.2)) * r ^ (-(Nk k)⁻¹) := by
              filter_upwards [eventually_lt_of_lt_liminf hc_lt (by isBoundedDefault),
                hr_lim.eventually (Ioi_mem_nhds hb_lt)] with k hk1 hk2
              have hab' : a ≤ b * c :=
                (ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl hc_top)).mp hab.le
              calc a ≤ b * c := hab'
                _ = c * b := mul_comm _ _
                _ ≤ _ := mul_le_mul' hk1.le hk2.le
            exact Filter.le_liminf_of_le (by isBoundedDefault) hev3
        exact (add_le_add (hterm (1 - t) _ (sub_pos.mpr ht.2) (by linarith [ht.1]) h00 h0t)
          (hterm t _ ht.1 ht.2 h10 h1t)).trans (ennreal_le_liminf_add _ _)
      have hstep_k : ∀ k,
          ∫⁻ z, (TauCeti.distortionTau K (Nk k) (1 - t) (roughTheta K h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-(Nk k)⁻¹) +
            TauCeti.distortionTau K (Nk k) t (roughTheta K h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-(Nk k)⁻¹)) ∂q ≤
            ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
              ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m := fun k ↦ by
        have h := hS_strict (Nk k) (hNk_gt k)
        rw [TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le (hN1.trans (hNk_gt k).le)),
          EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at h
        exact h
      have hlim_rhs : Tendsto (fun k ↦
          ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m) atTop
          (𝓝 (∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m)) := by
        have h1 : Tendsto (fun k ↦ -((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m : ℝ≥0∞) : EReal))
            atTop (𝓝 (-((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m : ℝ≥0∞) : EReal))) :=
              by
          rw [← TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le hN1)]
          exact hS_lim.congr fun k ↦
            TauCeti.renyiEntropy_eq_neg_lintegral (one_pos.trans_le (hN1.trans (hNk_gt k).le))
        have h2 : Tendsto (fun k ↦ ((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m : ℝ≥0∞) : EReal))
            atTop (𝓝 ((∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-N⁻¹) ∂m : ℝ≥0∞) : EReal)) := by
          simpa only [Function.comp_def, neg_neg] using h1.neg
        exact (EReal.isEmbedding_coe_ennreal.tendsto_nhds_iff (f := fun k ↦
          ∫⁻ y, ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y *
            ((η : ProbabilityMeasure Y) : Measure Y).rnDeriv m y ^ (-(Nk k)⁻¹) ∂m)).mpr h2
      exact hfatou.trans ((liminf_le_liminf (.of_forall hstep_k)).trans hlim_rhs.liminf_eq.le)
    · exact hS_strict N' hN'_gt
  -- Step 2C: Finish `t ∈ Icc 0 1` by handling `t = 0` and `t = 1` from `t = 1/2`!
  obtain ⟨η_half, _, _, hS_half⟩ := hstep2_open (1 / 2) ⟨by norm_num, by norm_num⟩
  have hbd_q : ∀ N' ≥ N, ∀ᵐ z ∂q,
      (1 < N' → K * (roughTheta K h (dist z.1 z.2)) ^ 2 < (N' - 1) * Real.pi ^ 2) ∧
      (N' = 1 → K * (roughTheta K h (dist z.1 z.2)) ^ 2 ≤ 0) := by
    intro N' hN'_ge
    have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
    have hne_bot : TauCeti.renyiEntropy N' m ((η_half : ProbabilityMeasure Y) : Measure Y) ≠ ⊥ :=
      TauCeti.renyiEntropy_ne_bot hN'1
    have hle := hS_half N' hN'_ge
    have hI_lt_top : ∫⁻ z, (TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
          (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' (1 / 2)
          (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q < ∞ := by
      rw [lt_top_iff_ne_top]; intro htop; rw [htop, EReal.coe_ennreal_top] at hle
      exact hne_bot (le_bot_iff.mp hle)
    have hae_fin : ∀ᵐ z ∂q,
        TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
          (roughTheta K h (dist z.1 z.2)) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' (1 / 2)
          (roughTheta K h (dist z.1 z.2)) * ν₁.rnDeriv m z.2 ^ (-N'⁻¹) < ∞ :=
      ae_lt_top' (((((measurable_distortionTau_right K N' (1 - (1 / 2 : ℝ)) hN'1
        (by norm_num) (by norm_num)).comp
        (by unfold roughTheta; split_ifs <;> fun_prop)).mul
        (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
      (((measurable_distortionTau_right K N' (1 / 2) hN'1
        (by norm_num) (by norm_num)).comp
        (by unfold roughTheta; split_ifs <;> fun_prop)).mul
        (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))).aemeasurable)
        hI_lt_top.ne
    have hr0_ae : ∀ᵐ z ∂q, ν₀.rnDeriv m z.1 ≠ 0 ∧ ν₀.rnDeriv m z.1 ≠ ∞ :=
      hq_cpl.measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_rnDeriv_ne_zero_and_ne_top hac₀)
    filter_upwards [hae_fin, hr0_ae] with z hz ⟨hr0, hrt⟩
    have hτ_ne_top : TauCeti.distortionTau K N' (1 - (1 / 2 : ℝ))
        (roughTheta K h (dist z.1 z.2)) ≠ ⊤ := by
      intro htop
      have hpos : ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ≠ 0 := by
        rw [← ENNReal.ofReal_toReal hrt, ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hr0 hrt)]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hr0 hrt) _)).ne'
      rw [htop, ENNReal.top_mul hpos, top_add] at hz; exact lt_irrefl ∞ hz
    constructor
    · intro hN'_gt1; by_contra hge; push Not at hge
      exact hτ_ne_top (TauCeti.distortionTau_eq_top_of_le hN'_gt1 hge)
    · rintro rfl; by_contra hpos; push Not at hpos
      exact hτ_ne_top (TauCeti.distortionTau_one_eq_top_of_pos hpos)
  refine ⟨q, hq_cpl, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · refine ⟨μ₀, hac₀, isCompact_univ.isBounded.subset (subset_univ _),
      ⟨by simp only [dist_self, zero_mul, zero_add]; exact hh0,
       by simp only [sub_zero, one_mul, le_add_iff_nonneg_right]; exact hh0⟩, fun N' hN'_ge ↦ ?_⟩
    have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg (one_pos.trans_le hN'1) hac₀,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hae : ∀ᵐ z ∂q,
        TauCeti.distortionTau K N' (1 - 0) (roughTheta K h (dist z.1 z.2)) *
          ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' 0 (roughTheta K h (dist z.1 z.2)) *
          ν₁.rnDeriv m z.2 ^ (-N'⁻¹) = ν₀.rnDeriv m z.1 ^ (-N'⁻¹) := by
      filter_upwards [hbd_q N' hN'_ge] with z ⟨hgt1, heq1⟩
      rw [sub_zero]
      rcases hN'1.eq_or_lt with h1 | hgt
      · rw [← h1, TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm),
          TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm)]; simp
      · rw [TauCeti.distortionTau_time_one (hgt1 hgt),
          TauCeti.distortionTau_time_zero (hgt1 hgt)]; simp
    rw [lintegral_congr_ae hae, ← hq_cpl.fst_eq, Measure.fst,
      lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_fst]
  · rcases ht.2.eq_or_lt with rfl | ht1
    · refine ⟨μ₁, hac₁, isCompact_univ.isBounded.subset (subset_univ _),
        ⟨by simp only [one_mul, le_add_iff_nonneg_right]; exact hh0,
         by simp only [sub_self, zero_mul, zero_add, dist_self]; exact hh0⟩, fun N' hN'_ge ↦ ?_⟩
      have hN'1 : 1 ≤ N' := hN1.trans hN'_ge
      rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg (one_pos.trans_le hN'1) hac₁,
        EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      have hae : ∀ᵐ z ∂q,
          TauCeti.distortionTau K N' (1 - 1) (roughTheta K h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' 1 (roughTheta K h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹) = ν₁.rnDeriv m z.2 ^ (-N'⁻¹) := by
        filter_upwards [hbd_q N' hN'_ge] with z ⟨hgt1, heq1⟩
        rw [sub_self]
        rcases hN'1.eq_or_lt with h1 | hgt
        · rw [← h1, TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm),
            TauCeti.distortionTau_one_of_nonpos (heq1 h1.symm)]; simp
        · rw [TauCeti.distortionTau_time_zero (hgt1 hgt),
            TauCeti.distortionTau_time_one (hgt1 hgt)]; simp
      rw [lintegral_congr_ae hae, ← hq_cpl.snd_eq, Measure.snd,
        lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_snd]
    · obtain ⟨η, hac, hmid, hS⟩ := hstep2_open t ⟨ht0, ht1⟩
      exact ⟨η, hac, isCompact_univ.isBounded.subset (subset_univ _), hmid, hS⟩

/-- **Audit §4.7 Master Theorem (`thm_BS_sturm_limit_stability`, V7 Theorem 6 `thm:BS_Stability`)**:
compact metric probability spaces converging in `TauCeti.sturmEDist 2` with `h_n → h`, `K_n → K`
(and `N_n → N`) preserve both `RoughCurv` (Bonciocat–Sturm 2009 Thm. 4.9) and weak `RoughCD`
(Bonciocat 2014 Thm. 5.1). -/
-- tier: T2
theorem thm_BS_sturm_limit_stability
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
    [∀ n, IsProbabilityMeasure (M_n n).reference]
    (M : TauCeti.MetricMeasureSpace Y) [IsProbabilityMeasure M.reference]
    {h_n K_n N_n : ℕ → ℝ} {h K N : ℝ}
    (hh_nn : ∀ n, 0 ≤ h_n n) (hN_ge1 : ∀ n, 1 ≤ N_n n)
    (hD : Tendsto (fun n ↦ TauCeti.sturmEDist 2 (M_n n).reference M.reference) atTop (𝓝 0))
    (hh : Tendsto h_n atTop (𝓝 h))
    (hK : Tendsto K_n atTop (𝓝 K))
    (hN : Tendsto N_n atTop (𝓝 N)) :
    ((∀ n, RoughCurv (M_n n) (h_n n) (K_n n)) → RoughCurv M h K) ∧
    ((∀ n, RoughCD (M_n n) (h_n n) (K_n n) (N_n n)) → RoughCD M h K N) :=
  ⟨thm_BS_sturm_limit_stability_roughCurv M_n M hh_nn hD hh hK,
    thm_BS_sturm_limit_stability_roughCD M_n M hh_nn hN_ge1 hD hh hK hN⟩

end SturmLimitStability

end RoughRicciPolytopes

end
