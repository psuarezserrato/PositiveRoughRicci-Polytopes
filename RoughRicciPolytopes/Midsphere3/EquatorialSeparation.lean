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

public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
public import RoughRicciPolytopes.Midsphere3.DualCapsAndSandwich
public import RoughRicciPolytopes.SphereCD.McCannSphereCD
public import RoughRicciPolytopes.RoughTransport.SharpCalibration
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Positive Midsphere Rough Curvature, Vertex Thresholds, and Equatorial Separation (`W4`)

This module formalizes Proposition `prop:pos-roughBS-3polyhedra` (`AlexandrovSpectralPolytopes-2026`
L1250–1300):

1. **Sharp $\varepsilon = 0$ Midsphere Rough Curvature (`prop_pos_roughBS_3polyhedra_sharp`,
   L1254–1256)**:
   * Normalized Sturm distance bound
     $\mathbb{D}((V', d_S, m_V), (S^2(c, r_{\mathrm{mid}}), d_S, m)) \le r_{\max}$;
   * Weak $h\text{-}\mathsf{CD}(1 / r_{\mathrm{mid}}^2, 2)$ and
     $h\text{-}\mathrm{Curv} \ge 1 / r_{\mathrm{mid}}^2$ at $h_0 = 4 r_{\max}$ and all
     $h \ge 4 r_{\max}$;
   * Strong $h\text{-}\mathsf{CD}^s(1 / r_{\mathrm{mid}}^2, 2)$ at
     $h_s = \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}$ and every
     $\sqrt{2\pi r_{\mathrm{mid}}(4 r_{\max} + \varepsilon)}$ with $\varepsilon \ge 0$.
2. **Spherical-Cap Vertex-Count Thresholds & $I_1$ Non-Vacuity (`thm_midsphere3_card_thresholds`,
   L1257–1264)**:
   * $4 r_{\max} < \pi r_{\mathrm{mid}} \implies r_{\max} < \frac{\pi}{4} r_{\mathrm{mid}} \wedge
     7 \le |V(P)|$;
   * $\sqrt{8\pi r_{\mathrm{mid}} r_{\max}} < \pi r_{\mathrm{mid}} \implies
     r_{\max} < \frac{\pi}{8} r_{\mathrm{mid}} \wedge 27 \le |V(P)|$;
   * Concrete non-vacuity certification on `canonicalIcosahedronI1_midsphere` ($N_V = 42 \ge 27$).
3. **Fixed-$(K, N, D)$ Equatorial Cycle Separation at $\rho_{\mathrm{vol}} = 1$
   (`equatorialCycle`, `prop_equatorial_fixedKND_separation`, L1265–1300)**:
   * Uniform $2q$-point equatorial cycles $E_{2q} \subset S^1(c, r_{\mathrm{mid}}) \subset
     S^2(c, r_{\mathrm{mid}})$ ($\rho_{\mathrm{vol}} = 1$,
     $\operatorname{diam} = \pi r_{\mathrm{mid}}$);
   * Part (a): $E_2$ fails weak $h\text{-}\mathsf{CD}(K, 2)$ for
     $0 \le h < \frac{\pi}{3} r_{\mathrm{mid}}$
     and fails strong $h\text{-}\mathsf{CD}^s(K, 2)$ for $0 \le h < \frac{\pi}{2} r_{\mathrm{mid}}$;
   * Part (b): For every $q \ge 1$, $E_{2q}$ fails strong $h\text{-}\mathsf{CD}^s(K, 2)$ for
     $0 < h < \frac{\pi}{60} r_{\mathrm{mid}}$ (and $0 < h < \frac{\pi}{12} r_{\mathrm{mid}}$ for
     $1 \le q \le 8$), hence fails weak $h_0\text{-}\mathsf{CD}(K, 2)$ for
     $0 \le h_0 < \frac{\pi}{7200} r_{\mathrm{mid}}$; moreover $S^1$ fails
     $\mathsf{CD}(K, \infty)$ while $\mathbb{D}(E_{2q}, S^1) \le \frac{\pi}{2q} r_{\mathrm{mid}}
     \to 0$, and no sequence $h_q \to 0$ can satisfy weak $h_q\text{-}\mathsf{CD}(K, 2)$ or
     $h_q\text{-}\mathrm{Curv} \ge K$ along $\{E_{2q}\}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Topology Function

namespace RoughRicciPolytopes

/-! ### 0. Tracked Arithmetic & Threshold Helper Lemmas (`tier: T0`) -/

-- tier: T0
theorem midsphere_strong_ratio_lt {r_mid r_max : ℝ}
    (hmid : 0 < r_mid) (h8 : 8 * r_max < Real.pi * r_mid) :
    r_max / r_mid < Real.pi / 8 :=
  by
  field_simp [hmid]
  linarith [h8]

-- tier: T0
theorem midsphere_weak_threshold_lt {r_mid r_max : ℝ}
    (h4 : 4 * r_max < Real.pi * r_mid) :
    r_max < (Real.pi / 4) * r_mid :=
  by
  field_simp
  linarith

-- tier: T0
theorem midsphere_strong_threshold_lt {r_mid r_max : ℝ}
    (hmid : 0 < r_mid) (hmax : 0 ≤ r_max)
    (h8 : Real.sqrt (8 * Real.pi * r_mid * r_max) < Real.pi * r_mid) :
    r_max < (Real.pi / 8) * r_mid := by
  have hprod_nn : 0 ≤ 8 * Real.pi * r_mid * r_max :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hmid.le) hmax
  have hpi_mid_pos : 0 < Real.pi * r_mid := mul_pos Real.pi_pos hmid
  have hsq : 8 * Real.pi * r_mid * r_max < (Real.pi * r_mid) ^ 2 := by
    have h1 := pow_lt_pow_left₀ h8 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hprod_nn] at h1
  have h8_lt : 8 * r_max < Real.pi * r_mid := by
    nlinarith [hpi_mid_pos]
  linarith

-- tier: T0
theorem v3_equatorial_strong_ratio_lt_one : (1 : ℝ) / 12 < 1 :=
  by
  norm_num

-- tier: T0
theorem v3_equatorial_weak_margin : (Real.pi : ℝ) / 7200 < Real.pi / 60 :=
  by
  field_simp
  norm_num

/-! ### 1. Normalized Round Spheres & Homothetic Scaling of Rough Curvature -/

section NormalizedSphereAndScaling

/-- Normalized surface probability measure $m := \sigma_{c, r}(S^N)^{-1} \sigma_{c, r}$ on
`RoundSphere N c r` (`L1246`). -/
def roundSphereProbMeasure (N : ℕ) (c : Euc (N + 1)) (r : ℝ) : Measure (RoundSphere N c r) :=
  (roundSphereMeasure N c r Set.univ)⁻¹ • roundSphereMeasure N c r

theorem isProbabilityMeasure_roundSphereProbMeasure (N : ℕ) (c : Euc (N + 1)) {r : ℝ}
    (hr : 0 < r) : IsProbabilityMeasure (roundSphereProbMeasure N c r) := by
  have hvol : 0 < r ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hr N) (TauCeti.roundSphereVolume_pos N)
  have huniv := roundSphereMeasure_univ N c hr
  have hne0 : roundSphereMeasure N c r Set.univ ≠ 0 := by
    rw [huniv]; exact (ENNReal.ofReal_pos.mpr hvol).ne'
  have hne_top : roundSphereMeasure N c r Set.univ ≠ ∞ := by
    rw [huniv]; exact ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  rw [roundSphereProbMeasure, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hne_top]

theorem isOpenPosMeasure_roundSphereProbMeasure (N : ℕ) (c : Euc (N + 1)) {r : ℝ}
    (hr : 0 < r) : (roundSphereProbMeasure N c r).IsOpenPosMeasure := by
  have hvol : 0 < r ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hr N) (TauCeti.roundSphereVolume_pos N)
  have huniv := roundSphereMeasure_univ N c hr
  have hinv_ne0 : (roundSphereMeasure N c r Set.univ)⁻¹ ≠ 0 := by
    rw [huniv, ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top
  have := isOpenPosMeasure_roundSphereMeasure N c hr
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [roundSphereProbMeasure, smul_apply, smul_eq_mul]
  exact mul_ne_zero hinv_ne0 (hU.measure_pos (roundSphereMeasure N c r) hUne).ne'

/-- Bundled normalized round-sphere metric-measure space $(S^N(c, r), d_S, m)$ (`L1246`). -/
def SphereProbMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    TauCeti.MetricMeasureSpace (RoundSphere N c r) where
  reference := roundSphereProbMeasure N c r
  finite_bounded s _ := by
    have : IsProbabilityMeasure (roundSphereProbMeasure N c r) :=
      isProbabilityMeasure_roundSphereProbMeasure N c hr
    exact measure_lt_top _ s

@[simp]
theorem SphereProbMMS_reference (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    (SphereProbMMS N c r hr).reference = roundSphereProbMeasure N c r :=
  rfl

instance instIsProbabilityMeasureSphereProbMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (SphereProbMMS N c r hr).reference :=
  isProbabilityMeasure_roundSphereProbMeasure N c hr

instance instIsOpenPosMeasureSphereProbMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    (SphereProbMMS N c r hr).reference.IsOpenPosMeasure :=
  isOpenPosMeasure_roundSphereProbMeasure N c hr

/-- Measure-normalization `HomotheticMMSEquiv` (`r_dist = 1`) from `SphereMMS N c r hr` to
`SphereProbMMS N c r hr`. -/
def sphereToProbEquiv (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    HomotheticMMSEquiv (SphereMMS N c r hr) (SphereProbMMS N c r hr)
      1 (r ^ N * TauCeti.roundSphereVolume N)⁻¹ where
  equiv := Equiv.refl _
  hr := one_pos
  hc := inv_pos.mpr (mul_pos (pow_pos hr N) (TauCeti.roundSphereVolume_pos N))
  dist_map x y := (one_mul (dist x y)).symm
  reference_eq := by
    have hvol : 0 < r ^ N * TauCeti.roundSphereVolume N :=
      mul_pos (pow_pos hr N) (TauCeti.roundSphereVolume_pos N)
    change roundSphereProbMeasure N c r =
      ENNReal.ofReal (r ^ N * TauCeti.roundSphereVolume N)⁻¹ •
        (roundSphereMeasure N c r).map id
    rw [Measure.map_id, roundSphereProbMeasure, roundSphereMeasure_univ N c hr,
      ENNReal.ofReal_inv_of_pos hvol]

namespace HomotheticMMSEquiv

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
  {r c : ℝ}

/-- Pushforward of any coupling `q ∈ Π(μ, ν)` along `E × E`. -/
theorem isCoupling_map (E : HomotheticMMSEquiv M₁ M₂ r c) {μ ν : Measure X}
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q μ ν) :
    TauCeti.IsCoupling (q.map (E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv))
      (μ.map E.equiv) (ν.map E.equiv) := by
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
    have hcomp : (Prod.fst ∘ eProd : X × X → Y) = E.equiv ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_fst, ← Measure.fst, hq.fst_eq]
  · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
    have hcomp : (Prod.snd ∘ eProd : X × X → Y) = E.equiv ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_snd, ← Measure.snd, hq.snd_eq]

/-- Homothetic scaling of weak `RoughCD` (`0 ≤ K`, `0 ≤ h`, `1 ≤ N`): `h-CD(K, N)` on `M₁` implies
`(r * h)-CD(K / r ^ 2, N)` on `M₂`. -/
theorem roughCD (E : HomotheticMMSEquiv M₁ M₂ r c) {h K N : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N) (hCD : RoughCD M₁ h K N) :
    RoughCD M₂ (r * h) (K / r ^ 2) N := by
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁
  let μ₀ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₀
  let μ₁ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₁
  have hcomp_id : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
  have hν₀_eq : E.mapW2 μ₀ = ν₀ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₀ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hν₁_eq : E.mapW2 μ₁ = ν₁ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₁ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₀_eq]; exact hac₀
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₁_eq]; exact hac₁
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₀_eq]; exact hb₀
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₁_eq]; exact hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hq' : TauCeti.IsCoupling (q.map eProd)
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    have hm := E.isCoupling_map hq
    rwa [← E.coe_mapW2 μ₀, ← E.coe_mapW2 μ₁, hν₀_eq, hν₁_eq] at hm
  refine ⟨q.map eProd, hq', fun t ht ↦ ?_⟩
  obtain ⟨η, hac_t, hb_t, hrough, hS⟩ := hall t ht
  have hrough' : IsRoughIntermediate (r * h) ν₀ ν₁ t (E.mapW2 η) := by
    rw [← hν₀_eq, ← hν₁_eq]
    refine ⟨?_, ?_⟩
    · rw [E.dist_mapW2, E.dist_mapW2]
      have h1 := mul_le_mul_of_nonneg_left hrough.1 E.hr.le
      linarith
    · rw [E.dist_mapW2, E.dist_mapW2]
      have h2 := mul_le_mul_of_nonneg_left hrough.2 E.hr.le
      linarith
  refine ⟨E.mapW2 η, by rw [E.coe_mapW2, E.absCont_map_iff]; exact hac_t,
    by rw [E.coe_mapW2, E.support_map, E.isBounded_image_iff]; exact hb_t, hrough',
    fun N' hN' ↦ ?_⟩
  have hN'1 : 1 ≤ N' := hN.trans hN'
  have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
  rw [E.coe_mapW2, E.renyiEntropy_map hN'0 hac_t, MeasureTheory.lintegral_map_equiv _ eProd]
  have hfst_eq : q.map Prod.fst = ((μ₀ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.fst_eq, Measure.fst]
  have hsnd_eq : q.map Prod.snd = ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.snd_eq, Measure.snd]
  have hae₀ : ∀ᵐ z ∂q, ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
      (E.equiv z.1) ^ (-N'⁻¹) =
      ENNReal.ofReal (c ^ N'⁻¹) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) := by
    have hae_z : ∀ᵐ z ∂q,
        (((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
          (E.equiv z.1) =
          ENNReal.ofReal c⁻¹ * ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv
            M₁.reference z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [hfst_eq]; exact hac_μ₀.ae_le (E.ae_rnDeriv_map hac_μ₀))
    have hae_fin : ∀ᵐ z ∂q,
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 < ∞ :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [hfst_eq]; exact hac_μ₀.ae_le (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top
          M₁.reference))
    filter_upwards [hae_z, hae_fin] with z hz hfin
    have hν_map : ((ν₀ : ProbabilityMeasure Y) : Measure Y) =
        ((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv := by
      rw [← hν₀_eq, E.coe_mapW2]
    rw [hν_map, hz]
    rcases eq_or_ne (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1) 0
      with h0 | h0
    · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
      rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
  have hae₁ : ∀ᵐ z ∂q, ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
      (E.equiv z.2) ^ (-N'⁻¹) =
      ENNReal.ofReal (c ^ N'⁻¹) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹) := by
    have hae_z : ∀ᵐ z ∂q,
        (((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
          (E.equiv z.2) =
          ENNReal.ofReal c⁻¹ * ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv
            M₁.reference z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (by
        rw [hsnd_eq]; exact hac_μ₁.ae_le (E.ae_rnDeriv_map hac_μ₁))
    have hae_fin : ∀ᵐ z ∂q,
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 < ∞ :=
      ae_of_ae_map measurable_snd.aemeasurable (by
        rw [hsnd_eq]; exact hac_μ₁.ae_le (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top
          M₁.reference))
    filter_upwards [hae_z, hae_fin] with z hz hfin
    have hν_map : ((ν₁ : ProbabilityMeasure Y) : Measure Y) =
        ((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv := by
      rw [← hν₁_eq, E.coe_mapW2]
    rw [hν_map, hz]
    rcases eq_or_ne (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2) 0
      with h0 | h0
    · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
      rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
  have hKr_nn : 0 ≤ K / r ^ 2 := div_nonneg hK (sq_nonneg r)
  have htheta (z : X × X) :
      roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2)) =
        r * roughTheta K h (dist z.1 z.2) := by
    rw [E.dist_map, roughTheta_of_nonneg hKr_nn, roughTheta_of_nonneg hK,
      show r * dist z.1 z.2 - r * h = r * (dist z.1 z.2 - h) by ring,
      mul_max_of_nonneg _ _ E.hr.le, mul_zero]
  have hm_tau (s : ℝ) : Measurable fun z : X × X ↦
      TauCeti.distortionTau K N' s (roughTheta K h (dist z.1 z.2)) := by
    have hm_rt : Measurable fun z : X × X ↦ roughTheta K h (dist z.1 z.2) := by
      simp only [roughTheta_of_nonneg hK]
      exact (((continuous_fst.dist continuous_snd).sub continuous_const).max
        continuous_const).measurable
    -- `distortionTau K N' s` is Borel measurable on `ℝ`:
    have hm_dt : Measurable fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ := by
      have hqm : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
        (continuous_const.mul (continuous_pow 2)).measurable
      rcases hN'1.eq_or_lt with rfl | hlt
      · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K 1 s θ) =
            fun θ ↦ if 0 < K * θ ^ 2 then ∞ else ENNReal.ofReal s := by
          ext θ
          rcases lt_or_ge 0 (K * θ ^ 2) with hp | hnp
          · rw [ite_eq_left hp, TauCeti.distortionTau_one_eq_top_of_pos hp]
          · rw [ite_eq_right (not_lt.mpr hnp), TauCeti.distortionTau_one_of_nonpos hnp]
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_const hqm)
          measurable_const measurable_const
      · have hm_pos : 0 < N' - 1 := sub_pos.mpr hlt
        have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ) =
            fun θ ↦ if (N' - 1) * Real.pi ^ 2 ≤ K * θ ^ 2 then ∞
              else ENNReal.ofReal s ^ (1 / N') *
                (if 0 < K * θ ^ 2 then
                  ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / (N' - 1))) /
                    Real.sin (Real.sqrt (K * θ ^ 2 / (N' - 1))))
                else ENNReal.ofReal s) ^ (1 - 1 / N') := by
          ext θ
          rcases le_or_gt ((N' - 1) * Real.pi ^ 2) (K * θ ^ 2) with hge | hlt_pi
          · rw [ite_eq_left hge, TauCeti.distortionTau_eq_top_of_le hlt hge]
          · rw [ite_eq_right (not_le.mpr hlt_pi), TauCeti.distortionTau_of_one_lt hlt hlt_pi]
            congr 2
            rcases lt_or_ge 0 (K * θ ^ 2) with hp | hnp
            · rw [ite_eq_left hp, TauCeti.distortionSigma_of_pos hp hlt_pi]
            · have hz : K * θ ^ 2 = 0 := le_antisymm hnp (mul_nonneg hK (sq_nonneg θ))
              rw [ite_eq_right (not_lt.mpr hnp)]
              have h0_θ : K = 0 ∨ θ = 0 := by
                rcases mul_eq_zero.mp hz with hK0 | hθ2
                · exact Or.inl hK0
                · exact Or.inr (sq_eq_zero_iff.mp hθ2)
              rcases h0_θ with rfl | rfl
              · simp [TauCeti.distortionSigma_zero_left]
              · simp [TauCeti.distortionSigma_zero_right]
        rw [heq]
        have hrp : Measurable fun θ : ℝ ↦ Real.sqrt (K * θ ^ 2 / (N' - 1)) :=
          (Real.continuous_sqrt.comp
            ((continuous_const.mul (continuous_pow 2)).div_const (N' - 1))).measurable
        have hbp : Measurable fun θ : ℝ ↦
            ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / (N' - 1))) /
              Real.sin (Real.sqrt (K * θ ^ 2 / (N' - 1)))) :=
          ENNReal.measurable_ofReal.comp
            (((Real.continuous_sin.measurable.comp (measurable_const.mul hrp))).div
              (Real.continuous_sin.measurable.comp hrp))
        exact Measurable.ite (measurableSet_le measurable_const hqm) measurable_const
          (measurable_const.mul
            ((Measurable.ite (measurableSet_lt measurable_const hqm) hbp
              measurable_const).pow_const _))
    exact hm_dt.comp hm_rt
  have hm_sum : Measurable fun z : X × X ↦
      TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹) :=
    ((hm_tau (1 - t)).mul (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
      ((hm_tau t).mul (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))
  have hint_eq : ∫⁻ z, (TauCeti.distortionTau (K / r ^ 2) N' (1 - t)
        (roughTheta (K / r ^ 2) (r * h) (dist (eProd z).1 (eProd z).2)) *
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).1 ^ (-N'⁻¹) +
      TauCeti.distortionTau (K / r ^ 2) N' t
        (roughTheta (K / r ^ 2) (r * h) (dist (eProd z).1 (eProd z).2)) *
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).2 ^ (-N'⁻¹))
      ∂q =
    ENNReal.ofReal (c ^ N'⁻¹) * ∫⁻ z,
      (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹)) ∂q := by
    rw [← lintegral_const_mul _ hm_sum]
    refine lintegral_congr_ae ((hae₀.and hae₁).mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)
    change TauCeti.distortionTau (K / r ^ 2) N' (1 - t)
        (roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2))) *
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.1) ^ (-N'⁻¹) +
      TauCeti.distortionTau (K / r ^ 2) N' t
        (roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2))) *
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.2) ^ (-N'⁻¹) = _
    rw [htheta z, distortionTau_div_sq_mul hN'1 E.hr.ne',
      distortionTau_div_sq_mul hN'1 E.hr.ne', hz₀, hz₁]
    ring
  have _ := hh
  rw [hint_eq, EReal.coe_ennreal_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hS N' hN') (EReal.coe_ennreal_nonneg _)

/-- Homothetic scaling of strong `RoughCDs` (`0 ≤ K`, `0 ≤ h`, `1 ≤ N`): `h-CD^s(K, N)` on `M₁`
implies `(r * h)-CD^s(K / r ^ 2, N)` on `M₂`. -/
theorem roughCDs (E : HomotheticMMSEquiv M₁ M₂ r c) {h K N : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hN : 1 ≤ N) (hCDs : RoughCDs M₁ h K N) :
    RoughCDs M₂ (r * h) (K / r ^ 2) N := by
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁
  let μ₀ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₀
  let μ₁ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₁
  have hcomp_id : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
  have hν₀_eq : E.mapW2 μ₀ = ν₀ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₀ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hν₁_eq : E.mapW2 μ₁ = ν₁ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₁ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₀_eq]; exact hac₀
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₁_eq]; exact hac₁
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₀_eq]; exact hb₀
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₁_eq]; exact hb₁
  -- Reuse coupling & Rényi scaling from `roughCD` while transporting strong intermediate points:
  obtain ⟨q, hq, hall⟩ := hCDs hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁
  have hCD_weak : RoughCD M₁ h K N := roughCDs_implies_roughCD_same_scale hh hCDs
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hq' : TauCeti.IsCoupling (q.map eProd)
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    have hm := E.isCoupling_map hq
    rwa [← E.coe_mapW2 μ₀, ← E.coe_mapW2 μ₁, hν₀_eq, hν₁_eq] at hm
  -- Build a single-pair `RoughCD` wrapper on `(μ₀, μ₁)` to transport `hS` cleanly:
  refine ⟨q.map eProd, hq', fun t ht ↦ ?_⟩
  obtain ⟨η, hac_t, hb_t, hstrong, hS⟩ := hall t ht
  have hstrong' : IsStrongRoughIntermediate (r * h) ν₀ ν₁ t (E.mapW2 η) := by
    rw [← hν₀_eq, ← hν₁_eq]
    unfold IsStrongRoughIntermediate at hstrong ⊢
    rw [E.dist_mapW2, E.dist_mapW2, E.dist_mapW2]
    have hmul := mul_le_mul_of_nonneg_left hstrong (sq_nonneg r)
    linarith [show r ^ 2 * ((1 - t) * dist μ₀ η ^ 2 + t * dist η μ₁ ^ 2) =
      (1 - t) * (r * dist μ₀ η) ^ 2 + t * (r * dist η μ₁) ^ 2 by ring,
      show r ^ 2 * (t * (1 - t) * dist μ₀ μ₁ ^ 2 + h ^ 2) =
      t * (1 - t) * (r * dist μ₀ μ₁) ^ 2 + (r * h) ^ 2 by ring]
  have _ := hCD_weak
  refine ⟨E.mapW2 η, by rw [E.coe_mapW2, E.absCont_map_iff]; exact hac_t,
    by rw [E.coe_mapW2, E.support_map, E.isBounded_image_iff]; exact hb_t, hstrong',
    fun N' hN' ↦ ?_⟩
  have hN'1 : 1 ≤ N' := hN.trans hN'
  have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
  rw [E.coe_mapW2, E.renyiEntropy_map hN'0 hac_t, MeasureTheory.lintegral_map_equiv _ eProd]
  have hfst_eq : q.map Prod.fst = ((μ₀ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.fst_eq, Measure.fst]
  have hsnd_eq : q.map Prod.snd = ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.snd_eq, Measure.snd]
  have hae₀ : ∀ᵐ z ∂q, ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
      (E.equiv z.1) ^ (-N'⁻¹) =
      ENNReal.ofReal (c ^ N'⁻¹) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) := by
    have hae_z : ∀ᵐ z ∂q,
        (((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
          (E.equiv z.1) =
          ENNReal.ofReal c⁻¹ * ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv
            M₁.reference z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [hfst_eq]; exact hac_μ₀.ae_le (E.ae_rnDeriv_map hac_μ₀))
    have hae_fin : ∀ᵐ z ∂q,
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 < ∞ :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [hfst_eq]; exact hac_μ₀.ae_le (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top
          M₁.reference))
    filter_upwards [hae_z, hae_fin] with z hz hfin
    have hν_map : ((ν₀ : ProbabilityMeasure Y) : Measure Y) =
        ((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv := by
      rw [← hν₀_eq, E.coe_mapW2]
    rw [hν_map, hz]
    rcases eq_or_ne (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1) 0
      with h0 | h0
    · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
      rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
  have hae₁ : ∀ᵐ z ∂q, ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
      (E.equiv z.2) ^ (-N'⁻¹) =
      ENNReal.ofReal (c ^ N'⁻¹) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹) := by
    have hae_z : ∀ᵐ z ∂q,
        (((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
          (E.equiv z.2) =
          ENNReal.ofReal c⁻¹ * ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv
            M₁.reference z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (by
        rw [hsnd_eq]; exact hac_μ₁.ae_le (E.ae_rnDeriv_map hac_μ₁))
    have hae_fin : ∀ᵐ z ∂q,
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 < ∞ :=
      ae_of_ae_map measurable_snd.aemeasurable (by
        rw [hsnd_eq]; exact hac_μ₁.ae_le (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top
          M₁.reference))
    filter_upwards [hae_z, hae_fin] with z hz hfin
    have hν_map : ((ν₁ : ProbabilityMeasure Y) : Measure Y) =
        ((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv := by
      rw [← hν₁_eq, E.coe_mapW2]
    rw [hν_map, hz]
    rcases eq_or_ne (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2) 0
      with h0 | h0
    · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
      rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
  have hKr_nn : 0 ≤ K / r ^ 2 := div_nonneg hK (sq_nonneg r)
  have htheta (z : X × X) :
      roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2)) =
        r * roughTheta K h (dist z.1 z.2) := by
    rw [E.dist_map, roughTheta_of_nonneg hKr_nn, roughTheta_of_nonneg hK,
      show r * dist z.1 z.2 - r * h = r * (dist z.1 z.2 - h) by ring,
      mul_max_of_nonneg _ _ E.hr.le, mul_zero]
  -- Pull `c ^ N'⁻¹` out of the upper Lebesgue integral via `lintegral_const_mul''`:
  have hae_m : AEMeasurable (fun z : X × X ↦
      TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹)) q := by
    have hm_rt : Measurable fun z : X × X ↦ roughTheta K h (dist z.1 z.2) := by
      simp only [roughTheta_of_nonneg hK]
      exact (((continuous_fst.dist continuous_snd).sub continuous_const).max
        continuous_const).measurable
    have hm_dt (s : ℝ) : Measurable fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ := by
      have hqm : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
        (continuous_const.mul (continuous_pow 2)).measurable
      rcases hN'1.eq_or_lt with rfl | hlt
      · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K 1 s θ) =
            fun θ ↦ if 0 < K * θ ^ 2 then ∞ else ENNReal.ofReal s := by
          ext θ
          rcases lt_or_ge 0 (K * θ ^ 2) with hp | hnp
          · rw [ite_eq_left hp, TauCeti.distortionTau_one_eq_top_of_pos hp]
          · rw [ite_eq_right (not_lt.mpr hnp), TauCeti.distortionTau_one_of_nonpos hnp]
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_const hqm)
          measurable_const measurable_const
      · have heq : (fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ) =
            fun θ ↦ if (N' - 1) * Real.pi ^ 2 ≤ K * θ ^ 2 then ∞
              else ENNReal.ofReal s ^ (1 / N') *
                (if 0 < K * θ ^ 2 then
                  ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / (N' - 1))) /
                    Real.sin (Real.sqrt (K * θ ^ 2 / (N' - 1))))
                else ENNReal.ofReal s) ^ (1 - 1 / N') := by
          ext θ
          rcases le_or_gt ((N' - 1) * Real.pi ^ 2) (K * θ ^ 2) with hge | hlt_pi
          · rw [ite_eq_left hge, TauCeti.distortionTau_eq_top_of_le hlt hge]
          · rw [ite_eq_right (not_le.mpr hlt_pi), TauCeti.distortionTau_of_one_lt hlt hlt_pi]
            congr 2
            rcases lt_or_ge 0 (K * θ ^ 2) with hp | hnp
            · rw [ite_eq_left hp, TauCeti.distortionSigma_of_pos hp hlt_pi]
            · have hz : K * θ ^ 2 = 0 := le_antisymm hnp (mul_nonneg hK (sq_nonneg θ))
              rw [ite_eq_right (not_lt.mpr hnp)]
              rcases mul_eq_zero.mp hz with rfl | hθ2
              · simp [TauCeti.distortionSigma_zero_left]
              · rw [sq_eq_zero_iff.mp hθ2]; simp [TauCeti.distortionSigma_zero_right]
        rw [heq]
        have hrp : Measurable fun θ : ℝ ↦ Real.sqrt (K * θ ^ 2 / (N' - 1)) :=
          (Real.continuous_sqrt.comp
            ((continuous_const.mul (continuous_pow 2)).div_const (N' - 1))).measurable
        have hbp : Measurable fun θ : ℝ ↦
            ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / (N' - 1))) /
              Real.sin (Real.sqrt (K * θ ^ 2 / (N' - 1)))) :=
          ENNReal.measurable_ofReal.comp
            (((Real.continuous_sin.measurable.comp (measurable_const.mul hrp))).div
              (Real.continuous_sin.measurable.comp hrp))
        exact Measurable.ite (measurableSet_le measurable_const hqm) measurable_const
          (measurable_const.mul
            ((Measurable.ite (measurableSet_lt measurable_const hqm) hbp
              measurable_const).pow_const _))
    exact (((hm_dt (1 - t)).comp hm_rt).mul
      (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
      (((hm_dt t).comp hm_rt).mul
        (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _)) |>.aemeasurable
  have hint_eq : ∫⁻ z, (TauCeti.distortionTau (K / r ^ 2) N' (1 - t)
        (roughTheta (K / r ^ 2) (r * h) (dist (eProd z).1 (eProd z).2)) *
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).1 ^ (-N'⁻¹) +
      TauCeti.distortionTau (K / r ^ 2) N' t
        (roughTheta (K / r ^ 2) (r * h) (dist (eProd z).1 (eProd z).2)) *
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).2 ^ (-N'⁻¹))
      ∂q =
    ENNReal.ofReal (c ^ N'⁻¹) * ∫⁻ z,
      (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹)) ∂q := by
    rw [← lintegral_const_mul'' _ hae_m]
    refine lintegral_congr_ae ((hae₀.and hae₁).mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)
    change TauCeti.distortionTau (K / r ^ 2) N' (1 - t)
        (roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2))) *
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.1) ^ (-N'⁻¹) +
      TauCeti.distortionTau (K / r ^ 2) N' t
        (roughTheta (K / r ^ 2) (r * h) (dist (E.equiv z.1) (E.equiv z.2))) *
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.2) ^ (-N'⁻¹) = _
    rw [htheta z, distortionTau_div_sq_mul hN'1 E.hr.ne',
      distortionTau_div_sq_mul hN'1 E.hr.ne', hz₀, hz₁]
    ring
  rw [hint_eq, EReal.coe_ennreal_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hS N' hN') (EReal.coe_ennreal_nonneg _)

/-- Homothetic scaling of `perturbedWassersteinPlus` (`0 ≤ h`). -/
theorem perturbedWassersteinPlus_map (E : HomotheticMMSEquiv M₁ M₂ r c) {h : ℝ} (_hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinPlus (r * h)
      ((E.mapW2 μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((E.mapW2 μ₁ : ProbabilityMeasure Y) : Measure Y) =
    r * perturbedWassersteinPlus h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hcost (q₀ : Measure (X × X)) :
      (∫⁻ w, ENNReal.ofReal ((max (dist w.1 w.2 - r * h) 0) ^ 2) ∂(q₀.map eProd)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal r *
        (∫⁻ z, ENNReal.ofReal ((max (dist z.1 z.2 - h) 0) ^ 2) ∂q₀) ^ (1 / 2 : ℝ) := by
    rw [MeasureTheory.lintegral_map_equiv _ eProd]
    have hpt (z : X × X) :
        ENNReal.ofReal ((max (dist (eProd z).1 (eProd z).2 - r * h) 0) ^ 2) =
          ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((max (dist z.1 z.2 - h) 0) ^ 2) := by
      change ENNReal.ofReal ((max (dist (E.equiv z.1) (E.equiv z.2) - r * h) 0) ^ 2) = _
      rw [E.dist_map, show r * dist z.1 z.2 - r * h = r * (dist z.1 z.2 - h) by ring,
        ← ENNReal.ofReal_mul (sq_nonneg r), ← mul_pow, mul_max_of_nonneg _ _ E.hr.le, mul_zero]
    simp_rw [hpt]
    have hm : Measurable fun z : X × X ↦ ENNReal.ofReal ((max (dist z.1 z.2 - h) 0) ^ 2) :=
      ((((continuous_fst.dist continuous_snd).sub continuous_const).max continuous_const).pow
        2).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ hm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by positivity), ← Real.rpow_natCast,
      Nat.cast_ofNat, ← Real.rpow_mul E.hr.le]
    norm_num
  have hed : perturbedWassersteinEDistPlus (r * h) (ν₀.map E.equiv) (ν₁.map E.equiv) =
      ENNReal.ofReal r * perturbedWassersteinEDistPlus h ν₀ ν₁ := by
    apply le_antisymm
    · simp only [perturbedWassersteinEDistPlus]
      rw [ENNReal.mul_iInf (fun htop ↦ (ENNReal.ofReal_ne_top htop).elim)]
      refine le_iInf fun q₀ ↦ ?_
      by_cases hq₀ : TauCeti.IsCoupling q₀ ν₀ ν₁
      · rw [iInf_pos hq₀, ← hcost q₀]
        exact iInf₂_le (q₀.map eProd) (E.isCoupling_map hq₀)
      · rw [iInf_neg hq₀, ENNReal.mul_top (ENNReal.ofReal_pos.mpr E.hr).ne']
        exact le_top
    · refine le_iInf₂ fun q' hq' ↦ ?_
      let q₀ : Measure (X × X) := q'.map eProd.symm
      have hq_eq : q₀.map eProd = q' := by
        dsimp only [q₀]; rw [Measure.map_map eProd.measurable eProd.symm.measurable]; simp
      have hq₀ : TauCeti.IsCoupling q₀ ν₀ ν₁ := by
        have hm := E.symm.isCoupling_map hq'
        dsimp only [HomotheticMMSEquiv.symm] at hm
        have hc0 : (ν₀.map E.equiv).map E.equiv.symm = ν₀ := by
          rw [Measure.map_map E.measurable_equiv_symm E.measurable_equiv,
            show E.equiv.symm ∘ E.equiv = id from funext E.equiv.symm_apply_apply, Measure.map_id]
        have hc1 : (ν₁.map E.equiv).map E.equiv.symm = ν₁ := by
          rw [Measure.map_map E.measurable_equiv_symm E.measurable_equiv,
            show E.equiv.symm ∘ E.equiv = id from funext E.equiv.symm_apply_apply, Measure.map_id]
        rwa [hc0, hc1] at hm
      rw [← hq_eq, hcost q₀]
      exact mul_le_mul_right (iInf₂_le q₀ hq₀) _
  rw [perturbedWassersteinPlus, E.coe_mapW2, E.coe_mapW2, hed,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal E.hr.le, perturbedWassersteinPlus]

/-- Homothetic scaling of `RoughCurv` (`0 ≤ K`, `0 ≤ h`): `RoughCurv M₁ h K` implies
`RoughCurv M₂ (r * h) (K / r ^ 2)`. -/
theorem roughCurv (E : HomotheticMMSEquiv M₁ M₂ r c) {h K : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hCurv : RoughCurv M₁ h K) :
    RoughCurv M₂ (r * h) (K / r ^ 2) := by
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  let μ₀ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₀
  let μ₁ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₁
  have hcomp_id : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
  have hν₀_eq : E.mapW2 μ₀ = ν₀ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₀ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hν₁_eq : E.mapW2 μ₁ = ν₁ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₁ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hent_w2 (μ : TauCeti.WassersteinSpace 2 X) :
      TauCeti.boltzmannEntropy M₂.reference ((E.mapW2 μ : ProbabilityMeasure Y) : Measure Y) =
        TauCeti.boltzmannEntropy M₁.reference ((μ : ProbabilityMeasure X) : Measure X) -
          ((Real.log c : ℝ) : EReal) := by
    rw [E.coe_mapW2, ← E.coe_mapProb]
    exact E.boltzmannEntropy_map (μ : ProbabilityMeasure X)
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₀_eq]; exact hac₀
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₁_eq]; exact hac₁
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₀_eq]; exact hb₀
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₁_eq]; exact hb₁
  have hE_μ₀ : TauCeti.boltzmannEntropy M₁.reference
      ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
    intro htop; apply hE₀; rw [← hν₀_eq, hent_w2, htop, EReal.top_sub_coe]
  have hE_μ₁ : TauCeti.boltzmannEntropy M₁.reference
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
    intro htop; apply hE₁; rw [← hν₁_eq, hent_w2, htop, EReal.top_sub_coe]
  obtain ⟨η, hac_t, hb_t, hrough, hB⟩ := hCurv hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁ hE_μ₀ hE_μ₁ t ht
  have hrough' : IsRoughIntermediate (r * h) ν₀ ν₁ t (E.mapW2 η) := by
    rw [← hν₀_eq, ← hν₁_eq]
    refine ⟨?_, ?_⟩
    · rw [E.dist_mapW2, E.dist_mapW2]
      linarith [mul_le_mul_of_nonneg_left hrough.1 E.hr.le]
    · rw [E.dist_mapW2, E.dist_mapW2]
      linarith [mul_le_mul_of_nonneg_left hrough.2 E.hr.le]
  refine ⟨E.mapW2 η, by rw [E.coe_mapW2, E.absCont_map_iff]; exact hac_t,
    by rw [E.coe_mapW2, E.support_map, E.isBounded_image_iff]; exact hb_t, hrough', ?_⟩
  have hKr_nn : 0 ≤ K / r ^ 2 := div_nonneg hK (sq_nonneg r)
  have hdW : perturbedWassersteinSigned (K / r ^ 2) (r * h)
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) ((ν₁ : ProbabilityMeasure Y) : Measure Y) =
      r * perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure X) : Measure X) ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [perturbedWassersteinSigned, ite_eq_left hKr_nn, perturbedWassersteinSigned,
      ite_eq_left hK, ← hν₀_eq, ← hν₁_eq]
    exact E.perturbedWassersteinPlus_map hh μ₀ μ₁
  have hquad : (K / r ^ 2) / 2 * t * (1 - t) *
      (perturbedWassersteinSigned (K / r ^ 2) (r * h)
        ((ν₀ : ProbabilityMeasure Y) : Measure Y)
        ((ν₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 =
      K / 2 * t * (1 - t) *
        (perturbedWassersteinSigned K h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 := by
    rw [hdW]; field_simp [E.hr.ne']
  rw [hquad, hent_w2 η, ← hν₀_eq, ← hν₁_eq, hent_w2 μ₀, hent_w2 μ₁]
  set A₀ := TauCeti.boltzmannEntropy M₁.reference ((μ₀ : ProbabilityMeasure X) : Measure X)
  set A₁ := TauCeti.boltzmannEntropy M₁.reference ((μ₁ : ProbabilityMeasure X) : Measure X)
  set Q := K / 2 * t * (1 - t) *
    (perturbedWassersteinSigned K h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2
  set L := Real.log c
  have hsub_le : TauCeti.boltzmannEntropy M₁.reference
      ((η : ProbabilityMeasure X) : Measure X) - (L : EReal) ≤
      (((1 - t : ℝ) : EReal) * A₀ + (t : EReal) * A₁ - (Q : EReal)) + ((-L : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← sub_eq_add_neg]
    exact EReal.sub_le_sub hB le_rfl
  refine hsub_le.trans_eq ?_
  have hL_split : ((-L : ℝ) : EReal) =
      ((1 - t : ℝ) : EReal) * ((-L : ℝ) : EReal) +
        (t : EReal) * ((-L : ℝ) : EReal) - ((0 : ℝ) : EReal) := by
    norm_cast; ring
  rw [hL_split, EReal.coe_mul_add_coe_mul_sub_add_sub_comm A₀ A₁ ((-L : ℝ) : EReal)
    ((-L : ℝ) : EReal) (sub_nonneg.mpr ht.2) ht.1 Q 0, add_zero, EReal.coe_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg]

end HomotheticMMSEquiv

end NormalizedSphereAndScaling

/-! ### 2. Sharp $\varepsilon = 0$ Midsphere Curvature & Vertex Thresholds (`L1250–1264`) -/

section MidsphereSharpAndThresholds

/-- Normalized spherical Voronoi discretization `(V', d_S, m_V)` on
`SphereProbMMS 2 C.c C.r_mid C.r_mid_pos` (`L1246–1247`). -/
def canonicalProbVoronoiDiscretization {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    VoronoiDiscretization (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos) where
  k := Fintype.card C.P_can.Vertex
  hk := card_can_vertex_pos C
  pts := canonicalProjectedVertexNet C
  radius := maxVoronoiRadius C
  radius_nonneg := maxVoronoiRadius_nonneg C
  dist_le_radius := dist_le_maxVoronoiRadius C

/-- Normalized projected $1$-skeleton metric-measure space `(V', d_S, m_V)` (`m_V(V') = 1`). -/
def canonicalProbSkeletonSphereSpace {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    TauCeti.MetricMeasureSpace (canonicalProbVoronoiDiscretization C).NetCarrier :=
  (canonicalProbVoronoiDiscretization C).discreteMMS

instance instBoundedSpaceCanonicalProbNetCarrier {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) :
    BoundedSpace (canonicalProbVoronoiDiscretization C).NetCarrier where
  bounded_univ :=
    (Set.toFinite (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier)).isBounded

/-- **Proposition `prop_pos_roughBS_3polyhedra_sharp` (`prop:pos-roughBS-3polyhedra` Parts 1–3,
`AlexandrovSpectralPolytopes-2026.tex` L1250–1256)**:
for every convex $3$-polytope `P : ConvexPolytope 3` with canonical midsphere witness
`(C : CanonicalMidsphere3 P)` (`r_max := maxVoronoiRadius C`):
1. $\mathbb{D}((V', d_S, m_V), (S^2(c, r_{\mathrm{mid}}), d_S, m)) \le r_{\max}$;
2. at the sharp $\varepsilon = 0$ weak scale $h_0 = 4 r_{\max}$ and every $h \ge 4 r_{\max}$,
   both `(V', d_S, m_h)` and `(V', d_S, m_V)` satisfy weak
   $h\text{-}\mathsf{CD}(1 / r_{\mathrm{mid}}^2, 2)$
   and $h\text{-}\mathrm{Curv} \ge 1 / r_{\mathrm{mid}}^2$;
3. at the sharp $\varepsilon = 0$ strong scale $h_s = \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}$ and
   every $\sqrt{2\pi r_{\mathrm{mid}}(4 r_{\max} + \varepsilon)}$ ($\varepsilon \ge 0$), both
   spaces satisfy strong $h\text{-}\mathsf{CD}^s(1 / r_{\mathrm{mid}}^2, 2)$. -/
theorem prop_pos_roughBS_3polyhedra_sharp (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) :
    let K := 1 / C.r_mid ^ 2
    let r_max := maxVoronoiRadius C
    let h₀ := 4 * r_max
    let h_s := Real.sqrt (8 * Real.pi * C.r_mid * r_max)
    TauCeti.sturmEDist 2
      (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference
      (canonicalProbVoronoiDiscretization C).discreteMeasure ≤ ENNReal.ofReal r_max ∧
    (∀ h : ℝ, h₀ ≤ h →
      RoughCD (canonicalSkeletonSphereSpace C) h K 2 ∧
      RoughCurv (canonicalSkeletonSphereSpace C) h K ∧
      RoughCD (canonicalProbSkeletonSphereSpace C) h K 2 ∧
      RoughCurv (canonicalProbSkeletonSphereSpace C) h K) ∧
    RoughCDs (canonicalSkeletonSphereSpace C) h_s K 2 ∧
    RoughCDs (canonicalProbSkeletonSphereSpace C) h_s K 2 ∧
    (∀ ε : ℝ, 0 ≤ ε →
      let h_ε := Real.sqrt (2 * Real.pi * C.r_mid * (4 * r_max + ε))
      RoughCDs (canonicalSkeletonSphereSpace C) h_ε K 2 ∧
      RoughCDs (canonicalProbSkeletonSphereSpace C) h_ε K 2) := by
  dsimp only
  set K := 1 / C.r_mid ^ 2
  set r_max := maxVoronoiRadius C
  have hK_pos : 0 < K := canonicalMidsphere_curv_pos C
  have hrmax_pos : 0 < r_max := maxVoronoiRadius_pos C
  have hCD_sph : (SphereMMS 2 C.c C.r_mid C.r_mid_pos).CurvatureDimension K 2 := by
    have h := sphere_curvatureDimension (by decide : 1 ≤ 2) C.c C.r_mid_pos
    norm_num at h; simpa [K, one_div] using h
  have hCDinf_sph : (SphereMMS 2 C.c C.r_mid C.r_mid_pos).CurvatureDimensionInfinity K := by
    have h := sphere_curvatureDimensionInfinity (by decide : 1 ≤ 2) C.c C.r_mid_pos
    norm_num at h; simpa [K, one_div] using h
  have hCD_prob : (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).CurvatureDimension K 2 := by
    have h := (sphereToProbEquiv 2 C.c C.r_mid_pos).curvatureDimension (by norm_num) hCD_sph
    simpa [one_pow, div_one] using h
  have hCDinf_prob : (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).CurvatureDimensionInfinity K := by
    have h := (sphereToProbEquiv 2 C.c C.r_mid_pos).curvatureDimensionInfinity hCDinf_sph
    simpa [one_pow, div_one] using h
  -- 1. Normalized Sturm `𝔻`-distance bound `≤ r_max`:
  have hsturm : TauCeti.sturmEDist 2
      (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference
      (canonicalProbVoronoiDiscretization C).discreteMeasure ≤ ENNReal.ofReal r_max :=
    sturmEDist_voronoiDiscretization_le (canonicalProbVoronoiDiscretization C)
  -- 2. Weak `RoughCD` and `RoughCurv` for every `h ≥ 4 * r_max`:
  have hweak_all : ∀ h : ℝ, 4 * r_max ≤ h →
      RoughCD (canonicalSkeletonSphereSpace C) h K 2 ∧
      RoughCurv (canonicalSkeletonSphereSpace C) h K ∧
      RoughCD (canonicalProbSkeletonSphereSpace C) h K 2 ∧
      RoughCurv (canonicalProbSkeletonSphereSpace C) h K := by
    intro h hh
    have hh_nn : 0 ≤ h := by linarith [hrmax_pos]
    have hrad_le : (canonicalVoronoiDiscretization C).radius ≤ h / 4 := by
      rw [canonicalVoronoiDiscretization_radius]; linarith
    have hrad_prob_le : (canonicalProbVoronoiDiscretization C).radius ≤ h / 4 := by
      change r_max ≤ h / 4; linarith
    have hw1 : RoughCD (canonicalSkeletonSphereSpace C) h K 2 :=
      roughCD_of_voronoiDiscretization (by norm_num) hCD_sph (canonicalVoronoiDiscretization C)
        (by rw [canonicalVoronoiDiscretization_radius]; exact hh)
    have hc1 : RoughCurv (canonicalSkeletonSphereSpace C) h K :=
      thm_BS_Stability (SphereMMS 2 C.c C.r_mid C.r_mid_pos) hh_nn hCDinf_sph
        (canonicalVoronoiDiscretization C) hrad_le
    have hw2 : RoughCD (canonicalProbSkeletonSphereSpace C) h K 2 :=
      roughCD_of_voronoiDiscretization (by norm_num) hCD_prob
        (canonicalProbVoronoiDiscretization C) hh
    have hc2 : RoughCurv (canonicalProbSkeletonSphereSpace C) h K :=
      thm_BS_Stability (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos) hh_nn hCDinf_prob
        (canonicalProbVoronoiDiscretization C) hrad_prob_le
    exact ⟨hw1, hc1, hw2, hc2⟩
  -- 3. Strong `RoughCDs` for all `ε ≥ 0` (and sharp `ε = 0` at `h_s`):
  have hdiam_prob : Metric.diam
      (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤ Real.pi * C.r_mid :=
    canonicalSkeleton_diam_univ_le C
  have hstrong_eps : ∀ ε : ℝ, 0 ≤ ε →
      let h_ε := Real.sqrt (2 * Real.pi * C.r_mid * (4 * r_max + ε))
      RoughCDs (canonicalSkeletonSphereSpace C) h_ε K 2 ∧
      RoughCDs (canonicalProbSkeletonSphereSpace C) h_ε K 2 := by
    intro ε hε
    dsimp only
    obtain ⟨hw1, _, hw2, _⟩ := hweak_all (4 * r_max + ε) (by linarith)
    have hh0_nn : 0 ≤ 4 * r_max + ε := by linarith [hrmax_pos]
    have hs1 := roughCDs_of_roughCD_of_diam_le
      (mul_nonneg Real.pi_pos.le C.r_mid_pos.le) hh0_nn hK_pos.le (by norm_num)
      (canonicalSkeleton_diam_univ_le C) hw1
    have hs2 := roughCDs_of_roughCD_of_diam_le
      (mul_nonneg Real.pi_pos.le C.r_mid_pos.le) hh0_nn hK_pos.le (by norm_num)
      hdiam_prob hw2
    have hmul : 2 * (Real.pi * C.r_mid) * (4 * r_max + ε) =
        2 * Real.pi * C.r_mid * (4 * r_max + ε) := by ring
    exact ⟨hmul ▸ hs1, hmul ▸ hs2⟩
  obtain ⟨hs0_1, hs0_2⟩ := hstrong_eps 0 le_rfl
  have h8 : 2 * Real.pi * C.r_mid * (4 * r_max + 0) = 8 * Real.pi * C.r_mid * r_max := by ring
  exact ⟨hsturm, hweak_all, h8 ▸ hs0_1, h8 ▸ hs0_2, hstrong_eps⟩

/-- **Theorem `thm_midsphere3_card_thresholds` (`prop:pos-roughBS-3polyhedra` Part 4,
`AlexandrovSpectralPolytopes-2026.tex` L1257–1264)**:
spherical-cap vertex-count lower bounds at the weak ($h_0 < \pi r_{\mathrm{mid}} \implies
r_{\max} < \frac{\pi}{4} r_{\mathrm{mid}} \wedge 7 \le N_V$) and strong
($h_s < \pi r_{\mathrm{mid}} \implies r_{\max} < \frac{\pi}{8} r_{\mathrm{mid}} \wedge 27 \le N_V$)
non-vacuity thresholds, together with concrete certification on `canonicalIcosahedronI1_midsphere`
($N_V = 42 \ge 27$). -/
theorem thm_midsphere3_card_thresholds :
    (∀ (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P),
      (4 * maxVoronoiRadius C < Real.pi * C.r_mid →
        maxVoronoiRadius C < (Real.pi / 4) * C.r_mid ∧ 7 ≤ Fintype.card P.Vertex) ∧
      (Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) < Real.pi * C.r_mid →
        maxVoronoiRadius C < (Real.pi / 8) * C.r_mid ∧ 27 ≤ Fintype.card P.Vertex)) ∧
    Fintype.card canonicalIcosahedronI1.Vertex = 42 ∧
    4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere <
      Real.pi * canonicalIcosahedronI1_midsphere.r_mid ∧
    Real.sqrt (8 * Real.pi * canonicalIcosahedronI1_midsphere.r_mid *
        maxVoronoiRadius canonicalIcosahedronI1_midsphere) <
      Real.pi * canonicalIcosahedronI1_midsphere.r_mid := by
  -- General spherical-cap covering inequality: if `maxVoronoiRadius C < α * C.r_mid` with
  -- `0 < α ≤ π`, then `1 ≤ |V(P)| * sin(α / 2) ^ 2`:
  have hcap_cover : ∀ (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) {α : ℝ},
      0 < α → α ≤ Real.pi → maxVoronoiRadius C < α * C.r_mid →
      1 ≤ (Fintype.card P.Vertex : ℝ) * Real.sin (α / 2) ^ 2 := by
    intro P C α hα0 hα_pi hrmax
    let D := canonicalVoronoiDiscretization C
    let H := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
    have hcard_eq : Fintype.card P.Vertex = D.k := by
      change Fintype.card P.Vertex = Fintype.card C.P_can.Vertex
      exact Fintype.card_congr C.iso.symm.toEquiv
    let U_cell : Fin D.k → Set (RoundSphere 2 0 1) := fun i ↦ H ⁻¹' (D.cell i)
    have hdisj : Pairwise (Disjoint on U_cell) :=
      fun i j hij ↦ (D.pairwise_disjoint_cell hij).preimage H
    have hmeas : ∀ i : Fin D.k, MeasurableSet (U_cell i) :=
      fun i ↦ (D.measurableSet_cell i).preimage H.continuous.measurable
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), U_cell i) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (D.iUnion_cell.symm ▸ Set.mem_univ (H u))
      exact ⟨i, hi⟩
    have hsub_ball : ∀ i : Fin D.k, U_cell i ⊆ Metric.ball (H.symm (D.pts i)) α := by
      intro i u hu
      have hdist_le : dist (D.pts i) (H u) ≤ maxVoronoiRadius C := D.dist_le_radius i (H u) hu
      have hdist_lt : dist (D.pts i) (H u) < C.r_mid * α := by
        linarith [hdist_le, hrmax, mul_comm α C.r_mid]
      have hscale : dist (D.pts i) (H u) = C.r_mid * dist (H.symm (D.pts i)) u := by
        conv_lhs => rw [← H.apply_symm_apply (D.pts i)]
        exact RoundSphere.dist_scaleEquiv C.r_mid_pos (H.symm (D.pts i)) u
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_mul_lt_mul_left (hscale ▸ hdist_lt) C.r_mid_pos.le
    have : IsProbabilityMeasure (unitSphereProbMeasure 3) :=
      isProbabilityMeasure_unitSphereProbMeasure (by decide)
    have h1 : (1 : ℝ≥0∞) ≤ ∑ i : Fin D.k, ENNReal.ofReal (Real.sin (α / 2) ^ 2) := by
      calc (1 : ℝ≥0∞) = unitSphereProbMeasure 3 Set.univ := measure_univ.symm
        _ = unitSphereProbMeasure 3 (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), U_cell i) := by
            rw [hunion]
        _ = ∑ i : Fin D.k, unitSphereProbMeasure 3 (U_cell i) :=
            measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)
        _ ≤ ∑ i : Fin D.k, unitSphereProbMeasure 3 (Metric.ball (H.symm (D.pts i)) α) :=
            Finset.sum_le_sum fun i _ ↦ measure_mono (hsub_ball i)
        _ = ∑ _i : Fin D.k, ENNReal.ofReal (Real.sin (α / 2) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦
              (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq (H.symm (D.pts i))).2 hα0 hα_pi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hcard_eq, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp h1
  -- Pure algebraic trig bounds `sin(π / 8)^2 < 1 / 6` and `sin(π / 16)^2 < 1 / 26`:
  have hsin_pi8_sq : Real.sin (Real.pi / 8) ^ 2 < 1 / 6 := by
    have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hdbl := Real.cos_two_mul (Real.pi / 8)
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, hcos_pi4] at hdbl
    have hsin_eq : Real.sin (Real.pi / 8) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by linarith
    have hgt : (4 : ℝ) / 3 < Real.sqrt 2 := by
      refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsin_eq]; linarith
  have hsin_pi16_sq : Real.sin (Real.pi / 16) ^ 2 < 1 / 26 := by
    have hcos_pi8_pos : 0 < Real.cos (Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hdbl8 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hdbl8
    have hcos_pi8_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by linarith
    have hdbl16 := Real.cos_two_mul (Real.pi / 16)
    have hpyth16 := Real.sin_sq_add_cos_sq (Real.pi / 16)
    rw [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] at hdbl16
    have hsin16_eq : Real.sin (Real.pi / 16) ^ 2 = (1 - Real.cos (Real.pi / 8)) / 2 := by linarith
    have h238 : (238 : ℝ) / 169 < Real.sqrt 2 := by
      refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hcos8_gt : (12 : ℝ) / 13 < Real.cos (Real.pi / 8) := by
      refine (sq_lt_sq₀ (by norm_num) hcos_pi8_pos.le).mp ?_
      rw [hcos_pi8_sq]; linarith
    rw [hsin16_eq]; linarith
  refine ⟨fun P C ↦ ⟨?_, ?_⟩, ?_⟩
  · intro h4
    have hlt4 := midsphere_weak_threshold_lt h4
    have hcov := hcap_cover P C (by positivity) (by linarith [Real.pi_pos]) hlt4
    rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring] at hcov
    have hgt6 : (6 : ℝ) < (Fintype.card P.Vertex : ℝ) := by
      nlinarith [hcov, hsin_pi8_sq, (Nat.cast_nonneg (Fintype.card P.Vertex) :
        (0 : ℝ) ≤ Fintype.card P.Vertex)]
    have h6_nat : 6 < Fintype.card P.Vertex := by exact_mod_cast hgt6
    exact ⟨hlt4, by omega⟩
  · intro h8
    have hlt8 := midsphere_strong_threshold_lt C.r_mid_pos (maxVoronoiRadius_nonneg C) h8
    have hcov := hcap_cover P C (by positivity) (by linarith [Real.pi_pos]) hlt8
    rw [show (Real.pi / 8) / 2 = Real.pi / 16 by ring] at hcov
    have hgt26 : (26 : ℝ) < (Fintype.card P.Vertex : ℝ) := by
      nlinarith [hcov, hsin_pi16_sq, (Nat.cast_nonneg (Fintype.card P.Vertex) :
        (0 : ℝ) ≤ Fintype.card P.Vertex)]
    have h26_nat : 26 < Fintype.card P.Vertex := by exact_mod_cast hgt26
    exact ⟨hlt8, by omega⟩
  · have hI1 := prop_canonical_I1_witness
    have hcard42 : Fintype.card canonicalIcosahedronI1.Vertex = 42 := hI1.1
    have hr1 : canonicalIcosahedronI1_midsphere.r_mid = 1 := hI1.2.2.2.2.2.2.2.1
    have hlt_pi8 :
        maxVoronoiRadius canonicalIcosahedronI1_midsphere /
          canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 8 :=
      hI1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hr1, div_one] at hlt_pi8
    have hweak_I1 : 4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere <
        Real.pi * canonicalIcosahedronI1_midsphere.r_mid := by
      rw [hr1, mul_one]; linarith [Real.pi_pos]
    have hstrong_I1 : Real.sqrt (8 * Real.pi * canonicalIcosahedronI1_midsphere.r_mid *
          maxVoronoiRadius canonicalIcosahedronI1_midsphere) <
        Real.pi * canonicalIcosahedronI1_midsphere.r_mid := by
      rw [hr1, mul_one, mul_one]
      have hsq_lt : 8 * Real.pi * maxVoronoiRadius canonicalIcosahedronI1_midsphere <
          Real.pi ^ 2 := by nlinarith [Real.pi_pos, hlt_pi8]
      exact (Real.sqrt_lt' Real.pi_pos).mpr hsq_lt
    exact ⟨hcard42, hweak_I1, hstrong_I1⟩

end MidsphereSharpAndThresholds

/-! ### 3. Equatorial Cycle Discretizations & Fixed-$(K, N, D)$ Separation (`L1265–1300`) -/

section EquatorialCycleDefinitions

/-- Linear isometric inclusion `ℝ² ↪ ℝ³` into the equatorial plane `x₂ = 0`. -/
def euc2ToEuc3Vec (u : Euc 2) : Euc 3 :=
  u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ)

private theorem inner_euc2ToEuc3Vec (u v : Euc 2) :
    ⟪euc2ToEuc3Vec u, euc2ToEuc3Vec v⟫ = ⟪u, v⟫ := by
  have heuc2 (w : Euc 2) : w = w 0 • circleE0 + w 1 • circleE1 := by
    ext i; fin_cases i <;> simp [circleE0, circleE1]
  conv_rhs => rw [heuc2 u, heuc2 v]
  simp only [euc2ToEuc3Vec, circleE0, circleE1, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, EuclideanSpace.inner_single_right]
  simp

private theorem norm_euc2ToEuc3Vec (u : Euc 2) : ‖euc2ToEuc3Vec u‖ = ‖u‖ := by
  have hsq : ‖euc2ToEuc3Vec u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_euc2ToEuc3Vec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem euc2ToEuc3Vec_smul (a : ℝ) (u : Euc 2) :
    euc2ToEuc3Vec (a • u) = a • euc2ToEuc3Vec u := by
  simp [euc2ToEuc3Vec, smul_add, mul_smul]

/-- Isometric geodesic inclusion `RoundSphere 1 0 r_mid → RoundSphere 2 c r_mid` onto the
equatorial great circle $S^1(c, r_{\mathrm{mid}}) \subset S^2(c, r_{\mathrm{mid}})$. -/
def equatorialCircleEmbed (c : Euc 3) {r_mid : ℝ} (_hr : 0 < r_mid)
    (u : RoundSphere 1 0 r_mid) : RoundSphere 2 c r_mid :=
  RoundSphere.ofSphere ⟨c + euc2ToEuc3Vec u.val, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_euc2ToEuc3Vec]
    simpa [sub_zero] using u.norm_val_sub_center⟩

theorem dist_equatorialCircleEmbed (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid)
    (u v : RoundSphere 1 0 r_mid) :
    dist (equatorialCircleEmbed c hr u) (equatorialCircleEmbed c hr v) = dist u v := by
  rw [RoundSphere.dist_eq_mul_arccos hr, RoundSphere.dist_eq_mul_arccos hr]
  congr 2
  have hu : (equatorialCircleEmbed c hr u).val - c = euc2ToEuc3Vec (u.val - 0) := by
    simp [equatorialCircleEmbed, RoundSphere.val]
  have hv : (equatorialCircleEmbed c hr v).val - c = euc2ToEuc3Vec (v.val - 0) := by
    simp [equatorialCircleEmbed, RoundSphere.val]
  rw [hu, hv, ← euc2ToEuc3Vec_smul, ← euc2ToEuc3Vec_smul, inner_euc2ToEuc3Vec]

theorem isometry_equatorialCircleEmbed (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    Isometry (equatorialCircleEmbed c hr) :=
  Isometry.of_dist_eq (dist_equatorialCircleEmbed c hr)

/-- Effective positive index `max q 1` so `equatorialCycle q` is well-defined for every `q : ℕ`
and agrees with $E_{2q}$ whenever $q \ge 1$. -/
abbrev eqCycleHalfCard (q : ℕ) : ℕ := max q 1

theorem eqCycleHalfCard_pos (q : ℕ) : 0 < eqCycleHalfCard q :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)

theorem eqCycleHalfCard_of_one_le {q : ℕ} (hq : 1 ≤ q) : eqCycleHalfCard q = q :=
  max_eq_left hq

/-- Equally spaced $2q$-point net `j ↦ circleParam (j * π / q)` on `RoundSphere 1 0 1`. -/
def unitCircleNet (q : ℕ) : Fin (2 * eqCycleHalfCard q) ↪ RoundSphere 1 0 1 where
  toFun j := circleParam ((j.1 : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ))
  inj' i j hij := by
    have hq_pos : (0 : ℝ) < (eqCycleHalfCard q : ℝ) := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
    have hmem (k : Fin (2 * eqCycleHalfCard q)) :
        (k.1 : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_iff₀ hq_pos]
      have hk : (k.1 : ℝ) < 2 * (eqCycleHalfCard q : ℝ) := by exact_mod_cast k.2
      nlinarith [Real.pi_pos]
    have heq := injOn_circleParam_Ico 0 (hmem i) (hmem j) hij
    have hmul : (i.1 : ℝ) * Real.pi = (j.1 : ℝ) * Real.pi :=
      (div_left_inj₀ hq_pos.ne').mp heq
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' hmul
    exact Fin.ext (by exact_mod_cast hnat)

@[simp]
theorem unitCircleNet_apply (q : ℕ) (j : Fin (2 * eqCycleHalfCard q)) :
    unitCircleNet q j = circleParam ((j.1 : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)) :=
  rfl

/-- Equally spaced $2q$-point net on `RoundSphere 1 0 r_mid`. -/
def scaledCircleNet (q : ℕ) {r_mid : ℝ} (hr : 0 < r_mid) :
    Fin (2 * eqCycleHalfCard q) ↪ RoundSphere 1 0 r_mid where
  toFun j := RoundSphere.scaleEquiv 1 0 hr (unitCircleNet q j)
  inj' _ _ h := (unitCircleNet q).injective ((RoundSphere.scaleEquiv 1 0 hr).injective h)

@[simp]
theorem scaledCircleNet_apply (q : ℕ) {r_mid : ℝ} (hr : 0 < r_mid)
    (j : Fin (2 * eqCycleHalfCard q)) :
    scaledCircleNet q hr j = RoundSphere.scaleEquiv 1 0 hr (unitCircleNet q j) :=
  rfl

/-- Equally spaced $2q$-point equatorial net $E_{2q} \subset S^1(c, r_{\mathrm{mid}}) \subset
S^2(c, r_{\mathrm{mid}})$ (`L1267`). -/
def equatorialNet (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    Fin (2 * eqCycleHalfCard q) ↪ RoundSphere 2 c r_mid where
  toFun j := equatorialCircleEmbed c hr (scaledCircleNet q hr j)
  inj' _ _ h :=
    (scaledCircleNet q hr).injective ((isometry_equatorialCircleEmbed c hr).injective h)

@[simp]
theorem equatorialNet_apply (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid)
    (j : Fin (2 * eqCycleHalfCard q)) :
    equatorialNet q c hr j = equatorialCircleEmbed c hr (scaledCircleNet q hr j) :=
  rfl

/-- Carrier subtype $E_{2q} \subset \mathrm{RoundSphere}\;2\;c\;r_{\mathrm{mid}}$ of
`equatorialCycle`. -/
abbrev EquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) : Type :=
  ↥(Set.range (equatorialNet q c hr))

instance instCompleteSpaceEquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) : CompleteSpace (EquatorialCycleCarrier q c r_mid hr) :=
  (Set.finite_range (equatorialNet q c hr)).isClosed.isComplete.completeSpace_coe

instance instFintypeEquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    Fintype (EquatorialCycleCarrier q c r_mid hr) :=
  Fintype.ofFinite _

instance instDiscreteTopologyEquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) : DiscreteTopology (EquatorialCycleCarrier q c r_mid hr) :=
  Finite.instDiscreteTopology

instance instDiscreteMeasurableSpaceEquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) : DiscreteMeasurableSpace (EquatorialCycleCarrier q c r_mid hr) :=
  inferInstance

instance instBoundedSpaceEquatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) : BoundedSpace (EquatorialCycleCarrier q c r_mid hr) where
  bounded_univ :=
    (Set.toFinite (Set.univ : Set (EquatorialCycleCarrier q c r_mid hr))).isBounded

/-- Canonical index bijection `Fin (2 * max q 1) ≃ EquatorialCycleCarrier q c r_mid hr`. -/
def equatorialCycleEquiv (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    Fin (2 * eqCycleHalfCard q) ≃ EquatorialCycleCarrier q c r_mid hr :=
  Equiv.ofInjective (equatorialNet q c hr) (equatorialNet q c hr).injective

@[simp]
theorem coe_equatorialCycleEquiv (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid)
    (j : Fin (2 * eqCycleHalfCard q)) :
    (equatorialCycleEquiv q c hr j : RoundSphere 2 c r_mid) = equatorialNet q c hr j :=
  rfl

theorem dist_equatorialCycleEquiv (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid)
    (i j : Fin (2 * eqCycleHalfCard q)) :
    dist (equatorialCycleEquiv q c hr i) (equatorialCycleEquiv q c hr j) =
      r_mid * dist (unitCircleNet q i) (unitCircleNet q j) := by
  change dist (equatorialNet q c hr i) (equatorialNet q c hr j) = _
  rw [equatorialNet_apply, equatorialNet_apply, dist_equatorialCircleEmbed,
    scaledCircleNet_apply, scaledCircleNet_apply, RoundSphere.dist_scaleEquiv hr]

/-- Uniform probability measure $m_{\mathrm{unif}} = \frac{1}{2q} \sum_{x \in E_{2q}} \delta_x$ on
`EquatorialCycleCarrier q c r_mid hr` (`\rho_{\mathrm{vol}} = 1`). -/
def equatorialCycleMeasure (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    Measure (EquatorialCycleCarrier q c r_mid hr) :=
  ∑ x : EquatorialCycleCarrier q c r_mid hr,
    ENNReal.ofReal (1 / (2 * (eqCycleHalfCard q : ℝ))) • Measure.dirac x

theorem card_equatorialCycleCarrier (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    Fintype.card (EquatorialCycleCarrier q c r_mid hr) = 2 * eqCycleHalfCard q :=
  (Fintype.card_congr (equatorialCycleEquiv q c hr)).symm.trans (Fintype.card_fin _)

theorem equatorialCycleMeasure_singleton (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid)
    (x : EquatorialCycleCarrier q c r_mid hr) :
    equatorialCycleMeasure q c r_mid hr {x} =
      ENNReal.ofReal (1 / (2 * (eqCycleHalfCard q : ℝ))) := by
  rw [equatorialCycleMeasure, VoronoiDiscretization.measure_finset_sum_apply,
    Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro h; exact (h (Finset.mem_univ x)).elim

theorem equatorialCycleMeasure_singleton_pos (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid)
    (x : EquatorialCycleCarrier q c r_mid hr) :
    0 < equatorialCycleMeasure q c r_mid hr {x} := by
  rw [equatorialCycleMeasure_singleton]
  have hq : (0 : ℝ) < eqCycleHalfCard q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
  exact ENNReal.ofReal_pos.mpr (by positivity)

instance instIsProbabilityMeasureEquatorialCycleMeasure (q : ℕ) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) : IsProbabilityMeasure (equatorialCycleMeasure q c r_mid hr) := by
  have hq : (0 : ℝ) < eqCycleHalfCard q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
  refine ⟨?_⟩
  rw [equatorialCycleMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, card_equatorialCycleCarrier,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul,
    Nat.cast_ofNat, mul_one_div_cancel (by positivity), ENNReal.ofReal_one]

/-- **Equatorial Cycle Metric-Measure Space `equatorialCycle`** (`E_{2q} ⊂ S^1(c, r_mid) ⊂
S^2(c, r_mid)`, `AlexandrovSpectralPolytopes-2026.tex` L1266–1268):
$2q$ equally spaced equatorial points equipped with the restricted intrinsic spherical metric $d_S$
and uniform probability measure $m_{\mathrm{unif}}$ ($\rho_{\mathrm{vol}} = 1$,
$\operatorname{diam}(E_{2q}, d_S) = \pi r_{\mathrm{mid}}$). -/
def equatorialCycle (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    TauCeti.MetricMeasureSpace (EquatorialCycleCarrier q c r_mid hr) :=
  TauCeti.MetricMeasureSpace.ofFinite (equatorialCycleMeasure q c r_mid hr)

@[simp]
theorem equatorialCycle_reference (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    (equatorialCycle q c r_mid hr).reference = equatorialCycleMeasure q c r_mid hr :=
  TauCeti.MetricMeasureSpace.reference_ofFinite _

theorem support_equatorialCycle_eq_univ (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    (equatorialCycle q c r_mid hr).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, equatorialCycle_reference]
  ext x
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have hxU : ({x} : Set (EquatorialCycleCarrier q c r_mid hr)) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  exact (equatorialCycleMeasure_singleton_pos q c r_mid hr x).trans_le (measure_mono hxU)

theorem diam_support_equatorialCycle (q : ℕ) (c : Euc 3) (r_mid : ℝ) (hr : 0 < r_mid) :
    Metric.diam (equatorialCycle q c r_mid hr).support = Real.pi * r_mid := by
  rw [support_equatorialCycle_eq_univ]
  have h2q : 0 < 2 * eqCycleHalfCard q := Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  have hq_lt : eqCycleHalfCard q < 2 * eqCycleHalfCard q := by
    have := eqCycleHalfCard_pos q; omega
  let x₀ := equatorialCycleEquiv q c hr ⟨0, h2q⟩
  let x_q := equatorialCycleEquiv q c hr ⟨eqCycleHalfCard q, hq_lt⟩
  have hdist_pair : dist x₀ x_q = Real.pi * r_mid := by
    rw [dist_equatorialCycleEquiv, unitCircleNet_apply, unitCircleNet_apply]
    have hq_pos : (0 : ℝ) < eqCycleHalfCard q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_div_cancel_left₀ Real.pi hq_pos.ne']
    rw [dist_circleParam_eq_abs (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]),
      zero_sub, abs_neg, abs_of_pos Real.pi_pos, mul_comm]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg Real.pi_pos.le hr.le) fun x _ y _ ↦ ?_
    change dist (x : RoundSphere 2 c r_mid) (y : RoundSphere 2 c r_mid) ≤ Real.pi * r_mid
    simpa [mul_comm] using RoundSphere.dist_le_pi_mul_radius hr.le x.1 y.1
  · calc Real.pi * r_mid = dist x₀ x_q := hdist_pair.symm
      _ ≤ Metric.diam (Set.univ : Set (EquatorialCycleCarrier q c r_mid hr)) :=
          Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)

/-- Unit-radius origin-centered equatorial cycle $E_{2q}$ (`r_mid = 1, c = 0`). -/
abbrev UnitCircleCycle (q : ℕ) : Type := EquatorialCycleCarrier q 0 1 one_pos

/-- Bundled unit-radius equatorial cycle metric-measure space (`K = 1, D = π`). -/
abbrev unitEquatorialCycle (q : ℕ) : TauCeti.MetricMeasureSpace (UnitCircleCycle q) :=
  equatorialCycle q 0 1 one_pos

/-- Homothetic equivalence (`r = r_mid, c = 1`) from `unitEquatorialCycle q` to
`equatorialCycle q c r_mid hr`. -/
def equatorialScaleEquiv (q : ℕ) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    HomotheticMMSEquiv (unitEquatorialCycle q) (equatorialCycle q c r_mid hr) r_mid 1 where
  equiv := (equatorialCycleEquiv q 0 one_pos).symm.trans (equatorialCycleEquiv q c hr)
  hr := hr
  hc := one_pos
  dist_map x y := by
    obtain ⟨i, rfl⟩ := (equatorialCycleEquiv q 0 one_pos).surjective x
    obtain ⟨j, rfl⟩ := (equatorialCycleEquiv q 0 one_pos).surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, dist_equatorialCycleEquiv, one_mul]
  reference_eq := by
    rw [equatorialCycle_reference, unitEquatorialCycle, equatorialCycle_reference,
      ENNReal.ofReal_one, one_smul]
    set e := (equatorialCycleEquiv q 0 one_pos).symm.trans (equatorialCycleEquiv q c hr)
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hm : Measurable e := measurable_of_countable _
    rw [Measure.map_apply hm (measurableSet_singleton y)]
    have hpre : e ⁻¹' {y} = {e.symm y} := by ext z; simp [e.eq_symm_apply]
    rw [hpre, equatorialCycleMeasure_singleton, equatorialCycleMeasure_singleton]

/-- Voronoi discretization of the normalized 1-sphere `SphereProbMMS 1 0 r_mid hr` at the $2q$
equally spaced circle points (`radius = π r_mid / (2q)`). -/
def equatorialCircleVoronoi (q : ℕ) (hq : 1 ≤ q) (r_mid : ℝ) (hr : 0 < r_mid) :
    VoronoiDiscretization (SphereProbMMS 1 0 r_mid hr) where
  k := 2 * eqCycleHalfCard q
  hk := Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  pts := scaledCircleNet q hr
  radius := Real.pi * r_mid / (2 * (q : ℝ))
  radius_nonneg := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr ( Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    positivity
  dist_le_radius i x hx := by
    have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    -- Pull `x` back to `u : RoundSphere 1 0 1` and unwrap its angle `θ ∈ [0, 2π)`:
    let u : RoundSphere 1 0 1 := (RoundSphere.scaleEquiv 1 0 hr).symm x
    have hx_eq : x = RoundSphere.scaleEquiv 1 0 hr u :=
      ((RoundSphere.scaleEquiv 1 0 hr).apply_symm_apply x).symm
    let θ := circleUnwrap 0 u
    have hθ_mem : θ ∈ Ico 0 (0 + 2 * Real.pi) := circleUnwrap_mem_Ico 0 u
    have hu_eq : circleParam θ = u := circleParam_circleUnwrap 0 u
    -- Nearest integer `n := ⌊q * θ / π + 1/2⌋` in `[0, 2q]`:
    let m_int : ℤ := ⌊(q : ℝ) * θ / Real.pi + 1 / 2⌋
    have hm_nonneg : 0 ≤ m_int := Int.floor_nonneg.mpr (by
      have := hθ_mem.1; positivity)
    have hm_le_2q : m_int ≤ 2 * (q : ℤ) := by
      refine Int.floor_le_iff.mpr ?_
      have hdiv : (q : ℝ) * θ / Real.pi < 2 * (q : ℝ) := by
        rw [div_lt_iff₀ Real.pi_pos]; nlinarith [hθ_mem.2]
      push_cast; linarith
    have habs_m : |(q : ℝ) * θ / Real.pi - (m_int : ℝ)| ≤ 1 / 2 := by
      have h1 := Int.floor_le ((q : ℝ) * θ / Real.pi + 1 / 2)
      have h2 := Int.lt_floor_add_one ((q : ℝ) * θ / Real.pi + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have habs_θ : |θ - (m_int : ℝ) * Real.pi / (q : ℝ)| ≤ Real.pi / (2 * (q : ℝ)) := by
      have heq : θ - (m_int : ℝ) * Real.pi / (q : ℝ) =
          (Real.pi / (q : ℝ)) * ((q : ℝ) * θ / Real.pi - (m_int : ℝ)) := by
        field_simp [Real.pi_pos.ne', hq_pos.ne']
      rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hq_pos)]
      have hmul := mul_le_mul_of_nonneg_left habs_m (div_pos Real.pi_pos hq_pos).le
      linarith [show (Real.pi / (q : ℝ)) * (1 / 2) = Real.pi / (2 * (q : ℝ)) by ring]
    let n_mod : ℕ := m_int.toNat % (2 * eqCycleHalfCard q)
    let j : Fin (2 * eqCycleHalfCard q) :=
      ⟨n_mod, Nat.mod_lt _ (Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q))⟩
    have hparam_j : unitCircleNet q j = circleParam ((m_int : ℝ) * Real.pi / (q : ℝ)) := by
      change circleParam ((n_mod : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)) = _
      rw [hq_eq]
      have hm_nat : (m_int.toNat : ℤ) = m_int := Int.toNat_of_nonneg hm_nonneg
      have hm_le_nat : m_int.toNat ≤ 2 * q := by zify; rw [hm_nat]; exact hm_le_2q
      rcases hm_le_nat.eq_or_lt with h2q_eq | hlt
      · have hn0 : n_mod = 0 := by simp [n_mod, hq_eq, h2q_eq]
        have hm_real : (m_int : ℝ) = 2 * (q : ℝ) := by
          have : (m_int : ℝ) = (m_int.toNat : ℝ) := by exact_mod_cast hm_nat.symm
          rw [this, h2q_eq]; push_cast; ring
        have h2pi_eq : 2 * (q : ℝ) * Real.pi / (q : ℝ) = 0 + 2 * Real.pi := by
          rw [zero_add]; field_simp [hq_pos.ne']
        rw [hn0, Nat.cast_zero, zero_mul, zero_div, hm_real, h2pi_eq, circleParam_add_two_pi]
      · have hn_eq : n_mod = m_int.toNat := by
          dsimp only [n_mod]; rw [hq_eq, Nat.mod_eq_of_lt hlt]
        have hm_real : (n_mod : ℝ) = (m_int : ℝ) := by
          rw [hn_eq]; exact_mod_cast hm_nat
        rw [hm_real]
    have hdist_uj : dist u (unitCircleNet q j) ≤ Real.pi / (2 * (q : ℝ)) := by
      rw [← hu_eq, hparam_j]
      exact (dist_circleParam_le_abs _ _).trans habs_θ
    have hdist_xj : dist x (scaledCircleNet q hr j) ≤ Real.pi * r_mid / (2 * (q : ℝ)) := by
      rw [hx_eq, scaledCircleNet_apply, RoundSphere.dist_scaleEquiv hr]
      have hmul := mul_le_mul_of_nonneg_left hdist_uj hr.le
      linarith [show r_mid * (Real.pi / (2 * (q : ℝ))) = Real.pi * r_mid / (2 * (q : ℝ)) by ring]
    rw [dist_comm]
    exact (hx.1 j).trans hdist_xj

/-- Pairwise separation `dist (unitCircleNet q i) (unitCircleNet q j) ≥ π / q` for `i ≠ j`. -/
private theorem dist_unitCircleNet_ge_of_ne {q : ℕ} (hq : 1 ≤ q)
    {i j : Fin (2 * eqCycleHalfCard q)} (hij : i ≠ j) :
    Real.pi / (q : ℝ) ≤ dist (unitCircleNet q i) (unitCircleNet q j) := by
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have haux : ∀ {a b : Fin (2 * eqCycleHalfCard q)}, a.1 < b.1 →
      Real.pi / (q : ℝ) ≤ dist (unitCircleNet q a) (unitCircleNet q b) := by
    intro a b hab
    let na : ℕ := a.1
    let nb : ℕ := b.1
    have hab_nat : na < nb := hab
    have hnb_lt : nb < 2 * q := hq_eq ▸ b.2
    rw [unitCircleNet_apply, unitCircleNet_apply]
    change Real.pi / (q : ℝ) ≤
      dist (circleParam ((na : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)))
        (circleParam ((nb : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)))
    rw [hq_eq]
    rcases le_or_gt (nb - na) q with hle | hgt
    · have hdiff_pos : (1 : ℝ) ≤ (nb : ℝ) - (na : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (nb : ℤ) - na)
      have hdiff_le : (nb : ℝ) - (na : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : (nb : ℤ) - na ≤ q)
      have habs : |(na : ℝ) * Real.pi / q - (nb : ℝ) * Real.pi / q| =
          ((nb : ℝ) - (na : ℝ)) * (Real.pi / q) := by
        rw [show (na : ℝ) * Real.pi / q - (nb : ℝ) * Real.pi / q =
          -(((nb : ℝ) - (na : ℝ)) * (Real.pi / q)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [dist_circleParam_eq_abs (by
        rw [habs]; nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', Real.pi_pos]), habs]
      nlinarith [div_pos Real.pi_pos hq_pos]
    · have h2q_ge : (1 : ℝ) ≤ 2 * (q : ℝ) - ((nb : ℝ) - (na : ℝ)) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (q : ℤ) - ((nb : ℤ) - na))
      have h2q_le : 2 * (q : ℝ) - ((nb : ℝ) - (na : ℝ)) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : 2 * (q : ℤ) - ((nb : ℤ) - na) ≤ q)
      rw [← circleParam_add_two_pi ((na : ℝ) * Real.pi / q)]
      have habs : |((na : ℝ) * Real.pi / q + 2 * Real.pi) - (nb : ℝ) * Real.pi / q| =
          (2 * (q : ℝ) - ((nb : ℝ) - (na : ℝ))) * (Real.pi / q) := by
        have hrew : ((na : ℝ) * Real.pi / q + 2 * Real.pi) - (nb : ℝ) * Real.pi / q =
            (2 * (q : ℝ) - ((nb : ℝ) - (na : ℝ))) * (Real.pi / q) := by
          field_simp [hq_pos.ne']; ring
        rw [hrew, abs_of_nonneg (by positivity)]
      rw [dist_circleParam_eq_abs (by
        rw [habs]; nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', Real.pi_pos]), habs]
      nlinarith [div_pos Real.pi_pos hq_pos]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact haux hlt
  · rw [dist_comm]; exact haux hgt

/-- Exact uniform Voronoi cell mass `(equatorialCircleVoronoi q hq r_mid hr).cellMass i =
1 / (2 * q)` for every `i`, proved by open-arc inclusion + probability sum saturation. -/
theorem equatorialCircleVoronoi_cellMass (q : ℕ) (hq : 1 ≤ q) (r_mid : ℝ) (hr : 0 < r_mid)
    (i : Fin (equatorialCircleVoronoi q hq r_mid hr).k) :
    (equatorialCircleVoronoi q hq r_mid hr).cellMass i =
      ENNReal.ofReal (1 / (2 * (q : ℝ))) := by
  let D := equatorialCircleVoronoi q hq r_mid hr
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  -- Each Voronoi cell contains the open ball of radius `π r_mid / (2q)` around its center:
  have hball_sub : ∀ k : Fin D.k,
      Metric.ball (D.pts k) (r_mid * (Real.pi / (2 * (q : ℝ)))) ⊆ D.cell k := by
    intro k x hx
    have hxk : dist x (D.pts k) < r_mid * (Real.pi / (2 * (q : ℝ))) := Metric.mem_ball.mp hx
    have hlt_other : ∀ j : Fin D.k, j ≠ k → dist x (D.pts k) < dist x (D.pts j) := by
      intro j hjk
      let k' : Fin (2 * eqCycleHalfCard q) := k
      let j' : Fin (2 * eqCycleHalfCard q) := j
      have hsep : r_mid * (Real.pi / (q : ℝ)) ≤ dist (D.pts k) (D.pts j) := by
        change r_mid * (Real.pi / (q : ℝ)) ≤
          dist (scaledCircleNet q hr k') (scaledCircleNet q hr j')
        rw [scaledCircleNet_apply, scaledCircleNet_apply, RoundSphere.dist_scaleEquiv hr]
        exact mul_le_mul_of_nonneg_left (dist_unitCircleNet_ge_of_ne hq hjk.symm) hr.le
      have htri := dist_triangle (D.pts k) x (D.pts j)
      rw [dist_comm (D.pts k) x] at htri
      have hhalf : r_mid * (Real.pi / (2 * (q : ℝ))) = (r_mid * (Real.pi / (q : ℝ))) / 2 := by
        ring
      linarith
    refine ⟨fun j ↦ ?_, fun j hjk ↦ hlt_other j hjk.ne⟩
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact (hlt_other j hjk).le
  -- Compute the normalized `S¹` measure of each open ball of radius `r_mid * (π / (2q))`:
  have hball_mass : ∀ k : Fin D.k,
      (SphereProbMMS 1 0 r_mid hr).reference
        (Metric.ball (D.pts k) (r_mid * (Real.pi / (2 * (q : ℝ))))) =
        ENNReal.ofReal (1 / (2 * (q : ℝ))) := by
    intro k
    let θ_k := (k.1 : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)
    let y₀ := θ_k - Real.pi
    have hpre_scale : RoundSphere.scaleHomeomorph 1 0 hr ⁻¹'
        Metric.ball (D.pts k) (r_mid * (Real.pi / (2 * (q : ℝ)))) =
        Metric.ball (circleParam θ_k) (Real.pi / (2 * (q : ℝ))) := by
      ext u
      simp only [mem_preimage, Metric.mem_ball]
      change dist (RoundSphere.scaleEquiv 1 0 hr u)
        (RoundSphere.scaleEquiv 1 0 hr (circleParam θ_k)) < _ ↔ _
      rw [RoundSphere.dist_scaleEquiv hr]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hr.le, fun h ↦ mul_lt_mul_of_pos_left h hr⟩
    have hpre_param : circleParam ⁻¹' Metric.ball (circleParam θ_k) (Real.pi / (2 * (q : ℝ))) ∩
        Ico y₀ (y₀ + 2 * Real.pi) =
        Ioo (θ_k - Real.pi / (2 * (q : ℝ))) (θ_k + Real.pi / (2 * (q : ℝ))) := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, mem_Ico, mem_Ioo]
      have hrad_le_pi : Real.pi / (2 * (q : ℝ)) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hq1]
      constructor
      · rintro ⟨hd, hlo, hhi⟩
        have habs_le : |θ - θ_k| ≤ Real.pi := by
          rw [abs_le]; constructor <;> linarith
        rw [dist_circleParam_eq_abs habs_le, abs_lt] at hd
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have habs_lt : |θ - θ_k| < Real.pi / (2 * (q : ℝ)) :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        refine ⟨?_, by linarith, by linarith⟩
        rw [dist_circleParam_eq_abs (habs_lt.le.trans hrad_le_pi.le)]
        exact habs_lt
    -- Relate `SphereProbMMS 1 0 r_mid hr` to `roundSphereMeasure 1 0 1` via `map_circleParam`:
    have huniv_1 : roundSphereMeasure 1 0 1 Set.univ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← map_circleParam_restrict_Ico 0,
        Measure.map_apply continuous_circleParam.measurable MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ico, add_sub_cancel_left]
    have hmeas_scale : Measurable (RoundSphere.scaleHomeomorph 1 0 hr) :=
      (RoundSphere.scaleHomeomorph 1 0 hr).continuous.measurable
    have href : (SphereProbMMS 1 0 r_mid hr).reference =
        ENNReal.ofReal (2 * Real.pi)⁻¹ •
          (roundSphereMeasure 1 0 1).map (RoundSphere.scaleHomeomorph 1 0 hr) := by
      rw [SphereProbMMS_reference, roundSphereProbMeasure,
        roundSphereMeasure_eq_smul_map 1 0 hr, pow_one, smul_apply,
        Measure.map_apply hmeas_scale MeasurableSet.univ,
        preimage_univ, huniv_1, smul_eq_mul, ← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_inv_of_pos (by positivity), smul_smul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      congr 2
      field_simp [hr.ne', Real.pi_pos.ne']
    have hm_ball : MeasurableSet
        (Metric.ball (D.pts k) (r_mid * (Real.pi / (2 * (q : ℝ))))) := measurableSet_ball
    have href_ball := Measure.ext_iff.mp href _ hm_ball
    rw [href_ball, smul_apply, Measure.map_apply hmeas_scale hm_ball,
      hpre_scale, ← map_circleParam_restrict_Ico y₀,
      Measure.map_apply continuous_circleParam.measurable measurableSet_ball,
      Measure.restrict_apply (measurableSet_ball.preimage continuous_circleParam.measurable),
      hpre_param, Real.volume_Ioo, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
    congr 1
    field_simp [Real.pi_pos.ne', hq_pos.ne']
    ring
  have hle_mass : ∀ k : Fin D.k,
      1 / (2 * (q : ℝ)) ≤ (D.cellMass k).toReal := by
    intro k
    have hsub : (SphereProbMMS 1 0 r_mid hr).reference
        (Metric.ball (D.pts k) (r_mid * (Real.pi / (2 * (q : ℝ))))) ≤ D.cellMass k :=
      measure_mono (hball_sub k)
    rw [hball_mass k] at hsub
    have h1 := ENNReal.toReal_mono (D.cellMass_lt_top k).ne hsub
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hsum_mass : ∑ k : Fin D.k, (D.cellMass k).toReal = 1 := by
    have huniv : ∑ k : Fin D.k, D.cellMass k = 1 := by
      have hm := measure_biUnion_finset
        (μ := (SphereProbMMS 1 0 r_mid hr).reference)
        (s := (Finset.univ : Finset (Fin D.k)))
        (f := D.cell)
        (fun a _ b _ hab ↦ D.pairwise_disjoint_cell hab)
        (fun a _ ↦ D.measurableSet_cell a)
      have hu : (⋃ a ∈ (Finset.univ : Finset (Fin D.k)), D.cell a) = Set.univ := by
        ext x; simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_univ, iff_true]
        obtain ⟨a, ha⟩ := mem_iUnion.mp (D.iUnion_cell.symm ▸ mem_univ x)
        exact ⟨a, ha⟩
      rw [hu, measure_univ] at hm
      exact hm.symm
    have htr := ENNReal.toReal_sum (s := (Finset.univ : Finset (Fin D.k)))
      (fun k _ ↦ (D.cellMass_lt_top k).ne)
    rw [← htr, huniv, ENNReal.toReal_one]
  have hsum_const : ∑ _k : Fin D.k, (1 / (2 * (q : ℝ))) = 1 := by
    have hcard_Dk : Fintype.card (Fin D.k) = 2 * q := by
      rw [Fintype.card_fin]; exact congrArg (2 * ·) hq_eq
    rw [Finset.sum_const, Finset.card_univ, hcard_Dk, nsmul_eq_mul]
    push_cast
    field_simp [hq_pos.ne']
  have heq_all := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin D.k)))
    fun k _ ↦ hle_mass k).mp (hsum_const.trans hsum_mass.symm)
  have hi := heq_all i (Finset.mem_univ i)
  rw [← ENNReal.ofReal_toReal (D.cellMass_lt_top i).ne, ← hi]

theorem equatorialCircleVoronoi_k (q : ℕ) (hq : 1 ≤ q) (r_mid : ℝ) (hr : 0 < r_mid) :
    (equatorialCircleVoronoi q hq r_mid hr).k = 2 * eqCycleHalfCard q :=
  rfl

/-- Measure-preserving isometric `HomotheticMMSEquiv` (`r = 1, c = 1`) from
`(equatorialCircleVoronoi q hq r_mid hr).discreteMMS` to `equatorialCycle q c r_mid hr`. -/
def equatorialVoronoiEquivCycle (q : ℕ) (hq : 1 ≤ q) (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    HomotheticMMSEquiv (equatorialCircleVoronoi q hq r_mid hr).discreteMMS
      (equatorialCycle q c r_mid hr) 1 1 where
  equiv := (equatorialCircleVoronoi q hq r_mid hr).netEquiv.symm.trans
    ((finCongr (equatorialCircleVoronoi_k q hq r_mid hr)).trans
      (equatorialCycleEquiv q c hr))
  hr := one_pos
  hc := one_pos
  dist_map x y := by
    obtain ⟨i, rfl⟩ := (equatorialCircleVoronoi q hq r_mid hr).netEquiv.surjective x
    obtain ⟨j, rfl⟩ := (equatorialCircleVoronoi q hq r_mid hr).netEquiv.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, one_mul]
    exact dist_equatorialCircleEmbed c hr
      ((equatorialCircleVoronoi q hq r_mid hr).pts i)
      ((equatorialCircleVoronoi q hq r_mid hr).pts j)
  reference_eq := by
    rw [equatorialCycle_reference, VoronoiDiscretization.discreteMMS,
      TauCeti.MetricMeasureSpace.reference_ofFinite, ENNReal.ofReal_one, one_smul]
    set D := equatorialCircleVoronoi q hq r_mid hr
    set fc := finCongr (equatorialCircleVoronoi_k q hq r_mid hr)
    set e := D.netEquiv.symm.trans (fc.trans (equatorialCycleEquiv q c hr))
    have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hm : Measurable e := measurable_of_countable _
    rw [Measure.map_apply hm (measurableSet_singleton y)]
    obtain ⟨i_fin, rfl⟩ := (equatorialCycleEquiv q c hr).surjective y
    let i : Fin D.k := fc.symm i_fin
    have hfc_i : fc i = i_fin := fc.apply_symm_apply i_fin
    have hpre : e ⁻¹' {equatorialCycleEquiv q c hr i_fin} = {D.netPoint i} := by
      ext z
      obtain ⟨j, rfl⟩ := D.netEquiv.surjective z
      have hj : e (D.netEquiv j) = equatorialCycleEquiv q c hr (fc j) := by
        dsimp only [e, Equiv.trans_apply]; rw [D.netEquiv.symm_apply_apply]
      have hpt : D.netEquiv j = D.netPoint j := rfl
      rw [mem_preimage, hj, mem_singleton_iff, mem_singleton_iff,
        (equatorialCycleEquiv q c hr).apply_eq_iff_eq, ← hfc_i, fc.apply_eq_iff_eq, hpt]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ D.netEquiv.injective h⟩
    rw [hpre, equatorialCycleMeasure_singleton, hq_eq, VoronoiDiscretization.discreteMeasure,
      VoronoiDiscretization.measure_finset_sum_apply, Finset.sum_eq_single i]
    · rw [smul_apply, Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one,
        equatorialCircleVoronoi_cellMass q hq r_mid hr i]
    · intro j _ hji
      have hne : D.netPoint j ≠ D.netPoint i := fun h ↦ hji (D.netEquiv.injective h)
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simpa [mem_singleton_iff] using hne), smul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- Direct Sturm $\mathbb{D}$-distance bound
$\mathbb{D}(S^1(0, r_{\mathrm{mid}}), E_{2q}) \le \frac{\pi r_{\mathrm{mid}}}{2q}$ between the
normalized 1-sphere `SphereProbMMS 1 0 r_mid hr` and `equatorialCycle q c r_mid hr` (`L1272`). -/
theorem sturmEDist_equatorialCycle_le (q : ℕ) (hq : 1 ≤ q) (c : Euc 3) (r_mid : ℝ)
    (hr : 0 < r_mid) :
    TauCeti.sturmEDist 2
      (SphereProbMMS 1 0 r_mid hr).reference
      (equatorialCycle q c r_mid hr).reference ≤
      ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ))) ∧
    TauCeti.sturmEDist 2
      (SphereProbMMS 1 0 r_mid hr).reference
      (equatorialCircleVoronoi q hq r_mid hr).discreteMeasure ≤
      ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ))) := by
  let D := equatorialCircleVoronoi q hq r_mid hr
  have hvor : TauCeti.sturmEDist 2 (SphereProbMMS 1 0 r_mid hr).reference D.discreteMeasure ≤
      ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ))) :=
    sturmEDist_voronoiDiscretization_le D
  -- Transport `D`'s partition map along the isometry `equatorialVoronoiEquivCycle` into `E_{2q}`:
  let E := equatorialVoronoiEquivCycle q hq c hr
  have hiso_sub : Isometry
      (fun y : EquatorialCycleCarrier q c r_mid hr ↦ (y : RoundSphere 2 c r_mid)) :=
    isometry_subtype_coe
  have hf : TauCeti.IsMetricCoupling
      (fun (x : RoundSphere 1 0 r_mid) (y : EquatorialCycleCarrier q c r_mid hr) ↦
        edist (equatorialCircleEmbed c hr x) (y : RoundSphere 2 c r_mid)) :=
    TauCeti.IsMetricCoupling.of_isometry (isometry_equatorialCircleEmbed c hr) hiso_sub
  set Φ₀ := partProj D.carrierCell D.iUnion_carrierCell
  have hΦ₀ : Measurable Φ₀ :=
    measurable_partProj D.measurableSet_carrierCell D.pairwise_disjoint_carrierCell
      D.iUnion_carrierCell
  let Φ : RoundSphere 1 0 r_mid → EquatorialCycleCarrier q c r_mid hr := E.equiv ∘ Φ₀
  have hΦ : Measurable Φ := (measurable_of_countable E.equiv).comp hΦ₀
  have hmap₀ : (SphereProbMMS 1 0 r_mid hr).reference.map Φ₀ = D.discreteMeasure := by
    rw [D.discreteMeasure_eq_sum_carrierCell]
    exact map_partProj_eq_sum_smul_dirac (SphereProbMMS 1 0 r_mid hr).reference
      D.measurableSet_carrierCell D.pairwise_disjoint_carrierCell D.iUnion_carrierCell
  have hmapE : D.discreteMeasure.map E.equiv = (equatorialCycle q c r_mid hr).reference := by
    have href : (equatorialCycle q c r_mid hr).reference =
        ENNReal.ofReal 1 • D.discreteMMS.reference.map E.equiv := E.reference_eq
    have hd_ref : D.discreteMMS.reference = D.discreteMeasure :=
      TauCeti.MetricMeasureSpace.reference_ofFinite _
    rw [hd_ref, ENNReal.ofReal_one, one_smul] at href
    exact href.symm
  have hmap : (SphereProbMMS 1 0 r_mid hr).reference.map Φ =
      (equatorialCycle q c r_mid hr).reference := by
    dsimp only [Φ]
    rw [← Measure.map_map (measurable_of_countable E.equiv) hΦ₀, hmap₀, hmapE]
  have hπ : TauCeti.IsCoupling
      ((SphereProbMMS 1 0 r_mid hr).reference.map fun x ↦ (x, Φ x))
      (SphereProbMMS 1 0 r_mid hr).reference
      (equatorialCycle q c r_mid hr).reference :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id hΦ.aemeasurable
      Measure.map_id hmap
  have hcyc : TauCeti.sturmEDist 2
      (SphereProbMMS 1 0 r_mid hr).reference
      (equatorialCycle q c r_mid hr).reference ≤
      ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ))) := by
    calc TauCeti.sturmEDist 2
          (SphereProbMMS 1 0 r_mid hr).reference (equatorialCycle q c r_mid hr).reference
        ≤ eLpNorm (fun z : RoundSphere 1 0 r_mid × EquatorialCycleCarrier q c r_mid hr ↦
            edist (equatorialCircleEmbed c hr z.1) (z.2 : RoundSphere 2 c r_mid)) 2
            ((SphereProbMMS 1 0 r_mid hr).reference.map fun x ↦ (x, Φ x)) :=
          TauCeti.sturmEDist_le hf hπ 2
      _ = eLpNorm (fun x : RoundSphere 1 0 r_mid ↦
            edist (equatorialCircleEmbed c hr x) (Φ x : RoundSphere 2 c r_mid)) 2
            (SphereProbMMS 1 0 r_mid hr).reference := by
          rw [eLpNorm_map_measure hf.continuous.aestronglyMeasurable
            (Measurable.prodMk measurable_id' hΦ).aemeasurable]
          rfl
      _ ≤ ENNReal.ofReal D.radius •
            (SphereProbMMS 1 0 r_mid hr).reference Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
          refine eLpNorm_le_of_ae_eNorm_bound
            (hf.continuous.measurable.comp
              (Measurable.prodMk measurable_id' hΦ)).aestronglyMeasurable
            (.of_forall fun x ↦ ?_)
          rw [eNorm_eq_self, edist_dist]
          obtain ⟨j, hj⟩ : ∃ j : Fin D.k, Φ₀ x = D.netPoint j :=
            ⟨D.netEquiv.symm (Φ₀ x), (D.netEquiv.apply_symm_apply _).symm⟩
          let fc := finCongr (equatorialCircleVoronoi_k q hq r_mid hr)
          have hΦx_pt : Φ x = equatorialCycleEquiv q c hr (fc j) := by
            dsimp only [Φ, Function.comp_apply, E, equatorialVoronoiEquivCycle]
            rw [hj]
            have hpt : D.netEquiv.symm (D.netPoint j) = j := D.netEquiv.symm_apply_apply j
            dsimp only [Equiv.trans_apply]
            rw [hpt]
          have hΦx : (Φ x : RoundSphere 2 c r_mid) =
              equatorialCircleEmbed c hr (D.pts j) := by
            rw [hΦx_pt]; rfl
          rw [hΦx, dist_equatorialCircleEmbed, dist_comm]
          have hcell := D.dist_carrierCell_le_radius (Φ₀ x) (partProj_mem D.iUnion_carrierCell x)
          have hval : (Φ₀ x : RoundSphere 1 0 r_mid) = D.pts j := by rw [hj]; rfl
          rw [hval] at hcell
          exact ENNReal.ofReal_le_ofReal hcell
      _ = ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ))) := by
          rw [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one]; rfl
  exact ⟨hcyc, hvor⟩

end EquatorialCycleDefinitions

/-! ### 3.2 Midpoint Distortion at $(K, N', t) = (1, 2, 1/2)$ & Part (5a) on $E_2$ -/

section EquatorialTwoPointSeparation

/-- Exact evaluation $\tau_{1, 2}^{(1/2)}(\theta) = \frac{1}{2\sqrt{\cos(\theta / 2)}}$ for all
$\theta \in (0, \pi)$ (`L1284`). -/
theorem distortionTau_one_two_half {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    TauCeti.distortionTau 1 2 (1 / 2) θ =
      ENNReal.ofReal (1 / (2 * Real.sqrt (Real.cos (θ / 2)))) := by
  have hθ0 : 0 < θ := hθ.1
  have hθpi : θ < Real.pi := hθ.2
  have h1lt2 : (1 : ℝ) < 2 := one_lt_two
  have hq_pos : 0 < 1 * θ ^ 2 := by nlinarith
  have hq_lt : 1 * θ ^ 2 < (2 - 1) * Real.pi ^ 2 := by nlinarith
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [TauCeti.distortionTau_of_one_lt h1lt2 hq_lt, TauCeti.distortionSigma_of_pos hq_pos hq_lt]
  have hsqrt_eq : Real.sqrt (1 * θ ^ 2 / (2 - 1)) = θ := by
    rw [one_mul, show (2 : ℝ) - 1 = 1 by ring, div_one, Real.sqrt_sq hθ0.le]
  rw [hsqrt_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have htrig : (1 / 2 : ℝ) * (Real.sin (1 / 2 * θ) / Real.sin θ) =
      1 / (4 * Real.cos (θ / 2)) := by
    have hdbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
      exact Real.sin_two_mul (θ / 2)
    rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring, hdbl]
    field_simp [hsin_half_pos.ne', hcos_half_pos.ne']
    ring
  rw [htrig, ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow]
  congr 1
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

/-- Measure-preserving isometric equivalence (`r = 1, c = 1`) from `unitEquatorialCycle 1` ($E_2$)
to `symTwoPointMMS Real.pi`. -/
def unitEquatorial2EquivSymTwoPoint :
    HomotheticMMSEquiv (unitEquatorialCycle 1) (symTwoPointMMS Real.pi) 1 1 where
  equiv := (equatorialCycleEquiv 1 0 one_pos).symm.trans (twoPointEquivFin2 Real.pi).symm
  hr := one_pos
  hc := one_pos
  dist_map x y := by
    obtain ⟨i, rfl⟩ := (equatorialCycleEquiv 1 0 one_pos).surjective x
    obtain ⟨j, rfl⟩ := (equatorialCycleEquiv 1 0 one_pos).surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, one_mul]
    fin_cases i <;> fin_cases j
    · simp
    · change dist (twoPt₀ Real.pi) (twoPt₁ Real.pi) = _
      rw [dist_twoPt₀_twoPt₁ Real.pi_pos, dist_equatorialCycleEquiv, one_mul,
        unitCircleNet_apply, unitCircleNet_apply]
      simp [dist_circleParam_eq_abs (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]),
        abs_of_pos Real.pi_pos]
    · change dist (twoPt₁ Real.pi) (twoPt₀ Real.pi) = _
      rw [dist_twoPt₁_twoPt₀ Real.pi_pos, dist_equatorialCycleEquiv, one_mul,
        unitCircleNet_apply, unitCircleNet_apply]
      simp [dist_circleParam_eq_abs (by rw [sub_zero, abs_of_pos Real.pi_pos]),
        abs_of_pos Real.pi_pos]
    · simp
  reference_eq := by
    rw [symTwoPointMMS, asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
      unitEquatorialCycle, equatorialCycle_reference, ENNReal.ofReal_one, one_smul]
    set e := (equatorialCycleEquiv 1 0 one_pos).symm.trans (twoPointEquivFin2 Real.pi).symm
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hm : Measurable e := measurable_of_countable _
    rw [Measure.map_apply hm (measurableSet_singleton y)]
    have hpre : e ⁻¹' {y} = {e.symm y} := by ext z; simp [e.eq_symm_apply]
    rw [hpre, equatorialCycleMeasure_singleton]
    rcases twoPointSpace_dichotomy y with rfl | rfl
    · rw [asymTwoPointMeasure_apply_twoPt₀]; norm_num
    · rw [asymTwoPointMeasure_apply_twoPt₁]; norm_num

/-- Every coupling of two Dirac masses on discrete finite spaces is the single Dirac mass at their
pair. -/
private theorem isCoupling_dirac_dirac_apply_pair {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {x₀ x₁ : Y} {q : Measure (Y × Y)}
    (hq : TauCeti.IsCoupling q (Measure.dirac x₀) (Measure.dirac x₁)) :
    q {(x₀, x₁)} = 1 ∧ ∀ z : Y × Y, z ≠ (x₀, x₁) → q {z} = 0 := by
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hc0 : q (({x₀}ᶜ : Set Y) ×ˢ (Set.univ : Set Y)) = 0 := by
    have hpre : (Prod.fst : Y × Y → Y) ⁻¹' ({x₀}ᶜ : Set Y) =
        ({x₀}ᶜ : Set Y) ×ˢ (Set.univ : Set Y) := by ext; simp
    rw [← hpre, ← Measure.fst_apply MeasurableSet.of_discrete, hq.fst_eq]
    simp [Measure.dirac_apply' x₀ MeasurableSet.of_discrete]
  have hc1 : q ((Set.univ : Set Y) ×ˢ ({x₁}ᶜ : Set Y)) = 0 := by
    have hpre : (Prod.snd : Y × Y → Y) ⁻¹' ({x₁}ᶜ : Set Y) =
        (Set.univ : Set Y) ×ˢ ({x₁}ᶜ : Set Y) := by ext; simp
    rw [← hpre, ← Measure.snd_apply MeasurableSet.of_discrete, hq.snd_eq]
    simp [Measure.dirac_apply' x₁ MeasurableSet.of_discrete]
  have hz0 : ∀ z : Y × Y, z ≠ (x₀, x₁) → q {z} = 0 := by
    intro z hzne
    by_cases hz1 : z.1 = x₀
    · have hz2 : z.2 ≠ x₁ := fun h2 ↦ hzne (Prod.ext hz1 h2)
      have hsub : ({z} : Set (Y × Y)) ⊆ (Set.univ : Set Y) ×ˢ ({x₁}ᶜ : Set Y) :=
        Set.singleton_subset_iff.mpr ⟨trivial, hz2⟩
      exact measure_mono_null hsub hc1
    · have hsub : ({z} : Set (Y × Y)) ⊆ ({x₀}ᶜ : Set Y) ×ˢ (Set.univ : Set Y) :=
        Set.singleton_subset_iff.mpr ⟨hz1, trivial⟩
      exact measure_mono_null hsub hc0
  have huniv : ∑ z : Y × Y, q {z} = 1 := by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    have hu : (⋃ z ∈ (Finset.univ : Finset (Y × Y)), ({z} : Set (Y × Y))) = Set.univ := by
      ext z; simp
    rw [hu, measure_univ]
  rw [Finset.sum_eq_single (x₀, x₁) (fun z _ hne ↦ hz0 z hne)
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at huniv
  exact ⟨huniv, hz0⟩

/-- **Part (5a) of `prop:pos-roughBS-3polyhedra` (`L1270`, `L1282–1286`)**:
on $E_2$ (`q = 1`), weak $h\text{-}\mathsf{CD}(1 / r_{\mathrm{mid}}^2, 2)$ fails for all
$0 \le h < \frac{\pi}{3} r_{\mathrm{mid}}$ and strong
$h\text{-}\mathsf{CD}^s(1 / r_{\mathrm{mid}}^2, 2)$ fails for all
$0 \le h < \frac{\pi}{2} r_{\mathrm{mid}}$. -/
theorem equatorialCycle_two_not_roughCD_and_roughCDs (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    (∀ h : ℝ, 0 ≤ h → h < (Real.pi / 3) * r_mid →
      ¬ RoughCD (equatorialCycle 1 c r_mid hr) h (1 / r_mid ^ 2) 2) ∧
    (∀ h : ℝ, 0 ≤ h → h < (Real.pi / 2) * r_mid →
      ¬ RoughCDs (equatorialCycle 1 c r_mid hr) h (1 / r_mid ^ 2) 2) := by
  -- Reduce to `symTwoPointMMS Real.pi` at `(K = 1, N = 2, h' = h / r_mid)` by scaling:
  have hred_weak : ∀ {h' : ℝ}, 0 ≤ h' → h' < Real.pi / 3 →
      ¬ RoughCD (symTwoPointMMS Real.pi) h' 1 2 := by
    intro h' hh'0 hh'lt hCD
    let M2 := symTwoPointMMS Real.pi
    let x₀ := twoPt₀ Real.pi
    let x₁ := twoPt₁ Real.pi
    have hm_pos : ∀ x : TwoPointSpace Real.pi, 0 < M2.reference {x} := by
      intro x
      change 0 < (asymTwoPointMMS Real.pi (1 / 2)).reference {x}
      rw [asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
      exact asymTwoPointMeasure_pos Real.pi (1 / 2) x
    have hm_val : ∀ x : TwoPointSpace Real.pi, (M2.reference {x}).toReal = 1 / 2 := by
      intro x
      have hmr : M2.reference = asymTwoPointMeasure Real.pi (1 / 2) :=
        TauCeti.MetricMeasureSpace.reference_ofFinite _
      rw [hmr]
      rcases twoPointSpace_dichotomy x with rfl | rfl
      · rw [asymTwoPointMeasure_apply_twoPt₀]; norm_num
      · rw [asymTwoPointMeasure_apply_twoPt₁]; norm_num
    obtain ⟨hac₀, hrn₀, _, _⟩ := finite_discrete_entropies M2.reference
      ((diracWasserstein x₀ : ProbabilityMeasure (TwoPointSpace Real.pi)) :
        Measure (TwoPointSpace Real.pi)) hm_pos
    obtain ⟨hac₁, hrn₁, _, _⟩ := finite_discrete_entropies M2.reference
      ((diracWasserstein x₁ : ProbabilityMeasure (TwoPointSpace Real.pi)) :
        Measure (TwoPointSpace Real.pi)) hm_pos
    obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
    obtain ⟨η, _, _, _, hS⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
    have hS2 := hS 2 le_rfl
    obtain ⟨_, _, hren_η, _⟩ := finite_discrete_entropies M2.reference
      ((η : ProbabilityMeasure (TwoPointSpace Real.pi)) : Measure (TwoPointSpace Real.pi)) hm_pos
    -- `S_2(η | m_unif) ≥ -1` by Cauchy–Schwarz on two points:
    have hS2_ge_neg_one : -1 ≤ TauCeti.renyiEntropy 2 M2.reference
        ((η : ProbabilityMeasure (TwoPointSpace Real.pi)) : Measure (TwoPointSpace Real.pi)) := by
      rw [hren_η two_pos, finite_discrete_renyi_sum_eq_one_sub_inv M2.reference _ hm_pos one_lt_two]
      set ν := ((η : ProbabilityMeasure (TwoPointSpace Real.pi)) : Measure (TwoPointSpace Real.pi))
      set p₀ := (ν {x₀}).toReal
      set p₁ := (ν {x₁}).toReal
      have hp0_nn : 0 ≤ p₀ := ENNReal.toReal_nonneg
      have hp1_nn : 0 ≤ p₁ := ENNReal.toReal_nonneg
      have hp_sum : p₀ + p₁ = 1 := by
        have hu : ν {x₀} + ν {x₁} = 1 := by
          rw [← sum_twoPointSpace (fun x ↦ ν {x}),
            ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
              (fun a _ ↦ measurableSet_singleton a)]
          have : (⋃ x ∈ (Finset.univ : Finset (TwoPointSpace Real.pi)), ({x} : Set _)) =
              Set.univ := by ext; simp
          rw [this, measure_univ]
        have htr := ENNReal.toReal_add (measure_ne_top ν {x₀}) (measure_ne_top ν {x₁})
        rw [hu, ENNReal.toReal_one] at htr
        exact htr.symm
      have hsum_le_one :
          ∑ y : TwoPointSpace Real.pi,
            (M2.reference {y}).toReal * ((ν {y}).toReal / (M2.reference {y}).toReal) ^
              (1 - (2 : ℝ)⁻¹) ≤ 1 := by
        rw [sum_twoPointSpace, hm_val x₀, hm_val x₁,
          show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          show p₀ / (1 / 2) = 2 * p₀ by ring, show p₁ / (1 / 2) = 2 * p₁ by ring,
          Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
        have hsq_le : (1 / 2 * (Real.sqrt 2 * Real.sqrt p₀) +
            1 / 2 * (Real.sqrt 2 * Real.sqrt p₁)) ^ 2 ≤ 1 := by
          have hs0 := Real.sq_sqrt hp0_nn
          have hs1 := Real.sq_sqrt hp1_nn
          have hs2 := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
          have hdiff := sq_nonneg (Real.sqrt p₀ - Real.sqrt p₁)
          nlinarith
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg p₀, Real.sqrt_nonneg p₁]
      have hof : ENNReal.ofReal
          (∑ y : TwoPointSpace Real.pi,
            (M2.reference {y}).toReal * ((ν {y}).toReal / (M2.reference {y}).toReal) ^
              (1 - (2 : ℝ)⁻¹)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hsum_le_one
      exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hof)
    -- Evaluate the RHS coupling integral at `(x₀, x₁)`:
    obtain ⟨hq_pair, hq_zero⟩ := isCoupling_dirac_dirac_apply_pair
      (by simpa [coe_diracWasserstein] using hq)
    rw [lintegral_fintype, Finset.sum_eq_single (x₀, x₁)
      (fun z _ hne ↦ by rw [hq_zero z hne, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), hq_pair, mul_one] at hS2
    have hrn_x0 : (((diracWasserstein x₀ : ProbabilityMeasure (TwoPointSpace Real.pi)) :
        Measure (TwoPointSpace Real.pi)).rnDeriv
        M2.reference x₀) ^ (-(2 : ℝ)⁻¹) = ENNReal.ofReal (1 / Real.sqrt 2) := by
      rw [hrn₀ x₀, coe_diracWasserstein, Measure.dirac_apply_of_mem (mem_singleton x₀)]
      have hm2 : M2.reference {x₀} = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hm_val x₀]
      rw [hm2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show (1 : ℝ) / (1 / 2) = 2 by norm_num, ENNReal.ofReal_rpow_of_pos zero_lt_two,
        Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hrn_x1 : (((diracWasserstein x₁ : ProbabilityMeasure (TwoPointSpace Real.pi)) :
        Measure (TwoPointSpace Real.pi)).rnDeriv
        M2.reference x₁) ^ (-(2 : ℝ)⁻¹) = ENNReal.ofReal (1 / Real.sqrt 2) := by
      rw [hrn₁ x₁, coe_diracWasserstein, Measure.dirac_apply_of_mem (mem_singleton x₁)]
      have hm2 : M2.reference {x₁} = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hm_val x₁]
      rw [hm2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show (1 : ℝ) / (1 / 2) = 2 by norm_num, ENNReal.ofReal_rpow_of_pos zero_lt_two,
        Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
      congr 1; norm_num
    dsimp only at hS2
    rw [dist_twoPt₀_twoPt₁ Real.pi_pos, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      hrn_x0, hrn_x1] at hS2
    rcases hh'0.eq_or_lt with rfl | hh'pos
    · -- `h' = 0`: `distortionTau 1 2 (1/2) π = ∞`, so RHS is `⊥`:
      have hrt : roughTheta 1 0 Real.pi = Real.pi := by
        rw [roughTheta_of_nonneg zero_le_one, sub_zero, max_eq_left Real.pi_pos.le]
      have htop : TauCeti.distortionTau 1 2 (1 / 2) Real.pi = ∞ :=
        TauCeti.distortionTau_eq_top_of_le one_lt_two (by linarith [sq_nonneg Real.pi])
      have hnz : ENNReal.ofReal (1 / Real.sqrt 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [hrt, htop, ENNReal.top_mul hnz, top_add] at hS2
      have hle := hS2_ge_neg_one.trans hS2
      rw [EReal.coe_ennreal_top, EReal.neg_top] at hle
      exact not_le_of_gt (EReal.bot_lt_coe (-1)) hle
    · -- `0 < h' < π / 3`: `cos((π - h')/2) < cos(π/3) = 1/2`:
      have hrt : roughTheta 1 h' Real.pi = Real.pi - h' := by
        rw [roughTheta_of_nonneg zero_le_one, max_eq_left (by linarith [Real.pi_pos])]
      have hθ_mem : Real.pi - h' ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [hrt, distortionTau_one_two_half hθ_mem] at hS2
      have hcos_pos : 0 < Real.cos ((Real.pi - h') / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      have hcos_lt_half : Real.cos ((Real.pi - h') / 2) < 1 / 2 := by
        have hlt := Real.strictAntiOn_cos
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩
          (show Real.pi / 3 < (Real.pi - h') / 2 by linarith)
        rwa [Real.cos_pi_div_three] at hlt
      have hprod_eq : ENNReal.ofReal (1 / (2 * Real.sqrt (Real.cos ((Real.pi - h') / 2)))) *
          ENNReal.ofReal (1 / Real.sqrt 2) +
          ENNReal.ofReal (1 / (2 * Real.sqrt (Real.cos ((Real.pi - h') / 2)))) *
          ENNReal.ofReal (1 / Real.sqrt 2) =
          ENNReal.ofReal (1 / Real.sqrt (2 * Real.cos ((Real.pi - h') / 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        rw [Real.sqrt_mul zero_le_two]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hcos_pos).ne']
        ring
      rw [hprod_eq] at hS2
      have hle_rhs : ENNReal.ofReal (1 / Real.sqrt (2 * Real.cos ((Real.pi - h') / 2))) ≤ 1 :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mp
          (EReal.neg_le_neg_iff.mp (hS2_ge_neg_one.trans hS2))
      rw [← ENNReal.ofReal_one] at hle_rhs
      have hreal_le1 : 1 / Real.sqrt (2 * Real.cos ((Real.pi - h') / 2)) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_rhs
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.cos ((Real.pi - h') / 2)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hge1 : 1 ≤ Real.sqrt (2 * Real.cos ((Real.pi - h') / 2)) := by
        rwa [div_le_one hsqrt_pos] at hreal_le1
      have hsq_ge1 : 1 ≤ 2 * Real.cos ((Real.pi - h') / 2) := by
        have h1 := pow_le_pow_left₀ zero_le_one hge1 2
        rwa [one_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
  have hred_strong : ∀ {h' : ℝ}, 0 ≤ h' → h' < Real.pi / 2 →
      ¬ RoughCDs (symTwoPointMMS Real.pi) h' 1 2 := by
    intro h' hh'0 hh'lt hCDs
    rcases hh'0.eq_or_lt with rfl | hh'pos
    · -- `h' = 0`: any `0`-strong midpoint is also a `π/4`-strong midpoint, contradicting Part 3:
      let M2 := symTwoPointMMS Real.pi
      have hm_pos : ∀ x : TwoPointSpace Real.pi, 0 < M2.reference {x} := by
        intro x
        change 0 < (asymTwoPointMMS Real.pi (1 / 2)).reference {x}
        rw [asymTwoPointMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
        exact asymTwoPointMeasure_pos Real.pi (1 / 2) x
      obtain ⟨hac₀, _, _, _⟩ := finite_discrete_entropies M2.reference
        ((diracWasserstein (twoPt₀ Real.pi) : ProbabilityMeasure (TwoPointSpace Real.pi)) :
          Measure (TwoPointSpace Real.pi)) hm_pos
      obtain ⟨hac₁, _, _, _⟩ := finite_discrete_entropies M2.reference
        ((diracWasserstein (twoPt₁ Real.pi) : ProbabilityMeasure (TwoPointSpace Real.pi)) :
          Measure (TwoPointSpace Real.pi)) hm_pos
      obtain ⟨_, _, hall⟩ := hCDs hac₀ hac₁
        (BoundedSpace.bounded_univ.subset (subset_univ _))
        (BoundedSpace.bounded_univ.subset (subset_univ _))
      obtain ⟨η, _, _, hs0, _⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
      have hs_quarter : IsStrongRoughIntermediate (Real.pi / 4)
          (diracWasserstein (twoPt₀ Real.pi)) (diracWasserstein (twoPt₁ Real.pi)) (1 / 2) η := by
        unfold IsStrongRoughIntermediate at hs0 ⊢
        linarith [sq_nonneg (Real.pi / 4)]
      exact (sharp_vacuity_strong_half_sharp Real.pi_pos
        ⟨by positivity, by linarith [Real.pi_pos]⟩ 1 one_le_two).1 ⟨η, hs_quarter⟩
    · exact (sharp_vacuity_strong_half_sharp Real.pi_pos ⟨hh'pos, hh'lt⟩ 1 one_le_two).2 hCDs
  refine ⟨fun h hh0 hhlt hCD ↦ ?_, fun h hh0 hhlt hCDs ↦ ?_⟩
  · have h1 := (equatorialScaleEquiv 1 c hr).symm.roughCD hh0 (by positivity) one_le_two hCD
    have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    have hh_eq : r_mid⁻¹ * h = h / r_mid := inv_mul_eq_div r_mid h
    rw [hK, hh_eq] at h1
    have h2 := unitEquatorial2EquivSymTwoPoint.roughCD (div_nonneg hh0 hr.le) zero_le_one
      one_le_two h1
    rw [one_mul, one_pow, div_one] at h2
    exact hred_weak (div_nonneg hh0 hr.le) ((div_lt_iff₀ hr).mpr hhlt) h2
  · have h1 := (equatorialScaleEquiv 1 c hr).symm.roughCDs hh0 (by positivity) one_le_two hCDs
    have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    have hh_eq : r_mid⁻¹ * h = h / r_mid := inv_mul_eq_div r_mid h
    rw [hK, hh_eq] at h1
    have h2 := unitEquatorial2EquivSymTwoPoint.roughCDs (div_nonneg hh0 hr.le) zero_le_one
      one_le_two h1
    rw [one_mul, one_pow, div_one] at h2
    exact hred_strong (div_nonneg hh0 hr.le) ((div_lt_iff₀ hr).mpr hhlt) h2

end EquatorialTwoPointSeparation

/-! ### 3.3 Part (5b): Uniform Strong & Weak Rough-CD Failure Across All $E_{2q}$ (`L1271–1297`) -/

section EquatorialAllCycleSeparation

/-- Cauchy–Schwarz upper bound on $|S_2(\nu \mid m_{\mathrm{unif}})|^2$ on `unitEquatorialCycle q`
against any nonnegative weight `g : UnitCircleCycle q → ℝ` and shift `c > 0` (`L1291, L1296`). -/
private theorem renyi_two_cauchy_schwarz_unitEquatorial {q : ℕ} (hq : 1 ≤ q)
    (ν : Measure (UnitCircleCycle q)) [IsProbabilityMeasure ν]
    {g : UnitCircleCycle q → ℝ} (hg : ∀ y, 0 ≤ g y) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (hS2 : TauCeti.renyiEntropy 2 (unitEquatorialCycle q).reference ν ≤
      -((ENNReal.ofReal R : ℝ≥0∞) : EReal)) :
    R ^ 2 ≤
      (c + ∑ y : UnitCircleCycle q, (ν {y}).toReal * g y) *
        ((1 / (2 * (q : ℝ))) * ∑ y : UnitCircleCycle q, 1 / (c + g y)) := by
  let M := unitEquatorialCycle q
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := by
    intro y; rw [equatorialCycle_reference]
    exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  have hm_val : ∀ y : UnitCircleCycle q, (M.reference {y}).toReal = 1 / (2 * (q : ℝ)) := by
    intro y
    rw [equatorialCycle_reference, equatorialCycleMeasure_singleton, hq_eq,
      ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨_, _, hren, _⟩ := finite_discrete_entropies M.reference ν hm_pos
  rw [hren two_pos, finite_discrete_renyi_sum_eq_one_sub_inv M.reference ν hm_pos one_lt_two] at hS2
  have hR_le_sum : R ≤ ∑ y : UnitCircleCycle q, Real.sqrt ((ν {y}).toReal / (2 * (q : ℝ))) := by
    have hnn : 0 ≤ ∑ y : UnitCircleCycle q,
        (M.reference {y}).toReal * ((ν {y}).toReal / (M.reference {y}).toReal) ^
          (1 - (2 : ℝ)⁻¹) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)
    have hof := EReal.coe_ennreal_le_coe_ennreal_iff.mp (EReal.neg_le_neg_iff.mp hS2)
    have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp hof
    refine hle.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [hm_val y, show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h2q : 0 < 2 * (q : ℝ) := by positivity
    have harg : (ν {y}).toReal / (2 * (q : ℝ)) =
        (1 / (2 * (q : ℝ))) ^ 2 * ((ν {y}).toReal / (1 / (2 * (q : ℝ)))) := by
      field_simp [h2q.ne']
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hrewrite_term : ∀ y : UnitCircleCycle q,
      Real.sqrt ((ν {y}).toReal / (2 * (q : ℝ))) =
        Real.sqrt ((ν {y}).toReal * (c + g y)) *
          Real.sqrt (1 / (2 * (q : ℝ) * (c + g y))) := by
    intro y
    have hcg : 0 < c + g y := add_pos_of_pos_of_nonneg hc (hg y)
    rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg hcg.le)]
    congr 1
    field_simp [hq_pos.ne', hcg.ne']
  have hcs : (∑ y : UnitCircleCycle q, Real.sqrt ((ν {y}).toReal / (2 * (q : ℝ)))) ^ 2 ≤
      (∑ y : UnitCircleCycle q, Real.sqrt ((ν {y}).toReal * (c + g y)) ^ 2) *
        (∑ y : UnitCircleCycle q, Real.sqrt (1 / (2 * (q : ℝ) * (c + g y))) ^ 2) := by
    simp_rw [hrewrite_term]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum_prob : ∑ y : UnitCircleCycle q, (ν {y}).toReal = 1 := by
    have hu : ∑ y : UnitCircleCycle q, ν {y} = 1 := by
      rw [← measure_biUnion_finset (μ := ν) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
      have : (⋃ y ∈ (Finset.univ : Finset (UnitCircleCycle q)), ({y} : Set _)) = Set.univ := by
        ext y
        exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ Set.mem_iUnion₂.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
      rw [this, measure_univ]
    have htr := ENNReal.toReal_sum (s := (Finset.univ : Finset (UnitCircleCycle q)))
      (fun y _ ↦ measure_ne_top ν {y})
    rw [← htr, hu, ENNReal.toReal_one]
  have hfac1 : (∑ y : UnitCircleCycle q, Real.sqrt ((ν {y}).toReal * (c + g y)) ^ 2) =
      c + ∑ y : UnitCircleCycle q, (ν {y}).toReal * g y := by
    have hsq : ∀ y : UnitCircleCycle q,
        Real.sqrt ((ν {y}).toReal * (c + g y)) ^ 2 = (ν {y}).toReal * c + (ν {y}).toReal * g y := by
      intro y
      rw [Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (add_nonneg hc.le (hg y))), mul_add]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul]
  have hfac2 : (∑ y : UnitCircleCycle q, Real.sqrt (1 / (2 * (q : ℝ) * (c + g y))) ^ 2) =
      (1 / (2 * (q : ℝ))) * ∑ y : UnitCircleCycle q, 1 / (c + g y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcg : 0 < c + g y := add_pos_of_pos_of_nonneg hc (hg y)
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hq_pos.ne', hcg.ne']
  exact (pow_le_pow_left₀ hR hR_le_sum 2).trans (hfac1 ▸ hfac2 ▸ hcs)

/-- Integral-comparison upper bound $\sum_{m=1}^M \frac{\delta}{c + (m\delta)^2} \le
\frac{\pi}{2\sqrt{c}}$ via the antiderivative $\frac{1}{\sqrt{c}}\arctan(x / \sqrt{c})$. -/
private theorem arctan_step_sum_bound {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, δ / (c + ((m : ℝ) * δ) ^ 2) ≤ Real.pi / (2 * Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let F : ℝ → ℝ := fun x ↦ (1 / Real.sqrt c) * Real.arctan (x / Real.sqrt c)
  have hderiv : ∀ x : ℝ, HasDerivAt F (1 / (c + x ^ 2)) x := by
    intro x
    have hd1 : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt c) (1 / Real.sqrt c) x := by
      simpa [one_div] using (hasDerivAt_id x).div_const (Real.sqrt c)
    have hd2 := ((Real.hasDerivAt_arctan (x / Real.sqrt c)).comp x hd1).const_mul (1 / Real.sqrt c)
    refine hd2.congr_deriv ?_
    field_simp [hsc.ne']
    rw [Real.sq_sqrt hc.le]
  have hstep : ∀ m : ℕ, 1 ≤ m →
      δ / (c + ((m : ℝ) * δ) ^ 2) ≤ F ((m : ℝ) * δ) - F (((m - 1 : ℕ) : ℝ) * δ) := by
    intro m hm
    set a := ((m - 1 : ℕ) : ℝ) * δ
    set b := (m : ℝ) * δ
    have hba : b - a = δ := by
      dsimp only [a, b]
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    have hab : a < b := by linarith
    have ha_nn : 0 ≤ a := by positivity
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ 1 / (c + x ^ 2)) hab
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    rw [hba] at hslope
    have hξ_nn : 0 ≤ ξ := ha_nn.trans hξ.1.le
    have hξ_sq : c + ξ ^ 2 ≤ c + b ^ 2 := by
      nlinarith [hξ.2, hξ_nn]
    have hinv : 1 / (c + b ^ 2) ≤ 1 / (c + ξ ^ 2) :=
      one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hc (sq_nonneg ξ)) hξ_sq
    rw [hslope] at hinv
    have hmul := mul_le_mul_of_nonneg_right hinv hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne', one_div_mul_eq_div] at hmul
  have htelescope : ∀ n : ℕ,
      ∑ m ∈ Finset.Ico 1 (n + 1), (F ((m : ℝ) * δ) - F (((m - 1 : ℕ) : ℝ) * δ)) =
        F ((n : ℝ) * δ) - F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
  calc ∑ m ∈ Finset.Icc 1 M, δ / (c + ((m : ℝ) * δ) ^ 2)
      ≤ ∑ m ∈ Finset.Ico 1 (M + 1), (F ((m : ℝ) * δ) - F (((m - 1 : ℕ) : ℝ) * δ)) := by
        rw [hIcc]
        exact Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).1
    _ = F ((M : ℝ) * δ) - F 0 := htelescope M
    _ = (1 / Real.sqrt c) * Real.arctan ((M : ℝ) * δ / Real.sqrt c) := by
        simp [F]
    _ ≤ (1 / Real.sqrt c) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)
    _ = Real.pi / (2 * Real.sqrt c) := by ring

/-- Exact geodesic distances from vertex `0` and antipode `q` on `UnitCircleCycle q` (`1 ≤ q`),
plus rotational shift invariance on `Fin (2 * eqCycleHalfCard q)`. -/
private theorem unitCircleCycle_dist_zero_and_antipode {q : ℕ} (hq : 1 ≤ q)
    (j : Fin (2 * eqCycleHalfCard q)) :
    let e := equatorialCycleEquiv q 0 one_pos
    let y₀ := e ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩
    let y_q := e ⟨q, by have := eqCycleHalfCard_of_one_le hq; omega⟩
    dist y₀ (e j) = (min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) ∧
    dist y₀ (e j) + dist (e j) y_q = Real.pi := by
  dsimp only
  let e := equatorialCycleEquiv q 0 one_pos
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  let nj : ℕ := j.1
  have hnj_lt : nj < 2 * q := hq_eq ▸ j.2
  have hd0 : dist (e ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩) (e j) =
      (min nj (2 * q - nj) : ℕ) * (Real.pi / (q : ℝ)) := by
    rw [dist_equatorialCycleEquiv, one_mul, unitCircleNet_apply, unitCircleNet_apply]
    have hj_val : (j.1 : ℝ) = (nj : ℝ) := rfl
    have h0_val : ((⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩ :
        Fin (2 * eqCycleHalfCard q)).1 : ℝ) = 0 := Nat.cast_zero
    rw [h0_val, hj_val, hq_eq, zero_mul, zero_div]
    rcases le_or_gt nj q with hle | hgt
    · rw [Nat.min_eq_left (by omega : nj ≤ 2 * q - nj)]
      have habs : |0 - (nj : ℝ) * Real.pi / (q : ℝ)| = (nj : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [zero_sub, abs_neg, show (nj : ℝ) * Real.pi / (q : ℝ) =
          (nj : ℝ) * (Real.pi / (q : ℝ)) by ring, abs_of_nonneg (by positivity)]
      have hnj_le : (nj : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      rw [dist_circleParam_eq_abs (by
        rw [habs]; nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', Real.pi_pos]), habs]
    · have h2q_le : 2 * q - nj ≤ nj := by omega
      have h2q_le_q : 2 * q - nj ≤ q := by omega
      rw [Nat.min_eq_right h2q_le, ← circleParam_add_two_pi 0]
      have hcast_sub : ((2 * q - nj : ℕ) : ℝ) = 2 * (q : ℝ) - (nj : ℝ) := by
        rw [Nat.cast_sub hnj_lt.le, Nat.cast_mul, Nat.cast_ofNat]
      have habs : |(0 + 2 * Real.pi) - (nj : ℝ) * Real.pi / (q : ℝ)| =
          ((2 * q - nj : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [hcast_sub]
        have hrew : (0 + 2 * Real.pi) - (nj : ℝ) * Real.pi / (q : ℝ) =
            (2 * (q : ℝ) - (nj : ℝ)) * (Real.pi / (q : ℝ)) := by
          field_simp [hq_pos.ne']; ring
        have hnn : 0 ≤ 2 * (q : ℝ) - (nj : ℝ) := by
          have : (nj : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hnj_lt.le
          linarith
        rw [hrew, abs_of_nonneg (mul_nonneg hnn (div_pos Real.pi_pos hq_pos).le)]
      have h2q_le_r : ((2 * q - nj : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2q_le_q
      rw [dist_circleParam_eq_abs (by
        rw [habs]; nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', Real.pi_pos]), habs]
  have hdq : dist (e j) (e ⟨q, by omega⟩) =
      Real.pi - (min nj (2 * q - nj) : ℕ) * (Real.pi / (q : ℝ)) := by
    rw [dist_equatorialCycleEquiv, one_mul, unitCircleNet_apply, unitCircleNet_apply]
    have hj_val : (j.1 : ℝ) = (nj : ℝ) := rfl
    have hq_val : ((⟨q, by omega⟩ : Fin (2 * eqCycleHalfCard q)).1 : ℝ) = (q : ℝ) := rfl
    rw [hj_val, hq_val, hq_eq, mul_div_cancel_left₀ Real.pi hq_pos.ne']
    rcases le_or_gt nj q with hle | hgt
    · rw [Nat.min_eq_left (by omega : nj ≤ 2 * q - nj)]
      have hnj_le : (nj : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      have hrew : (nj : ℝ) * Real.pi / (q : ℝ) - Real.pi =
          -(Real.pi - (nj : ℝ) * (Real.pi / (q : ℝ))) := by
        field_simp [hq_pos.ne']; ring
      have hnn : 0 ≤ Real.pi - (nj : ℝ) * (Real.pi / (q : ℝ)) := by
        nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', div_pos Real.pi_pos hq_pos]
      have habs : |(nj : ℝ) * Real.pi / (q : ℝ) - Real.pi| =
          Real.pi - (nj : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [hrew, abs_neg, abs_of_nonneg hnn]
      rw [dist_circleParam_eq_abs (by rw [habs]; nlinarith [div_pos Real.pi_pos hq_pos]), habs]
    · have h2q_le : 2 * q - nj ≤ nj := by omega
      rw [Nat.min_eq_right h2q_le]
      have hnj_gt : (q : ℝ) < (nj : ℝ) := by exact_mod_cast hgt
      have hnj_lt_r : (nj : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hnj_lt
      have hcast_sub : ((2 * q - nj : ℕ) : ℝ) = 2 * (q : ℝ) - (nj : ℝ) := by
        rw [Nat.cast_sub hnj_lt.le, Nat.cast_mul, Nat.cast_ofNat]
      have hrew : (nj : ℝ) * Real.pi / (q : ℝ) - Real.pi =
          Real.pi - ((2 * q - nj : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [hcast_sub]; field_simp [hq_pos.ne']; ring
      have hnn : 0 ≤ Real.pi - ((2 * q - nj : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [hcast_sub]
        nlinarith [div_mul_cancel₀ Real.pi hq_pos.ne', div_pos Real.pi_pos hq_pos]
      have habs : |(nj : ℝ) * Real.pi / (q : ℝ) - Real.pi| =
          Real.pi - ((2 * q - nj : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
        rw [hrew, abs_of_nonneg hnn]
      rw [dist_circleParam_eq_abs (by rw [habs]; nlinarith [div_pos Real.pi_pos hq_pos]), habs]
  exact ⟨hd0, by rw [hd0, hdq]; ring⟩

/-- Modular cyclic shift equivalence `j ↦ (j + m) mod (2q)` on `Fin (2 * eqCycleHalfCard q)`,
preserving geodesic distances on `UnitCircleCycle q`. -/
private def cycleShiftEquiv (q m : ℕ) :
    Fin (2 * eqCycleHalfCard q) ≃ Fin (2 * eqCycleHalfCard q) :=
  let N := 2 * eqCycleHalfCard q
  have hN : 0 < N := Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  haveI : NeZero N := ⟨hN.ne'⟩
  Equiv.addRight (⟨m % N, Nat.mod_lt m hN⟩ : Fin N)

private theorem circleParam_nat_mod_two_mul (q k : ℕ) :
    circleParam (((k % (2 * eqCycleHalfCard q) : ℕ) : ℝ) * Real.pi /
      (eqCycleHalfCard q : ℝ)) =
    circleParam ((k : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)) := by
  set Q := eqCycleHalfCard q
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
  set r := k % (2 * Q)
  set d := k / (2 * Q)
  have hk_eq : k = 2 * Q * d + r := (Nat.div_add_mod k (2 * Q)).symm
  have hk_real : (k : ℝ) * Real.pi / (Q : ℝ) =
      (r : ℝ) * Real.pi / (Q : ℝ) + ((d : ℤ) : ℝ) * (2 * Real.pi) := by
    have hr : (k : ℝ) = 2 * (Q : ℝ) * (d : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
    rw [hr, Int.cast_natCast]
    field_simp [hQ_pos.ne']
    ring
  rw [hk_real, circleParam_add_int_mul_two_pi]

private theorem dist_cycleShiftEquiv (q m : ℕ) (i j : Fin (2 * eqCycleHalfCard q)) :
    let e := equatorialCycleEquiv q 0 one_pos
    dist (e (cycleShiftEquiv q m i)) (e (cycleShiftEquiv q m j)) = dist (e i) (e j) := by
  dsimp only
  rw [dist_equatorialCycleEquiv, dist_equatorialCycleEquiv, one_mul, one_mul]
  let N := 2 * eqCycleHalfCard q
  have hN : 0 < N := Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  have hshift (k : Fin N) :
      unitCircleNet q (cycleShiftEquiv q m k) =
        circleParam (((k.1 + m : ℕ) : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)) := by
    have hval : (cycleShiftEquiv q m k).1 = (k.1 + m) % N := by
      dsimp only [cycleShiftEquiv, Equiv.coe_addRight]
      rw [Fin.val_add]
      exact Nat.add_mod_mod k.1 m N
    rw [unitCircleNet_apply, hval, circleParam_nat_mod_two_mul]
  rw [hshift i, hshift j, unitCircleNet_apply, unitCircleNet_apply, dist_circleParam,
    dist_circleParam]
  congr 2
  push_cast
  ring

/-- Common Dirac-antipode consequence of `RoughCDs (unitEquatorialCycle q) h 1 2` (`1 ≤ q`,
`0 < h < π`): `2 ≤ h * (c + h ^ 2) * ∑_j 1 / (c + (d(y₀, y_j) - π/2)^2)` for every `c > 0`. -/
private theorem dirac_antipode_sum_ge_two {q : ℕ} (hq : 1 ≤ q) {h c : ℝ}
    (hh : h ∈ Ioo 0 Real.pi) (hc : 0 < c)
    (hCDs : RoughCDs (unitEquatorialCycle q) h 1 2) :
    2 ≤ h * (c + h ^ 2) * ∑ j : Fin (2 * eqCycleHalfCard q),
      1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2) := by
  let M := unitEquatorialCycle q
  let e := equatorialCycleEquiv q 0 one_pos
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  let y₀ := e ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩
  let y_q := e ⟨q, by omega⟩
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
    rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  obtain ⟨hac₀, hrn₀, _, _⟩ := finite_discrete_entropies M.reference
    ((diracWasserstein y₀ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
    hm_pos
  obtain ⟨hac₁, hrn₁, _, _⟩ := finite_discrete_entropies M.reference
    ((diracWasserstein y_q : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
    hm_pos
  obtain ⟨q_c, hq_c, hall⟩ := hCDs hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _))
  obtain ⟨η, _, _, hstrong, hS⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
  have hS2 := hS 2 le_rfl
  -- Distance `dist y₀ y_q = π` and `dist (dirac y₀) (dirac y_q) ^ 2 = π ^ 2`:
  have hd_antipode : dist y₀ y_q = Real.pi := by
    have hmin_q : min q (2 * q - q) = q := by omega
    have h0 := (unitCircleCycle_dist_zero_and_antipode hq ⟨q, by omega⟩).1
    dsimp only at h0
    rw [hmin_q] at h0
    rw [h0]; field_simp [hq_pos.ne']
  have hdW_0q : dist (diracWasserstein y₀) (diracWasserstein y_q) ^ 2 = Real.pi ^ 2 := by
    rw [dist_sq_diracWasserstein_eq_sum, coe_diracWasserstein,
      Finset.sum_eq_single y_q
        (fun y _ hy ↦ by
          rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_of_notMem (by simpa [mem_singleton_iff] using hy.symm),
            ENNReal.toReal_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Measure.dirac_apply_of_mem (mem_singleton _), ENNReal.toReal_one, one_mul, hd_antipode]
  -- Strong midpoint bound gives `∑_y η(y) * g(y) ≤ h ^ 2`:
  let g : UnitCircleCycle q → ℝ := fun y ↦ (dist y₀ y - Real.pi / 2) ^ 2
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ sq_nonneg _
  have hsum_prob : ∑ y : UnitCircleCycle q,
      (((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q)) {y}).toReal =
      1 := by
    set ν := ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
    have hu : ∑ y : UnitCircleCycle q, ν {y} = 1 := by
      rw [← measure_biUnion_finset (μ := ν) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
      have : (⋃ y ∈ (Finset.univ : Finset (UnitCircleCycle q)), ({y} : Set _)) = Set.univ := by
        ext y
        exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ Set.mem_iUnion₂.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν {y}), hu, ENNReal.toReal_one]
  have hsum_g_le : ∑ y : UnitCircleCycle q,
      (((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q)) {y}).toReal *
        g y ≤ h ^ 2 := by
    unfold IsStrongRoughIntermediate at hstrong
    rw [hdW_0q, dist_sq_diracWasserstein_eq_sum y₀ η,
      dist_comm η (diracWasserstein y_q), dist_sq_diracWasserstein_eq_sum y_q η] at hstrong
    set ν := ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
    have hpt : ∀ y : UnitCircleCycle q,
        (1 - 1 / 2) * ((ν {y}).toReal * dist y₀ y ^ 2) +
          (1 / 2) * ((ν {y}).toReal * dist y_q y ^ 2) =
          (ν {y}).toReal * (Real.pi ^ 2 / 4) + (ν {y}).toReal * g y := by
      intro y
      obtain ⟨j, rfl⟩ := e.surjective y
      have hsum_pi := (unitCircleCycle_dist_zero_and_antipode hq j).2
      dsimp only [g] at hsum_pi ⊢
      rw [dist_comm y_q (e j)]
      have hdy : dist (e j) y_q = Real.pi - dist y₀ (e j) := by linarith
      rw [hdy]; ring
    have hlhs : (1 - 1 / 2) * (∑ y, (ν {y}).toReal * dist y₀ y ^ 2) +
        (1 / 2) * (∑ y, (ν {y}).toReal * dist y_q y ^ 2) =
        Real.pi ^ 2 / 4 + ∑ y, (ν {y}).toReal * g y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul]
    linarith
  -- Evaluate RHS of `hS2` at `(y₀, y_q)`:
  obtain ⟨hq_pair, hq_zero⟩ := isCoupling_dirac_dirac_apply_pair
    (by simpa [coe_diracWasserstein] using hq_c)
  rw [lintegral_fintype, Finset.sum_eq_single (y₀, y_q)
    (fun z _ hne ↦ by rw [hq_zero z hne, mul_zero])
    (fun h ↦ (h (Finset.mem_univ _)).elim), hq_pair, mul_one] at hS2
  have hrn_pt : ∀ x : UnitCircleCycle q,
      (((diracWasserstein x : ProbabilityMeasure (UnitCircleCycle q)) :
        Measure (UnitCircleCycle q)).rnDeriv M.reference x) ^ (-(2 : ℝ)⁻¹) =
        ENNReal.ofReal (1 / Real.sqrt (2 * (q : ℝ))) := by
    intro x
    obtain ⟨_, hrn_x, _, _⟩ := finite_discrete_entropies M.reference
      ((diracWasserstein x : ProbabilityMeasure (UnitCircleCycle q)) :
        Measure (UnitCircleCycle q)) hm_pos
    rw [hrn_x x, coe_diracWasserstein, Measure.dirac_apply_of_mem (mem_singleton x),
      equatorialCycle_reference, equatorialCycleMeasure_singleton, hq_eq,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity),
      show (1 : ℝ) / (1 / (2 * (q : ℝ))) = 2 * (q : ℝ) by field_simp [hq_pos.ne'],
      ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_neg (by positivity),
      Real.sqrt_eq_rpow]
    congr 1; rw [inv_eq_one_div, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  dsimp only at hS2
  obtain ⟨hh1, hh2⟩ := hh
  have hrt : roughTheta 1 h Real.pi = Real.pi - h := by
    rw [roughTheta_of_nonneg zero_le_one, max_eq_left (by linarith)]
  have hθ_mem : Real.pi - h ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcos_eq_sin : Real.cos ((Real.pi - h) / 2) = Real.sin (h / 2) := by
    rw [show (Real.pi - h) / 2 = Real.pi / 2 - h / 2 by ring, Real.cos_pi_div_two_sub]
  have hsin_pos : 0 < Real.sin (h / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hd_antipode, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hrt,
    distortionTau_one_two_half hθ_mem, hcos_eq_sin, hrn_pt y₀, hrn_pt y_q] at hS2
  let R := 1 / Real.sqrt (2 * (q : ℝ) * Real.sin (h / 2))
  have hprod_R : ENNReal.ofReal (1 / (2 * Real.sqrt (Real.sin (h / 2)))) *
      ENNReal.ofReal (1 / Real.sqrt (2 * (q : ℝ))) +
      ENNReal.ofReal (1 / (2 * Real.sqrt (Real.sin (h / 2)))) *
      ENNReal.ofReal (1 / Real.sqrt (2 * (q : ℝ))) = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [R]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (q : ℝ))]
    field_simp [(Real.sqrt_pos.mpr hsin_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (q : ℝ))).ne']
    ring
  rw [hprod_R] at hS2
  have hcs := renyi_two_cauchy_schwarz_unitEquatorial hq
    ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
    hg_nn hc (by dsimp only [R]; positivity) hS2
  have hR_sq : 1 / ((q : ℝ) * h) ≤ R ^ 2 := by
    have hR2 : R ^ 2 = 1 / (2 * (q : ℝ) * Real.sin (h / 2)) := by
      dsimp only [R]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hR2]
    have hsin_le : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by linarith)
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [hq_pos]
  have hsum_eq : (∑ y : UnitCircleCycle q, 1 / (c + g y)) =
      ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [(unitCircleCycle_dist_zero_and_antipode hq j).1]
  have hchain : 1 / ((q : ℝ) * h) ≤
      (c + h ^ 2) * ((1 / (2 * (q : ℝ))) *
        ∑ j : Fin (2 * eqCycleHalfCard q),
          1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2)) := by
    refine hR_sq.trans (hcs.trans ?_)
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hmul := mul_le_mul_of_nonneg_left hchain (show 0 ≤ 2 * (q : ℝ) * h by positivity)
  have hlhs_2 : 2 * (q : ℝ) * h * (1 / ((q : ℝ) * h)) = 2 := by
    field_simp [hq_pos.ne', hh1.ne']
  have hrhs_2 : 2 * (q : ℝ) * h * ((c + h ^ 2) * ((1 / (2 * (q : ℝ))) *
      ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2))) =
      h * (c + h ^ 2) * ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2) := by
    field_simp [hq_pos.ne']
  linarith

/-- Regime 1 (`1 ≤ q ≤ 8` up to `π / 12` with `c = 1 / 10`, AND `1 ≤ q ≤ 80` up to `π / 60`
with `c = 1 / 100`, `L1289–1291`). -/
private theorem unitEquatorialCycle_not_roughCDs_small_q {q : ℕ} (hq : 1 ≤ q) :
    (q ≤ 8 → ∀ h ∈ Ioo (0 : ℝ) (Real.pi / 12), ¬ RoughCDs (unitEquatorialCycle q) h 1 2) ∧
    (q ≤ 80 → ∀ h ∈ Ioo (0 : ℝ) (Real.pi / 60), ¬ RoughCDs (unitEquatorialCycle q) h 1 2) := by
  have hpi_gt : (314 : ℝ) / 100 < Real.pi := by
    have h := Real.pi_gt_d2; linarith
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by
    have h := Real.pi_lt_d2; linarith
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  constructor
  · -- `1 ≤ q ≤ 8`, `0 < h < π / 12`, `c = 1 / 10`:
    intro hq8 h hh hCDs
    obtain ⟨hh1, hh2⟩ := hh
    have hh_pi : h ∈ Ioo 0 Real.pi := ⟨hh1, by linarith [Real.pi_pos]⟩
    have hge2 := dirac_antipode_sum_ge_two hq hh_pi (by norm_num : (0 : ℝ) < 1 / 10) hCDs
    have hsum_le : ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / ((1 : ℝ) / 10 + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) -
          Real.pi / 2) ^ 2) ≤
        ∑ k ∈ Finset.range (2 * q),
          1 / ((1 : ℝ) / 10 + ((314 : ℝ) / 100) ^ 2 *
            (((min k (2 * q - k) : ℕ) : ℝ) / (q : ℝ) - 1 / 2) ^ 2) := by
      have hcard_fin : 2 * eqCycleHalfCard q = 2 * q := congrArg (2 * ·) hq_eq
      rw [← (finCongr hcard_fin).symm.sum_comp]
      have hfin_range : ∑ i : Fin (2 * q),
          1 / ((1 : ℝ) / 10 + ((min ((finCongr hcard_fin).symm i).1
            (2 * q - ((finCongr hcard_fin).symm i).1) : ℕ) * (Real.pi / (q : ℝ)) -
            Real.pi / 2) ^ 2) =
          ∑ k ∈ Finset.range (2 * q),
            1 / ((1 : ℝ) / 10 + ((min k (2 * q - k) : ℕ) * (Real.pi / (q : ℝ)) -
              Real.pi / 2) ^ 2) :=
        Fin.sum_univ_eq_sum_range
          (fun k ↦ 1 / ((1 : ℝ) / 10 + ((min k (2 * q - k) : ℕ) * (Real.pi / (q : ℝ)) -
            Real.pi / 2) ^ 2)) (2 * q)
      rw [hfin_range]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine one_div_le_one_div_of_le (by positivity) (add_le_add_right ?_ _)
      have hrew : ((min k (2 * q - k) : ℕ) : ℝ) * (Real.pi / (q : ℝ)) - Real.pi / 2 =
          Real.pi * (((min k (2 * q - k) : ℕ) : ℝ) / (q : ℝ) - 1 / 2) := by ring
      rw [hrew, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hpi_gt.le 2) (sq_nonneg _)
    have hh_hi : h < 315 / 1200 := by linarith
    have hprod_lt : h * ((1 : ℝ) / 10 + h ^ 2) <
        (315 / 1200) * ((1 : ℝ) / 10 + (315 / 1200) ^ 2) := by
      nlinarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (2 * q),
        1 / ((1 : ℝ) / 10 + ((314 : ℝ) / 100) ^ 2 *
          (((min k (2 * q - k) : ℕ) : ℝ) / (q : ℝ) - 1 / 2) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have htot_lt : (315 / 1200 : ℝ) * ((1 : ℝ) / 10 + (315 / 1200) ^ 2) *
        ∑ k ∈ Finset.range (2 * q),
          1 / ((1 : ℝ) / 10 + ((314 : ℝ) / 100) ^ 2 *
            (((min k (2 * q - k) : ℕ) : ℝ) / (q : ℝ) - 1 / 2) ^ 2) < 2 := by
      interval_cases q <;> norm_num [Finset.sum_range_succ]
    have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ h * ((1 : ℝ) / 10 + h ^ 2) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hprod_lt.le hsum_nn
    exact lt_irrefl 2 (lt_of_le_of_lt hge2 (lt_of_le_of_lt h1 (lt_of_le_of_lt h2 htot_lt)))
  · -- `1 ≤ q ≤ 80`, `0 < h < π / 60`, `c = 1 / 100`:
    intro hq80 h hh hCDs
    obtain ⟨hh1, hh2⟩ := hh
    have hh_pi : h ∈ Ioo 0 Real.pi := ⟨hh1, by linarith [Real.pi_pos]⟩
    set c : ℝ := 1 / 100
    have hc_pos : 0 < c := by norm_num [c]
    have hge2 := dirac_antipode_sum_ge_two hq hh_pi hc_pos hCDs
    -- Bound the `2q`-sum by `2 * ∑_{r=0}^q` and then by `4 / c + 2 * q / √c`:
    let term : ℕ → ℝ := fun r ↦ 1 / (c + ((r : ℝ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2)
    have hterm_nn : ∀ r, 0 ≤ term r := fun _ ↦ by dsimp only [term]; positivity
    have hpair_sum : ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2) ≤
        2 * ∑ r ∈ Finset.range (q + 1), term r := by
      have hcard_fin : 2 * eqCycleHalfCard q = 2 * q := congrArg (2 * ·) hq_eq
      rw [← (finCongr hcard_fin).symm.sum_comp]
      have hfin_range : ∑ i : Fin (2 * q), term (min ((finCongr hcard_fin).symm i).1
          (2 * q - ((finCongr hcard_fin).symm i).1)) =
          ∑ k ∈ Finset.range (2 * q), term (min k (2 * q - k)) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ term (min k (2 * q - k))) (2 * q)
      change ∑ i : Fin (2 * q), term (min ((finCongr hcard_fin).symm i).1
        (2 * q - ((finCongr hcard_fin).symm i).1)) ≤ _
      rw [hfin_range]
      have hsplit : Finset.range (2 * q) = Finset.Ico 0 q ∪ Finset.Ico q (2 * q) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Ico] at hk1 hk2; omega)]
      have hleft : ∑ k ∈ Finset.Ico 0 q, term (min k (2 * q - k)) ≤
          ∑ r ∈ Finset.range (q + 1), term r := by
        have hcongr : ∑ k ∈ Finset.Ico 0 q, term (min k (2 * q - k)) =
            ∑ k ∈ Finset.Ico 0 q, term k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_lt : k < q := (Finset.mem_Ico.mp hk).2
            rw [Nat.min_eq_left (by omega)]
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
          (fun r _ _ ↦ hterm_nn r)
      have hright : ∑ k ∈ Finset.Ico q (2 * q), term (min k (2 * q - k)) ≤
          ∑ r ∈ Finset.range (q + 1), term r := by
        have hinj : ∀ k₁ ∈ Finset.Ico q (2 * q), ∀ k₂ ∈ Finset.Ico q (2 * q),
            2 * q - k₁ = 2 * q - k₂ → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        have hcongr : ∑ k ∈ Finset.Ico q (2 * q), term (min k (2 * q - k)) =
            ∑ r ∈ (Finset.Ico q (2 * q)).image (fun k ↦ 2 * q - k), term r := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun k hk ↦ by
            simp only [Finset.mem_Ico] at hk
            rw [Nat.min_eq_right (by omega)]
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
            simp only [Finset.mem_Ico] at hk
            exact Finset.mem_range.mpr (by omega))
          (fun r _ _ ↦ hterm_nn r)
      linarith
    have hr_bound : ∑ r ∈ Finset.range (q + 1), term r ≤
        2 / c + 2 * ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
      let S_lo := (Finset.range (q + 1)).filter (· < q / 2)
      let S_mid := (Finset.range (q + 1)).filter (fun r ↦ q / 2 ≤ r ∧ r ≤ (q + 1) / 2)
      let S_hi := (Finset.range (q + 1)).filter ((q + 1) / 2 < ·)
      have hunion1 : Finset.range (q + 1) = S_lo ∪ (S_mid ∪ S_hi) := by
        ext r; simp only [S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter,
          Finset.mem_range]; omega
      have hdisj1 : Disjoint S_lo (S_mid ∪ S_hi) := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint S_mid S_hi := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [S_mid, S_hi, Finset.mem_filter] at h1 h2; omega
      rw [hunion1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hmid_le : ∑ r ∈ S_mid, term r ≤ 2 / c := by
        have hsub_mid : S_mid ⊆ {q / 2, (q + 1) / 2} := fun r hr ↦ by
          simp only [S_mid, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
          omega
        have hcard_le : S_mid.card ≤ 2 := (Finset.card_le_card hsub_mid).trans (Finset.card_le_two)
        have hterm_c : ∀ r ∈ S_mid, term r ≤ 1 / c := fun r _ ↦
          one_div_le_one_div_of_le hc_pos (le_add_of_nonneg_right (sq_nonneg _))
        calc ∑ r ∈ S_mid, term r ≤ ∑ _r ∈ S_mid, (1 / c) := Finset.sum_le_sum hterm_c
          _ = (S_mid.card : ℝ) * (1 / c) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / c) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = 2 / c := by ring
      have hlo_le : ∑ r ∈ S_lo, term r ≤
          ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
        have hinj : ∀ r₁ ∈ S_lo, ∀ r₂ ∈ S_lo, q / 2 - r₁ = q / 2 - r₂ → r₁ = r₂ := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [S_lo, Finset.mem_filter] at hr₁ hr₂; omega
        calc ∑ r ∈ S_lo, term r
            ≤ ∑ r ∈ S_lo, 1 / (c + (((q / 2 - r : ℕ) : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr_lt : r < q / 2 := (Finset.mem_filter.mp hr).2
              have hle_diff : ((q / 2 - r : ℕ) : ℝ) ≤ (q : ℝ) / 2 - (r : ℝ) := by
                have h2 : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
                have hcast : ((q / 2 - r : ℕ) : ℝ) = ((q / 2 : ℕ) : ℝ) - (r : ℝ) :=
                  Nat.cast_sub hr_lt.le
                have h2r : 2 * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
                linarith
              have h1 : ((q / 2 - r : ℕ) : ℝ) * (Real.pi / (q : ℝ)) ≤
                  Real.pi / 2 - (r : ℝ) * (Real.pi / (q : ℝ)) := by
                have hmul := mul_le_mul_of_nonneg_right hle_diff (div_pos Real.pi_pos hq_pos).le
                have hrhs_eq : ((q : ℝ) / 2 - (r : ℝ)) * (Real.pi / (q : ℝ)) =
                    Real.pi / 2 - (r : ℝ) * (Real.pi / (q : ℝ)) := by
                  field_simp [hq_pos.ne']
                linarith
              refine one_div_le_one_div_of_le (by positivity) (add_le_add_right ?_ _)
              have hsq_eq : ((r : ℝ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2 =
                  (Real.pi / 2 - (r : ℝ) * (Real.pi / (q : ℝ))) ^ 2 := by ring
              rw [hsq_eq]
              exact pow_le_pow_left₀ (by positivity) h1 2
          _ = ∑ m ∈ S_lo.image (fun r ↦ q / 2 - r),
                1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
              (Finset.sum_image
                (f := fun m : ℕ ↦ 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2)) hinj).symm
          _ ≤ ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm ↦ by
                  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
                  simp only [S_lo, Finset.mem_filter, Finset.mem_range] at hr
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ ↦ by positivity)
      have hhi_le : ∑ r ∈ S_hi, term r ≤
          ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
        have hinj : ∀ r₁ ∈ S_hi, ∀ r₂ ∈ S_hi,
            r₁ - (q + 1) / 2 = r₂ - (q + 1) / 2 → r₁ = r₂ := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [S_hi, Finset.mem_filter] at hr₁ hr₂; omega
        calc ∑ r ∈ S_hi, term r
            ≤ ∑ r ∈ S_hi,
                1 / (c + (((r - (q + 1) / 2 : ℕ) : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr_gt : (q + 1) / 2 < r := (Finset.mem_filter.mp hr).2
              have hle_diff : ((r - (q + 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) - (q : ℝ) / 2 := by
                have h2 : q ≤ 2 * ((q + 1) / 2) := by omega
                have hcast : ((r - (q + 1) / 2 : ℕ) : ℝ) = (r : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) :=
                  Nat.cast_sub hr_gt.le
                have h2r : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
                linarith
              have h1 : ((r - (q + 1) / 2 : ℕ) : ℝ) * (Real.pi / (q : ℝ)) ≤
                  (r : ℝ) * (Real.pi / (q : ℝ)) - Real.pi / 2 := by
                have hmul := mul_le_mul_of_nonneg_right hle_diff (div_pos Real.pi_pos hq_pos).le
                have hrhs_eq : ((r : ℝ) - (q : ℝ) / 2) * (Real.pi / (q : ℝ)) =
                    (r : ℝ) * (Real.pi / (q : ℝ)) - Real.pi / 2 := by
                  field_simp [hq_pos.ne']
                linarith
              refine one_div_le_one_div_of_le (by positivity) (add_le_add_right ?_ _)
              exact pow_le_pow_left₀ (by positivity) h1 2
          _ = ∑ m ∈ S_hi.image (fun r ↦ r - (q + 1) / 2),
                1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
              (Finset.sum_image
                (f := fun m : ℕ ↦ 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2)) hinj).symm
          _ ≤ ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm ↦ by
                  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
                  simp only [S_hi, Finset.mem_filter, Finset.mem_range] at hr
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ ↦ by positivity)
      linarith
    have harctan := arctan_step_sum_bound (div_pos Real.pi_pos hq_pos) hc_pos q
    have hsum_step : ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) ≤
        (q : ℝ) / (2 * Real.sqrt c) := by
      have hmul := mul_le_mul_of_nonneg_left harctan (div_pos hq_pos Real.pi_pos).le
      have hlhs : ((q : ℝ) / Real.pi) *
          ∑ m ∈ Finset.Icc 1 q, (Real.pi / (q : ℝ)) /
            (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) =
          ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        field_simp [hq_pos.ne', Real.pi_pos.ne']
      have hrhs : ((q : ℝ) / Real.pi) * (Real.pi / (2 * Real.sqrt c)) =
          (q : ℝ) / (2 * Real.sqrt c) := by
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
      linarith
    have hsqrt_c : Real.sqrt c = 1 / 10 := by
      dsimp only [c]
      rw [show (1 : ℝ) / 100 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hq80_r : (q : ℝ) ≤ 80 := by exact_mod_cast hq80
    have htot_sum_le : ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + ((min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) - Real.pi / 2) ^ 2) ≤
        2000 := by
      have h1 : 2 * (2 / c + 2 * ((q : ℝ) / (2 * Real.sqrt c))) = 400 + 20 * (q : ℝ) := by
        rw [hsqrt_c]; dsimp only [c]; ring
      linarith [hpair_sum, hr_bound, hsum_step, h1, hq80_r]
    have hh_hi : h < 21 / 400 := by linarith [hh2, hpi_lt]
    have hlt2 : h * (c + h ^ 2) * 2000 < 2 := by
      dsimp only [c]
      nlinarith [hh1, hh_hi]
    have hmul_le := mul_le_mul_of_nonneg_left htot_sum_le
      (mul_nonneg hh1.le (add_nonneg hc_pos.le (sq_nonneg h)))
    exact lt_irrefl 2 (lt_of_le_of_lt hge2 (lt_of_le_of_lt hmul_le hlt2))

/-- First-order convexity lower bound for $u \mapsto (\cos u)^{-1/2}$ on $(0, \pi / 2)$ via 1D
Mean Value Theorem and monotonicity of $\frac{1}{2} \sin u \, (\cos u)^{-3/2}$. -/
private theorem cos_inv_sqrt_tangent_lower {u₀ u : ℝ}
    (hu₀ : u₀ ∈ Ioo 0 (Real.pi / 2)) (hu : u ∈ Ioo 0 (Real.pi / 2)) :
    1 / Real.sqrt (Real.cos u₀) +
      ((1 / 2) * Real.sin u₀ / (Real.cos u₀ * Real.sqrt (Real.cos u₀))) * (u - u₀) ≤
      1 / Real.sqrt (Real.cos u) := by
  let f : ℝ → ℝ := fun x ↦ (Real.cos x) ^ (-(1 / 2 : ℝ))
  let f' : ℝ → ℝ := fun x ↦ (1 / 2) * Real.sin x * (Real.cos x) ^ (-(3 / 2 : ℝ))
  have hf_eq : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), f x = 1 / Real.sqrt (Real.cos x) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    dsimp only [f]
    rw [Real.rpow_neg hcos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  have hf'_eq : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      f' x = (1 / 2) * Real.sin x / (Real.cos x * Real.sqrt (Real.cos x)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    dsimp only [f']
    rw [Real.rpow_neg hcos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
      Real.rpow_add hcos, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    ring
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' x) x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    have hd := (Real.hasDerivAt_cos x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hcos.ne')
    refine hd.congr_deriv ?_
    dsimp only [f']
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring]
    ring
  have hmono : ∀ {a b : ℝ}, a ∈ Ioo 0 (Real.pi / 2) → b ∈ Ioo 0 (Real.pi / 2) →
      a ≤ b → f' a ≤ f' b := by
    intro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hab
    have hsin_a : 0 ≤ Real.sin a := (Real.sin_pos_of_pos_of_lt_pi ha1 (by linarith)).le
    have hsin_le : Real.sin a ≤ Real.sin b :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb2.le hab
    have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb2⟩
    have hcos_le : Real.cos b ≤ Real.cos a :=
      Real.antitoneOn_cos ⟨ha1.le, by linarith⟩ ⟨hb1.le, by linarith⟩ hab
    have hrpow_a_nn : 0 ≤ (Real.cos a) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_nonneg (hcos_b.le.trans hcos_le) _
    have hrpow_le : (Real.cos a) ^ (-(3 / 2 : ℝ)) ≤ (Real.cos b) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (hcos_b.le.trans hcos_le), Real.rpow_neg hcos_b.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hcos_b _)
        (Real.rpow_le_rpow hcos_b.le hcos_le (by norm_num))
    dsimp only [f']
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsin_le (by positivity)) hrpow_le
      hrpow_a_nn (mul_nonneg (by positivity) (hsin_a.trans hsin_le))
  rw [← hf_eq u₀ hu₀, ← hf_eq u hu, ← hf'_eq u₀ hu₀]
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hderiv x ⟨lt_of_lt_of_le hu.1 hx.1,
        lt_of_le_of_lt hx.2 hu₀.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hu.1.trans hx.1, hx.2.trans hu₀.2⟩)
    have hξ_mem : ξ ∈ Ioo 0 (Real.pi / 2) := ⟨hu.1.trans hξ.1, hξ.2.trans hu₀.2⟩
    have hm := hmono hξ_mem hu₀ hξ.2.le
    have hdiff_neg : u - u₀ < 0 := sub_neg.mpr hlt
    have heq : f u₀ - f u = f' ξ * (u₀ - u) := by
      have hne : u₀ - u ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne] at hslope ⊢
      linarith
    nlinarith
  · linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x hx ↦ (hderiv x ⟨lt_of_lt_of_le hu₀.1 hx.1,
        lt_of_le_of_lt hx.2 hu.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hu₀.1.trans hx.1, hx.2.trans hu.2⟩)
    have hξ_mem : ξ ∈ Ioo 0 (Real.pi / 2) := ⟨hu₀.1.trans hξ.1, hξ.2.trans hu.2⟩
    have hm := hmono hu₀ hξ_mem hξ.1.le
    have hdiff_pos : 0 < u - u₀ := sub_pos.mpr hgt
    have heq : f u - f u₀ = f' ξ * (u - u₀) := by
      field_simp [hdiff_pos.ne'] at hslope ⊢
      linarith
    nlinarith

/-- Near-optimal discrete coupling extraction from `TauCeti.wassersteinEDist_lt_iff`. -/
private theorem exists_finite_coupling_sq_sum_le {Y : Type*} [Fintype Y] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [DiscreteMeasurableSpace Y]
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Measure (Y × Y),
      TauCeti.IsCoupling π ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y) ∧
      ∑ z : Y × Y, (π {z}).toReal * dist z.1 z.2 ^ 2 ≤ dist μ₀ μ₁ ^ 2 + δ := by
  set ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  let B := Real.sqrt (dist μ₀ μ₁ ^ 2 + δ)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hd_lt_B : dist μ₀ μ₁ < B := by
    refine (sq_lt_sq₀ dist_nonneg hB_pos.le).mp ?_
    dsimp only [B]
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hed_lt : TauCeti.wassersteinEDist 2 ν₀ ν₁ < ENNReal.ofReal B := by
    have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    rw [TauCeti.WassersteinSpace.dist_def] at hd_lt_B
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hd_lt_B
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hed_lt
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine ⟨π, hπ, ?_⟩
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
    measurable_edist.aemeasurable, lintegral_fintype] at hπ_lt
  simp only [ENNReal.toReal_ofNat, one_div] at hπ_lt
  have hsum_eq : ∑ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ) * π {z} =
      ENNReal.ofReal (∑ z : Y × Y, (π {z}).toReal * dist z.1 z.2 ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top π {z}),
      mul_comm]
  have hsum_nn : 0 ≤ ∑ z : Y × Y, (π {z}).toReal * dist z.1 z.2 ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity),
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hπ_lt
  have hsqrt_le : Real.sqrt (∑ z : Y × Y, (π {z}).toReal * dist z.1 z.2 ^ 2) ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hπ_lt.le
  have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  dsimp only [B] at hsq_le
  rwa [Real.sq_sqrt hsum_nn, Real.sq_sqrt (by positivity)] at hsq_le

/-- Finite discrete marginal marginalization of any two-step potential bound
`g y ≤ f₁ x y + f₂ y z` across `π₁ ∈ Π(ν₀, ν_η)` and `π₂ ∈ Π(ν_η, ν₁)` without constructing a
3-way measure. -/
private theorem finite_glued_potential_sum_le {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {ν₀ ν_η ν₁ : Measure Y}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν_η] [IsProbabilityMeasure ν₁]
    {π₁ π₂ : Measure (Y × Y)} (hπ₁ : TauCeti.IsCoupling π₁ ν₀ ν_η)
    (hπ₂ : TauCeti.IsCoupling π₂ ν_η ν₁) {f₁ f₂ : Y → Y → ℝ} {g : Y → ℝ}
    (hpt : ∀ x y z : Y, ν₀ {x} ≠ 0 → ν₁ {z} ≠ 0 → g y ≤ f₁ x y + f₂ y z) :
    ∑ y : Y, (ν_η {y}).toReal * g y ≤
      (∑ z : Y × Y, (π₁ {z}).toReal * f₁ z.1 z.2) +
        (∑ w : Y × Y, (π₂ {w}).toReal * f₂ w.1 w.2) := by
  have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
  have : IsProbabilityMeasure π₂ := hπ₂.isProbabilityMeasure
  -- Marginal identities for `π₁` and `π₂` on singletons:
  have hπ₁_snd : ∀ y : Y, ∑ x : Y, (π₁ {(x, y)}).toReal = (ν_η {y}).toReal := by
    intro y
    have hpre : (Prod.snd : Y × Y → Y) ⁻¹' ({y} : Set Y) =
        ⋃ x ∈ (Finset.univ : Finset Y), ({(x, y)} : Set (Y × Y)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hm : ν_η {y} = ∑ x : Y, π₁ {(x, y)} := by
      rw [← hπ₁.snd_eq, Measure.snd_apply MeasurableSet.of_discrete, hpre,
        measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr fun h ↦
          hab (Prod.mk.inj h).1) (fun _ _ ↦ measurableSet_singleton _)]
    rw [hm, ENNReal.toReal_sum fun x _ ↦ measure_ne_top π₁ {(x, y)}]
  have hπ₂_fst : ∀ y : Y, ∑ z : Y, (π₂ {(y, z)}).toReal = (ν_η {y}).toReal := by
    intro y
    have hpre : (Prod.fst : Y × Y → Y) ⁻¹' ({y} : Set Y) =
        ⋃ z ∈ (Finset.univ : Finset Y), ({(y, z)} : Set (Y × Y)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hm : ν_η {y} = ∑ z : Y, π₂ {(y, z)} := by
      rw [← hπ₂.fst_eq, Measure.fst_apply MeasurableSet.of_discrete, hpre,
        measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr fun h ↦
          hab (Prod.mk.inj h).2) (fun _ _ ↦ measurableSet_singleton _)]
    rw [hm, ENNReal.toReal_sum fun z _ ↦ measure_ne_top π₂ {(y, z)}]
  have hπ₁_zero_of_ν₀ : ∀ x y : Y, ν₀ {x} = 0 → (π₁ {(x, y)}).toReal = 0 := by
    intro x y hx0
    have hle : π₁ {(x, y)} ≤ ν₀ {x} := by
      rw [← hπ₁.fst_eq, Measure.fst_apply MeasurableSet.of_discrete]
      exact measure_mono (Set.singleton_subset_iff.mpr rfl)
    rw [nonpos_iff_eq_zero.mp (hle.trans hx0.le), ENNReal.toReal_zero]
  have hπ₂_zero_of_ν₁ : ∀ y z : Y, ν₁ {z} = 0 → (π₂ {(y, z)}).toReal = 0 := by
    intro y z hz0
    have hle : π₂ {(y, z)} ≤ ν₁ {z} := by
      rw [← hπ₂.snd_eq, Measure.snd_apply MeasurableSet.of_discrete]
      exact measure_mono (Set.singleton_subset_iff.mpr rfl)
    rw [nonpos_iff_eq_zero.mp (hle.trans hz0.le), ENNReal.toReal_zero]
  have hy_bound : ∀ y : Y, (ν_η {y}).toReal * g y ≤
      (∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
        (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z) := by
    intro y
    set py := (ν_η {y}).toReal
    rcases (ENNReal.toReal_nonneg : 0 ≤ py).eq_or_lt with hpy0 | hpy_pos
    · have h1_zero : ∀ x : Y, (π₁ {(x, y)}).toReal = 0 := fun x ↦
        le_antisymm
          ((Finset.single_le_sum (fun a _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_univ x)).trans (hπ₁_snd y).le |>.trans hpy0.symm.le)
          ENNReal.toReal_nonneg
      have h2_zero : ∀ z : Y, (π₂ {(y, z)}).toReal = 0 := fun z ↦
        le_antisymm
          ((Finset.single_le_sum (fun b _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_univ z)).trans (hπ₂_fst y).le |>.trans hpy0.symm.le)
          ENNReal.toReal_nonneg
      have hpy0' : py = 0 := hpy0.symm
      change py * g y ≤ _
      rw [hpy0', zero_mul]
      simp [h1_zero, h2_zero]
    · suffices hmul : py * (py * g y) ≤
          py * ((∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
            (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z)) from
        le_of_mul_le_mul_left hmul hpy_pos
      have hlhs : py * (py * g y) =
          ∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * g y := by
        calc py * (py * g y)
            = (∑ x : Y, (π₁ {(x, y)}).toReal) * ((∑ z : Y, (π₂ {(y, z)}).toReal) * g y) := by
              rw [hπ₁_snd y, hπ₂_fst y]
          _ = ∑ x : Y, (π₁ {(x, y)}).toReal * ((∑ z : Y, (π₂ {(y, z)}).toReal) * g y) :=
              Finset.sum_mul ..
          _ = ∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * g y :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun z _ ↦ by ring
      have hrhs : py * ((∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
          (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z)) =
          ∑ x : Y, ∑ z : Y,
            (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * (f₁ x y + f₂ y z) := by
        have hs1 : ∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₁ x y =
            py * ∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y := by
          calc ∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₁ x y
              = ∑ x : Y, ((π₁ {(x, y)}).toReal * f₁ x y) * ∑ z : Y, (π₂ {(y, z)}).toReal :=
                Finset.sum_congr rfl fun x _ ↦ by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ ↦ by ring
            _ = py * ∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y := by
                simp_rw [hπ₂_fst y, ← Finset.sum_mul]
                dsimp only [py]; ring
        have hs2 : ∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₂ y z =
            py * ∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z := by
          rw [Finset.sum_comm]
          calc ∑ z : Y, ∑ x : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₂ y z
              = ∑ z : Y, (∑ x : Y, (π₁ {(x, y)}).toReal) * ((π₂ {(y, z)}).toReal * f₂ y z) :=
                Finset.sum_congr rfl fun z _ ↦ by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = py * ∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z := by
                simp_rw [hπ₁_snd y, ← Finset.mul_sum]
                dsimp only [py]
        calc py * ((∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
              (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z))
            = py * (∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
                py * (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z) := mul_add ..
          _ = (∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₁ x y) +
                (∑ x : Y, ∑ z : Y, (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * f₂ y z) := by
                rw [hs1, hs2]
          _ = ∑ x : Y, ∑ z : Y,
                (π₁ {(x, y)}).toReal * (π₂ {(y, z)}).toReal * (f₁ x y + f₂ y z) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun x _ ↦ by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hlhs, hrhs]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hx0 : ν₀ {x} = 0
      · simp [hπ₁_zero_of_ν₀ x y hx0]
      · by_cases hz0 : ν₁ {z} = 0
        · simp [hπ₂_zero_of_ν₁ y z hz0]
        · exact mul_le_mul_of_nonneg_left (hpt x y z hx0 hz0)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  calc ∑ y : Y, (ν_η {y}).toReal * g y
      ≤ ∑ y : Y, ((∑ x : Y, (π₁ {(x, y)}).toReal * f₁ x y) +
          (∑ z : Y, (π₂ {(y, z)}).toReal * f₂ y z)) :=
        Finset.sum_le_sum fun y _ ↦ hy_bound y
    _ = (∑ z : Y × Y, (π₁ {z}).toReal * f₁ z.1 z.2) +
          (∑ w : Y × Y, (π₂ {w}).toReal * f₂ w.1 w.2) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
          Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Pure circle-angle quadratic potential inequality underlying `large_q_triple_potential_ineq`,
isolated from `ℕ` division parameters for fast elaboration. -/
private theorem large_q_circle_quad_ineq {θ₀ a_max a b φ : ℝ}
    (hamax_pos : 0 < a_max)
    (h14 : (14 : ℝ) / 10 < Real.pi / 2 - a_max)
    (h45 : (9 : ℝ) / 20 < Real.pi * (2 * a_max))
    (hθ₀_gt : Real.pi / 2 < θ₀)
    (hθ₀_le : θ₀ ≤ Real.pi - 4 * a_max)
    (ha : a ∈ Icc (-a_max) a_max) (hb : b ∈ Icc (-a_max) a_max)
    (hφ : φ ∈ Ico (-Real.pi) Real.pi) :
    (if |φ| ≤ Real.pi / 2 then (max (|φ| - a_max) 0) ^ 2 else 9 / 20) +
      (θ₀ + b - a) ^ 2 / 4 ≤
    (1 / 2) * dist (circleParam (θ₀ / 2 + (a - θ₀ / 2))) (circleParam (θ₀ / 2 + φ)) ^ 2 +
      (1 / 2) * dist (circleParam (θ₀ / 2 + φ)) (circleParam (θ₀ / 2 + (θ₀ / 2 + b))) ^ 2 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hφ_lo, hφ_hi⟩ := hφ
  set α₁ := a - θ₀ / 2
  set α₂ := θ₀ / 2 + b
  have hα₁_lo : -(Real.pi / 2) < α₁ := by dsimp only [α₁]; linarith
  have hα₁_hi : α₁ < 0 := by dsimp only [α₁]; linarith
  have hα₂_lo : 0 < α₂ := by dsimp only [α₂]; linarith
  have hα₂_hi : α₂ < Real.pi / 2 := by dsimp only [α₂]; linarith
  by_cases hφ_half : |φ| ≤ Real.pi / 2
  · rw [ite_eq_left hφ_half]
    obtain ⟨hφ1, hφ2⟩ := abs_le.mp hφ_half
    have hd1 : dist (circleParam (θ₀ / 2 + α₁)) (circleParam (θ₀ / 2 + φ)) = |α₁ - φ| := by
      rw [dist_circleParam_eq_abs (by
        rw [show (θ₀ / 2 + α₁) - (θ₀ / 2 + φ) = α₁ - φ by ring, abs_le]
        exact ⟨by linarith, by linarith⟩)]
      congr 1; ring
    have hd2 : dist (circleParam (θ₀ / 2 + φ)) (circleParam (θ₀ / 2 + α₂)) = |φ - α₂| := by
      rw [dist_circleParam_eq_abs (by
        rw [show (θ₀ / 2 + φ) - (θ₀ / 2 + α₂) = φ - α₂ by ring, abs_le]
        exact ⟨by linarith, by linarith⟩)]
      congr 1; ring
    rw [hd1, hd2, sq_abs, sq_abs]
    have hid : (1 / 2) * (α₁ - φ) ^ 2 + (1 / 2) * (φ - α₂) ^ 2 - (θ₀ + b - a) ^ 2 / 4 =
        (φ - (a + b) / 2) ^ 2 := by
      dsimp only [α₁, α₂]; ring
    have hmax_le : max (|φ| - a_max) 0 ≤ |φ - (a + b) / 2| := by
      refine max_le ?_ (abs_nonneg _)
      have htri := abs_sub_abs_le_abs_sub φ ((a + b) / 2)
      have hm : |(a + b) / 2| ≤ a_max := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hsq_le := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    rw [sq_abs] at hsq_le
    linarith
  · rw [ite_eq_right hφ_half]
    have hφ_gt : Real.pi / 2 < |φ| := lt_of_not_ge hφ_half
    have h45_quad : (9 : ℝ) / 20 < (Real.pi / 2 - a_max) ^ 2 := by nlinarith
    have hwrap_bound : ∀ u v : ℝ, 2 * Real.pi - (θ₀ + b - a) ≤ u + v →
        (9 : ℝ) / 20 + (θ₀ + b - a) ^ 2 / 4 ≤ (1 / 2) * u ^ 2 + (1 / 2) * v ^ 2 := by
      intro u v huv
      have hsq_avg : ((2 * Real.pi - (θ₀ + b - a)) / 2) ^ 2 ≤
          (1 / 2) * u ^ 2 + (1 / 2) * v ^ 2 := by
        have hnn : 0 ≤ 2 * Real.pi - (θ₀ + b - a) := by linarith
        have h1 := pow_le_pow_left₀ hnn huv 2
        nlinarith [sq_nonneg (u - v)]
      have hdiff_2amax : ((2 * Real.pi - (θ₀ + b - a)) / 2) ^ 2 - (θ₀ + b - a) ^ 2 / 4 =
          Real.pi * (Real.pi - (θ₀ + b - a)) := by ring
      have hgap_ge : 2 * a_max ≤ Real.pi - (θ₀ + b - a) := by linarith
      have hpi_nn : 0 ≤ Real.pi := by linarith
      have hprod := mul_le_mul_of_nonneg_left hgap_ge hpi_nn
      linarith
    rcases lt_or_ge φ 0 with hφ_neg | hφ_nn
    · have hφ_lt : φ < -(Real.pi / 2) := by rw [abs_of_neg hφ_neg] at hφ_gt; linarith
      have hd1 : dist (circleParam (θ₀ / 2 + α₁)) (circleParam (θ₀ / 2 + φ)) = α₁ - φ := by
        have hp : 0 < α₁ - φ := by linarith
        have hl : α₁ - φ ≤ Real.pi := by linarith
        rw [dist_circleParam_eq_abs (by
          rw [show (θ₀ / 2 + α₁) - (θ₀ / 2 + φ) = α₁ - φ by ring, abs_of_pos hp]; exact hl),
          show (θ₀ / 2 + α₁) - (θ₀ / 2 + φ) = α₁ - φ by ring, abs_of_pos hp]
      rcases le_or_gt (α₂ - φ) Real.pi with hle_pi | hgt_pi
      · have hp : 0 < α₂ - φ := by linarith
        have hd2 : dist (circleParam (θ₀ / 2 + φ)) (circleParam (θ₀ / 2 + α₂)) = α₂ - φ := by
          rw [dist_comm, dist_circleParam_eq_abs (by
            rw [show (θ₀ / 2 + α₂) - (θ₀ / 2 + φ) = α₂ - φ by ring, abs_of_pos hp]; exact hle_pi),
            show (θ₀ / 2 + α₂) - (θ₀ / 2 + φ) = α₂ - φ by ring, abs_of_pos hp]
        rw [hd1, hd2]
        have hid : (1 / 2) * (α₁ - φ) ^ 2 + (1 / 2) * (α₂ - φ) ^ 2 - (θ₀ + b - a) ^ 2 / 4 =
            ((a + b) / 2 - φ) ^ 2 := by dsimp only [α₁, α₂]; ring
        have hgap : Real.pi / 2 - a_max ≤ (a + b) / 2 - φ := by linarith
        have hsq := pow_le_pow_left₀ (by linarith) hgap 2
        linarith
      · have hd2 : dist (circleParam (θ₀ / 2 + φ)) (circleParam (θ₀ / 2 + α₂)) =
            2 * Real.pi - (α₂ - φ) := by
          rw [← circleParam_add_two_pi (θ₀ / 2 + φ)]
          have hp : 0 < 2 * Real.pi - (α₂ - φ) := by linarith
          have hl : 2 * Real.pi - (α₂ - φ) ≤ Real.pi := by linarith
          rw [dist_circleParam_eq_abs (by
            rw [show (θ₀ / 2 + φ + 2 * Real.pi) - (θ₀ / 2 + α₂) =
              2 * Real.pi - (α₂ - φ) by ring, abs_of_pos hp]; exact hl),
            show (θ₀ / 2 + φ + 2 * Real.pi) - (θ₀ / 2 + α₂) =
              2 * Real.pi - (α₂ - φ) by ring, abs_of_pos hp]
        refine hwrap_bound _ _ ?_
        rw [hd1, hd2]; dsimp only [α₁, α₂]; linarith
    · have hφ_gt' : Real.pi / 2 < φ := by rwa [abs_of_nonneg hφ_nn] at hφ_gt
      have hd2 : dist (circleParam (θ₀ / 2 + φ)) (circleParam (θ₀ / 2 + α₂)) = φ - α₂ := by
        have hp : 0 < φ - α₂ := by linarith
        have hl : φ - α₂ ≤ Real.pi := by linarith
        rw [dist_circleParam_eq_abs (by
          rw [show (θ₀ / 2 + φ) - (θ₀ / 2 + α₂) = φ - α₂ by ring, abs_of_pos hp]; exact hl),
          show (θ₀ / 2 + φ) - (θ₀ / 2 + α₂) = φ - α₂ by ring, abs_of_pos hp]
      rcases le_or_gt (φ - α₁) Real.pi with hle_pi | hgt_pi
      · have hp : 0 < φ - α₁ := by dsimp only [α₁]; linarith
        have hd1 : dist (circleParam (θ₀ / 2 + α₁)) (circleParam (θ₀ / 2 + φ)) = φ - α₁ := by
          rw [dist_comm, dist_circleParam_eq_abs (by
            rw [show (θ₀ / 2 + φ) - (θ₀ / 2 + α₁) = φ - α₁ by ring, abs_of_pos hp]; exact hle_pi),
            show (θ₀ / 2 + φ) - (θ₀ / 2 + α₁) = φ - α₁ by ring, abs_of_pos hp]
        rw [hd1, hd2]
        have hid : (1 / 2) * (φ - α₁) ^ 2 + (1 / 2) * (φ - α₂) ^ 2 - (θ₀ + b - a) ^ 2 / 4 =
            (φ - (a + b) / 2) ^ 2 := by dsimp only [α₁, α₂]; ring
        have hgap : Real.pi / 2 - a_max ≤ φ - (a + b) / 2 := by linarith
        have hsq := pow_le_pow_left₀ (by linarith) hgap 2
        linarith
      · have hd1 : dist (circleParam (θ₀ / 2 + α₁)) (circleParam (θ₀ / 2 + φ)) =
            2 * Real.pi - (φ - α₁) := by
          rw [← circleParam_add_two_pi (θ₀ / 2 + α₁)]
          have hp : 0 < 2 * Real.pi - (φ - α₁) := by linarith
          have hl : 2 * Real.pi - (φ - α₁) ≤ Real.pi := by linarith
          rw [dist_circleParam_eq_abs (by
            rw [show (θ₀ / 2 + α₁ + 2 * Real.pi) - (θ₀ / 2 + φ) =
              2 * Real.pi - (φ - α₁) by ring, abs_of_pos hp]; exact hl),
            show (θ₀ / 2 + α₁ + 2 * Real.pi) - (θ₀ / 2 + φ) =
              2 * Real.pi - (φ - α₁) by ring, abs_of_pos hp]
        refine hwrap_bound _ _ ?_
        rw [hd1, hd2]; dsimp only [α₁, α₂]; linarith

/-- Pointwise potential lower bound for Regime 2 (`q ≥ 81`, `k_h = q / 40 + 1`,
`m_half = q / 2 - 2 * k_h`, `θ₀ = 2 * m_half * π / q`, `L1294–1295`). -/
private theorem large_q_triple_potential_ineq {q : ℕ} (hq81 : 81 ≤ q) :
    let k_h : ℕ := q / 40 + 1
    let a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
    let m_half : ℕ := q / 2 - 2 * k_h
    let θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
    let y_mid : RoundSphere 1 0 1 := circleParam ((m_half : ℝ) * Real.pi / (q : ℝ))
    ∀ {a b : ℝ}, a ∈ Icc (-a_max) a_max → b ∈ Icc (-a_max) a_max →
      ∀ y : RoundSphere 1 0 1,
        (if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2 else 9 / 20) +
          θ₀ ^ 2 / 4 ≤
        ((1 / 2) * dist (circleParam a) y ^ 2 + (θ₀ / 2) * a) +
          ((1 / 2) * dist y (circleParam (θ₀ + b)) ^ 2 - (θ₀ / 2) * b) := by
  dsimp only
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  set θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
  set y_mid : RoundSphere 1 0 1 := circleParam ((m_half : ℝ) * Real.pi / (q : ℝ))
  have hq_pos : (0 : ℝ) < q := by positivity
  have hpi_gt : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hkh_le : 80 * k_h < 3 * q := by omega
  have hamax_pos : 0 < a_max := by dsimp only [a_max]; positivity
  have hamax_lt : a_max < 3 * Real.pi / 80 := by
    dsimp only [a_max]
    rw [div_lt_iff₀ hq_pos]
    have hkr : 80 * (k_h : ℝ) < 3 * (q : ℝ) := by exact_mod_cast hkh_le
    nlinarith [Real.pi_pos]
  have hamax_gt : Real.pi / 40 < a_max := by
    dsimp only [a_max]
    rw [lt_div_iff₀ hq_pos]
    have hkr : (q : ℝ) < 40 * (k_h : ℝ) := by
      exact_mod_cast (by omega : q < 40 * (q / 40 + 1))
    nlinarith [Real.pi_pos]
  have hθ₀_eq_double : θ₀ = 2 * ((m_half : ℝ) * Real.pi / (q : ℝ)) := by
    dsimp only [θ₀]; push_cast; ring
  have hθ₀_le : θ₀ ≤ Real.pi - 4 * a_max := by
    dsimp only [θ₀, a_max]
    rw [div_le_iff₀ hq_pos]
    have hr : ((2 * m_half : ℕ) : ℝ) ≤ (q : ℝ) - 4 * (k_h : ℝ) := by
      exact_mod_cast (by omega : (2 * m_half : ℤ) ≤ (q : ℤ) - 4 * (k_h : ℤ))
    have hmul := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - 4 * (k_h : ℝ)) * Real.pi =
        (Real.pi - 4 * ((k_h : ℝ) * Real.pi / (q : ℝ))) * (q : ℝ) := by
      field_simp [hq_pos.ne']
    linarith
  have hθ₀_gt : Real.pi / 2 < θ₀ := by
    dsimp only [θ₀]
    rw [lt_div_iff₀ hq_pos]
    have hr : (q : ℝ) < 2 * ((2 * m_half : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q < 2 * (2 * m_half))
    nlinarith [Real.pi_pos]
  have h14 : (14 : ℝ) / 10 < Real.pi / 2 - a_max := by linarith
  have h45 : (9 : ℝ) / 20 < Real.pi * (2 * a_max) := by nlinarith
  intro a b ha hb y
  let u_ang := circleUnwrap (θ₀ / 2 - Real.pi) y
  let φ := u_ang - θ₀ / 2
  have hu_mem := circleUnwrap_mem_Ico (θ₀ / 2 - Real.pi) y
  have hφ_mem : φ ∈ Ico (-Real.pi) Real.pi :=
    ⟨by dsimp only [φ]; linarith [hu_mem.1], by dsimp only [φ]; linarith [hu_mem.2]⟩
  have hy_eq : y = circleParam (θ₀ / 2 + φ) := by
    rw [show θ₀ / 2 + φ = u_ang by dsimp only [φ]; ring, circleParam_circleUnwrap]
  have hd_ymid : dist y y_mid = |φ| := by
    have hym_eq : y_mid = circleParam (θ₀ / 2) := by
      dsimp only [y_mid]; congr 1; linarith [hθ₀_eq_double]
    rw [hy_eq, hym_eq, dist_circleParam_eq_abs (by
      rw [show (θ₀ / 2 + φ) - θ₀ / 2 = φ by ring, abs_le]
      exact ⟨hφ_mem.1, hφ_mem.2.le⟩)]
    congr 1; ring
  have hquad := large_q_circle_quad_ineq hamax_pos h14 h45 hθ₀_gt hθ₀_le ha hb hφ_mem
  have hxa : circleParam (θ₀ / 2 + (a - θ₀ / 2)) = circleParam a := by congr 1; ring
  have hzb : circleParam (θ₀ / 2 + (θ₀ / 2 + b)) = circleParam (θ₀ + b) := by congr 1; ring
  rw [hxa, hzb, ← hy_eq, ← hd_ymid] at hquad
  have hsq_lin : θ₀ ^ 2 / 4 + (θ₀ / 2) * (b - a) ≤ (θ₀ + b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (b - a)]
  linarith

/-- Reciprocal sum bound in Regime 2 (`q ≥ 81`, `c = 1 / 100`, `L1296`). -/
private theorem large_q_inv_sum_bound {q : ℕ} (hq81 : 81 ≤ q) :
    let hq : 1 ≤ q := by omega
    let k_h : ℕ := q / 40 + 1
    let a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
    let m_half : ℕ := q / 2 - 2 * k_h
    let e := equatorialCycleEquiv q 0 one_pos
    let y_mid := e ⟨m_half, by have := eqCycleHalfCard_of_one_le hq; omega⟩
    let c : ℝ := 1 / 100
    (1 / (2 * (q : ℝ))) * ∑ y : UnitCircleCycle q,
      1 / (c + if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2
        else 9 / 20) ≤
      (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ) * c) +
        1 / (2 * Real.sqrt c) + 1 / (2 * (c + 9 / 20)) := by
  dsimp only
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  let e := equatorialCycleEquiv q 0 one_pos
  let y₀ := e ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩
  let y_mid := e ⟨m_half, by omega⟩
  set c : ℝ := 1 / 100
  have hc_pos : 0 < c := by norm_num [c]
  -- Reindex by `cycleShiftEquiv q m_half` so `y_mid` moves to `y₀`:
  have hshift_zero : cycleShiftEquiv q m_half ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩ =
      ⟨m_half, by omega⟩ := by
    apply Fin.ext
    dsimp only [cycleShiftEquiv, Equiv.coe_addRight]
    rw [Fin.val_add]
    change (0 + m_half % (2 * eqCycleHalfCard q)) % (2 * eqCycleHalfCard q) = m_half
    rw [Nat.zero_add, hq_eq, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  let term_r : ℕ → ℝ := fun r ↦
    1 / (c + if (r : ℝ) * (Real.pi / (q : ℝ)) ≤ Real.pi / 2 then
      (max ((r : ℝ) * (Real.pi / (q : ℝ)) - a_max) 0) ^ 2 else 9 / 20)
  have hterm_nn : ∀ r, 0 ≤ term_r r := fun r ↦ by
    dsimp only [term_r]
    refine div_nonneg zero_le_one (add_nonneg hc_pos.le ?_)
    split_ifs <;> positivity
  have hreindex : ∑ y : UnitCircleCycle q,
      1 / (c + if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2
        else 9 / 20) =
      ∑ k ∈ Finset.range (2 * q), term_r (min k (2 * q - k)) := by
    rw [← e.sum_comp, ← (cycleShiftEquiv q m_half).sum_comp]
    have hcongr_fin : ∑ j : Fin (2 * eqCycleHalfCard q),
        1 / (c + if dist (e (cycleShiftEquiv q m_half j)) y_mid ≤ Real.pi / 2 then
          (max (dist (e (cycleShiftEquiv q m_half j)) y_mid - a_max) 0) ^ 2 else 9 / 20) =
        ∑ j : Fin (2 * eqCycleHalfCard q), term_r (min j.1 (2 * q - j.1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : dist (e (cycleShiftEquiv q m_half j)) y_mid =
          (min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) := by
        dsimp only [y_mid]
        rw [← hshift_zero, dist_cycleShiftEquiv, dist_comm]
        exact (unitCircleCycle_dist_zero_and_antipode hq j).1
      dsimp only [term_r]
      rw [hd]
    rw [hcongr_fin]
    have hcard_fin : 2 * eqCycleHalfCard q = 2 * q := congrArg (2 * ·) hq_eq
    rw [← (finCongr hcard_fin).symm.sum_comp]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ term_r (min k (2 * q - k))) (2 * q)
  -- Partition `Finset.range (2 * q)` into 5 contiguous intervals:
  have hkh_lt_half : k_h < q / 2 := by omega
  let I₁ := Finset.Ico 0 (k_h + 1)
  let I₂ := Finset.Ico (k_h + 1) (q / 2 + 1)
  let I₃ := Finset.Ico (q / 2 + 1) (2 * q - q / 2)
  let I₄ := Finset.Ico (2 * q - q / 2) (2 * q - k_h)
  let I₅ := Finset.Ico (2 * q - k_h) (2 * q)
  have hpart : ∑ k ∈ Finset.range (2 * q), term_r (min k (2 * q - k)) =
      (∑ k ∈ I₁, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₂, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₃, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₄, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₅, term_r (min k (2 * q - k))) := by
    have hr_eq : Finset.range (2 * q) = Finset.Ico 0 (2 * q) := by ext k; simp
    rw [hr_eq]
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (k_h + 1)) (by omega : k_h + 1 ≤ 2 * q)]
    rw [← Finset.sum_Ico_consecutive _ (by omega : k_h + 1 ≤ q / 2 + 1)
      (by omega : q / 2 + 1 ≤ 2 * q)]
    rw [← Finset.sum_Ico_consecutive _ (by omega : q / 2 + 1 ≤ 2 * q - q / 2)
      (by omega : 2 * q - q / 2 ≤ 2 * q)]
    rw [← Finset.sum_Ico_consecutive _ (by omega : 2 * q - q / 2 ≤ 2 * q - k_h)
      (by omega : 2 * q - k_h ≤ 2 * q)]
    dsimp only [I₁, I₂, I₃, I₄, I₅]
    ring
  -- Bound `I₁` and `I₅` (`2 * k_h + 1` indices, each `≤ 1 / c`):
  have hterm_le_inv_c : ∀ r, term_r r ≤ 1 / c := fun r ↦ by
    dsimp only [term_r]
    refine one_div_le_one_div_of_le hc_pos (le_add_of_nonneg_right ?_)
    split_ifs <;> positivity
  have hI1 : ∑ k ∈ I₁, term_r (min k (2 * q - k)) ≤ ((k_h + 1 : ℕ) : ℝ) * (1 / c) := by
    calc ∑ k ∈ I₁, term_r (min k (2 * q - k))
        ≤ ∑ _k ∈ I₁, (1 / c) := Finset.sum_le_sum fun k _ ↦ hterm_le_inv_c _
      _ = ((k_h + 1 : ℕ) : ℝ) * (1 / c) := by
          simp [I₁, nsmul_eq_mul]
  have hI5 : ∑ k ∈ I₅, term_r (min k (2 * q - k)) ≤ (k_h : ℝ) * (1 / c) := by
    calc ∑ k ∈ I₅, term_r (min k (2 * q - k))
        ≤ ∑ _k ∈ I₅, (1 / c) := Finset.sum_le_sum fun k _ ↦ hterm_le_inv_c _
      _ = (k_h : ℝ) * (1 / c) := by
          have hcard : I₅.card = k_h := by dsimp only [I₅]; rw [Nat.card_Ico]; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  -- Bound `I₃` (`≤ q` indices, each with `min k (2*q - k) > q / 2`, so `term_r = 1 / (c + 9/20)`):
  have hI3 : ∑ k ∈ I₃, term_r (min k (2 * q - k)) ≤ (q : ℝ) / (c + 9 / 20) := by
    have hgt_half : ∀ k ∈ I₃, ¬ ((min k (2 * q - k) : ℕ) : ℝ) * (Real.pi / (q : ℝ)) ≤
        Real.pi / 2 := by
      intro k hk
      simp only [I₃, Finset.mem_Ico] at hk
      have hmin_gt : q < 2 * min k (2 * q - k) := by omega
      have hmin_r : (q : ℝ) < 2 * ((min k (2 * q - k) : ℕ) : ℝ) := by exact_mod_cast hmin_gt
      intro hle
      have hmul := mul_le_mul_of_nonneg_right hle hq_pos.le
      have hlhs : ((min k (2 * q - k) : ℕ) : ℝ) * (Real.pi / (q : ℝ)) * (q : ℝ) =
          ((min k (2 * q - k) : ℕ) : ℝ) * Real.pi := by field_simp [hq_pos.ne']
      nlinarith [Real.pi_pos]
    have hcard3 : I₃.card ≤ q := by dsimp only [I₃]; rw [Nat.card_Ico]; omega
    calc ∑ k ∈ I₃, term_r (min k (2 * q - k))
        = ∑ _k ∈ I₃, (1 / (c + 9 / 20)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            dsimp only [term_r]; rw [ite_eq_right (hgt_half k hk)]
      _ = (I₃.card : ℝ) * (1 / (c + 9 / 20)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (1 / (c + 9 / 20)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard3) (by positivity)
      _ = (q : ℝ) / (c + 9 / 20) := by ring
  -- Bound `I₂` and `I₄` by `∑ m ∈ Finset.Icc 1 q, 1 / (c + (m * (π / q))^2) ≤ q / (2 * √c)`:
  have hr_in_half : ∀ r : ℕ, k_h + 1 ≤ r → r ≤ q / 2 →
      term_r r = 1 / (c + (((r - k_h : ℕ) : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
    intro r hr_lo hr_hi
    have h2r : 2 * r ≤ q := by omega
    have h2r_real : 2 * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2r
    have hle_pi2 : (r : ℝ) * (Real.pi / (q : ℝ)) ≤ Real.pi / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h2r_real (div_pos Real.pi_pos hq_pos).le
      have hrhs : (q : ℝ) * (Real.pi / (q : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hq_pos.ne'
      linarith
    have hdiff_eq : (r : ℝ) * (Real.pi / (q : ℝ)) - a_max =
        ((r - k_h : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by
      dsimp only [a_max]
      rw [Nat.cast_sub (by omega : k_h ≤ r)]
      ring
    have hdiff_nn : 0 ≤ ((r - k_h : ℕ) : ℝ) * (Real.pi / (q : ℝ)) := by positivity
    dsimp only [term_r]
    rw [ite_eq_left hle_pi2, hdiff_eq, max_eq_left hdiff_nn]
  have harctan := arctan_step_sum_bound (div_pos Real.pi_pos hq_pos) hc_pos q
  have hstep_q : ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) ≤
      (q : ℝ) / (2 * Real.sqrt c) := by
    have hmul := mul_le_mul_of_nonneg_left harctan (div_pos hq_pos Real.pi_pos).le
    have hlhs : ((q : ℝ) / Real.pi) *
        ∑ m ∈ Finset.Icc 1 q, (Real.pi / (q : ℝ)) /
          (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) =
        ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hq_pos.ne', Real.pi_pos.ne']
    have hrhs : ((q : ℝ) / Real.pi) * (Real.pi / (2 * Real.sqrt c)) =
        (q : ℝ) / (2 * Real.sqrt c) := by
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
    linarith
  have hI2 : ∑ k ∈ I₂, term_r (min k (2 * q - k)) ≤ (q : ℝ) / (2 * Real.sqrt c) := by
    have hinj : ∀ k₁ ∈ I₂, ∀ k₂ ∈ I₂, k₁ - k_h = k₂ - k_h → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq; simp only [I₂, Finset.mem_Ico] at hk₁ hk₂; omega
    calc ∑ k ∈ I₂, term_r (min k (2 * q - k))
        = ∑ k ∈ I₂, 1 / (c + (((k - k_h : ℕ) : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [I₂, Finset.mem_Ico] at hk
            rw [Nat.min_eq_left (by omega), hr_in_half k hk.1 (by omega)]
      _ = ∑ m ∈ I₂.image (fun k ↦ k - k_h),
            1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          (Finset.sum_image
            (f := fun m : ℕ ↦ 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              simp only [I₂, Finset.mem_Ico] at hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ (q : ℝ) / (2 * Real.sqrt c) := hstep_q
  have hI4 : ∑ k ∈ I₄, term_r (min k (2 * q - k)) ≤ (q : ℝ) / (2 * Real.sqrt c) := by
    have hinj : ∀ k₁ ∈ I₄, ∀ k₂ ∈ I₄,
        (2 * q - k₁) - k_h = (2 * q - k₂) - k_h → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq; simp only [I₄, Finset.mem_Ico] at hk₁ hk₂; omega
    calc ∑ k ∈ I₄, term_r (min k (2 * q - k))
        = ∑ k ∈ I₄, 1 / (c + ((((2 * q - k) - k_h : ℕ) : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [I₄, Finset.mem_Ico] at hk
            rw [Nat.min_eq_right (by omega), hr_in_half (2 * q - k) (by omega) (by omega)]
      _ = ∑ m ∈ I₄.image (fun k ↦ (2 * q - k) - k_h),
            1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          (Finset.sum_image
            (f := fun m : ℕ ↦ 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 q, 1 / (c + ((m : ℝ) * (Real.pi / (q : ℝ))) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              simp only [I₄, Finset.mem_Ico] at hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ (q : ℝ) / (2 * Real.sqrt c) := hstep_q
  rw [hreindex, hpart]
  have htot : (∑ k ∈ I₁, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₂, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₃, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₄, term_r (min k (2 * q - k))) +
      (∑ k ∈ I₅, term_r (min k (2 * q - k))) ≤
      (2 * (k_h : ℝ) + 1) / c + (q : ℝ) / Real.sqrt c + (q : ℝ) / (c + 9 / 20) := by
    have h15 : ((k_h + 1 : ℕ) : ℝ) * (1 / c) + (k_h : ℝ) * (1 / c) =
        (2 * (k_h : ℝ) + 1) / c := by push_cast; ring
    have h24 : (q : ℝ) / (2 * Real.sqrt c) + (q : ℝ) / (2 * Real.sqrt c) =
        (q : ℝ) / Real.sqrt c := by ring
    linarith [hI1, hI2, hI3, hI4, hI5]
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (2 * (q : ℝ)))
  refine hmul.trans_eq ?_
  dsimp only [k_h]
  field_simp [hq_pos.ne', hc_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne',
    (show c + 9 / 20 ≠ 0 by positivity)]

/-- Uniform probability law on an injective `Finset` image `S.image φ` in a finite metric space,
with diagonal-coupling $W_2^2$ bound. -/
private def uniformFinsetWS {α Y : Type*} [Fintype Y] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [DiscreteMeasurableSpace Y] [Nonempty Y] (S : Finset α) (hS : S.Nonempty)
    (φ : α → Y) : TauCeti.WassersteinSpace 2 Y :=
  let ν : Measure Y := ∑ s ∈ S, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (φ s)
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hcard_pos.ne', ENNReal.ofReal_one]
  let x₀ : Y := Classical.arbitrary Y
  TauCeti.WassersteinSpace.mk ν.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀
      (Set.toFinite (Set.univ : Set Y)).isBounded (.of_forall fun _ ↦ mem_univ _))

private theorem uniformFinsetWS_props {α Y : Type*} [Fintype Y] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [DiscreteMeasurableSpace Y] [Nonempty Y]
    (S : Finset α) (hS : S.Nonempty) {φ₀ φ₁ : α → Y}
    (hinj₀ : ∀ a ∈ S, ∀ b ∈ S, φ₀ a = φ₀ b → a = b) :
    let μ₀ := uniformFinsetWS S hS φ₀
    let μ₁ := uniformFinsetWS S hS φ₁
    let ν₀ := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
    (∀ s ∈ S, ν₀ {φ₀ s} = ENNReal.ofReal (1 / (S.card : ℝ))) ∧
    (∀ y : Y, ν₀ {y} ≠ 0 → ∃ s ∈ S, y = φ₀ s) ∧
    (∀ f : Y → ℝ, ∑ y : Y, (ν₀ {y}).toReal * f y =
      (1 / (S.card : ℝ)) * ∑ s ∈ S, f (φ₀ s)) ∧
    dist μ₀ μ₁ ^ 2 ≤ (1 / (S.card : ℝ)) * ∑ s ∈ S, dist (φ₀ s) (φ₁ s) ^ 2 := by
  dsimp only
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  set μ₀ := uniformFinsetWS S hS φ₀
  set μ₁ := uniformFinsetWS S hS φ₁
  have hν₀_def : ((μ₀ : ProbabilityMeasure Y) : Measure Y) =
      ∑ s ∈ S, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (φ₀ s) := by
    simp [μ₀, uniformFinsetWS]
  have hν₁_def : ((μ₁ : ProbabilityMeasure Y) : Measure Y) =
      ∑ s ∈ S, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (φ₁ s) := by
    simp [μ₁, uniformFinsetWS]
  have happly₀ : ∀ s ∈ S, ((μ₀ : ProbabilityMeasure Y) : Measure Y) {φ₀ s} =
      ENNReal.ofReal (1 / (S.card : ℝ)) := by
    intro s hs
    rw [hν₀_def, VoronoiDiscretization.measure_finset_sum_apply, Finset.sum_eq_single s]
    · simp
    · intro t ht hts
      have hne : φ₀ t ≠ φ₀ s := fun h ↦ hts (hinj₀ t ht s hs h)
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simpa [mem_singleton_iff] using hne), smul_zero]
    · intro h; exact (h hs).elim
  have hsupp₀ : ∀ y : Y, ((μ₀ : ProbabilityMeasure Y) : Measure Y) {y} ≠ 0 →
      ∃ s ∈ S, y = φ₀ s := by
    intro y hy
    by_contra hnot
    simp only [not_exists, not_and] at hnot
    apply hy
    rw [hν₀_def, VoronoiDiscretization.measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : φ₀ s ≠ y := fun h ↦ hnot s hs h.symm
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (by simpa [mem_singleton_iff] using hne), smul_zero]
  have hsum_f : ∀ f : Y → ℝ,
      ∑ y : Y, (((μ₀ : ProbabilityMeasure Y) : Measure Y) {y}).toReal * f y =
        (1 / (S.card : ℝ)) * ∑ s ∈ S, f (φ₀ s) := by
    intro f
    classical
    have hsub : S.image φ₀ ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
      have hz : ((μ₀ : ProbabilityMeasure Y) : Measure Y) {y} = 0 := by
        by_contra hnz
        obtain ⟨s, hs, rfl⟩ := hsupp₀ y hnz
        exact hy (Finset.mem_image_of_mem φ₀ hs)
      rw [hz, ENNReal.toReal_zero, zero_mul])]
    rw [Finset.sum_image hinj₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [happly₀ s hs, ENNReal.toReal_ofReal (by positivity)]
  -- Diagonal shift coupling `q_diag := ∑_{s ∈ S} (1 / |S|) • δ_{(φ₀ s, φ₁ s)}`:
  let q_diag : Measure (Y × Y) :=
    ∑ s ∈ S, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (φ₀ s, φ₁ s)
  have hq_coup : TauCeti.IsCoupling q_diag
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    refine ⟨?_, ?_⟩
    · ext A _
      rw [Measure.fst_apply MeasurableSet.of_discrete, hν₀_def,
        VoronoiDiscretization.measure_finset_sum_apply,
        VoronoiDiscretization.measure_finset_sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hA : φ₀ s ∈ A <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hA]
    · ext A _
      rw [Measure.snd_apply MeasurableSet.of_discrete, hν₁_def,
        VoronoiDiscretization.measure_finset_sum_apply,
        VoronoiDiscretization.measure_finset_sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hA : φ₁ s ∈ A <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hA]
  have hdW_le : dist μ₀ μ₁ ^ 2 ≤ (1 / (S.card : ℝ)) * ∑ s ∈ S, dist (φ₀ s) (φ₁ s) ^ 2 := by
    have hed : TauCeti.wassersteinEDist 2
        ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤
        ENNReal.ofReal ((1 / (S.card : ℝ)) * ∑ s ∈ S, dist (φ₀ s) (φ₁ s) ^ 2) ^ (1 / 2 : ℝ) := by
      have hlin_sum : ∀ T : Finset α,
          ∫⁻ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ)
            ∂(∑ s ∈ T, ENNReal.ofReal (1 / (S.card : ℝ)) • Measure.dirac (φ₀ s, φ₁ s)) =
          ∑ s ∈ T, ENNReal.ofReal (1 / (S.card : ℝ)) *
            ENNReal.ofReal (dist (φ₀ s) (φ₁ s) ^ 2) := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih,
            lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
            edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two,
            smul_eq_mul]
      calc TauCeti.wassersteinEDist 2 _ _
          ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) 2 q_diag :=
            TauCeti.wassersteinEDist_le hq_coup 2
        _ = (∫⁻ z : Y × Y, edist z.1 z.2 ^ (2 : ℝ) ∂q_diag) ^ (1 / 2 : ℝ) := by
            rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
              measurable_edist.aemeasurable]
            simp [one_div]
        _ = ENNReal.ofReal ((1 / (S.card : ℝ)) * ∑ s ∈ S, dist (φ₀ s) (φ₁ s) ^ 2) ^
              (1 / 2 : ℝ) := by
            congr 1
            dsimp only [q_diag]
            rw [hlin_sum S, ← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    have hnn : 0 ≤ (1 / (S.card : ℝ)) * ∑ s ∈ S, dist (φ₀ s) (φ₁ s) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), ← Real.sqrt_eq_rpow] at hed
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← TauCeti.WassersteinSpace.dist_def] at htr
    have hsq := pow_le_pow_left₀ dist_nonneg htr 2
    rwa [Real.sq_sqrt hnn] at hsq
  exact ⟨happly₀, hsupp₀, hsum_f, hdW_le⟩

/-- Signed integer index embedding `z ↦ ((z mod 2q + 2q) mod 2q)` into `UnitCircleCycle q`. -/
private def unitCircleIntPoint (q : ℕ) (z : ℤ) : UnitCircleCycle q :=
  equatorialCycleEquiv q 0 one_pos
    ⟨((z % (2 * (eqCycleHalfCard q : ℤ)) + 2 * (eqCycleHalfCard q : ℤ)) %
        (2 * (eqCycleHalfCard q : ℤ))).toNat, by
      have hN_pos : (0 : ℤ) < 2 * (eqCycleHalfCard q : ℤ) := by
        exact_mod_cast Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
      have h0 := Int.emod_nonneg (z % (2 * (eqCycleHalfCard q : ℤ)) +
        2 * (eqCycleHalfCard q : ℤ)) hN_pos.ne'
      have hlt := Int.emod_lt_of_pos (z % (2 * (eqCycleHalfCard q : ℤ)) +
        2 * (eqCycleHalfCard q : ℤ)) hN_pos
      omega⟩

private theorem unitCircleIntPoint_circleParam (q : ℕ) (z : ℤ) :
    let Q := eqCycleHalfCard q
    unitCircleNet q ((equatorialCycleEquiv q 0 one_pos).symm (unitCircleIntPoint q z)) =
      circleParam ((z : ℝ) * Real.pi / (Q : ℝ)) := by
  dsimp only [unitCircleIntPoint]
  rw [Equiv.symm_apply_apply]
  set Q := eqCycleHalfCard q
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
  let N : ℤ := 2 * (Q : ℤ)
  have hN_pos : 0 < N := by
    dsimp only [N]; exact_mod_cast Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  set r_int : ℤ := (z % N + N) % N
  have hr0 : 0 ≤ r_int := Int.emod_nonneg _ hN_pos.ne'
  have hdvd : N ∣ r_int - z := by
    refine Int.ModEq.dvd ?_
    change z % N = r_int % N
    dsimp only [r_int]
    rw [Int.emod_emod, show z % N + N = z % N + 1 * N by rw [one_mul],
      Int.add_mul_emod_self_right, Int.emod_emod]
  obtain ⟨k, hk⟩ := hdvd
  rw [unitCircleNet_apply]
  have hnat : (r_int.toNat : ℝ) = (r_int : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  rw [hnat]
  have hrew : (r_int : ℝ) * Real.pi / (Q : ℝ) =
      (z : ℝ) * Real.pi / (Q : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have hr_eq : (r_int : ℝ) = (z : ℝ) + 2 * (Q : ℝ) * (k : ℝ) := by
      have : r_int = z + 2 * (Q : ℤ) * k := by dsimp only [N] at hk; omega
      exact_mod_cast this
    rw [hr_eq]; field_simp [hQ_pos.ne']
  rw [hrew, circleParam_add_int_mul_two_pi]

private theorem dist_unitCircleIntPoint (q : ℕ) (z₁ z₂ : ℤ) :
    dist (unitCircleIntPoint q z₁) (unitCircleIntPoint q z₂) =
      dist (circleParam ((z₁ : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ)))
        (circleParam ((z₂ : ℝ) * Real.pi / (eqCycleHalfCard q : ℝ))) := by
  let e := equatorialCycleEquiv q 0 one_pos
  conv_lhs =>
    rw [← e.apply_symm_apply (unitCircleIntPoint q z₁),
      ← e.apply_symm_apply (unitCircleIntPoint q z₂),
      dist_equatorialCycleEquiv, one_mul,
      unitCircleIntPoint_circleParam q z₁, unitCircleIntPoint_circleParam q z₂]

private theorem unitCircleIntPoint_inj_of_abs_sub_lt {q : ℕ} {z₁ z₂ : ℤ}
    (hlt : |z₁ - z₂| < 2 * (eqCycleHalfCard q : ℤ))
    (heq : unitCircleIntPoint q z₁ = unitCircleIntPoint q z₂) :
    z₁ = z₂ := by
  let N : ℤ := 2 * (eqCycleHalfCard q : ℤ)
  have hN_pos : 0 < N := by
    dsimp only [N]; exact_mod_cast Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)
  have hfin := (equatorialCycleEquiv q 0 one_pos).injective heq
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  have h0_1 : 0 ≤ (z₁ % N + N) % N := Int.emod_nonneg _ hN_pos.ne'
  have h0_2 : 0 ≤ (z₂ % N + N) % N := Int.emod_nonneg _ hN_pos.ne'
  have hint : (z₁ % N + N) % N = (z₂ % N + N) % N := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hval
    rwa [Int.toNat_of_nonneg h0_1, Int.toNat_of_nonneg h0_2] at h
  have hmod1 : (z₁ % N + N) % N = z₁ % N := by
    rw [show z₁ % N + N = z₁ % N + 1 * N by rw [one_mul],
      Int.add_mul_emod_self_right, Int.emod_emod]
  have hmod2 : (z₂ % N + N) % N = z₂ % N := by
    rw [show z₂ % N + N = z₂ % N + 1 * N by rw [one_mul],
      Int.add_mul_emod_self_right, Int.emod_emod]
  rw [hmod1, hmod2] at hint
  obtain ⟨k, hk⟩ := Int.ModEq.dvd (show z₂ ≡ z₁ [ZMOD N] from hint.symm)
  by_contra hne
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
  have habs_ge : N ≤ |z₁ - z₂| := by
    rw [hk, abs_mul, abs_of_pos hN_pos]
    have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
    nlinarith
  dsimp only [N] at habs_ge
  omega

/-- Marginal expectation identities and singleton-support implications for couplings on finite
discrete measurable spaces. -/
private theorem coupling_marginal_sums {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {μ ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (Y × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    (∀ f : Y → ℝ, ∑ w : Y × Y, (π {w}).toReal * f w.1 = ∑ x : Y, (μ {x}).toReal * f x) ∧
    (∀ g : Y → ℝ, ∑ w : Y × Y, (π {w}).toReal * g w.2 = ∑ z : Y, (ν {z}).toReal * g z) ∧
    (∀ x z : Y, π {(x, z)} ≠ 0 → μ {x} ≠ 0 ∧ ν {z} ≠ 0) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfst : ∀ f : Y → ℝ, ∑ w : Y × Y, (π {w}).toReal * f w.1 = ∑ x : Y, (μ {x}).toReal * f x := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hpre : (Prod.fst : Y × Y → Y) ⁻¹' {x} =
        ⋃ z ∈ (Finset.univ : Finset Y), ({(x, z)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
    have hm : μ {x} = ∑ z : Y, π {(x, z)} := by
      rw [← hπ.fst_eq, Measure.fst_apply MeasurableSet.of_discrete, hpre,
        measure_biUnion_finset (μ := π) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr fun h ↦
          hab (Prod.mk.inj h).2) (fun _ _ ↦ measurableSet_singleton _)]
    rw [hm, ENNReal.toReal_sum fun z _ ↦ measure_ne_top π {(x, z)}]
  have hsnd : ∀ g : Y → ℝ, ∑ w : Y × Y, (π {w}).toReal * g w.2 = ∑ z : Y, (ν {z}).toReal * g z := by
    intro g
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hpre : (Prod.snd : Y × Y → Y) ⁻¹' {z} =
        ⋃ x ∈ (Finset.univ : Finset Y), ({(x, z)} : Set (Y × Y)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, _, hb⟩ ↦ hb⟩
    have hm : ν {z} = ∑ x : Y, π {(x, z)} := by
      rw [← hπ.snd_eq, Measure.snd_apply MeasurableSet.of_discrete, hpre,
        measure_biUnion_finset (μ := π) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr fun h ↦
          hab (Prod.mk.inj h).1) (fun _ _ ↦ measurableSet_singleton _)]
    rw [hm, ENNReal.toReal_sum fun x _ ↦ measure_ne_top π {(x, z)}]
  have hsupp : ∀ x z : Y, π {(x, z)} ≠ 0 → μ {x} ≠ 0 ∧ ν {z} ≠ 0 := by
    intro x z hnz
    refine ⟨fun hx0 ↦ hnz (nonpos_iff_eq_zero.mp ?_), fun hz0 ↦ hnz (nonpos_iff_eq_zero.mp ?_)⟩
    · refine le_trans ?_ hx0.le
      rw [← hπ.fst_eq, Measure.fst_apply MeasurableSet.of_discrete]
      exact measure_mono (Set.singleton_subset_iff.mpr rfl)
    · refine le_trans ?_ hz0.le
      rw [← hπ.snd_eq, Measure.snd_apply MeasurableSet.of_discrete]
      exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  exact ⟨hfst, hsnd, hsupp⟩

private theorem ennreal_ofReal_sum_le {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ T, f i) ≤ ∑ i ∈ T, ENNReal.ofReal (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ENNReal.ofReal (f a + ∑ i ∈ T, f i) ≤
        ENNReal.ofReal (f a) + ENNReal.ofReal (∑ i ∈ T, f i) := by
      calc ENNReal.ofReal (f a + ∑ i ∈ T, f i)
          ≤ ENNReal.ofReal (max (f a) 0 + max (∑ i ∈ T, f i) 0) :=
            ENNReal.ofReal_le_ofReal (add_le_add (le_max_left _ _) (le_max_left _ _))
        _ = ENNReal.ofReal (max (f a) 0) + ENNReal.ofReal (max (∑ i ∈ T, f i) 0) :=
            ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)
        _ = ENNReal.ofReal (f a) + ENNReal.ofReal (∑ i ∈ T, f i) := by simp
    exact hadd.trans (add_le_add le_rfl ih)

private theorem large_q_rational_margin {q_r k_r : ℝ}
    (hq : 81 ≤ q_r) (hk1 : q_r ≤ 40 * k_r) (hk2 : 40 * k_r ≤ q_r + 40) :
    ((1277 / 100000) * ((100 * k_r + 50) + (140 / 23) * q_r)) *
      ((63 * k_r + 63 / 4) / 5 + (21 / 400) * q_r) <
    (2 * k_r + 1) * q_r := by
  set u := q_r - 81
  set r := 40 * k_r - q_r
  set s := q_r + 40 - 40 * k_r
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hrs : r + s = 40 := by dsimp only [r, s]; ring
  have hsq_pos : 0 < r ^ 2 + s ^ 2 := by
    have h40 : (r + s) ^ 2 = 1600 := by rw [hrs]; norm_num
    nlinarith [sq_nonneg (r - s)]
  have hid : (2 * k_r + 1) * q_r -
      ((1277 / 100000) * ((100 * k_r + 50) + (140 / 23) * q_r)) *
        ((63 * k_r + 63 / 4) / 5 + (21 / 400) * q_r) =
      (3570199 / 368000000) * u ^ 2 +
      (393878559 / 7360000000) * (u * r) +
      (366454459 / 7360000000) * (u * s) +
      (29282012919 / 588800000000) * r ^ 2 +
      (35202302019 / 294400000000) * (r * s) +
      (35201397519 / 588800000000) * s ^ 2 := by
    have hq_u : q_r = 81 + u := by dsimp only [u]; ring
    have hk_ur : k_r = (81 + u + r) / 40 := by dsimp only [u, r]; ring
    have hs_r : s = 40 - r := by linarith
    rw [hq_u, hk_ur, hs_r]; ring
  have hpos_rhs : 0 < (3570199 / 368000000) * u ^ 2 +
      (393878559 / 7360000000) * (u * r) +
      (366454459 / 7360000000) * (u * s) +
      (29282012919 / 588800000000) * r ^ 2 +
      (35202302019 / 294400000000) * (r * s) +
      (35201397519 / 588800000000) * s ^ 2 := by
    have h1 : 0 ≤ (3570199 / 368000000) * u ^ 2 +
        (393878559 / 7360000000) * (u * r) +
        (366454459 / 7360000000) * (u * s) +
        (35202302019 / 294400000000) * (r * s) := by positivity
    have h2 : (1 / 25 : ℝ) * (r ^ 2 + s ^ 2) ≤
        (29282012919 / 588800000000) * r ^ 2 +
        (35201397519 / 588800000000) * s ^ 2 := by
      nlinarith [sq_nonneg r, sq_nonneg s]
    linarith
  linarith

private instance instNonemptyUnitCircleCycle (q : ℕ) : Nonempty (UnitCircleCycle q) :=
  ⟨equatorialCycleEquiv q 0 one_pos ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩⟩

/-- Shared glued-potential moment bound for `q ≥ 81`, bounding the midpoint concentration moment
`∑_y η(y) * g_q(y)` in terms of `dist μ₀ η ^ 2`, `dist η μ₁ ^ 2`, `-θ₀ ^ 2 / 4`, and `δ > 0`. -/
private theorem large_q_glued_moment_le {q : ℕ} (hq81 : 81 ≤ q)
    (hS_ne : (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)).Nonempty)
    (hm_lt : q / 2 - 2 * (q / 40 + 1) < 2 * eqCycleHalfCard q)
    (η : TauCeti.WassersteinSpace 2 (UnitCircleCycle q)) {δ : ℝ} (hδ : 0 < δ) :
    let k_h : ℕ := q / 40 + 1
    let a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
    let m_half : ℕ := q / 2 - 2 * k_h
    let θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
    let S : Finset ℤ := Finset.Icc (-(k_h : ℤ)) (k_h : ℤ)
    let φ₀ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q s
    let φ₁ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q ((2 * m_half : ℕ) + s)
    let e := equatorialCycleEquiv q 0 one_pos
    let y_mid := e ⟨m_half, hm_lt⟩
    let g_q : UnitCircleCycle q → ℝ := fun y ↦
      if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2 else 9 / 20
    ∑ y : UnitCircleCycle q,
        (((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q)) {y}).toReal *
          g_q y ≤
      (1 / 2) * dist (uniformFinsetWS S hS_ne φ₀) η ^ 2 +
        (1 / 2) * dist η (uniformFinsetWS S hS_ne φ₁) ^ 2 - θ₀ ^ 2 / 4 + δ := by
  dsimp only
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  set θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
  let S : Finset ℤ := Finset.Icc (-(k_h : ℤ)) (k_h : ℤ)
  let φ₀ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q s
  let φ₁ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q ((2 * m_half : ℕ) + s)
  have hinj₀ : ∀ a ∈ S, ∀ b ∈ S, φ₀ a = φ₀ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    exact unitCircleIntPoint_inj_of_abs_sub_lt (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
  have hinj₁ : ∀ a ∈ S, ∀ b ∈ S, φ₁ a = φ₁ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    have h1 := unitCircleIntPoint_inj_of_abs_sub_lt
      (z₁ := (2 * m_half : ℕ) + a) (z₂ := (2 * m_half : ℕ) + b)
      (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
    omega
  obtain ⟨_, hsupp₀, hsum_f₀, _⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₀) (φ₁ := φ₁) hinj₀
  obtain ⟨_, hsupp₁, hsum_f₁, _⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₁) (φ₁ := φ₀) hinj₁
  let μ₀ := uniformFinsetWS S hS_ne φ₀
  let μ₁ := uniformFinsetWS S hS_ne φ₁
  set ν₀ := ((μ₀ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  set ν₁ := ((μ₁ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  let ang₀ : UnitCircleCycle q → ℝ := fun x ↦
    if hx : ∃ s ∈ S, x = φ₀ s then ((Classical.choose hx : ℤ) : ℝ) * Real.pi / (q : ℝ) else 0
  let ang₁ : UnitCircleCycle q → ℝ := fun z ↦
    if hz : ∃ s ∈ S, z = φ₁ s then ((Classical.choose hz : ℤ) : ℝ) * Real.pi / (q : ℝ) else 0
  have hang₀_eq : ∀ s ∈ S, ang₀ (φ₀ s) = (s : ℝ) * Real.pi / (q : ℝ) := fun s hs ↦ by
    have hex : ∃ t ∈ S, φ₀ s = φ₀ t := ⟨s, hs, rfl⟩
    dsimp only [ang₀]; rw [dite_eq_left hex]
    obtain ⟨ht, heq⟩ := Classical.choose_spec hex
    rw [(hinj₀ s hs _ ht heq).symm]
  have hang₁_eq : ∀ s ∈ S, ang₁ (φ₁ s) = (s : ℝ) * Real.pi / (q : ℝ) := fun s hs ↦ by
    have hex : ∃ t ∈ S, φ₁ s = φ₁ t := ⟨s, hs, rfl⟩
    dsimp only [ang₁]; rw [dite_eq_left hex]
    obtain ⟨ht, heq⟩ := Classical.choose_spec hex
    rw [(hinj₁ s hs _ ht heq).symm]
  have hmem_amax : ∀ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) ∈ Icc (-a_max) a_max := by
    intro s hs; simp only [S, Finset.mem_Icc] at hs
    have h1 : -(k_h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
    have h2 : (s : ℝ) ≤ (k_h : ℝ) := by exact_mod_cast hs.2
    dsimp only [a_max]
    exact ⟨by have hm := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) hq_pos.le
              rwa [neg_mul, neg_div] at hm,
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 Real.pi_pos.le) hq_pos.le⟩
  have hsum_symm_S : ∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) = 0 := by
    have hinv : ∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) =
        ∑ s ∈ S, ((-s : ℤ) : ℝ) * Real.pi / (q : ℝ) :=
      Finset.sum_bij (fun s _ ↦ -s)
        (fun s hs ↦ by simp only [S, Finset.mem_Icc] at hs ⊢; omega)
        (fun a _ b _ h ↦ neg_inj.mp h)
        (fun b hb ↦ ⟨-b, by simp only [S, Finset.mem_Icc] at hb ⊢; omega, neg_neg b⟩)
        (fun s _ ↦ by rw [neg_neg])
    have hneg : ∑ s ∈ S, ((-s : ℤ) : ℝ) * Real.pi / (q : ℝ) =
        -(∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    linarith
  have hexp_ang₀ : ∑ x : UnitCircleCycle q, (ν₀ {x}).toReal * ang₀ x = 0 := by
    rw [hsum_f₀, Finset.sum_congr rfl fun s hs ↦ hang₀_eq s hs, hsum_symm_S, mul_zero]
  have hexp_ang₁ : ∑ z : UnitCircleCycle q, (ν₁ {z}).toReal * ang₁ z = 0 := by
    rw [hsum_f₁, Finset.sum_congr rfl fun s hs ↦ hang₁_eq s hs, hsum_symm_S, mul_zero]
  let e := equatorialCycleEquiv q 0 one_pos
  let y_mid := e ⟨m_half, hm_lt⟩
  let g_q : UnitCircleCycle q → ℝ := fun y ↦
    if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2 else 9 / 20
  obtain ⟨π₁, hπ₁, hπ₁_sq⟩ := exists_finite_coupling_sq_sum_le μ₀ η hδ
  obtain ⟨π₂, hπ₂, hπ₂_sq⟩ := exists_finite_coupling_sq_sum_le η μ₁ hδ
  set ν_η := ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  let f₁ : UnitCircleCycle q → UnitCircleCycle q → ℝ :=
    fun x y ↦ (1 / 2) * dist x y ^ 2 + (θ₀ / 2) * ang₀ x
  let f₂ : UnitCircleCycle q → UnitCircleCycle q → ℝ :=
    fun y z ↦ (1 / 2) * dist y z ^ 2 - (θ₀ / 2) * ang₁ z
  have hpt_glue : ∀ x y z : UnitCircleCycle q, ν₀ {x} ≠ 0 → ν₁ {z} ≠ 0 →
      g_q y + θ₀ ^ 2 / 4 ≤ f₁ x y + f₂ y z := by
    intro x y z hx_nz hz_nz
    obtain ⟨s₁, hs₁, rfl⟩ := hsupp₀ x hx_nz
    obtain ⟨s₂, hs₂, rfl⟩ := hsupp₁ z hz_nz
    obtain ⟨j, rfl⟩ := e.surjective y
    have hineq := large_q_triple_potential_ineq hq81
      (hmem_amax s₁ hs₁) (hmem_amax s₂ hs₂) (unitCircleNet q j)
    have hq_cast : (eqCycleHalfCard q : ℝ) = (q : ℝ) := congrArg Nat.cast hq_eq
    have hd_ym : dist (e j) y_mid =
        dist (unitCircleNet q j) (circleParam ((m_half : ℝ) * Real.pi / (q : ℝ))) := by
      dsimp only [y_mid]
      rw [dist_equatorialCycleEquiv, one_mul, unitCircleNet_apply, hq_cast]
      congr 1; rw [unitCircleNet_apply, hq_cast]
    have hd_x : dist (φ₀ s₁) (e j) =
        dist (circleParam ((s₁ : ℝ) * Real.pi / (q : ℝ))) (unitCircleNet q j) := by
      dsimp only [φ₀]
      conv_lhs => rw [← e.apply_symm_apply (unitCircleIntPoint q s₁),
        dist_equatorialCycleEquiv, one_mul, unitCircleIntPoint_circleParam q s₁, hq_cast]
    have hd_z : dist (e j) (φ₁ s₂) =
        dist (unitCircleNet q j) (circleParam (θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ))) := by
      dsimp only [φ₁]
      conv_lhs => rw [← e.apply_symm_apply (unitCircleIntPoint q ((2 * m_half : ℕ) + s₂)),
        dist_equatorialCycleEquiv, one_mul,
        unitCircleIntPoint_circleParam q ((2 * m_half : ℕ) + s₂), hq_cast]
      congr 2; dsimp only [θ₀]; push_cast; field_simp [hq_pos.ne']
    dsimp only [g_q, f₁, f₂]
    rw [hang₀_eq s₁ hs₁, hang₁_eq s₂ hs₂, hd_ym, hd_x, hd_z]
    exact hineq
  have hglued := finite_glued_potential_sum_le hπ₁ hπ₂ hpt_glue
  obtain ⟨hπ₁_fst, _, _⟩ := coupling_marginal_sums hπ₁
  obtain ⟨_, hπ₂_snd, _⟩ := coupling_marginal_sums hπ₂
  have hπ₁_ang : ∑ z : UnitCircleCycle q × UnitCircleCycle q, (π₁ {z}).toReal * ang₀ z.1 = 0 :=
    (hπ₁_fst ang₀).trans hexp_ang₀
  have hπ₂_ang : ∑ w : UnitCircleCycle q × UnitCircleCycle q, (π₂ {w}).toReal * ang₁ w.2 = 0 :=
    (hπ₂_snd ang₁).trans hexp_ang₁
  have hη_prob : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal = 1 := by
    have hu : ∑ y : UnitCircleCycle q, ν_η {y} = 1 := by
      rw [← measure_biUnion_finset (μ := ν_η) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
      have : (⋃ y ∈ (Finset.univ : Finset (UnitCircleCycle q)), ({y} : Set _)) = Set.univ := by
        ext y
        exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ Set.mem_iUnion₂.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top ν_η {y}, hu, ENNReal.toReal_one]
  have hlhs_glued : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * (g_q y + θ₀ ^ 2 / 4) =
      (∑ y, (ν_η {y}).toReal * g_q y) + θ₀ ^ 2 / 4 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hη_prob, one_mul]
  have hrhs1 : ∑ z : UnitCircleCycle q × UnitCircleCycle q, (π₁ {z}).toReal * f₁ z.1 z.2 =
      (1 / 2) * ∑ z, (π₁ {z}).toReal * dist z.1 z.2 ^ 2 := by
    have : ∑ z, (π₁ {z}).toReal * f₁ z.1 z.2 =
        (1 / 2) * (∑ z, (π₁ {z}).toReal * dist z.1 z.2 ^ 2) +
          (θ₀ / 2) * (∑ z, (π₁ {z}).toReal * ang₀ z.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by dsimp only [f₁]; ring
    rw [this, hπ₁_ang, mul_zero, add_zero]
  have hrhs2 : ∑ w : UnitCircleCycle q × UnitCircleCycle q, (π₂ {w}).toReal * f₂ w.1 w.2 =
      (1 / 2) * ∑ w, (π₂ {w}).toReal * dist w.1 w.2 ^ 2 := by
    have : ∑ w, (π₂ {w}).toReal * f₂ w.1 w.2 =
        (1 / 2) * (∑ w, (π₂ {w}).toReal * dist w.1 w.2 ^ 2) -
          (θ₀ / 2) * (∑ w, (π₂ {w}).toReal * ang₁ w.2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [f₂]; ring
    rw [this, hπ₂_ang, mul_zero, sub_zero]
  linarith [hglued, hlhs_glued, hrhs1, hrhs2, hπ₁_sq, hπ₂_sq]

/-- Tangent-line Rényi-2 upper bound `-√M₀ / √(cos u₀)` for the `q ≥ 81` equatorial test pair. -/
private theorem large_q_renyi_two_tangent_bound {q : ℕ} (hq81 : 81 ≤ q)
    {h : ℝ} (hh : h ∈ Ioo 0 (Real.pi / 60))
    (hS_ne : (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)).Nonempty)
    {q_c : Measure (UnitCircleCycle q × UnitCircleCycle q)}
    (hq_c : TauCeti.IsCoupling q_c
      ((uniformFinsetWS (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)) hS_ne
          (fun s ↦ unitCircleIntPoint q s) : ProbabilityMeasure (UnitCircleCycle q)) :
        Measure (UnitCircleCycle q))
      ((uniformFinsetWS (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)) hS_ne
          (fun s ↦ unitCircleIntPoint q ((2 * (q / 2 - 2 * (q / 40 + 1)) : ℕ) + s)) :
          ProbabilityMeasure (UnitCircleCycle q)) :
        Measure (UnitCircleCycle q)))
    {ν_η : Measure (UnitCircleCycle q)}
    (hS2 : TauCeti.renyiEntropy 2 (unitEquatorialCycle q).reference ν_η ≤
      -((∫⁻ w : UnitCircleCycle q × UnitCircleCycle q,
          TauCeti.distortionTau 1 2 (1 - 1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
              (((uniformFinsetWS (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)) hS_ne
                  (fun s ↦ unitCircleIntPoint q s) : ProbabilityMeasure (UnitCircleCycle q)) :
                Measure (UnitCircleCycle q)).rnDeriv (unitEquatorialCycle q).reference w.1) ^
                (-(2 : ℝ)⁻¹) +
            TauCeti.distortionTau 1 2 (1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
              (((uniformFinsetWS (Finset.Icc (-((q / 40 + 1 : ℕ) : ℤ)) ((q / 40 + 1 : ℕ) : ℤ)) hS_ne
                  (fun s ↦ unitCircleIntPoint q ((2 * (q / 2 - 2 * (q / 40 + 1)) : ℕ) + s)) :
                  ProbabilityMeasure (UnitCircleCycle q)) :
                Measure (UnitCircleCycle q)).rnDeriv (unitEquatorialCycle q).reference w.2) ^
                (-(2 : ℝ)⁻¹) ∂q_c) : EReal)) :
    let k_h : ℕ := q / 40 + 1
    let m_half : ℕ := q / 2 - 2 * k_h
    let θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
    let M₀ : ℝ := (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))
    let u₀ : ℝ := (θ₀ - h) / 2
    let R := Real.sqrt M₀ / Real.sqrt (Real.cos u₀)
    TauCeti.renyiEntropy 2 (unitEquatorialCycle q).reference ν_η ≤
      -((ENNReal.ofReal R : ℝ≥0∞) : EReal) := by
  dsimp only
  obtain ⟨hh1, hh2⟩ := hh
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  let M := unitEquatorialCycle q
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  set θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
  have hkh_le : 80 * k_h < 3 * q := by omega
  have hamax_pos : 0 < a_max := by dsimp only [a_max]; positivity
  have hamax_lt : a_max < 3 * Real.pi / 80 := by
    dsimp only [a_max]; rw [div_lt_iff₀ hq_pos]
    have hkr : 80 * (k_h : ℝ) < 3 * (q : ℝ) := by exact_mod_cast hkh_le
    have hm := mul_lt_mul_of_pos_right hkr Real.pi_pos
    linarith
  have hθ₀_le : θ₀ ≤ Real.pi - 4 * a_max := by
    dsimp only [θ₀, a_max]; rw [div_le_iff₀ hq_pos]
    have hr : ((2 * m_half : ℕ) : ℝ) ≤ (q : ℝ) - 4 * (k_h : ℝ) := by
      exact_mod_cast (by omega : (2 * m_half : ℤ) ≤ (q : ℤ) - 4 * (k_h : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - 4 * (k_h : ℝ)) * Real.pi =
        (Real.pi - 4 * ((k_h : ℝ) * Real.pi / (q : ℝ))) * (q : ℝ) := by field_simp [hq_pos.ne']
    linarith
  have hθ₀_ge : Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) ≤ θ₀ := by
    dsimp only [θ₀]; rw [le_div_iff₀ hq_pos]
    have hr : (q : ℝ) - (4 * (k_h : ℝ) + 1) ≤ ((2 * m_half : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (q : ℤ) - (4 * (k_h : ℤ) + 1) ≤ (2 * m_half : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - (4 * (k_h : ℝ) + 1)) * Real.pi =
        (Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ)) * (q : ℝ) := by
      field_simp [hq_pos.ne']
    linarith
  let S : Finset ℤ := Finset.Icc (-(k_h : ℤ)) (k_h : ℤ)
  have hS_card : S.card = 2 * k_h + 1 := by dsimp only [S]; rw [Int.card_Icc]; omega
  let φ₀ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q s
  let φ₁ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q ((2 * m_half : ℕ) + s)
  have hinj₀ : ∀ a ∈ S, ∀ b ∈ S, φ₀ a = φ₀ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    exact unitCircleIntPoint_inj_of_abs_sub_lt (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
  have hinj₁ : ∀ a ∈ S, ∀ b ∈ S, φ₁ a = φ₁ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    have h1 := unitCircleIntPoint_inj_of_abs_sub_lt
      (z₁ := (2 * m_half : ℕ) + a) (z₂ := (2 * m_half : ℕ) + b)
      (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
    omega
  obtain ⟨happly₀, hsupp₀, hsum_f₀, _⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₀) (φ₁ := φ₁) hinj₀
  obtain ⟨happly₁, hsupp₁, hsum_f₁, _⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₁) (φ₁ := φ₀) hinj₁
  let μ₀ := uniformFinsetWS S hS_ne φ₀
  let μ₁ := uniformFinsetWS S hS_ne φ₁
  set ν₀ := ((μ₀ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  set ν₁ := ((μ₁ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
    rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  obtain ⟨_, hrn₀, _, _⟩ := finite_discrete_entropies M.reference ν₀ hm_pos
  obtain ⟨_, hrn₁, _, _⟩ := finite_discrete_entropies M.reference ν₁ hm_pos
  have : IsProbabilityMeasure q_c := hq_c.isProbabilityMeasure
  let ang₀ : UnitCircleCycle q → ℝ := fun x ↦
    if hx : ∃ s ∈ S, x = φ₀ s then ((Classical.choose hx : ℤ) : ℝ) * Real.pi / (q : ℝ) else 0
  let ang₁ : UnitCircleCycle q → ℝ := fun z ↦
    if hz : ∃ s ∈ S, z = φ₁ s then ((Classical.choose hz : ℤ) : ℝ) * Real.pi / (q : ℝ) else 0
  have hang₀_eq : ∀ s ∈ S, ang₀ (φ₀ s) = (s : ℝ) * Real.pi / (q : ℝ) := fun s hs ↦ by
    have hex : ∃ t ∈ S, φ₀ s = φ₀ t := ⟨s, hs, rfl⟩
    dsimp only [ang₀]; rw [dite_eq_left hex]
    obtain ⟨ht, heq⟩ := Classical.choose_spec hex
    rw [(hinj₀ s hs _ ht heq).symm]
  have hang₁_eq : ∀ s ∈ S, ang₁ (φ₁ s) = (s : ℝ) * Real.pi / (q : ℝ) := fun s hs ↦ by
    have hex : ∃ t ∈ S, φ₁ s = φ₁ t := ⟨s, hs, rfl⟩
    dsimp only [ang₁]; rw [dite_eq_left hex]
    obtain ⟨ht, heq⟩ := Classical.choose_spec hex
    rw [(hinj₁ s hs _ ht heq).symm]
  have hmem_amax : ∀ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) ∈ Icc (-a_max) a_max := by
    intro s hs; simp only [S, Finset.mem_Icc] at hs
    have h1 : -(k_h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
    have h2 : (s : ℝ) ≤ (k_h : ℝ) := by exact_mod_cast hs.2
    dsimp only [a_max]
    exact ⟨by have hm := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) hq_pos.le
              rwa [neg_mul, neg_div] at hm,
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 Real.pi_pos.le) hq_pos.le⟩
  have hsum_symm_S : ∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) = 0 := by
    have hinv : ∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) =
        ∑ s ∈ S, ((-s : ℤ) : ℝ) * Real.pi / (q : ℝ) :=
      Finset.sum_bij (fun s _ ↦ -s)
        (fun s hs ↦ by simp only [S, Finset.mem_Icc] at hs ⊢; omega)
        (fun a _ b _ h ↦ neg_inj.mp h)
        (fun b hb ↦ ⟨-b, by simp only [S, Finset.mem_Icc] at hb ⊢; omega, neg_neg b⟩)
        (fun s _ ↦ by rw [neg_neg])
    have hneg_sum : ∑ s ∈ S, ((-s : ℤ) : ℝ) * Real.pi / (q : ℝ) =
        -(∑ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    linarith
  have hexp_ang₀ : ∑ x : UnitCircleCycle q, (ν₀ {x}).toReal * ang₀ x = 0 := by
    rw [hsum_f₀, Finset.sum_congr rfl fun s hs ↦ hang₀_eq s hs, hsum_symm_S, mul_zero]
  have hexp_ang₁ : ∑ z : UnitCircleCycle q, (ν₁ {z}).toReal * ang₁ z = 0 := by
    rw [hsum_f₁, Finset.sum_congr rfl fun s hs ↦ hang₁_eq s hs, hsum_symm_S, mul_zero]
  let M₀ : ℝ := (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  let u₀ : ℝ := (θ₀ - h) / 2
  have h41_pi : (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) < Real.pi / 4 := by
    rw [div_lt_iff₀ hq_pos]
    have h4k : 4 * (4 * (k_h : ℝ) + 1) < (q : ℝ) := by
      exact_mod_cast (by omega : 4 * (4 * (k_h : ℤ) + 1) < q)
    have hm := mul_lt_mul_of_pos_right h4k Real.pi_pos
    linarith
  have hu₀_mem : u₀ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp only [u₀]; linarith [hθ₀_ge, h41_pi, hh2, Real.pi_pos],
     by dsimp only [u₀]; linarith [hθ₀_le, hamax_pos]⟩
  let R := Real.sqrt M₀ / Real.sqrt (Real.cos u₀)
  refine hS2.trans (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_))
  rw [lintegral_fintype]
  let slope_c : ℝ := (1 / 2) * Real.sin u₀ / (Real.cos u₀ * Real.sqrt (Real.cos u₀))
  obtain ⟨hq_fst_marg, hq_snd_marg, hq_supp⟩ := coupling_marginal_sums hq_c
  have hq_prob : ∑ w : UnitCircleCycle q × UnitCircleCycle q, (q_c {w}).toReal = 1 := by
    have h1 := hq_fst_marg (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]
    have h2 := hsum_f₀ (fun _ ↦ 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h2
    dsimp only [ν₀] at h2
    rw [h2]
    have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    exact one_div_mul_cancel hSc.ne'
  have hterm_ge : ∀ w : UnitCircleCycle q × UnitCircleCycle q,
      ENNReal.ofReal
        ((q_c {w}).toReal *
          (R + Real.sqrt M₀ * slope_c * ((ang₁ w.2 - ang₀ w.1) / 2))) ≤
        (TauCeti.distortionTau 1 2 (1 - 1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
            (ν₀.rnDeriv M.reference w.1) ^ (-(2 : ℝ)⁻¹) +
          TauCeti.distortionTau 1 2 (1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
            (ν₁.rnDeriv M.reference w.2) ^ (-(2 : ℝ)⁻¹)) * q_c {w} := by
    intro ⟨x, z⟩
    by_cases hqw0 : q_c {(x, z)} = 0
    · simp [hqw0]
    · obtain ⟨hx_nz, hz_nz⟩ := hq_supp x z hqw0
      obtain ⟨s₁, hs₁, rfl⟩ := hsupp₀ x hx_nz
      obtain ⟨s₂, hs₂, rfl⟩ := hsupp₁ z hz_nz
      have ha_mem : ang₀ (φ₀ s₁) ∈ Icc (-a_max) a_max := by
        rw [hang₀_eq s₁ hs₁]; exact hmem_amax s₁ hs₁
      have hb_mem : ang₁ (φ₁ s₂) ∈ Icc (-a_max) a_max := by
        rw [hang₁_eq s₂ hs₂]; exact hmem_amax s₂ hs₂
      have hdxz : dist (φ₀ s₁) (φ₁ s₂) = θ₀ + ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁) := by
        rw [hang₀_eq s₁ hs₁, hang₁_eq s₂ hs₂]
        dsimp only [φ₀, φ₁]
        rw [dist_unitCircleIntPoint, hq_eq, dist_comm]
        have hdiff_eq : (((2 * m_half : ℕ) + s₂ : ℤ) : ℝ) * Real.pi / (q : ℝ) -
            (s₁ : ℝ) * Real.pi / (q : ℝ) =
            θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) := by
          dsimp only [θ₀]; push_cast; field_simp [hq_pos.ne']
        have hpos : 0 < θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) := by
          rw [← hang₀_eq s₁ hs₁, ← hang₁_eq s₂ hs₂]
          linarith [ha_mem.2, hb_mem.1, hθ₀_ge, h41_pi, hh2, hamax_lt, Real.pi_pos]
        have hle : θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) ≤ Real.pi := by
          rw [← hang₀_eq s₁ hs₁, ← hang₁_eq s₂ hs₂]
          linarith [ha_mem.1, hb_mem.2, hθ₀_le, hamax_pos]
        rw [dist_circleParam_eq_abs (by rw [hdiff_eq, abs_of_pos hpos]; exact hle),
          hdiff_eq, abs_of_pos hpos]
      have hθ_in : (θ₀ - h) + ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁) ∈ Ioo 0 Real.pi :=
        ⟨by linarith [ha_mem.2, hb_mem.1, hθ₀_ge, h41_pi, hh2, hamax_lt, Real.pi_pos],
         by linarith [ha_mem.1, hb_mem.2, hθ₀_le, hamax_pos, hh1]⟩
      have hθ_val : roughTheta 1 h (dist (φ₀ s₁) (φ₁ s₂)) =
          (θ₀ - h) + ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁) := by
        rw [hdxz, roughTheta_of_nonneg zero_le_one, max_eq_left (by linarith [hθ_in.1])]; ring
      have hrn0_val : (ν₀.rnDeriv M.reference (φ₀ s₁)) ^ (-(2 : ℝ)⁻¹) =
          ENNReal.ofReal (Real.sqrt M₀) := by
        rw [hrn₀ (φ₀ s₁), happly₀ s₁ hs₁, equatorialCycle_reference,
          equatorialCycleMeasure_singleton, hq_eq, hS_card, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one, ← ENNReal.ofReal_div_of_pos (by positivity),
          show (1 / (2 * (k_h : ℝ) + 1)) / (1 / (2 * (q : ℝ))) = M₀⁻¹ by
            dsimp only [M₀]; field_simp [hq_pos.ne'],
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hM₀_pos),
          Real.inv_rpow hM₀_pos.le, Real.rpow_neg hM₀_pos.le, inv_inv,
          show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hrn1_val : (ν₁.rnDeriv M.reference (φ₁ s₂)) ^ (-(2 : ℝ)⁻¹) =
          ENNReal.ofReal (Real.sqrt M₀) := by
        rw [hrn₁ (φ₁ s₂), happly₁ s₂ hs₂, equatorialCycle_reference,
          equatorialCycleMeasure_singleton, hq_eq, hS_card, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one, ← ENNReal.ofReal_div_of_pos (by positivity),
          show (1 / (2 * (k_h : ℝ) + 1)) / (1 / (2 * (q : ℝ))) = M₀⁻¹ by
            dsimp only [M₀]; field_simp [hq_pos.ne'],
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hM₀_pos),
          Real.inv_rpow hM₀_pos.le, Real.rpow_neg hM₀_pos.le, inv_inv,
          show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      dsimp only
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hθ_val, distortionTau_one_two_half hθ_in,
        hrn0_val, hrn1_val]
      let u_xz := ((θ₀ - h) + ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁)) / 2
      have hu_mem : u_xz ∈ Ioo 0 (Real.pi / 2) :=
        ⟨by dsimp only [u_xz]; linarith [hθ_in.1], by dsimp only [u_xz]; linarith [hθ_in.2]⟩
      have htan := cos_inv_sqrt_tangent_lower hu₀_mem hu_mem
      have hqw_real : q_c {(φ₀ s₁, φ₁ s₂)} = ENNReal.ofReal (q_c {(φ₀ s₁, φ₁ s₂)}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top q_c _)).symm
      conv_rhs =>
        rw [hqw_real, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul_tan := mul_le_mul_of_nonneg_left htan
        (mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (q_c {(φ₀ s₁, φ₁ s₂)}).toReal)
          (Real.sqrt_nonneg M₀))
      have hu_diff : u_xz - u₀ = (ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁)) / 2 := by
        dsimp only [u_xz, u₀]; ring
      have hrhs_simp :
          (1 / (2 * Real.sqrt (Real.cos u_xz)) * Real.sqrt M₀ +
            1 / (2 * Real.sqrt (Real.cos u_xz)) * Real.sqrt M₀) *
            (q_c {(φ₀ s₁, φ₁ s₂)}).toReal =
          ((q_c {(φ₀ s₁, φ₁ s₂)}).toReal * Real.sqrt M₀) *
            (1 / Real.sqrt (Real.cos u_xz)) := by
        dsimp only [u_xz]; ring
      have hlhs_simp :
          ((q_c {(φ₀ s₁, φ₁ s₂)}).toReal * Real.sqrt M₀) *
            (1 / Real.sqrt (Real.cos u₀) + slope_c * (u_xz - u₀)) =
          (q_c {(φ₀ s₁, φ₁ s₂)}).toReal *
            (R + Real.sqrt M₀ * slope_c * ((ang₁ (φ₁ s₂) - ang₀ (φ₀ s₁)) / 2)) := by
        rw [hu_diff]; dsimp only [R]; ring
      linarith only [hmul_tan, hrhs_simp, hlhs_simp]
  have hsum_real : ∑ w : UnitCircleCycle q × UnitCircleCycle q,
      (q_c {w}).toReal * (R + Real.sqrt M₀ * slope_c * ((ang₁ w.2 - ang₀ w.1) / 2)) = R := by
    have hexp_diff : ∑ w : UnitCircleCycle q × UnitCircleCycle q,
        (q_c {w}).toReal * (ang₁ w.2 - ang₀ w.1) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hq_snd_marg ang₁, hq_fst_marg ang₀]
      dsimp only [ν₀, ν₁] at hexp_ang₀ hexp_ang₁
      rw [hexp_ang₁, hexp_ang₀, sub_self]
    calc ∑ w, (q_c {w}).toReal * (R + Real.sqrt M₀ * slope_c * ((ang₁ w.2 - ang₀ w.1) / 2))
        = R * (∑ w, (q_c {w}).toReal) +
            (Real.sqrt M₀ * slope_c / 2) * ∑ w, (q_c {w}).toReal * (ang₁ w.2 - ang₀ w.1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = R := by rw [hq_prob, hexp_diff]; ring
  calc ENNReal.ofReal R
      = ENNReal.ofReal (∑ w, (q_c {w}).toReal *
          (R + Real.sqrt M₀ * slope_c * ((ang₁ w.2 - ang₀ w.1) / 2))) := by
        rw [hsum_real]
    _ ≤ ∑ w, ENNReal.ofReal ((q_c {w}).toReal *
          (R + Real.sqrt M₀ * slope_c * ((ang₁ w.2 - ang₀ w.1) / 2))) :=
        ennreal_ofReal_sum_le Finset.univ _
    _ ≤ ∑ w, (TauCeti.distortionTau 1 2 (1 - 1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
            (ν₀.rnDeriv M.reference w.1) ^ (-(2 : ℝ)⁻¹) +
          TauCeti.distortionTau 1 2 (1 / 2) (roughTheta 1 h (dist w.1 w.2)) *
            (ν₁.rnDeriv M.reference w.2) ^ (-(2 : ℝ)⁻¹)) * q_c {w} :=
        Finset.sum_le_sum fun w _ ↦ hterm_ge w

/-- Regime 2 (`q ≥ 81`, `0 < h < π / 60`, `c = 1 / 100`, `L1292–1296`). -/
private theorem unitEquatorialCycle_not_roughCDs_large_q {q : ℕ} (hq81 : 81 ≤ q)
    {h : ℝ} (hh : h ∈ Ioo 0 (Real.pi / 60)) :
    ¬ RoughCDs (unitEquatorialCycle q) h 1 2 := by
  intro hCDs
  obtain ⟨hh1, hh2⟩ := hh
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  let M := unitEquatorialCycle q
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  set θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
  have hamax_pos : 0 < a_max := by dsimp only [a_max]; positivity
  have hθ₀_le : θ₀ ≤ Real.pi - 4 * a_max := by
    dsimp only [θ₀, a_max]; rw [div_le_iff₀ hq_pos]
    have hr : ((2 * m_half : ℕ) : ℝ) ≤ (q : ℝ) - 4 * (k_h : ℝ) := by
      exact_mod_cast (by omega : (2 * m_half : ℤ) ≤ (q : ℤ) - 4 * (k_h : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - 4 * (k_h : ℝ)) * Real.pi =
        (Real.pi - 4 * ((k_h : ℝ) * Real.pi / (q : ℝ))) * (q : ℝ) := by field_simp [hq_pos.ne']
    linarith
  have hθ₀_ge : Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) ≤ θ₀ := by
    dsimp only [θ₀]; rw [le_div_iff₀ hq_pos]
    have hr : (q : ℝ) - (4 * (k_h : ℝ) + 1) ≤ ((2 * m_half : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (q : ℤ) - (4 * (k_h : ℤ) + 1) ≤ (2 * m_half : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - (4 * (k_h : ℝ) + 1)) * Real.pi =
        (Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ)) * (q : ℝ) := by
      field_simp [hq_pos.ne']
    linarith
  let S : Finset ℤ := Finset.Icc (-(k_h : ℤ)) (k_h : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let φ₀ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q s
  let φ₁ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q ((2 * m_half : ℕ) + s)
  have hinj₀ : ∀ a ∈ S, ∀ b ∈ S, φ₀ a = φ₀ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    exact unitCircleIntPoint_inj_of_abs_sub_lt (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
  obtain ⟨_, _, _, hdW_sq_le⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₀) (φ₁ := φ₁) hinj₀
  let μ₀ := uniformFinsetWS S hS_ne φ₀
  let μ₁ := uniformFinsetWS S hS_ne φ₁
  set ν₀ := ((μ₀ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  set ν₁ := ((μ₁ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  have hθ₀_pos : 0 < θ₀ := by
    have h2k : 2 * (4 * (k_h : ℝ) + 1) < (q : ℝ) := by
      exact_mod_cast (by omega : 2 * (4 * k_h + 1) < q)
    have h41 : (4 * (k_h : ℝ) + 1) / (q : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hq_pos]; linarith
    have hmul := mul_lt_mul_of_pos_right h41 Real.pi_pos
    have hexp : ((4 * (k_h : ℝ) + 1) / (q : ℝ)) * Real.pi =
        (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) := by ring
    linarith [Real.pi_pos]
  have hd_shift_s : ∀ s ∈ S, dist (φ₀ s) (φ₁ s) = θ₀ := fun s _ ↦ by
    dsimp only [φ₀, φ₁]
    rw [dist_unitCircleIntPoint, hq_eq, dist_comm, dist_circleParam_eq_abs]
    · have hrew : (((2 * m_half : ℕ) + s : ℤ) : ℝ) * Real.pi / (q : ℝ) -
          (s : ℝ) * Real.pi / (q : ℝ) = θ₀ := by
        dsimp only [θ₀]; push_cast; field_simp [hq_pos.ne']; ring
      rw [hrew, abs_of_pos hθ₀_pos]
    · have hrew : (((2 * m_half : ℕ) + s : ℤ) : ℝ) * Real.pi / (q : ℝ) -
          (s : ℝ) * Real.pi / (q : ℝ) = θ₀ := by
        dsimp only [θ₀]; push_cast; field_simp [hq_pos.ne']; ring
      rw [hrew, abs_of_pos hθ₀_pos]
      linarith [hθ₀_le, hamax_pos]
  have hdW01_sq : dist μ₀ μ₁ ^ 2 ≤ θ₀ ^ 2 := by
    refine hdW_sq_le.trans_eq ?_
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hd_shift_s s hs], Finset.sum_const, nsmul_eq_mul]
    have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    field_simp [hSc.ne']
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
    rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  obtain ⟨hac₀, _, _, _⟩ := finite_discrete_entropies M.reference ν₀ hm_pos
  obtain ⟨hac₁, _, _, _⟩ := finite_discrete_entropies M.reference ν₁ hm_pos
  obtain ⟨q_c, hq_c, hall⟩ := hCDs hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _))
  obtain ⟨η, _, _, hstrong, hS⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
  set ν_η := ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  let M₀ : ℝ := (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  let u₀ : ℝ := (θ₀ - h) / 2
  have h41_pi : (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) < Real.pi / 4 := by
    rw [div_lt_iff₀ hq_pos]
    have h4k : 4 * (4 * (k_h : ℝ) + 1) < (q : ℝ) := by
      exact_mod_cast (by omega : 4 * (4 * (k_h : ℤ) + 1) < q)
    have hm := mul_lt_mul_of_pos_right h4k Real.pi_pos
    linarith
  have hu₀_mem : u₀ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp only [u₀]; linarith [hθ₀_ge, h41_pi, hh2, Real.pi_pos],
     by dsimp only [u₀]; linarith [hθ₀_le, hamax_pos]⟩
  let R := Real.sqrt M₀ / Real.sqrt (Real.cos u₀)
  have hcos_u₀_pos : 0 < Real.cos u₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₀_mem.1, Real.pi_pos], hu₀_mem.2⟩
  have hS2_R : TauCeti.renyiEntropy 2 M.reference ν_η ≤ -((ENNReal.ofReal R : ℝ≥0∞) : EReal) :=
    large_q_renyi_two_tangent_bound hq81 ⟨hh1, hh2⟩ hS_ne hq_c (hS 2 le_rfl)
  have hm_lt : m_half < 2 * eqCycleHalfCard q := by omega
  let e := equatorialCycleEquiv q 0 one_pos
  let y_mid := e ⟨m_half, hm_lt⟩
  let g_q : UnitCircleCycle q → ℝ := fun y ↦
    if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2 else 9 / 20
  have hg_q_nn : ∀ y, 0 ≤ g_q y := fun y ↦ by dsimp only [g_q]; split_ifs <;> positivity
  set δ_err : ℝ := 1 / 100000
  have hglue_η : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y ≤
      (1 / 2) * dist μ₀ η ^ 2 + (1 / 2) * dist η μ₁ ^ 2 - θ₀ ^ 2 / 4 + δ_err :=
    large_q_glued_moment_le hq81 hS_ne hm_lt η (by norm_num : 0 < δ_err)
  have hsum_gq_le : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y ≤ h ^ 2 + δ_err := by
    unfold IsStrongRoughIntermediate at hstrong
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hstrong
    calc ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y
        ≤ (1 / 2 * dist μ₀ η ^ 2 + 1 / 2 * dist η μ₁ ^ 2) - θ₀ ^ 2 / 4 + δ_err := hglue_η
      _ ≤ (1 / 4 * dist μ₀ μ₁ ^ 2 + h ^ 2) - θ₀ ^ 2 / 4 + δ_err :=
          add_le_add (sub_le_sub hstrong le_rfl) le_rfl
      _ ≤ (1 / 4 * θ₀ ^ 2 + h ^ 2) - θ₀ ^ 2 / 4 + δ_err :=
          add_le_add (sub_le_sub
            (add_le_add (mul_le_mul_of_nonneg_left hdW01_sq (by norm_num)) le_rfl) le_rfl) le_rfl
      _ = h ^ 2 + δ_err := by ring
  set c : ℝ := 1 / 100
  have hc_pos : 0 < c := by norm_num [c]
  have hcs := renyi_two_cauchy_schwarz_unitEquatorial hq ν_η hg_q_nn hc_pos
    (by dsimp only [R]; positivity) hS2_R
  have hinv_bound : (1 / (2 * (q : ℝ))) * ∑ y : UnitCircleCycle q, 1 / (c + g_q y) ≤
      (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ) * c) +
        1 / (2 * Real.sqrt c) + 1 / (2 * (c + 9 / 20)) :=
    large_q_inv_sum_bound hq81
  have hsqrt_c : Real.sqrt c = 1 / 10 := by
    dsimp only [c]; rw [show (1 : ℝ) / 100 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_sq_ge : 2 * M₀ / ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h) ≤ R ^ 2 := by
    have hR2 : R ^ 2 = M₀ / Real.cos u₀ := by
      dsimp only [R]; rw [div_pow, Real.sq_sqrt hM₀_pos.le, Real.sq_sqrt hcos_u₀_pos.le]
    rw [hR2]
    have hcos_sin : Real.cos u₀ = Real.sin ((Real.pi - θ₀ + h) / 2) := by
      rw [show u₀ = Real.pi / 2 - (Real.pi - θ₀ + h) / 2 by dsimp only [u₀]; ring,
        Real.cos_pi_div_two_sub]
    have hsin_le : Real.sin ((Real.pi - θ₀ + h) / 2) ≤ (Real.pi - θ₀ + h) / 2 :=
      Real.sin_le (by linarith only [hθ₀_le, hamax_pos, hh1])
    have hcos_le : Real.cos u₀ ≤ ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h) / 2 := by
      rw [hcos_sin]; linarith only [hsin_le, hθ₀_ge]
    have hden_pos : 0 < (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h := by positivity
    calc 2 * M₀ / ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h)
        = M₀ / (((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h) / 2) := by
          field_simp [hden_pos.ne']
      _ ≤ M₀ / Real.cos u₀ := div_le_div_of_nonneg_left hM₀_pos.le hcos_u₀_pos hcos_le
  have hh_hi : h < 21 / 400 := by linarith only [hh2, hpi_lt]
  have hfac_lt : c + h ^ 2 + δ_err < 1277 / 100000 := by
    have hsq_hi : h ^ 2 < 441 / 160000 := by
      have hp := pow_lt_pow_left₀ hh_hi hh1.le (by decide : 2 ≠ 0)
      norm_num at hp; exact hp
    dsimp only [c, δ_err]; linarith only [hsq_hi]
  have hinv_simp : (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ) * c) +
      1 / (2 * Real.sqrt c) + 1 / (2 * (c + 9 / 20)) =
      (100 * (k_h : ℝ) + 50) / (q : ℝ) + 140 / 23 := by
    rw [hsqrt_c]; dsimp only [c]; field_simp [hq_pos.ne']; ring
  have hlhs_chain : R ^ 2 ≤
      (1277 / 100000) * ((100 * (k_h : ℝ) + 50) / (q : ℝ) + 140 / 23) := by
    have h1 : c + ∑ y, (ν_η {y}).toReal * g_q y ≤ 1277 / 100000 :=
      (add_le_add le_rfl hsum_gq_le).trans ((add_assoc c (h ^ 2) δ_err).symm.trans_le hfac_lt.le)
    have h2 : (1 / (2 * (q : ℝ))) * ∑ y, 1 / (c + g_q y) ≤
        (100 * (k_h : ℝ) + 50) / (q : ℝ) + 140 / 23 := by
      linarith only [hinv_bound, hinv_simp]
    refine hcs.trans (mul_le_mul h1 h2
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by norm_num))
  have hden_ub : (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h <
      (63 * (k_h : ℝ) + 63 / 4) / (5 * (q : ℝ)) + 21 / 400 := by
    have hm := mul_lt_mul_of_pos_left hpi_lt (by positivity : 0 < 4 * (k_h : ℝ) + 1)
    have hdiv := div_lt_div_of_pos_right hm hq_pos
    have hexp : (4 * (k_h : ℝ) + 1) * (315 / 100) / (q : ℝ) =
        (63 * (k_h : ℝ) + 63 / 4) / (5 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
    linarith only [hdiv, hexp, hh_hi]
  have hden_pos : 0 < (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h := by positivity
  have hkh_lo : (q : ℝ) < 40 * (k_h : ℝ) := by
    exact_mod_cast (by omega : q < 40 * (q / 40 + 1))
  have hkh_hi : 40 * (k_h : ℝ) ≤ (q : ℝ) + 40 := by
    exact_mod_cast (by omega : 40 * (q / 40 + 1) ≤ q + 40)
  have hq81_r : (81 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq81
  have hpoly_lt := large_q_rational_margin hq81_r hkh_lo.le hkh_hi
  have hq_sq_pos : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hmul_q2 :
      (R ^ 2 * ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h)) * (q : ℝ) ^ 2 <
      (2 * M₀) * (q : ℝ) ^ 2 := by
    have hlhs_le : R ^ 2 * ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h) ≤
        ((1277 / 100000) * ((100 * (k_h : ℝ) + 50) / (q : ℝ) + 140 / 23)) *
          ((63 * (k_h : ℝ) + 63 / 4) / (5 * (q : ℝ)) + 21 / 400) :=
      mul_le_mul hlhs_chain hden_ub.le hden_pos.le (by positivity)
    have hmul_le := mul_le_mul_of_nonneg_right hlhs_le hq_sq_pos.le
    have hrew1 : (((1277 / 100000) * ((100 * (k_h : ℝ) + 50) / (q : ℝ) + 140 / 23)) *
        ((63 * (k_h : ℝ) + 63 / 4) / (5 * (q : ℝ)) + 21 / 400)) * (q : ℝ) ^ 2 =
        ((1277 / 100000) * ((100 * (k_h : ℝ) + 50) + (140 / 23) * (q : ℝ))) *
          ((63 * (k_h : ℝ) + 63 / 4) / 5 + (21 / 400) * (q : ℝ)) := by
      field_simp [hq_pos.ne']
    have hrew2 : (2 * M₀) * (q : ℝ) ^ 2 = (2 * (k_h : ℝ) + 1) * (q : ℝ) := by
      dsimp only [M₀]; field_simp [hq_pos.ne']
    linarith only [hmul_le, hrew1, hrew2, hpoly_lt]
  have hge_2M₀ : 2 * M₀ ≤ R ^ 2 * ((4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + h) :=
    (div_le_iff₀ hden_pos).mp hR_sq_ge
  have hge_q2 := mul_le_mul_of_nonneg_right hge_2M₀ hq_sq_pos.le
  linarith only [hmul_q2, hge_q2]

/-- **Part (5b) Strong & Weak Uniform Rough-CD Failure Across All $E_{2q}$ (`L1271, L1288–1297`)**:
for every $q \ge 1$:
* $E_{2q}$ fails strong $h\text{-}\mathsf{CD}^s(1 / r_{\mathrm{mid}}^2, 2)$ for all
  $0 < h < \frac{\pi}{60} r_{\mathrm{mid}}$ (and all $0 < h < \frac{\pi}{12} r_{\mathrm{mid}}$ when
  $1 \le q \le 8$);
* $E_{2q}$ fails weak $h_0\text{-}\mathsf{CD}(1 / r_{\mathrm{mid}}^2, 2)$ for all
  $0 \le h_0 < \frac{\pi}{7200} r_{\mathrm{mid}}$. -/
theorem equatorialCycle_all_not_roughCDs_and_roughCD {q : ℕ} (hq : 1 ≤ q)
    (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    (∀ h : ℝ, 0 < h → h < (Real.pi / 60) * r_mid →
      ¬ RoughCDs (equatorialCycle q c r_mid hr) h (1 / r_mid ^ 2) 2) ∧
    (q ≤ 8 → ∀ h : ℝ, 0 < h → h < (Real.pi / 12) * r_mid →
      ¬ RoughCDs (equatorialCycle q c r_mid hr) h (1 / r_mid ^ 2) 2) ∧
    (∀ h₀ : ℝ, 0 ≤ h₀ → h₀ < (Real.pi / 7200) * r_mid →
      ¬ RoughCD (equatorialCycle q c r_mid hr) h₀ (1 / r_mid ^ 2) 2) := by
  have hunit_60 : ∀ {h' : ℝ}, h' ∈ Ioo 0 (Real.pi / 60) →
      ¬ RoughCDs (unitEquatorialCycle q) h' 1 2 := by
    intro h' hh'
    rcases le_or_gt q 80 with hle | hgt
    · exact (unitEquatorialCycle_not_roughCDs_small_q hq).2 hle h' hh'
    · exact unitEquatorialCycle_not_roughCDs_large_q (by omega) hh'
  have hs60 : ∀ h : ℝ, 0 < h → h < (Real.pi / 60) * r_mid →
      ¬ RoughCDs (equatorialCycle q c r_mid hr) h (1 / r_mid ^ 2) 2 := by
    intro h hh0 hhlt hCDs
    have h1 := (equatorialScaleEquiv q c hr).symm.roughCDs hh0.le (by positivity) one_le_two hCDs
    have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    have hh_eq : r_mid⁻¹ * h = h / r_mid := inv_mul_eq_div r_mid h
    rw [hK, hh_eq] at h1
    exact hunit_60 ⟨div_pos hh0 hr, (div_lt_iff₀ hr).mpr hhlt⟩ h1
  have hs12 : q ≤ 8 → ∀ h : ℝ, 0 < h → h < (Real.pi / 12) * r_mid →
      ¬ RoughCDs (equatorialCycle q c r_mid hr) h (1 / r_mid ^ 2) 2 := by
    intro hq8 h hh0 hhlt hCDs
    have h1 := (equatorialScaleEquiv q c hr).symm.roughCDs hh0.le (by positivity) one_le_two hCDs
    have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    have hh_eq : r_mid⁻¹ * h = h / r_mid := inv_mul_eq_div r_mid h
    rw [hK, hh_eq] at h1
    exact (unitEquatorialCycle_not_roughCDs_small_q hq).1 hq8 (h / r_mid)
      ⟨div_pos hh0 hr, (div_lt_iff₀ hr).mpr hhlt⟩ h1
  have hw7200 : ∀ h₀ : ℝ, 0 ≤ h₀ → h₀ < (Real.pi / 7200) * r_mid →
      ¬ RoughCD (equatorialCycle q c r_mid hr) h₀ (1 / r_mid ^ 2) 2 := by
    intro h₀ hh₀_nn hh₀_lt hCD
    -- Scale to `unitEquatorialCycle q`:
    have h1 := (equatorialScaleEquiv q c hr).symm.roughCD hh₀_nn (by positivity) one_le_two hCD
    have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    have hh_eq : r_mid⁻¹ * h₀ = h₀ / r_mid := inv_mul_eq_div r_mid h₀
    rw [hK, hh_eq] at h1
    set h₀' := h₀ / r_mid
    have hh₀'_nn : 0 ≤ h₀' := div_nonneg hh₀_nn hr.le
    have hh₀'_lt : h₀' < Real.pi / 7200 := (div_lt_iff₀ hr).mpr hh₀_lt
    have hdiam_le : Metric.diam (Set.univ : Set (UnitCircleCycle q)) ≤ Real.pi := by
      have hd := diam_support_equatorialCycle q 0 1 one_pos
      rw [support_equatorialCycle_eq_univ, mul_one] at hd
      exact hd.le
    have hs_up := roughCDs_of_roughCD_of_diam_le Real.pi_pos.le hh₀'_nn zero_le_one one_le_two
      hdiam_le h1
    rcases hh₀'_nn.eq_or_lt with hh0_zero | hh0_pos
    · -- `h₀' = 0`: `RoughCDs ... 0 1 2` contradicts `hunit_60` at `π / 120`? Wait: check if
      -- `RoughCDs ... 0 1 2` at `h' = 0` directly fails on `(y₀, y_q)` because
      -- `distortionTau 1 2 (1/2) π = ∞`!
      rw [← hh0_zero, mul_zero, Real.sqrt_zero] at hs_up
      have hweak0 : RoughCD (unitEquatorialCycle q) 0 1 2 :=
        roughCDs_implies_roughCD_same_scale le_rfl hs_up
      -- Test `dirac y₀` and `dirac y_q` at `t = 1/2, N' = 2`: `distortionTau 1 2 (1/2) π = ∞`!
      let M := unitEquatorialCycle q
      let e := equatorialCycleEquiv q 0 one_pos
      let y₀ := e ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩
      let y_q := e ⟨q, by have := eqCycleHalfCard_of_one_le hq; omega⟩
      have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
        rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
      obtain ⟨hac₀, hrn₀, _, _⟩ := finite_discrete_entropies M.reference
        ((diracWasserstein y₀ : ProbabilityMeasure (UnitCircleCycle q)) :
          Measure (UnitCircleCycle q)) hm_pos
      obtain ⟨hac₁, _, _, _⟩ := finite_discrete_entropies M.reference
        ((diracWasserstein y_q : ProbabilityMeasure (UnitCircleCycle q)) :
          Measure (UnitCircleCycle q)) hm_pos
      obtain ⟨q_c, hq_c, hall⟩ := hweak0 hac₀ hac₁
        (BoundedSpace.bounded_univ.subset (subset_univ _))
        (BoundedSpace.bounded_univ.subset (subset_univ _))
      obtain ⟨η, _, _, _, hS⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
      have hS2 := hS 2 le_rfl
      obtain ⟨_, _, hren_η, _⟩ := finite_discrete_entropies M.reference
        ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q)) hm_pos
      obtain ⟨hq_pair, hq_zero⟩ := isCoupling_dirac_dirac_apply_pair
        (by simpa [coe_diracWasserstein] using hq_c)
      rw [lintegral_fintype, Finset.sum_eq_single (y₀, y_q)
        (fun z _ hne ↦ by rw [hq_zero z hne, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), hq_pair, mul_one] at hS2
      have hd_yq : dist y₀ y_q = Real.pi := by
        have hmin_q : min q (2 * q - q) = q := by omega
        have h0 := (unitCircleCycle_dist_zero_and_antipode hq ⟨q, by
          have := eqCycleHalfCard_of_one_le hq; omega⟩).1
        dsimp only at h0
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
        rw [hmin_q] at h0; rw [h0]; field_simp [hq_pos.ne']
      have hrt0 : roughTheta 1 0 Real.pi = Real.pi := by
        rw [roughTheta_of_nonneg zero_le_one, sub_zero, max_eq_left Real.pi_pos.le]
      have htop : TauCeti.distortionTau 1 2 (1 / 2) Real.pi = ∞ :=
        TauCeti.distortionTau_eq_top_of_le one_lt_two (by linarith [sq_nonneg Real.pi])
      have hrn0_nz : (((diracWasserstein y₀ : ProbabilityMeasure (UnitCircleCycle q)) :
          Measure (UnitCircleCycle q)).rnDeriv M.reference y₀) ^ (-(2 : ℝ)⁻¹) ≠ 0 := by
        rw [hrn₀ y₀, coe_diracWasserstein, Measure.dirac_apply_of_mem (mem_singleton y₀),
          equatorialCycle_reference, equatorialCycleMeasure_singleton]
        have hqp : (0 : ℝ) < eqCycleHalfCard q := Nat.cast_pos.mpr (eqCycleHalfCard_pos q)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
      dsimp only at hS2
      rw [hd_yq, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hrt0, htop,
        ENNReal.top_mul hrn0_nz, top_add, hren_η two_pos,
        EReal.coe_ennreal_top, EReal.neg_top, EReal.coe_ennreal_ofReal, ← EReal.coe_neg] at hS2
      exact not_le_of_gt (EReal.bot_lt_coe _) hS2
    · -- `0 < h₀' < π / 7200`: `√(2 π h₀') < π / 60` (`v3_equatorial_weak_margin`):
      have hs_pos : 0 < Real.sqrt (2 * Real.pi * h₀') :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) hh0_pos)
      have hs_lt : Real.sqrt (2 * Real.pi * h₀') < Real.pi / 60 := by
        have hmargin := v3_equatorial_weak_margin
        have hsq_lt : 2 * Real.pi * h₀' < (Real.pi / 60) ^ 2 := by
          nlinarith [Real.pi_pos, hh₀'_lt, hmargin]
        exact (Real.sqrt_lt' (by positivity)).mpr hsq_lt
      exact hunit_60 ⟨hs_pos, hs_lt⟩ hs_up
  exact ⟨hs60, hs12, hw7200⟩

/-! ### 3.4 Vanishing-Scale `RoughCurv` Obstruction, Failure of $\mathsf{CD}(K, \infty)$ on $S^1$,
and Master Theorem `prop_equatorial_fixedKND_separation` (`L1265–1300`) -/

/-- Elementary Boltzmann entropy concentration lower bound on a finite probability space `(Y, m)`
for a subset `A : Finset Y` with mass `m_A > 0` and complement tail mass `τ < 1`. -/
private theorem boltzmann_concentration_lower_bound {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (m ν : Measure Y) [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    (hm_pos : ∀ y : Y, 0 < m {y}) (A : Finset Y)
    {m_A τ : ℝ} (hmA_pos : 0 < m_A)
    (hmA_eq : ∑ y ∈ A, (m {y}).toReal = m_A)
    (hτ_eq : ∑ y ∈ Finset.univ \ A, (ν {y}).toReal = τ)
    (hτ_lt : τ < 1) :
    (((1 - τ) * Real.log ((1 - τ) / m_A) - 2 * Real.sqrt τ : ℝ) : EReal) ≤
      TauCeti.boltzmannEntropy m ν := by
  obtain ⟨_, _, _, hboltz⟩ := finite_discrete_entropies m ν hm_pos
  rw [hboltz, EReal.coe_le_coe_iff]
  set Ac : Finset Y := Finset.univ \ A
  have hsplit : ∀ g : Y → ℝ, ∑ y : Y, g y = ∑ y ∈ A, g y + ∑ y ∈ Ac, g y := fun g ↦ by
    conv_lhs =>
      rw [← Finset.union_sdiff_of_subset (Finset.subset_univ A),
        Finset.sum_union disjoint_sdiff_self_right]
  have hprob_sum : ∀ μ : Measure Y, [IsProbabilityMeasure μ] → ∑ y : Y, (μ {y}).toReal = 1 := by
    intro μ _
    have hu : ∑ y : Y, μ {y} = 1 := by
      rw [← measure_biUnion_finset (μ := μ) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
      have : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by
        ext y
        exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ Set.mem_iUnion₂.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
      rw [this, measure_univ]
    rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top μ {y}, hu, ENNReal.toReal_one]
  have hν_A : ∑ y ∈ A, (ν {y}).toReal = 1 - τ := by
    have h1 := hprob_sum ν; rw [hsplit] at h1; dsimp only [Ac] at h1; linarith
  have hm_Ac_le : ∑ y ∈ Ac, (m {y}).toReal ≤ 1 := by
    have h1 := hprob_sum m; rw [hsplit] at h1
    have hnn : 0 ≤ ∑ y ∈ A, (m {y}).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  set c_A : ℝ := (1 - τ) / m_A
  have hc_A : 0 < c_A := div_pos (sub_pos.mpr hτ_lt) hmA_pos
  have hpt_A : ∀ u : ℝ, 0 ≤ u → u * Real.log c_A + u - c_A ≤ u * Real.log u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp; linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hc_A hu_pos)
      rw [Real.log_div hc_A.ne' hu_pos.ne'] at h1
      have hm := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have hdiv : u * (c_A / u - 1) = c_A - u := by field_simp [hu_pos.ne']
      linarith [mul_sub u (Real.log c_A) (Real.log u)]
  have hsum_A : (1 - τ) * Real.log c_A ≤
      ∑ y ∈ A, (m {y}).toReal *
        ((ν {y}).toReal / (m {y}).toReal * Real.log ((ν {y}).toReal / (m {y}).toReal)) := by
    have hterm : ∀ y ∈ A,
        (ν {y}).toReal * Real.log c_A + (ν {y}).toReal - (m {y}).toReal * c_A ≤
        (m {y}).toReal *
          ((ν {y}).toReal / (m {y}).toReal * Real.log ((ν {y}).toReal / (m {y}).toReal)) := by
      intro y _
      have hmy : 0 < (m {y}).toReal :=
        ENNReal.toReal_pos (hm_pos y).ne' (measure_ne_top m {y})
      have hm := mul_le_mul_of_nonneg_left
        (hpt_A ((ν {y}).toReal / (m {y}).toReal)
          (div_nonneg (ENNReal.toReal_nonneg : 0 ≤ (ν {y}).toReal) hmy.le)) hmy.le
      have hcanc : (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) = (ν {y}).toReal :=
        mul_div_cancel₀ _ hmy.ne'
      have hid : (m {y}).toReal *
          ((ν {y}).toReal / (m {y}).toReal * Real.log c_A +
            (ν {y}).toReal / (m {y}).toReal - c_A) =
          (ν {y}).toReal * Real.log c_A + (ν {y}).toReal - (m {y}).toReal * c_A := by
        calc (m {y}).toReal *
              ((ν {y}).toReal / (m {y}).toReal * Real.log c_A +
                (ν {y}).toReal / (m {y}).toReal - c_A)
            = ((m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal)) * Real.log c_A +
                (m {y}).toReal * ((ν {y}).toReal / (m {y}).toReal) -
                (m {y}).toReal * c_A := by ring
          _ = (ν {y}).toReal * Real.log c_A + (ν {y}).toReal - (m {y}).toReal * c_A := by
              rw [hcanc]
      linarith only [hm, hid]
    have hle := Finset.sum_le_sum hterm
    have hlhs : ∑ y ∈ A, ((ν {y}).toReal * Real.log c_A + (ν {y}).toReal -
        (m {y}).toReal * c_A) = (1 - τ) * Real.log c_A := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hν_A, hmA_eq]
      dsimp only [c_A]
      field_simp [hmA_pos.ne']
      ring
    linarith
  have hpt_Ac : ∀ u : ℝ, 0 ≤ u → -2 * Real.sqrt u ≤ u * Real.log u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp
    · have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsu)
      rw [Real.log_inv, Real.log_sqrt hu_pos.le] at h1
      have hm := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have hcanc : u * ((Real.sqrt u)⁻¹ - 1) = Real.sqrt u - u := by
        rw [mul_sub, mul_one]
        have hdiv : u * (Real.sqrt u)⁻¹ = Real.sqrt u :=
          mul_right_cancel₀ hsu.ne'
            (by rw [mul_assoc, inv_mul_cancel₀ hsu.ne', mul_one, Real.mul_self_sqrt hu_pos.le])
        rw [hdiv]
      linarith
  have hsum_Ac : -2 * Real.sqrt τ ≤
      ∑ y ∈ Ac, (m {y}).toReal *
        ((ν {y}).toReal / (m {y}).toReal * Real.log ((ν {y}).toReal / (m {y}).toReal)) := by
    have hterm : ∀ y ∈ Ac,
        -2 * (Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal) ≤
        (m {y}).toReal *
          ((ν {y}).toReal / (m {y}).toReal * Real.log ((ν {y}).toReal / (m {y}).toReal)) := by
      intro y _
      have hmy : 0 < (m {y}).toReal :=
        ENNReal.toReal_pos (hm_pos y).ne' (measure_ne_top m {y})
      have hm := mul_le_mul_of_nonneg_left
        (hpt_Ac ((ν {y}).toReal / (m {y}).toReal)
          (div_nonneg (ENNReal.toReal_nonneg : 0 ≤ (ν {y}).toReal) hmy.le)) hmy.le
      have hsq_id : (m {y}).toReal * (-2 * Real.sqrt ((ν {y}).toReal / (m {y}).toReal)) =
          -2 * (Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal) := by
        rw [Real.sqrt_div ENNReal.toReal_nonneg]
        have hsmy : (m {y}).toReal = Real.sqrt (m {y}).toReal * Real.sqrt (m {y}).toReal :=
          (Real.mul_self_sqrt hmy.le).symm
        conv_lhs => arg 1; rw [hsmy]
        field_simp [(Real.sqrt_pos.mpr hmy).ne']
      linarith
    have hle := Finset.sum_le_sum hterm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ac
      (fun y ↦ Real.sqrt (m {y}).toReal) (fun y ↦ Real.sqrt (ν {y}).toReal)
    have hsq_m : ∑ y ∈ Ac, Real.sqrt (m {y}).toReal ^ 2 = ∑ y ∈ Ac, (m {y}).toReal :=
      Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
    have hsq_ν : ∑ y ∈ Ac, Real.sqrt (ν {y}).toReal ^ 2 = τ :=
      (Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg).trans hτ_eq
    rw [hsq_m, hsq_ν] at hcs
    have hτ_nn : 0 ≤ τ := hτ_eq ▸ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hcs_τ : (∑ y ∈ Ac, Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal) ^ 2 ≤ τ :=
      hcs.trans (by nlinarith)
    have hsum_le_sqrt : ∑ y ∈ Ac, Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal ≤
        Real.sqrt τ := Real.le_sqrt_of_sq_le hcs_τ
    have hlhs : ∑ y ∈ Ac, (-2 * (Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal)) =
        -2 * ∑ y ∈ Ac, Real.sqrt (m {y}).toReal * Real.sqrt (ν {y}).toReal :=
      (Finset.mul_sum ..).symm
    linarith
  rw [hsplit]
  linarith

/-- Exact Boltzmann entropy `-Real.log (|S| / (2q))` of `uniformFinsetWS S hS φ` with respect to
the uniform reference measure on `unitEquatorialCycle q` (`1 ≤ q`). -/
private theorem boltzmannEntropy_uniformFinsetWS {q : ℕ} (hq : 1 ≤ q)
    (S : Finset ℤ) (hS : S.Nonempty) {φ : ℤ → UnitCircleCycle q}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b) :
    TauCeti.boltzmannEntropy (unitEquatorialCycle q).reference
      ((uniformFinsetWS S hS φ : ProbabilityMeasure (UnitCircleCycle q)) :
        Measure (UnitCircleCycle q)) =
      ((-Real.log ((S.card : ℝ) / (2 * (q : ℝ))) : ℝ) : EReal) := by
  let M := unitEquatorialCycle q
  set ν := ((uniformFinsetWS S hS φ : ProbabilityMeasure (UnitCircleCycle q)) :
    Measure (UnitCircleCycle q))
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hSc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
    rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  obtain ⟨_, _, _, hboltz⟩ := finite_discrete_entropies M.reference ν hm_pos
  obtain ⟨happly, hsupp, _, _⟩ := uniformFinsetWS_props S hS (φ₁ := φ) hinj
  rw [hboltz]
  congr 1
  classical
  have hsub : S.image φ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun y _ hy ↦ by
    have hz : ν {y} = 0 := by
      by_contra hnz
      obtain ⟨s, hs, rfl⟩ := hsupp y hnz
      exact hy (Finset.mem_image_of_mem φ hs)
    simp [hz])]
  rw [Finset.sum_image hinj]
  have hterm : ∀ s ∈ S,
      (M.reference {φ s}).toReal *
        ((ν {φ s}).toReal / (M.reference {φ s}).toReal *
          Real.log ((ν {φ s}).toReal / (M.reference {φ s}).toReal)) =
      (1 / (S.card : ℝ)) * (-Real.log ((S.card : ℝ) / (2 * (q : ℝ)))) := by
    intro s hs
    have hm_s : (M.reference {φ s}).toReal = 1 / (2 * (q : ℝ)) := by
      rw [equatorialCycle_reference, equatorialCycleMeasure_singleton, hq_eq,
        ENNReal.toReal_ofReal (by positivity)]
    have hν_s : (ν {φ s}).toReal = 1 / (S.card : ℝ) := by
      rw [happly s hs, ENNReal.toReal_ofReal (by positivity)]
    rw [hm_s, hν_s]
    have hrat : (1 / (S.card : ℝ)) / (1 / (2 * (q : ℝ))) =
        ((S.card : ℝ) / (2 * (q : ℝ)))⁻¹ := by
      field_simp [hq_pos.ne', hSc_pos.ne']
    rw [hrat, Real.log_inv]
    field_simp [hq_pos.ne', hSc_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  field_simp [hSc_pos.ne']

/-- Lower bound `B ≤ perturbedWassersteinPlus h ν₀ ν₁` on a finite metric space whenever every pair
`(x, z)` in the support product satisfies `B ≤ dist x z - h`. -/
private theorem le_perturbedWassersteinPlus_of_support_dist {Y : Type*} [Fintype Y]
    [MetricSpace Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {ν₀ ν₁ : Measure Y} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {h B : ℝ} (hB : 0 ≤ B)
    (hdist : ∀ x z : Y, ν₀ {x} ≠ 0 → ν₁ {z} ≠ 0 → B ≤ dist x z - h) :
    B ≤ perturbedWassersteinPlus h ν₀ ν₁ := by
  have hprob_sum_Y : ∀ (μ : Measure Y) [IsProbabilityMeasure μ], ∑ y : Y, μ {y} = 1 := by
    intro μ _
    rw [← measure_biUnion_finset (μ := μ) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    have : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by
      ext y
      exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ Set.mem_iUnion₂.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
    rw [this, measure_univ]
  have hprob_sum_prod :
      ∀ (μ : Measure (Y × Y)) [IsProbabilityMeasure μ], ∑ p : Y × Y, μ {p} = 1 := by
    intro μ _
    rw [← measure_biUnion_finset (μ := μ) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    have : (⋃ p ∈ (Finset.univ : Finset (Y × Y)), ({p} : Set (Y × Y))) = Set.univ := by
      ext p
      exact ⟨fun _ ↦ Set.mem_univ p, fun _ ↦ Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩
    rw [this, measure_univ]
  -- Independent product coupling witness so `perturbedWassersteinEDistPlus ≠ ∞`:
  let q_ind : Measure (Y × Y) := ∑ p : Y × Y, (ν₀ {p.1} * ν₁ {p.2}) • Measure.dirac p
  have hq_ind : TauCeti.IsCoupling q_ind ν₀ ν₁ := by
    refine ⟨Measure.ext_of_singleton fun x ↦ ?_, Measure.ext_of_singleton fun z ↦ ?_⟩
    · rw [Measure.fst_apply MeasurableSet.of_discrete,
        VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type]
      have hrow : ∀ a : Y,
          ∑ b : Y, ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.fst ⁻¹' {x}) =
            if a = x then ν₀ {x} else 0 := by
        intro a
        by_cases hax : a = x
        · subst hax
          have h1 : ∀ b : Y,
              ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.fst ⁻¹' {a}) =
                ν₀ {a} * ν₁ {b} := fun b ↦ by
            simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [↓reduceIte]
          simp_rw [h1, ← Finset.mul_sum, hprob_sum_Y ν₁, mul_one]
        · have h0 : ∀ b : Y,
              ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.fst ⁻¹' {x}) = 0 := fun b ↦ by
            simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hax]
          simp only [hax, ↓reduceIte]
          simp_rw [h0, Finset.sum_const_zero]
      simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [Measure.snd_apply MeasurableSet.of_discrete,
        VoronoiDiscretization.measure_finset_sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
      have hcol : ∀ b : Y,
          ∑ a : Y, ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.snd ⁻¹' {z}) =
            if b = z then ν₁ {z} else 0 := by
        intro b
        by_cases hbz : b = z
        · subst hbz
          have h1 : ∀ a : Y,
              ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.snd ⁻¹' {b}) =
                ν₀ {a} * ν₁ {b} := fun a ↦ by
            simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [↓reduceIte]
          simp_rw [h1, ← Finset.sum_mul, hprob_sum_Y ν₀, one_mul]
        · have h0 : ∀ a : Y,
              ((ν₀ {a} * ν₁ {b}) • Measure.dirac (a, b)) (Prod.snd ⁻¹' {z}) = 0 := fun a ↦ by
            simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hbz]
          simp only [hbz, ↓reduceIte]
          simp_rw [h0, Finset.sum_const_zero]
      simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hne_top : perturbedWassersteinEDistPlus h ν₀ ν₁ ≠ ∞ := by
    have : IsProbabilityMeasure q_ind := hq_ind.isProbabilityMeasure
    refine ne_top_of_le_ne_top ?_ (iInf₂_le q_ind hq_ind)
    rw [lintegral_fintype]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.sum_lt_top.mpr fun p _ ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top q_ind {p})).ne
  have hed : ENNReal.ofReal B ≤ perturbedWassersteinEDistPlus h ν₀ ν₁ := by
    refine le_iInf₂ fun q_c hq_c ↦ ?_
    have : IsProbabilityMeasure q_c := hq_c.isProbabilityMeasure
    obtain ⟨_, _, hq_supp⟩ := coupling_marginal_sums hq_c
    have hint_ge : ENNReal.ofReal (B ^ 2) ≤
        ∫⁻ p, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) ∂q_c := by
      rw [lintegral_fintype]
      have hpt : ∀ p : Y × Y,
          ENNReal.ofReal (B ^ 2) * q_c {p} ≤
            ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) * q_c {p} := by
        intro ⟨x, z⟩
        by_cases hqz : q_c {(x, z)} = 0
        · simp [hqz]
        · obtain ⟨hx, hz⟩ := hq_supp x z hqz
          have hle_max : B ≤ max (dist x z - h) 0 := (hdist x z hx hz).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hB hle_max 2)) zero_le
      calc ENNReal.ofReal (B ^ 2)
          = ENNReal.ofReal (B ^ 2) * ∑ p : Y × Y, q_c {p} := by
            rw [hprob_sum_prod q_c, mul_one]
        _ = ∑ p : Y × Y, ENNReal.ofReal (B ^ 2) * q_c {p} := Finset.mul_sum ..
        _ ≤ ∑ p : Y × Y, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) * q_c {p} :=
            Finset.sum_le_sum fun p _ ↦ hpt p
    have hrp := ENNReal.rpow_le_rpow hint_ge (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hB] at hrp
  have htr := ENNReal.toReal_mono hne_top hed
  rwa [ENNReal.toReal_ofReal hB, ← perturbedWassersteinPlus] at htr

/-- Reference mass bounds `0 < m(A_good) ≤ (16 / 15) * m₀` for the padded midpoint arc on `E_{2q}`
when `200 ≤ q`. -/
private theorem large_q_good_arc_mass_le {q : ℕ} (hq200 : 200 ≤ q)
    (hm_lt : q / 2 - 2 * (q / 40 + 1) < 2 * eqCycleHalfCard q)
    (A_good : Finset (UnitCircleCycle q))
    (hA_def : A_good =
      let k_h : ℕ := q / 40 + 1
      let a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
      let y_mid := equatorialCycleEquiv q 0 one_pos ⟨q / 2 - 2 * k_h, hm_lt⟩
      Finset.univ.filter (fun y ↦ dist y y_mid ≤ a_max + 1 / 200)) :
    let k_h : ℕ := q / 40 + 1
    let m₀ : ℝ := (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))
    let m_A : ℝ := ∑ y ∈ A_good, ((unitEquatorialCycle q).reference {y}).toReal
    0 < m_A ∧ m_A ≤ (16 / 15) * m₀ := by
  dsimp only
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  have hpi_gt : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  let M := unitEquatorialCycle q
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  have hamax_pos : 0 < a_max := by dsimp only [a_max]; positivity
  let e := equatorialCycleEquiv q 0 one_pos
  let y_mid := e ⟨m_half, hm_lt⟩
  have hymid_mem : y_mid ∈ A_good := by
    rw [hA_def]
    dsimp only [y_mid, e, m_half, a_max, k_h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dist_self]
    positivity
  set m_A : ℝ := ∑ y ∈ A_good, (M.reference {y}).toReal
  have hmA_eq_card : m_A = (A_good.card : ℝ) / (2 * (q : ℝ)) := by
    dsimp only [m_A]
    have hval : ∀ y ∈ A_good, (M.reference {y}).toReal = 1 / (2 * (q : ℝ)) := fun y _ ↦ by
      rw [equatorialCycle_reference, equatorialCycleMeasure_singleton, hq_eq,
        ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    ring
  have hmA_pos : 0 < m_A := by
    rw [hmA_eq_card]
    have hc_pos : (0 : ℝ) < A_good.card :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨_, hymid_mem⟩)
    positivity
  refine ⟨hmA_pos, ?_⟩
  have hshift_zero : cycleShiftEquiv q m_half
      ⟨0, Nat.mul_pos zero_lt_two (eqCycleHalfCard_pos q)⟩ = ⟨m_half, hm_lt⟩ := by
    apply Fin.ext
    dsimp only [cycleShiftEquiv, Equiv.coe_addRight]
    rw [Fin.val_add]
    change (0 + m_half % (2 * eqCycleHalfCard q)) % (2 * eqCycleHalfCard q) = m_half
    rw [Nat.zero_add, hq_eq, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  let idx : UnitCircleCycle q → ℕ := fun y ↦ ((cycleShiftEquiv q m_half).symm (e.symm y)).1
  have hinj_idx : ∀ a ∈ A_good, ∀ b ∈ A_good, idx a = idx b → a = b := fun a _ b _ heq ↦
    e.symm.injective ((cycleShiftEquiv q m_half).symm.injective (Fin.ext heq))
  let K_pad : ℕ := k_h + q / 600
  have himg_sub : A_good.image idx ⊆
      Finset.Ico 0 (K_pad + 1) ∪ Finset.Ico (2 * q - K_pad) (2 * q) := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
    set j := (cycleShiftEquiv q m_half).symm (e.symm y)
    have hj_lt : j.1 < 2 * q := by have := j.2; omega
    have hy_eq : e (cycleShiftEquiv q m_half j) = y := by simp [j]
    have hd_j : dist y y_mid = (min j.1 (2 * q - j.1) : ℕ) * (Real.pi / (q : ℝ)) := by
      rw [← hy_eq]; dsimp only [y_mid]
      rw [← hshift_zero, dist_cycleShiftEquiv, dist_comm]
      exact (unitCircleCycle_dist_zero_and_antipode hq j).1
    have hy_le : dist y y_mid ≤ a_max + 1 / 200 := by
      rw [hA_def] at hy; exact (Finset.mem_filter.mp hy).2
    rw [hd_j] at hy_le
    have hmul := mul_le_mul_of_nonneg_right hy_le (div_pos hq_pos Real.pi_pos).le
    have hlhs : ((min j.1 (2 * q - j.1) : ℕ) : ℝ) * (Real.pi / (q : ℝ)) *
        ((q : ℝ) / Real.pi) = (min j.1 (2 * q - j.1) : ℕ) := by
      field_simp [hq_pos.ne', Real.pi_pos.ne']
    have hrhs : (a_max + 1 / 200) * ((q : ℝ) / Real.pi) =
        (k_h : ℝ) + (q : ℝ) / (200 * Real.pi) := by
      dsimp only [a_max]; field_simp [hq_pos.ne', Real.pi_pos.ne']
    have hq600 : (q : ℝ) / (200 * Real.pi) < ((q / 600 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (q : ℝ) < 600 * (((q / 600 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by omega : q < 600 * (q / 600 + 1))
      have h2 : (3 : ℝ) < Real.pi := by linarith only [hpi_gt]
      have hm := mul_lt_mul_of_pos_left h2
        (by positivity : (0 : ℝ) < 200 * (((q / 600 : ℕ) : ℝ) + 1))
      linarith only [h1, hm]
    have hlt_K : ((min j.1 (2 * q - j.1) : ℕ) : ℝ) < ((K_pad + 1 : ℕ) : ℝ) := by
      dsimp only [K_pad]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith only [hmul, hlhs, hrhs, hq600]
    have hnat_lt : min j.1 (2 * q - j.1) < K_pad + 1 := Nat.cast_lt.mp hlt_K
    simp only [Finset.mem_union, Finset.mem_Ico]
    change (0 ≤ j.1 ∧ j.1 < K_pad + 1) ∨ (2 * q - K_pad ≤ j.1 ∧ j.1 < 2 * q)
    omega
  have hcard_A : A_good.card ≤ 2 * K_pad + 1 := by
    rw [← Finset.card_image_of_injOn hinj_idx]
    refine (Finset.card_le_card himg_sub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Nat.card_Ico, Nat.card_Ico]; dsimp only [K_pad]; omega
  have h15 : 15 * A_good.card ≤ 16 * (2 * k_h + 1) := by
    dsimp only [K_pad, k_h] at hcard_A ⊢; omega
  have h15_r : 15 * (A_good.card : ℝ) ≤ 16 * (2 * (k_h : ℝ) + 1) := by exact_mod_cast h15
  rw [hmA_eq_card]
  have hdiv := div_le_div_of_nonneg_right h15_r (show (0 : ℝ) ≤ 15 * (2 * (q : ℝ)) by positivity)
  have hl : 15 * (A_good.card : ℝ) / (15 * (2 * (q : ℝ))) =
      (A_good.card : ℝ) / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']
  have hr : 16 * (2 * (k_h : ℝ) + 1) / (15 * (2 * (q : ℝ))) =
      (16 / 15) * ((2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))) := by field_simp [hq_pos.ne']
  linarith only [hdiv, hl, hr]

/-- Real numerical contradiction eliminating `Real.log` in
`unitEquatorialCycle_not_roughCurv_small`. -/
private theorem large_q_boltzmann_contradiction {m₀ m_A τ : ℝ}
    (hm₀_pos : 0 < m₀) (hm₀_ge : 1 / 49 ≤ m₀) (hmA_pos : 0 < m_A)
    (hmA_le : m_A ≤ (16 / 15) * m₀) (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 2 / 10000)
    (hreal_ineq : (1 - τ) * Real.log ((1 - τ) / m_A) - 2 * Real.sqrt τ ≤
      -Real.log m₀ - 18 / 25) : False := by
  have h1mτ_pos : 0 < 1 - τ := by linarith only [hτ_le]
  have hlog_ratio : (1 - τ) - m_A / m₀ ≤ (1 - τ) * Real.log (((1 - τ) * m₀) / m_A) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hmA_pos (mul_pos h1mτ_pos hm₀_pos))
    have hinv_eq : m_A / ((1 - τ) * m₀) = (((1 - τ) * m₀) / m_A)⁻¹ := (inv_div ..).symm
    rw [hinv_eq, Real.log_inv, ← hinv_eq] at h1
    have hm := mul_le_mul_of_nonneg_left (neg_le.mp h1) h1mτ_pos.le
    have hexp : (1 - τ) * -(m_A / ((1 - τ) * m₀) - 1) = (1 - τ) - m_A / m₀ := by
      field_simp [h1mτ_pos.ne', hm₀_pos.ne']; ring
    linarith only [hm, hexp]
  have hlog_split : (1 - τ) * Real.log ((1 - τ) / m_A) + Real.log m₀ =
      (1 - τ) * Real.log (((1 - τ) * m₀) / m_A) + τ * Real.log m₀ := by
    have hmul_eq : ((1 - τ) * m₀) / m_A = ((1 - τ) / m_A) * m₀ := mul_div_right_comm ..
    rw [hmul_eq, Real.log_mul (div_pos h1mτ_pos hmA_pos).ne' hm₀_pos.ne']; ring
  have hlog_m0_ge : -12 ≤ Real.log m₀ := by
    have hs_ge : (1 / 7 : ℝ) ≤ Real.sqrt m₀ := by
      rw [show (1 / 7 : ℝ) = Real.sqrt (1 / 49) by
        rw [show (1 / 49 : ℝ) = (1 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hm₀_ge
    have hs_pos : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr hm₀_pos
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
    rw [Real.log_inv, Real.log_sqrt hm₀_pos.le] at h1
    have hinv_le : (Real.sqrt m₀)⁻¹ ≤ 7 := by
      have hm := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 7) hs_ge
      norm_num at hm; exact hm
    linarith only [h1, hinv_le]
  have hτ_log_ge : -24 / 10000 ≤ τ * Real.log m₀ := by
    have hm := mul_le_mul_of_nonneg_left hlog_m0_ge hτ_nn
    linarith only [hm, hτ_le]
  have hsqrt_τ_le : Real.sqrt τ ≤ 2 / 100 := by
    rw [show (2 / 100 : ℝ) = Real.sqrt (4 / 10000) by
      rw [show (4 / 10000 : ℝ) = (2 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hτ_le])
  have hmA_ratio_le : m_A / m₀ ≤ 16 / 15 := (div_le_iff₀ hm₀_pos).mpr hmA_le
  linarith only [hreal_ineq, hlog_split, hlog_ratio, hτ_log_ge, hsqrt_τ_le, hmA_ratio_le, hτ_le]

/-- **Small-Scale `RoughCurv` Failure on $E_{2q}$ (`200 ≤ q`, `0 ≤ h ≤ 1 / 10 ^ 9`)**:
uniformly in `q ≥ 200`, `unitEquatorialCycle q` fails `RoughCurv ... h 1` whenever
`0 ≤ h ≤ 1 / 10 ^ 9`. -/
private theorem unitEquatorialCycle_not_roughCurv_small {q : ℕ} (hq200 : 200 ≤ q)
    {h : ℝ} (hh0 : 0 ≤ h) (hh_hi : h ≤ 1 / 10 ^ 9) :
    ¬ RoughCurv (unitEquatorialCycle q) h 1 := by
  intro hCurv
  have hq81 : 81 ≤ q := by omega
  have hq : 1 ≤ q := by omega
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  have hq_pos : (0 : ℝ) < q := by positivity
  have hpi_gt : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  let M := unitEquatorialCycle q
  set k_h : ℕ := q / 40 + 1
  set a_max : ℝ := (k_h : ℝ) * Real.pi / (q : ℝ)
  set m_half : ℕ := q / 2 - 2 * k_h
  set θ₀ : ℝ := (2 * m_half : ℕ) * Real.pi / (q : ℝ)
  have hamax_pos : 0 < a_max := by dsimp only [a_max]; positivity
  have hθ₀_le : θ₀ ≤ Real.pi - 4 * a_max := by
    dsimp only [θ₀, a_max]; rw [div_le_iff₀ hq_pos]
    have hr : ((2 * m_half : ℕ) : ℝ) ≤ (q : ℝ) - 4 * (k_h : ℝ) := by
      exact_mod_cast (by omega : (2 * m_half : ℤ) ≤ (q : ℤ) - 4 * (k_h : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - 4 * (k_h : ℝ)) * Real.pi =
        (Real.pi - 4 * ((k_h : ℝ) * Real.pi / (q : ℝ))) * (q : ℝ) := by field_simp [hq_pos.ne']
    linarith only [hm, hexp]
  have hθ₀_ge : Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) ≤ θ₀ := by
    dsimp only [θ₀]; rw [le_div_iff₀ hq_pos]
    have hr : (q : ℝ) - (4 * (k_h : ℝ) + 1) ≤ ((2 * m_half : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (q : ℤ) - (4 * (k_h : ℤ) + 1) ≤ (2 * m_half : ℤ))
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    have hexp : ((q : ℝ) - (4 * (k_h : ℝ) + 1)) * Real.pi =
        (Real.pi - (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ)) * (q : ℝ) := by
      field_simp [hq_pos.ne']
    linarith only [hm, hexp]
  let S : Finset ℤ := Finset.Icc (-(k_h : ℤ)) (k_h : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hS_card : S.card = 2 * k_h + 1 := by dsimp only [S]; rw [Int.card_Icc]; omega
  let φ₀ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q s
  let φ₁ : ℤ → UnitCircleCycle q := fun s ↦ unitCircleIntPoint q ((2 * m_half : ℕ) + s)
  have hinj₀ : ∀ a ∈ S, ∀ b ∈ S, φ₀ a = φ₀ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    exact unitCircleIntPoint_inj_of_abs_sub_lt (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
  have hinj₁ : ∀ a ∈ S, ∀ b ∈ S, φ₁ a = φ₁ b → a = b := fun a ha b hb heq ↦ by
    simp only [S, Finset.mem_Icc] at ha hb
    have h1 := unitCircleIntPoint_inj_of_abs_sub_lt
      (z₁ := (2 * m_half : ℕ) + a) (z₂ := (2 * m_half : ℕ) + b)
      (by rw [hq_eq, abs_lt]; constructor <;> omega) heq
    omega
  obtain ⟨_, hsupp₀, _, hdW_sq_le⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₀) (φ₁ := φ₁) hinj₀
  obtain ⟨_, hsupp₁, _, _⟩ := uniformFinsetWS_props S hS_ne (φ₀ := φ₁) (φ₁ := φ₀) hinj₁
  let μ₀ := uniformFinsetWS S hS_ne φ₀
  let μ₁ := uniformFinsetWS S hS_ne φ₁
  set ν₀ := ((μ₀ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  set ν₁ := ((μ₁ : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  have hmem_amax : ∀ s ∈ S, (s : ℝ) * Real.pi / (q : ℝ) ∈ Icc (-a_max) a_max := by
    intro s hs; simp only [S, Finset.mem_Icc] at hs
    have h1 : -(k_h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
    have h2 : (s : ℝ) ≤ (k_h : ℝ) := by exact_mod_cast hs.2
    dsimp only [a_max]
    exact ⟨by have hm := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) hq_pos.le
              rwa [neg_mul, neg_div] at hm,
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 Real.pi_pos.le) hq_pos.le⟩
  have h6k_bound : (6 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) ≤ (37 / 200) * Real.pi := by
    rw [div_le_iff₀ hq_pos]
    have hnat : 200 * (6 * k_h + 1) ≤ 37 * q := by omega
    have hr : 200 * (6 * (k_h : ℝ) + 1) ≤ 37 * (q : ℝ) := by exact_mod_cast hnat
    have hm := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
    linarith only [hm]
  have hsum6 : (4 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) + 2 * a_max =
      (6 * (k_h : ℝ) + 1) * Real.pi / (q : ℝ) := by
    dsimp only [a_max]; field_simp [hq_pos.ne']; ring
  have hθ₀_pos : 0 < θ₀ := by linarith only [hθ₀_ge, hsum6, h6k_bound, hamax_pos, hpi_gt]
  have hd_pair : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      dist (φ₀ s₁) (φ₁ s₂) =
        θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) := by
    intro s₁ hs₁ s₂ hs₂
    have ha := hmem_amax s₁ hs₁
    have hb := hmem_amax s₂ hs₂
    dsimp only [φ₀, φ₁]
    rw [dist_unitCircleIntPoint, hq_eq, dist_comm]
    have hdiff : (((2 * m_half : ℕ) + s₂ : ℤ) : ℝ) * Real.pi / (q : ℝ) -
        (s₁ : ℝ) * Real.pi / (q : ℝ) =
        θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) := by
      dsimp only [θ₀]; push_cast; field_simp [hq_pos.ne']
    have hpos : 0 < θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) := by
      linarith only [ha.2, hb.1, hθ₀_ge, hsum6, h6k_bound, hpi_gt]
    have hle : θ₀ + (s₂ : ℝ) * Real.pi / (q : ℝ) - (s₁ : ℝ) * Real.pi / (q : ℝ) ≤ Real.pi := by
      linarith only [ha.1, hb.2, hθ₀_le, hamax_pos]
    rw [dist_circleParam_eq_abs (by rw [hdiff, abs_of_pos hpos]; exact hle),
      hdiff, abs_of_pos hpos]
  have hdW01_le : dist μ₀ μ₁ ≤ θ₀ := by
    have hsq : dist μ₀ μ₁ ^ 2 ≤ θ₀ ^ 2 := by
      refine hdW_sq_le.trans_eq ?_
      have hdiag : ∀ s ∈ S, dist (φ₀ s) (φ₁ s) = θ₀ := fun s hs ↦ by
        rw [hd_pair s hs s hs]; ring
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hdiag s hs], Finset.sum_const, nsmul_eq_mul]
      have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
      field_simp [hSc.ne']
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hθ₀_pos.le] at hs
  set m₀ : ℝ := (2 * (k_h : ℝ) + 1) / (2 * (q : ℝ))
  have hm₀_pos : 0 < m₀ := by dsimp only [m₀]; positivity
  have hm₀_ge : (1 / 49 : ℝ) ≤ m₀ := by
    dsimp only [m₀]; rw [le_div_iff₀ (by positivity)]
    have h49 : 2 * q ≤ 49 * (2 * k_h + 1) := by dsimp only [k_h]; omega
    have h49_r : 2 * (q : ℝ) ≤ 49 * (2 * (k_h : ℝ) + 1) := by exact_mod_cast h49
    linarith only [h49_r]
  have hent₀ : TauCeti.boltzmannEntropy M.reference ν₀ = ((-Real.log m₀ : ℝ) : EReal) := by
    have hb := boltzmannEntropy_uniformFinsetWS hq S hS_ne hinj₀
    rw [hS_card] at hb; push_cast at hb; exact hb
  have hent₁ : TauCeti.boltzmannEntropy M.reference ν₁ = ((-Real.log m₀ : ℝ) : EReal) := by
    have hb := boltzmannEntropy_uniformFinsetWS hq S hS_ne hinj₁
    rw [hS_card] at hb; push_cast at hb; exact hb
  have hm_pos : ∀ y : UnitCircleCycle q, 0 < M.reference {y} := fun y ↦ by
    rw [equatorialCycle_reference]; exact equatorialCycleMeasure_singleton_pos q 0 1 one_pos y
  obtain ⟨hac₀, _, _, _⟩ := finite_discrete_entropies M.reference ν₀ hm_pos
  obtain ⟨hac₁, _, _, _⟩ := finite_discrete_entropies M.reference ν₁ hm_pos
  obtain ⟨η, _, _, hrough, hB⟩ := hCurv hac₀ hac₁
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (BoundedSpace.bounded_univ.subset (subset_univ _))
    (by rw [hent₀]; exact EReal.coe_ne_top _)
    (by rw [hent₁]; exact EReal.coe_ne_top _)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  set ν_η := ((η : ProbabilityMeasure (UnitCircleCycle q)) : Measure (UnitCircleCycle q))
  have hdW_plus_ge : (24 : ℝ) / 10 ≤ perturbedWassersteinPlus h ν₀ ν₁ := by
    refine le_perturbedWassersteinPlus_of_support_dist (by norm_num) fun x z hx hz ↦ ?_
    obtain ⟨s₁, hs₁, rfl⟩ := hsupp₀ x hx
    obtain ⟨s₂, hs₂, rfl⟩ := hsupp₁ z hz
    rw [hd_pair s₁ hs₁ s₂ hs₂]
    have ha := hmem_amax s₁ hs₁
    have hb := hmem_amax s₂ hs₂
    linarith only [ha.2, hb.1, hθ₀_ge, hsum6, h6k_bound, hpi_gt, hpi_lt, hh_hi]
  have hEnt_ub : TauCeti.boltzmannEntropy M.reference ν_η ≤
      ((-Real.log m₀ - 18 / 25 : ℝ) : EReal) := by
    rw [hent₀, hent₁, perturbedWassersteinSigned, ite_eq_left zero_le_one] at hB
    refine hB.trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : ((24 : ℝ) / 10) ^ 2 ≤ perturbedWassersteinPlus h ν₀ ν₁ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdW_plus_ge 2
    norm_num at hsq
    linarith only [hsq]
  have hm_lt : m_half < 2 * eqCycleHalfCard q := by omega
  let e := equatorialCycleEquiv q 0 one_pos
  let y_mid := e ⟨m_half, hm_lt⟩
  let g_q : UnitCircleCycle q → ℝ := fun y ↦
    if dist y y_mid ≤ Real.pi / 2 then (max (dist y y_mid - a_max) 0) ^ 2 else 9 / 20
  have hg_q_nn : ∀ y, 0 ≤ g_q y := fun y ↦ by dsimp only [g_q]; split_ifs <;> positivity
  have hglue_η : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y ≤
      (1 / 2) * dist μ₀ η ^ 2 + (1 / 2) * dist η μ₁ ^ 2 - θ₀ ^ 2 / 4 + 1 / 10 ^ 9 :=
    large_q_glued_moment_le hq81 hS_ne hm_lt η (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  have hsum_gq_le : ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y ≤ 5 / 10 ^ 9 := by
    obtain ⟨hd0η, hdη1⟩ := hrough
    have hd0η_le : dist μ₀ η ≤ θ₀ / 2 + h := by linarith only [hd0η, hdW01_le]
    have hdη1_le : dist η μ₁ ≤ θ₀ / 2 + h := by linarith only [hdη1, hdW01_le]
    have hsq0 : dist μ₀ η ^ 2 ≤ (θ₀ / 2 + h) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd0η_le 2
    have hsq1 : dist η μ₁ ^ 2 ≤ (θ₀ / 2 + h) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdη1_le 2
    have hexp_sq : (θ₀ / 2 + h) ^ 2 - θ₀ ^ 2 / 4 = θ₀ * h + h ^ 2 := by ring
    have hθ_lt3 : θ₀ < 315 / 100 := by linarith only [hθ₀_le, hamax_pos, hpi_lt]
    have hθh_le : θ₀ * h ≤ (315 / 100) * h :=
      mul_le_mul_of_nonneg_right hθ_lt3.le hh0
    have hh2_le : h ^ 2 ≤ (85 / 100) * h := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hh_hi]) hh0
    linarith only [hglue_η, hsq0, hsq1, hexp_sq, hθh_le, hh2_le, hh_hi]
  classical
  have : IsProbabilityMeasure M.reference := by
    dsimp only [M, unitEquatorialCycle]
    rw [equatorialCycle_reference]
    infer_instance
  set A_good : Finset (UnitCircleCycle q) :=
    Finset.univ.filter (fun y ↦ dist y y_mid ≤ a_max + 1 / 200) with hA_def
  set m_A : ℝ := ∑ y ∈ A_good, (M.reference {y}).toReal with hmA_def
  have hmA_bounds : 0 < m_A ∧ m_A ≤ (16 / 15) * m₀ :=
    large_q_good_arc_mass_le hq200 hm_lt A_good hA_def
  obtain ⟨hmA_pos, hmA_le⟩ := hmA_bounds
  set τ : ℝ := ∑ y ∈ Finset.univ \ A_good, (ν_η {y}).toReal with hτ_def
  have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hτ_le : τ ≤ 2 / 10000 := by
    have hg_bad : ∀ y ∈ Finset.univ \ A_good, (1 / 40000 : ℝ) * (ν_η {y}).toReal ≤
        (ν_η {y}).toReal * g_q y := by
      intro y hy
      have hnot : ¬ dist y y_mid ≤ a_max + 1 / 200 := by
        rw [hA_def] at hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hy
        exact hy
      have hgt : 1 / 200 < dist y y_mid - a_max := by linarith only [hnot]
      have hg_ge : (1 / 40000 : ℝ) ≤ g_q y := by
        dsimp only [g_q]
        split_ifs with hpi2
        · have hm : (1 : ℝ) / 200 ≤ max (dist y y_mid - a_max) 0 := hgt.le.trans (le_max_left _ _)
          have hsq := pow_le_pow_left₀ (by norm_num) hm 2
          norm_num at hsq
          exact hsq
        · norm_num
      have hm := mul_le_mul_of_nonneg_left hg_ge (ENNReal.toReal_nonneg : 0 ≤ (ν_η {y}).toReal)
      linarith only [hm]
    have h1 : (1 / 40000 : ℝ) * τ ≤ ∑ y ∈ Finset.univ \ A_good, (ν_η {y}).toReal * g_q y := by
      dsimp only [τ]; rw [Finset.mul_sum]; exact Finset.sum_le_sum hg_bad
    have h2 : ∑ y ∈ Finset.univ \ A_good, (ν_η {y}).toReal * g_q y ≤
        ∑ y : UnitCircleCycle q, (ν_η {y}).toReal * g_q y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg_q_nn y))
    linarith only [h1, h2, hsum_gq_le]
  have hEnt_lb := boltzmann_concentration_lower_bound M.reference ν_η hm_pos A_good
    hmA_pos hmA_def.symm hτ_def.symm (by linarith only [hτ_le])
  have hreal_ineq : (1 - τ) * Real.log ((1 - τ) / m_A) - 2 * Real.sqrt τ ≤
      -Real.log m₀ - 18 / 25 :=
    EReal.coe_le_coe_iff.mp (hEnt_lb.trans hEnt_ub)
  exact large_q_boltzmann_contradiction hm₀_pos hm₀_ge hmA_pos hmA_le hτ_nn hτ_le hreal_ineq

/-- **Failure of $\mathsf{CD}(1 / r_{\mathrm{mid}}^2, \infty)$ on $S^1(0, r_{\mathrm{mid}})$ and
Impossibility of Vanishing Rough Scales Along $\{E_{2q}\}$ (`L1272–1275, L1297–1300`)**, proved
via Theorem `thm_BS_Stability` on `equatorialCircleVoronoi`. -/
theorem circle_not_curvatureDimensionInfinity_and_no_vanishing_scale
    (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    (∀ h : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ h q) → Tendsto h atTop (nhds 0) →
      ¬ (∀ᶠ q in atTop, RoughCD (equatorialCycle q c r_mid hr) (h q) (1 / r_mid ^ 2) 2) ∧
      ¬ (∀ᶠ q in atTop, RoughCurv (equatorialCycle q c r_mid hr) (h q) (1 / r_mid ^ 2))) ∧
    ¬ (SphereProbMMS 1 0 r_mid hr).CurvatureDimensionInfinity (1 / r_mid ^ 2) ∧
    ¬ (SphereMMS 1 0 r_mid hr).CurvatureDimensionInfinity (1 / r_mid ^ 2) := by
  have hno_vanish : ∀ h : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ h q) → Tendsto h atTop (nhds 0) →
      ¬ (∀ᶠ q in atTop, RoughCD (equatorialCycle q c r_mid hr) (h q) (1 / r_mid ^ 2) 2) ∧
      ¬ (∀ᶠ q in atTop, RoughCurv (equatorialCycle q c r_mid hr) (h q) (1 / r_mid ^ 2)) := by
    intro h hh_nn htend
    refine ⟨fun hev_CD ↦ ?_, fun hev_Curv ↦ ?_⟩
    · have hlt : ∀ᶠ q in atTop, h q < (Real.pi / 7200) * r_mid :=
        htend.eventually (Iio_mem_nhds (mul_pos (by positivity) hr))
      obtain ⟨q, hq1, hnn_q, hlt_q, hCD_q⟩ :=
        ((eventually_ge_atTop 1).and (hh_nn.and (hlt.and hev_CD))).exists
      exact (equatorialCycle_all_not_roughCDs_and_roughCD hq1 c hr).2.2 (h q) hnn_q hlt_q hCD_q
    · have hlt : ∀ᶠ q in atTop, h q < r_mid / 10 ^ 9 :=
        htend.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨q, hq200, hnn_q, hlt_q, hCurv_q⟩ :=
        ((eventually_ge_atTop 200).and (hh_nn.and (hlt.and hev_Curv))).exists
      have h1 := (equatorialScaleEquiv q c hr).symm.roughCurv hnn_q (by positivity) hCurv_q
      have hK : (1 / r_mid ^ 2) / r_mid⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
      have hh_eq : r_mid⁻¹ * h q = h q / r_mid := inv_mul_eq_div r_mid (h q)
      rw [hK, hh_eq] at h1
      exact unitEquatorialCycle_not_roughCurv_small hq200 (div_nonneg hnn_q hr.le)
        ((div_le_iff₀ hr).mpr (by linarith)) h1
  have hnot_prob : ¬ (SphereProbMMS 1 0 r_mid hr).CurvatureDimensionInfinity (1 / r_mid ^ 2) := by
    intro hCDinf
    let h_vor : ℕ → ℝ := fun q ↦ (2 * Real.pi * r_mid) / (q : ℝ)
    have hh_nn : ∀ᶠ q in atTop, 0 ≤ h_vor q :=
      (eventually_ge_atTop 1).mono fun q _ ↦ by dsimp only [h_vor]; positivity
    have htend : Tendsto h_vor atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hev_curv : ∀ᶠ q in atTop,
        RoughCurv (equatorialCycle q c r_mid hr) (h_vor q) (1 / r_mid ^ 2) := by
      refine (eventually_ge_atTop 1).mono fun q hq1 ↦ ?_
      let D := equatorialCircleVoronoi q hq1 r_mid hr
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
      have hh_q : 0 ≤ h_vor q := by dsimp only [h_vor]; positivity
      have hrad : D.radius ≤ h_vor q / 4 := by
        change Real.pi * r_mid / (2 * (q : ℝ)) ≤ (2 * Real.pi * r_mid) / (q : ℝ) / 4
        field_simp [hq_pos.ne']
        linarith [mul_pos Real.pi_pos hr]
      have hstab := thm_BS_Stability (SphereProbMMS 1 0 r_mid hr) hh_q hCDinf D hrad
      have htrans := (equatorialVoronoiEquivCycle q hq1 c hr).roughCurv hh_q (by positivity) hstab
      simpa [one_mul, one_pow, div_one] using htrans
    exact (hno_vanish h_vor hh_nn htend).2 hev_curv
  have hnot_sph : ¬ (SphereMMS 1 0 r_mid hr).CurvatureDimensionInfinity (1 / r_mid ^ 2) := by
    intro hCDinf_sph
    have hprob := (sphereToProbEquiv 1 0 hr).curvatureDimensionInfinity hCDinf_sph
    rw [one_pow, div_one] at hprob
    exact hnot_prob hprob
  exact ⟨hno_vanish, hnot_prob, hnot_sph⟩

/-- **Master Equatorial Separation Theorem `prop_equatorial_fixedKND_separation`
(`prop:pos-roughBS-3polyhedra` Part 5, `AlexandrovSpectralPolytopes-2026.tex` L1265–1300)**:
at fixed target curvature $K = 1 / r_{\mathrm{mid}}^2$, dimension $N = 2$, diameter
$D = \pi r_{\mathrm{mid}}$, and exact volume uniformity $\rho_{\mathrm{vol}} = 1$, the
equatorial cycle family $E_{2q} \subset S^1(c, r_{\mathrm{mid}}) \subset S^2(c, r_{\mathrm{mid}})$
(`equatorialCycle q c r_mid hr`) satisfies:
1. For every $q \ge 1$: $|E_{2q}| = 2q$, $\operatorname{supp}(m_{\mathrm{unif}}) = E_{2q}$,
   $\operatorname{diam}(E_{2q}, d_S) = \pi r_{\mathrm{mid}}$, uniform singleton weights
   $m_{\mathrm{unif}}(\{x\}) = \frac{1}{2q}$ ($\rho_{\mathrm{vol}} = 1$), and normalized Sturm
   convergence $\mathbb{D}(S^1(0, r_{\mathrm{mid}}), E_{2q}) \le \frac{\pi r_{\mathrm{mid}}}{2q}
   \to 0$;
2. **Part (a)**: $E_2$ (`q = 1`) fails weak $h\text{-}\mathsf{CD}(K, 2)$ for all
   $0 \le h < \frac{\pi}{3} r_{\mathrm{mid}}$ and fails strong $h\text{-}\mathsf{CD}^s(K, 2)$ for
   all $0 \le h < \frac{\pi}{2} r_{\mathrm{mid}}$;
3. **Part (b)**: For every $q \ge 1$, $E_{2q}$ fails strong $h\text{-}\mathsf{CD}^s(K, 2)$ for all
   $0 < h < \frac{\pi}{60} r_{\mathrm{mid}}$ (and all $0 < h < \frac{\pi}{12} r_{\mathrm{mid}}$
   when $1 \le q \le 8$) and fails weak $h_0\text{-}\mathsf{CD}(K, 2)$ for all
   $0 \le h_0 < \frac{\pi}{7200} r_{\mathrm{mid}}$; moreover $S^1(0, r_{\mathrm{mid}})$ fails
   $\mathsf{CD}(K, \infty)$ under both normalized and unnormalized surface measure, and no
   nonnegative sequence $h_q \to 0$ can eventually satisfy weak $h_q\text{-}\mathsf{CD}(K, 2)$ or
   $h_q\text{-}\mathrm{Curv} \ge K$ along $\{E_{2q}\}$. -/
theorem prop_equatorial_fixedKND_separation (c : Euc 3) {r_mid : ℝ} (hr : 0 < r_mid) :
    let K := 1 / r_mid ^ 2
    let D := Real.pi * r_mid
    (∀ q : ℕ, 1 ≤ q →
      Fintype.card (EquatorialCycleCarrier q c r_mid hr) = 2 * q ∧
      (equatorialCycle q c r_mid hr).support = Set.univ ∧
      Metric.diam (equatorialCycle q c r_mid hr).support = D ∧
      (∀ x : EquatorialCycleCarrier q c r_mid hr,
        (equatorialCycle q c r_mid hr).reference {x} = ENNReal.ofReal (1 / (2 * (q : ℝ)))) ∧
      TauCeti.sturmEDist 2
        (SphereProbMMS 1 0 r_mid hr).reference
        (equatorialCycle q c r_mid hr).reference ≤
        ENNReal.ofReal (Real.pi * r_mid / (2 * (q : ℝ)))) ∧
    Tendsto (fun q : ℕ ↦ Real.pi * r_mid / (2 * (q : ℝ))) atTop (nhds 0) ∧
    ((∀ h : ℝ, 0 ≤ h → h < (Real.pi / 3) * r_mid →
        ¬ RoughCD (equatorialCycle 1 c r_mid hr) h K 2) ∧
      (∀ h : ℝ, 0 ≤ h → h < (Real.pi / 2) * r_mid →
        ¬ RoughCDs (equatorialCycle 1 c r_mid hr) h K 2)) ∧
    (∀ q : ℕ, 1 ≤ q →
      (∀ h : ℝ, 0 < h → h < (Real.pi / 60) * r_mid →
        ¬ RoughCDs (equatorialCycle q c r_mid hr) h K 2) ∧
      (q ≤ 8 → ∀ h : ℝ, 0 < h → h < (Real.pi / 12) * r_mid →
        ¬ RoughCDs (equatorialCycle q c r_mid hr) h K 2) ∧
      (∀ h₀ : ℝ, 0 ≤ h₀ → h₀ < (Real.pi / 7200) * r_mid →
        ¬ RoughCD (equatorialCycle q c r_mid hr) h₀ K 2)) ∧
    ¬ (SphereProbMMS 1 0 r_mid hr).CurvatureDimensionInfinity K ∧
    ¬ (SphereMMS 1 0 r_mid hr).CurvatureDimensionInfinity K ∧
    (∀ h : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ h q) → Tendsto h atTop (nhds 0) →
      ¬ (∀ᶠ q in atTop, RoughCD (equatorialCycle q c r_mid hr) (h q) K 2) ∧
      ¬ (∀ᶠ q in atTop, RoughCurv (equatorialCycle q c r_mid hr) (h q) K)) := by
  dsimp only
  obtain ⟨hno_vanish, hnot_prob, hnot_sph⟩ :=
    circle_not_curvatureDimensionInfinity_and_no_vanishing_scale c hr
  have htend_sturm : Tendsto (fun q : ℕ ↦ Real.pi * r_mid / (2 * (q : ℝ))) atTop (nhds 0) := by
    have heq : (fun q : ℕ ↦ Real.pi * r_mid / (2 * (q : ℝ))) =
        fun q : ℕ ↦ (Real.pi * r_mid / 2) / (q : ℝ) := funext fun q ↦ by ring
    rw [heq]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨fun q hq ↦ ?_, htend_sturm, equatorialCycle_two_not_roughCD_and_roughCDs c hr,
    fun q hq ↦ equatorialCycle_all_not_roughCDs_and_roughCD hq c hr,
    hnot_prob, hnot_sph, hno_vanish⟩
  have hq_eq : eqCycleHalfCard q = q := eqCycleHalfCard_of_one_le hq
  refine ⟨by rw [card_equatorialCycleCarrier, hq_eq],
    support_equatorialCycle_eq_univ q c r_mid hr,
    diam_support_equatorialCycle q c r_mid hr,
    fun x ↦ by rw [equatorialCycle_reference, equatorialCycleMeasure_singleton, hq_eq],
    (sturmEDist_equatorialCycle_le q hq c r_mid hr).1⟩

end EquatorialAllCycleSeparation

end RoughRicciPolytopes

end
