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
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Perturbed Wasserstein Distances, Distortion Monotonicity, and Weak-to-Strong Rough Geodesics

This module establishes the foundational optimal-transport inequalities for `M1`:

1. **Bonciocat–Sturm Lemma 3.6** (`perturbedWassersteinPlus_le`, `le_perturbedWassersteinPlus_add`,
   `le_perturbedWassersteinMinus`, `perturbedWassersteinMinus_le_add`, together with their
   `ENNReal` counterparts against `TauCeti.wassersteinEDist 2`).
2. **Distortion Monotonicity in Distance** (`distortionTau_mono_theta` for `0 ≤ K` and
   `distortionTau_anti_theta_of_nonpos` for `K ≤ 0`).
3. **Unconditional Weak-to-Strong Rough Geodesic Bridge**
   (`isStrongRoughIntermediate_of_isRoughIntermediate`, Bonciocat 2014 Remark 3.3, valid for all
   `0 ≤ D` and `0 ≤ h₀` even when `h₀ > D`, plus parameter monotonicity).
4. **Bounded-Diameter Bridge on Wasserstein Space** (`wassersteinSpace_dist_le_of_diam_univ_le` and
   `roughCDs_of_roughCD_of_diam_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace RoughRicciPolytopes

/-! ### 1. Algebraic and `roughTheta` Helper Lemmas (`T0`) -/

-- tier: T0
theorem max_sub_nonneg_le {d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) :
    max (d - h) 0 ≤ d := by
  exact max_le (by linarith) hd

-- tier: T0
theorem le_max_sub_add {d h : ℝ} :
    d ≤ max (d - h) 0 + h := by
  linarith [le_max_left (d - h) 0]

-- tier: T0
theorem le_max_add_nonneg {d h : ℝ} (hh : 0 ≤ h) :
    d ≤ max (d + h) 0 := by
  linarith [le_max_left (d + h) 0]

-- tier: T0
theorem max_add_le_add {d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) :
    max (d + h) 0 ≤ d + h := by
  exact max_le le_rfl (by linarith)

-- tier: T0
theorem roughTheta_of_nonneg {K h θ : ℝ} (hK : 0 ≤ K) :
    roughTheta K h θ = max (θ - h) 0 := by
  simp [roughTheta, hK]

-- tier: T0
theorem roughTheta_of_neg {K h θ : ℝ} (hK : K < 0) :
    roughTheta K h θ = θ + h := by
  simp [roughTheta, not_le.mpr hK]

-- tier: T0
theorem roughTheta_nonneg {K h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ) :
    0 ≤ roughTheta K h θ := by
  unfold roughTheta
  split_ifs
  · exact le_max_right _ _
  · linarith

-- tier: T0
theorem roughTheta_anti_h_of_nonneg {K h₁ h₂ θ : ℝ} (hK : 0 ≤ K) (hh : h₁ ≤ h₂) :
    roughTheta K h₂ θ ≤ roughTheta K h₁ θ := by
  simp only [roughTheta_of_nonneg hK]
  exact max_le_max_right 0 (by linarith)

-- tier: T0
theorem roughTheta_mono_h_of_neg {K h₁ h₂ θ : ℝ} (hK : K < 0) (hh : h₁ ≤ h₂) :
    roughTheta K h₁ θ ≤ roughTheta K h₂ θ := by
  simp only [roughTheta_of_neg hK]
  linarith

-- tier: T0
theorem sq_le_sq_add_mul_of_le_add {x y D h₀ : ℝ}
    (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) (hxD : x ≤ D) (hh₀ : 0 ≤ h₀) (hxy : x ≤ y + h₀) :
    x ^ 2 ≤ y ^ 2 + h₀ * (D + y) := by
  rcases le_or_gt x y with hle | hgt
  · have h1 : x ^ 2 ≤ y ^ 2 := by nlinarith
    have h2 : 0 ≤ h₀ * (D + y) := mul_nonneg hh₀ (by linarith)
    linarith
  · nlinarith

-- tier: T0
theorem strong_rough_linear_comb {a b d D h₀ t : ℝ}
    (hD : 0 ≤ D) (hh₀ : 0 ≤ h₀) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D)
    (ha : a ^ 2 ≤ (t * d) ^ 2 + h₀ * (D + t * d))
    (hb : b ^ 2 ≤ ((1 - t) * d) ^ 2 + h₀ * (D + (1 - t) * d)) :
    (1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * d ^ 2 + 2 * D * h₀ := by
  have _ := hD
  have ht' : 0 ≤ 1 - t := by linarith
  have h1 : (1 - t) * a ^ 2 ≤ (1 - t) * ((t * d) ^ 2 + h₀ * (D + t * d)) :=
    mul_le_mul_of_nonneg_left ha ht'
  have h2 : t * b ^ 2 ≤ t * (((1 - t) * d) ^ 2 + h₀ * (D + (1 - t) * d)) :=
    mul_le_mul_of_nonneg_left hb ht₀
  have htd : 2 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have htdD : 2 * t * (1 - t) * d ≤ D := by nlinarith
  nlinarith

/-! ### 2. Perturbed Wasserstein Distances: Bonciocat–Sturm Lemma 3.6 -/

section PerturbedWasserstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

private theorem measurable_perturbedCostPlus (h : ℝ) :
    Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0) :=
  (((continuous_fst.dist continuous_snd).sub continuous_const).max
    continuous_const).measurable.ennreal_ofReal

private theorem measurable_perturbedCostMinus (h : ℝ) :
    Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 + h) 0) :=
  (((continuous_fst.dist continuous_snd).add continuous_const).max
    continuous_const).measurable.ennreal_ofReal

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem lintegral_ofReal_sq_rpow_half_eq_eLpNorm {g : X × X → ℝ}
    (hg₀ : ∀ p, 0 ≤ g p) (hgm : Measurable fun p ↦ ENNReal.ofReal (g p))
    (q : Measure (X × X)) :
    (∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂q) ^ (1 / 2 : ℝ) =
      eLpNorm (fun p ↦ ENNReal.ofReal (g p)) 2 q := by
  rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hgm.aemeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 2
  ext p
  rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (hg₀ p) zero_le_two]

/-- `L²(q)` seminorm representation of `perturbedWassersteinEDistPlus`. -/
theorem perturbedWassersteinEDistPlus_eq_iInf_eLpNorm (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistPlus h ν₀ ν₁ =
      ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
        eLpNorm (fun p ↦ ENNReal.ofReal (max (dist p.1 p.2 - h) 0)) 2 q := by
  unfold perturbedWassersteinEDistPlus
  refine iInf_congr fun q ↦ iInf_congr fun _ ↦ ?_
  exact lintegral_ofReal_sq_rpow_half_eq_eLpNorm
    (fun _ ↦ le_max_right _ _) (measurable_perturbedCostPlus h) q

/-- `L²(q)` seminorm representation of `perturbedWassersteinEDistMinus`. -/
theorem perturbedWassersteinEDistMinus_eq_iInf_eLpNorm (h : ℝ) (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistMinus h ν₀ ν₁ =
      ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
        eLpNorm (fun p ↦ ENNReal.ofReal (max (dist p.1 p.2 + h) 0)) 2 q := by
  unfold perturbedWassersteinEDistMinus
  refine iInf_congr fun q ↦ iInf_congr fun _ ↦ ?_
  exact lintegral_ofReal_sq_rpow_half_eq_eLpNorm
    (fun _ ↦ le_max_right _ _) (measurable_perturbedCostMinus h) q

/-- Extended-real lower bound `d_W^{+h}(ν₀, ν₁) ≤ W₂(ν₀, ν₁)` for `0 ≤ h`. -/
theorem perturbedWassersteinEDistPlus_le_wassersteinEDist {h : ℝ} (hh : 0 ≤ h)
    (ν₀ ν₁ : Measure X) :
    perturbedWassersteinEDistPlus h ν₀ ν₁ ≤ TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
  rw [perturbedWassersteinEDistPlus_eq_iInf_eLpNorm]
  refine TauCeti.le_wassersteinEDist fun q hq ↦ (iInf₂_le q hq).trans ?_
  refine eLpNorm_mono_eNorm (measurable_perturbedCostPlus h).aestronglyMeasurable fun p ↦ ?_
  simp only [eNorm_eq_self, edist_dist]
  exact ENNReal.ofReal_le_ofReal (max_sub_nonneg_le dist_nonneg hh)

/-- Extended-real upper bound `W₂(ν₀, ν₁) ≤ d_W^{+h}(ν₀, ν₁) + h` for `0 ≤ h` on probability
measures (via Minkowski's inequality in `L²(q)`). -/
theorem wassersteinEDist_le_perturbedWassersteinEDistPlus_add {h : ℝ} (hh : 0 ≤ h)
    (ν₀ ν₁ : Measure X) [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤
      perturbedWassersteinEDistPlus h ν₀ ν₁ + ENNReal.ofReal h := by
  rw [perturbedWassersteinEDistPlus_eq_iInf_eLpNorm, ENNReal.iInf_add]
  simp_rw [ENNReal.iInf_add]
  refine le_iInf₂ fun q hq ↦ (TauCeti.wassersteinEDist_le hq 2).trans ?_
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal h) 2 q = ENNReal.ofReal h := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero q)]
    simp
  rw [← hconst]
  refine (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun p ↦ ?_).trans
    (eLpNorm_add_le one_le_two)
  simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
  rw [← ENNReal.ofReal_add (le_max_right _ _) hh]
  exact ENNReal.ofReal_le_ofReal le_max_sub_add

/-- Extended-real lower bound `W₂(ν₀, ν₁) ≤ d_W^{-h}(ν₀, ν₁)` for `0 ≤ h`. -/
theorem wassersteinEDist_le_perturbedWassersteinEDistMinus {h : ℝ} (hh : 0 ≤ h)
    (ν₀ ν₁ : Measure X) :
    TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤ perturbedWassersteinEDistMinus h ν₀ ν₁ := by
  rw [perturbedWassersteinEDistMinus_eq_iInf_eLpNorm]
  refine le_iInf₂ fun q hq ↦ (TauCeti.wassersteinEDist_le hq 2).trans ?_
  refine eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun p ↦ ?_
  simp only [eNorm_eq_self, edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_max_add_nonneg hh)

/-- Extended-real upper bound `d_W^{-h}(ν₀, ν₁) ≤ W₂(ν₀, ν₁) + h` for `0 ≤ h` on probability
measures (via Minkowski's inequality in `L²(q)`). -/
theorem perturbedWassersteinEDistMinus_le_wassersteinEDist_add {h : ℝ} (hh : 0 ≤ h)
    (ν₀ ν₁ : Measure X) [IsProbabilityMeasure ν₀] :
    perturbedWassersteinEDistMinus h ν₀ ν₁ ≤
      TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal h := by
  rw [perturbedWassersteinEDistMinus_eq_iInf_eLpNorm, ← tsub_le_iff_right]
  refine TauCeti.le_wassersteinEDist fun q hq ↦ tsub_le_iff_right.mpr ((iInf₂_le q hq).trans ?_)
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal h) 2 q = ENNReal.ofReal h := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero q)]
    simp
  rw [← hconst]
  refine (eLpNorm_mono_eNorm (measurable_perturbedCostMinus h).aestronglyMeasurable
    fun p ↦ ?_).trans (eLpNorm_add_le one_le_two)
  simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
  rw [← ENNReal.ofReal_add dist_nonneg hh]
  exact ENNReal.ofReal_le_ofReal (max_add_le_add dist_nonneg hh)

omit [BorelSpace X] [SecondCountableTopology X] in
theorem perturbedWassersteinPlus_nonneg (h : ℝ) (ν₀ ν₁ : Measure X) :
    0 ≤ perturbedWassersteinPlus h ν₀ ν₁ :=
  ENNReal.toReal_nonneg

omit [BorelSpace X] [SecondCountableTopology X] in
theorem perturbedWassersteinMinus_nonneg (h : ℝ) (ν₀ ν₁ : Measure X) :
    0 ≤ perturbedWassersteinMinus h ν₀ ν₁ :=
  ENNReal.toReal_nonneg

theorem perturbedWassersteinEDistPlus_ne_top {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinEDistPlus h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ :=
  ne_top_of_le_ne_top (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁)
    (perturbedWassersteinEDistPlus_le_wassersteinEDist hh _ _)

theorem perturbedWassersteinEDistMinus_ne_top {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinEDistMinus h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr
      ⟨TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁,
        ENNReal.ofReal_ne_top⟩)
    (perturbedWassersteinEDistMinus_le_wassersteinEDist_add hh _ _)

section WassersteinMetric

variable [StandardBorelSpace X]

/-- **Bonciocat–Sturm Lemma 3.6(a)**: `d_W^{+h}(μ₀, μ₁) ≤ d_W(μ₀, μ₁)` for `0 ≤ h`. -/
theorem perturbedWassersteinPlus_le {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinPlus h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≤ dist μ₀ μ₁ := by
  rw [perturbedWassersteinPlus, TauCeti.WassersteinSpace.dist_def]
  exact ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁)
    (perturbedWassersteinEDistPlus_le_wassersteinEDist hh _ _)

/-- **Bonciocat–Sturm Lemma 3.6(b)**: `d_W(μ₀, μ₁) ≤ d_W^{+h}(μ₀, μ₁) + h` for `0 ≤ h`. -/
theorem le_perturbedWassersteinPlus_add {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    dist μ₀ μ₁ ≤
      perturbedWassersteinPlus h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) + h := by
  rw [perturbedWassersteinPlus, TauCeti.WassersteinSpace.dist_def]
  have hfin := perturbedWassersteinEDistPlus_ne_top hh μ₀ μ₁
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩)
    (wassersteinEDist_le_perturbedWassersteinEDistPlus_add hh
      ((μ₀ : ProbabilityMeasure X) : Measure X) ((μ₁ : ProbabilityMeasure X) : Measure X))
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hh] at hle

/-- **Bonciocat–Sturm Lemma 3.6(c)**: `d_W(μ₀, μ₁) ≤ d_W^{-h}(μ₀, μ₁)` for `0 ≤ h`. -/
theorem le_perturbedWassersteinMinus {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    dist μ₀ μ₁ ≤
      perturbedWassersteinMinus h
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  rw [perturbedWassersteinMinus, TauCeti.WassersteinSpace.dist_def]
  exact ENNReal.toReal_mono (perturbedWassersteinEDistMinus_ne_top hh μ₀ μ₁)
    (wassersteinEDist_le_perturbedWassersteinEDistMinus hh _ _)

/-- **Bonciocat–Sturm Lemma 3.6(d)**: `d_W^{-h}(μ₀, μ₁) ≤ d_W(μ₀, μ₁) + h` for `0 ≤ h`. -/
theorem perturbedWassersteinMinus_le_add {h : ℝ} (hh : 0 ≤ h)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    perturbedWassersteinMinus h
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≤ dist μ₀ μ₁ + h := by
  rw [perturbedWassersteinMinus, TauCeti.WassersteinSpace.dist_def]
  have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
    (perturbedWassersteinEDistMinus_le_wassersteinEDist_add hh
      ((μ₀ : ProbabilityMeasure X) : Measure X) ((μ₁ : ProbabilityMeasure X) : Measure X))
  rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hh] at hle

end WassersteinMetric

end PerturbedWasserstein

/-! ### 3. Monotonicity of `distortionTau` in the Distance Argument -/

/-- For `0 ≤ K`, `1 ≤ N'`, `s ∈ [0, 1]`, and `0 ≤ θ₁ ≤ θ₂`, Sturm's distortion coefficient
`τ_{K, N'}^{(s)}(θ)` is non-decreasing in `θ`. -/
theorem distortionTau_mono_theta {K N' s θ₁ θ₂ : ℝ}
    (hK : 0 ≤ K) (hN' : 1 ≤ N') (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) :
    TauCeti.distortionTau K N' s θ₁ ≤ TauCeti.distortionTau K N' s θ₂ := by
  have hsq : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
  have hKθ : K * θ₁ ^ 2 ≤ K * θ₂ ^ 2 := mul_le_mul_of_nonneg_left hsq hK
  rcases lt_or_eq_of_le hN' with hN1 | rfl
  · rcases le_or_gt ((N' - 1) * Real.pi ^ 2) (K * θ₂ ^ 2) with htop | hlt
    · rw [TauCeti.distortionTau_eq_top_of_le hN1 htop]
      exact le_top
    · rw [TauCeti.distortionTau_of_one_lt hN1 (hKθ.trans_lt hlt),
        TauCeti.distortionTau_of_one_lt hN1 hlt]
      gcongr
      · exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hN1)).mpr hN1.le)
      · exact TauCeti.distortionSigma_mono hs.1 hs.2
          (div_le_div_of_nonneg_right hKθ (sub_pos.mpr hN1).le)
  · rcases lt_or_ge 0 (K * θ₂ ^ 2) with hpos | hnonpos
    · rw [TauCeti.distortionTau_one_eq_top_of_pos hpos]
      exact le_top
    · rw [TauCeti.distortionTau_one_of_nonpos (hKθ.trans hnonpos),
        TauCeti.distortionTau_one_of_nonpos hnonpos]

/-- For `K ≤ 0`, `1 ≤ N'`, `s ∈ [0, 1]`, and `0 ≤ θ₁ ≤ θ₂`, Sturm's distortion coefficient
`τ_{K, N'}^{(s)}(θ)` is non-increasing in `θ`. -/
theorem distortionTau_anti_theta_of_nonpos {K N' s θ₁ θ₂ : ℝ}
    (hK : K ≤ 0) (hN' : 1 ≤ N') (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) :
    TauCeti.distortionTau K N' s θ₂ ≤ TauCeti.distortionTau K N' s θ₁ := by
  have hsq : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
  have hKθ : K * θ₂ ^ 2 ≤ K * θ₁ ^ 2 := mul_le_mul_of_nonpos_left hsq hK
  have hKθ₁ : K * θ₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg θ₁)
  rcases lt_or_eq_of_le hN' with hN1 | rfl
  · have hπ : 0 < (N' - 1) * Real.pi ^ 2 := mul_pos (sub_pos.mpr hN1) (sq_pos_of_pos Real.pi_pos)
    rw [TauCeti.distortionTau_of_one_lt hN1 ((hKθ.trans hKθ₁).trans_lt hπ),
      TauCeti.distortionTau_of_one_lt hN1 (hKθ₁.trans_lt hπ)]
    gcongr
    · exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hN1)).mpr hN1.le)
    · exact TauCeti.distortionSigma_mono hs.1 hs.2
        (div_le_div_of_nonneg_right hKθ (sub_pos.mpr hN1).le)
  · rw [TauCeti.distortionTau_one_of_nonpos (hKθ.trans hKθ₁),
      TauCeti.distortionTau_one_of_nonpos hKθ₁]

/-! ### 4. Weak-to-Strong Rough Geodesic Bridge (Bonciocat 2014, Remark 3.3) -/

/-- Parameter monotonicity of weak `h`-rough `t`-intermediate points. -/
theorem IsRoughIntermediate.mono {Y : Type*} [PseudoMetricSpace Y]
    {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) {y₀ y₁ : Y} {t : ℝ} {yₜ : Y}
    (h : IsRoughIntermediate h₁ y₀ y₁ t yₜ) :
    IsRoughIntermediate h₂ y₀ y₁ t yₜ :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Parameter monotonicity of strong `h`-rough `t`-intermediate points for `0 ≤ h₁ ≤ h₂`. -/
theorem IsStrongRoughIntermediate.mono {Y : Type*} [PseudoMetricSpace Y]
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) {y₀ y₁ : Y} {t : ℝ} {yₜ : Y}
    (h : IsStrongRoughIntermediate h₁ y₀ y₁ t yₜ) :
    IsStrongRoughIntermediate h₂ y₀ y₁ t yₜ := by
  unfold IsStrongRoughIntermediate at h ⊢
  have hsq : h₁ ^ 2 ≤ h₂ ^ 2 := by nlinarith
  linarith

/-- **Unconditional Weak-to-Strong Rough Geodesic Bridge** (Bonciocat 2014, Remark 3.3):
valid for all `0 ≤ D` and `0 ≤ h₀` (including `h₀ > D`). -/
theorem isStrongRoughIntermediate_of_isRoughIntermediate {Y : Type*} [PseudoMetricSpace Y]
    {D h₀ : ℝ} (hD : 0 ≤ D) (hh₀ : 0 ≤ h₀) {y₀ y₁ yₜ : Y} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd₀₁ : dist y₀ y₁ ≤ D) (hd₀ₜ : dist y₀ yₜ ≤ D) (hdₜ₁ : dist yₜ y₁ ≤ D)
    (hrough : IsRoughIntermediate h₀ y₀ y₁ t yₜ) :
    IsStrongRoughIntermediate (Real.sqrt (2 * D * h₀)) y₀ y₁ t yₜ := by
  unfold IsStrongRoughIntermediate
  have ha := sq_le_sq_add_mul_of_le_add dist_nonneg (mul_nonneg ht.1 dist_nonneg)
    hd₀ₜ hh₀ hrough.1
  have hb := sq_le_sq_add_mul_of_le_add dist_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg) hdₜ₁ hh₀ hrough.2
  have hcomb := strong_rough_linear_comb hD hh₀ ht.1 ht.2 dist_nonneg hd₀₁ ha hb
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * D * h₀)]

/-! ### 5. Rough Curvature Monotonicity and Bounded-Diameter `RoughCD → RoughCDs` Bridge -/

section RoughCurvatureBridge

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y]

/-- Monotonicity of `RoughCD` in the roughness parameter `0 ≤ h₁ ≤ h₂` (`1 ≤ N`). -/
theorem RoughCD.mono_h {M : TauCeti.MetricMeasureSpace Y} {h₁ h₂ K N : ℝ}
    (hN : 1 ≤ N) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hCD : RoughCD M h₁ K N) :
    RoughCD M h₂ K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hrough.mono hh, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono fun z ↦ add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht'
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht'
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)

/-- Monotonicity of `RoughCDs` in the roughness parameter `0 ≤ h₁ ≤ h₂` (`1 ≤ N`). -/
theorem RoughCDs.mono_h {M : TauCeti.MetricMeasureSpace Y} {h₁ h₂ K N : ℝ}
    (hN : 1 ≤ N) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hCDs : RoughCDs M h₁ K N) :
    RoughCDs M h₂ K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCDs hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hstrong, hS⟩ := hall t ht
  refine ⟨η, hacη, hbη, hstrong.mono hh₁ hh, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine lintegral_mono fun z ↦ add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht'
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht'
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)
  · rcases le_or_gt 0 K with hK | hK
    · exact distortionTau_mono_theta hK hN1 ht
        (roughTheta_nonneg (hh₁.trans hh) dist_nonneg) (roughTheta_anti_h_of_nonneg hK hh)
    · exact distortionTau_anti_theta_of_nonpos hK.le hN1 ht
        (roughTheta_nonneg hh₁ dist_nonneg) (roughTheta_mono_h_of_neg hK hh)

/-- On any bounded metric space of diameter at most `D`, the `2`-Wasserstein distance between any
two laws in `WassersteinSpace 2 Y` is at most `D`. -/
theorem wassersteinSpace_dist_le_of_diam_univ_le [BoundedSpace Y] {D : ℝ} (hD : 0 ≤ D)
    (hdiam : Metric.diam (Set.univ : Set Y) ≤ D)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 Y) :
    dist μ₀ μ₁ ≤ D := by
  have hq := TauCeti.isCoupling_prod
    ((μ₀ : ProbabilityMeasure Y) : Measure Y)
    ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  have : IsProbabilityMeasure
      (((μ₀ : ProbabilityMeasure Y) : Measure Y).prod
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)) := hq.isProbabilityMeasure
  have hed : TauCeti.wassersteinEDist 2
      ((μ₀ : ProbabilityMeasure Y) : Measure Y)
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤ ENNReal.ofReal D := by
    calc TauCeti.wassersteinEDist 2
          ((μ₀ : ProbabilityMeasure Y) : Measure Y)
          ((μ₁ : ProbabilityMeasure Y) : Measure Y)
        ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) 2
            (((μ₀ : ProbabilityMeasure Y) : Measure Y).prod
              ((μ₁ : ProbabilityMeasure Y) : Measure Y)) :=
          TauCeti.wassersteinEDist_le hq 2
      _ ≤ ENNReal.ofReal D •
            (((μ₀ : ProbabilityMeasure Y) : Measure Y).prod
              ((μ₁ : ProbabilityMeasure Y) : Measure Y)) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
          refine eLpNorm_le_of_ae_eNorm_bound measurable_edist.aestronglyMeasurable
            (.of_forall fun z ↦ ?_)
          rw [eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal
            ((Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
              (mem_univ z.1) (mem_univ z.2)).trans hdiam)
      _ = ENNReal.ofReal D := by simp
  rw [TauCeti.WassersteinSpace.dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hD)

private theorem roughTheta_sqrt_two_mul_le_of_le_diam {K D h₀ d : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hh₀ : 0 ≤ h₀) (hdD : d ≤ D) :
    roughTheta K (Real.sqrt (2 * D * h₀)) d ≤ roughTheta K h₀ d := by
  rcases le_or_gt h₀ (2 * D) with hle | hgt
  · refine roughTheta_anti_h_of_nonneg hK ?_
    conv_lhs => rw [← Real.sqrt_sq hh₀]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [roughTheta_of_nonneg hK, roughTheta_of_nonneg hK]
    have hDle : D ≤ Real.sqrt (2 * D * h₀) := by
      conv_lhs => rw [← Real.sqrt_sq hD]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hneg : d - Real.sqrt (2 * D * h₀) ≤ 0 := by linarith
    rw [max_eq_right hneg]
    exact le_max_right _ _

/-- **Weak-to-Strong `RoughCD → RoughCDs` Bridge on Bounded Spaces** (Bonciocat 2014, Remark 3.3):
on `[BoundedSpace Y]` with `diam univ ≤ D` (`0 ≤ D`, `0 ≤ h₀`, `0 ≤ K`, `1 ≤ N`), weak
`RoughCD M h₀ K N` implies strong `RoughCDs M (Real.sqrt (2 * D * h₀)) K N` unconditionally
(including when `h₀ > D`). -/
theorem roughCDs_of_roughCD_of_diam_le [BoundedSpace Y]
    {M : TauCeti.MetricMeasureSpace Y} {D h₀ K N : ℝ}
    (hD : 0 ≤ D) (hh₀ : 0 ≤ h₀) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hdiam : Metric.diam (Set.univ : Set Y) ≤ D)
    (hCD : RoughCD M h₀ K N) :
    RoughCDs M (Real.sqrt (2 * D * h₀)) K N := by
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq, fun t ht ↦ ?_⟩
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  have hstrong : IsStrongRoughIntermediate (Real.sqrt (2 * D * h₀)) μ₀ μ₁ t η :=
    isStrongRoughIntermediate_of_isRoughIntermediate hD hh₀ ht
      (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam μ₀ μ₁)
      (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam μ₀ η)
      (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam η μ₁) hrough
  refine ⟨η, hacη, hbη, hstrong, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hN1 : 1 ≤ N' := hN.trans hN'
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hsqrt : 0 ≤ Real.sqrt (2 * D * h₀) := Real.sqrt_nonneg _
  refine lintegral_mono fun z ↦ ?_
  have hzD : dist z.1 z.2 ≤ D :=
    (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ z.1) (mem_univ z.2)).trans hdiam
  have hθle := roughTheta_sqrt_two_mul_le_of_le_diam hK hD hh₀ hzD
  exact add_le_add
    (mul_le_mul_left
      (distortionTau_mono_theta hK hN1 ht' (roughTheta_nonneg hsqrt dist_nonneg) hθle) _)
    (mul_le_mul_left
      (distortionTau_mono_theta hK hN1 ht (roughTheta_nonneg hsqrt dist_nonneg) hθle) _)

end RoughCurvatureBridge

end RoughRicciPolytopes

end
