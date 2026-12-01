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

public import RoughRicciPolytopes.Midsphere3.EquatorialSeparation
public import RoughRicciPolytopes.RoughTransport.PositiveRoughConsequences
public import RoughRicciPolytopes.Polytopes.RadialBiLipschitz
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets

/-!
# Functional Consequences on Canonical Midspheres & $I_4$ Projected-Path Counterexample (`V7-W2`)

This module formalizes §4.3 (`prop:pos-roughBS-3polyhedra`, `cor:pos-roughBS-consequences`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1559–1656) and §2.2 Remark 1
(`rem:edge-length-scale-2L`, L679–696):

1. **`prop_pos_roughBS_3polyhedra_v7` (V7 Proposition 16, Parts 1–5, L1559–1603)**:
   bundles the Sturm distance bound $\mathbb{D} \le r_{\max}$, sharp $\varepsilon = 0$ weak
   $h\text{-}\mathsf{CD}(1 / r_{\mathrm{mid}}^2, 2)$ and $h\text{-}\mathrm{Curv} \ge
   1 / r_{\mathrm{mid}}^2$ for $h \ge 4 r_{\max}$, strong
   $h\text{-}\mathsf{CD}^s(1 / r_{\mathrm{mid}}^2, 2)$ for
   $h \ge h_s = \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}$, vacuity at $h \ge \pi r_{\mathrm{mid}}$,
   spherical-cap vertex-count thresholds ($7 \le N_V$ weak, $27 \le N_V$ strong) with
   $P_{\mathrm{can}}(I_1)$ certification, and fixed-parameter / asymptotic equatorial cycle
   separation along $E_{2q}$.
2. **`cor_pos_roughBS_consequences` (V7 Corollary 17, Parts 1–5, L1605–1656)**:
   applies `thm_BS_B_positive_consequences` (`V7-W1` Theorem 8) to
   `canonicalProbSkeletonSphereSpace C` at $K = 1 / r_{\mathrm{mid}}^2, N = 2$, proving all five
   functional and geometric inequalities ($h$-Talagrand, Marton & sub-Gaussian concentration,
   Bobkov–Götze Lipschitz MGF, spherical rough Brunn–Minkowski, and rough Bonnet–Myers), all
   symbolic non-vacuity thresholds on $r_{\max} / r_{\mathrm{mid}}$, and concrete instantiation on
   `canonicalIcosahedronI1_midsphere`.
3. **`thm_I4_projected_path_fails_pure_additive` (V7 Remark 1, L679–696)**:
   establishes $3 \cdot 2^k \le \Delta(I_k)$ and
   $\ell_S(I_k) \ge \arccos(1 / \sqrt{5}) / 2^k$ across all dyadic subdivisions $k \in \mathbb{N}$
   via a $1$-Lipschitz vertex potential and the spherical Gram-determinant midline inequality,
   deduces $\operatorname{diam}(V', d_{G'}^{\mathrm{path}}) \ge 3\arccos(1 / \sqrt{5}) >
   \pi + 2 L_S$ on $I_4$ ($N_V = 2562$) via `lem_comb_vs_sphericalPath_diam_minEdge`, and refutes
   pure additive ($\Lambda = 1$) strong $(2 L_S)\text{-}\mathsf{CD}^s(1, 2)$ by `thm_Bonciocat_BM`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 0. Pre-Verified Algebraic & Threshold Helper Lemmas (`tier: T0`) -/

-- tier: T0
theorem v7_midsphere_marton_threshold_alg {r_mid r_max g : ℝ} (hmid : 0 < r_mid)
    (hrat : r_max / r_mid < (Real.pi - g) / 8) :
    8 * r_max + r_mid * g < Real.pi * r_mid := by
  have h1 : r_max < (Real.pi - g) / 8 * r_mid := (div_lt_iff₀ hmid).mp hrat
  linarith

-- tier: T0
theorem v7_midsphere_strong_half_sq_alg {r_mid r_max : ℝ} (hmid : 0 < r_mid)
    (hrat : r_max / r_mid < Real.pi / 32) :
    8 * Real.pi * r_mid * r_max < (Real.pi * r_mid / 2) ^ 2 := by
  have h1 : r_max < Real.pi / 32 * r_mid := (div_lt_iff₀ hmid).mp hrat
  have hpi : 0 < Real.pi * r_mid := mul_pos Real.pi_pos hmid
  nlinarith

-- tier: T0
theorem v7_midsphere_gauss_threshold_alg {r_mid r_max g : ℝ} (hmid : 0 < r_mid)
    (hrat : r_max / r_mid < (Real.pi - 2 * g) / 16) :
    2 * r_mid * g + 16 * r_max < Real.pi * r_mid := by
  have h1 : r_max < (Real.pi - 2 * g) / 16 * r_mid := (div_lt_iff₀ hmid).mp hrat
  linarith

-- tier: T0
theorem v7_cross3_sq_eq_gram_det (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) :
    ((u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2) ^ 2 =
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) +
        2 * (u0 * v0 + u1 * v1 + u2 * v2) * (v0 * w0 + v1 * w1 + v2 * w2) *
          (w0 * u0 + w1 * u1 + w2 * u2) -
        (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 * w0 + v1 * w1 + v2 * w2) ^ 2 -
        (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 -
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) * (u0 * v0 + u1 * v1 + u2 * v2) ^ 2 := by
  ring

-- tier: T0
theorem v7_unit_gram_det_factor (ca cb cc : ℝ) :
    1 + 2 * (2 * cc ^ 2 - 1) * (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) -
        (2 * cc ^ 2 - 1) ^ 2 - (2 * ca ^ 2 - 1) ^ 2 - (2 * cb ^ 2 - 1) ^ 2 =
      4 * (1 - ca ^ 2 - cb ^ 2 - cc ^ 2 + 2 * ca * cb * cc) *
        (ca ^ 2 + cb ^ 2 + cc ^ 2 + 2 * ca * cb * cc - 1) := by
  ring

-- tier: T0
theorem v7_smid_sub_shalf_eq {ca cb cc : ℝ} (hca : ca ≠ 0) (hcb : cb ≠ 0)
    (hcc : 1 + cc ≠ 0) :
    ((1 - cc ^ 2) - (ca - cb) ^ 2) / (4 * ca * cb) - (1 - cc ^ 2) / (2 * (1 + cc)) =
      (1 - ca ^ 2 - cb ^ 2 - cc ^ 2 + 2 * ca * cb * cc) / (4 * ca * cb) := by
  field_simp [hca, hcb, hcc]
  ring

-- tier: T0
theorem v7_ico_combDiam_4 : 3 * 2 ^ 4 = 48 := by
  norm_num

/-! ### 1. Probability, Support, & Entropy Infrastructure on `canonicalProbSkeletonSphereSpace` -/

section CanonicalProbSpaceProps

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

instance instDiscreteMeasurableSpaceCanonicalProbNetCarrier :
    DiscreteMeasurableSpace (canonicalProbVoronoiDiscretization C).NetCarrier :=
  ⟨fun S ↦ (isOpen_discrete S).measurableSet⟩

theorem canonicalProbSkeletonSphereSpace_reference :
    (canonicalProbSkeletonSphereSpace C).reference =
      (canonicalProbVoronoiDiscretization C).discreteMeasure :=
  TauCeti.MetricMeasureSpace.reference_ofFinite _

theorem canonicalProbSkeletonSphereSpace_support_eq_univ :
    (canonicalProbSkeletonSphereSpace C).support = Set.univ := by
  have : (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference.IsOpenPosMeasure := by
    rw [SphereProbMMS_reference]
    exact isOpenPosMeasure_roundSphereProbMeasure 2 C.c C.r_mid_pos
  exact (canonicalProbVoronoiDiscretization C).support_discreteMMS_eq_univ

/-- Gate L4 strict positivity: every singleton of `canonicalProbSkeletonSphereSpace C` has strictly
positive Voronoi cell mass $m_V(\{y\}) > 0$. -/
theorem canonicalProbSkeletonSphereSpace_singleton_pos
    (y : (canonicalProbVoronoiDiscretization C).NetCarrier) :
    0 < (canonicalProbSkeletonSphereSpace C).reference {y} := by
  have : (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference.IsOpenPosMeasure := by
    rw [SphereProbMMS_reference]
    exact isOpenPosMeasure_roundSphereProbMeasure 2 C.c C.r_mid_pos
  let D := canonicalProbVoronoiDiscretization C
  rcases y with ⟨_, ⟨i, rfl⟩⟩
  have hpos : 0 < D.cellMass i := D.cellMass_pos i
  rw [canonicalProbSkeletonSphereSpace_reference]
  change 0 < D.discreteMeasure {D.netPoint i}
  rw [VoronoiDiscretization.discreteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : D.cellMass i = (D.cellMass i • Measure.dirac (D.netPoint i)) {D.netPoint i} := by
    simp [Measure.dirac_apply' (D.netPoint i) (measurableSet_singleton _)]
  exact lt_of_lt_of_le (hterm ▸ hpos)
    (Finset.single_le_sum
      (f := fun j : Fin D.k ↦ (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i})
      (fun _ _ ↦ zero_le) (Finset.mem_univ i))

instance instIsProbabilityMeasureCanonicalProbSkeleton :
    IsProbabilityMeasure (canonicalProbSkeletonSphereSpace C).reference := by
  let D := canonicalProbVoronoiDiscretization C
  refine ⟨?_⟩
  rw [canonicalProbSkeletonSphereSpace_reference]
  change D.discreteMeasure Set.univ = 1
  rw [VoronoiDiscretization.discreteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : ∀ i : Fin D.k,
      (D.cellMass i • Measure.dirac (D.netPoint i)) Set.univ = D.cellMass i := fun i ↦ by
    simp [Measure.dirac_apply' (D.netPoint i) MeasurableSet.univ]
  simp_rw [hterm, VoronoiDiscretization.cellMass]
  have hbi : (∑ i ∈ (Finset.univ : Finset (Fin D.k)),
      (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference (D.cell i)) =
      (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference
        (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), D.cell i) :=
    (measure_biUnion_finset (fun i _ j _ hij ↦ D.pairwise_disjoint_cell hij)
      (fun i _ ↦ D.measurableSet_cell i)).symm
  have hun : (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), D.cell i) = Set.univ := by
    simpa using D.iUnion_cell
  rw [hbi, hun, measure_univ]

theorem canonicalProbSkeletonSphereSpace_isBounded_support :
    Bornology.IsBounded (canonicalProbSkeletonSphereSpace C).support :=
  BoundedSpace.bounded_univ.subset (Set.subset_univ _)

theorem canonicalProbSkeletonSphereSpace_boltzmannEntropy_ne_top
    (ν : Measure (canonicalProbVoronoiDiscretization C).NetCarrier) [IsProbabilityMeasure ν] :
    TauCeti.boltzmannEntropy (canonicalProbSkeletonSphereSpace C).reference ν ≠ ⊤ := by
  obtain ⟨_, _, _, hEnt⟩ := finite_discrete_entropies
    (canonicalProbSkeletonSphereSpace C).reference ν
    (canonicalProbSkeletonSphereSpace_singleton_pos C)
  rw [hEnt]
  exact EReal.coe_ne_top _

theorem canonicalProbSkeletonSphereSpace_measure_ne_zero_of_nonempty
    {A : Set (canonicalProbVoronoiDiscretization C).NetCarrier} (hA : A.Nonempty) :
    (canonicalProbSkeletonSphereSpace C).reference A ≠ 0 := by
  obtain ⟨y, hy⟩ := hA
  have hpos := canonicalProbSkeletonSphereSpace_singleton_pos C y
  exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy))).ne'

/-- When every pairwise distance on `X` is bounded by `h`, `d_W^{+h}(ν₀, ν₁) = 0` for all
probability measures `ν₀, ν₁` (`prop:pos-roughBS-3polyhedra` Part 4). -/
theorem perturbedWassersteinPlus_eq_zero_of_forall_dist_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {h : ℝ}
    (hd : ∀ x y : X, dist x y ≤ h) (ν₀ ν₁ : Measure X)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    perturbedWassersteinPlus h ν₀ ν₁ = 0 := by
  have hc : TauCeti.IsCoupling (ν₀.prod ν₁) ν₀ ν₁ :=
    { fst_eq := Measure.fst_prod
      snd_eq := Measure.snd_prod }
  have hed0 : perturbedWassersteinEDistPlus h ν₀ ν₁ = 0 := by
    refine le_antisymm ?_ zero_le
    refine iInf₂_le_of_le (ν₀.prod ν₁) hc ?_
    have hzero : ∀ p : X × X, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) = 0 := fun p ↦ by
      have hsub : dist p.1 p.2 - h ≤ 0 := sub_nonpos.mpr (hd p.1 p.2)
      rw [max_eq_right hsub, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    simp_rw [hzero]
    simp
  rw [perturbedWassersteinPlus, hed0, ENNReal.toReal_zero]

end CanonicalProbSpaceProps

/-! ### 2. V7 Proposition 16 (`prop_pos_roughBS_3polyhedra_v7`, Parts 1–5) -/

/-- **Proposition 16 (`prop:pos-roughBS-3polyhedra`, `AlexandrovSpectralPolytopes-V7-2026.tex`
L1559–1603)**:
complete five-part positive midsphere rough-curvature and equatorial-separation theorem on any
convex $3$-polytope `P : ConvexPolytope 3` with canonical midsphere `C : CanonicalMidsphere3 P`. -/
theorem prop_pos_roughBS_3polyhedra_v7 (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) :
    let K := 1 / C.r_mid ^ 2
    let r_max := maxVoronoiRadius C
    let h₀ := 4 * r_max
    let h_s := Real.sqrt (8 * Real.pi * C.r_mid * r_max)
    let M_V := canonicalProbSkeletonSphereSpace C
    -- (1) Normalized Sturm distance bound `𝔻 ≤ r_max` & support / diameter properties
    (M_V.support = Set.univ ∧
      Metric.diam M_V.support ≤ Real.pi * C.r_mid ∧
      TauCeti.sturmEDist 2
        (SphereProbMMS 2 C.c C.r_mid C.r_mid_pos).reference M_V.reference ≤
        ENNReal.ofReal r_max) ∧
    -- (2) Weak `h-CD(1 / r_mid^2, 2)` and `h-Curv ≥ 1 / r_mid^2` for all `h ≥ 4 * r_max`
    (∀ h : ℝ, h₀ ≤ h →
      RoughCD M_V h K 2 ∧ RoughCurv M_V h K ∧
      RoughCD (canonicalSkeletonSphereSpace C) h K 2 ∧
      RoughCurv (canonicalSkeletonSphereSpace C) h K) ∧
    -- (3) Strong `h-CD^s(1 / r_mid^2, 2)` at `h_s = √(8π r_mid r_max)` and all `h ≥ h_s`
    (∀ h : ℝ, h_s ≤ h →
      RoughCDs M_V h K 2 ∧ RoughCDs (canonicalSkeletonSphereSpace C) h K 2) ∧
    -- (4) Vacuity at `h ≥ π * r_mid`, spherical-cap vertex-count thresholds, & `P_can(I_1)` witness
    ((∀ {h : ℝ}, Real.pi * C.r_mid ≤ h →
        ∀ (ν₀ ν₁ : Measure (canonicalProbVoronoiDiscretization C).NetCarrier)
          [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁],
          perturbedWassersteinPlus h ν₀ ν₁ = 0) ∧
      (h₀ < Real.pi * C.r_mid → r_max < (Real.pi / 4) * C.r_mid ∧ 7 ≤ Fintype.card P.Vertex) ∧
      (h_s < Real.pi * C.r_mid → r_max < (Real.pi / 8) * C.r_mid ∧ 27 ≤ Fintype.card P.Vertex) ∧
      Fintype.card canonicalIcosahedronI1.Vertex = 42 ∧
      maxVoronoiRadius canonicalIcosahedronI1_midsphere /
          canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 8 ∧
      4 * maxVoronoiRadius canonicalIcosahedronI1_midsphere <
        Real.pi * canonicalIcosahedronI1_midsphere.r_mid ∧
      Real.sqrt (8 * Real.pi * canonicalIcosahedronI1_midsphere.r_mid *
          maxVoronoiRadius canonicalIcosahedronI1_midsphere) <
        Real.pi * canonicalIcosahedronI1_midsphere.r_mid) ∧
    -- (5) Fixed-parameter (`E_2`) and asymptotic (`E_{2q}`) equatorial cycle separation
    ((∀ h : ℝ, 0 ≤ h → h < (Real.pi / 3) * C.r_mid →
        ¬ RoughCD (equatorialCycle 1 C.c C.r_mid C.r_mid_pos) h K 2) ∧
      (∀ h : ℝ, 0 ≤ h → h < (Real.pi / 2) * C.r_mid →
        ¬ RoughCDs (equatorialCycle 1 C.c C.r_mid C.r_mid_pos) h K 2) ∧
      (∀ q : ℕ, 1 ≤ q →
        TauCeti.sturmEDist 2
          (SphereProbMMS 1 0 C.r_mid C.r_mid_pos).reference
          (equatorialCycle q C.c C.r_mid C.r_mid_pos).reference ≤
          ENNReal.ofReal (Real.pi * C.r_mid / (2 * (q : ℝ)))) ∧
      Tendsto (fun q : ℕ ↦ Real.pi * C.r_mid / (2 * (q : ℝ))) atTop (nhds 0) ∧
      ¬ (SphereProbMMS 1 0 C.r_mid C.r_mid_pos).CurvatureDimensionInfinity K ∧
      (∀ h : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ h q) → Tendsto h atTop (nhds 0) →
        ¬ (∀ᶠ q in atTop, RoughCD (equatorialCycle q C.c C.r_mid C.r_mid_pos) (h q) K 2) ∧
        ¬ (∀ᶠ q in atTop, RoughCurv (equatorialCycle q C.c C.r_mid C.r_mid_pos) (h q) K))) := by
  dsimp only
  obtain ⟨hsturm, hweak, hs_unnorm, hs_prob, _⟩ := prop_pos_roughBS_3polyhedra_sharp P C
  obtain ⟨hthresh, hI1_card, hI1_w, hI1_s⟩ := thm_midsphere3_card_thresholds
  have hI1_rat := prop_canonical_I1_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heq := prop_equatorial_fixedKND_separation C.c C.r_mid_pos
  have hsupp := canonicalProbSkeletonSphereSpace_support_eq_univ C
  have hdiam : Metric.diam (canonicalProbSkeletonSphereSpace C).support ≤ Real.pi * C.r_mid := by
    rw [hsupp]
    exact canonicalSkeleton_diam_univ_le C
  have hhs_nn : 0 ≤ Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) := Real.sqrt_nonneg _
  have h1le2 : (1 : ℝ) ≤ 2 := by norm_num
  refine ⟨⟨hsupp, hdiam, ?_⟩,
    fun h hh ↦ ⟨(hweak h hh).2.2.1, (hweak h hh).2.2.2, (hweak h hh).1, (hweak h hh).2.1⟩,
    fun h hh ↦ ⟨hs_prob.mono_h h1le2 hhs_nn hh, hs_unnorm.mono_h h1le2 hhs_nn hh⟩,
    ⟨fun {h} hh ν₀ ν₁ ↦ by
        intro hprob₀ hprob₁
        exact @perturbedWassersteinPlus_eq_zero_of_forall_dist_le _ _ _ h
          (fun x y ↦ (canonicalSkeleton_dist_le_pi_mul_r_mid C x y).trans hh)
          ν₀ ν₁ hprob₀ hprob₁,
      (hthresh P C).1, (hthresh P C).2, hI1_card, hI1_rat, hI1_w, hI1_s⟩,
    ⟨heq.2.2.1.1, heq.2.2.1.2, fun q hq ↦ (heq.1 q hq).2.2.2.2,
      heq.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2.2⟩⟩
  rw [canonicalProbSkeletonSphereSpace_reference]
  exact hsturm

/-! ### 3. V7 Corollary 17 (`cor_pos_roughBS_consequences`, Parts 1–5 & Thresholds) -/

/-- Symbolic non-vacuity thresholds of **Corollary 17 Part (2)** (`cor:pos-roughBS-consequences`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1620–1626, per Board `#99` `ALERT-3` & `ALERT-8`),
proved unconditionally for every canonical midsphere witness `C : CanonicalMidsphere3 P`:
1. `r_max / r_mid < (π - √(2 log 2)) / 8` implies Marton concentration at `h₀ = 4 r_max` is
   strictly `< 1` at a radius `r ∈ (8 r_max, π r_mid)`;
2. `r_max / r_mid < (π - 2√(2 log 2)) / 8` implies Marton concentration at `h₀ = 4 r_max` drops
   strictly below `1 / 2` at a radius `r ∈ (8 r_max, π r_mid)`;
3. `r_max / r_mid < π / 32` implies the strong scale satisfies `h_s / (π r_mid) < 1 / 2`;
4. `r_max / r_mid < (π - 2√(2 log 2)) / 16` implies the sub-Gaussian `e^{-K r^2 / 8}` bound
   activates strictly below `π r_mid`. -/
theorem cor_midsphere_symbolic_thresholds {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    let r_mid := C.r_mid
    let r_max := maxVoronoiRadius C
    let h₀ := 4 * r_max
    let h_s := Real.sqrt (8 * Real.pi * r_mid * r_max)
    let M_V := canonicalProbSkeletonSphereSpace C
    -- (a) Marton `< 1` below `π * r_mid`
    (r_max / r_mid < (Real.pi - Real.sqrt (2 * Real.log 2)) / 8 →
      8 * r_max + r_mid * Real.sqrt (2 * Real.log 2) < Real.pi * r_mid ∧
      ∃ r ∈ Ioo (2 * h₀) (Real.pi * r_mid),
        Real.exp (-(1 / (2 * r_mid ^ 2)) *
          (max 0 (r - 2 * h₀ - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2) < 1) ∧
    -- (b) Marton `< 1 / 2` below `π * r_mid`
    (r_max / r_mid < (Real.pi - 2 * Real.sqrt (2 * Real.log 2)) / 8 →
      8 * r_max + 2 * r_mid * Real.sqrt (2 * Real.log 2) < Real.pi * r_mid ∧
      ∃ r ∈ Ioo (2 * h₀) (Real.pi * r_mid),
        Real.exp (-(1 / (2 * r_mid ^ 2)) *
          (max 0 (r - 2 * h₀ - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2) < 1 / 2) ∧
    -- (c) Strong rough Brunn–Minkowski midpoint threshold `h_s / (π * r_mid) < 1 / 2`
    (r_max / r_mid < Real.pi / 32 → h_s / (Real.pi * r_mid) < 1 / 2) ∧
    -- (d) Sub-Gaussian `e^{-r^2 / (8 r_mid^2)}` active strictly below `π * r_mid`
    (r_max / r_mid < (Real.pi - 2 * Real.sqrt (2 * Real.log 2)) / 16 →
      2 * r_mid * Real.sqrt (2 * Real.log 2) + 16 * r_max < Real.pi * r_mid ∧
      ∃ r ∈ Ioo 0 (Real.pi * r_mid),
        2 * r_mid * Real.sqrt (2 * Real.log 2) + 4 * h₀ ≤ r ∧
        roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) ∧
        Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) < 1) := by
  dsimp only
  have hmid := C.r_mid_pos
  have hrmax := maxVoronoiRadius_pos C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set g := Real.sqrt (2 * Real.log 2)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hBS := thm_BS_B_positive_consequences (canonicalProbSkeletonSphereSpace C)
  obtain ⟨_, hweak, _, _, _⟩ := prop_pos_roughBS_3polyhedra_sharp P C
  have hCurv₀ : RoughCurv (canonicalProbSkeletonSphereSpace C) (4 * maxVoronoiRadius C)
      (1 / C.r_mid ^ 2) := (hweak (4 * maxVoronoiRadius C) le_rfl).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrat
    have hlt := v7_midsphere_marton_threshold_alg hmid hrat
    refine ⟨hlt, ?_⟩
    set r₀ := (8 * maxVoronoiRadius C + C.r_mid * g + Real.pi * C.r_mid) / 2
    refine ⟨r₀, ⟨by dsimp [r₀]; nlinarith [mul_pos hmid hg_pos], by dsimp [r₀]; linarith⟩, ?_⟩
    have hpos_gap : 0 < r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g := by
      dsimp [r₀]; linarith
    rw [max_eq_right hpos_gap.le, Real.exp_lt_one_iff]
    have hsq_pos : 0 < (r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g) ^ 2 :=
      sq_pos_of_pos hpos_gap
    have hden_pos : 0 < 1 / (2 * C.r_mid ^ 2) := by positivity
    nlinarith [mul_pos hden_pos hsq_pos]
  · intro hrat
    have hrat2 : maxVoronoiRadius C / C.r_mid < (Real.pi - (2 * g)) / 8 := hrat
    have hlt_raw := v7_midsphere_marton_threshold_alg hmid hrat2
    have hlt : 8 * maxVoronoiRadius C + 2 * C.r_mid * g < Real.pi * C.r_mid := by linarith
    refine ⟨hlt, ?_⟩
    set r₀ := (8 * maxVoronoiRadius C + 2 * C.r_mid * g + Real.pi * C.r_mid) / 2
    refine ⟨r₀, ⟨by dsimp [r₀]; nlinarith [mul_pos hmid hg_pos], by dsimp [r₀]; linarith⟩, ?_⟩
    have hgap_gt : C.r_mid * g < r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g := by
      dsimp [r₀]; linarith
    have hgap_pos : 0 < r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g :=
      (mul_pos hmid hg_pos).trans hgap_gt
    rw [max_eq_right hgap_pos.le]
    have hsq_gt : (C.r_mid * g) ^ 2 < (r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g) ^ 2 :=
      pow_lt_pow_left₀ hgap_gt (by positivity) two_ne_zero
    have hg_sq : g ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
    have hexp_lt : -(1 / (2 * C.r_mid ^ 2)) *
        (r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g) ^ 2 < -Real.log 2 := by
      have heq_rhs : -(1 / (2 * C.r_mid ^ 2)) * (C.r_mid * g) ^ 2 = -Real.log 2 := by
        rw [mul_pow, hg_sq]
        field_simp [hmid.ne']
      rw [← heq_rhs]
      have hden_pos : 0 < 1 / (2 * C.r_mid ^ 2) := by positivity
      nlinarith [mul_lt_mul_of_pos_left hsq_gt hden_pos]
    calc Real.exp (-(1 / (2 * C.r_mid ^ 2)) *
            (r₀ - 2 * (4 * maxVoronoiRadius C) - C.r_mid * g) ^ 2)
        < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  · intro hrat
    have hsq := v7_midsphere_strong_half_sq_alg hmid hrat
    have hpi_mid_pos : 0 < Real.pi * C.r_mid := mul_pos Real.pi_pos hmid
    have hsqrt_lt : Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) <
        Real.pi * C.r_mid / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * C.r_mid / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    rw [div_lt_iff₀ hpi_mid_pos]
    linarith
  · intro hrat
    have hlt := v7_midsphere_gauss_threshold_alg hmid hrat
    refine ⟨hlt, ?_⟩
    set r₀ := 2 * C.r_mid * g + 16 * maxVoronoiRadius C
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; nlinarith [mul_pos hmid hg_pos]
    refine ⟨r₀, ⟨hr₀_pos, hlt⟩, by dsimp [r₀]; linarith, ?_, ?_⟩
    · have hK_pos : 0 < 1 / C.r_mid ^ 2 := canonicalMidsphere_curv_pos C
      have hg_rew : Real.sqrt (2 * Real.log 2 / (1 / C.r_mid ^ 2)) = C.r_mid * g := by
        rw [div_div_eq_mul_div, div_one, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hmid.le, mul_comm]
      have hr_ge : 2 * Real.sqrt (2 * Real.log 2 / (1 / C.r_mid ^ 2)) +
          4 * (4 * maxVoronoiRadius C) ≤ r₀ := by
        rw [hg_rew]; dsimp [r₀]; linarith
      have h1 := (hBS.2.1 (canonicalProbSkeletonSphereSpace_isBounded_support C)
        hK_pos (by positivity : 0 ≤ 4 * maxVoronoiRadius C) hCurv₀).2 hr_ge
      have hexp_eq : -(1 / C.r_mid ^ 2) * r₀ ^ 2 / 8 = -r₀ ^ 2 / (8 * C.r_mid ^ 2) := by ring
      rwa [hexp_eq] at h1
    · rw [Real.exp_lt_one_iff]
      have hpos_q : 0 < r₀ ^ 2 / (8 * C.r_mid ^ 2) := by positivity
      have hneg_eq : -r₀ ^ 2 / (8 * C.r_mid ^ 2) = -(r₀ ^ 2 / (8 * C.r_mid ^ 2)) := by ring
      linarith

/-- **Corollary 17 (`cor:pos-roughBS-consequences`, `AlexandrovSpectralPolytopes-V7-2026.tex`
L1605–1656)**:
instantiates all five consequences of positive rough curvature (`thm_BS_B_positive_consequences`)
on the canonical midsphere Voronoi space `M_V := canonicalProbSkeletonSphereSpace C` at
$K = 1 / r_{\mathrm{mid}}^2 > 0$ and $N = 2$, together with all symbolic non-vacuity thresholds on
$r_{\max} / r_{\mathrm{mid}}$ and concrete instantiation on `canonicalIcosahedronI1_midsphere`. -/
theorem cor_pos_roughBS_consequences (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) :
    let r_mid := C.r_mid
    let r_max := maxVoronoiRadius C
    let K := 1 / r_mid ^ 2
    let h₀ := 4 * r_max
    let h_s := Real.sqrt (8 * Real.pi * r_mid * r_max)
    let M_V := canonicalProbSkeletonSphereSpace C
    -- (1) Midsphere `h`-Talagrand inequality (`[BS:09]` Prop. 6.1)
    (∀ {h : ℝ}, h₀ ≤ h →
      ∀ (ν : Measure (canonicalProbVoronoiDiscretization C).NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus h ν M_V.reference ≤
          r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
    -- (2) Midsphere Marton & sub-Gaussian concentration (`[BS:09]` Prop. 6.2) + symbolic thresholds
    ((∀ {h : ℝ}, h₀ ≤ h →
        ∀ {A : Set (canonicalProbVoronoiDiscretization C).NetCarrier},
          1 / 2 ≤ (M_V.reference A).toReal → ∀ r : ℝ,
            1 - (M_V.reference (Metric.thickening r A)).toReal ≤
              Real.exp (-(1 / (2 * r_mid ^ 2)) *
                (max 0 (r - 2 * h - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * r_mid * Real.sqrt (2 * Real.log 2) + 16 * r_max ≤ r →
        roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * r_mid ^ 2))) ∧
      (r_max / r_mid < (Real.pi - Real.sqrt (2 * Real.log 2)) / 8 →
        ∃ r ∈ Ioo (2 * h₀) (Real.pi * r_mid),
          Real.exp (-(1 / (2 * r_mid ^ 2)) *
            (max 0 (r - 2 * h₀ - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2) < 1) ∧
      (r_max / r_mid < Real.pi / 32 → h_s / (Real.pi * r_mid) < 1 / 2) ∧
      (r_max / r_mid < (Real.pi - 2 * Real.sqrt (2 * Real.log 2)) / 16 →
        ∃ r ∈ Ioo 0 (Real.pi * r_mid),
          2 * r_mid * Real.sqrt (2 * Real.log 2) + 4 * h₀ ≤ r ∧
          roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) ∧
          Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) < 1)) ∧
    -- (3) Bobkov–Götze exponential integrability of Lipschitz functions (`[BS:09]` Thm. 6.3)
    (∀ {h : ℝ}, h₀ ≤ h →
      ∀ {φ : (canonicalProbVoronoiDiscretization C).NetCarrier → ℝ} {L : ℝ},
        0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * dist x y) → ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_V.reference ≤
            Real.exp (ξ * ∫ x, φ x ∂M_V.reference +
              (r_mid ^ 2 * ξ ^ 2 / 2) * L ^ 2 + h * ξ * L)) ∧
    -- (4) Spherical rough Brunn–Minkowski inequality (`[B:14]` Thm. 4.3)
    (∀ {A₀ A₁ : Set (canonicalProbVoronoiDiscretization C).NetCarrier},
      A₀.Nonempty → A₁.Nonempty →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, 2 ≤ N' → ∀ {ζ : ℝ}, h_s < ζ →
        (TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h_s A₀ A₁)).toReal *
            (M_V.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K N' t (roughThetaSet K h_s A₀ A₁)).toReal *
            (M_V.reference A₁).toReal ^ (1 / N') ≤
          (M_V.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (h_s / ζ) ^ (2 * (1 - 1 / N'))) ∧
    -- (5) Rough Bonnet–Myers bound (`[B:14]` Cor. 4.5) & concrete `P_can(I_1)` non-vacuity
    (Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
        Real.pi * r_mid + h_s ∧
      maxVoronoiRadius canonicalIcosahedronI1_midsphere /
          canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 8) := by
  dsimp only
  have hmid := C.r_mid_pos
  have hrmax := maxVoronoiRadius_pos C
  have hK_pos : 0 < 1 / C.r_mid ^ 2 := canonicalMidsphere_curv_pos C
  have hbdd := canonicalProbSkeletonSphereSpace_isBounded_support C
  obtain ⟨_, hweak, _, hs_prob, _⟩ := prop_pos_roughBS_3polyhedra_sharp P C
  have hBS := thm_BS_B_positive_consequences (canonicalProbSkeletonSphereSpace C)
  have hth := cor_midsphere_symbolic_thresholds C
  have hg_rew : Real.sqrt (2 * Real.log 2 / (1 / C.r_mid ^ 2)) =
      C.r_mid * Real.sqrt (2 * Real.log 2) := by
    have hlog2 : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul hlog2, Real.sqrt_sq hmid.le, mul_comm]
  refine ⟨?_, ⟨?_, ?_, fun h ↦ (hth.1 h).2, hth.2.2.1, fun h ↦ (hth.2.2.2 h).2⟩, ?_, ?_, ?_⟩
  · -- (1) Talagrand:
    intro h hh ν _
    have hCurv := (hweak h hh).2.2.2
    have hne_top := canonicalProbSkeletonSphereSpace_boltzmannEntropy_ne_top C ν
    have hT := hBS.1 hbdd hK_pos hCurv ν hne_top
    have hEnt_nn : 0 ≤ 2 * (TauCeti.boltzmannEntropy
        (canonicalProbSkeletonSphereSpace C).reference ν).toReal := by
      have h0 := boltzmannEntropy_nonneg_of_isProbabilityMeasure
        (canonicalProbSkeletonSphereSpace C).reference ν
      have hne_bot := TauCeti.boltzmannEntropy_ne_bot
        (m := (canonicalProbSkeletonSphereSpace C).reference) (μ := ν)
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_nonneg] at h0
      linarith
    have hrew : Real.sqrt (2 * (TauCeti.boltzmannEntropy
          (canonicalProbSkeletonSphereSpace C).reference ν).toReal / (1 / C.r_mid ^ 2)) =
        C.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy
          (canonicalProbSkeletonSphereSpace C).reference ν).toReal) := by
      rw [div_div_eq_mul_div, div_one, Real.sqrt_mul hEnt_nn, Real.sqrt_sq hmid.le, mul_comm]
    exact hT.trans_eq hrew
  · -- (2a) Marton concentration:
    intro h hh A hA2 r
    have hh0 : 0 ≤ h := (mul_pos (by norm_num) hrmax).le.trans hh
    have hCurv := (hweak h hh).2.2.2
    have hAm : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
    have hM := (hBS.2.1 hbdd hK_pos hh0 hCurv).1 hAm hA2 r
    have hK_half : -((1 / C.r_mid ^ 2) / 2) = -(1 / (2 * C.r_mid ^ 2)) := by ring
    rwa [hg_rew, hK_half] at hM
  · -- (2b) Gaussian concentration function:
    intro r hr
    have hCurv := (hweak (4 * maxVoronoiRadius C) le_rfl).2.2.2
    have hr' : 2 * Real.sqrt (2 * Real.log 2 / (1 / C.r_mid ^ 2)) +
        4 * (4 * maxVoronoiRadius C) ≤ r := by
      rw [hg_rew]; linarith
    have hG := (hBS.2.1 hbdd hK_pos (by positivity : 0 ≤ 4 * maxVoronoiRadius C) hCurv).2 hr'
    have hexp_eq : -(1 / C.r_mid ^ 2) * r ^ 2 / 8 = -r ^ 2 / (8 * C.r_mid ^ 2) := by ring
    rwa [hexp_eq] at hG
  · -- (3) Bobkov–Götze MGF:
    intro h hh φ L hL hφ ξ hξ
    have hh0 : 0 ≤ h := (mul_pos (by norm_num) hrmax).le.trans hh
    have hCurv := (hweak h hh).2.2.2
    have hMGF := hBS.2.2.1 hbdd hK_pos hh0 hCurv hL hφ hξ
    have hrew : ξ ^ 2 / (2 * (1 / C.r_mid ^ 2)) = C.r_mid ^ 2 * ξ ^ 2 / 2 := by
      field_simp [hmid.ne']
    rwa [hrew] at hMGF
  · -- (4) Spherical rough Brunn–Minkowski:
    intro A₀ A₁ hA₀ hA₁ t ht N' hN' ζ hζ
    have hBM := hBS.2.2.2.1 (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 2) hs_prob
      A₀.toFinite.isCompact A₁.toFinite.isCompact
      (canonicalProbSkeletonSphereSpace_measure_ne_zero_of_nonempty C hA₀)
      (canonicalProbSkeletonSphereSpace_measure_ne_zero_of_nonempty C hA₁)
      ht hN' hζ
    exact hBM
  · -- (5) Rough Bonnet–Myers & `P_can(I_1)` certification:
    refine ⟨?_, prop_canonical_I1_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hhs_pos : 0 < Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hmid) hrmax)
    have hBM_diam := hBS.2.2.2.2 hhs_pos hK_pos (by norm_num : (1 : ℝ) ≤ 2) hs_prob
    rw [canonicalProbSkeletonSphereSpace_support_eq_univ C] at hBM_diam
    have hsqrt_eq : Real.sqrt (((2 : ℝ) - 1) / (1 / C.r_mid ^ 2)) * Real.pi =
        Real.pi * C.r_mid := by
      have h1 : ((2 : ℝ) - 1) / (1 / C.r_mid ^ 2) = C.r_mid ^ 2 := by field_simp [hmid.ne']; ring
      rw [h1, Real.sqrt_sq hmid.le, mul_comm]
    rwa [hsqrt_eq] at hBM_diam

/-- Concrete specialization of `cor_pos_roughBS_consequences` to the $42$-vertex closed-form witness
`canonicalIcosahedronI1_midsphere` (`prop:canonical-I1-witness`, $r_{\max} / r_{\mathrm{mid}} =
\arccos(\varphi / \sqrt{3}) < \pi / 8$). -/
theorem cor_pos_roughBS_consequences_I1 :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    let M_V := canonicalProbSkeletonSphereSpace C
    let h₀ := 4 * maxVoronoiRadius C
    let h_s := Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C)
    Fintype.card P.Vertex = 42 ∧
    C.r_mid = 1 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    h₀ < Real.pi * C.r_mid ∧
    h_s < Real.pi * C.r_mid ∧
    (∀ (ν : Measure (canonicalProbVoronoiDiscretization C).NetCarrier) [IsProbabilityMeasure ν],
      perturbedWassersteinPlus h₀ ν M_V.reference ≤
        C.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
    Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
      Real.pi * C.r_mid + h_s := by
  dsimp only
  have hwit := prop_canonical_I1_witness
  have hth := thm_midsphere3_card_thresholds
  have hcor := cor_pos_roughBS_consequences canonicalIcosahedronI1 canonicalIcosahedronI1_midsphere
  exact ⟨hwit.1, hwit.2.2.2.2.2.2.2.1, hcor.2.2.2.2.2, hth.2.2.1, hth.2.2.2,
    fun ν _ ↦ hcor.1 le_rfl ν, hcor.2.2.2.2.1⟩

/-! ### 4. V7 Remark 1: $I_4$ Projected Spherical Path Counterexample (`L679–696`) -/

section I4ProjectedPathCounterexample

/-- Base $1$-Lipschitz vertex potential on the $12$-vertex icosahedron mesh `icosahedronMesh0`
measuring combinatorial distance $\{0, 1, 2, 3\}$ from vertex `0` to its antipode `3`. -/
def icoPot0 (v : Fin 12) : ℕ :=
  match v.1 with
  | 0 => 0
  | 1 | 4 | 5 | 8 | 9 => 1
  | 2 | 6 | 7 | 10 | 11 => 2
  | _ => 3

-- tier: T1
private theorem icoPot0_step_le :
    icoPot0 0 = 0 ∧
    icoPot0 3 = 3 ∧
    ∀ (t : Fin 20) (i j : Fin 3),
      (icoPot0 (rawIcoTri0 t i) : ℤ) - (icoPot0 (rawIcoTri0 t j) : ℤ) ≤ 1 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Subdivision step of a $1$-Lipschitz vertex potential on an arbitrary `SphericalTriMesh`:
doubles on parent vertices (`Sum.inl v ↦ 2 * φ v`) and sums endpoints on edge midpoints
(`Sum.inr e ↦ φ a + φ b`). -/
def meshSubPot (M : SphericalTriMesh) (φ : M.Vert → ℕ) : M.Vert ⊕ M.EdgeCanon → ℕ
  | Sum.inl v => 2 * φ v
  | Sum.inr e => φ (M.triVert e.1.1 (nextFin3 e.1.2)) + φ (M.triVert e.1.1 (prevFin3 e.1.2))

private theorem meshSubPot_edge_eq (M : SphericalTriMesh) (φ : M.Vert → ℕ) (s : M.Tri × Fin 3) :
    meshSubPot M φ (Sum.inr (M.toEdgeCanon s)) =
      φ (M.triVert s.1 (nextFin3 s.2)) + φ (M.triVert s.1 (prevFin3 s.2)) := by
  obtain ⟨_, hcanon_iff, _, _, _, _⟩ := M.subdivide_canon_and_pos
  change φ (M.triVert (M.toEdgeCanon s).1.1 (nextFin3 (M.toEdgeCanon s).1.2)) +
      φ (M.triVert (M.toEdgeCanon s).1.1 (prevFin3 (M.toEdgeCanon s).1.2)) = _
  have heq_canon : M.toEdgeCanon (M.toEdgeCanon s).1 = M.toEdgeCanon s := by
    set e := M.toEdgeCanon s
    dsimp [SphericalTriMesh.toEdgeCanon]
    rw [dite_eq_left e.2]
  rcases (hcanon_iff (M.toEdgeCanon s).1 s).mp heq_canon with h1 | h2
  · rw [h1]
  · rw [h2, M.twin_src s, M.twin_dst s, add_comm]

private theorem meshSubPot_step_le (M : SphericalTriMesh) (φ : M.Vert → ℕ)
    (hstep : ∀ (t : M.Tri) (i j : Fin 3), (φ (M.triVert t i) : ℤ) - (φ (M.triVert t j) : ℤ) ≤ 1) :
    ∀ (t_sub : M.Tri × (Fin 3 ⊕ Unit)) (i j : Fin 3),
      (meshSubPot M φ (M.subTriVert t_sub i) : ℤ) -
        (meshSubPot M φ (M.subTriVert t_sub j) : ℤ) ≤ 1 := by
  have hfin3_prev : ∀ {c r : Fin 3}, r ≠ c → r ≠ nextFin3 c → r = prevFin3 c := by
    intro c r hrc hrn
    fin_cases c <;> fin_cases r <;>
      first | exact (hrc rfl).elim | exact (hrn rfl).elim | rfl
  have hfin3_np : ∀ c : Fin 3,
      nextFin3 (prevFin3 c) = c ∧ prevFin3 (prevFin3 c) = nextFin3 c ∧
      nextFin3 (nextFin3 c) = prevFin3 c ∧ prevFin3 (nextFin3 c) = c := fun c ↦ by
    fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rintro ⟨t, c | ⟨⟩⟩ i j
  · have hval : ∀ r : Fin 3,
        meshSubPot M φ (M.subTriVert (t, Sum.inl c) r) =
          φ (M.triVert t c) + φ (M.triVert t r) := fun r ↦ by
      obtain ⟨hnp, hpp, hnn, hpn⟩ := hfin3_np c
      by_cases hrc : r = c
      · rw [SphericalTriMesh.subTriVert, ite_eq_left hrc, hrc, meshSubPot]
        omega
      · by_cases hrn : r = nextFin3 c
        · rw [SphericalTriMesh.subTriVert, ite_eq_right hrc, ite_eq_left hrn,
            meshSubPot_edge_eq M φ (t, prevFin3 c), hnp, hpp, hrn]
        · have hrp : r = prevFin3 c := hfin3_prev hrc hrn
          rw [SphericalTriMesh.subTriVert, ite_eq_right hrc, ite_eq_right hrn,
            meshSubPot_edge_eq M φ (t, nextFin3 c), hnn, hpn, hrp, add_comm]
    rw [hval i, hval j]
    push_cast
    linarith [hstep t i j]
  · have hval : ∀ r : Fin 3,
        meshSubPot M φ (M.subTriVert (t, Sum.inr ()) r) =
          φ (M.triVert t (nextFin3 r)) + φ (M.triVert t (prevFin3 r)) := fun r ↦ by
      dsimp [SphericalTriMesh.subTriVert]
      exact meshSubPot_edge_eq M φ (t, r)
    rw [hval i, hval j]
    have h01 := hstep t 0 1; have h10 := hstep t 1 0
    have h02 := hstep t 0 2; have h20 := hstep t 2 0
    have h12 := hstep t 1 2; have h21 := hstep t 2 1
    fin_cases i <;> fin_cases j <;> simp only [nextFin3, prevFin3, Fin.isValue] <;>
      push_cast <;> linarith

/-- Recursive dyadic vertex potential $\varphi_k \colon \mathrm{Vert}(I_k) \to \mathbb{N}$:
doubles on parent vertices and sums endpoints on edge midpoints. -/
def icoPot : (k : ℕ) → (icosahedronMesh k).Vert → ℕ
  | 0 => icoPot0
  | k + 1 => meshSubPot (icosahedronMesh k) (icoPot k)

private theorem icoPot_invariants (k : ℕ) :
    (∃ u₀ u₃ : (icosahedronMesh k).Vert,
      icoPot k u₀ = 0 ∧ icoPot k u₃ = 3 * 2 ^ k) ∧
    ∀ (t : (icosahedronMesh k).Tri) (i j : Fin 3),
      (icoPot k ((icosahedronMesh k).triVert t i) : ℤ) -
        (icoPot k ((icosahedronMesh k).triVert t j) : ℤ) ≤ 1 := by
  induction k with
  | zero =>
    obtain ⟨h0, h3, hstep⟩ := icoPot0_step_le
    exact ⟨⟨(0 : Fin 12), (3 : Fin 12), h0, h3⟩, hstep⟩
  | succ k ih =>
    obtain ⟨⟨u₀, u₃, hu₀, hu₃⟩, hstep⟩ := ih
    refine ⟨⟨Sum.inl u₀, Sum.inl u₃, ?_, ?_⟩,
      meshSubPot_step_le (icosahedronMesh k) (icoPot k) hstep⟩
    · change 2 * icoPot k u₀ = 0; rw [hu₀]
    · change 2 * icoPot k u₃ = 3 * 2 ^ (k + 1); rw [hu₃]; ring

/-- Every dyadic geodesic icosahedron `geodesicIcosahedron k` satisfies
$3 \cdot 2^k \le \Delta(I_k)$. -/
theorem geodesicIcosahedron_combDiam_ge (k : ℕ) :
    3 * 2 ^ k ≤ (geodesicIcosahedron k).combDiam := by
  set P := geodesicIcosahedron k
  set M := icosahedronMesh k
  obtain ⟨_, _, _, hverts_eq, _, _, _, _, hadj_iff, _, _, _, _, _⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨⟨u₀, u₃, hu₀, hu₃⟩, hstep⟩ := icoPot_invariants k
  have hmem₀ : M.pos u₀ ∈ P.vertices := by rw [hverts_eq]; exact ⟨u₀, rfl⟩
  have hmem₃ : M.pos u₃ ∈ P.vertices := by rw [hverts_eq]; exact ⟨u₃, rfl⟩
  let v₀ : P.Vertex := ⟨M.pos u₀, hmem₀⟩
  let v₃ : P.Vertex := ⟨M.pos u₃, hmem₃⟩
  have hv_range : ∀ v : P.Vertex, v.1 ∈ Set.range M.pos := fun v ↦ by
    rw [← hverts_eq]; exact v.2
  let idxOf : P.Vertex → M.Vert := fun v ↦ Classical.choose (hv_range v)
  have hidx_pos : ∀ v : P.Vertex, M.pos (idxOf v) = v.1 := fun v ↦
    Classical.choose_spec (hv_range v)
  have hidx_v₀ : idxOf v₀ = u₀ := M.pos_injective (hidx_pos v₀)
  have hidx_v₃ : idxOf v₃ = u₃ := M.pos_injective (hidx_pos v₃)
  have hadj_pot : ∀ {a b : P.Vertex}, P.oneSkeleton.Adj a b →
      (icoPot k (idxOf b) : ℤ) - (icoPot k (idxOf a) : ℤ) ≤ 1 := by
    intro a b hab
    obtain ⟨t, i, j, _, hi, hj⟩ := (hadj_iff a b).mp hab
    have hai : idxOf a = M.triVert t i := M.pos_injective ((hidx_pos a).trans hi.symm)
    have hbj : idxOf b = M.triVert t j := M.pos_injective ((hidx_pos b).trans hj.symm)
    rw [hai, hbj]
    exact hstep t j i
  have hwalk_pot : ∀ {a b : P.Vertex} (W : P.oneSkeleton.Walk a b),
      (icoPot k (idxOf b) : ℤ) - (icoPot k (idxOf a) : ℤ) ≤ (W.length : ℤ) := by
    intro a b W
    induction W with
    | nil => simp
    | @cons x y z hxy W_rest ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hadj_pot hxy, ih]
  have hconn : P.oneSkeleton.Connected := P.oneSkeleton_connected
  obtain ⟨W_min, hW_len⟩ := hconn.exists_walk_length_eq_dist v₀ v₃
  have hdist_ge : 3 * 2 ^ k ≤ P.oneSkeleton.dist v₀ v₃ := by
    have h1 := hwalk_pot W_min
    rw [hidx_v₀, hidx_v₃, hu₀, hu₃, hW_len] at h1
    omega
  have hediam_ne_top : P.oneSkeleton.ediam ≠ ⊤ :=
    P.oneSkeleton.connected_iff_ediam_ne_top.mp hconn
  exact hdist_ge.trans (SimpleGraph.dist_le_diam hediam_ne_top)

/-- General child-edge half-chord dispatch on `M.subdivide` from parent half-edge and midline bounds
(using symbolic `by_cases` on `Fin 3` so Lean never branches 27-way over `M` expressions). -/
private theorem meshSubdivide_halfChord_ge (M : SphericalTriMesh) {b : ℝ}
    (hparent : ∀ (t : M.Tri) (r : Fin 3),
      let p_a := M.pos (M.triVert t (nextFin3 r))
      let p_b := M.pos (M.triVert t (prevFin3 r))
      let p_c := M.pos (M.triVert t r)
      b ≤ (‖p_a - SphericalTriMesh.unitMidpoint p_a p_b‖ / 2) ^ 2 ∧
      b ≤ (‖p_b - SphericalTriMesh.unitMidpoint p_a p_b‖ / 2) ^ 2 ∧
      b ≤ (‖SphericalTriMesh.unitMidpoint p_b p_c -
            SphericalTriMesh.unitMidpoint p_c p_a‖ / 2) ^ 2) :
    ∀ (t_sub : M.Tri × (Fin 3 ⊕ Unit)) (i j : Fin 3), i ≠ j →
      b ≤ (‖M.subPos (M.subTriVert t_sub i) - M.subPos (M.subTriVert t_sub j)‖ / 2) ^ 2 := by
  obtain ⟨_, _, _, hsub_mid, _, _⟩ := M.subdivide_canon_and_pos
  have hfin3_prev : ∀ {c r : Fin 3}, r ≠ c → r ≠ nextFin3 c → r = prevFin3 c := by
    intro c r hrc hrn
    fin_cases c <;> fin_cases r <;>
      first | exact (hrc rfl).elim | exact (hrn rfl).elim | rfl
  have hfin3_np : ∀ c : Fin 3,
      nextFin3 (prevFin3 c) = c ∧ prevFin3 (prevFin3 c) = nextFin3 c ∧
      nextFin3 (nextFin3 c) = prevFin3 c ∧ prevFin3 (nextFin3 c) = c := fun c ↦ by
    fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hum_comm : ∀ x y : Euc 3,
      SphericalTriMesh.unitMidpoint x y = SphericalTriMesh.unitMidpoint y x := fun x y ↦ by
    dsimp [SphericalTriMesh.unitMidpoint]; rw [add_comm]
  have hmid_pair : ∀ (t : M.Tri) (r₁ r₂ : Fin 3), r₁ ≠ r₂ →
      b ≤ (‖M.subPos (Sum.inr (M.toEdgeCanon (t, r₁))) -
            M.subPos (Sum.inr (M.toEdgeCanon (t, r₂)))‖ / 2) ^ 2 := by
    intro t r₁ r₂ hne
    rw [hsub_mid (t, r₁), hsub_mid (t, r₂)]
    by_cases h2n : r₂ = nextFin3 r₁
    · subst h2n
      obtain ⟨hnp, hpp, hnn, hpn⟩ := hfin3_np r₁
      have hp := (hparent t (prevFin3 r₁)).2.2
      dsimp only at *
      rw [hnp, hpp] at hp
      rw [hnn, hpn]
      exact hp
    · have h2p : r₂ = prevFin3 r₁ := hfin3_prev hne.symm h2n
      subst h2p
      obtain ⟨hnp, hpp, hnn, hpn⟩ := hfin3_np r₁
      have hp := (hparent t (nextFin3 r₁)).2.2
      dsimp only at *
      rw [hnn, hpn] at hp
      rw [hnp, hpp, norm_sub_rev]
      exact hp
  have hcorner_pos : ∀ (t : M.Tri) (c r : Fin 3),
      (r = c → M.subPos (M.subTriVert (t, Sum.inl c) r) = M.pos (M.triVert t c)) ∧
      (r = nextFin3 c →
        M.subPos (M.subTriVert (t, Sum.inl c) r) =
          M.subPos (Sum.inr (M.toEdgeCanon (t, prevFin3 c)))) ∧
      (r = prevFin3 c →
        M.subPos (M.subTriVert (t, Sum.inl c) r) =
          M.subPos (Sum.inr (M.toEdgeCanon (t, nextFin3 c)))) := by
    intro t c r
    have hcn : nextFin3 c ≠ c := by fin_cases c <;> decide
    have hcp : prevFin3 c ≠ c := by fin_cases c <;> decide
    have hp_ne_n : prevFin3 c ≠ nextFin3 c := by fin_cases c <;> decide
    refine ⟨fun h ↦ by rw [SphericalTriMesh.subTriVert, ite_eq_left h]; rfl,
      fun h ↦ by rw [SphericalTriMesh.subTriVert, ite_eq_right (h ▸ hcn), ite_eq_left h],
      fun h ↦ by
        rw [SphericalTriMesh.subTriVert, ite_eq_right (h ▸ hcp), ite_eq_right (h ▸ hp_ne_n)]⟩
  rintro ⟨t, c | ⟨⟩⟩ i j hij
  · obtain ⟨hnp, hpp, hnn, hpn⟩ := hfin3_np c
    have hp_ne_n : prevFin3 c ≠ nextFin3 c := by fin_cases c <;> decide
    have hsm_prev : M.subPos (Sum.inr (M.toEdgeCanon (t, prevFin3 c))) =
        SphericalTriMesh.unitMidpoint (M.pos (M.triVert t c))
          (M.pos (M.triVert t (nextFin3 c))) := by
      have hs := hsub_mid (t, prevFin3 c)
      dsimp only at hs
      rwa [hnp, hpp] at hs
    have hsm_next : M.subPos (Sum.inr (M.toEdgeCanon (t, nextFin3 c))) =
        SphericalTriMesh.unitMidpoint (M.pos (M.triVert t (prevFin3 c)))
          (M.pos (M.triVert t c)) := by
      have hs := hsub_mid (t, nextFin3 c)
      dsimp only at hs
      rwa [hnn, hpn] at hs
    have hp_prev1 : b ≤ (‖M.pos (M.triVert t c) -
        SphericalTriMesh.unitMidpoint (M.pos (M.triVert t c))
          (M.pos (M.triVert t (nextFin3 c)))‖ / 2) ^ 2 := by
      have hp := (hparent t (prevFin3 c)).1
      rwa [hnp, hpp] at hp
    have hp_next2 : b ≤ (‖M.pos (M.triVert t c) -
        SphericalTriMesh.unitMidpoint (M.pos (M.triVert t (prevFin3 c)))
          (M.pos (M.triVert t c))‖ / 2) ^ 2 := by
      have hp := (hparent t (nextFin3 c)).2.1
      rwa [hnn, hpn] at hp
    by_cases hic : i = c
    · rw [(hcorner_pos t c i).1 hic]
      by_cases hjn : j = nextFin3 c
      · rw [(hcorner_pos t c j).2.1 hjn, hsm_prev]
        exact hp_prev1
      · have hjp : j = prevFin3 c := hfin3_prev (Ne.symm (hic ▸ hij)) hjn
        rw [(hcorner_pos t c j).2.2 hjp, hsm_next]
        exact hp_next2
    · by_cases hjc : j = c
      · rw [(hcorner_pos t c j).1 hjc, norm_sub_rev]
        by_cases hin : i = nextFin3 c
        · rw [(hcorner_pos t c i).2.1 hin, hsm_prev]
          exact hp_prev1
        · have hip : i = prevFin3 c := hfin3_prev hic hin
          rw [(hcorner_pos t c i).2.2 hip, hsm_next]
          exact hp_next2
      · by_cases hin : i = nextFin3 c
        · have hjp : j = prevFin3 c := hfin3_prev hjc (hin ▸ hij.symm)
          rw [(hcorner_pos t c i).2.1 hin, (hcorner_pos t c j).2.2 hjp]
          exact hmid_pair t (prevFin3 c) (nextFin3 c) hp_ne_n
        · have hip : i = prevFin3 c := hfin3_prev hic hin
          have hjn : j = nextFin3 c := by
            by_contra hjn'
            exact hij (hip.trans (hfin3_prev hjc hjn').symm)
          rw [(hcorner_pos t c i).2.2 hip, (hcorner_pos t c j).2.1 hjn]
          exact hmid_pair t (nextFin3 c) (prevFin3 c) hp_ne_n.symm
  · dsimp [SphericalTriMesh.subTriVert]
    exact hmid_pair t i j hij

/-- Every edge of `icosahedronMesh k` has spherical angle at least
$\arccos(1 / \sqrt{5}) / 2^k$. -/
private theorem icosahedronMesh_edge_angle_ge (k : ℕ) :
    ∀ (t : (icosahedronMesh k).Tri) (i j : Fin 3), i ≠ j →
      Real.arccos (1 / Real.sqrt 5) / 2 ^ k ≤
        InnerProductGeometry.angle
          ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t i))
          ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t j)) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hinv5_mem : 1 / Real.sqrt 5 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity),
      (div_le_one hsq5_pos).mpr hsq5_gt1.le⟩
  have harc_pos : 0 < Real.arccos (1 / Real.sqrt 5) :=
    Real.arccos_pos.mpr ((div_lt_one hsq5_pos).mpr hsq5_gt1)
  have harc_le_pi : Real.arccos (1 / Real.sqrt 5) ≤ Real.pi := Real.arccos_le_pi _
  have hhalf_chord_sin : ∀ x y : Euc 3, ‖x‖ = 1 → ‖y‖ = 1 →
      (‖x - y‖ / 2) ^ 2 = Real.sin (InnerProductGeometry.angle x y / 2) ^ 2 := by
    intro x y hx hy
    have hcos : ⟪x, y⟫ = Real.cos (InnerProductGeometry.angle x y) := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
      rw [hx, hy, mul_one, mul_one] at h
      exact h.symm
    have hnsq : ‖x - y‖ ^ 2 = 2 - 2 * Real.cos (InnerProductGeometry.angle x y) := by
      rw [norm_sub_sq_real, hx, hy, hcos]; ring
    have hdbl : Real.cos (InnerProductGeometry.angle x y) =
        1 - 2 * Real.sin (InnerProductGeometry.angle x y / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (InnerProductGeometry.angle x y / 2)
      have h2 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x y / 2)
      rw [show 2 * (InnerProductGeometry.angle x y / 2) = InnerProductGeometry.angle x y by ring]
        at h1
      linarith
    rw [div_pow, hnsq, hdbl]; ring
  induction k with
  | zero =>
    dsimp [icosahedronMesh, icosahedronMesh0]
    intro t i j hij
    obtain ⟨hn0, _, _, hin0, _, _, _⟩ := icoPos0_verified_props
    have hc : Real.cos (InnerProductGeometry.angle
        (icoPos0 (rawIcoTri0 t i)) (icoPos0 (rawIcoTri0 t j))) = 1 / Real.sqrt 5 := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
        (icoPos0 (rawIcoTri0 t i)) (icoPos0 (rawIcoTri0 t j))
      rw [hn0, hn0, mul_one, mul_one, hin0 t i j hij] at h
      rw [one_div]
      exact h
    rw [pow_zero, div_one, ← hc, Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)]
  | succ k ih =>
    let M := icosahedronMesh k
    obtain ⟨_, _, hSMax_lt, _, _, _, hchords⟩ := icoRec_bounds_and_mesh_halfChords k
    obtain ⟨_, _, hsum_pos, _, _, _⟩ := M.subdivide_canon_and_pos
    set θk := Real.arccos (1 / Real.sqrt 5) / 2 ^ k
    have hθk_pos : 0 < θk := div_pos harc_pos (by positivity)
    have hθk_le_pi : θk ≤ Real.pi :=
      div_le_of_le_mul₀ (by positivity) Real.pi_pos.le
        (harc_le_pi.trans (by
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          nlinarith [Real.pi_pos]))
    have hparent : ∀ (t : M.Tri) (r : Fin 3),
        let p_a := M.pos (M.triVert t (nextFin3 r))
        let p_b := M.pos (M.triVert t (prevFin3 r))
        let p_c := M.pos (M.triVert t r)
        Real.sin (θk / 4) ^ 2 ≤ (‖p_a - SphericalTriMesh.unitMidpoint p_a p_b‖ / 2) ^ 2 ∧
        Real.sin (θk / 4) ^ 2 ≤ (‖p_b - SphericalTriMesh.unitMidpoint p_a p_b‖ / 2) ^ 2 ∧
        Real.sin (θk / 4) ^ 2 ≤
          (‖SphericalTriMesh.unitMidpoint p_b p_c -
              SphericalTriMesh.unitMidpoint p_c p_a‖ / 2) ^ 2 := by
      intro t r p_a p_b p_c
      have hna : ‖p_a‖ = 1 := M.pos_norm _
      have hnb : ‖p_b‖ = 1 := M.pos_norm _
      have hnc : ‖p_c‖ = 1 := M.pos_norm _
      have hne_ab : nextFin3 r ≠ prevFin3 r := by fin_cases r <;> decide
      have hne_bc : prevFin3 r ≠ r := by fin_cases r <;> decide
      have hne_ca : r ≠ nextFin3 r := by fin_cases r <;> decide
      have hsum_ab : 0 < ‖p_a + p_b‖ := hsum_pos (t, r)
      have hsum_bc : 0 < ‖p_b + p_c‖ := by
        have h := hsum_pos (t, nextFin3 r)
        have h1 : nextFin3 (nextFin3 r) = prevFin3 r := by fin_cases r <;> rfl
        have h2 : prevFin3 (nextFin3 r) = r := by fin_cases r <;> rfl
        rwa [h1, h2] at h
      have hsum_ca : 0 < ‖p_c + p_a‖ := by
        have h := hsum_pos (t, prevFin3 r)
        have h1 : nextFin3 (prevFin3 r) = r := by fin_cases r <;> rfl
        have h2 : prevFin3 (prevFin3 r) = nextFin3 r := by fin_cases r <;> rfl
        rwa [h1, h2] at h
      have hhalf_ge : ∀ {i j : Fin 3}, i ≠ j → 0 < ‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ →
          Real.sin (θk / 4) ^ 2 ≤
            (‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ / 2) ^ 2 /
              (2 * (1 + ‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ / 2)) := by
        intro i j hij hsum_ij
        set x := M.pos (M.triVert t i)
        set y := M.pos (M.triVert t j)
        set α := InnerProductGeometry.angle x y
        have hα_ge : θk ≤ α := ih t i j hij
        have hα_le : α ≤ Real.pi := InnerProductGeometry.angle_le_pi x y
        have hx1 : ‖x‖ = 1 := M.pos_norm _
        have hy1 : ‖y‖ = 1 := M.pos_norm _
        have hs_eq : (‖x - y‖ / 2) ^ 2 = Real.sin (α / 2) ^ 2 := hhalf_chord_sin x y hx1 hy1
        have hc_sq : (‖x + y‖ / 2) ^ 2 = Real.cos (α / 2) ^ 2 := by
          have hpyth : (‖x - y‖ / 2) ^ 2 + (‖x + y‖ / 2) ^ 2 = 1 := by
            have h1 := norm_sub_sq_real x y
            have h2 := norm_add_sq_real x y
            rw [hx1, hy1] at h1 h2
            linarith [show (‖x - y‖ / 2) ^ 2 = ‖x - y‖ ^ 2 / 4 by ring,
              show (‖x + y‖ / 2) ^ 2 = ‖x + y‖ ^ 2 / 4 by ring]
          rw [hs_eq] at hpyth
          linarith [Real.sin_sq_add_cos_sq (α / 2)]
        have hc_nn : 0 ≤ Real.cos (α / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθk_pos], by linarith⟩
        have hc_eq : ‖x + y‖ / 2 = Real.cos (α / 2) := by
          rw [← Real.sqrt_sq (half_pos hsum_ij).le, hc_sq, Real.sqrt_sq hc_nn]
        have hquot : (‖x - y‖ / 2) ^ 2 / (2 * (1 + ‖x + y‖ / 2)) = Real.sin (α / 4) ^ 2 := by
          rw [hs_eq, hc_eq]
          have hd1 : Real.sin (α / 2) = 2 * Real.sin (α / 4) * Real.cos (α / 4) := by
            rw [show α / 2 = 2 * (α / 4) by ring, Real.sin_two_mul]
          have hd2 : 1 + Real.cos (α / 2) = 2 * Real.cos (α / 4) ^ 2 := by
            have hc2 := Real.cos_two_mul (α / 4)
            rw [show 2 * (α / 4) = α / 2 by ring] at hc2
            linarith
          have hc4_pos : 0 < Real.cos (α / 4) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hθk_pos], by linarith [Real.pi_pos]⟩
          rw [hd1, hd2]
          field_simp [hc4_pos.ne']
        rw [hquot]
        have hsin_mono : Real.sin (θk / 4) ≤ Real.sin (α / 4) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθk_pos, Real.pi_pos])
            (by linarith) (by linarith)
        have hs0 : 0 ≤ Real.sin (θk / 4) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
        exact pow_le_pow_left₀ hs0 hsin_mono 2
      have hf_ab := unitMidpoint_halfChord_sq_formulas p_c p_a p_b hnc hna hnb hsum_ab hsum_bc
      have hf_mid := unitMidpoint_halfChord_sq_formulas p_a p_b p_c hna hnb hnc hsum_bc hsum_ca
      refine ⟨?_, ?_, ?_⟩
      · rw [hf_ab.1]
        exact hhalf_ge hne_ab hsum_ab
      · rw [hf_ab.2.1]
        exact hhalf_ge hne_ab hsum_ab
      · rw [hf_mid.2.2.2]
        set ca := ‖p_b + p_c‖ / 2
        set cb := ‖p_c + p_a‖ / 2
        set cc := ‖p_a + p_b‖ / 2
        set sc := ‖p_a - p_b‖ / 2
        have hca_pos : 0 < ca := half_pos hsum_bc
        have hcb_pos : 0 < cb := half_pos hsum_ca
        have hcc_pos : 0 < cc := half_pos hsum_ab
        have hsc_cc : sc ^ 2 = 1 - cc ^ 2 := by
          have h1 := norm_sub_sq_real p_a p_b
          have h2 := norm_add_sq_real p_a p_b
          rw [hna, hnb] at h1 h2
          dsimp [sc, cc]
          linarith [show (‖p_a - p_b‖ / 2) ^ 2 = ‖p_a - p_b‖ ^ 2 / 4 by ring,
            show (‖p_a + p_b‖ / 2) ^ 2 = ‖p_a + p_b‖ ^ 2 / 4 by ring]
        have hc_gt : ∀ {i j : Fin 3}, i ≠ j →
            (16 / 25 : ℝ) < (‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ / 2) ^ 2 := by
          intro i j hij
          have hs_ub := (hchords t i j hij).2
          have hs_lt : ‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ / 2 < 3 / 5 :=
            hs_ub.trans_lt hSMax_lt
          have hpyth : (‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ / 2) ^ 2 +
              (‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ / 2) ^ 2 = 1 := by
            have h1 := norm_sub_sq_real (M.pos (M.triVert t i)) (M.pos (M.triVert t j))
            have h2 := norm_add_sq_real (M.pos (M.triVert t i)) (M.pos (M.triVert t j))
            rw [M.pos_norm _, M.pos_norm _] at h1 h2
            linarith [show (‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ / 2) ^ 2 =
                ‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ ^ 2 / 4 by ring,
              show (‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ / 2) ^ 2 =
                ‖M.pos (M.triVert t i) + M.pos (M.triVert t j)‖ ^ 2 / 4 by ring]
          have hsq_lt : (‖M.pos (M.triVert t i) - M.pos (M.triVert t j)‖ / 2) ^ 2 < (3 / 5) ^ 2 :=
            pow_lt_pow_left₀ hs_lt (by positivity) two_ne_zero
          linarith
        have hca_sq_gt : (16 / 25 : ℝ) < ca ^ 2 := hc_gt hne_bc
        have hcb_sq_gt : (16 / 25 : ℝ) < cb ^ 2 := by
          dsimp [cb]; rw [add_comm]; exact hc_gt hne_ca.symm
        have hcc_sq_gt : (16 / 25 : ℝ) < cc ^ 2 := hc_gt hne_ab
        have hfac2_pos : 0 < ca ^ 2 + cb ^ 2 + cc ^ 2 + 2 * ca * cb * cc - 1 := by
          have hprod : 0 < 2 * ca * cb * cc := by positivity
          linarith
        have hin3 : ∀ x y : Euc 3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
        have hn3 : ∀ x : Euc 3, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
          rw [← real_inner_self_eq_norm_sq, hin3]; ring
        have hvw : p_b 0 * p_c 0 + p_b 1 * p_c 1 + p_b 2 * p_c 2 = 2 * ca ^ 2 - 1 := by
          rw [← hin3]
          have h := norm_add_sq_real p_b p_c
          rw [hnb, hnc] at h
          dsimp [ca]; linarith [show (‖p_b + p_c‖ / 2) ^ 2 = ‖p_b + p_c‖ ^ 2 / 4 by ring]
        have hwu : p_c 0 * p_a 0 + p_c 1 * p_a 1 + p_c 2 * p_a 2 = 2 * cb ^ 2 - 1 := by
          rw [← hin3]
          have h := norm_add_sq_real p_c p_a
          rw [hnc, hna] at h
          dsimp [cb]; linarith [show (‖p_c + p_a‖ / 2) ^ 2 = ‖p_c + p_a‖ ^ 2 / 4 by ring]
        have huv : p_a 0 * p_b 0 + p_a 1 * p_b 1 + p_a 2 * p_b 2 = 2 * cc ^ 2 - 1 := by
          rw [← hin3]
          have h := norm_add_sq_real p_a p_b
          rw [hna, hnb] at h
          dsimp [cc]; linarith [show (‖p_a + p_b‖ / 2) ^ 2 = ‖p_a + p_b‖ ^ 2 / 4 by ring]
        have hgram_nn : 0 ≤ 4 * (1 - ca ^ 2 - cb ^ 2 - cc ^ 2 + 2 * ca * cb * cc) *
            (ca ^ 2 + cb ^ 2 + cc ^ 2 + 2 * ca * cb * cc - 1) := by
          rw [← v7_unit_gram_det_factor]
          have hg := v7_cross3_sq_eq_gram_det (p_a 0) (p_a 1) (p_a 2)
            (p_b 0) (p_b 1) (p_b 2) (p_c 0) (p_c 1) (p_c 2)
          rw [hn3 p_a, hn3 p_b, hn3 p_c, hna, hnb, hnc, hvw, hwu, huv] at hg
          have hsq := sq_nonneg
            ((p_a 1 * p_b 2 - p_a 2 * p_b 1) * p_c 0 +
              (p_a 2 * p_b 0 - p_a 0 * p_b 2) * p_c 1 +
              (p_a 0 * p_b 1 - p_a 1 * p_b 0) * p_c 2)
          linarith
        have hnum_nn : 0 ≤ 1 - ca ^ 2 - cb ^ 2 - cc ^ 2 + 2 * ca * cb * cc := by
          by_contra hneg
          push Not at hneg
          nlinarith [mul_neg_of_neg_of_pos hneg hfac2_pos]
        have hdiff_eq := v7_smid_sub_shalf_eq (ca := ca) (cb := cb) (cc := cc)
          hca_pos.ne' hcb_pos.ne' (by positivity)
        have hmid_ge_half : sc ^ 2 / (2 * (1 + cc)) ≤ (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) := by
          rw [hsc_cc]
          have hq_nn : 0 ≤ (1 - ca ^ 2 - cb ^ 2 - cc ^ 2 + 2 * ca * cb * cc) / (4 * ca * cb) :=
            div_nonneg hnum_nn (by positivity)
          linarith [hdiff_eq]
        exact (hhalf_ge hne_ab hsum_ab).trans hmid_ge_half
    dsimp [icosahedronMesh]
    intro t_sub i j hij
    have hθ_next : Real.arccos (1 / Real.sqrt 5) / 2 ^ (k + 1) = θk / 2 := by
      dsimp [θk]; rw [pow_succ]; ring
    rw [hθ_next]
    set q_i := M.subdivide.pos (M.subdivide.triVert t_sub i)
    set q_j := M.subdivide.pos (M.subdivide.triVert t_sub j)
    have hsin_ge : Real.sin (θk / 4) ^ 2 ≤ (‖q_i - q_j‖ / 2) ^ 2 :=
      meshSubdivide_halfChord_ge M hparent t_sub i j hij
    rw [hhalf_chord_sin q_i q_j (M.subdivide.pos_norm _) (M.subdivide.pos_norm _)] at hsin_ge
    have hs2_nn : 0 ≤ Real.sin (InnerProductGeometry.angle q_i q_j / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two)
        (by linarith [InnerProductGeometry.angle_le_pi q_i q_j])
    have hs_le : Real.sin (θk / 4) ≤ Real.sin (InnerProductGeometry.angle q_i q_j / 2) :=
      le_of_sq_le_sq hsin_ge hs2_nn
    by_contra hlt_ang
    push Not at hlt_ang
    have hlt_sin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (x := InnerProductGeometry.angle q_i q_j / 2) (y := θk / 4)
      (by linarith [InnerProductGeometry.angle_nonneg q_i q_j, Real.pi_pos])
      (by linarith) (by linarith)
    linarith

/-- Every dyadic geodesic icosahedron `geodesicIcosahedron k` satisfies
$\arccos(1 / \sqrt{5}) / 2^k \le \ell_S(I_k)$ on $S^2(0, 1)$. -/
theorem geodesicIcosahedron_minSphericalEdgeLength_ge (k : ℕ) :
    Real.arccos (1 / Real.sqrt 5) / 2 ^ k ≤
      minSphericalEdgeLength (geodesicIcosahedron k) (by decide) 0 1 := by
  set P := geodesicIcosahedron k
  set M := icosahedronMesh k
  obtain ⟨_, _, _, _, _, _, _, _, hadj_iff, _, _, _, _, _⟩ := geodesicIcosahedron_structure k
  rw [minSphericalEdgeLength, Finset.le_inf'_iff]
  intro e he
  have hadj : P.oneSkeleton.Adj e.1 e.2 := (mem_polytopeDirectedEdges_iff P e).mp he
  obtain ⟨t, i, j, hij, hi, hj⟩ := (hadj_iff e.1 e.2).mp hadj
  change Real.arccos (1 / Real.sqrt 5) / 2 ^ k ≤
    1 * InnerProductGeometry.angle (e.1.1 - 0) (e.2.1 - 0)
  rw [one_mul, sub_zero, sub_zero, ← hi, ← hj]
  exact icosahedronMesh_edge_angle_ge k t i j hij

/-- Dedicated wrapper type for the projected spherical $1$-skeleton path space
`(V', d_{G'}^{path})` of `geodesicIcosahedron 4` ($I_4$, $N_V = 2562$) on $S^2(0, 1)$, avoiding
global instance collisions with `OptimalPathCarrier`. -/
def I4ProjectedPathCarrier : Type :=
  SphericalGraphVertex (geodesicIcosahedron 4) (by decide)
    (geodesicIcosahedron_structure 4).2.1 one_pos

instance instMetricSpaceI4ProjectedPathCarrier : MetricSpace I4ProjectedPathCarrier :=
  sphericalGraphPathMetric (geodesicIcosahedron 4) (by decide)
    (geodesicIcosahedron_structure 4).2.1 one_pos

instance instFintypeI4ProjectedPathCarrier : Fintype I4ProjectedPathCarrier :=
  SphericalGraphVertex.instFintype

instance instNonemptyI4ProjectedPathCarrier : Nonempty I4ProjectedPathCarrier :=
  SphericalGraphVertex.instNonempty

instance instCompactSpaceI4ProjectedPathCarrier : CompactSpace I4ProjectedPathCarrier :=
  ⟨(Set.toFinite (Set.univ : Set I4ProjectedPathCarrier)).isCompact⟩

instance instCompleteSpaceI4ProjectedPathCarrier : CompleteSpace I4ProjectedPathCarrier :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableI4ProjectedPathCarrier :
    SecondCountableTopology I4ProjectedPathCarrier :=
  letI : TopologicalSpace.SeparableSpace I4ProjectedPathCarrier :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable I4ProjectedPathCarrier

instance instBoundedSpaceI4ProjectedPathCarrier : BoundedSpace I4ProjectedPathCarrier :=
  ⟨(Set.toFinite (Set.univ : Set I4ProjectedPathCarrier)).isBounded⟩

instance instMeasurableSpaceI4ProjectedPathCarrier : MeasurableSpace I4ProjectedPathCarrier :=
  borel I4ProjectedPathCarrier

instance instBorelSpaceI4ProjectedPathCarrier : BorelSpace I4ProjectedPathCarrier :=
  ⟨rfl⟩

/-- Uniform probability measure on `I4ProjectedPathCarrier`. -/
def I4ProjectedPathUnifMeasure : Measure I4ProjectedPathCarrier :=
  ∑ x : I4ProjectedPathCarrier,
    ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) • Measure.dirac x

instance instIsFiniteMeasureI4ProjectedPathUnif :
    IsFiniteMeasure I4ProjectedPathUnifMeasure := by
  refine ⟨?_⟩
  rw [I4ProjectedPathUnifMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
  simp [Measure.dirac_apply' x MeasurableSet.univ, ENNReal.ofReal_lt_top]

/-- Uniform probability `MetricMeasureSpace` on `I4ProjectedPathCarrier`
($m_{\mathrm{unif}}(V') = 1$, $\operatorname{supp} m_{\mathrm{unif}} = V'$). -/
def I4ProjectedPathUnifMMS : TauCeti.MetricMeasureSpace I4ProjectedPathCarrier :=
  TauCeti.MetricMeasureSpace.ofFinite I4ProjectedPathUnifMeasure

theorem I4ProjectedPathUnifMMS_support_eq_univ :
    I4ProjectedPathUnifMMS.support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, I4ProjectedPathUnifMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite, I4ProjectedPathUnifMeasure]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hxU : ({x} : Set I4ProjectedPathCarrier) ⊆ U :=
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  have hcard_pos : (0 : ℝ) < Fintype.card I4ProjectedPathCarrier :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hcard_pos)
  have hle : ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) ≤
      (∑ y : I4ProjectedPathCarrier,
        ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) • Measure.dirac y) {x} := by
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    have hterm : ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) =
        (ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) •
          Measure.dirac x) {x} := by
      simp [Measure.dirac_apply' x (measurableSet_singleton x)]
    exact le_of_eq_of_le hterm (Finset.single_le_sum
      (f := fun y : I4ProjectedPathCarrier ↦
        (ENNReal.ofReal ((Fintype.card I4ProjectedPathCarrier : ℝ)⁻¹) • Measure.dirac y) {x})
      (fun _ _ ↦ zero_le) (Finset.mem_univ x))
  exact (hpos.trans_le hle).trans_le (measure_mono hxU)

/-- **Remark 1 Counterexample (`thm_I4_projected_path_fails_pure_additive`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L679–696)**:
on the $2562$-vertex geodesic icosahedron `I_4 := geodesicIcosahedron 4`, we have
$48 \le \Delta(I_4)$ and $\ell_S(I_4) \ge \arccos(1 / \sqrt{5}) / 16$, so
`lem_comb_vs_sphericalPath_diam_minEdge` yields
$$\operatorname{diam}(V', d_{G'}^{\mathrm{path}})
  \ge 48\,\ell_S(I_4)
  \ge 3\arccos\Bigl(\frac{1}{\sqrt{5}}\Bigr)
  > \pi + 2 L_S(I_4),$$
refuting pure additive ($\Lambda = 1$) strong $(2 L_S)\text{-}\mathsf{CD}^s(1, 2)$ on every
full-support metric-measure structure over `I4ProjectedPathCarrier` (in particular on
`I4ProjectedPathUnifMMS`) via `thm_Bonciocat_BM`. -/
theorem thm_I4_projected_path_fails_pure_additive :
    let P := geodesicIcosahedron 4
    let ℓ_S := minSphericalEdgeLength P (by decide) 0 1
    let L_S := maxSphericalEdgeLength P (by decide) 0 1
    Fintype.card P.Vertex = 2562 ∧
    48 ≤ P.combDiam ∧
    Real.arccos (1 / Real.sqrt 5) / 16 ≤ ℓ_S ∧
    Real.pi + 2 * L_S < 3 * Real.arccos (1 / Real.sqrt 5) ∧
    3 * Real.arccos (1 / Real.sqrt 5) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P (by decide)
        (geodesicIcosahedron_structure 4).2.1 one_pos)) ∧
    Real.pi + 2 * L_S <
      Metric.diam (Set.univ : Set I4ProjectedPathCarrier) ∧
    (∀ M : TauCeti.MetricMeasureSpace I4ProjectedPathCarrier,
      M.support = Set.univ → ¬ RoughCDs M (2 * L_S) 1 2) ∧
    ¬ RoughCDs I4ProjectedPathUnifMMS (2 * L_S) 1 2 := by
  dsimp only
  set P := geodesicIcosahedron 4
  set ℓ_S := minSphericalEdgeLength P (by decide) 0 1
  set L_S := maxSphericalEdgeLength P (by decide) 0 1
  have hcard : Fintype.card P.Vertex = 2562 := thm_icosahedron_half_chord_table.2.2.2.2.1
  have hcomb : 48 ≤ P.combDiam := by
    simpa only [v7_ico_combDiam_4] using geodesicIcosahedron_combDiam_ge 4
  have hℓ : Real.arccos (1 / Real.sqrt 5) / 16 ≤ ℓ_S := by
    simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      geodesicIcosahedron_minSphericalEdgeLength_ge 4
  -- 1. Prove `2 * L_S < 17 / 100` via `maxEdgeLength P ≤ 2 * icoSMax 4` & `x ≤ tan x`:
  have h2LS_lt : 2 * L_S < 17 / 100 := by
    have hSMax_lt : icoSMax 4 < 41302 / 1000000 :=
      thm_icosahedron_half_chord_table.2.2.2.2.2.2.2.2.2.1
    have hmax_edge : maxEdgeLength P ≤ 2 * icoSMax 4 :=
      (geodesicIcosahedron_structure 4).2.2.2.2.2.2.2.2.2.2.2.1
    have hvert_norm : ∀ u : P.Vertex, ‖u.1‖ = 1 := (geodesicIcosahedron_structure 4).2.2.2.2.1
    have hLS_le : L_S ≤ 84 / 1000 := by
      dsimp only [L_S]
      rw [maxSphericalEdgeLength, Finset.sup'_le_iff]
      intro e he
      have hadj : P.oneSkeleton.Adj e.1 e.2 := (mem_polytopeDirectedEdges_iff P e).mp he
      have hch_le : ‖e.1.1 - e.2.1‖ ≤ 2 * (41302 / 1000000 : ℝ) :=
        ((edge_le_maxEdgeLength P hadj).trans hmax_edge).trans
          (by linarith [hSMax_lt])
      set α := InnerProductGeometry.angle e.1.1 e.2.1
      have hα_nn : 0 ≤ α := InnerProductGeometry.angle_nonneg e.1.1 e.2.1
      have hα_pi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi e.1.1 e.2.1
      have hvsd : vertexSphericalDist P 0 1 e.1 e.2 = α := by
        change 1 * InnerProductGeometry.angle (e.1.1 - 0) (e.2.1 - 0) = α
        rw [one_mul, sub_zero, sub_zero]
      rw [hvsd]
      have hsin_sq : Real.sin (α / 2) ^ 2 = (‖e.1.1 - e.2.1‖ / 2) ^ 2 := by
        have hcos : ⟪e.1.1, e.2.1⟫ = Real.cos α := by
          have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm e.1.1 e.2.1
          rw [hvert_norm e.1, hvert_norm e.2, mul_one, mul_one] at h
          exact h.symm
        have hnsq : ‖e.1.1 - e.2.1‖ ^ 2 = 2 - 2 * Real.cos α := by
          rw [norm_sub_sq_real, hvert_norm e.1, hvert_norm e.2, hcos]; ring
        have hdbl : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
          have h1 := Real.cos_two_mul (α / 2)
          have h2 := Real.sin_sq_add_cos_sq (α / 2)
          rw [show 2 * (α / 2) = α by ring] at h1; linarith
        rw [div_pow, hnsq, hdbl]; ring
      have hs_nn : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hα_nn zero_le_two) (by linarith)
      have hs_le : Real.sin (α / 2) ≤ 41302 / 1000000 := by
        have hsq : Real.sin (α / 2) ^ 2 ≤ (41302 / 1000000 : ℝ) ^ 2 := by
          rw [hsin_sq]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        exact le_of_sq_le_sq hsq (by norm_num)
      have hc_sq : Real.cos (α / 2) ^ 2 = 1 - Real.sin (α / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (α / 2)]
      have hα_half_lt : α / 2 < Real.pi / 2 := by
        by_contra hge
        push Not at hge
        have hα_eq : α / 2 = Real.pi / 2 := le_antisymm (by linarith) hge
        rw [hα_eq, Real.sin_pi_div_two] at hs_le
        norm_num at hs_le
      have hc_pos : 0 < Real.cos (α / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_half_lt⟩
      have hc_ge : (99 / 100 : ℝ) ≤ Real.cos (α / 2) := by
        have hsq_ge : (99 / 100 : ℝ) ^ 2 ≤ Real.cos (α / 2) ^ 2 := by
          rw [hc_sq]
          have h1 : Real.sin (α / 2) ^ 2 ≤ (42 / 1000 : ℝ) ^ 2 :=
            pow_le_pow_left₀ hs_nn (hs_le.trans (by norm_num)) 2
          linarith [show (99 / 100 : ℝ) ^ 2 + (42 / 1000 : ℝ) ^ 2 ≤ 1 by norm_num]
        exact le_of_sq_le_sq hsq_ge hc_pos.le
      have hx_le_tan : α / 2 ≤ Real.tan (α / 2) := by
        rcases (div_nonneg hα_nn zero_le_two).eq_or_lt with h0 | hp
        · rw [← h0, Real.tan_zero]
        · exact (Real.lt_tan hp hα_half_lt).le
      rw [Real.tan_eq_sin_div_cos] at hx_le_tan
      have htan_le : Real.sin (α / 2) / Real.cos (α / 2) ≤ 42 / 1000 := by
        rw [div_le_iff₀ hc_pos]
        calc Real.sin (α / 2) ≤ 41302 / 1000000 := hs_le
          _ ≤ 42 / 1000 * (99 / 100) := by norm_num
          _ ≤ 42 / 1000 * Real.cos (α / 2) :=
              mul_le_mul_of_nonneg_left hc_ge (by norm_num)
      linarith [hx_le_tan.trans htan_le]
    linarith
  -- 2. Prove `Real.pi + 17 / 100 < 3 * Real.arccos (1 / Real.sqrt 5)` via exact `sin(3θ - π)`:
  have harc_gt : Real.pi + 17 / 100 < 3 * Real.arccos (1 / Real.sqrt 5) := by
    set θ := Real.arccos (1 / Real.sqrt 5)
    have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq5_lt : Real.sqrt 5 < 224 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq5_gt2 : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv5_mem : 1 / Real.sqrt 5 ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity),
        (div_le_one hsq5_pos).mpr (by linarith)⟩
    have hcos_θ : Real.cos θ = 1 / Real.sqrt 5 := Real.cos_arccos hinv5_mem.1 hinv5_mem.2
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, zero_le_one⟩ hinv5_mem (by positivity)
    have hpi3_lt_θ : Real.pi / 3 < θ := by
      have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
      rw [hcos_pi3]
      exact Real.strictAntiOn_arccos hinv5_mem ⟨by norm_num, by norm_num⟩
        (by rw [div_lt_div_iff₀ hsq5_pos two_pos]; linarith)
    have hsin_θ : Real.sin θ = 2 / Real.sqrt 5 := by
      have hs_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hs_sq : Real.sin θ ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
        have hp := Real.sin_sq_add_cos_sq θ
        rw [hcos_θ, div_pow, one_pow, hsq5_sq] at hp
        rw [div_pow, hsq5_sq]
        linarith
      exact (sq_eq_sq₀ hs_pos.le (by positivity)).mp hs_sq
    set δ := 3 * θ - Real.pi
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hsin_δ : Real.sin δ = 2 / (5 * Real.sqrt 5) := by
      have hrew : δ = -(Real.pi - 3 * θ) := by dsimp [δ]; ring
      rw [hrew, Real.sin_neg, Real.sin_pi_sub, Real.sin_three_mul, hsin_θ]
      field_simp [hsq5_pos.ne']
      rw [hsq5_sq]
      ring
    have hsin_lt_δ : Real.sin δ < δ := Real.sin_lt hδ_pos
    have h17_lt : (17 / 100 : ℝ) < 2 / (5 * Real.sqrt 5) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith [hsq5_lt]
    linarith [h17_lt, hsin_δ, hsin_lt_δ]
  have hstrict_gt : Real.pi + 2 * L_S < 3 * Real.arccos (1 / Real.sqrt 5) := by
    linarith [h2LS_lt, harc_gt]
  -- 3. Combine with `lem_comb_vs_sphericalPath_diam_minEdge`:
  have hdiam_ge : 3 * Real.arccos (1 / Real.sqrt 5) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P (by decide)
        (geodesicIcosahedron_structure 4).2.1 one_pos)) := by
    have hlem2 := lem_comb_vs_sphericalPath_diam_minEdge P (by decide)
      (geodesicIcosahedron_structure 4).2.1 one_pos
    have hℓ_nn : 0 ≤ Real.arccos (1 / Real.sqrt 5) / 16 := by
      have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
    have hcomb_r : (48 : ℝ) ≤ (P.combDiam : ℝ) := by exact_mod_cast hcomb
    calc 3 * Real.arccos (1 / Real.sqrt 5)
        = (Real.arccos (1 / Real.sqrt 5) / 16) * 48 := by ring
      _ ≤ ℓ_S * (P.combDiam : ℝ) :=
          mul_le_mul hℓ hcomb_r (by norm_num) (hℓ_nn.trans hℓ)
      _ ≤ Metric.diam (Set.univ : Set (SphericalGraphVertex P (by decide)
            (geodesicIcosahedron_structure 4).2.1 one_pos)) := hlem2
  have hdiam_I4_eq :
      Metric.diam (Set.univ : Set I4ProjectedPathCarrier) =
      Metric.diam (Set.univ : Set (SphericalGraphVertex P (by decide)
        (geodesicIcosahedron_structure 4).2.1 one_pos)) := rfl
  have hdiam_gt : Real.pi + 2 * L_S < Metric.diam (Set.univ : Set I4ProjectedPathCarrier) := by
    rw [hdiam_I4_eq]
    exact hstrict_gt.trans_le hdiam_ge
  have hrefute_all : ∀ M : TauCeti.MetricMeasureSpace I4ProjectedPathCarrier,
      M.support = Set.univ → ¬ RoughCDs M (2 * L_S) 1 2 := by
    intro M hsupp hCDs
    have hLS_pos : 0 < L_S :=
      maxSphericalEdgeLength_pos P (by decide) (geodesicIcosahedron_structure 4).2.1 one_pos
    have hbm := thm_Bonciocat_BM M (mul_pos two_pos hLS_pos) one_pos (by norm_num : (1 : ℝ) ≤ 2)
      hCDs
    rw [hsupp, show ((2 : ℝ) - 1) / 1 = 1 by norm_num, Real.sqrt_one, one_mul] at hbm
    linarith [hdiam_gt, hbm]
  exact ⟨hcard, hcomb, hℓ, hstrict_gt, hdiam_ge, hdiam_gt, hrefute_all,
    hrefute_all I4ProjectedPathUnifMMS I4ProjectedPathUnifMMS_support_eq_univ⟩

end I4ProjectedPathCounterexample

end RoughRicciPolytopes

end
