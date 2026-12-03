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

public import RoughRicciPolytopes.Families.RealizationInvariants
public import RoughRicciPolytopes.Families.NonVacuousBenchmarksV7
public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regular Polytope Intrinsic Diameters & V7 Audit Refinements (`DCG-W1`)

This strictly additive leaf module closes Audit §4.1, §4.8(a)–(b), and DCG-2026 Remark 20 &
Theorem 21 (plus the stronger all-$d$ resolution of DCG Open Problem 4):

1. **Audit §4.1 (`gammaStdSup_le_dim_succ_div_dim`, `thm_realization_invariants_v7`)**:
   Tightens `thm_realization_invariants` Part (1) from `gammaStdSup P ≤ 2` to the sharp V7 bound
   `gammaStdSup P ≤ ((d : ℝ) + 1) / (d : ℝ) ≤ 4 / 3` using `spectralGapStdOf_mul_card_sub_one_le`
   and `P.card_vertex_ge_succ`, while retaining all sharper Parts (1)–(4).
2. **Audit §4.8(a) (`inscribed_boundaryMeasure_sandwich_sharp`,
   `four_pi_mul_inball_sq_le_boundaryArea`, `geodesicIcosahedron_ball_measure_sandwich_sharp`)**:
   Generalizes the Euclidean cone-volume upper bound from `Set.univ` to arbitrary measurable
   `A : Set (BoundaryPoint P)` via `Measure.toSphere_apply'`, proving
   `boundaryHausdorffMeasure P A ≤ ENNReal.ofReal (c_P⁻¹) * roundSphereMeasure (d - 1) 0 1
   (projS '' A)` and achieving the exact V7 `.tex` L2301 prefactor
   `(icoInballRadius k ^ 3)⁻¹ * Real.sin (r / (2 * icoInballRadius k)) ^ 2`.
3. **Audit §4.8(b) (`boundaryStretchFactor_le_sqrt_two_of_simplicial_nonobtuse`,
   `geodesicIcosahedron_pos_graph_nonvacuity_uncond`,
   `geodesicOctahedron_pos_graph_nonvacuity_uncond`)**:
   Proves unconditionally via piecewise-affine $P_1$ Lipschitz extensions
   (`lipschitzWith_deltaComplexExt`) that every simplicial convex $3$-polytope with non-obtuse
   triangular facets obeys `boundaryStretchFactor P ≤ Real.sqrt 2 < 3 / 2 < 2`, eliminating every
   external stretch hypothesis from positive graph rough-`CD` non-vacuity on `I_k` (`k ≥ 3`,
   including `I_3, I_4`) and `O_3, O_4`.
4. **DCG Remark 20 (`rem_octahedron_subdivision_degeneration`)**:
   Proves the exact octahedral pole-corner cosine formula
   `octCornerCosAngle k = (Real.sin (Real.pi / 2 ^ (k + 2))) ^ 2`, realization by an actual
   facet angle of `geodesicOctahedron k`, convergence `octMinCosAngle k → 0`, nonexistence of any
   uniform positive acuteness bound, and exact `±0.005°` degree brackets for `k = 1..5` matching
   `81.58°, 87.82°, 89.45°, 89.86°, 89.97°`.
5. **DCG Theorem 21 & Open Problem 4 (`thm_regular_intrinsic_diameters_dcg`,
   `thm_regular_intrinsic_diameters_exact_all_dim`)**:
   Packages DCG Theorem 21 verbatim for $Q_d, \beta_d, T_d$ ($d \ge 3$ and exact $d = 3$) alongside
   the strictly stronger exact all-$d$ boundary diameter identities for $\beta_d$ and $T_d$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Pointwise

namespace RoughRicciPolytopes

/-! ### 0. Pure Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem dim_succ_div_dim_le_four_thirds {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) + 1) / (d : ℝ) ≤ 4 / 3 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

-- tier: T0
theorem sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

-- tier: T0
theorem nonobtuse_cone_norm_sq_le_two {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : (a + b) ^ 2 / 2 ≤ g) (hhi : g ≤ a + b) : g ≤ 2 := by
  have hs : 0 ≤ a + b := add_nonneg ha hb
  nlinarith

-- tier: T0
theorem cross_diam_ub_le_dcg {d : ℕ} (hd : 3 ≤ d) :
    2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ 2 * Real.sqrt 2 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [div_le_iff₀ hd1_pos]
  linarith

-- tier: T0
theorem simplex_diam_ub_le_dcg {d : ℕ} (hd : 3 ≤ d) :
    max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))) ≤
      Real.sqrt (2 * (d : ℝ) / ((d : ℝ) - 1)) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * ((d : ℝ) - 1) := by positivity
  refine max_le ?_ ?_
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) - 1)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [le_div_iff₀ hd1_pos]
        linarith
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hden_pos), ← Real.sqrt_mul (by positivity)]
    have hmul : 2 * (d : ℝ) / ((d : ℝ) - 1) * (2 * (d : ℝ) * ((d : ℝ) - 1)) =
        (2 * (d : ℝ)) ^ 2 := by
      field_simp [hd1_pos.ne']
    rw [hmul, Real.sqrt_sq (by positivity)]
    linarith

-- tier: T0
theorem oct_corner_cos_formula_alg {c : ℝ} (hc : c < 1) :
    (1 - c) ^ 2 / (2 * (1 - c)) = (1 - c) / 2 := by
  have hpos : 0 < 1 - c := sub_pos.mpr hc
  field_simp [hpos.ne']

/-! ### 1. Audit §4.1: Sharp Realization-Space Trace Bound `Γ_std^* ≤ (d + 1) / d ≤ 4 / 3` -/

section RealizationInvariantsV7

/-- **Audit §4.1 (`L2349`)**: for every convex $d$-polytope `P` (`3 ≤ d`),
$$\Gamma_{\mathrm{std}}^*(\mathcal{L}(P)) \le \frac{d + 1}{d}.$$ -/
theorem gammaStdSup_le_dim_succ_div_dim {d : ℕ} (hd : 3 ≤ d) (P : ConvexPolytope d) :
    gammaStdSup P ≤ ((d : ℝ) + 1) / (d : ℝ) := by
  obtain ⟨hne, _⟩ := gammaStdSet_nonempty_and_bddAbove P hd
  refine csSup_le hne ?_
  rintro _ ⟨P', p, _, hp, rfl⟩
  obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp
  have htrace := spectralGapStdOf_mul_card_sub_one_le P' hd hc_symm hc_pos hm_pos hm_sum
  have hcard_nat : d + 1 ≤ Fintype.card P'.Vertex := P'.card_vertex_ge_succ
  have hcard : (d : ℝ) + 1 ≤ (Fintype.card P'.Vertex : ℝ) := by exact_mod_cast hcard_nat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcm1_pos : (0 : ℝ) < (Fintype.card P'.Vertex : ℝ) - 1 := by linarith
  have hgap_le : spectralGapStdOf P' p.1 p.2 ≤
      (Fintype.card P'.Vertex : ℝ) / ((Fintype.card P'.Vertex : ℝ) - 1) := by
    rw [le_div_iff₀ hcm1_pos, mul_comm]
    exact htrace
  refine hgap_le.trans ?_
  rw [div_le_div_iff₀ hcm1_pos hd_pos]
  nlinarith

/-- Universal $d$-independent upper bound $\Gamma_{\mathrm{std}}^*(\mathcal{L}(P)) \le 4 / 3$
for every convex $d$-polytope (`3 ≤ d`). -/
theorem gammaStdSup_le_four_thirds {d : ℕ} (hd : 3 ≤ d) (P : ConvexPolytope d) :
    gammaStdSup P ≤ 4 / 3 :=
  (gammaStdSup_le_dim_succ_div_dim hd P).trans (dim_succ_div_dim_le_four_thirds hd)

/-- **V7-Tightened `thm_realization_invariants_v7` (Audit §4.1)**: upgrades
`thm_realization_invariants` Part (1) from `gammaStdSup P ≤ 2` to the sharp V7 bound
`gammaStdSup P ≤ ((d : ℝ) + 1) / (d : ℝ) ≤ 4 / 3` while preserving all sharper Parts (1)–(4). -/
theorem thm_realization_invariants_v7 (d : ℕ) (hd : 3 ≤ d) (P : ConvexPolytope d)
    (q : ℕ) (hq : 3 ≤ q) :
    ((∀ {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d),
        let P_sim := similarityPolytope P hs U b
        roughRatioInf P_sim (by omega) = roughRatioInf P (by omega) ∧
        stretchInf P_sim = stretchInf P ∧
        gammaStdSup P_sim = gammaStdSup P ∧
        cSpecInf P_sim = cSpecInf P) ∧
      1 ≤ stretchInf P ∧
      0 < gammaStdSup P ∧
      gammaStdSup P ≤ ((d : ℝ) + 1) / (d : ℝ) ∧
      ((d : ℝ) + 1) / (d : ℝ) ≤ 4 / 3 ∧
      Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
      (2 ≤ P.combDiam →
        gammaStdSup P ≤ 1 ∧
        Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
        Real.pi ^ 2 / ((d : ℝ) + 1) ≤ Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P))) ∧
    (gammaStdSup (crossPolytope d hd) = 1 ∧
      Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf (crossPolytope d hd) ∧
      cSpecInf (crossPolytope d hd) ≤ 4 * (d : ℝ) * ((d : ℝ) - 1)) ∧
    (gammaStdSup (regularSimplex d hd) = ((d : ℝ) + 1) / (d : ℝ) ∧
      (d : ℝ) * Real.pi ^ 2 / ((d : ℝ) + 1) ^ 2 ≤ cSpecInf (regularSimplex d hd) ∧
      cSpecInf (regularSimplex d hd) ≤
        2 * ((d : ℝ) - 1) ^ 2 *
          max 1 (((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1))) ∧
      2 / (d : ℝ) ≤ gammaStdSup (unitHypercube d hd) ∧
      gammaStdSup (unitHypercube d hd) ≤ 1 ∧
      gammaStdSym d hd = 2 / (d : ℝ) ∧
      Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf (unitHypercube d hd) ∧
      cSpecInf (unitHypercube d hd) ≤
        (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 ∧
      (d : ℝ) * Real.pi ^ 2 / (2 * ((d : ℝ) + 1)) ≤ cSpecSym d hd ∧
      cSpecSym d hd ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3) ∧
    (IsFaceLatticeEquivalent
        (cyclicPolytope 4 (2 * q) (by decide) (Nat.le_of_succ_le (v3_ptrig_min_vertices hq)))
        (trigonometric4Polytope q hq) ∧
      cSpecInf (cyclicPolytope 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))) ≤
        (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 ∧
      cSpecInf (cyclicPolytope 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))) <
        204 * Real.pi ^ 2 * (q : ℝ) ^ 2) := by
  obtain ⟨⟨hsim, hstretch, hγ_pos, _, hcspec, hdiam2⟩, hp2, hp3, hp4⟩ :=
    thm_realization_invariants d hd P q hq
  exact ⟨⟨hsim, hstretch, hγ_pos, gammaStdSup_le_dim_succ_div_dim hd P,
    dim_succ_div_dim_le_four_thirds hd, hcspec, hdiam2⟩, hp2, hp3, hp4⟩

end RealizationInvariantsV7

/-! ### 2. Audit §4.8(a): Exact Cone-Volume Upper Bound & Sharp $c_k^{-3}$ Ball Sandwich -/

section SharpBallMeasureSandwich

/-- **Sharp Cone-Volume Hausdorff Upper Bound on Arbitrary Measurable Boundary Sets**:
for any convex $d$-polytope `P` (`2 ≤ d`) inscribed in `closedBall 0 1` with `0 ∈ interior P` and
any measurable `A : Set (BoundaryPoint P)`,
$$\mathcal{H}^{d - 1}(A) \le c_P^{-1}\,\mathcal{H}^{d - 1}(\Pi_P(A)),$$
generalizing the Euclidean cone-volume inequality from `Set.univ` to arbitrary measurable `A`. -/
theorem inscribed_boundaryHausdorffMeasure_le_sharp {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1)
    {A : Set (BoundaryPoint P)} (hA : MeasurableSet A) :
    let hd1 : 1 ≤ d := by omega
    boundaryHausdorffMeasure P A ≤
      ENNReal.ofReal (minInscribedSupport P hd1 h0)⁻¹ *
        roundSphereMeasure (d - 1) 0 1 (originRadialHomeomorph P hd h0 '' A) := by
  have hd1 : 1 ≤ d := by omega
  set c_P := minInscribedSupport P hd1 h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd1 h0
  set projS := originRadialHomeomorph P hd h0
  -- Image of `A` in `Euc d` is measurable because `BoundaryPoint.val` is a closed embedding:
  let toFrHomeo : BoundaryPoint P ≃ₜ ↥(frontier P.carrier) :=
    (BoundaryPoint.lipschitzWith_one_toFrontier P).continuous.homeoOfEquivCompactToT2
      (f := ⟨BoundaryPoint.toFrontier, BoundaryPoint.ofFrontier,
        BoundaryPoint.ofFrontier_toFrontier, BoundaryPoint.toFrontier_ofFrontier⟩)
  let toEuc : BoundaryPoint P → Euc d := Subtype.val ∘ ⇑toFrHomeo
  have htoEuc_eq : toEuc = BoundaryPoint.val := rfl
  have htoEuc_emb : MeasurableEmbedding toEuc :=
    (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).comp
      toFrHomeo.measurableEmbedding
  set A_euc : Set (Euc d) := toEuc '' A
  have hA_euc_meas : MeasurableSet A_euc := htoEuc_emb.measurableSet_image.mpr hA
  -- Disjoint facet-interior partition `A_F := A_euc ∩ F_int F`:
  let F_int : P.Facet → Set (Euc d) := fun F ↦
    F.carrier \ ⋃ G ∈ P.facets.erase F, G.carrier
  have hF_int_meas : ∀ F : P.Facet, MeasurableSet (F_int F) := fun F ↦
    F.isClosed.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun G _ ↦ G.isClosed.measurableSet)
  let A_F : P.Facet → Set (Euc d) := fun F ↦ A_euc ∩ F_int F
  have hA_F_meas : ∀ F : P.Facet, MeasurableSet (A_F F) := fun F ↦
    hA_euc_meas.inter (hF_int_meas F)
  -- `boundaryHausdorffMeasure P A = ∑ F ∈ P.facets, μHE[d - 1] (A_F F)`:
  have hA_sum :
      boundaryHausdorffMeasure P A =
        ∑ F ∈ P.facets, (μHE[d - 1] : Measure (Euc d)) (A_F F) := by
    rw [boundaryHausdorffMeasure_apply_eq_euc P hd A]
    have hsub_fr : A_euc ⊆ frontier P.carrier := by
      rintro _ ⟨x, _, rfl⟩; exact x.mem_frontier
    have hfr_eq : frontier P.carrier = ⋃ F ∈ P.facets, F.carrier :=
      P.frontier_eq_biUnion_facets
    have hdisj_AF : Set.PairwiseDisjoint (P.facets : Set P.Facet) A_F := by
      intro F₁ _ F₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      exact hz₁.2.2 (Set.mem_iUnion₂.mpr ⟨F₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
        hz₂.2.1⟩)
    have hdiff_null :
        (μHE[d - 1] : Measure (Euc d)) (A_euc \ ⋃ F ∈ P.facets, A_F F) = 0 := by
      have hsub_ov : A_euc \ ⋃ F ∈ P.facets, A_F F ⊆
          ⋃ F ∈ P.facets, ⋃ G ∈ P.facets.erase F, (F.carrier ∩ G.carrier) := by
        intro z ⟨hzA, hnot⟩
        have hz_fr : z ∈ ⋃ F ∈ P.facets, F.carrier := hfr_eq ▸ hsub_fr hzA
        obtain ⟨F, hF, hzF⟩ := Set.mem_iUnion₂.mp hz_fr
        have hnot_int : z ∉ F_int F := fun hzi ↦
          hnot (Set.mem_iUnion₂.mpr ⟨F, hF, hzA, hzi⟩)
        have hz_other : z ∈ ⋃ G ∈ P.facets.erase F, G.carrier := by
          by_contra hc; exact hnot_int ⟨hzF, hc⟩
        obtain ⟨G, hG, hzG⟩ := Set.mem_iUnion₂.mp hz_other
        exact Set.mem_iUnion₂.mpr ⟨F, hF, Set.mem_iUnion₂.mpr ⟨G, hG, hzF, hzG⟩⟩
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub_ov).trans ?_)
      refine (measure_biUnion_finset_le P.facets _).trans ?_
      refine (Finset.sum_eq_zero fun F _ ↦ nonpos_iff_eq_zero.mp ?_).le
      refine (measure_biUnion_finset_le (P.facets.erase F) _).trans ?_
      refine (Finset.sum_eq_zero fun G hG ↦ ?_).le
      exact facet_inter_euclideanHausdorffMeasure_eq_zero P hd (Finset.mem_erase.mp hG).1.symm
    have hbiU_sub : (⋃ F ∈ P.facets, A_F F) ⊆ A_euc :=
      Set.iUnion₂_subset fun F _ ↦ Set.inter_subset_left
    have hbiU_meas : MeasurableSet (⋃ F ∈ P.facets, A_F F) :=
      Finset.measurableSet_biUnion _ fun F _ ↦ hA_F_meas F
    have hsplit : (⋃ F ∈ P.facets, A_F F) ∪ (A_euc \ ⋃ F ∈ P.facets, A_F F) = A_euc :=
      Set.union_sdiff_cancel hbiU_sub
    have hdisj_sp : Disjoint (⋃ F ∈ P.facets, A_F F) (A_euc \ ⋃ F ∈ P.facets, A_F F) :=
      disjoint_sdiff_self_right
    have hm_diff : MeasurableSet (A_euc \ ⋃ F ∈ P.facets, A_F F) :=
      hA_euc_meas.diff hbiU_meas
    change (μHE[d - 1] : Measure (Euc d)) A_euc = _
    rw [← hsplit, measure_union hdisj_sp hm_diff, hdiff_null, add_zero,
      measure_biUnion_finset hdisj_AF (fun F _ ↦ hA_F_meas F)]
  -- Open radial cone `coneA F := Ioo 0 1 • A_F F` over each facet piece:
  let coneA : P.Facet → Set (Euc d) := fun F ↦ Ioo (0 : ℝ) 1 • A_F F
  -- Target spherical sector in `sphere (0 : Euc d) 1`:
  let isoE := eucSuccEquiv d hd1
  let eqSph := RoundSphere.measurableEquivSphere (d - 1) 0 1
  let s_sph : Set (Metric.sphere (0 : Euc ((d - 1) + 1)) 1) := eqSph.symm ⁻¹' (projS '' A)
  have hs_sph_meas : MeasurableSet s_sph :=
    eqSph.symm.measurable (projS.measurableEmbedding.measurableSet_image.mpr hA)
  let eSph : Metric.sphere (0 : Euc ((d - 1) + 1)) 1 ≃ₜ Metric.sphere (0 : Euc d) 1 :=
    { toFun := fun u ↦ ⟨isoE u.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp u.2]⟩
      invFun := fun v ↦ ⟨isoE.symm v.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp v.2]⟩
      left_inv := fun u ↦ Subtype.ext (isoE.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (isoE.apply_symm_apply v.1)
      continuous_toFun :=
        continuous_induced_rng.mpr (isoE.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (isoE.symm.continuous.comp continuous_subtype_val) }
  let s_E : Set (Metric.sphere (0 : Euc d) 1) := eSph '' s_sph
  have hs_E_meas : MeasurableSet s_E := eSph.measurableEmbedding.measurableSet_image.mpr hs_sph_meas
  -- Express `roundSphereMeasure (d - 1) 0 1 (projS '' A) = d * volume (Ioo 0 1 • (↑ '' s_E))`:
  have hS_cone :
      roundSphereMeasure (d - 1) 0 1 (projS '' A) =
        (d : ℝ≥0∞) * (volume : Measure (Euc d)) (Ioo (0 : ℝ) 1 • ((↑) '' s_E)) := by
    have hmap : roundSphereMeasure (d - 1) 0 1 (projS '' A) =
        (volume : Measure (Euc ((d - 1) + 1))).toSphere s_sph := by
      rw [roundSphereMeasure_zero_one_eq_map_toSphere, eqSph.symm.map_apply]
    rw [hmap, Measure.toSphere_apply' _ hs_sph_meas, finrank_euclideanSpace_fin]
    congr 1
    · exact_mod_cast Nat.sub_add_cancel hd1
    · have himg_iso : isoE '' (Ioo (0 : ℝ) 1 • ((↑) '' s_sph)) = Ioo (0 : ℝ) 1 • ((↑) '' s_E) := by
        ext z
        constructor
        · rintro ⟨_, ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          exact ⟨t, ht, (eSph u).1, ⟨eSph u, ⟨u, hu, rfl⟩, rfl⟩, by simp [eSph, map_smul]⟩
        · rintro ⟨t, ht, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          exact ⟨t • u.1, ⟨t, ht, u.1, ⟨u, hu, rfl⟩, rfl⟩, by simp [eSph, map_smul]⟩
      rw [← himg_iso, ← isoE.measurePreserving.measure_preimage_emb
        isoE.toHomeomorph.measurableEmbedding, Set.preimage_image_eq _ isoE.injective]
  -- Every `coneA F` is contained in `Ioo 0 1 • ((↑) '' s_E)`:
  have hcone_sub : ∀ F ∈ P.facets, coneA F ⊆ Ioo (0 : ℝ) 1 • ((↑) '' s_E) := by
    rintro F _ _ ⟨t, ht, y, ⟨⟨x, hxA, rfl⟩, _⟩, rfl⟩
    have hx_le1 : ‖x.val‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hInscribed (P.isClosed.frontier_subset x.mem_frontier)
    have hx_pos : 0 < ‖x.val‖ :=
      hc_pos.trans_le ((closedBall_minInscribedSupport_subset P hd1 h0).2 x)
    have ht'_mem : t * ‖x.val‖ ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos ht.1 hx_pos, by nlinarith [ht.1, ht.2, hx_le1, hx_pos]⟩
    let u0 : Metric.sphere (0 : Euc ((d - 1) + 1)) 1 := eqSph (projS x)
    have hu0_mem : u0 ∈ s_sph := by
      change eqSph.symm (eqSph (projS x)) ∈ projS '' A
      rw [MeasurableEquiv.symm_apply_apply]
      exact ⟨x, hxA, rfl⟩
    have hu0_val : (eSph u0).1 = ‖x.val‖⁻¹ • x.val := by
      change isoE (eqSph (projS x)).1 = ‖x.val‖⁻¹ • x.val
      exact originRadialHomeomorph_val P hd h0 x
    refine ⟨t * ‖x.val‖, ht'_mem, (eSph u0).1, ⟨eSph u0, ⟨u0, hu0_mem, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    rw [hu0_val, htoEuc_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]
  -- Pairwise disjointness of `coneA F` across facets:
  have hcone_disj : Set.PairwiseDisjoint (P.facets : Set P.Facet) coneA := by
    intro F₁ _ F₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ ⟨t₂, ht₂, y₂, hy₂, heq⟩
    have hg₁ : gauge (polytopeGaugeSet P 0) y₁ = 1 := by
      simpa [sub_zero] using (mem_frontier_iff_gauge_eq_one P h0 y₁).mp (F₁.subset_frontier hy₁.2.1)
    have hg₂ : gauge (polytopeGaugeSet P 0) y₂ = 1 := by
      simpa [sub_zero] using (mem_frontier_iff_gauge_eq_one P h0 y₂).mp (F₂.subset_frontier hy₂.2.1)
    have ht_eq : t₁ = t₂ := by
      have h1 := congrArg (gauge (polytopeGaugeSet P 0)) heq.symm
      rwa [gauge_smul_of_nonneg ht₁.1.le, gauge_smul_of_nonneg ht₂.1.le, hg₁, hg₂,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    subst ht_eq
    have hy_eq : y₁ = y₂ := smul_right_injective _ ht₁.1.ne' heq.symm
    subst hy_eq
    exact hy₁.2.2 (Set.mem_iUnion₂.mpr ⟨F₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
      hy₂.2.1⟩)
  -- Cone volume identity `(d : ℝ≥0∞) * volume (coneA F) = ofReal s_F * μHE[d - 1] (A_F F)`:
  have hcone_vol : ∀ F : P.Facet,
      MeasurableSet (coneA F) ∧
      (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneA F) =
        ENNReal.ofReal (inscribedFacetSupport P h0 F) *
          (μHE[d - 1] : Measure (Euc d)) (A_F F) := by
    intro F
    obtain ⟨hwF, hsF_pos, hFeq, _⟩ := inscribedFacetNormal_props P h0 F
    set wF := inscribedFacetNormal P h0 F
    set sF := inscribedFacetSupport P h0 F
    let H_F : Submodule ℝ (Euc d) := (Submodule.span ℝ ({wF} : Set (Euc d)))ᗮ
    have hwF_ne : wF ≠ 0 := by intro h; rw [h, norm_zero] at hwF; exact zero_ne_one hwF
    have hfin_H : Module.finrank ℝ H_F = d - 1 := by
      have hsum :=
        Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({wF} : Set (Euc d)))
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hwF_ne] at hsum
      dsimp only [H_F]
      omega
    let isoH : H_F ≃ₗᵢ[ℝ] Euc (d - 1) :=
      (stdOrthonormalBasis ℝ H_F).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin_H))
    let Φ_prod : ℝ × Euc (d - 1) → Euc d := fun p ↦ p.1 • wF + (isoH.symm p.2 : Euc d)
    let Ψ_prod : Euc d → ℝ × Euc (d - 1) := fun z ↦
      (⟪wF, z⟫, isoH ⟨z - ⟪wF, z⟫ • wF, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hwF, real_inner_comm]
        ring⟩)
    have hleft_prod : Function.LeftInverse Ψ_prod Φ_prod := fun ⟨h, y⟩ ↦ by
      have hin : ⟪wF, h • wF + (isoH.symm y : Euc d)⟫ = h := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hwF,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm y).2]
        ring
      apply Prod.ext
      · exact hin
      · apply isoH.symm.injective
        apply Subtype.ext
        dsimp only [Ψ_prod, Φ_prod]
        rw [isoH.symm_apply_apply]
        change (h • wF + (isoH.symm y : Euc d)) -
          ⟪wF, h • wF + (isoH.symm y : Euc d)⟫ • wF = (isoH.symm y : Euc d)
        rw [hin, add_sub_cancel_left]
    have hright_prod : Function.RightInverse Ψ_prod Φ_prod := fun z ↦ by
      dsimp only [Φ_prod, Ψ_prod]
      rw [isoH.symm_apply_apply]
      change ⟪wF, z⟫ • wF + (z - ⟪wF, z⟫ • wF) = z
      abel
    have hmp_Φ : MeasurePreserving Φ_prod (volume.prod volume) volume := by
      let L_iso : WithLp 2 (ℝ × Euc (d - 1)) ≃ₗᵢ[ℝ] Euc d :=
        LinearIsometryEquiv.ofBounds
          { toFun := fun p ↦ Φ_prod (WithLp.ofLp p)
            map_add' := fun p q ↦ by
              dsimp [Φ_prod]; rw [add_smul, map_add, Submodule.coe_add]; abel
            map_smul' := fun r p ↦ by
              dsimp [Φ_prod]; rw [mul_smul, map_smul, Submodule.coe_smul_of_tower, smul_add]
            invFun := fun z ↦ WithLp.toLp 2 (Ψ_prod z)
            left_inv := fun p ↦ congrArg (WithLp.toLp 2) (hleft_prod (WithLp.ofLp p))
            right_inv := hright_prod }
          (fun p ↦ by
            have hsq : ‖Φ_prod (WithLp.ofLp p)‖ ^ 2 = ‖p‖ ^ 2 := by
              dsimp [Φ_prod]
              rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hwF, mul_one, sq_abs,
                Submodule.norm_coe, isoH.symm.norm_map, real_inner_smul_left,
                Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm _).2,
                mul_zero, mul_zero, add_zero, WithLp.prod_norm_sq_eq_of_L2]
              simp [Real.norm_eq_abs, sq_abs]
            exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)
          (fun z ↦ by
            have hsq : ‖WithLp.toLp 2 (Ψ_prod z)‖ ^ 2 = ‖z‖ ^ 2 := by
              have hz := hright_prod z
              conv_rhs => rw [← hz]
              dsimp [Φ_prod]
              rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
                hwF, mul_one, sq_abs, Submodule.norm_coe, isoH.symm.norm_map,
                real_inner_smul_left,
                Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm _).2,
                mul_zero, mul_zero, add_zero]
              simp [Real.norm_eq_abs, sq_abs]
            exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)
      exact L_iso.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Euc (d - 1)))
    let sliceMap : Euc (d - 1) → Euc d := fun y ↦ Φ_prod (sF, y)
    let B_F : Set (Euc (d - 1)) := sliceMap ⁻¹' A_F F
    have hslice_cont : Continuous sliceMap := by dsimp [sliceMap, Φ_prod]; fun_prop
    have hB_meas : MeasurableSet B_F := (hA_F_meas F).preimage hslice_cont.measurable
    have hiso_slice : Isometry sliceMap := Isometry.of_dist_eq fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      dsimp [sliceMap, Φ_prod]
      rw [add_sub_add_left_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
        ← map_sub, isoH.symm.norm_map]
    have himg_BF : sliceMap '' B_F = A_F F := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz
        have hz_s : (Ψ_prod z).1 = sF := hFeq z hz.2.1
        have h1 : sliceMap (Ψ_prod z).2 = z := by
          dsimp only [sliceMap]; rw [← hz_s, Prod.eta]; exact hright_prod z
        refine ⟨(Ψ_prod z).2, ?_, h1⟩
        change sliceMap (Ψ_prod z).2 ∈ A_F F; rwa [h1]
    have hvol_BF : (volume : Measure (Euc (d - 1))) B_F =
        (μHE[d - 1] : Measure (Euc d)) (A_F F) := by
      have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
        have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
        rwa [finrank_euclideanSpace_fin] at h
      rw [← himg_BF, hiso_slice.euclideanHausdorffMeasure_image, hvol_euc]
    let E_prod : Set (ℝ × Euc (d - 1)) := {p | p.1 ∈ Ioo 0 sF ∧ (sF / p.1) • p.2 ∈ B_F}
    have hE_meas : MeasurableSet E_prod :=
      (isOpen_Ioo.measurableSet.preimage continuous_fst.measurable).inter
        (hB_meas.preimage ((measurable_const.div measurable_fst).smul measurable_snd))
    have hΦ_E : Φ_prod '' E_prod = coneA F := by
      ext z
      constructor
      · rintro ⟨⟨h, y⟩, ⟨hh, hyB⟩, rfl⟩
        set t := h / sF
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hh.1 hsF_pos, (div_lt_one hsF_pos).mpr hh.2⟩
        refine ⟨t, ht_mem, sliceMap ((sF / h) • y), hyB, ?_⟩
        dsimp [sliceMap, Φ_prod, t]
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hsF_pos.ne', map_smul,
          Submodule.coe_smul_of_tower, smul_smul]
        have hmul1 : h / sF * (sF / h) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
        rw [hmul1, one_smul]
      · rintro ⟨t, ht, x, hxF, rfl⟩
        have hx_s : (Ψ_prod x).1 = sF := hFeq x hxF.2.1
        let y₀ := (Ψ_prod x).2
        have hx_eq : sliceMap y₀ = x := by
          dsimp only [sliceMap, y₀]; rw [← hx_s, Prod.eta]; exact hright_prod x
        refine ⟨(t * sF, t • y₀), ⟨⟨mul_pos ht.1 hsF_pos, ?_⟩, ?_⟩, ?_⟩
        · nlinarith [ht.2, hsF_pos]
        · have hcancel : (sF / (t * sF)) • (t • y₀) = y₀ := by
            rw [smul_smul]
            have h1 : sF / (t * sF) * t = 1 := by field_simp [hsF_pos.ne', ht.1.ne']
            rw [h1, one_smul]
          change sliceMap ((sF / (t * sF)) • (t • y₀)) ∈ A_F F
          rwa [hcancel, hx_eq]
        · dsimp [Φ_prod]
          have hlin : (t * sF) • wF + (isoH.symm (t • y₀) : Euc d) = t • sliceMap y₀ := by
            dsimp [sliceMap, Φ_prod]
            rw [map_smul, Submodule.coe_smul_of_tower, smul_add, smul_smul]
          rw [hlin, hx_eq]
    let hcone_hemb : Homeomorph (ℝ × Euc (d - 1)) (Euc d) :=
      { toFun := Φ_prod
        invFun := Ψ_prod
        left_inv := hleft_prod
        right_inv := hright_prod
        continuous_toFun := (continuous_fst.smul continuous_const).add
          ((Submodule.subtypeL H_F).continuous.comp (isoH.symm.continuous.comp continuous_snd))
        continuous_invFun := Continuous.prodMk
          (innerSL ℝ wF).continuous
          (isoH.continuous.comp (Continuous.subtype_mk
            (continuous_id.sub ((innerSL ℝ wF).continuous.smul continuous_const)) _)) }
    have hcone_meas : MeasurableSet (coneA F) := by
      have hcoe : (⇑hcone_hemb : ℝ × Euc (d - 1) → Euc d) = Φ_prod := rfl
      rw [← hΦ_E, ← hcoe]
      exact hcone_hemb.measurableEmbedding.measurableSet_image.mpr hE_meas
    have hpre_E : Φ_prod ⁻¹' coneA F = E_prod := by
      rw [← hΦ_E]; exact Set.preimage_image_eq E_prod hleft_prod.injective
    have hprod_val : (volume : Measure (Euc d)) (coneA F) =
        ENNReal.ofReal (sF / (d : ℝ)) * (volume : Measure (Euc (d - 1))) B_F := by
      rw [← hmp_Φ.measure_preimage hcone_meas.nullMeasurableSet, hpre_E,
        Measure.prod_apply hE_meas]
      have hslice : ∀ h : ℝ,
          (volume : Measure (Euc (d - 1))) (Prod.mk h ⁻¹' E_prod) =
            (Ioo 0 sF).indicator
              (fun h ↦ ENNReal.ofReal ((h / sF) ^ (d - 1)) *
                (volume : Measure (Euc (d - 1))) B_F) h := fun h ↦ by
        by_cases hh : h ∈ Ioo 0 sF
        · rw [Set.indicator_of_mem hh]
          have hset : Prod.mk h ⁻¹' E_prod = (h / sF) • B_F := by
            ext y
            constructor
            · intro hy
              refine ⟨(sF / h) • y, hy.2, ?_⟩
              change (h / sF) • ((sF / h) • y) = y
              rw [smul_smul]
              have h1 : h / sF * (sF / h) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
              rw [h1, one_smul]
            · rintro ⟨w, hw, rfl⟩
              refine ⟨hh, ?_⟩
              change (sF / h) • ((h / sF) • w) ∈ B_F
              rw [smul_smul]
              have h1 : sF / h * (h / sF) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
              rwa [h1, one_smul]
          rw [hset, Measure.addHaar_smul_of_nonneg volume (div_pos hh.1 hsF_pos).le,
            finrank_euclideanSpace_fin]
        · rw [Set.indicator_of_notMem hh]
          have hset : Prod.mk h ⁻¹' E_prod = ∅ := by
            ext y; simp only [E_prod, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            exact fun hy ↦ hh hy.1
          rw [hset, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator isOpen_Ioo.measurableSet, lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hint_eq :
          ∫⁻ h in Ioo 0 sF, ENNReal.ofReal ((h / sF) ^ (d - 1)) ∂volume =
            ENNReal.ofReal (∫ h in (0 : ℝ)..sF, (h / sF) ^ (d - 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal,
          intervalIntegral.integral_of_le hsF_pos.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        · have hc : Continuous fun h : ℝ ↦ (h / sF) ^ (d - 1) := by fun_prop
          exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with h hh
          exact pow_nonneg (div_pos hh.1 hsF_pos).le _
      rw [hint_eq]
      congr 1
      have hrew_pow : ∀ h : ℝ, (h / sF) ^ (d - 1) = (sF ^ (d - 1))⁻¹ * h ^ (d - 1) := fun h ↦ by
        rw [div_pow, div_eq_inv_mul]
      simp_rw [hrew_pow]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : d - 1 + 1 ≠ 0),
        sub_zero, show d - 1 + 1 = d by omega, Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]
      have hsF_d : sF ^ d = sF * sF ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
      rw [hsF_d]
      field_simp [hsF_pos.ne', (show (d : ℝ) ≠ 0 by positivity)]
    refine ⟨hcone_meas, ?_⟩
    rw [hprod_val, hvol_BF, ← mul_assoc]
    congr 1
    have hd_ofReal : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := (ENNReal.ofReal_natCast d).symm
    rw [hd_ofReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  -- Combine cone sums with `minInscribedSupport_le_facet`:
  have hsum_cones :
      ∑ F ∈ P.facets, (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneA F) ≤
        roundSphereMeasure (d - 1) 0 1 (projS '' A) := by
    rw [← Finset.mul_sum,
      ← measure_biUnion_finset hcone_disj (fun F _ ↦ (hcone_vol F).1), hS_cone]
    exact mul_le_mul_of_nonneg_left (measure_mono (Set.iUnion₂_subset hcone_sub)) zero_le
  have hlhs_ge :
      ENNReal.ofReal c_P * boundaryHausdorffMeasure P A ≤
        ∑ F ∈ P.facets, (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneA F) := by
    rw [hA_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    rw [(hcone_vol F).2]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (minInscribedSupport_le_facet P hd1 h0 F)) zero_le
  have hcancel_c : ENNReal.ofReal c_P⁻¹ * ENNReal.ofReal c_P = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]
  calc boundaryHausdorffMeasure P A
      = (ENNReal.ofReal c_P⁻¹ * ENNReal.ofReal c_P) * boundaryHausdorffMeasure P A := by
        rw [hcancel_c, one_mul]
    _ = ENNReal.ofReal c_P⁻¹ * (ENNReal.ofReal c_P * boundaryHausdorffMeasure P A) :=
        mul_assoc _ _ _
    _ ≤ ENNReal.ofReal c_P⁻¹ * roundSphereMeasure (d - 1) 0 1 (projS '' A) :=
        mul_le_mul_of_nonneg_left (hlhs_ge.trans hsum_cones) zero_le

/-- **Cauchy Convex Surface-Area Lower Bound in 3D** ($4\pi c_P^2 \le \mathcal{H}^2(\partial P)$).
-/
theorem four_pi_mul_inball_sq_le_boundaryArea (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc 3) 1) :
    ENNReal.ofReal (4 * Real.pi * minInscribedSupport P (by decide) h0 ^ 2) ≤
      boundaryArea P := by
  have hc_pos : 0 < minInscribedSupport P (by decide) h0 :=
    minInscribedSupport_pos P (by decide) h0
  have hsand := (inscribed_boundaryMeasure_sandwich P (by decide) h0 hInscribed
    MeasurableSet.univ).1.1
  have himg : originRadialHomeomorph P (by decide) h0 '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact (originRadialHomeomorph P (by decide) h0).surjective.range_eq
  rw [himg] at hsand
  obtain ⟨h4pi, _⟩ := unitSphereProbMeasure_dim3_ball_eq_sin_half_sq
    (originRadialHomeomorph P (by decide) h0 (BoundaryPoint.nonempty P (by decide)).some)
  rw [h4pi] at hsand
  have hmul : ENNReal.ofReal (4 * Real.pi * minInscribedSupport P (by decide) h0 ^ 2) =
      ENNReal.ofReal (minInscribedSupport P (by decide) h0 ^ 2) * ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hmul]
  exact hsand

/-- **Sharp Inscribed Probability-Measure Sandwich (`c_P^d` lower, `c_P^{-d}` upper)** for every
measurable set `A : Set (BoundaryPoint P)` (`2 ≤ d`). -/
theorem inscribed_boundaryMeasure_sandwich_sharp {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1)
    {A : Set (BoundaryPoint P)} (hA : MeasurableSet A) :
    let hd1 : 1 ≤ d := by omega
    let c_P := minInscribedSupport P hd1 h0
    let projS := originRadialHomeomorph P hd h0
    ENNReal.ofReal (c_P ^ d) * unitSphereProbMeasure d (projS '' A) ≤ boundaryMeasure P A ∧
    boundaryMeasure P A ≤
      ENNReal.ofReal ((c_P ^ d)⁻¹) * unitSphereProbMeasure d (projS '' A) := by
  have hd1 : 1 ≤ d := by omega
  set c_P := minInscribedSupport P hd1 h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd1 h0
  set projS := originRadialHomeomorph P hd h0
  have hlo := (inscribed_boundaryMeasure_sandwich P hd h0 hInscribed hA).2.1
  refine ⟨hlo, ?_⟩
  have hH_ub := inscribed_boundaryHausdorffMeasure_le_sharp P hd h0 hInscribed hA
  have hH_univ := (inscribed_boundaryMeasure_sandwich P hd h0 hInscribed MeasurableSet.univ).1.1
  have himg_u : projS '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact projS.surjective.range_eq
  rw [himg_u] at hH_univ
  have hArea_inv :
      (boundaryArea P)⁻¹ ≤
        ENNReal.ofReal ((c_P ^ (d - 1))⁻¹) * (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ := by
    have h1 := ENNReal.inv_le_inv.mpr hH_univ
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hc_pos _)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos (pow_pos hc_pos _)] at h1
    exact h1
  have hpow_d : (c_P ^ d)⁻¹ = (c_P ^ (d - 1))⁻¹ * c_P⁻¹ := by
    have hd_eq : c_P ^ d = c_P ^ (d - 1) * c_P := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
    rw [hd_eq, mul_inv]
  rw [boundaryMeasure, smul_apply, smul_eq_mul, unitSphereProbMeasure, smul_apply, smul_eq_mul]
  calc (boundaryArea P)⁻¹ * boundaryHausdorffMeasure P A
      ≤ (ENNReal.ofReal ((c_P ^ (d - 1))⁻¹) * (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹) *
          (ENNReal.ofReal c_P⁻¹ * roundSphereMeasure (d - 1) 0 1 (projS '' A)) :=
        mul_le_mul' hArea_inv hH_ub
    _ = (ENNReal.ofReal ((c_P ^ (d - 1))⁻¹) * ENNReal.ofReal c_P⁻¹) *
          ((roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ *
            roundSphereMeasure (d - 1) 0 1 (projS '' A)) := by ring
    _ = ENNReal.ofReal ((c_P ^ d)⁻¹) *
          ((roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ *
            roundSphereMeasure (d - 1) 0 1 (projS '' A)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc_pos.le _)), ← hpow_d]

/-- **Audit §4.8(a) — Exact V7 `.tex` L2301 Ball Measure Sandwich on Dyadic Geodesic Icosahedra**:
for every $k \in \mathbb{N}$, $x_0 \in \partial I_k$, and $r \in (0, c_k \pi]$,
$$c_k^3\,\sin^2\Bigl(\frac{c_k r}{2}\Bigr) \le
  \mu_k\bigl(B_{\partial I_k}(x_0, r)\bigr) \le
  c_k^{-3}\,\sin^2\Bigl(\frac{r}{2 c_k}\Bigr).$$ -/
theorem geodesicIcosahedron_ball_measure_sandwich_sharp (k : ℕ)
    (x₀ : BoundaryPoint (geodesicIcosahedron k)) {r : ℝ}
    (hr0 : 0 < r) (hr_pi : r ≤ icoInballRadius k * Real.pi) :
    icoInballRadius k ^ 3 * Real.sin (icoInballRadius k * r / 2) ^ 2 ≤
        (boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r)).toReal ∧
      (boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r)).toReal ≤
        (icoInballRadius k ^ 3)⁻¹ * Real.sin (r / (2 * icoInballRadius k)) ^ 2 := by
  refine ⟨(geodesicIcosahedron_ball_measure_sandwich k x₀ hr0 hr_pi).1, ?_⟩
  obtain ⟨_, h0_int, hsub1, _, _, _, _, _, _, _, _, _, _, hsupp_d⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, hs_le, hS_lt, _, _, _⟩ := icoRec_lyapunov_bounds k
  set c_k := icoInballRadius k
  have hck_pos : 0 < c_k := by
    dsimp only [c_k, icoInballRadius]
    refine Real.sqrt_pos.mpr ?_
    have := pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le) two_ne_zero
    linarith
  set c_P := minInscribedSupport (geodesicIcosahedron k) (by decide) h0_int
  have hc_ge : c_k ≤ c_P := (hsupp_d h0_int).1
  have hcP_pos : 0 < c_P := hck_pos.trans_le hc_ge
  set projS := originRadialHomeomorph (geodesicIcosahedron k) (by decide) h0_int
  set u₀ := projS x₀
  have hinc_hi : projS '' Metric.ball x₀ r ⊆ Metric.ball u₀ (r / c_P) := by
    rintro _ ⟨x, hx, rfl⟩
    have hdx : dist x₀ x < r := by simpa [Metric.mem_ball, dist_comm] using hx
    rw [Metric.mem_ball, dist_comm]
    have hbi := (inscribed_originRadialProj_biLipschitz (geodesicIcosahedron k) (by decide)
      h0_int hsub1 x₀ x).1
    exact (lt_div_iff₀ hcP_pos).mpr (by rw [mul_comm]; exact hbi.trans_lt hdx)
  have hsand_hi := (inscribed_boundaryMeasure_sandwich_sharp (geodesicIcosahedron k) (by decide)
    h0_int hsub1 (measurableSet_ball : MeasurableSet (Metric.ball x₀ r))).2
  obtain ⟨_, hcap_u₀⟩ := unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀
  have hr_cP_pi : r / c_P ≤ Real.pi := by
    calc r / c_P ≤ r / c_k := div_le_div_of_nonneg_left hr0.le hck_pos hc_ge
      _ ≤ (c_k * Real.pi) / c_k := div_le_div_of_nonneg_right hr_pi hck_pos.le
      _ = Real.pi := mul_div_cancel_left₀ Real.pi hck_pos.ne'
  have hm_hi : boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r) ≤
      ENNReal.ofReal ((c_P ^ 3)⁻¹ * Real.sin (r / (2 * c_P)) ^ 2) := by
    have hr2 : r / c_P / 2 = r / (2 * c_P) := by ring
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hcP_pos.le 3)), ← hr2,
      ← hcap_u₀ (div_pos hr0 hcP_pos) hr_cP_pi]
    exact hsand_hi.trans (mul_le_mul_of_nonneg_left (measure_mono hinc_hi) zero_le)
  have hreal_hi : (boundaryMeasure (geodesicIcosahedron k) (Metric.ball x₀ r)).toReal ≤
      (c_P ^ 3)⁻¹ * Real.sin (r / (2 * c_P)) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_hi).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have hsin_le : Real.sin (r / (2 * c_P)) ≤ Real.sin (r / (2 * c_k)) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · linarith only [div_pos hr0 (mul_pos two_pos hcP_pos), Real.pi_pos]
    · have : r / (2 * c_k) ≤ (c_k * Real.pi) / (2 * c_k) :=
        div_le_div_of_nonneg_right hr_pi (by positivity)
      have hsimp : (c_k * Real.pi) / (2 * c_k) = Real.pi / 2 := by field_simp [hck_pos.ne']
      linarith only [this, hsimp]
    · exact div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith)
  have hsin_nn : 0 ≤ Real.sin (r / (2 * c_P)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have : r / (2 * c_P) ≤ r / c_P := by
      have : 0 ≤ r / c_P := by positivity
      linarith [show r / (2 * c_P) = (r / c_P) / 2 by ring]
    exact this.trans hr_cP_pi
  have hinv_le : (c_P ^ 3)⁻¹ ≤ (c_k ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hck_pos 3) (pow_le_pow_left₀ hck_pos.le hc_ge 3)
  exact hreal_hi.trans (mul_le_mul hinv_le (pow_le_pow_left₀ hsin_nn hsin_le 2)
    (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hck_pos.le 3)))

end SharpBallMeasureSandwich

/-! ### 3. Audit §4.8(b): Universal Non-Obtuse Stretch Bound `ς_∂P ≤ √2` & Non-Vacuity -/

section UnconditionalBoundaryStretch

/-- **Pure 2D Non-Obtuse Cone Gradient Bound**: on any non-degenerate Euclidean triangle
`σ : EuclideanSimplex 3` in `ℝ²` whose three interior angles are non-obtuse, every affine
function `g : Fin 3 → ℝ` that is $1$-Lipschitz along all three edges satisfies
`‖affineExtGrad σ g‖ ≤ √2`. -/
theorem triangle_grad_norm_le_sqrt_two_of_nonobtuse (σ : EuclideanSimplex 3)
    (hnonobt : ∀ i j k : Fin 3, i ≠ k → j ≠ k → i ≠ j →
      0 ≤ ⟪σ.vertex i - σ.vertex k, σ.vertex j - σ.vertex k⟫)
    {g : Fin 3 → ℝ} (hlip : ∀ i j : Fin 3, |g i - g j| ≤ ‖σ.vertex i - σ.vertex j‖) :
    ‖affineExtGrad σ g‖ ≤ Real.sqrt 2 := by
  set v := affineExtGrad σ g
  -- Key inner-product bound along any pair of distinct vertices:
  have hinner_edge : ∀ i j : Fin 3,
      |⟪v, σ.vertex i - σ.vertex j⟫| ≤ ‖σ.vertex i - σ.vertex j‖ := by
    intro i j
    have hdiff := affineExt_sub_eq_inner σ g (σ.vertex i) (σ.vertex j)
    rw [affineExt_vertex, affineExt_vertex] at hdiff
    rw [← hdiff]
    exact hlip i j
  -- Helper: if `w = c₁ • e₁ + c₂ • e₂` with `c₁, c₂ ≥ 0`, `⟪e₁, e₂⟫ ≥ 0`, and
  -- `|⟪w, e_r⟫| ≤ ‖e_r‖`, then `‖w‖ ^ 2 ≤ 2`:
  have hcone : ∀ (w e₁ e₂ : Euc 2) (c₁ c₂ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ ⟪e₁, e₂⟫ →
      w = c₁ • e₁ + c₂ • e₂ →
      |⟪w, e₁⟫| ≤ ‖e₁‖ → |⟪w, e₂⟫| ≤ ‖e₂‖ →
      ‖w‖ ^ 2 ≤ 2 := by
    intro w e₁ e₂ c₁ c₂ hc₁ hc₂ hdot hw h1 h2
    set a := c₁ * ‖e₁‖
    set b := c₂ * ‖e₂‖
    have ha : 0 ≤ a := mul_nonneg hc₁ (norm_nonneg _)
    have hb : 0 ≤ b := mul_nonneg hc₂ (norm_nonneg _)
    have hlo : (a + b) ^ 2 / 2 ≤ ‖w‖ ^ 2 := by
      have hsq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * c₁ * c₂ * ⟪e₁, e₂⟫ := by
        rw [hw, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hc₁, abs_of_nonneg hc₂, real_inner_smul_left, real_inner_smul_right]
        dsimp [a, b]; ring
      have hcross : 0 ≤ 2 * c₁ * c₂ * ⟪e₁, e₂⟫ := by positivity
      nlinarith [sq_nonneg (a - b)]
    have hhi : ‖w‖ ^ 2 ≤ a + b := by
      have hself : ‖w‖ ^ 2 = c₁ * ⟪w, e₁⟫ + c₂ * ⟪w, e₂⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => enter [2]; rw [hw]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm e₁ w, real_inner_comm e₂ w]
      have hb1 : c₁ * ⟪w, e₁⟫ ≤ a :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hc₁
      have hb2 : c₂ * ⟪w, e₂⟫ ≤ b :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hc₂
      linarith
    exact nonobtuse_cone_norm_sq_le_two ha hb hlo hhi
  -- Express `v` in the basis `{a, b}` (`a = v₁ - v₀`, `b = v₂ - v₀`) of `Euc 2`:
  set p0 := σ.vertex 0
  set p1 := σ.vertex 1
  set p2 := σ.vertex 2
  set e1 := p1 - p0
  set e2 := p2 - p0
  have hlin : LinearIndependent ℝ ![e1, e2] := by
    have haff := σ.affineIndependent
    rw [affineIndependent_iff_linearIndependent_vsub ℝ σ.vertex (0 : Fin 3)] at haff
    let emb : Fin 2 ↪ {x : Fin 3 // x ≠ 0} :=
      ⟨fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩, by decide⟩
    have hcomp : LinearIndependent ℝ (fun i : Fin 2 ↦ σ.vertex (emb i : Fin 3) -ᵥ σ.vertex 0) :=
      haff.comp emb emb.injective
    have hfun : (fun i : Fin 2 ↦ (σ.vertex (emb i : Fin 3) -ᵥ σ.vertex 0)) = ![e1, e2] := by
      ext i j; fin_cases i <;> rfl
    rwa [hfun] at hcomp
  have hspan : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hlin, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hv_mem : v ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc_eq⟩ := hv_mem
  rw [Fin.sum_univ_two] at hc_eq
  set α := c 0
  set β := c 1
  have hv_eq : v = α • e1 + β • e2 := hc_eq.symm
  have hsq_le : ‖v‖ ^ 2 ≤ 2 := by
    -- Helper handling `w = x • e1 + y • e2` when `0 ≤ x`:
    have hpos_x : ∀ (w : Euc 2) (x y : ℝ),
        0 ≤ x → w = x • e1 + y • e2 →
        (∀ i j : Fin 3, |⟪w, σ.vertex i - σ.vertex j⟫| ≤ ‖σ.vertex i - σ.vertex j‖) →
        ‖w‖ ^ 2 ≤ 2 := by
      intro w x y hx hw hlipw
      by_cases hy : 0 ≤ y
      · exact hcone w e1 e2 x y hx hy (hnonobt 1 2 0 (by decide) (by decide) (by decide))
          hw (hlipw 1 0) (hlipw 2 0)
      · push Not at hy
        by_cases hxy : 0 ≤ x + y
        · have hw1 : w = (x + y) • (p1 - p0) + (-y) • (p1 - p2) := by
            rw [hw]; dsimp [e1, e2]; module
          have hdot1 : 0 ≤ ⟪p1 - p0, p1 - p2⟫ := by
            have h := hnonobt 0 2 1 (by decide) (by decide) (by decide)
            have : ⟪p1 - p0, p1 - p2⟫ = ⟪p0 - p1, p2 - p1⟫ := by
              rw [show p1 - p0 = -(p0 - p1) by abel, show p1 - p2 = -(p2 - p1) by abel,
                inner_neg_neg]
            rwa [this]
          exact hcone w (p1 - p0) (p1 - p2) (x + y) (-y) hxy (by linarith) hdot1
            hw1 (hlipw 1 0) (hlipw 1 2)
        · push Not at hxy
          have hw2 : w = x • (p1 - p2) + (-(x + y)) • (p0 - p2) := by
            rw [hw]; dsimp [e1, e2]; module
          have hdot2 : 0 ≤ ⟪p1 - p2, p0 - p2⟫ :=
            hnonobt 1 0 2 (by decide) (by decide) (by decide)
          exact hcone w (p1 - p2) (p0 - p2) x (-(x + y)) hx (by linarith) hdot2
            hw2 (hlipw 1 2) (hlipw 0 2)
    by_cases hα : 0 ≤ α
    · exact hpos_x v α β hα hv_eq hinner_edge
    · push Not at hα
      have hneg_eq : -v = (-α) • e1 + (-β) • e2 := by rw [hv_eq]; module
      have hneg_lip : ∀ i j : Fin 3,
          |⟪-v, σ.vertex i - σ.vertex j⟫| ≤ ‖σ.vertex i - σ.vertex j‖ := fun i j ↦ by
        rw [inner_neg_left, abs_neg]; exact hinner_edge i j
      rw [← norm_neg]
      exact hpos_x (-v) (-α) (-β) (by linarith) hneg_eq hneg_lip
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Universal Non-Obtuse Simplicial Stretch Bound (`ς_∂P ≤ √2`)**:
for every simplicial convex $3$-polytope `P` whose triangular facets are all non-obtuse
(`0 ≤ ⟪u - w, v - w⟫` at every facet corner), the intrinsic-to-$1$-skeleton stretch factor satisfies
$$\varsigma_{\partial P}(P) \le \sqrt{2} < \frac{3}{2} < 2.$$ -/
theorem boundaryStretchFactor_le_sqrt_two_of_simplicial_nonobtuse (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P)
    (hnonobt : ∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v → 0 ≤ ⟪u.1 - w.1, v.1 - w.1⟫) :
    boundaryStretchFactor P ≤ Real.sqrt 2 := by
  let T := canonicalPullingTriangulation P (le_refl 3)
  -- Every pair of distinct vertices of a cell of `T` lies in the same simplicial facet, hence
  -- forms an edge of `P.oneSkeleton`:
  have hcell_adj : ∀ (c : T.Cell) (i j : Fin 3), i ≠ j →
      P.oneSkeleton.Adj (T.cellVertex c i) (T.cellVertex c j) := fun c i j hij ↦
    (hSimp (T.cellFacet c)).2 _ (T.cellVertex_mem_facet c i) _ (T.cellVertex_mem_facet c j)
      (fun h ↦ hij (T.cellVertex_injective c h))
  -- Every model triangle `T.simplex c` has the exact same pairwise edge lengths and inner products
  -- as its polytope vertices in `Euc 3`, hence is non-obtuse:
  have hcell_dist : ∀ (c : T.Cell) (i j : Fin 3),
      ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ =
        ‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖ := by
    intro c i j
    have h1 := dist_pullingCellChart_eq_norm_of_model_mem_facet P (le_refl 3) c
      (modelToFacet_mem_facet_of_mem_carrier P (le_refl 3) c ((T.simplex c).vertex_mem_carrier i))
      (modelToFacet_mem_facet_of_mem_carrier P (le_refl 3) c ((T.simplex c).vertex_mem_carrier j))
    have hvi : (T.chart c ((T.simplex c).vertex i)).val = (T.cellVertex c i).1 :=
      congrArg BoundaryPoint.val (T.chart_vertex c i)
    have hvj : (T.chart c ((T.simplex c).vertex j)).val = (T.cellVertex c j).1 :=
      congrArg BoundaryPoint.val (T.chart_vertex c j)
    have hfac := facet_segment_boundaryDist_eq_norm P (by decide : 2 ≤ 3) (T.cellFacet c)
      (T.closedCell_subset_facetSet c
        ⟨(T.simplex c).vertex i, (T.simplex c).vertex_mem_carrier i, rfl⟩)
      (T.closedCell_subset_facetSet c
        ⟨(T.simplex c).vertex j, (T.simplex c).vertex_mem_carrier j, rfl⟩)
    calc ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖
        = dist (T.chart c ((T.simplex c).vertex i)) (T.chart c ((T.simplex c).vertex j)) :=
          h1.symm
      _ = ‖(T.chart c ((T.simplex c).vertex i)).val -
            (T.chart c ((T.simplex c).vertex j)).val‖ := hfac
      _ = ‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖ := by rw [hvi, hvj]
  have hcell_nonobt : ∀ (c : T.Cell) (i j k : Fin 3), i ≠ k → j ≠ k → i ≠ j →
      0 ≤ ⟪(T.simplex c).vertex i - (T.simplex c).vertex k,
          (T.simplex c).vertex j - (T.simplex c).vertex k⟫ := by
    intro c i j k hik hjk hij
    have hpol1 : 2 * ⟪(T.simplex c).vertex i - (T.simplex c).vertex k,
        (T.simplex c).vertex j - (T.simplex c).vertex k⟫ =
        ‖(T.simplex c).vertex i - (T.simplex c).vertex k‖ ^ 2 +
          ‖(T.simplex c).vertex j - (T.simplex c).vertex k‖ ^ 2 -
          ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ ^ 2 := by
      have h := norm_sub_sq_real ((T.simplex c).vertex i - (T.simplex c).vertex k)
        ((T.simplex c).vertex j - (T.simplex c).vertex k)
      rw [sub_sub_sub_cancel_right] at h
      linarith
    have hpol2 : 2 * ⟪(T.cellVertex c i).1 - (T.cellVertex c k).1,
        (T.cellVertex c j).1 - (T.cellVertex c k).1⟫ =
        ‖(T.cellVertex c i).1 - (T.cellVertex c k).1‖ ^ 2 +
          ‖(T.cellVertex c j).1 - (T.cellVertex c k).1‖ ^ 2 -
          ‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖ ^ 2 := by
      have h := norm_sub_sq_real ((T.cellVertex c i).1 - (T.cellVertex c k).1)
        ((T.cellVertex c j).1 - (T.cellVertex c k).1)
      rw [sub_sub_sub_cancel_right] at h
      linarith
    have hge := hnonobt (T.cellFacet c) (T.cellVertex_mem_facet c i) (T.cellVertex_mem_facet c j)
      (T.cellVertex_mem_facet c k)
      (fun h ↦ hik (T.cellVertex_injective c h))
      (fun h ↦ hjk (T.cellVertex_injective c h))
      (fun h ↦ hij (T.cellVertex_injective c h))
    rw [hcell_dist c i k, hcell_dist c j k, hcell_dist c i j] at hpol1
    linarith
  -- For every fixed `u : P.Vertex`, extend `f_u(w) := euclideanSkeletonPathDist P u w` via `T`
  -- and apply `T.lipschitzWith_deltaComplexExt`:
  have hpair_le : ∀ u v : P.Vertex,
      euclideanSkeletonPathDist P u v ≤
        Real.sqrt 2 * dist (vertexBoundaryPoint P (by decide) u)
          (vertexBoundaryPoint P (by decide) v) := by
    intro u v
    let f : P.Vertex → ℝ := fun w ↦ euclideanSkeletonPathDist P u w
    have hgrad_le : T.maxExtGradNorm f ≤ Real.sqrt 2 := by
      unfold IntrinsicDeltaComplex.maxExtGradNorm
      refine Finset.sup'_le _ _ fun c _ ↦ ?_
      refine triangle_grad_norm_le_sqrt_two_of_nonobtuse (T.simplex c) (hcell_nonobt c) fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [hcell_dist c i j]
        have hadj := hcell_adj c i j hij
        have hstep : euclideanSkeletonPathDist P (T.cellVertex c i) (T.cellVertex c j) ≤
            ‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖ := by
          have hw := euclideanSkeletonPathDist_le_walk P (SimpleGraph.Walk.cons hadj .nil)
          simpa [euclideanWalkLen] using hw
        have htri : |f (T.cellVertex c i) - f (T.cellVertex c j)| ≤
            euclideanSkeletonPathDist P (T.cellVertex c i) (T.cellVertex c j) := by
          have h := abs_dist_sub_le (x := EuclideanSkeletonVertex.ofVertex (T.cellVertex c i))
            (y := EuclideanSkeletonVertex.ofVertex (T.cellVertex c j))
            (z := EuclideanSkeletonVertex.ofVertex u)
          rw [dist_comm (EuclideanSkeletonVertex.ofVertex (T.cellVertex c i))
              (EuclideanSkeletonVertex.ofVertex u),
            dist_comm (EuclideanSkeletonVertex.ofVertex (T.cellVertex c j))
              (EuclideanSkeletonVertex.ofVertex u)] at h
          exact h
        exact htri.trans hstep
    have hlip := T.lipschitzWith_deltaComplexExt f
    have hdist_f := hlip.dist_le_mul (vertexBoundaryPoint P (by decide) v)
      (vertexBoundaryPoint P (by decide) u)
    rw [T.deltaComplexExt_vertex f v, T.deltaComplexExt_vertex f u, Real.dist_eq,
      show f u = 0 from dist_self (EuclideanSkeletonVertex.ofVertex u), sub_zero,
      abs_of_nonneg (euclideanSkeletonPathDist_nonneg P u v),
      Real.coe_toNNReal _ (T.maxExtGradNorm_nonneg f), dist_comm] at hdist_f
    exact hdist_f.trans (mul_le_mul_of_nonneg_right hgrad_le dist_nonneg)
  -- Take the finite supremum over distinct vertex pairs in `boundaryStretchFactor P`:
  rw [boundaryStretchFactor, dite_eq_left (by decide : 2 ≤ 3)]
  let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  by_cases hne : pairs.Nonempty
  · rw [dite_eq_left hne]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hd_pos : 0 < dist (vertexBoundaryPoint P (by decide) p.1)
        (vertexBoundaryPoint P (by decide) p.2) :=
      dist_pos.mpr fun h ↦ hne_p (vertexBoundaryPoint_injective P (by decide) h)
    exact (div_le_iff₀ hd_pos).mpr (hpair_le p.1 p.2)
  · rw [dite_eq_right hne]
    exact Real.le_sqrt_of_sq_le (by norm_num)

/-- **Unconditional Stretch Bound on Every Dyadic Geodesic Icosahedron `I_k`**:
$\varsigma_{\partial I_k}(I_k) \le \sqrt{2} \le 3 / 2 \le 2$ for every `k : ℕ`. -/
theorem geodesicIcosahedron_boundaryStretchFactor_le (k : ℕ) :
    boundaryStretchFactor (geodesicIcosahedron k) ≤ Real.sqrt 2 ∧
    boundaryStretchFactor (geodesicIcosahedron k) ≤ 3 / 2 ∧
    boundaryStretchFactor (geodesicIcosahedron k) ≤ 2 := by
  obtain ⟨_, _, _, _, hSimp, _, _, _, _, hac⟩ := lem_geodesic_icosahedron_acuteness k
  have hle : boundaryStretchFactor (geodesicIcosahedron k) ≤ Real.sqrt 2 :=
    boundaryStretchFactor_le_sqrt_two_of_simplicial_nonobtuse (geodesicIcosahedron k) hSimp
      fun F u v w hu hv hw huw hvw huv ↦ by
        have hcos := (hac F hu hv hw huw hvw huv).1
        have hpos : 0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) := by linarith
        rw [InnerProductGeometry.cos_angle] at hpos
        have hden : 0 < ‖u.1 - w.1‖ * ‖v.1 - w.1‖ :=
          mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huw (Subtype.ext h))))
            (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw (Subtype.ext h))))
        exact ((div_pos_iff_of_pos_right hden).mp hpos).le
  have h32 : boundaryStretchFactor (geodesicIcosahedron k) ≤ 3 / 2 :=
    hle.trans sqrt_two_le_three_halves
  exact ⟨hle, h32, h32.trans (by norm_num)⟩

/-- **Unconditional Stretch Bound on Every Dyadic Geodesic Octahedron `O_k`**:
$\varsigma_{\partial O_k}(O_k) \le \sqrt{2} \le 3 / 2 \le 2$ for every `k : ℕ`. -/
theorem geodesicOctahedron_boundaryStretchFactor_le (k : ℕ) :
    boundaryStretchFactor (geodesicOctahedron k) ≤ Real.sqrt 2 ∧
    boundaryStretchFactor (geodesicOctahedron k) ≤ 3 / 2 ∧
    boundaryStretchFactor (geodesicOctahedron k) ≤ 2 := by
  obtain ⟨_, hSimp, _, _, _, _, _, _, hac, _, _, _⟩ :=
    (lem_geodesic_octahedron_acuteness k).choose_spec
  have hle : boundaryStretchFactor (geodesicOctahedron k) ≤ Real.sqrt 2 :=
    boundaryStretchFactor_le_sqrt_two_of_simplicial_nonobtuse (geodesicOctahedron k) hSimp
      fun F u v w hu hv hw huw hvw huv ↦ by
        have hpos := (hac F hu hv hw huw hvw huv).1
        rw [InnerProductGeometry.cos_angle] at hpos
        have hden : 0 < ‖u.1 - w.1‖ * ‖v.1 - w.1‖ :=
          mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huw (Subtype.ext h))))
            (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw (Subtype.ext h))))
        exact ((div_pos_iff_of_pos_right hden).mp hpos).le
  have h32 : boundaryStretchFactor (geodesicOctahedron k) ≤ 3 / 2 :=
    hle.trans sqrt_two_le_three_halves
  exact ⟨hle, h32, h32.trans (by norm_num)⟩

/-- **Audit §4.8(b) — Unconditional Positive-Graph Rough-`CD` Non-Vacuity on `geodesicIcosahedron k`
(`k ≥ 3`, including `I_3` and `I_4`)**: zero external stretch hypothesis! Delivers unconditional
`boundaryStretchFactor P_k ≤ √2`, positive rough curvature `K_G^S > 0`, weak and strong
multiplicative rough `CD` (`RoughLambdaCDGen` & `RoughLambdaCDsGen`) on the combinatorial graph,
strict combinatorial Bonnet–Myers diameter bounds, and non-vacuity `Λ_G^S · h_{G, 0}^S < Δ(I_k)`. -/
theorem geodesicIcosahedron_pos_graph_nonvacuity_uncond (k : ℕ) (hk : 3 ≤ k) :
    let P_k := geodesicIcosahedron k
    let c_k := icoInballRadius k
    let h0 : (0 : Euc 3) ∈ interior P_k.carrier := (geodesicIcosahedron_structure k).2.1
    let M_comb := sphericalCombSkeletonVertexMMS P_k (by decide) h0 one_pos
    let Λ_GS := posGraphLambdaScale P_k c_k 1
    let K_GS := posGraphCurvature P_k 3 c_k
    let h_G0S := posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos
    let h_GsS := posGraphStrongScale P_k (by decide) h0 c_k 1 one_pos
    boundaryStretchFactor P_k ≤ Real.sqrt 2 ∧
    0 < K_GS ∧
    RoughLambdaCDGen M_comb Λ_GS h_G0S K_GS ((3 : ℝ) - 1) ∧
    RoughLambdaCDsGen M_comb Λ_GS h_GsS K_GS ((3 : ℝ) - 1) ∧
    ((P_k.combDiam : ℝ) < Λ_GS * (Real.pi * Real.sqrt (((3 : ℝ) - 2) / K_GS) + h_G0S) ∧
      (P_k.combDiam : ℝ) < Λ_GS * (Real.pi * c_k / maxEdgeLength P_k + h_G0S)) ∧
    Λ_GS * h_G0S < (P_k.combDiam : ℝ) := by
  dsimp only
  set P_k := geodesicIcosahedron k
  set c_k := icoInballRadius k
  set h0 : (0 : Euc 3) ∈ interior P_k.carrier := (geodesicIcosahedron_structure k).2.1
  have hst := geodesicIcosahedron_boundaryStretchFactor_le k
  obtain ⟨hc_pos, hc_le1, hin_sub, hsub1, _, hnv, _⟩ :=
    geodesicIcosahedron_pos_graph_nonvacuity k
  obtain ⟨⟨_, hK_pos⟩, _, _, ⟨hWeak, hStrong⟩, hBM, _⟩ :=
    (cor_graph_multiplicative_rough_cd_v7 P_k (by decide)).2.2
      h0 hc_pos hc_le1 hin_sub hsub1 one_pos
  exact ⟨hst.1, hK_pos, hWeak, hStrong, hBM, hnv hk hst.2.2⟩

/-- **Audit §4.8(b) — Unconditional Positive-Graph Rough-`CD` Non-Vacuity on `geodesicOctahedron 3`
(`O_3`) and `geodesicOctahedron 4` (`O_4`)**: zero external stretch hypothesis! Delivers
unconditional `boundaryStretchFactor ≤ √2`, positive rough curvature `K_G^S > 0`, weak and strong
multiplicative rough `CD` (`RoughLambdaCDGen` & `RoughLambdaCDsGen`), strict combinatorial
Bonnet–Myers bounds, and non-vacuity `Λ_G^S · h_{G, 0}^S < Δ(O_k)` for `k ∈ {3, 4}`. -/
theorem geodesicOctahedron_pos_graph_nonvacuity_uncond :
    (let P₃ := geodesicOctahedron 3
     let c₃ := octInballRadius 3
     let h0₃ := geodesicOctahedron_zero_mem_interior 3
     let M₃ := sphericalCombSkeletonVertexMMS P₃ (by decide) h0₃ one_pos
     let Λ₃ := posGraphLambdaScale P₃ c₃ 1
     let K₃ := posGraphCurvature P₃ 3 c₃
     let h0S₃ := posGraphWeakScale P₃ (by decide) h0₃ c₃ 1 one_pos
     let hsS₃ := posGraphStrongScale P₃ (by decide) h0₃ c₃ 1 one_pos
     boundaryStretchFactor P₃ ≤ Real.sqrt 2 ∧
     0 < K₃ ∧
     RoughLambdaCDGen M₃ Λ₃ h0S₃ K₃ ((3 : ℝ) - 1) ∧
     RoughLambdaCDsGen M₃ Λ₃ hsS₃ K₃ ((3 : ℝ) - 1) ∧
     ((P₃.combDiam : ℝ) < Λ₃ * (Real.pi * Real.sqrt (((3 : ℝ) - 2) / K₃) + h0S₃) ∧
       (P₃.combDiam : ℝ) < Λ₃ * (Real.pi * c₃ / maxEdgeLength P₃ + h0S₃)) ∧
     Λ₃ * h0S₃ < (P₃.combDiam : ℝ)) ∧
    (let P₄ := geodesicOctahedron 4
     let c₄ := octInballRadius 4
     let h0₄ := geodesicOctahedron_zero_mem_interior 4
     let M₄ := sphericalCombSkeletonVertexMMS P₄ (by decide) h0₄ one_pos
     let Λ₄ := posGraphLambdaScale P₄ c₄ 1
     let K₄ := posGraphCurvature P₄ 3 c₄
     let h0S₄ := posGraphWeakScale P₄ (by decide) h0₄ c₄ 1 one_pos
     let hsS₄ := posGraphStrongScale P₄ (by decide) h0₄ c₄ 1 one_pos
     boundaryStretchFactor P₄ ≤ Real.sqrt 2 ∧
     0 < K₄ ∧
     RoughLambdaCDGen M₄ Λ₄ h0S₄ K₄ ((3 : ℝ) - 1) ∧
     RoughLambdaCDsGen M₄ Λ₄ hsS₄ K₄ ((3 : ℝ) - 1) ∧
     ((P₄.combDiam : ℝ) < Λ₄ * (Real.pi * Real.sqrt (((3 : ℝ) - 2) / K₄) + h0S₄) ∧
       (P₄.combDiam : ℝ) < Λ₄ * (Real.pi * c₄ / maxEdgeLength P₄ + h0S₄)) ∧
     Λ₄ * h0S₄ < (P₄.combDiam : ℝ)) := by
  dsimp only
  have hst3 := geodesicOctahedron_boundaryStretchFactor_le 3
  have hst4 := geodesicOctahedron_boundaryStretchFactor_le 4
  obtain ⟨hc3_pos, hc3_le1, hin3, hout3, _, hnv3, _⟩ :=
    geodesicOctahedron_pos_graph_nonvacuity 3
  obtain ⟨hc4_pos, hc4_le1, hin4, hout4, _, _, hnv4⟩ :=
    geodesicOctahedron_pos_graph_nonvacuity 4
  obtain ⟨⟨_, hK3⟩, _, _, ⟨hW3, hS3⟩, hBM3, _⟩ :=
    (cor_graph_multiplicative_rough_cd_v7 (geodesicOctahedron 3) (by decide)).2.2
      (geodesicOctahedron_zero_mem_interior 3) hc3_pos hc3_le1 hin3 hout3 one_pos
  obtain ⟨⟨_, hK4⟩, _, _, ⟨hW4, hS4⟩, hBM4, _⟩ :=
    (cor_graph_multiplicative_rough_cd_v7 (geodesicOctahedron 4) (by decide)).2.2
      (geodesicOctahedron_zero_mem_interior 4) hc4_pos hc4_le1 hin4 hout4 one_pos
  exact ⟨⟨hst3.1, hK3, hW3, hS3, hBM3, (hnv3 rfl).2 hst3.2.1⟩,
    ⟨hst4.1, hK4, hW4, hS4, hBM4, (hnv4 rfl).2 hst4.2.2⟩⟩

end UnconditionalBoundaryStretch

/-! ### 4. DCG Remark 20: Asymptotic Octahedral Corner-Angle Degeneration (`O_k`) -/

section OctahedronDegeneration

/-- Exact pole-corner angle cosine of `geodesicOctahedron k`:
$\cos\theta_{\mathrm{corner}}(O_k) = \sin^2(\pi / 2^{k + 2})$. -/
def octCornerCosAngle (k : ℕ) : ℝ :=
  (Real.sin (Real.pi / (2 : ℝ) ^ (k + 2))) ^ 2

/-- Minimum interior-angle cosine over all triangular facets and corners of
`geodesicOctahedron k`. -/
def octMinCosAngle (k : ℕ) : ℝ :=
  let P := geodesicOctahedron k
  let corners : Finset (P.Facet × P.Vertex × P.Vertex × P.Vertex) :=
    Finset.univ.filter fun c ↦
      c.2.1 ∈ c.1.vertices ∧ c.2.2.1 ∈ c.1.vertices ∧ c.2.2.2 ∈ c.1.vertices ∧
      c.2.1 ≠ c.2.2.2 ∧ c.2.2.1 ≠ c.2.2.2 ∧ c.2.1 ≠ c.2.2.1
  if hne : corners.Nonempty then
    corners.inf' hne fun c ↦
      Real.cos (InnerProductGeometry.angle (c.2.1.1 - c.2.2.2.1) (c.2.2.1.1 - c.2.2.2.1))
  else 0

/-- Exact inductive coordinates of the three pole-corner vertices `(0,0)`, `(1,0)`, `(0,1)` of
`octGridPos k`. -/
theorem octGridPos_pole_corner (k : ℕ) :
    octGridPos k 0 0 = WithLp.toLp 2 ![0, 0, 1] ∧
    octGridPos k 1 0 = WithLp.toLp 2 ![Real.sin (Real.pi / (2 : ℝ) ^ (k + 1)), 0,
      Real.cos (Real.pi / (2 : ℝ) ^ (k + 1))] ∧
    octGridPos k 0 1 = WithLp.toLp 2 ![0, Real.sin (Real.pi / (2 : ℝ) ^ (k + 1)),
      Real.cos (Real.pi / (2 : ℝ) ^ (k + 1))] := by
  induction k with
  | zero =>
    have hpi2 : Real.pi / (2 : ℝ) ^ (0 + 1) = Real.pi / 2 := by norm_num
    rw [hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two]
    refine ⟨?_, ?_, ?_⟩ <;> (ext r; fin_cases r <;> simp [octGridPos])
  | succ k ih =>
    obtain ⟨h00, h10, h01⟩ := ih
    have hpow : Real.pi / (2 : ℝ) ^ (k + 1) = 2 * (Real.pi / (2 : ℝ) ^ (k + 2)) := by
      rw [pow_succ]; ring
    set φ := Real.pi / (2 : ℝ) ^ (k + 2)
    have hφ_pos : 0 < φ := div_pos Real.pi_pos (by positivity)
    have hφ_lt : φ < Real.pi / 2 := by
      dsimp [φ]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have h4 : (2 : ℝ) < (2 : ℝ) ^ (k + 2) := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          have h1 : 4 ≤ 2 ^ (k + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast h1
        linarith
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    have hcos2 : 1 + Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 := by
      rw [Real.cos_two_mul]; ring
    have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have h00' : octGridPos (k + 1) 0 0 = WithLp.toLp 2 ![0, 0, 1] := by
      have : octGridPos (k + 1) 0 0 = octGridPos k 0 0 := by
        simp [octGridPos]
      rw [this, h00]
    have h10' : octGridPos (k + 1) 1 0 =
        WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] := by
      have hstep : octGridPos (k + 1) 1 0 =
          SphericalTriMesh.unitMidpoint (octGridPos k 1 0) (octGridPos k 0 0) := by
        simp [octGridPos]
      rw [hstep, h10, h00, hpow]
      dsimp only [SphericalTriMesh.unitMidpoint]
      set s : Euc 3 := WithLp.toLp 2 ![Real.sin (2 * φ), 0, Real.cos (2 * φ)] +
        WithLp.toLp 2 ![0, 0, 1]
      have hs_eq : s = (2 * Real.cos φ) • WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] := by
        ext r; fin_cases r
        · simp [s, Real.sin_two_mul]; ring
        · simp [s]
        · simp [s, Real.cos_two_mul]; ring
      have hnorm_u : ‖WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ]‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, hsc]
      have hnorm_s : ‖s‖ = 2 * Real.cos φ := by
        rw [hs_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_u, mul_one]
      change ‖s‖⁻¹ • s = _
      rw [hnorm_s, hs_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have h01' : octGridPos (k + 1) 0 1 =
        WithLp.toLp 2 ![0, Real.sin φ, Real.cos φ] := by
      have hstep : octGridPos (k + 1) 0 1 =
          SphericalTriMesh.unitMidpoint (octGridPos k 0 1) (octGridPos k 0 0) := by
        simp [octGridPos]
      rw [hstep, h01, h00, hpow]
      dsimp only [SphericalTriMesh.unitMidpoint]
      set s : Euc 3 := WithLp.toLp 2 ![0, Real.sin (2 * φ), Real.cos (2 * φ)] +
        WithLp.toLp 2 ![0, 0, 1]
      have hs_eq : s = (2 * Real.cos φ) • WithLp.toLp 2 ![0, Real.sin φ, Real.cos φ] := by
        ext r; fin_cases r
        · simp [s]
        · simp [s, Real.sin_two_mul]; ring
        · simp [s, Real.cos_two_mul]; ring
      have hnorm_u : ‖WithLp.toLp 2 ![(0 : ℝ), Real.sin φ, Real.cos φ]‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, hsc]
      have hnorm_s : ‖s‖ = 2 * Real.cos φ := by
        rw [hs_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_u, mul_one]
      change ‖s‖⁻¹ • s = _
      rw [hnorm_s, hs_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    exact ⟨h00', h10', h01'⟩

-- tier: T1
private lemma sin_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦ sub_nonneg.mpr (Real.sin_le ht)
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun s ↦ Real.cos s - 1 + s ^ 2 / 2) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt (fun u ↦ Real.cos u - 1 + u ^ 2 / 2) (s - Real.sin s) s := by
        have h := ((Real.hasDerivAt_cos s).sub_const 1).add
          ((hasDerivAt_pow 2 s).div_const 2)
        convert h using 1; ring
      rw [hd.deriv]; exact h1 s (interior_subset hs)
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simpa using this
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    intro t ht
    have hmono : MonotoneOn (fun s ↦ Real.sin s - (s - s ^ 3 / 6)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt (fun u ↦ Real.sin u - (u - u ^ 3 / 6))
          (Real.cos s - 1 + s ^ 2 / 2) s := by
        have h := (Real.hasDerivAt_sin s).sub
          ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))
        convert h using 1; ring
      rw [hd.deriv]; exact h2 s (interior_subset hs)
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simpa using this
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    intro t ht
    have hmono : MonotoneOn (fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt (fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
          (Real.sin s - (s - s ^ 3 / 6)) s := by
        have h := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        convert h using 1; ring
      rw [hd.deriv]; exact h3 s (interior_subset hs)
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simpa using this
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    intro t ht
    have hmono : MonotoneOn (fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt (fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
          (1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) s := by
        have h := (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        convert h using 1; ring
      rw [hd.deriv]; exact h4 s (interior_subset hs)
    have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simpa using this
  exact ⟨sub_nonneg.mp (h3 x hx), sub_nonneg.mp (h5 x hx)⟩

-- tier: T1
private lemma oct_deg_bracket_of_taylor {k : ℕ} {a b : ℝ}
    (ha0 : 1 ≤ a) (hab : a < b) (hb90 : b < 90)
    (hlo : let x_lo := (3.1415 : ℝ) / (2 : ℝ) ^ (k + 2)
      let y_hi := (90 - b) * (3.1416 : ℝ) / 180
      y_hi - y_hi ^ 3 / 6 + y_hi ^ 5 / 120 < (x_lo - x_lo ^ 3 / 6) ^ 2)
    (hhi : let x_hi := (3.1416 : ℝ) / (2 : ℝ) ^ (k + 2)
      let y_lo := (90 - a) * (3.1415 : ℝ) / 180
      (x_hi - x_hi ^ 3 / 6 + x_hi ^ 5 / 120) ^ 2 < y_lo - y_lo ^ 3 / 6) :
    a < Real.arccos (octCornerCosAngle k) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle k) * (180 / Real.pi) < b := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  set x := Real.pi / (2 : ℝ) ^ (k + 2)
  set x_lo := (3.1415 : ℝ) / (2 : ℝ) ^ (k + 2)
  set x_hi := (3.1416 : ℝ) / (2 : ℝ) ^ (k + 2)
  have hx_lo_lt : x_lo < x := div_lt_div_of_pos_right hpi_lo h2k_pos
  have hx_lt_hi : x < x_hi := div_lt_div_of_pos_right hpi_hi h2k_pos
  have hx_lo_nn : 0 ≤ x_lo := by positivity
  have hx_hi_le : x_hi ≤ Real.pi / 2 := by
    have : x_hi ≤ 3.1416 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2k_ge4
    linarith
  have hx_lo_poly_nn : 0 ≤ x_lo - x_lo ^ 3 / 6 := by
    have hle1 : x_lo ≤ 1 := by
      calc x_lo ≤ 3.1415 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2k_ge4
        _ ≤ 1 := by norm_num
    nlinarith [sq_nonneg x_lo]
  have hsin_lo : x_lo - x_lo ^ 3 / 6 < Real.sin x := by
    have h1 := (sin_taylor_bounds hx_lo_nn).1
    have h2 : Real.sin x_lo < Real.sin x :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (hx_lt_hi.le.trans hx_hi_le) hx_lo_lt
    linarith
  have hsin_hi : Real.sin x < x_hi - x_hi ^ 3 / 6 + x_hi ^ 5 / 120 := by
    have h1 := (sin_taylor_bounds (by positivity : 0 ≤ x_hi)).2
    have h2 : Real.sin x < Real.sin x_hi :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx_hi_le hx_lt_hi
    linarith
  have hc_lo : (x_lo - x_lo ^ 3 / 6) ^ 2 < octCornerCosAngle k := by
    unfold octCornerCosAngle
    exact pow_lt_pow_left₀ hsin_lo hx_lo_poly_nn two_ne_zero
  have hc_hi : octCornerCosAngle k < (x_hi - x_hi ^ 3 / 6 + x_hi ^ 5 / 120) ^ 2 := by
    unfold octCornerCosAngle
    exact pow_lt_pow_left₀ hsin_hi (hx_lo_poly_nn.trans hsin_lo.le) two_ne_zero
  have hc_ge_neg1 : -1 ≤ octCornerCosAngle k := by
    unfold octCornerCosAngle; linarith [sq_nonneg (Real.sin x)]
  have hc_le_one : octCornerCosAngle k ≤ 1 := by
    unfold octCornerCosAngle
    exact pow_le_one₀ (hx_lo_poly_nn.trans hsin_lo.le) (Real.sin_le_one x)
  -- Rewrite `Real.arccos c * (180 / π) = 90 - (180 / π) * Real.arcsin c`:
  have hdeg_eq : Real.arccos (octCornerCosAngle k) * (180 / Real.pi) =
      90 - Real.arcsin (octCornerCosAngle k) * (180 / Real.pi) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, sub_mul]
    have : Real.pi / 2 * (180 / Real.pi) = 90 := by field_simp [Real.pi_pos.ne']; ring
    rw [this]
  rw [hdeg_eq]
  have h180_pos : 0 < 180 / Real.pi := by positivity
  -- Lower bound `a < 90 - arcsin c * (180 / π)` ↔ `arcsin c < (90 - a) * π / 180`:
  have harc_lt : Real.arcsin (octCornerCosAngle k) < (90 - a) * Real.pi / 180 := by
    set ya := (90 - a) * Real.pi / 180
    set y_lo := (90 - a) * (3.1415 : ℝ) / 180
    have hy_lo_nn : 0 ≤ y_lo := by dsimp [y_lo]; linarith
    have hy_lo_lt : y_lo < ya :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpi_lo (by linarith)) (by norm_num)
    have hya_le : ya ≤ Real.pi / 2 := by dsimp [ya]; nlinarith [Real.pi_pos]
    have hsin_ya : octCornerCosAngle k < Real.sin ya := by
      have h1 := (sin_taylor_bounds hy_lo_nn).1
      have h2 : Real.sin y_lo < Real.sin ya :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hya_le hy_lo_lt
      linarith
    by_contra hnot
    push Not at hnot
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) hnot
    rw [Real.sin_arcsin hc_ge_neg1 hc_le_one] at hle
    linarith
  -- Upper bound `90 - arcsin c * (180 / π) < b` ↔ `(90 - b) * π / 180 < arcsin c`:
  have harc_gt : (90 - b) * Real.pi / 180 < Real.arcsin (octCornerCosAngle k) := by
    set yb := (90 - b) * Real.pi / 180
    set y_hi := (90 - b) * (3.1416 : ℝ) / 180
    have hy_hi_nn : 0 ≤ y_hi := by dsimp [y_hi]; linarith
    have hy_lt_hi : yb < y_hi :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpi_hi (by linarith)) (by norm_num)
    have hy_hi_le : y_hi ≤ Real.pi / 2 := by
      dsimp [y_hi]; nlinarith
    have hyb_nn : 0 ≤ yb := by dsimp [yb]; positivity
    have hsin_yb : Real.sin yb < octCornerCosAngle k := by
      have h1 := (sin_taylor_bounds hy_hi_nn).2
      have h2 : Real.sin yb < Real.sin y_hi :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hyb_nn]) hy_hi_le hy_lt_hi
      linarith
    by_contra hnot
    push Not at hnot
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _)
      (hy_lt_hi.le.trans hy_hi_le) hnot
    rw [Real.sin_arcsin hc_ge_neg1 hc_le_one] at hle
    linarith
  constructor
  · have hm := mul_lt_mul_of_pos_right harc_lt h180_pos
    have hr : (90 - a) * Real.pi / 180 * (180 / Real.pi) = 90 - a := by
      field_simp [Real.pi_pos.ne']
    linarith
  · have hm := mul_lt_mul_of_pos_right harc_gt h180_pos
    have hr : (90 - b) * Real.pi / 180 * (180 / Real.pi) = 90 - b := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- **DCG Remark 20 (`rem:octahedron-subdivision-degeneration`, L1538–1542)**:
every finite dyadic geodesic octahedron `O_k` has strictly acute facets (`0 < octMinCosAngle k`),
yet its north-pole corner angle realizes exact cosine `octCornerCosAngle k = sin²(π / 2^{k + 2})`,
driving `octMinCosAngle k → 0` with no uniform positive lower bound, and matching the monotone
angle sequence `81.58°, 87.82°, 89.45°, 89.86°, 89.97°` for `k = 1..5`. -/
theorem rem_octahedron_subdivision_degeneration :
    (∀ k : ℕ, 0 < octMinCosAngle k ∧ octMinCosAngle k ≤ octCornerCosAngle k) ∧
    (∀ k : ℕ, ∃ (F : (geodesicOctahedron k).Facet) (u v w : (geodesicOctahedron k).Vertex),
      u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
      u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
      Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) = octCornerCosAngle k) ∧
    StrictAnti octCornerCosAngle ∧
    StrictMono (fun k ↦ Real.arccos (octCornerCosAngle k)) ∧
    Tendsto octCornerCosAngle atTop (𝓝 0) ∧
    Tendsto octMinCosAngle atTop (𝓝 0) ∧
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ octMinCosAngle k) ∧
    (81.575 < Real.arccos (octCornerCosAngle 1) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle 1) * (180 / Real.pi) < 81.585) ∧
    (87.815 < Real.arccos (octCornerCosAngle 2) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle 2) * (180 / Real.pi) < 87.825) ∧
    (89.445 < Real.arccos (octCornerCosAngle 3) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle 3) * (180 / Real.pi) < 89.455) ∧
    (89.855 < Real.arccos (octCornerCosAngle 4) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle 4) * (180 / Real.pi) < 89.865) ∧
    (89.965 < Real.arccos (octCornerCosAngle 5) * (180 / Real.pi) ∧
      Real.arccos (octCornerCosAngle 5) * (180 / Real.pi) < 89.975) := by
  -- 1. Realize `octCornerCosAngle k` on the positive-octant pole facet `t0`:
  have hrealize : ∀ k : ℕ,
      ∃ (F : (geodesicOctahedron k).Facet) (u v w : (geodesicOctahedron k).Vertex),
        u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
        u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
        Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) = octCornerCosAngle k := by
    intro k
    let D := (octClosedTriData k).toSupportTriData3
    obtain ⟨_, _, _, _, eV, eF, heV_val, heF_verts, _⟩ := D.facets_and_skeleton
    change ∀ q, (eV q).1 = geodesicOctPos k q at heV_val
    change ∀ t, (eF t).vertices = Finset.univ.image (fun i ↦ eV (octOriTri k t i)) at heF_verts
    have hpow_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    let t0 : OctSubTri (2 ^ k) := ((true, true, true), (⟨0, hpow_pos⟩, ⟨0, hpow_pos⟩))
    have hpos_012 :
        geodesicOctPos k (octTriAll (2 ^ k) hpow_pos t0 2) = octGridPos k 0 0 ∧
        geodesicOctPos k (octTriAll (2 ^ k) hpow_pos t0 0) = octGridPos k 1 0 ∧
        geodesicOctPos k (octTriAll (2 ^ k) hpow_pos t0 1) = octGridPos k 0 1 := by
      have hrefl_id : ∀ p : Euc 3, octReflect (true, true, true) p = p := fun p ↦ by
        ext r; fin_cases r <;> simp [octReflect, octSgnR]
      have hmk_xyz : ∀ (x y z : ℤ) (h : |x| + |y| + |z| = (2 ^ k : ℤ)),
          octX (mkOctVert (2 ^ k) x y z h) = x ∧
          octY (mkOctVert (2 ^ k) x y z h) = y ∧
          octZ (mkOctVert (2 ^ k) x y z h) = z := fun x y z h ↦ by
        have := neg_abs_le x; have := neg_abs_le y; have := neg_abs_le z
        have := abs_nonneg x; have := abs_nonneg y; have := abs_nonneg z
        refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octX, octY, octZ, mkOctVert, octCoord]; omega)
      have htri_val : ∀ (i : Fin 3) (a b : ℕ),
          (octUnsigned (2 ^ k) t0 i).1 = a → (octUnsigned (2 ^ k) t0 i).2.1 = b →
          geodesicOctPos k (octTriAll (2 ^ k) hpow_pos t0 i) = octGridPos k a b := by
        intro i a b ha hb
        have hxyz :
            octX (octTriAll (2 ^ k) hpow_pos t0 i) =
              (if t0.1.1 then ((octUnsigned (2 ^ k) t0 i).1 : ℤ)
                else -((octUnsigned (2 ^ k) t0 i).1 : ℤ)) ∧
            octY (octTriAll (2 ^ k) hpow_pos t0 i) =
              (if t0.1.2.1 then ((octUnsigned (2 ^ k) t0 i).2.1 : ℤ)
                else -((octUnsigned (2 ^ k) t0 i).2.1 : ℤ)) ∧
            octZ (octTriAll (2 ^ k) hpow_pos t0 i) =
              (if t0.1.2.2 then ((octUnsigned (2 ^ k) t0 i).2.2 : ℤ)
                else -((octUnsigned (2 ^ k) t0 i).2.2 : ℤ)) := by
          dsimp only [octTriAll]
          exact hmk_xyz _ _ _ _
        dsimp only [t0] at hxyz
        simp only [↓reduceIte] at hxyz
        rw [geodesicOctPos, hxyz.1, hxyz.2.1, hxyz.2.2, ha, hb]
        simp only [Int.natCast_nonneg, decide_true, Int.natAbs_natCast, hrefl_id]
      have hu2 : (octUnsigned (2 ^ k) t0 2).1 = 0 ∧ (octUnsigned (2 ^ k) t0 2).2.1 = 0 := by
        simp [octUnsigned, t0, hpow_pos]
      have hu0 : (octUnsigned (2 ^ k) t0 0).1 = 1 ∧ (octUnsigned (2 ^ k) t0 0).2.1 = 0 := by
        simp [octUnsigned, t0, hpow_pos]
      have hu1 : (octUnsigned (2 ^ k) t0 1).1 = 0 ∧ (octUnsigned (2 ^ k) t0 1).2.1 = 1 := by
        simp [octUnsigned, t0, hpow_pos]
      exact ⟨htri_val 2 0 0 hu2.1 hu2.2, htri_val 0 1 0 hu0.1 hu0.2, htri_val 1 0 1 hu1.1 hu1.2⟩
    -- `octOriTri k t0` has the exact same vertex set as `octTriAll (2^k) hpow_pos t0`:
    have hori_mem : ∀ i : Fin 3,
        eV (octTriAll (2 ^ k) hpow_pos t0 i) ∈ (eF t0).vertices := by
      intro i
      rw [heF_verts, Finset.mem_image]
      unfold octOriTri
      split_ifs
      · exact ⟨i, Finset.mem_univ _, rfl⟩
      · refine ⟨Equiv.swap (0 : Fin 3) 1 i, Finset.mem_univ _, ?_⟩
        simp
    let F : (geodesicOctahedron k).Facet := eF t0
    let w : (geodesicOctahedron k).Vertex := eV (octTriAll (2 ^ k) hpow_pos t0 2)
    let u : (geodesicOctahedron k).Vertex := eV (octTriAll (2 ^ k) hpow_pos t0 0)
    let v : (geodesicOctahedron k).Vertex := eV (octTriAll (2 ^ k) hpow_pos t0 1)
    have huF : u ∈ F.vertices := hori_mem 0
    have hvF : v ∈ F.vertices := hori_mem 1
    have hwF : w ∈ F.vertices := hori_mem 2
    obtain ⟨hg00, hg10, hg01⟩ := octGridPos_pole_corner k
    have hw_val : w.1 = WithLp.toLp 2 ![0, 0, 1] := by
      rw [heV_val, hpos_012.1, hg00]
    set θ := Real.pi / (2 : ℝ) ^ (k + 1)
    have hu_val : u.1 = WithLp.toLp 2 ![Real.sin θ, 0, Real.cos θ] := by
      rw [heV_val, hpos_012.2.1, hg10]
    have hv_val : v.1 = WithLp.toLp 2 ![0, Real.sin θ, Real.cos θ] := by
      rw [heV_val, hpos_012.2.2, hg01]
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_le : θ ≤ Real.pi / 2 := by
      dsimp [θ]
      refine div_le_div_of_nonneg_left Real.pi_pos.le two_pos ?_
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_le.trans_lt (by linarith [Real.pi_pos]))
    have huw : u ≠ w := fun h ↦ by
      have h0 := congrArg (fun x : (geodesicOctahedron k).Vertex ↦ x.1 0) h
      rw [hu_val, hw_val] at h0; simp at h0; linarith
    have hvw : v ≠ w := fun h ↦ by
      have h1 := congrArg (fun x : (geodesicOctahedron k).Vertex ↦ x.1 1) h
      rw [hv_val, hw_val] at h1; simp at h1; linarith
    have huv : u ≠ v := fun h ↦ by
      have h0 := congrArg (fun x : (geodesicOctahedron k).Vertex ↦ x.1 0) h
      rw [hu_val, hv_val] at h0; simp at h0; linarith
    have hcos_lt1 : Real.cos θ < 1 := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hθ_pos
      simpa using hlt
    have hinner : ⟪u.1 - w.1, v.1 - w.1⟫ = (1 - Real.cos θ) ^ 2 := by
      rw [hu_val, hv_val, hw_val, PiLp.inner_apply, Fin.sum_univ_three]
      simp; ring
    have hnorm_u : ‖u.1 - w.1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [← real_inner_self_eq_norm_sq, hu_val, hw_val, PiLp.inner_apply, Fin.sum_univ_three]
      have hsc := Real.sin_sq_add_cos_sq θ
      simp; nlinarith
    have hnorm_v : ‖v.1 - w.1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [← real_inner_self_eq_norm_sq, hv_val, hw_val, PiLp.inner_apply, Fin.sum_univ_three]
      have hsc := Real.sin_sq_add_cos_sq θ
      simp; nlinarith
    have hprod_norm : ‖u.1 - w.1‖ * ‖v.1 - w.1‖ = 2 * (1 - Real.cos θ) := by
      have hnn : 0 ≤ 2 * (1 - Real.cos θ) := by linarith
      have hnu : ‖u.1 - w.1‖ = Real.sqrt (2 * (1 - Real.cos θ)) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_u]
      have hnv : ‖v.1 - w.1‖ = Real.sqrt (2 * (1 - Real.cos θ)) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_v]
      rw [hnu, hnv, Real.mul_self_sqrt hnn]
    have hhalf : (1 - Real.cos θ) / 2 = octCornerCosAngle k := by
      unfold octCornerCosAngle
      have hθ2 : θ = 2 * (Real.pi / (2 : ℝ) ^ (k + 2)) := by
        dsimp [θ]; rw [pow_succ]; ring
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 : ℝ) ^ (k + 2))
      rw [hθ2, Real.cos_two_mul]
      linarith
    refine ⟨F, u, v, w, huF, hvF, hwF, huw, hvw, huv, ?_⟩
    rw [InnerProductGeometry.cos_angle, hinner, hprod_norm,
      oct_corner_cos_formula_alg hcos_lt1, hhalf]
  -- 2. Positivity & upper bound on `octMinCosAngle k`:
  have hmin_bounds : ∀ k : ℕ, 0 < octMinCosAngle k ∧ octMinCosAngle k ≤ octCornerCosAngle k := by
    intro k
    obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hcos_eq⟩ := hrealize k
    obtain ⟨_, _, _, _, _, _, _, _, hac, _, _, _⟩ :=
      (lem_geodesic_octahedron_acuteness k).choose_spec
    unfold octMinCosAngle
    dsimp only
    have hmem : (F, u, v, w) ∈ Finset.univ.filter (fun c :
        (geodesicOctahedron k).Facet × (geodesicOctahedron k).Vertex ×
        (geodesicOctahedron k).Vertex × (geodesicOctahedron k).Vertex ↦
        c.2.1 ∈ c.1.vertices ∧ c.2.2.1 ∈ c.1.vertices ∧ c.2.2.2 ∈ c.1.vertices ∧
        c.2.1 ≠ c.2.2.2 ∧ c.2.2.1 ≠ c.2.2.2 ∧ c.2.1 ≠ c.2.2.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hw, huw, hvw, huv⟩
    have hne : (Finset.univ.filter (fun c :
        (geodesicOctahedron k).Facet × (geodesicOctahedron k).Vertex ×
        (geodesicOctahedron k).Vertex × (geodesicOctahedron k).Vertex ↦
        c.2.1 ∈ c.1.vertices ∧ c.2.2.1 ∈ c.1.vertices ∧ c.2.2.2 ∈ c.1.vertices ∧
        c.2.1 ≠ c.2.2.2 ∧ c.2.2.1 ≠ c.2.2.2 ∧ c.2.1 ≠ c.2.2.1)).Nonempty := ⟨_, hmem⟩
    rw [dite_eq_left hne]
    refine ⟨?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro c hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Finset.mem_filter.mp hc).2
      exact (hac c.1 h1 h2 h3 h4 h5 h6).1
    · exact (Finset.inf'_le _ hmem).trans_eq hcos_eq
  -- 3. Strict monotonicity of `octCornerCosAngle` and `arccos ∘ octCornerCosAngle`:
  have hanti : StrictAnti octCornerCosAngle := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    unfold octCornerCosAngle
    have hpos : (0 : ℝ) < Real.pi / (2 : ℝ) ^ (k + 3) := by positivity
    have hlt_arg : Real.pi / (2 : ℝ) ^ (k + 3) < Real.pi / (2 : ℝ) ^ (k + 2) := by
      refine div_lt_div_of_pos_left Real.pi_pos (by positivity) ?_
      have hpow : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
      linarith [pow_pos (two_pos : (0 : ℝ) < 2) (k + 2)]
    have hle_pi2 : Real.pi / (2 : ℝ) ^ (k + 2) ≤ Real.pi / 2 := by
      refine div_le_div_of_nonneg_left Real.pi_pos.le two_pos ?_
      have : 2 ≤ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hle_pi2 hlt_arg
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 : ℝ) ^ (k + 3)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpos.le
        (hlt_arg.le.trans (hle_pi2.trans (by linarith [Real.pi_pos])))
    exact pow_lt_pow_left₀ hsin_lt hsin_nn two_ne_zero
  have hmono_ang : StrictMono (fun k ↦ Real.arccos (octCornerCosAngle k)) := by
    intro a b hab
    have hlt := hanti hab
    have hb_ge : -1 ≤ octCornerCosAngle b := by
      unfold octCornerCosAngle; linarith [sq_nonneg (Real.sin (Real.pi / (2 : ℝ) ^ (b + 2)))]
    have ha_le : octCornerCosAngle a ≤ 1 := by
      unfold octCornerCosAngle
      exact pow_le_one₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 1)
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (by simp))) (Real.sin_le_one _)
    exact Real.arccos_lt_arccos hb_ge hlt ha_le
  -- 4. Limits `octCornerCosAngle → 0`, `octMinCosAngle → 0`, and no uniform positive lower bound:
  have hlim_corner : Tendsto octCornerCosAngle atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have harg : Tendsto (fun k : ℕ ↦ Real.pi / (2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
      have hrew : (fun k : ℕ ↦ Real.pi / (2 : ℝ) ^ (k + 2)) =
          fun k ↦ (Real.pi / 4) * (1 / 2 : ℝ) ^ k := by
        ext k; rw [pow_add, one_div_pow]; ring
      rw [hrew]
      simpa using hpow.const_mul (Real.pi / 4)
    have hsq : Tendsto (fun k : ℕ ↦ (Real.sin (Real.pi / (2 : ℝ) ^ (k + 2))) ^ 2) atTop
        (𝓝 ((Real.sin 0) ^ 2)) := ((Real.continuous_sin.pow 2).continuousAt.tendsto).comp harg
    have h0 : (Real.sin 0) ^ 2 = 0 := by simp
    rw [h0] at hsq
    exact hsq
  have hlim_min : Tendsto octMinCosAngle atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_corner
      (fun k ↦ (hmin_bounds k).1.le) (fun k ↦ (hmin_bounds k).2)
  have hno_unif : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ octMinCosAngle k := by
    rintro ⟨c, hc_pos, hc_le⟩
    have hge : c ≤ 0 := ge_of_tendsto hlim_min (Eventually.of_forall hc_le)
    linarith
  -- 5. Exact degree brackets for `k = 1..5`:
  refine ⟨hmin_bounds, hrealize, hanti, hmono_ang, hlim_corner, hlim_min, hno_unif,
    oct_deg_bracket_of_taylor (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    oct_deg_bracket_of_taylor (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    oct_deg_bracket_of_taylor (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    oct_deg_bracket_of_taylor (k := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    oct_deg_bracket_of_taylor (k := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end OctahedronDegeneration

/-! ### 5. DCG Theorem 21 & Exact All-$d$ Resolution of Open Problem 4 -/

section RegularDiametersDCG

/-- **DCG Theorem 21 (`thm:regular-intrinsic-diameters`, L1556–1582)** matching the manuscript
verbatim for every ambient dimension `3 ≤ d`:
1. $D_{\partial Q_d} = D_V(Q_d) = \sqrt{d + 2}$;
2. $D_V(\beta_d) = 2\sqrt{d/(d - 1)} \le D_{\partial \beta_d} \le 2\sqrt{2}$ and
   $D_{\partial \beta_3} = D_V(\beta_3) = \sqrt{6}$;
3. $\max\{1, (d + 1)/\sqrt{2 d (d - 1)}\} \le D_{\partial T_d} \le \sqrt{2 d / (d - 1)}$ and
   $D_{\partial T_3} = 2 / \sqrt{3}$. -/
theorem thm_regular_intrinsic_diameters_dcg (d : ℕ) (hd : 3 ≤ d) :
    -- (1) Hypercubes `Q_d`
    (boundaryDiam (unitHypercube d hd) = Real.sqrt ((d : ℝ) + 2) ∧
      vertexBoundaryDiam (unitHypercube d hd) (by omega) = Real.sqrt ((d : ℝ) + 2)) ∧
    -- (2) Cross-polytopes `β_d` and exact `d = 3`
    (vertexBoundaryDiam (crossPolytope d hd) (by omega) =
        2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ∧
      2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ boundaryDiam (crossPolytope d hd) ∧
      boundaryDiam (crossPolytope d hd) ≤ 2 * Real.sqrt 2 ∧
      boundaryDiam (crossPolytope 3 (le_refl 3)) = Real.sqrt 6 ∧
      vertexBoundaryDiam (crossPolytope 3 (le_refl 3)) (by decide) = Real.sqrt 6) ∧
    -- (3) Unit-edge regular simplices `T_d` and exact `d = 3`
    (max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))) ≤
        boundaryDiam (regularSimplex d hd) ∧
      boundaryDiam (regularSimplex d hd) ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) - 1)) ∧
      boundaryDiam (regularSimplex 3 (le_refl 3)) = 2 / Real.sqrt 3) := by
  have hQ := unitHypercube_boundaryDiam d hd
  have hβ_bd := crossPolytope_boundaryDiam d hd
  have hβ_v := (crossPolytope_vertexBoundaryDiam_and_stretch d hd).1
  have hβ3_bd := crossPolytope_boundaryDiam 3 (le_refl 3)
  have hβ3_v := (crossPolytope_vertexBoundaryDiam_and_stretch 3 (le_refl 3)).1
  have hT_bd := regularSimplex_boundaryDiam d hd
  have hT3_bd := regularSimplex_boundaryDiam 3 (le_refl 3)
  have h6 : 2 * Real.sqrt ((3 : ℝ) / ((3 : ℝ) - 1)) = Real.sqrt 6 := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, ← Real.sqrt_mul (by norm_num)]
    congr 1; norm_num
  have hT3_eq : max (1 : ℝ) (((3 : ℝ) + 1) / Real.sqrt (2 * (3 : ℝ) * ((3 : ℝ) - 1))) =
      2 / Real.sqrt 3 := by
    have h12 : Real.sqrt (2 * (3 : ℝ) * ((3 : ℝ) - 1)) = 2 * Real.sqrt 3 := by
      rw [show 2 * (3 : ℝ) * ((3 : ℝ) - 1) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h12]
    have hfrac : ((3 : ℝ) + 1) / (2 * Real.sqrt 3) = 2 / Real.sqrt 3 := by
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq3]; ring
    rw [hfrac, max_eq_right]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨⟨hQ.2, hQ.1⟩, ⟨hβ_v, hβ_bd.ge, hβ_bd.le.trans (cross_diam_ub_le_dcg hd), ?_, ?_⟩,
    ⟨hT_bd.ge, hT_bd.le.trans (simplex_diam_ub_le_dcg hd), ?_⟩⟩
  · simpa using hβ3_bd.trans h6
  · simpa using hβ3_v.trans h6
  · simpa using hT3_bd.trans hT3_eq

/-- **Exact All-$d$ Resolution of DCG Open Problem 4 (`rem:open-intrinsic-diameters`, L1666–1669)**:
bundles the exact all-dimension intrinsic boundary diameter formulas for $Q_d$, $\beta_d$, and
$T_d$ (`3 ≤ d`), showing that $D_{\partial \beta_d} = D_V(\beta_d) = 2\sqrt{d/(d - 1)}$ and
$D_{\partial T_d} = \max\{1, (d + 1)/\sqrt{2 d (d - 1)}\}$ hold with equality for every $d \ge 3$.
-/
theorem thm_regular_intrinsic_diameters_exact_all_dim (d : ℕ) (hd : 3 ≤ d) :
    boundaryDiam (unitHypercube d hd) = Real.sqrt ((d : ℝ) + 2) ∧
    vertexBoundaryDiam (unitHypercube d hd) (by omega) = Real.sqrt ((d : ℝ) + 2) ∧
    boundaryDiam (crossPolytope d hd) = 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ∧
    vertexBoundaryDiam (crossPolytope d hd) (by omega) =
      2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ∧
    boundaryDiam (regularSimplex d hd) =
      max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))) :=
  ⟨(unitHypercube_boundaryDiam d hd).2,
    (unitHypercube_boundaryDiam d hd).1,
    crossPolytope_boundaryDiam d hd,
    (crossPolytope_vertexBoundaryDiam_and_stretch d hd).1,
    regularSimplex_boundaryDiam d hd⟩

end RegularDiametersDCG

end RoughRicciPolytopes

end
