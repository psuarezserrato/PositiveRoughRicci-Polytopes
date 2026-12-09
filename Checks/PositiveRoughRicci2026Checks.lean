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

public import RoughRicciPolytopes

/-!
# Kernel Axiom & Concrete Witness Checks for `PositiveRoughRicciPolytopes-2026.tex`

Zero-`native_decide`, zero-`sorry`, zero-custom-axiom kernel audit of every master export in
`RoughRicciPolytopes/MainPositiveRoughRicci2026.lean`, together with concrete witness
instantiations on:
1. `thm_weak_lambda_bonnet_myers_finite_arcsin` on `P_can(I_1)`, `P_can(I_2)`, `P_can(I_3)`;
2. `thm_logarithmic_bonnet_myers` on `Q_3` (`unitHypercube 3`) and `P_can(I_1)`;
3. `thm_gnomonic_hemisphere_rough_cd` on thin square prisms `[0, 1]^2 × [0, ε]` (`ε ∈ (0, 1)`);
4. `rem_local_to_global_nogo` on explicit convex `3`-polytopal prisms `P_L`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Checks.PositiveRoughRicci2026Checks

open RoughRicciPolytopes

/-! ### 1. Master Export `#print axioms` Audit -/

#print axioms RoughRicciPolytopes.thm_boundary_alexandrov_cd_2026
#print axioms RoughRicciPolytopes.prop_spurious_thresholds
#print axioms RoughRicciPolytopes.mainRadialBiLipschitz
#print axioms RoughRicciPolytopes.mainPlanarSliceDiameter
#print axioms RoughRicciPolytopes.mainBoundaryAlexandrovCD
#print axioms RoughRicciPolytopes.mainLambdaPosConsequences
#print axioms RoughRicciPolytopes.mainWeakLambdaBonnetMyers
#print axioms RoughRicciPolytopes.mainFiniteArcsinBonnetMyers
#print axioms RoughRicciPolytopes.mainLocallyFiniteBMCounterexample
#print axioms RoughRicciPolytopes.mainLogarithmicBonnetMyers
#print axioms RoughRicciPolytopes.mainSpindleBonnetMyersSharpness
#print axioms RoughRicciPolytopes.mainSpuriousThresholds
#print axioms RoughRicciPolytopes.mainBoundedRatioCalibration
#print axioms RoughRicciPolytopes.mainCanonicalI1Witness
#print axioms RoughRicciPolytopes.mainCanonicalI2I3Interval
#print axioms RoughRicciPolytopes.mainPosRoughBS3Polyhedra
#print axioms RoughRicciPolytopes.mainPosRoughBSConsequences2026
#print axioms RoughRicciPolytopes.mainVoronoiRadiusFacet
#print axioms RoughRicciPolytopes.mainSphericalJungVoronoi
#print axioms RoughRicciPolytopes.mainCalibratedRoughCurvature
#print axioms RoughRicciPolytopes.mainCombinatorialNonspurious
#print axioms RoughRicciPolytopes.mainPushforwardVsRoughCD
#print axioms RoughRicciPolytopes.mainGraphPositiveRoughCD2026
#print axioms RoughRicciPolytopes.mainSphericalAndGraphConsequences2026
#print axioms RoughRicciPolytopes.mainGnomonicBoundaryCD
#print axioms RoughRicciPolytopes.mainGnomonicHemisphereRoughCD
#print axioms RoughRicciPolytopes.mainTransferBonnetMyersNoGo
#print axioms RoughRicciPolytopes.mainLocalToGlobalNoGo
#print axioms RoughRicciPolytopes.mainGeodesicIcosahedronAcuteness
#print axioms RoughRicciPolytopes.mainGeodesicOctahedronAcuteness
#print axioms RoughRicciPolytopes.mainOctahedronSubdivisionDegeneration2026
#print axioms RoughRicciPolytopes.PositiveRoughRicci2026.mainOctahedronSubdivisionDegeneration
#print axioms RoughRicciPolytopes.mainAsymptoticVanishing
#print axioms RoughRicciPolytopes.mainDimensionOptimalityNets
#print axioms RoughRicciPolytopes.mainI32DimensionOptimalityWitness

/-! ### 2. Concrete Zero-`native_decide` Kernel Witnesses -/

/-- Witness 1: `thm_weak_lambda_bonnet_myers_finite_arcsin` instantiated on `P_can(I_1)`,
`P_can(I_2)`, and `P_can(I_3)` via `cor_pos_roughBS_consequences_2026`. -/
theorem check_arcsin_bm_I1_I2_I3 :
    (let C1 := canonicalIcosahedronI1_midsphere
     let C2 := canonicalIcosahedronI2_midsphere
     let C3 := canonicalIcosahedronI3_midsphere
     let M1 := canonicalProbSkeletonSphereSpace C1
     let M2 := canonicalProbSkeletonSphereSpace C2
     let M3 := canonicalProbSkeletonSphereSpace C3
     ∃ (m₁ m₂ m₃ : ℝ),
       0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C1).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₁) * C1.r_mid + 4 * maxVoronoiRadius C1 ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C2).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₂) * C2.r_mid + 4 * maxVoronoiRadius C2 ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C3).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₃) * C3.r_mid + 4 * maxVoronoiRadius C3 ∧
       M1.support = Set.univ ∧ M2.support = Set.univ ∧ M3.support = Set.univ) := by
  have h1 := cor_pos_roughBS_consequences_2026
    canonicalIcosahedronI1 canonicalIcosahedronI1_midsphere
  have h2 := cor_pos_roughBS_consequences_2026
    canonicalIcosahedronI2 canonicalIcosahedronI2_midsphere
  have h3 := cor_pos_roughBS_consequences_2026
    canonicalIcosahedronI3 canonicalIcosahedronI3_midsphere
  obtain ⟨_, _, hm₁, harc₁, _⟩ := h1.2.2.2.2
  obtain ⟨_, _, hm₂, harc₂, _⟩ := h2.2.2.2.2
  obtain ⟨_, _, hm₃, harc₃, _⟩ := h3.2.2.2.2
  exact ⟨_, _, _, hm₁, hm₂, hm₃, harc₁, harc₂, harc₃,
    canonicalProbSkeletonSphereSpace_support_eq_univ _,
    canonicalProbSkeletonSphereSpace_support_eq_univ _,
    canonicalProbSkeletonSphereSpace_support_eq_univ _⟩

/-- Witness 2: `thm_logarithmic_bonnet_myers` instantiated on `Q_3` (`unitHypercube 3`) via
spherical projection and on `P_can(I_1)` via `canonicalProbSkeletonSphereSpace`. -/
theorem check_log_bm_Q3_I1 :
    (let Q3 := unitHypercube 3 (by decide)
     let C1 := canonicalIcosahedronI1_midsphere
     ∃ (p₀ : Euc 3) (hp₀ : p₀ ∈ interior Q3.carrier) (m_Q3 m_I1 : ℝ),
       0 < m_Q3 ∧ 0 < m_I1 ∧
       (Q3.combDiam : ℝ) ≤
         posGraphLambdaScale Q3 (1 / 2) 1 *
           (Real.sqrt ((8 / posGraphCurvature Q3 3 (1 / 2)) * Real.log (1 / m_Q3)) +
             posGraphWeakScale Q3 (by decide) hp₀ (1 / 2) 1 zero_lt_one) ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C1).NetCarrier) ≤
         Real.sqrt ((8 / (1 / C1.r_mid ^ 2)) * Real.log (1 / m_I1)) +
           4 * maxVoronoiRadius C1) := by
  let Q3 := unitHypercube 3 (by decide)
  let p₀ : Euc 3 := (1 / 2 : ℝ) • eucOnes 3
  have hp₀ : p₀ ∈ interior Q3.carrier := by
    change p₀ ∈ interior (unitBox 3)
    rw [interior_unitBox_eq]
    intro i
    simp only [p₀, PiLp.smul_apply, eucOnes_apply, smul_eq_mul, mul_one, Set.mem_Ioo]
    norm_num
  have hp₀_coord : ∀ i : Fin 3, p₀ i = 1 / 2 := fun i ↦ by
    simp only [p₀, PiLp.smul_apply, eucOnes_apply, smul_eq_mul, mul_one]
  have h_in : Metric.closedBall p₀ (1 / 2) ⊆ Q3.carrier := by
    intro x hx i
    have hnorm : |x i - p₀ i| ≤ 1 / 2 := by
      have h1 : |x i - p₀ i| = ‖(x - p₀) i‖ := by simp [Real.norm_eq_abs]
      rw [h1]
      exact (PiLp.norm_apply_le (x - p₀) i).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
    rw [hp₀_coord i, abs_le] at hnorm
    exact ⟨by linarith, by linarith⟩
  have h_out : Q3.carrier ⊆ Metric.closedBall p₀ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - p₀‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      have hbd (i : Fin 3) : (x i - p₀ i) ^ 2 ≤ 1 / 4 := by
        rw [hp₀_coord i]
        have hi := hx i
        nlinarith [hi.1, hi.2]
      linarith [hbd 0, hbd 1, hbd 2]
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hG := (thm_graph_positive_rough_cd_2026 Q3 (by decide)).2.2 hp₀
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) h_in h_out zero_lt_one
  obtain ⟨⟨_, hK_pos⟩, _, _, ⟨_, _, hCurvQ⟩, _⟩ := hG
  let M_Q := sphericalCombSkeletonVertexMMS Q3 (by decide) hp₀ zero_lt_one
  have hl4 := (sphericalGraphVertexMMS_l4_props Q3 (by decide) hp₀ zero_lt_one).2.2
  have hsuppQ : M_Q.support = Set.univ := hl4.1
  let _ : IsProbabilityMeasure M_Q.reference := hl4.2.2
  let m_Q3 : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun v : CombGraphVertex Q3 ↦ (M_Q.reference {v}).toReal)
  have hmQ_pos : 0 < m_Q3 := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (hl4.2.1 v).ne' (measure_ne_top _ _)
  have hmQ_le : ∀ v : CombGraphVertex Q3, m_Q3 ≤ (M_Q.reference {v}).toReal := fun v ↦
    Finset.inf'_le _ (Finset.mem_univ v)
  have hΛ_ge : 1 ≤ posGraphLambdaScale Q3 (1 / 2) 1 := by
    dsimp only [posGraphLambdaScale]
    have h1 : 1 ≤ maxEdgeLength Q3 / minEdgeLength Q3 :=
      (one_le_div (minEdgeLength_pos Q3 (by decide))).mpr
        (minEdgeLength_le_maxEdgeLength (P := Q3) (by decide))
    have h2 : 1 ≤ boundaryStretchFactor Q3 := one_le_boundaryStretchFactor Q3 (by decide)
    have h3 : (1 : ℝ) ≤ (1 / (1 / 2 : ℝ)) ^ 2 := by norm_num
    nlinarith
  have hh_nn : 0 ≤ posGraphWeakScale Q3 (by decide) hp₀ (1 / 2) 1 zero_lt_one := by
    dsimp only [posGraphWeakScale]
    have hς : 0 ≤ boundaryStretchFactor Q3 :=
      le_trans zero_le_one (one_le_boundaryStretchFactor Q3 (by decide))
    have hRS := sphericalVoronoiRadius_nonneg Q3 (by decide) hp₀ zero_lt_one
    have hl := minEdgeLength_pos Q3 (by decide)
    positivity
  have hbmQ := (thm_logarithmic_bonnet_myers M_Q hsuppQ hΛ_ge hh_nn hK_pos
    (by norm_num : (1 : ℝ) ≤ 2) hmQ_pos hmQ_le hCurvQ).1
  rw [CombGraphVertex.diam_univ_eq_combDiam] at hbmQ
  let C1 := canonicalIcosahedronI1_midsphere
  let M_I1 := canonicalProbSkeletonSphereSpace C1
  have hI1_poly := prop_pos_roughBS_3polyhedra_v7 canonicalIcosahedronI1 C1
  have hI1_cons := cor_pos_roughBS_consequences_2026 canonicalIcosahedronI1 C1
  have hsuppI1 : M_I1.support = Set.univ := hI1_poly.1.1
  have hCurvI1 : RoughLambdaCurv M_I1 1 (4 * maxVoronoiRadius C1) (1 / C1.r_mid ^ 2) :=
    (roughLambdaCurv_one_iff_roughCurv M_I1 (4 * maxVoronoiRadius C1) (1 / C1.r_mid ^ 2)).mpr
      (hI1_poly.2.1 (4 * maxVoronoiRadius C1) le_rfl).2.1
  let m_I1 : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun v : (canonicalProbVoronoiDiscretization C1).NetCarrier ↦ (M_I1.reference {v}).toReal)
  have hmI1_pos : 0 < m_I1 := hI1_cons.2.2.2.2.2.2.1
  have hmI1_le : ∀ v, m_I1 ≤ (M_I1.reference {v}).toReal := fun v ↦
    Finset.inf'_le _ (Finset.mem_univ v)
  have hK1_pos : 0 < 1 / C1.r_mid ^ 2 := div_pos zero_lt_one (sq_pos_of_pos C1.r_mid_pos)
  have hh1_nn : 0 ≤ 4 * maxVoronoiRadius C1 := mul_nonneg (by norm_num) (maxVoronoiRadius_nonneg C1)
  have hbmI1 := (thm_logarithmic_bonnet_myers M_I1 hsuppI1 le_rfl hh1_nn hK1_pos
    (by norm_num : (1 : ℝ) ≤ 2) hmI1_pos hmI1_le hCurvI1).1
  rw [one_mul] at hbmI1
  exact ⟨p₀, hp₀, m_Q3, m_I1, hmQ_pos, hmI1_pos, hbmQ, hbmI1⟩

/-- Explicit corner of the thin square prism `[0, 1]^2 × [0, ε]`. -/
def thinPrismCorner (ε : ℝ) (p : Bool × Bool × Bool) : Euc 3 :=
  WithLp.toLp 2 ![if p.1 then 1 else 0, if p.2.1 then 1 else 0, if p.2.2 then ε else 0]

@[simp] lemma thinPrismCorner_zero (ε : ℝ) (p : Bool × Bool × Bool) :
    thinPrismCorner ε p 0 = if p.1 then 1 else 0 := rfl

@[simp] lemma thinPrismCorner_one (ε : ℝ) (p : Bool × Bool × Bool) :
    thinPrismCorner ε p 1 = if p.2.1 then 1 else 0 := rfl

@[simp] lemma thinPrismCorner_two (ε : ℝ) (p : Bool × Bool × Bool) :
    thinPrismCorner ε p 2 = if p.2.2 then ε else 0 := rfl

/-- Explicit convex `3`-polytope `[0, 1]^2 × [0, ε]` (`0 < ε`). -/
def thinPrism3 (ε : ℝ) (hε0 : 0 < ε) : ConvexPolytope 3 where
  carrier := {x : Euc 3 | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 ε}
  pts := Finset.univ.image (thinPrismCorner ε)
  carrier_eq_convexHull := by
    apply le_antisymm
    · intro x hx
      let w : Bool × Bool × Bool → ℝ := fun p ↦
        (if p.1 then x 0 else 1 - x 0) *
        (if p.2.1 then x 1 else 1 - x 1) *
        (if p.2.2 then x 2 / ε else 1 - x 2 / ε)
      have hw_nn (p : Bool × Bool × Bool) : 0 ≤ w p := by
        have h0 : 0 ≤ if p.1 then x 0 else 1 - x 0 := by
          cases p.1 <;> simp <;> linarith [hx.1.1, hx.1.2]
        have h1 : 0 ≤ if p.2.1 then x 1 else 1 - x 1 := by
          cases p.2.1 <;> simp <;> linarith [hx.2.1.1, hx.2.1.2]
        have h2 : 0 ≤ if p.2.2 then x 2 / ε else 1 - x 2 / ε := by
          have ht0 : 0 ≤ x 2 / ε := div_nonneg hx.2.2.1 hε0.le
          have ht1 : x 2 / ε ≤ 1 := (div_le_one hε0).mpr hx.2.2.2
          cases p.2.2 <;> simp <;> linarith
        exact mul_nonneg (mul_nonneg h0 h1) h2
      have hw_sum : ∑ p : Bool × Bool × Bool, w p = 1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, Bool.false_eq_true, ↓reduceIte]
        ring
      have h_eq : Finset.univ.centerMass w (thinPrismCorner ε) = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool,
          PiLp.add_apply, w, Bool.false_eq_true, ↓reduceIte]
        fin_cases k <;> dsimp only
        · simp [thinPrismCorner_zero]; ring
        · simp [thinPrismCorner_one]; ring
        · simp [thinPrismCorner_two]; field_simp [hε0.ne']; ring
      rw [← h_eq]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun p _ ↦ hw_nn p) (by linarith)
        fun p _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · refine convexHull_min ?_ ?_
      · intro q hq
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
        refine ⟨?_, ?_, ?_⟩
        · simp only [thinPrismCorner_zero]; split_ifs <;> constructor <;> norm_num
        · simp only [thinPrismCorner_one]; split_ifs <;> constructor <;> norm_num
        · simp only [thinPrismCorner_two]; split_ifs <;> constructor <;> linarith
      · intro x hx y hy a b ha hb hab
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          nlinarith [hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2.1, hx.2.2.2,
            hy.1.1, hy.1.2, hy.2.1.1, hy.2.1.2, hy.2.2.1, hy.2.2.2]
  interior_nonempty := by
    let p₀ : Euc 3 := WithLp.toLp 2 ![1 / 2, 1 / 2, ε / 2]
    refine ⟨p₀, mem_interior.mpr ⟨Metric.ball p₀ (min (1 / 4) (ε / 4)), ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (lt_min (by norm_num) (by linarith))⟩⟩
    intro x hx
    have hcoord (k : Fin 3) : |x k - p₀ k| < min (1 / 4) (ε / 4) := by
      have h1 : |x k - p₀ k| = ‖(x - p₀) k‖ := by simp [Real.norm_eq_abs]
      rw [h1]
      exact (PiLp.norm_apply_le (x - p₀) k).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have h0 := abs_lt.mp ((hcoord 0).trans_le (min_le_left _ _))
    have h1 := abs_lt.mp ((hcoord 1).trans_le (min_le_left _ _))
    have h2 := abs_lt.mp ((hcoord 2).trans_le (min_le_right _ _))
    have hp0 : p₀ 0 = 1 / 2 := rfl
    have hp1 : p₀ 1 = 1 / 2 := rfl
    have hp2 : p₀ 2 = ε / 2 := rfl
    rw [hp0] at h0; rw [hp1] at h1; rw [hp2] at h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Witness 3: `thm_gnomonic_hemisphere_rough_cd` instantiated on thin square prisms
`[0, 1]^2 × [0, ε]` (`ε ∈ (0, 1)`) with uniform circumradius `R_out = 1`, demonstrating
`r_in`-independence as `ε → 0`. -/
theorem check_gnomonic_thin_prism :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (P : ConvexPolytope 3) (p₀ : Euc 3),
        P.carrier ⊆ Metric.closedBall p₀ 1 ∧
        0 < gnomonicGraphCurvature P 3 1 ∧
        1 ≤ gnomonicGraphLambdaScale P ∧
        gnomonicGraphLambdaScale P / Real.sqrt (gnomonicGraphCurvature P 3 1) =
          2 * boundaryStretchFactor P * 1 /
            (Real.sqrt ((3 : ℝ) - 2) * minEdgeLength P) ∧
        (P.combDiam : ℝ) <
          gnomonicGraphLambdaScale P *
            (Real.pi * 1 / maxEdgeLength P + gnomonicGraphWeakScale P (by decide) p₀ 1) := by
  intro ε hε0 hε1
  let P := thinPrism3 ε hε0
  let p₀ : Euc 3 := WithLp.toLp 2 ![1 / 2, 1 / 2, ε / 2]
  have hP_sub : P.carrier ⊆ Metric.closedBall p₀ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - p₀‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      have hx0 : (x 0 - p₀ 0) ^ 2 ≤ 1 / 4 := by
        change (x 0 - 1 / 2) ^ 2 ≤ 1 / 4
        nlinarith [hx.1.1, hx.1.2]
      have hx1 : (x 1 - p₀ 1) ^ 2 ≤ 1 / 4 := by
        change (x 1 - 1 / 2) ^ 2 ≤ 1 / 4
        nlinarith [hx.2.1.1, hx.2.1.2]
      have hx2 : (x 2 - p₀ 2) ^ 2 ≤ 1 / 4 := by
        change (x 2 - ε / 2) ^ 2 ≤ 1 / 4
        have habs : |x 2 - ε / 2| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
        nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
      linarith
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hgnom := thm_gnomonic_hemisphere_rough_cd P (by decide) p₀ zero_lt_one hP_sub
  exact ⟨P, p₀, hP_sub, hgnom.2.2.2.1.1, hgnom.2.2.2.1.2.1, hgnom.2.2.2.2.1,
    hgnom.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Witness 4: `rem_local_to_global_nogo` instantiated on explicit convex `3`-polytopal prisms
`P_L` (`2 ≤ L`) carrying uniform positive local `(√2, 5)-Curv` while `combDiam(P_L) = L + 2`. -/
theorem check_prism_local_to_global_nogo :
    ∀ (L : ℕ) (hL : 2 ≤ L),
      ∃ P_L : ConvexPolytope 3,
        Fintype.card P_L.Vertex = 4 * (L + 1) ∧
        P_L.combDiam = L + 2 ∧
        let k : ℕ := 2 * 1 + 1
        let R : ℝ := (k : ℝ) / 2
        let h₁ : ℝ := min ((5 : ℝ) - 4) (2 * R)
        let K_prism : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
        let m_slab : Measure (PrismSlabVertex L 1 le_rfl (by omega : 2 * 1 ≤ L)) :=
          ∑ y : PrismSlabVertex L 1 le_rfl (by omega : 2 * 1 ≤ L),
            (ENNReal.ofReal ((4 * k : ℕ) : ℝ))⁻¹ • Measure.dirac y
        have : IsFiniteMeasure m_slab := ⟨by
          rw [VoronoiDiscretization.measure_finset_sum_apply]
          exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
            (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))) (by simp)⟩
        0 < K_prism ∧
          RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) 5 K_prism ∧
          RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) (Real.sqrt 2) 5 K_prism := by
  intro L hL
  have h5 := mainLocalToGlobalNoGo.2.2.2.1 (L := L) (m := 1) le_rfl (by omega) (h := 5)
    (by norm_num)
  exact ⟨prismPolytope3 L (by omega), (prismPolytope3_card_and_diam L (by omega)).1,
    h5.2.2.2, h5.1, h5.2.1, h5.2.2.1⟩

/-- Combined kernel bundle of all four zero-`native_decide` Paper 2 witness suites. -/
theorem check_pos_rough_ricci_2026_suite :
    (let C1 := canonicalIcosahedronI1_midsphere
     let C2 := canonicalIcosahedronI2_midsphere
     let C3 := canonicalIcosahedronI3_midsphere
     let M1 := canonicalProbSkeletonSphereSpace C1
     let M2 := canonicalProbSkeletonSphereSpace C2
     let M3 := canonicalProbSkeletonSphereSpace C3
     ∃ (m₁ m₂ m₃ : ℝ),
       0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C1).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₁) * C1.r_mid + 4 * maxVoronoiRadius C1 ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C2).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₂) * C2.r_mid + 4 * maxVoronoiRadius C2 ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C3).NetCarrier) ≤
         (Real.pi - 2 * Real.arcsin m₃) * C3.r_mid + 4 * maxVoronoiRadius C3 ∧
       M1.support = Set.univ ∧ M2.support = Set.univ ∧ M3.support = Set.univ) ∧
    (let Q3 := unitHypercube 3 (by decide)
     let C1 := canonicalIcosahedronI1_midsphere
     ∃ (p₀ : Euc 3) (hp₀ : p₀ ∈ interior Q3.carrier) (m_Q3 m_I1 : ℝ),
       0 < m_Q3 ∧ 0 < m_I1 ∧
       (Q3.combDiam : ℝ) ≤
         posGraphLambdaScale Q3 (1 / 2) 1 *
           (Real.sqrt ((8 / posGraphCurvature Q3 3 (1 / 2)) * Real.log (1 / m_Q3)) +
             posGraphWeakScale Q3 (by decide) hp₀ (1 / 2) 1 zero_lt_one) ∧
       Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C1).NetCarrier) ≤
         Real.sqrt ((8 / (1 / C1.r_mid ^ 2)) * Real.log (1 / m_I1)) +
           4 * maxVoronoiRadius C1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (P : ConvexPolytope 3) (p₀ : Euc 3),
        P.carrier ⊆ Metric.closedBall p₀ 1 ∧
        0 < gnomonicGraphCurvature P 3 1 ∧
        1 ≤ gnomonicGraphLambdaScale P ∧
        gnomonicGraphLambdaScale P / Real.sqrt (gnomonicGraphCurvature P 3 1) =
          2 * boundaryStretchFactor P * 1 /
            (Real.sqrt ((3 : ℝ) - 2) * minEdgeLength P) ∧
        (P.combDiam : ℝ) <
          gnomonicGraphLambdaScale P *
            (Real.pi * 1 / maxEdgeLength P + gnomonicGraphWeakScale P (by decide) p₀ 1)) ∧
    (∀ (L : ℕ) (hL : 2 ≤ L),
      ∃ P_L : ConvexPolytope 3,
        Fintype.card P_L.Vertex = 4 * (L + 1) ∧
        P_L.combDiam = L + 2 ∧
        let k : ℕ := 2 * 1 + 1
        let R : ℝ := (k : ℝ) / 2
        let h₁ : ℝ := min ((5 : ℝ) - 4) (2 * R)
        let K_prism : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
        let m_slab : Measure (PrismSlabVertex L 1 le_rfl (by omega : 2 * 1 ≤ L)) :=
          ∑ y : PrismSlabVertex L 1 le_rfl (by omega : 2 * 1 ≤ L),
            (ENNReal.ofReal ((4 * k : ℕ) : ℝ))⁻¹ • Measure.dirac y
        have : IsFiniteMeasure m_slab := ⟨by
          rw [VoronoiDiscretization.measure_finset_sum_apply]
          exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
            (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))) (by simp)⟩
        0 < K_prism ∧
          RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) 5 K_prism ∧
          RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) (Real.sqrt 2) 5 K_prism) :=
  ⟨check_arcsin_bm_I1_I2_I3, check_log_bm_Q3_I1, check_gnomonic_thin_prism,
    check_prism_local_to_global_nogo⟩

#print axioms check_pos_rough_ricci_2026_suite

end Checks.PositiveRoughRicci2026Checks

end
