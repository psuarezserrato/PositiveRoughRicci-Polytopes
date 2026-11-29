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

public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryBishopGromov
public import RoughRicciPolytopes.BoundaryRoughCD.JungVoronoi
public import RoughRicciPolytopes.Polytopes.SkeletonPathStretch
public import RoughRicciPolytopes.RoughTransport.RoughBonnetMyers

/-!
# Alexandrov Doubling and Combinatorial Ball Growth (`MainTheorem C`)

This module formalizes Section 4 (`thm:bishop-gromov-polytopal`, `rem:bonciocat-bm-comparison`,
L1311–1477) of `AlexandrovSpectralPolytopes-2026.tex`:

1. **Boundary Voronoi Cells, Masses, Mass Ratio $\rho_{\mathrm{vol}}$, and Vertex Balls**:
   * `vertexVoronoiCell`, `vertexVoronoiMass`, `vertexVoronoiMeasure` ($m_V$),
   * `minVoronoiMass` ($\mu_{\min} > 0$), `maxVoronoiMass` ($\mu_{\max} > 0$),
     `voronoiMassRatio` ($\rho_{\mathrm{vol}} := \mu_{\max} / \mu_{\min} \ge 1$),
   * `vertexBoundaryBall` ($B_V^{\partial P}(v, r)$), `vertexPathBall`
     ($B_G^{\mathrm{path}}(v, r)$), and `vertexCombBall` ($B_G(v, k)$).
2. **Vertex Cone Scales & Minimum Solid-Angle Density**:
   * `minSolidAngleDensity` ($\theta_{\min} := \min_{v \in V} \theta_v \in (0, 1]$),
   * `vertexBoundarySep` ($\delta_V := \min_{u \neq v} d_{\partial P}(u, v) > 0$),
   * `vertexStarRadius` ($r_{\mathrm{star}}(v) := \min_{F \not\ni v} \operatorname{dist}(v, F)$),
   * `localConicalScale` ($r_* := \min_{v \in V} \min(\frac{1}{2}\delta_V, r_{\mathrm{star}}(v))$).
3. **`MainTheorem C` (`thm_bishop_gromov_polytopal`)**:
   * Part (1): $\rho_{\mathrm{vol}}$-free boundary Voronoi ball doubling on $d_{\partial P}$
     ($r_2 \ge r_1 > R_{\partial P}$ and $5^{d-1}$ doubling for $r_1 \ge 2 R_{\partial P}$).
   * Part (2): $\rho_{\mathrm{vol}}$-free $1$-skeleton path-metric ball doubling with
     $\varsigma_{\partial P}(P)$.
   * Part (3): Exact conical ball formula $\mathcal{H}^{d-1}(B_{\partial P}(v, r)) =
     \omega_{d-1}\theta_v r^{d-1}$ on $(0, \min(\frac{1}{2}\delta_V, r_{\mathrm{star}}(v))]$ with
     $\theta_v \in (0, 1]$, Voronoi cell-mass lower bound
     $\mu_{\min}\mathcal{H}^{d-1}(\partial P) \ge \omega_{d-1}\theta_{\min} r_*^{d-1}$, and
     solid-angle-dependent combinatorial ball upper bounds.
   * Part (4): $\rho_{\mathrm{vol}}$-dependent relative combinatorial vertex-ball doubling.
4. **Comparison Remark (`rem_bonciocat_bm_comparison`)**: contrasting direct Voronoi-cell lifting at
   scales $r_1 > R_{\partial P}$ with the additive roughness threshold of `thm_Bonciocat_BM`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology Module
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Function Pointwise

namespace RoughRicciPolytopes

/-! ### 1. Boundary Voronoi Cells, Vertex Masses, Mass Ratio & Closed Vertex Balls -/

section VoronoiBallsAndScales

variable {d : ℕ} (P : ConvexPolytope d)

/-- Tie-broken Borel boundary Voronoi cell $A_v \subseteq \partial P$ of vertex `v : P.Vertex`. -/
def vertexVoronoiCell (hd : 1 ≤ d) (v : P.Vertex) : Set (BoundaryPoint P) :=
  (boundaryVoronoiDiscretization P hd).cell (Fintype.equivFin P.Vertex v)

theorem vertexBoundaryEmbedding_equivFin (hd : 1 ≤ d) (v : P.Vertex) :
    vertexBoundaryEmbedding P hd (Fintype.equivFin P.Vertex v) = vertexBoundaryPoint P hd v := by
  simp [vertexBoundaryEmbedding]

theorem measurableSet_vertexVoronoiCell (hd : 1 ≤ d) (v : P.Vertex) :
    MeasurableSet (vertexVoronoiCell P hd v) :=
  (boundaryVoronoiDiscretization P hd).measurableSet_cell _

theorem pairwise_disjoint_vertexVoronoiCell (hd : 1 ≤ d) :
    Pairwise (Disjoint on vertexVoronoiCell P hd) := by
  intro u v huv
  exact (boundaryVoronoiDiscretization P hd).pairwise_disjoint_cell
    ((Fintype.equivFin P.Vertex).injective.ne huv)

theorem iUnion_vertexVoronoiCell (hd : 1 ≤ d) :
    (⋃ v : P.Vertex, vertexVoronoiCell P hd v) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : x ∈ ⋃ i : Fin (boundaryVoronoiDiscretization P hd).k,
      (boundaryVoronoiDiscretization P hd).cell i := by
    rw [(boundaryVoronoiDiscretization P hd).iUnion_cell]
    exact mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  let i' : Fin (Fintype.card P.Vertex) := i
  refine ⟨(Fintype.equivFin P.Vertex).symm i', ?_⟩
  have heq : Fintype.equivFin P.Vertex ((Fintype.equivFin P.Vertex).symm i') = i' :=
    Equiv.apply_symm_apply _ i'
  unfold vertexVoronoiCell
  rwa [heq]

theorem dist_le_radius_of_mem_vertexVoronoiCell (hd : 1 ≤ d) {v : P.Vertex}
    {x : BoundaryPoint P} (hx : x ∈ vertexVoronoiCell P hd v) :
    dist (vertexBoundaryPoint P hd v) x ≤ boundaryVoronoiRadius P hd := by
  have h := (boundaryVoronoiDiscretization P hd).dist_le_radius (Fintype.equivFin P.Vertex v) x hx
  rwa [show (boundaryVoronoiDiscretization P hd).pts (Fintype.equivFin P.Vertex v) =
    vertexBoundaryPoint P hd v from vertexBoundaryEmbedding_equivFin P hd v] at h

/-- Normalized boundary Voronoi mass $m_V(\{v\}) := \mu(A_v) \in (0, 1]$ of vertex `v`. -/
def vertexVoronoiMass (hd : 1 ≤ d) (v : P.Vertex) : ℝ :=
  (boundaryMeasure P (vertexVoronoiCell P hd v)).toReal

theorem vertexEquivBoundaryNetCarrier_val (hd : 1 ≤ d) (v : P.Vertex) :
    (vertexEquivBoundaryNetCarrier P hd v).1 = vertexBoundaryPoint P hd v := by
  change (boundaryVoronoiDiscretization P hd).pts (Fintype.equivFin P.Vertex v) = _
  exact vertexBoundaryEmbedding_equivFin P hd v

theorem boundaryVertexMMS_singleton_eq_cell (hd : 1 ≤ d) (v : P.Vertex) :
    (boundaryVertexMMS P hd).reference {vertexEquivBoundaryNetCarrier P hd v} =
      boundaryMeasure P (vertexVoronoiCell P hd v) := by
  let D := boundaryVoronoiDiscretization P hd
  let i : Fin D.k := Fintype.equivFin P.Vertex v
  have hpt : vertexEquivBoundaryNetCarrier P hd v = D.netPoint i := rfl
  rw [hpt, boundaryVertexMMS, VoronoiDiscretization.discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite, VoronoiDiscretization.discreteMeasure,
    VoronoiDiscretization.measure_finset_sum_apply]
  have hinj : Function.Injective D.netPoint := fun a b hab ↦
    D.pts.injective (congrArg Subtype.val hab)
  have hsum : ∑ j : Fin D.k, (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i} =
      D.cellMass i := by
    rw [Finset.sum_eq_single i]
    · simp [Measure.dirac_apply' (D.netPoint i) (measurableSet_singleton _)]
    · intro j _ hji
      have hne : D.netPoint j ≠ D.netPoint i := hinj.ne hji
      rw [smul_apply, Measure.dirac_apply' (D.netPoint j) (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  exact congrArg (fun μ ↦ μ (vertexVoronoiCell P hd v)) (reference_boundaryPolytopeMMS P)

theorem vertexVoronoiMass_eq_singleton_toReal (hd : 1 ≤ d) (v : P.Vertex) :
    vertexVoronoiMass P hd v =
      ((boundaryVertexMMS P hd).reference {vertexEquivBoundaryNetCarrier P hd v}).toReal := by
  rw [boundaryVertexMMS_singleton_eq_cell]
  rfl

theorem vertexVoronoiMass_pos (hd : 2 ≤ d) (v : P.Vertex) :
    0 < vertexVoronoiMass P (by omega) v := by
  rw [vertexVoronoiMass_eq_singleton_toReal]
  exact ENNReal.toReal_pos
    (boundaryVertexMMS_singleton_pos P hd _).ne'
    (measure_ne_top (boundaryVertexMMS P (Nat.one_le_of_lt hd)).reference _)

theorem vertexVoronoiMass_nonneg (hd : 1 ≤ d) (v : P.Vertex) :
    0 ≤ vertexVoronoiMass P hd v :=
  ENNReal.toReal_nonneg

/-- Discrete boundary Voronoi measure $m_V(S) := \sum_{u \in S} m_V(\{u\})$ on vertex subsets. -/
def vertexVoronoiMeasure (hd : 1 ≤ d) (S : Finset P.Vertex) : ℝ :=
  ∑ u ∈ S, vertexVoronoiMass P hd u

theorem vertexVoronoiMeasure_nonneg (hd : 1 ≤ d) (S : Finset P.Vertex) :
    0 ≤ vertexVoronoiMeasure P hd S :=
  Finset.sum_nonneg fun u _ ↦ vertexVoronoiMass_nonneg P hd u

theorem vertexVoronoiMeasure_mono (hd : 1 ≤ d) {S₁ S₂ : Finset P.Vertex} (hsub : S₁ ⊆ S₂) :
    vertexVoronoiMeasure P hd S₁ ≤ vertexVoronoiMeasure P hd S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ vertexVoronoiMass_nonneg P hd u

theorem vertexVoronoiMeasure_eq_boundaryMeasure_biUnion (hd : 1 ≤ d) (S : Finset P.Vertex) :
    vertexVoronoiMeasure P hd S =
      (boundaryMeasure P (⋃ u ∈ S, vertexVoronoiCell P hd u)).toReal := by
  rw [measure_biUnion_finset
      (fun u _ w _ huw ↦ pairwise_disjoint_vertexVoronoiCell P hd huw)
      (fun u _ ↦ measurableSet_vertexVoronoiCell P hd u),
    ENNReal.toReal_sum (fun u _ ↦ measure_ne_top (boundaryMeasure P) _)]
  rfl

theorem vertexVoronoiMeasure_eq_reference_image (hd : 1 ≤ d) (S : Finset P.Vertex) :
    vertexVoronoiMeasure P hd S =
      ((boundaryVertexMMS P hd).reference
        (vertexEquivBoundaryNetCarrier P hd '' (S : Set P.Vertex))).toReal := by
  classical
  have himg : vertexEquivBoundaryNetCarrier P hd '' (S : Set P.Vertex) =
      ((S.image (vertexEquivBoundaryNetCarrier P hd) : Finset _) : Set _) := by
    simp
  have hmeas_sum : ∀ T : Finset (boundaryVoronoiDiscretization P hd).NetCarrier,
      (boundaryVertexMMS P hd).reference (T : Set _) =
        ∑ y ∈ T, (boundaryVertexMMS P hd).reference {y} := by
    intro T
    have hunion : (T : Set _) = ⋃ y ∈ T, ({y} : Set _) := by
      ext z
      simp only [Finset.mem_coe, mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_right']
    rw [hunion, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
  rw [himg, hmeas_sum,
    Finset.sum_image (fun _ _ _ _ h ↦ (vertexEquivBoundaryNetCarrier P hd).injective h),
    ENNReal.toReal_sum (fun u _ ↦ measure_ne_top (boundaryVertexMMS P hd).reference _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact vertexVoronoiMass_eq_singleton_toReal P hd u

/-- Minimal boundary Voronoi cell mass $\mu_{\min}(P) := \min_{v \in V} m_V(\{v\})$. -/
def minVoronoiMass (hd : 1 ≤ d) : ℝ :=
  have : Nonempty P.Vertex := P.instNonemptyVertex
  Finset.univ.inf' Finset.univ_nonempty (vertexVoronoiMass P hd)

/-- Maximal boundary Voronoi cell mass $\mu_{\max}(P) := \max_{v \in V} m_V(\{v\})$. -/
def maxVoronoiMass (hd : 1 ≤ d) : ℝ :=
  have : Nonempty P.Vertex := P.instNonemptyVertex
  Finset.univ.sup' Finset.univ_nonempty (vertexVoronoiMass P hd)

/-- Boundary Voronoi cell-mass ratio $\rho_{\mathrm{vol}}(P) := \mu_{\max}(P) / \mu_{\min}(P)$. -/
def voronoiMassRatio (hd : 1 ≤ d) : ℝ :=
  maxVoronoiMass P hd / minVoronoiMass P hd

theorem minVoronoiMass_le (hd : 1 ≤ d) (v : P.Vertex) :
    minVoronoiMass P hd ≤ vertexVoronoiMass P hd v :=
  Finset.inf'_le (vertexVoronoiMass P hd) (Finset.mem_univ v)

theorem le_maxVoronoiMass (hd : 1 ≤ d) (v : P.Vertex) :
    vertexVoronoiMass P hd v ≤ maxVoronoiMass P hd :=
  Finset.le_sup' (f := vertexVoronoiMass P hd) (Finset.mem_univ v)

theorem minVoronoiMass_pos (hd : 2 ≤ d) : 0 < minVoronoiMass P (by omega) := by
  have : Nonempty P.Vertex := P.instNonemptyVertex
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ vertexVoronoiMass_pos P hd v

theorem minVoronoiMass_le_maxVoronoiMass (hd : 1 ≤ d) :
    minVoronoiMass P hd ≤ maxVoronoiMass P hd := by
  obtain ⟨v⟩ := P.instNonemptyVertex
  exact (minVoronoiMass_le P hd v).trans (le_maxVoronoiMass P hd v)

theorem maxVoronoiMass_pos (hd : 2 ≤ d) : 0 < maxVoronoiMass P (by omega) :=
  (minVoronoiMass_pos P hd).trans_le (minVoronoiMass_le_maxVoronoiMass P (Nat.one_le_of_lt hd))

theorem one_le_voronoiMassRatio (hd : 2 ≤ d) : 1 ≤ voronoiMassRatio P (by omega) :=
  (one_le_div (minVoronoiMass_pos P hd)).mpr
    (minVoronoiMass_le_maxVoronoiMass P (Nat.one_le_of_lt hd))

theorem minVoronoiMass_mul_card_le (hd : 1 ≤ d) (S : Finset P.Vertex) :
    minVoronoiMass P hd * (S.card : ℝ) ≤ vertexVoronoiMeasure P hd S := by
  calc minVoronoiMass P hd * (S.card : ℝ)
      = ∑ _u ∈ S, minVoronoiMass P hd := by simp [mul_comm]
    _ ≤ ∑ u ∈ S, vertexVoronoiMass P hd u :=
        Finset.sum_le_sum fun u _ ↦ minVoronoiMass_le P hd u

theorem vertexVoronoiMeasure_le_maxVoronoiMass_mul_card (hd : 1 ≤ d) (S : Finset P.Vertex) :
    vertexVoronoiMeasure P hd S ≤ maxVoronoiMass P hd * (S.card : ℝ) := by
  calc ∑ u ∈ S, vertexVoronoiMass P hd u
      ≤ ∑ _u ∈ S, maxVoronoiMass P hd :=
        Finset.sum_le_sum fun u _ ↦ le_maxVoronoiMass P hd u
    _ = maxVoronoiMass P hd * (S.card : ℝ) := by simp [mul_comm]

/-- Closed boundary-metric vertex ball
$B_V^{\partial P}(v, r) := \{u \in V : d_{\partial P}(v, u) \le r\}$. -/
def vertexBoundaryBall (hd : 1 ≤ d) (v : P.Vertex) (r : ℝ) : Finset P.Vertex :=
  Finset.univ.filter fun u ↦ dist (vertexBoundaryPoint P hd v) (vertexBoundaryPoint P hd u) ≤ r

/-- Closed $1$-skeleton path-metric vertex ball
$B_G^{\mathrm{path}}(v, r) := \{u \in V : d_G^{\mathrm{path}}(v, u) \le r\}$. -/
def vertexPathBall (v : P.Vertex) (r : ℝ) : Finset P.Vertex :=
  Finset.univ.filter fun u ↦ euclideanSkeletonPathDist P v u ≤ r

/-- Closed combinatorial $1$-skeleton vertex ball
$B_G(v, k) := \{u \in V : d_G(v, u) \le k\}$. -/
def vertexCombBall (v : P.Vertex) (k : ℕ) : Finset P.Vertex :=
  Finset.univ.filter fun u ↦ P.oneSkeleton.dist v u ≤ k

@[simp]
theorem mem_vertexBoundaryBall_iff (hd : 1 ≤ d) (v u : P.Vertex) (r : ℝ) :
    u ∈ vertexBoundaryBall P hd v r ↔
      dist (vertexBoundaryPoint P hd v) (vertexBoundaryPoint P hd u) ≤ r := by
  simp [vertexBoundaryBall]

@[simp]
theorem mem_vertexPathBall_iff (v u : P.Vertex) (r : ℝ) :
    u ∈ vertexPathBall P v r ↔ euclideanSkeletonPathDist P v u ≤ r := by
  simp [vertexPathBall]

@[simp]
theorem mem_vertexCombBall_iff (v u : P.Vertex) (k : ℕ) :
    u ∈ vertexCombBall P v k ↔ P.oneSkeleton.dist v u ≤ k := by
  simp [vertexCombBall]

theorem self_mem_vertexCombBall (v : P.Vertex) (k : ℕ) : v ∈ vertexCombBall P v k := by
  simp

theorem vertexVoronoiMeasure_vertexBoundaryBall_eq_closedBall (hd : 1 ≤ d)
    (v : P.Vertex) (r : ℝ) :
    vertexVoronoiMeasure P hd (vertexBoundaryBall P hd v r) =
      ((boundaryVertexMMS P hd).reference
        (Metric.closedBall (vertexEquivBoundaryNetCarrier P hd v) r)).toReal := by
  rw [vertexVoronoiMeasure_eq_reference_image P hd]
  congr 2
  ext y
  obtain ⟨u, rfl⟩ := (vertexEquivBoundaryNetCarrier P hd).surjective y
  simp only [mem_image, Finset.mem_coe, mem_vertexBoundaryBall_iff, Metric.mem_closedBall]
  constructor
  · rintro ⟨w, hw, hw_eq⟩
    have hwu : w = u := (vertexEquivBoundaryNetCarrier P hd).injective hw_eq
    subst hwu
    change dist (vertexEquivBoundaryNetCarrier P hd w).1
      (vertexEquivBoundaryNetCarrier P hd v).1 ≤ r
    rw [dist_comm, vertexEquivBoundaryNetCarrier_val, vertexEquivBoundaryNetCarrier_val]
    exact hw
  · intro hy
    refine ⟨u, ?_, rfl⟩
    change dist (vertexEquivBoundaryNetCarrier P hd u).1
      (vertexEquivBoundaryNetCarrier P hd v).1 ≤ r at hy
    rw [dist_comm, vertexEquivBoundaryNetCarrier_val, vertexEquivBoundaryNetCarrier_val] at hy
    exact hy

end VoronoiBallsAndScales

/-! ### 2. Conical Separation Scales, Star Radius & Solid-Angle Minimum -/

section ConicalScales

variable {d : ℕ} (P : ConvexPolytope d)

/-- Minimal normalized vertex solid-angle density $\theta_{\min}(P) := \min_{v \in V} \theta_v$. -/
def minSolidAngleDensity (hd : 3 ≤ d) : ℝ :=
  have : Nonempty P.Vertex := P.instNonemptyVertex
  Finset.univ.inf' Finset.univ_nonempty (vertexSolidAngleDensity P hd)

theorem minSolidAngleDensity_le (hd : 3 ≤ d) (v : P.Vertex) :
    minSolidAngleDensity P hd ≤ vertexSolidAngleDensity P hd v :=
  Finset.inf'_le (vertexSolidAngleDensity P hd) (Finset.mem_univ v)

theorem minSolidAngleDensity_pos (hd : 3 ≤ d) : 0 < minSolidAngleDensity P hd := by
  have : Nonempty P.Vertex := P.instNonemptyVertex
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦
    vertexSolidAngleDensity_pos P hd v

theorem minSolidAngleDensity_le_one (hd : 3 ≤ d) : minSolidAngleDensity P hd ≤ 1 := by
  obtain ⟨v⟩ := P.instNonemptyVertex
  exact (minSolidAngleDensity_le P hd v).trans (vertexSolidAngleDensity_le_one P hd v)

/-- Vertex boundary separation $\delta_V(P) := \min_{u \neq v \in V} d_{\partial P}(u, v) > 0$. -/
def vertexBoundarySep (hd : 2 ≤ d) : ℝ :=
  let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hne : pairs.Nonempty := by
    have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd
    have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  pairs.inf' hne fun p ↦
    dist (vertexBoundaryPoint P (by omega) p.1) (vertexBoundaryPoint P (by omega) p.2)

theorem vertexBoundarySep_pos (hd : 2 ≤ d) : 0 < vertexBoundarySep P hd := by
  unfold vertexBoundarySep
  dsimp only
  rw [Finset.lt_inf'_iff]
  intro p hp
  have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  exact dist_pos.mpr fun h ↦ hp_ne (vertexBoundaryPoint_injective P (Nat.one_le_of_lt hd) h)

theorem vertexBoundarySep_le_dist (hd : 2 ≤ d) {u v : P.Vertex} (huv : u ≠ v) :
    vertexBoundarySep P hd ≤
      dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) := by
  unfold vertexBoundarySep
  dsimp only
  exact Finset.inf'_le
    (fun p : P.Vertex × P.Vertex ↦
      dist (vertexBoundaryPoint P (Nat.one_le_of_lt hd) p.1)
        (vertexBoundaryPoint P (Nat.one_le_of_lt hd) p.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)

/-- Every vertex `v` of a full-dimensional compact convex polytope `P` (`1 ≤ d`) misses at least
one facet `F ∈ P.facets`. -/
theorem inactiveFacets_nonempty (hd : 1 ≤ d) (v : P.Vertex) :
    (P.facets.filter fun F ↦ v ∉ F.vertices).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall : ∀ F ∈ P.facets, v.1 ∈ F.carrier := by
    intro F hF
    by_contra hnot
    have hmem : F ∈ P.facets.filter fun G ↦ v ∉ G.vertices :=
      Finset.mem_filter.mpr ⟨hF, fun hv ↦ hnot ((F.mem_vertices_iff v).mp hv)⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty F hmem
  set c := boundaryCenter P
  have hc_int : c ∈ interior P.carrier := boundaryCenter_mem_interior P
  have hc_ne : c ≠ v.1 := fun hcv ↦ by
    have hv_fr := P.vertex_mem_frontier hd v
    rw [← hcv, frontier] at hv_fr
    exact hv_fr.2 hc_int
  have hnorm_pos : 0 < ‖c - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall v.1).mp P.isBounded
  have hR_nn : 0 ≤ R :=
    (dist_nonneg (x := v.1) (y := v.1)).trans (Metric.mem_closedBall.mp (hR v.2.1))
  let t : ℝ := (R + 1) / ‖c - v.1‖
  have ht_pos : 0 < t := div_pos (by linarith) hnorm_pos
  let y : Euc d := v.1 + t • (c - v.1)
  have hy_mem : y ∈ P.carrier := by
    rw [carrier_eq_inter_facetHalfspaces P hd]
    intro F hF
    have hv_eq := inner_facetNormal_eq_on_facet P F (hall F hF)
    have hs_pos := facetSupport_pos P F
    have hsub : y - c = (1 - t) • (v.1 - c) := by
      dsimp only [y]
      module
    rw [hsub, inner_smul_right, hv_eq]
    nlinarith
  have hy_dist : ‖y - v.1‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hy_mem
  have hy_norm : ‖y - v.1‖ = R + 1 := by
    dsimp only [y, t]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      div_mul_cancel₀ _ hnorm_pos.ne']
  linarith

/-- Conical star radius
$r_{\mathrm{star}}(v) := \min_{F \in \mathcal{F}(P) : v \notin F} \operatorname{dist}(v, F) > 0$. -/
def vertexStarRadius (hd : 1 ≤ d) (v : P.Vertex) : ℝ :=
  (P.facets.filter fun F ↦ v ∉ F.vertices).inf' (inactiveFacets_nonempty P hd v)
    fun F ↦ Metric.infDist v.1 F.carrier

theorem vertexStarRadius_pos (hd : 1 ≤ d) (v : P.Vertex) :
    0 < vertexStarRadius P hd v := by
  unfold vertexStarRadius
  rw [Finset.lt_inf'_iff]
  intro F hF
  have hnot_v : v ∉ F.vertices := (Finset.mem_filter.mp hF).2
  have hnot_c : v.1 ∉ F.carrier := fun hc ↦ hnot_v ((F.mem_vertices_iff v).mpr hc)
  exact (F.isClosed.notMem_iff_infDist_pos F.nonempty).mp hnot_c

theorem vertexStarRadius_le_infDist (hd : 1 ≤ d) (v : P.Vertex) {F : P.Facet}
    (hFP : F ∈ P.facets) (hnot : v.1 ∉ F.carrier) :
    vertexStarRadius P hd v ≤ Metric.infDist v.1 F.carrier := by
  unfold vertexStarRadius
  refine Finset.inf'_le (fun G : P.Facet ↦ Metric.infDist v.1 G.carrier) ?_
  exact Finset.mem_filter.mpr ⟨hFP, fun hv ↦ hnot ((F.mem_vertices_iff v).mp hv)⟩

/-- Global local conical scale
$r_*(P) := \min_{v \in V} \min(\frac{1}{2}\delta_V(P),\, r_{\mathrm{star}}(v)) > 0$. -/
def localConicalScale (hd : 2 ≤ d) : ℝ :=
  have : Nonempty P.Vertex := P.instNonemptyVertex
  Finset.univ.inf' Finset.univ_nonempty fun v ↦
    min (vertexBoundarySep P hd / 2) (vertexStarRadius P (by omega) v)

theorem localConicalScale_pos (hd : 2 ≤ d) : 0 < localConicalScale P hd := by
  have : Nonempty P.Vertex := P.instNonemptyVertex
  unfold localConicalScale
  rw [Finset.lt_inf'_iff]
  intro v _
  exact lt_min (half_pos (vertexBoundarySep_pos P hd))
    (vertexStarRadius_pos P (Nat.one_le_of_lt hd) v)

theorem localConicalScale_le_half_sep (hd : 2 ≤ d) :
    localConicalScale P hd ≤ vertexBoundarySep P hd / 2 := by
  obtain ⟨v⟩ := P.instNonemptyVertex
  exact (Finset.inf'_le _ (Finset.mem_univ v)).trans (min_le_left _ _)

theorem localConicalScale_le_star (hd : 2 ≤ d) (v : P.Vertex) :
    localConicalScale P hd ≤ vertexStarRadius P (by omega) v :=
  (Finset.inf'_le _ (Finset.mem_univ v)).trans (min_le_right _ _)

end ConicalScales

/-! ### 3. Parts (1)–(4) of `MainTheorem C` (`thm:bishop-gromov-polytopal`) -/

section TheoremCParts

variable {d : ℕ} (P : ConvexPolytope d)

/-- Upper Voronoi-cell lifting bound (`eq:voronoi-upper-ball`):
$m_V(B_V^{\partial P}(v, r)) \le \mu(B_{\partial P}(v, r + R_{\partial P}))$. -/
theorem vertexVoronoiMeasure_ball_le_boundaryMeasure (hd : 2 ≤ d) (v : P.Vertex) (r : ℝ) :
    vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r) ≤
      (boundaryMeasure P
        (Metric.closedBall (vertexBoundaryPoint P (by omega) v)
          (r + boundaryVoronoiRadius P (by omega)))).toReal := by
  have hd1 : 1 ≤ d := by omega
  rw [vertexVoronoiMeasure_eq_boundaryMeasure_biUnion P hd1]
  refine ENNReal.toReal_mono (measure_ne_top (boundaryMeasure P) _) (measure_mono ?_)
  intro x hx
  obtain ⟨u, hu_ball, hx_cell⟩ := Set.mem_iUnion₂.mp hx
  have hvu : dist (vertexBoundaryPoint P hd1 v) (vertexBoundaryPoint P hd1 u) ≤ r :=
    (mem_vertexBoundaryBall_iff P hd1 v u r).mp hu_ball
  have hux : dist (vertexBoundaryPoint P hd1 u) x ≤ boundaryVoronoiRadius P hd1 :=
    dist_le_radius_of_mem_vertexVoronoiCell P hd1 hx_cell
  rw [Metric.mem_closedBall, dist_comm]
  exact (dist_triangle _ _ _).trans (add_le_add hvu hux)

/-- Lower Voronoi-cell lifting bound (`eq:voronoi-lower-ball`):
$\mu(B_{\partial P}(v, r - R_{\partial P})) \le m_V(B_V^{\partial P}(v, r))$. -/
theorem boundaryMeasure_le_vertexVoronoiMeasure_ball (hd : 2 ≤ d) (v : P.Vertex) (r : ℝ) :
    (boundaryMeasure P
        (Metric.closedBall (vertexBoundaryPoint P (by omega) v)
          (r - boundaryVoronoiRadius P (by omega)))).toReal ≤
      vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r) := by
  have hd1 : 1 ≤ d := by omega
  rw [vertexVoronoiMeasure_eq_boundaryMeasure_biUnion P hd1]
  refine ENNReal.toReal_mono (measure_ne_top (boundaryMeasure P) _) (measure_mono ?_)
  intro x hx
  have hx_dist : dist x (vertexBoundaryPoint P hd1 v) ≤ r - boundaryVoronoiRadius P hd1 :=
    Metric.mem_closedBall.mp hx
  obtain ⟨u, hu_cell⟩ : ∃ u : P.Vertex, x ∈ vertexVoronoiCell P hd1 u := by
    have hxU : x ∈ ⋃ w : P.Vertex, vertexVoronoiCell P hd1 w := by
      rw [iUnion_vertexVoronoiCell P hd1]
      exact mem_univ x
    exact mem_iUnion.mp hxU
  have hux : dist (vertexBoundaryPoint P hd1 u) x ≤ boundaryVoronoiRadius P hd1 :=
    dist_le_radius_of_mem_vertexVoronoiCell P hd1 hu_cell
  have hvu : dist (vertexBoundaryPoint P hd1 v) (vertexBoundaryPoint P hd1 u) ≤ r := by
    calc dist (vertexBoundaryPoint P hd1 v) (vertexBoundaryPoint P hd1 u)
        ≤ dist (vertexBoundaryPoint P hd1 v) x + dist x (vertexBoundaryPoint P hd1 u) :=
          dist_triangle _ _ _
      _ = dist x (vertexBoundaryPoint P hd1 v) + dist (vertexBoundaryPoint P hd1 u) x := by
          rw [dist_comm (vertexBoundaryPoint P hd1 v) x,
            dist_comm x (vertexBoundaryPoint P hd1 u)]
      _ ≤ (r - boundaryVoronoiRadius P hd1) + boundaryVoronoiRadius P hd1 :=
          add_le_add hx_dist hux
      _ = r := sub_add_cancel _ _
  exact Set.mem_iUnion₂.mpr ⟨u, (mem_vertexBoundaryBall_iff P hd1 v u r).mpr hvu, hu_cell⟩

/-- **`MainTheorem C` Part (1) (`thm:bishop-gromov-polytopal(1)`)**:
$\rho_{\mathrm{vol}}$-free boundary Voronoi ball doubling on $d_{\partial P}$ for all
$r_2 \ge r_1 > R_{\partial P}$, with doubling constant $5^{d-1}$ for $r_1 \ge 2 R_{\partial P}$. -/
theorem thm_bishop_gromov_polytopal_part1 (hd : 3 ≤ d) (v : P.Vertex) :
    (∀ {r₁ r₂ : ℝ}, boundaryVoronoiRadius P (by omega) < r₁ → r₁ ≤ r₂ →
      0 < vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ∧
      vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₂) /
          vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ≤
        ((r₂ + boundaryVoronoiRadius P (by omega)) /
          (r₁ - boundaryVoronoiRadius P (by omega))) ^ (d - 1)) ∧
    (∀ {r₁ : ℝ}, 2 * boundaryVoronoiRadius P (by omega) ≤ r₁ →
      vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v (2 * r₁)) /
          vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ≤
        (5 : ℝ) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hbg_pos, hbg_rel, _⟩ := thm_boundary_bishopGromov P hd
  set R_V := boundaryVoronoiRadius P hd1
  have hR_pos : 0 < R_V := boundaryVoronoiRadius_pos P hd2
  have hmain : ∀ {r₁ r₂ : ℝ}, R_V < r₁ → r₁ ≤ r₂ →
      0 < vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₁) ∧
      vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₂) /
          vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₁) ≤
        ((r₂ + R_V) / (r₁ - R_V)) ^ (d - 1) := by
    intro r₁ r₂ hr₁ hr₁₂
    set v_bd := vertexBoundaryPoint P hd1 v
    have hr_sub_pos : 0 < r₁ - R_V := sub_pos.mpr hr₁
    have hm_low_pos : 0 < (boundaryMeasure P (Metric.closedBall v_bd (r₁ - R_V))).toReal :=
      hbg_pos v_bd hr_sub_pos
    have hlow := boundaryMeasure_le_vertexVoronoiMeasure_ball P hd2 v r₁
    have hupp := vertexVoronoiMeasure_ball_le_boundaryMeasure P hd2 v r₂
    have hm_v1_pos : 0 < vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₁) :=
      hm_low_pos.trans_le hlow
    have hrel := hbg_rel v_bd hr_sub_pos (by linarith : r₁ - R_V ≤ r₂ + R_V)
    refine ⟨hm_v1_pos, ?_⟩
    calc vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₂) /
            vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₁)
        ≤ (boundaryMeasure P (Metric.closedBall v_bd (r₂ + R_V))).toReal /
            vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₁) :=
          div_le_div_of_nonneg_right hupp hm_v1_pos.le
      _ ≤ (boundaryMeasure P (Metric.closedBall v_bd (r₂ + R_V))).toReal /
            (boundaryMeasure P (Metric.closedBall v_bd (r₁ - R_V))).toReal :=
          div_le_div_of_nonneg_left ENNReal.toReal_nonneg hm_low_pos hlow
      _ ≤ ((r₂ + R_V) / (r₁ - R_V)) ^ (d - 1) := hrel
  refine ⟨hmain, fun {r₁} hr₁ ↦ ?_⟩
  have hr₁_gt : R_V < r₁ := by linarith
  have h1 := (hmain hr₁_gt (by linarith : r₁ ≤ 2 * r₁)).2
  have hsub_pos : 0 < r₁ - R_V := sub_pos.mpr hr₁_gt
  have hfive : (2 * r₁ + R_V) / (r₁ - R_V) ≤ 5 :=
    (div_le_iff₀ hsub_pos).mpr (by linarith)
  exact h1.trans (pow_le_pow_left₀ (div_nonneg (by linarith) hsub_pos.le) hfive _)

/-- **`MainTheorem C` Part (2) (`thm:bishop-gromov-polytopal(2)`)**:
$\rho_{\mathrm{vol}}$-free $1$-skeleton path-metric ball doubling on $G(P)$ for all
$r_2 \ge r_1 > \varsigma_{\partial P}(P)\,R_{\partial P}(P)$. -/
theorem thm_bishop_gromov_polytopal_part2 (hd : 3 ≤ d) (v : P.Vertex)
    {r₁ r₂ : ℝ}
    (hr₁ : boundaryStretchFactor P * boundaryVoronoiRadius P (by omega) < r₁)
    (hr₁₂ : r₁ ≤ r₂) :
    0 < vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₁) ∧
      vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₂) /
          vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₁) ≤
        ((r₂ + boundaryVoronoiRadius P (by omega)) /
          (r₁ / boundaryStretchFactor P - boundaryVoronoiRadius P (by omega))) ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set ς := boundaryStretchFactor P
  have hς1 : 1 ≤ ς := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < ς := zero_lt_one.trans_le hς1
  have hr₁_div_gt : boundaryVoronoiRadius P hd1 < r₁ / ς := (lt_div_iff₀ hς_pos).mpr (by linarith)
  have hr₁_div_le : r₁ / ς ≤ r₂ := by
    have hpos_r₁ : 0 < r₁ :=
      (mul_pos hς_pos (boundaryVoronoiRadius_pos P hd2)).trans hr₁
    exact (div_le_self hpos_r₁.le hς1).trans hr₁₂
  have hsub_low : vertexBoundaryBall P hd1 v (r₁ / ς) ⊆ vertexPathBall P v r₁ := by
    intro u hu
    rw [mem_vertexBoundaryBall_iff] at hu
    rw [mem_vertexPathBall_iff]
    calc euclideanSkeletonPathDist P v u
        ≤ ς * dist (vertexBoundaryPoint P hd1 v) (vertexBoundaryPoint P hd1 u) :=
          euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 v u
      _ ≤ ς * (r₁ / ς) := mul_le_mul_of_nonneg_left hu hς_pos.le
      _ = r₁ := mul_div_cancel₀ r₁ hς_pos.ne'
  have hsub_upp : vertexPathBall P v r₂ ⊆ vertexBoundaryBall P hd1 v r₂ := by
    intro u hu
    rw [mem_vertexPathBall_iff] at hu
    rw [mem_vertexBoundaryBall_iff]
    exact (boundaryDist_le_euclideanSkeletonPathDist P hd2 v u).trans hu
  obtain ⟨hpos_b, hrel_b⟩ := (thm_bishop_gromov_polytopal_part1 P hd v).1 hr₁_div_gt hr₁_div_le
  have hm_low := vertexVoronoiMeasure_mono P hd1 hsub_low
  have hm_upp := vertexVoronoiMeasure_mono P hd1 hsub_upp
  have hpos_p1 : 0 < vertexVoronoiMeasure P hd1 (vertexPathBall P v r₁) := hpos_b.trans_le hm_low
  refine ⟨hpos_p1, ?_⟩
  calc vertexVoronoiMeasure P hd1 (vertexPathBall P v r₂) /
          vertexVoronoiMeasure P hd1 (vertexPathBall P v r₁)
      ≤ vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₂) /
          vertexVoronoiMeasure P hd1 (vertexPathBall P v r₁) :=
        div_le_div_of_nonneg_right hm_upp hpos_p1.le
    _ ≤ vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v r₂) /
          vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v (r₁ / ς)) :=
        div_le_div_of_nonneg_left
          (vertexVoronoiMeasure_nonneg P hd1 _) hpos_b hm_low
    _ ≤ ((r₂ + boundaryVoronoiRadius P hd1) /
          (r₁ / ς - boundaryVoronoiRadius P hd1)) ^ (d - 1) := hrel_b

/-- Helper for Part (3): any tangent-cone ray direction `u ∈ sphericalVertexLink P v` stays inside
active facets of `v` up to length `vertexStarRadius P hd1 v`. -/
private theorem tangentCone_ray_mem_activeFacet_up_to_star (hd : 2 ≤ d) (v : P.Vertex)
    {u : Euc d} (hu_cone : u ∈ polytopeTangentCone P v) (hu_norm : ‖u‖ = 1)
    {F₀ : P.Facet} (hF₀ : F₀ ∈ activeFacets P v) (hu_orth : ⟪facetNormal P F₀, u⟫ = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ vertexStarRadius P (by omega) v) :
    v.1 + t • u ∈ F₀.carrier := by
  have hd1 : 1 ≤ d := by omega
  rw [polytopeTangentCone_eq_halfspaces P hd1 v] at hu_cone
  -- Consider `T_u = {s : ℝ | 0 ≤ s ∧ v.1 + s • u ∈ P.carrier}` (`vertexStarRadius ≤ sSup T_u`):
  let T_u : Set ℝ := {s : ℝ | 0 ≤ s ∧ v.1 + s • u ∈ P.carrier}
  have h0_mem : (0 : ℝ) ∈ T_u := ⟨le_rfl, by simpa using v.2.1⟩
  have hT_closed : IsClosed T_u :=
    isClosed_Ici.inter
      (P.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hT_bdd : BddAbove T_u := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall v.1).mp P.isBounded
    refine ⟨R, fun s hs ↦ ?_⟩
    have hd_le := Metric.mem_closedBall.mp (hR hs.2)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
      hu_norm, mul_one] at hd_le
    exact hd_le
  set t_max := sSup T_u
  have ht_max_mem : t_max ∈ T_u := hT_closed.csSup_mem ⟨0, h0_mem⟩ hT_bdd
  -- At `z_* = v.1 + t_max • u`, some inactive facet `G` achieves `⟪n_G, z_* - c⟫ = s_G`:
  have hex_inact : ∃ G ∈ P.facets, G ∉ activeFacets P v ∧
      ⟪facetNormal P G, (v.1 + t_max • u) - boundaryCenter P⟫ = facetSupport P G := by
    by_contra hnone
    push Not at hnone
    let inact := P.facets.filter fun G ↦ G ∉ activeFacets P v
    have hin_ne : inact.Nonempty := by
      obtain ⟨G, hG⟩ := inactiveFacets_nonempty P hd1 v
      exact ⟨G, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG).1, fun ha ↦
        (Finset.mem_filter.mp hG).2
          ((G.mem_vertices_iff v).mpr ((mem_activeFacets_iff P v G).mp ha))⟩⟩
    have hgap : ∀ G ∈ inact,
        0 < facetSupport P G - ⟪facetNormal P G, (v.1 + t_max • u) - boundaryCenter P⟫ := by
      intro G hG
      have hGP := (Finset.mem_filter.mp hG).1
      have hGnot := (Finset.mem_filter.mp hG).2
      have hle := inner_facetNormal_le_on_carrier P G ht_max_mem.2
      exact sub_pos.mpr (lt_of_le_of_ne hle (hnone G hGP hGnot))
    let η : ℝ := (inact.inf' hin_ne fun G ↦
      facetSupport P G - ⟪facetNormal P G, (v.1 + t_max • u) - boundaryCenter P⟫) / 2
    have hη_pos : 0 < η := half_pos ((Finset.lt_inf'_iff hin_ne).mpr hgap)
    have hmem_add : t_max + η ∈ T_u := by
      refine ⟨by linarith [ht_max_mem.1], ?_⟩
      rw [carrier_eq_inter_facetHalfspaces P hd1]
      intro G hGP
      by_cases hGa : G ∈ activeFacets P v
      · have hv_eq := inner_facetNormal_eq_on_facet P G ((mem_activeFacets_iff P v G).mp hGa)
        have hsub : (v.1 + (t_max + η) • u) - boundaryCenter P =
            (v.1 - boundaryCenter P) + (t_max + η) • u := by abel
        rw [hsub, inner_add_right, hv_eq, inner_smul_right]
        nlinarith [hu_cone G hGa, ht_max_mem.1]
      · have hGin : G ∈ inact := Finset.mem_filter.mpr ⟨hGP, hGa⟩
        have hη_le : 2 * η ≤
            facetSupport P G - ⟪facetNormal P G, (v.1 + t_max • u) - boundaryCenter P⟫ := by
          dsimp only [η]
          linarith [Finset.inf'_le (fun H : P.Facet ↦
            facetSupport P H - ⟪facetNormal P H, (v.1 + t_max • u) - boundaryCenter P⟫) hGin]
        have hsub : (v.1 + (t_max + η) • u) - boundaryCenter P =
            ((v.1 + t_max • u) - boundaryCenter P) + η • u := by module
        have hin_u : ⟪facetNormal P G, η • u⟫ ≤ η := by
          rw [inner_smul_right]
          have h1 : ⟪facetNormal P G, u⟫ ≤ 1 := by
            calc ⟪facetNormal P G, u⟫ ≤ ‖facetNormal P G‖ * ‖u‖ := real_inner_le_norm _ _
              _ = 1 := by rw [norm_facetNormal, hu_norm, mul_one]
          nlinarith
        rw [hsub, inner_add_right]
        linarith
    have hle_sup : t_max + η ≤ t_max := le_csSup hT_bdd hmem_add
    linarith
  obtain ⟨G₁, hG₁P, hG₁_not, hG₁_eq⟩ := hex_inact
  have hG₁_not_v : v.1 ∉ G₁.carrier := fun hvG ↦
    hG₁_not ((mem_activeFacets_iff P v G₁).mpr hvG)
  -- `z_* = v.1 + t_max • u` lies on `G₁`, since `G₁` is exposed by `facetNormal P G₁`:
  have hz_mem_G₁ : v.1 + t_max • u ∈ G₁.carrier := by
    obtain ⟨y₀, hy₀⟩ := G₁.nonempty
    have hu_n1 : ‖facetNormal P G₁‖ = 1 := norm_facetNormal P G₁
    have hu_ne : facetNormal P G₁ ≠ 0 := fun h ↦ by simp [h] at hu_n1
    have hvspan_le : vectorSpan ℝ G₁.carrier ≤ (ℝ ∙ facetNormal P G₁)ᗮ := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub]
      have hz1 := inner_facetNormal_eq_on_facet P G₁ hz
      have hy01 := inner_facetNormal_eq_on_facet P G₁ hy₀
      have hsub : z - y₀ = (z - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
      rw [hsub, inner_sub_right, hz1, hy01, sub_self]
    have hdim1 : finrank ℝ (vectorSpan ℝ G₁.carrier) = d - 1 := by
      have := G₁.finrank_add_one; omega
    have hdim2 : finrank ℝ (ℝ ∙ facetNormal P G₁)ᗮ = d - 1 := by
      have h1 := (ℝ ∙ facetNormal P G₁).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h1
      omega
    have hvspan_eq : vectorSpan ℝ G₁.carrier = (ℝ ∙ facetNormal P G₁)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hvspan_le (hdim1.trans hdim2.symm)
    have hdiff_orth : (v.1 + t_max • u) -ᵥ y₀ ∈ (affineSpan ℝ G₁.carrier).direction := by
      rw [direction_affineSpan, hvspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_right,
        vsub_eq_sub]
      have hy01 := inner_facetNormal_eq_on_facet P G₁ hy₀
      have hsub : (v.1 + t_max • u) - y₀ =
          ((v.1 + t_max • u) - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
      rw [hsub, inner_sub_right, hG₁_eq, hy01, sub_self]
    have hz_aff : v.1 + t_max • u ∈ affineSpan ℝ G₁.carrier := by
      have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdiff_orth
        (subset_affineSpan ℝ G₁.carrier hy₀)
      rwa [vsub_vadd] at hvadd
    obtain ⟨ℓ, hℓ⟩ := G₁.isExposed G₁.nonempty
    have hy₀_mem : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
    have hℓ_on : Set.EqOn ℓ.toLinearMap.toAffineMap
        (AffineMap.const ℝ (Euc d) (ℓ y₀)) G₁.carrier := fun z hz ↦ by
      have hz_mem : z ∈ {x ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ x} := hℓ ▸ hz
      exact le_antisymm (hy₀_mem.2 z hz_mem.1) (hz_mem.2 y₀ hy₀_mem.1)
    have hℓ_z : ℓ (v.1 + t_max • u) = ℓ y₀ := AffineMap.eqOn_affineSpan hℓ_on hz_aff
    rw [hℓ]
    exact ⟨ht_max_mem.2, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_z.symm⟩
  have hstar_le_tmax : vertexStarRadius P hd1 v ≤ t_max := by
    calc vertexStarRadius P hd1 v
        ≤ Metric.infDist v.1 G₁.carrier := vertexStarRadius_le_infDist P hd1 v hG₁P hG₁_not_v
      _ ≤ dist v.1 (v.1 + t_max • u) := Metric.infDist_le_dist_of_mem hz_mem_G₁
      _ = t_max := by
          rw [dist_eq_norm, show v.1 - (v.1 + t_max • u) = -(t_max • u) by abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_max_mem.1, hu_norm, mul_one]
  have ht_le_tmax : t ≤ t_max := ht_le.trans hstar_le_tmax
  -- By convexity of `P.carrier`, `v.1 + t • u ∈ P.carrier`, and `⟪n_{F₀}, u⟫ = 0` gives `∈ F₀`:
  have hy_P : v.1 + t • u ∈ P.carrier := by
    rcases eq_or_lt_of_le ht_max_mem.1 with ht0' | ht_pos
    · have ht_zero : t = 0 := le_antisymm (ht_le_tmax.trans ht0'.symm.le) ht0
      subst ht_zero
      simpa using v.2.1
    · set α := t / t_max
      have hα0 : 0 ≤ α := div_nonneg ht0 ht_pos.le
      have hα1 : α ≤ 1 := (div_le_one ht_pos).mpr ht_le_tmax
      have hcomb : v.1 + t • u = (1 - α) • v.1 + α • (v.1 + t_max • u) := by
        dsimp only [α]
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
        module
      rw [hcomb]
      exact P.convex v.2.1 ht_max_mem.2 (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
  -- Same exposed-face characterization on `F₀`:
  have hv_F₀ : v.1 ∈ F₀.carrier := (mem_activeFacets_iff P v F₀).mp hF₀
  obtain ⟨y₀, hy₀⟩ := F₀.nonempty
  have hu0_n1 : ‖facetNormal P F₀‖ = 1 := norm_facetNormal P F₀
  have hu0_ne : facetNormal P F₀ ≠ 0 := fun h ↦ by simp [h] at hu0_n1
  have hvspan_le : vectorSpan ℝ F₀.carrier ≤ (ℝ ∙ facetNormal P F₀)ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub]
    have hz1 := inner_facetNormal_eq_on_facet P F₀ hz
    have hy01 := inner_facetNormal_eq_on_facet P F₀ hy₀
    have hsub : z - y₀ = (z - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
    rw [hsub, inner_sub_right, hz1, hy01, sub_self]
  have hdim1 : finrank ℝ (vectorSpan ℝ F₀.carrier) = d - 1 := by
    have := F₀.finrank_add_one; omega
  have hdim2 : finrank ℝ (ℝ ∙ facetNormal P F₀)ᗮ = d - 1 := by
    have h1 := (ℝ ∙ facetNormal P F₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0_ne, finrank_euclideanSpace_fin] at h1
    omega
  have hvspan_eq : vectorSpan ℝ F₀.carrier = (ℝ ∙ facetNormal P F₀)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hvspan_le (hdim1.trans hdim2.symm)
  have hdiff_orth : (v.1 + t • u) -ᵥ v.1 ∈ (affineSpan ℝ F₀.carrier).direction := by
    rw [direction_affineSpan, hvspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_right,
      vsub_eq_sub, add_sub_cancel_left, inner_smul_right, hu_orth, mul_zero]
  have hy_aff : v.1 + t • u ∈ affineSpan ℝ F₀.carrier := by
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdiff_orth
      (subset_affineSpan ℝ F₀.carrier hv_F₀)
    rwa [vsub_vadd] at hvadd
  obtain ⟨ℓ, hℓ⟩ := F₀.isExposed F₀.nonempty
  have hv_mem : v.1 ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hv_F₀
  have hℓ_on : Set.EqOn ℓ.toLinearMap.toAffineMap
      (AffineMap.const ℝ (Euc d) (ℓ v.1)) F₀.carrier := fun z hz ↦ by
    have hz_mem : z ∈ {x ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ x} := hℓ ▸ hz
    exact le_antisymm (hv_mem.2 z hz_mem.1) (hz_mem.2 v.1 hv_mem.1)
  have hℓ_y : ℓ (v.1 + t • u) = ℓ v.1 := AffineMap.eqOn_affineSpan hℓ_on hy_aff
  rw [hℓ]
  exact ⟨hy_P, fun w hw ↦ (hv_mem.2 w hw).trans_eq hℓ_y.symm⟩

/-- Exact conical ball identity (`eq:exact-conical-ball`) up to `vertexStarRadius P hd1 v`:
for all $0 < r \le r_{\mathrm{star}}(v)$,
$\mathcal{H}^{d-1}(B_{\partial P}(v, r)) = \omega_{d-1}\,\theta_v\,r^{d-1}$. -/
theorem exact_conical_ball_up_to_star (hd : 3 ≤ d) (v : P.Vertex)
    {r : ℝ} (hr0 : 0 < r) (hr_le : r ≤ vertexStarRadius P (by omega) v) :
    (boundaryHausdorffMeasure P
        (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r)).toReal =
      unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  -- Upper bound holds for all `r > 0` by `thm_boundary_bishopGromov_vertex_cone`:
  have hupp : (boundaryHausdorffMeasure P
      (Metric.closedBall (vertexBoundaryPoint P hd1 v) r)).toReal ≤
      unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1) := by
    rw [unitBallVolume_mul_vertexSolidAngleDensity P hd v]
    exact (thm_boundary_bishopGromov_vertex_cone P hd v hr0).1
  apply le_antisymm hupp
  -- Obtain a small exact radius `s₀` from `lem_exact_conical_ball` and dilate by `λ = r / s₁ ≥ 1`:
  obtain ⟨s₀, hs₀_pos, hs₀_eq⟩ := lem_exact_conical_ball P hd v
  set s₁ := min r (min s₀ (vertexStarRadius P hd1 v / 2))
  have hstar_pos : 0 < vertexStarRadius P hd1 v := vertexStarRadius_pos P hd1 v
  have hs₁_pos : 0 < s₁ := lt_min hr0 (lt_min hs₀_pos (half_pos hstar_pos))
  have hs₁_le_r : s₁ ≤ r := min_le_left _ _
  have hs₁_le_s₀ : s₁ ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁_lt_star : s₁ < vertexStarRadius P hd1 v :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hstar_pos)
  have hs₁_vol := hs₀_eq hs₁_pos hs₁_le_s₀
  set lam := r / s₁
  have hlam_pos : 0 < lam := div_pos hr0 hs₁_pos
  set v_bd := vertexBoundaryPoint P hd1 v
  let Φ : Euc d → Euc d := fun y ↦ v.1 + lam • (y - v.1)
  -- Show `Φ '' (val '' closedBall v_bd s₁) ⊆ val '' closedBall v_bd r`:
  have himg_sub : Φ '' (BoundaryPoint.val '' Metric.closedBall v_bd s₁) ⊆
      BoundaryPoint.val '' Metric.closedBall v_bd r := by
    rintro _ ⟨_, ⟨x, hx_cb, rfl⟩, rfl⟩
    by_cases hxv : x = v_bd
    · subst hxv
      refine ⟨v_bd, Metric.mem_closedBall_self hr0.le, ?_⟩
      change v.1 = v.1 + lam • (v.1 - v.1)
      simp
    · have hval_ne : x.val ≠ v.1 := fun h ↦ hxv (BoundaryPoint.ext h)
      have hnorm_pos : 0 < ‖x.val - v.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hval_ne)
      have hx_dist : dist x v_bd ≤ s₁ := Metric.mem_closedBall.mp hx_cb
      have hnorm_le_s₁ : ‖x.val - v.1‖ ≤ s₁ := by
        have h1 := (BoundaryPoint.lipschitzWith_one_val P).dist_le_mul x v_bd
        rw [NNReal.coe_one, one_mul] at h1
        simpa [v_bd, vertexBoundaryPoint, dist_eq_norm] using h1.trans hx_dist
      -- Every `x ∈ closedBall v_bd s₁` lies in an active facet `F₀ ∈ activeFacets P v`:
      obtain ⟨F₀, hF₀P, hxF₀⟩ := Set.mem_iUnion₂.mp
        (P.frontier_eq_biUnion_facets ▸ x.mem_frontier)
      have hF₀_act : F₀ ∈ activeFacets P v := by
        by_contra hnot
        have hv_not : v.1 ∉ F₀.carrier := fun hvF ↦
          hnot ((mem_activeFacets_iff P v F₀).mpr hvF)
        have h1 : vertexStarRadius P hd1 v ≤ Metric.infDist v.1 F₀.carrier :=
          vertexStarRadius_le_infDist P hd1 v hF₀P hv_not
        have h2 : Metric.infDist v.1 F₀.carrier ≤ ‖x.val - v.1‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem hxF₀
        linarith
      set u : Euc d := ‖x.val - v.1‖⁻¹ • (x.val - v.1)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_cone : u ∈ polytopeTangentCone P v := by
        refine subset_closure (Set.mem_iUnion₂.mpr ⟨‖x.val - v.1‖⁻¹, inv_pos.mpr hnorm_pos,
          x.val, P.isClosed.frontier_subset x.mem_frontier, rfl⟩)
      have hu_orth : ⟪facetNormal P F₀, u⟫ = 0 := by
        dsimp only [u]
        rw [inner_smul_right]
        have h1 := inner_facetNormal_eq_on_facet P F₀ hxF₀
        have h2 := inner_facetNormal_eq_on_facet P F₀ ((mem_activeFacets_iff P v F₀).mp hF₀_act)
        have hsub : x.val - v.1 = (x.val - boundaryCenter P) - (v.1 - boundaryCenter P) := by abel
        rw [hsub, inner_sub_right, h1, h2, sub_self, mul_zero]
      set t := lam * ‖x.val - v.1‖
      have ht0 : 0 ≤ t := mul_nonneg hlam_pos.le hnorm_pos.le
      have ht_le_r : t ≤ r := by
        calc lam * ‖x.val - v.1‖ ≤ lam * s₁ := mul_le_mul_of_nonneg_left hnorm_le_s₁ hlam_pos.le
          _ = r := div_mul_cancel₀ r hs₁_pos.ne'
      have hy_F₀ : v.1 + t • u ∈ F₀.carrier :=
        tangentCone_ray_mem_activeFacet_up_to_star P hd2 v hu_cone hu_norm hF₀_act hu_orth
          ht0 (ht_le_r.trans hr_le)
      have hΦ_eq : Φ x.val = v.1 + t • u := by
        dsimp only [Φ, t, u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
      have hy_F₀_Φ : Φ x.val ∈ F₀.carrier := hΦ_eq.symm ▸ hy_F₀
      let y_bd : BoundaryPoint P := ⟨Φ x.val, F₀.subset_frontier hy_F₀_Φ⟩
      have hy_dist : dist y_bd v_bd ≤ r := by
        have hd_eq := facet_segment_boundaryDist_eq_norm P hd2 F₀ (x := y_bd) (y := v_bd)
          hy_F₀_Φ ((mem_activeFacets_iff P v F₀).mp hF₀_act)
        change dist y_bd v_bd = ‖Φ x.val - v.1‖ at hd_eq
        rw [hd_eq, hΦ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
          hu_norm, mul_one]
        exact ht_le_r
      exact ⟨y_bd, Metric.mem_closedBall.mpr hy_dist, rfl⟩
  -- Scale `(d - 1)`-Hausdorff measure in `Euc d` under the homothety `Φ`:
  have hΦ_scale : ∀ S : Set (Euc d),
      (μHE[d - 1] : Measure (Euc d)) (Φ '' S) =
        ENNReal.ofReal (lam ^ (d - 1)) * (μHE[d - 1] : Measure (Euc d)) S := by
    intro S
    have hcomp : Φ '' S =
        (fun z : Euc d ↦ v.1 + z) '' (lam • ((fun z : Euc d ↦ -v.1 + z) '' S)) := by
      ext z
      simp only [Φ, mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨lam • (-v.1 + y), ⟨-v.1 + y, ⟨y, hy, rfl⟩, rfl⟩, by rw [sub_eq_neg_add]⟩
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, by rw [sub_eq_neg_add]⟩
    rw [hcomp,
      (isometry_add_left v.1).euclideanHausdorffMeasure_image,
      TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (d - 1),
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.hausdorffMeasure_smul₀ (d := ((d - 1 : ℕ) : ℝ)) (by positivity) hlam_pos.ne',
      (isometry_add_left (-v.1)).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)),
      ENNReal.smul_def, smul_eq_mul, NNReal.rpow_natCast, ENNReal.coe_pow,
      Real.nnNorm_of_nonneg hlam_pos.le, ← ENNReal.ofReal_eq_coe_nnreal hlam_pos.le,
      ← ENNReal.ofReal_pow hlam_pos.le]
    ring
  have hmeas_ge :
      ENNReal.ofReal (lam ^ (d - 1)) *
          boundaryHausdorffMeasure P (Metric.closedBall v_bd s₁) ≤
        boundaryHausdorffMeasure P (Metric.closedBall v_bd r) := by
    rw [boundaryHausdorffMeasure_apply_eq_euc P hd2 (Metric.closedBall v_bd s₁),
      boundaryHausdorffMeasure_apply_eq_euc P hd2 (Metric.closedBall v_bd r),
      ← hΦ_scale]
    exact measure_mono himg_sub
  have hfin_r : boundaryHausdorffMeasure P (Metric.closedBall v_bd r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
  have hreal := ENNReal.toReal_mono hfin_r hmeas_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam_pos.le _), hs₁_vol] at hreal
  refine le_trans (le_of_eq ?_) hreal
  symm
  dsimp only [lam]
  rw [div_pow]
  field_simp [hs₁_pos.ne']

/-- **`MainTheorem C` Part (3) (`thm:bishop-gromov-polytopal(3)`)**:
exact conical ball formula on $(0, \min(\frac{1}{2}\delta_V, r_{\mathrm{star}}(v))]$ with
$\theta_v \in (0, 1]$, Voronoi cell-mass lower bound
$\mu_{\min}\,\mathcal{H}^{d-1}(\partial P) \ge \omega_{d-1}\,\theta_{\min}\,r_*^{d-1}$, and
solid-angle-dependent combinatorial ball upper bounds. -/
theorem thm_bishop_gromov_polytopal_part3 (hd : 3 ≤ d) (v : P.Vertex) :
    (0 < vertexSolidAngleDensity P hd v ∧ vertexSolidAngleDensity P hd v ≤ 1) ∧
    (∀ {r : ℝ}, 0 < r →
      r ≤ min (vertexBoundarySep P (by omega) / 2) (vertexStarRadius P (by omega) v) →
      (boundaryHausdorffMeasure P
          (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r)).toReal =
        unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1)) ∧
    unitBallVolume (d - 1) * minSolidAngleDensity P hd *
        (localConicalScale P (by omega)) ^ (d - 1) ≤
      minVoronoiMass P (by omega) * (boundaryArea P).toReal ∧
    (∀ k : ℕ,
      ((vertexCombBall P v k).card : ℝ) ≤
        (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
          (minVoronoiMass P (by omega) * (boundaryArea P).toReal)) *
          (maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) ^ (d - 1) ∧
      (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
          (minVoronoiMass P (by omega) * (boundaryArea P).toReal)) *
          (maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) ^ (d - 1) ≤
        (vertexSolidAngleDensity P hd v / minSolidAngleDensity P hd) *
          ((maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) /
            localConicalScale P (by omega)) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hθ_pos : 0 < vertexSolidAngleDensity P hd v := vertexSolidAngleDensity_pos P hd v
  have hθ_le1 : vertexSolidAngleDensity P hd v ≤ 1 := vertexSolidAngleDensity_le_one P hd v
  have hconical : ∀ {r : ℝ}, 0 < r →
      r ≤ min (vertexBoundarySep P hd2 / 2) (vertexStarRadius P hd1 v) →
      (boundaryHausdorffMeasure P
          (Metric.closedBall (vertexBoundaryPoint P hd1 v) r)).toReal =
        unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1) :=
    fun {_} hr0 hr_le ↦ exact_conical_ball_up_to_star P hd v hr0 (hr_le.trans (min_le_right _ _))
  -- Cell-mass lower bound `eq:cell-mass-lower` via `s_n = r_* * (n + 1) / (n + 2) ↑ r_*`:
  set r_s := localConicalScale P hd2
  have hr_s_pos : 0 < r_s := localConicalScale_pos P hd2
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  have hcell_lb_vertex : ∀ w : P.Vertex,
      unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1) ≤
        vertexVoronoiMass P hd1 w * (boundaryArea P).toReal := by
    intro w
    have hmass_area : vertexVoronoiMass P hd1 w * (boundaryArea P).toReal =
        (boundaryHausdorffMeasure P (vertexVoronoiCell P hd1 w)).toReal := by
      unfold vertexVoronoiMass
      rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      field_simp [hA_pos.ne']
    rw [hmass_area]
    let s_seq : ℕ → ℝ := fun n ↦ r_s * (((n : ℝ) + 1) / ((n : ℝ) + 2))
    have hstep : ∀ n : ℕ,
        unitBallVolume (d - 1) * minSolidAngleDensity P hd * (s_seq n) ^ (d - 1) ≤
          (boundaryHausdorffMeasure P (vertexVoronoiCell P hd1 w)).toReal := by
      intro n
      have hs0 : 0 < s_seq n := by dsimp only [s_seq]; positivity
      have hs_lt : s_seq n < r_s := by
        dsimp only [s_seq]
        have hq : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      have hcb_sub : Metric.closedBall (vertexBoundaryPoint P hd1 w) (s_seq n) ⊆
          vertexVoronoiCell P hd1 w := by
        intro x hx
        have hxw : dist x (vertexBoundaryPoint P hd1 w) ≤ s_seq n := Metric.mem_closedBall.mp hx
        have hlt_sep : s_seq n < vertexBoundarySep P hd2 / 2 :=
          hs_lt.trans_le (localConicalScale_le_half_sep P hd2)
        have hstrict : ∀ j : Fin (Fintype.card P.Vertex),
            j ≠ Fintype.equivFin P.Vertex w →
            dist x (vertexBoundaryEmbedding P hd1 (Fintype.equivFin P.Vertex w)) <
              dist x (vertexBoundaryEmbedding P hd1 j) := by
          intro j hj
          set u := (Fintype.equivFin P.Vertex).symm j
          have huw : u ≠ w := fun h ↦ hj (by subst h; simp [u])
          have hsep := vertexBoundarySep_le_dist P hd2 huw.symm
          have htri := dist_triangle (vertexBoundaryPoint P hd1 w) x
            (vertexBoundaryPoint P hd1 u)
          rw [dist_comm (vertexBoundaryPoint P hd1 w) x] at htri
          rw [vertexBoundaryEmbedding_equivFin]
          change dist x (vertexBoundaryPoint P hd1 w) < dist x (vertexBoundaryPoint P hd1 u)
          linarith
        refine ⟨fun j ↦ ?_, fun j hj ↦ hstrict j hj.ne⟩
        by_cases hj : j = Fintype.equivFin P.Vertex w
        · subst hj; exact le_rfl
        · exact (hstrict j hj).le
      have hfin_cell : boundaryHausdorffMeasure P (vertexVoronoiCell P hd1 w) ≠ ∞ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) (boundaryArea_lt_top P hd2)).ne
      have hmono := ENNReal.toReal_mono hfin_cell (measure_mono hcb_sub)
      have heq_s := exact_conical_ball_up_to_star P hd w hs0
        (hs_lt.le.trans (localConicalScale_le_star P hd2 w))
      rw [heq_s] at hmono
      have hmin_le : unitBallVolume (d - 1) * minSolidAngleDensity P hd * (s_seq n) ^ (d - 1) ≤
          unitBallVolume (d - 1) * vertexSolidAngleDensity P hd w * (s_seq n) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (minSolidAngleDensity_le P hd w)
            (unitBallVolume_pos (d - 1)).le)
          (pow_nonneg hs0.le _)
      exact hmin_le.trans hmono
    have hs_tend : Tendsto s_seq atTop (𝓝 r_s) := by
      have hq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 - 1 / (((n : ℝ) + 1) + 1) := by
          ext n
          field_simp [(by positivity : (n : ℝ) + 2 ≠ 0),
            (by positivity : ((n : ℝ) + 1) + 1 ≠ 0)]
          ring
        rw [heq]
        have h0 : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) + 1)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              dsimp only [Function.comp_apply]; push_cast; rfl
        simpa using tendsto_const_nhds.sub h0
      simpa using hq.const_mul r_s
    have htend_lhs : Tendsto
        (fun n : ℕ ↦ unitBallVolume (d - 1) * minSolidAngleDensity P hd * (s_seq n) ^ (d - 1))
        atTop (𝓝 (unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1))) :=
      (hs_tend.pow (d - 1)).const_mul _
    exact le_of_tendsto_of_tendsto htend_lhs tendsto_const_nhds (Eventually.of_forall hstep)
  have hcell_lb : unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1) ≤
      minVoronoiMass P hd1 * (boundaryArea P).toReal := by
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (vertexVoronoiMass P hd1)
    change minVoronoiMass P hd1 = vertexVoronoiMass P hd1 w₀ at hw₀
    rw [hw₀]
    exact hcell_lb_vertex w₀
  -- Combinatorial ball upper bounds `eq:abs-comb-ball`:
  refine ⟨⟨hθ_pos, hθ_le1⟩, hconical, hcell_lb, fun k ↦ ?_⟩
  have hsub_comb : vertexCombBall P v k ⊆
      vertexBoundaryBall P hd1 v (maxEdgeLength P * (k : ℝ)) := by
    have hwalk_le : ∀ {a b : P.Vertex} (p : P.oneSkeleton.Walk a b),
        euclideanWalkLen P p ≤ maxEdgeLength P * (p.length : ℝ) := by
      intro a b p
      induction p with
      | nil => simp [euclideanWalkLen]
      | @cons x y z hadj q ih =>
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, euclideanWalkLen]
        linarith [edge_le_maxEdgeLength P hadj]
    intro u hu
    rw [mem_vertexCombBall_iff] at hu
    rw [mem_vertexBoundaryBall_iff]
    obtain ⟨w, hw_len⟩ := (P.oneSkeleton_connected v u).exists_walk_length_eq_dist
    have hlen_le : (w.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hw_len.trans_le hu)
    exact (boundaryDist_le_euclideanWalkLen P hd2 w).trans
      ((hwalk_le w).trans (mul_le_mul_of_nonneg_left hlen_le (maxEdgeLength_pos P hd1).le))
  set ρ := maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P hd1
  have hρ_pos : 0 < ρ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (maxEdgeLength_pos P hd1).le (Nat.cast_nonneg k))
      (boundaryVoronoiRadius_pos P hd2)
  have hμ_min_pos : 0 < minVoronoiMass P hd1 := minVoronoiMass_pos P hd2
  have hden_pos : 0 < minVoronoiMass P hd1 * (boundaryArea P).toReal := mul_pos hμ_min_pos hA_pos
  have hcard_mul : minVoronoiMass P hd1 * ((vertexCombBall P v k).card : ℝ) ≤
      (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v / (boundaryArea P).toReal) *
        ρ ^ (d - 1) := by
    calc minVoronoiMass P hd1 * ((vertexCombBall P v k).card : ℝ)
        ≤ vertexVoronoiMeasure P hd1 (vertexCombBall P v k) :=
          minVoronoiMass_mul_card_le P hd1 _
      _ ≤ vertexVoronoiMeasure P hd1 (vertexBoundaryBall P hd1 v (maxEdgeLength P * (k : ℝ))) :=
          vertexVoronoiMeasure_mono P hd1 hsub_comb
      _ ≤ (boundaryMeasure P (Metric.closedBall (vertexBoundaryPoint P hd1 v) ρ)).toReal :=
          vertexVoronoiMeasure_ball_le_boundaryMeasure P hd2 v (maxEdgeLength P * (k : ℝ))
      _ = (boundaryArea P).toReal⁻¹ *
            (boundaryHausdorffMeasure P
              (Metric.closedBall (vertexBoundaryPoint P hd1 v) ρ)).toReal := by
          rw [boundaryMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      _ ≤ (boundaryArea P).toReal⁻¹ *
            (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * ρ ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hA_pos.le)
          rw [unitBallVolume_mul_vertexSolidAngleDensity P hd v]
          exact (thm_boundary_bishopGromov_vertex_cone P hd v hρ_pos).1
      _ = (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v / (boundaryArea P).toReal) *
            ρ ^ (d - 1) := by ring
  have hcomb1 : ((vertexCombBall P v k).card : ℝ) ≤
      (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
        (minVoronoiMass P hd1 * (boundaryArea P).toReal)) * ρ ^ (d - 1) := by
    rw [← le_div_iff₀' hμ_min_pos] at hcard_mul
    refine hcard_mul.trans_eq ?_
    field_simp [hμ_min_pos.ne', hA_pos.ne']
  have hθ_min_pos : 0 < minSolidAngleDensity P hd := minSolidAngleDensity_pos P hd
  have hω_pos : 0 < unitBallVolume (d - 1) := unitBallVolume_pos (d - 1)
  have hlb_pos : 0 < unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1) :=
    mul_pos (mul_pos hω_pos hθ_min_pos) (pow_pos hr_s_pos _)
  have hcomb2 : (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
        (minVoronoiMass P hd1 * (boundaryArea P).toReal)) * ρ ^ (d - 1) ≤
      (vertexSolidAngleDensity P hd v / minSolidAngleDensity P hd) * (ρ / r_s) ^ (d - 1) := by
    have hdiv_le : unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
          (minVoronoiMass P hd1 * (boundaryArea P).toReal) ≤
        unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
          (unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg hω_pos.le hθ_pos.le) hlb_pos hcell_lb
    calc (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
            (minVoronoiMass P hd1 * (boundaryArea P).toReal)) * ρ ^ (d - 1)
        ≤ (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
            (unitBallVolume (d - 1) * minSolidAngleDensity P hd * r_s ^ (d - 1))) * ρ ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hρ_pos.le _)
      _ = (vertexSolidAngleDensity P hd v / minSolidAngleDensity P hd) * (ρ / r_s) ^ (d - 1) := by
          rw [div_pow]
          field_simp [hω_pos.ne', hθ_min_pos.ne', (pow_pos hr_s_pos (d - 1)).ne']
  exact ⟨hcomb1, hcomb2⟩

/-- **`MainTheorem C` Part (4) (`thm:bishop-gromov-polytopal(4)`)**:
$\rho_{\mathrm{vol}}$-dependent relative combinatorial vertex-ball doubling on $G(P)$ for all
integers $k_2 \ge k_1 > \varsigma_{\partial P}(P)\,R_{\partial P}(P) / \ell_{\min}$. -/
theorem thm_bishop_gromov_polytopal_part4 (hd : 3 ≤ d) (v : P.Vertex)
    {k₁ k₂ : ℕ}
    (hk₁ : boundaryStretchFactor P * boundaryVoronoiRadius P (by omega) / minEdgeLength P <
      (k₁ : ℝ))
    (hk₁₂ : k₁ ≤ k₂) :
    0 < (vertexCombBall P v k₁).card ∧
      ((vertexCombBall P v k₂).card : ℝ) / ((vertexCombBall P v k₁).card : ℝ) ≤
        voronoiMassRatio P (by omega) *
          ((maxEdgeLength P * (k₂ : ℝ) + boundaryVoronoiRadius P (by omega)) /
            (minEdgeLength P * (k₁ : ℝ) / boundaryStretchFactor P -
              boundaryVoronoiRadius P (by omega))) ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hl_min_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hl_le_L : minEdgeLength P ≤ maxEdgeLength P := minEdgeLength_le_maxEdgeLength P hd1
  have hr₁_gt : boundaryStretchFactor P * boundaryVoronoiRadius P hd1 <
      minEdgeLength P * (k₁ : ℝ) := by
    have hmul := (div_lt_iff₀ hl_min_pos).mp hk₁
    linarith
  have hr₁₂ : minEdgeLength P * (k₁ : ℝ) ≤ maxEdgeLength P * (k₂ : ℝ) := by
    have hk_real : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁₂
    calc minEdgeLength P * (k₁ : ℝ)
        ≤ maxEdgeLength P * (k₁ : ℝ) := mul_le_mul_of_nonneg_right hl_le_L (Nat.cast_nonneg k₁)
      _ ≤ maxEdgeLength P * (k₂ : ℝ) :=
          mul_le_mul_of_nonneg_left hk_real (maxEdgeLength_pos P hd1).le
  have hsub_upp : vertexCombBall P v k₂ ⊆ vertexPathBall P v (maxEdgeLength P * (k₂ : ℝ)) := by
    have hwalk_le : ∀ {a b : P.Vertex} (p : P.oneSkeleton.Walk a b),
        euclideanWalkLen P p ≤ maxEdgeLength P * (p.length : ℝ) := by
      intro a b p
      induction p with
      | nil => simp [euclideanWalkLen]
      | @cons x y z hadj q ih =>
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, euclideanWalkLen]
        linarith [edge_le_maxEdgeLength P hadj]
    intro u hu
    rw [mem_vertexCombBall_iff] at hu
    rw [mem_vertexPathBall_iff]
    obtain ⟨w, hw_len⟩ := (P.oneSkeleton_connected v u).exists_walk_length_eq_dist
    exact (euclideanSkeletonPathDist_le_walk P w).trans
      ((hwalk_le w).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (hw_len.trans_le hu))
          (maxEdgeLength_pos P hd1).le))
  have hsub_low : vertexPathBall P v (minEdgeLength P * (k₁ : ℝ)) ⊆ vertexCombBall P v k₁ := by
    intro u hu
    rw [mem_vertexPathBall_iff] at hu
    rw [mem_vertexCombBall_iff]
    obtain ⟨w, _, hw_eq⟩ := exists_isPath_euclideanWalkLen_eq P v u
    have hmin_len : minEdgeLength P * (w.length : ℝ) ≤ minEdgeLength P * (k₁ : ℝ) :=
      (minEdgeLength_mul_length_le_euclideanWalkLen P w).trans (hw_eq.trans_le hu)
    have hlen_real : (w.length : ℝ) ≤ (k₁ : ℝ) :=
      le_of_mul_le_mul_left hmin_len hl_min_pos
    have hlen_nat : w.length ≤ k₁ := by exact_mod_cast hlen_real
    exact (SimpleGraph.dist_le w).trans hlen_nat
  have hcard1_pos : 0 < (vertexCombBall P v k₁).card :=
    Finset.card_pos.mpr ⟨v, self_mem_vertexCombBall P v k₁⟩
  have hcard1_rpos : 0 < ((vertexCombBall P v k₁).card : ℝ) := by exact_mod_cast hcard1_pos
  obtain ⟨hp1_pos, hp_rel⟩ := thm_bishop_gromov_polytopal_part2 P hd v hr₁_gt hr₁₂
  have hμ_min_pos : 0 < minVoronoiMass P hd1 := minVoronoiMass_pos P hd2
  have hμ_max_pos : 0 < maxVoronoiMass P hd1 := maxVoronoiMass_pos P hd2
  have hnum_le : ((vertexCombBall P v k₂).card : ℝ) ≤
      vertexVoronoiMeasure P hd1 (vertexPathBall P v (maxEdgeLength P * (k₂ : ℝ))) /
        minVoronoiMass P hd1 := by
    rw [le_div_iff₀' hμ_min_pos]
    exact (minVoronoiMass_mul_card_le P hd1 _).trans (vertexVoronoiMeasure_mono P hd1 hsub_upp)
  have hden_ge : vertexVoronoiMeasure P hd1 (vertexPathBall P v (minEdgeLength P * (k₁ : ℝ))) /
        maxVoronoiMass P hd1 ≤
      ((vertexCombBall P v k₁).card : ℝ) := by
    rw [div_le_iff₀' hμ_max_pos]
    exact (vertexVoronoiMeasure_mono P hd1 hsub_low).trans
      (vertexVoronoiMeasure_le_maxVoronoiMass_mul_card P hd1 _)
  have hden_pos : 0 <
      vertexVoronoiMeasure P hd1 (vertexPathBall P v (minEdgeLength P * (k₁ : ℝ))) /
        maxVoronoiMass P hd1 :=
    div_pos hp1_pos hμ_max_pos
  refine ⟨hcard1_pos, ?_⟩
  calc ((vertexCombBall P v k₂).card : ℝ) / ((vertexCombBall P v k₁).card : ℝ)
      ≤ (vertexVoronoiMeasure P hd1 (vertexPathBall P v (maxEdgeLength P * (k₂ : ℝ))) /
          minVoronoiMass P hd1) / ((vertexCombBall P v k₁).card : ℝ) :=
        div_le_div_of_nonneg_right hnum_le hcard1_rpos.le
    _ ≤ (vertexVoronoiMeasure P hd1 (vertexPathBall P v (maxEdgeLength P * (k₂ : ℝ))) /
          minVoronoiMass P hd1) /
        (vertexVoronoiMeasure P hd1 (vertexPathBall P v (minEdgeLength P * (k₁ : ℝ))) /
          maxVoronoiMass P hd1) :=
        div_le_div_of_nonneg_left
          (div_nonneg (vertexVoronoiMeasure_nonneg P hd1 _) hμ_min_pos.le) hden_pos hden_ge
    _ = voronoiMassRatio P hd1 *
          (vertexVoronoiMeasure P hd1 (vertexPathBall P v (maxEdgeLength P * (k₂ : ℝ))) /
            vertexVoronoiMeasure P hd1 (vertexPathBall P v (minEdgeLength P * (k₁ : ℝ)))) := by
        unfold voronoiMassRatio
        field_simp [hμ_min_pos.ne', hμ_max_pos.ne', hp1_pos.ne']
    _ ≤ voronoiMassRatio P hd1 *
          ((maxEdgeLength P * (k₂ : ℝ) + boundaryVoronoiRadius P hd1) /
            (minEdgeLength P * (k₁ : ℝ) / boundaryStretchFactor P -
              boundaryVoronoiRadius P hd1)) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hp_rel (div_nonneg hμ_max_pos.le hμ_min_pos.le)

end TheoremCParts

/-! ### 4. Bundled `MainTheorem C` (`thm_bishop_gromov_polytopal`) & Comparison Remark -/

/-- **`MainTheorem C`: Alexandrov Doubling and Combinatorial Ball Growth
(`thm:bishop-gromov-polytopal`, `AlexandrovSpectralPolytopes-2026.tex` L1336–1379)**:
for every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`) and every
vertex `v : P.Vertex`, all four relative and absolute discrete volume-growth statements hold
unconditionally:
1. $\rho_{\mathrm{vol}}$-free boundary Voronoi doubling on $d_{\partial P}$ (both on `P.Vertex` and
   on `boundaryVertexMMS P`), with $5^{d-1}$ doubling for $r_1 \ge 2 R_{\partial P}(P)$.
2. $\rho_{\mathrm{vol}}$-free $1$-skeleton path-metric doubling on $d_G^{\mathrm{path}}$ with
   stretch factor $\varsigma_{\partial P}(P)$.
3. Exact conical ball volume
   $\mathcal{H}^{d-1}(B_{\partial P}(v, r)) = \omega_{d-1}\theta_v r^{d-1}$ with
   $\theta_v \in (0, 1]$, Voronoi cell-mass lower bound
   $\mu_{\min}\mathcal{H}^{d-1}(\partial P) \ge \omega_{d-1}\theta_{\min} r_*^{d-1}$, and
   solid-angle-dependent combinatorial vertex-ball upper bounds.
4. $\rho_{\mathrm{vol}}$-dependent relative combinatorial vertex-ball doubling on $G(P)$. -/
theorem thm_bishop_gromov_polytopal {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex) :
    -- Part (1): Boundary Voronoi doubling (both `vertexVoronoiMeasure` and `boundaryVertexMMS`)
    ((∀ {r₁ r₂ : ℝ}, boundaryVoronoiRadius P (by omega) < r₁ → r₁ ≤ r₂ →
        0 < vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ∧
        vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₂) /
            vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ≤
          ((r₂ + boundaryVoronoiRadius P (by omega)) /
            (r₁ - boundaryVoronoiRadius P (by omega))) ^ (d - 1) ∧
        ((boundaryVertexMMS P (by omega)).reference
            (Metric.closedBall (vertexEquivBoundaryNetCarrier P (by omega) v) r₂)).toReal /
          ((boundaryVertexMMS P (by omega)).reference
            (Metric.closedBall (vertexEquivBoundaryNetCarrier P (by omega) v) r₁)).toReal ≤
          ((r₂ + boundaryVoronoiRadius P (by omega)) /
            (r₁ - boundaryVoronoiRadius P (by omega))) ^ (d - 1)) ∧
      ∀ {r₁ : ℝ}, 2 * boundaryVoronoiRadius P (by omega) ≤ r₁ →
        vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v (2 * r₁)) /
            vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v r₁) ≤
          (5 : ℝ) ^ (d - 1)) ∧
    -- Part (2): Path-metric doubling on `G(P)`
    (∀ {r₁ r₂ : ℝ},
      boundaryStretchFactor P * boundaryVoronoiRadius P (by omega) < r₁ → r₁ ≤ r₂ →
      0 < vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₁) ∧
      vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₂) /
          vertexVoronoiMeasure P (by omega) (vertexPathBall P v r₁) ≤
        ((r₂ + boundaryVoronoiRadius P (by omega)) /
          (r₁ / boundaryStretchFactor P - boundaryVoronoiRadius P (by omega))) ^ (d - 1)) ∧
    -- Part (3): Exact conical ball identity, cell-mass lower bound, & absolute combinatorial growth
    ((0 < vertexSolidAngleDensity P hd v ∧ vertexSolidAngleDensity P hd v ≤ 1) ∧
      (∀ {r : ℝ}, 0 < r →
        r ≤ min (vertexBoundarySep P (by omega) / 2) (vertexStarRadius P (by omega) v) →
        (boundaryHausdorffMeasure P
            (Metric.closedBall (vertexBoundaryPoint P (by omega) v) r)).toReal =
          unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v * r ^ (d - 1)) ∧
      unitBallVolume (d - 1) * minSolidAngleDensity P hd *
          (localConicalScale P (by omega)) ^ (d - 1) ≤
        minVoronoiMass P (by omega) * (boundaryArea P).toReal ∧
      (∀ k : ℕ,
        ((vertexCombBall P v k).card : ℝ) ≤
          (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
            (minVoronoiMass P (by omega) * (boundaryArea P).toReal)) *
            (maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) ^ (d - 1) ∧
        (unitBallVolume (d - 1) * vertexSolidAngleDensity P hd v /
            (minVoronoiMass P (by omega) * (boundaryArea P).toReal)) *
            (maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) ^ (d - 1) ≤
          (vertexSolidAngleDensity P hd v / minSolidAngleDensity P hd) *
            ((maxEdgeLength P * (k : ℝ) + boundaryVoronoiRadius P (by omega)) /
              localConicalScale P (by omega)) ^ (d - 1))) ∧
    -- Part (4): Relative combinatorial ball doubling
    (∀ {k₁ k₂ : ℕ},
      boundaryStretchFactor P * boundaryVoronoiRadius P (by omega) / minEdgeLength P <
        (k₁ : ℝ) →
      k₁ ≤ k₂ →
      0 < (vertexCombBall P v k₁).card ∧
      ((vertexCombBall P v k₂).card : ℝ) / ((vertexCombBall P v k₁).card : ℝ) ≤
        voronoiMassRatio P (by omega) *
          ((maxEdgeLength P * (k₂ : ℝ) + boundaryVoronoiRadius P (by omega)) /
            (minEdgeLength P * (k₁ : ℝ) / boundaryStretchFactor P -
              boundaryVoronoiRadius P (by omega))) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hp1a, hp1b⟩ := thm_bishop_gromov_polytopal_part1 P hd v
  refine ⟨⟨fun {_ _} hr₁ hr₁₂ ↦ ?_, hp1b⟩,
    fun {_ _} hr₁ hr₁₂ ↦ thm_bishop_gromov_polytopal_part2 P hd v hr₁ hr₁₂,
    thm_bishop_gromov_polytopal_part3 P hd v,
    fun {_ _} hk₁ hk₁₂ ↦ thm_bishop_gromov_polytopal_part4 P hd v hk₁ hk₁₂⟩
  obtain ⟨hpos, hle⟩ := hp1a hr₁ hr₁₂
  refine ⟨hpos, hle, ?_⟩
  rwa [← vertexVoronoiMeasure_vertexBoundaryBall_eq_closedBall P hd1,
    ← vertexVoronoiMeasure_vertexBoundaryBall_eq_closedBall P hd1]

/-- **Remark (`rem:bonciocat-bm-comparison`, `AlexandrovSpectralPolytopes-2026.tex` L1471–1477)**:
lifting boundary Voronoi cells directly to $(\partial P, d_{\partial P}, \mu)$ in
`thm_bishop_gromov_polytopal` yields $\rho_{\mathrm{vol}}$-free $5^{d-1}$ ball doubling already at
scale $r_1 = 2 R_{\partial P}(P) < h_0 = 4 R_{\partial P}(P)$, whereas rough Brunn–Minkowski /
Bonnet–Myers bounds via `thm_Bonciocat_BM` carry an additive $+ h$ roughness threshold. -/
theorem rem_bonciocat_bm_comparison {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (v : P.Vertex)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X] (M : TauCeti.MetricMeasureSpace X)
    {h K N : ℝ} (hh : 0 < h) (hK : 0 < K) (hN : 1 ≤ N) (hCDs : RoughCDs M h K N) :
    let R_P := boundaryVoronoiRadius P (by omega)
    (2 * R_P < 4 * R_P ∧
      vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v (4 * R_P)) /
          vertexVoronoiMeasure P (by omega) (vertexBoundaryBall P (by omega) v (2 * R_P)) ≤
        (5 : ℝ) ^ (d - 1)) ∧
    Metric.diam M.support ≤ Real.sqrt ((N - 1) / K) * Real.pi + h := by
  have hd2 : 2 ≤ d := by omega
  have hR_pos : 0 < boundaryVoronoiRadius P (by omega) := boundaryVoronoiRadius_pos P hd2
  have h5 := (thm_bishop_gromov_polytopal P hd v).1.2 (le_refl (2 * boundaryVoronoiRadius P _))
  rw [show 2 * (2 * boundaryVoronoiRadius P (by omega)) =
    4 * boundaryVoronoiRadius P (by omega) by ring] at h5
  exact ⟨⟨by linarith, h5⟩, thm_Bonciocat_BM M hh hK hN hCDs⟩

end RoughRicciPolytopes

end
