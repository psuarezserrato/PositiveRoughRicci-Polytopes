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

public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import RoughRicciPolytopes.SphereCD.CircleCD
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Dynamic
import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic

/-!
# Non-Negative Rough Ricci Curvature on Polytopal $1$-Skeleta (`M5`, §2.2)

This module proves the flat Euclidean box discretization lemmas of §2.2 of Pablo Suárez-Serrato,
*"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`,
November 2026):

1. **Compact Convex Euclidean Box $B = [-R, R]^m \subset \mathbb{R}^m$ (`BoxMMS`,
   `boxMMS_curvatureDimension_zero`)**: restricts Euclidean Lebesgue `volume` to `[-R, R]^m`
   (`1 ≤ m`, `0 < R`), proves `IsFiniteMeasure`, `IsOpenPosMeasure`, and unconditional `CD(0, m)`
   by pulling Brenier's displacement interpolation from
   `TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_of_nonpos_of_finrank_le` on `Euc m` back to
   the convex box `[-R, R]^m`.
2. **Flat Finite-to-Infinite Dimension Passage (`roughCurv_zero_of_roughCD_zero`)**: passes
   `N' → ∞` in `RoughCD M h₀ 0 N` (`K = 0`, `1 ≤ N`) on finite-measure spaces via
   `TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy` to deduce
   `RoughCurv M h₀ 0`.
3. **Polytopal $1$-Skeleton Non-Negative Rough Curvature (`lem_nPolytopal_graph_nonnegBS`,
   `lem_threePolytopal_graph_nonnegBS`)**: embeds the vertices of any convex $N$-polytope (`2 ≤ N`)
   into a compact box in $\mathbb{R}^{N-1}$ (via `schlegelEmbedding` for `3 ≤ N` and `circleUnwrap`
   for `N = 2`), equips `CombGraphVertex P` (combinatorial graph distance $d_G$) with the induced
   Voronoi measure (`supp = Set.univ`), and establishes `C_G-CD^s(0, N - 1)` together with
   `h-Curv ≥ 0` for all `h > C_G`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace unitInterval Gradient
open scoped Function

namespace RoughRicciPolytopes

/-! ### 1. Elementary `T0` Helper Lemmas -/

-- tier: T0
theorem clamp_mem_Icc_neg_self {R x : ℝ} (hR : 0 ≤ R) :
    max (-R) (min R x) ∈ Set.Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

-- tier: T0
theorem clamp_eq_self_of_mem_Icc {R x : ℝ} (hx : x ∈ Set.Icc (-R) R) :
    max (-R) (min R x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

-- tier: T0
theorem ball_coord_mem_Icc_of_lt {R x₀ z t : ℝ} (hR : 0 < R) (ht0 : 0 < t) (ht1 : t < 1)
    (hx₀ : -R ≤ x₀ ∧ x₀ ≤ R) (hz1 : -(t * R) < z - (1 - t) * x₀)
    (hz2 : z - (1 - t) * x₀ < t * R) :
    -R ≤ z ∧ z ≤ R := by
  have _ := hR
  have _ := ht0
  constructor <;> nlinarith [hx₀.1, hx₀.2]

-- tier: T0
theorem nonneg_curv_zero_term (t d : ℝ) :
    (0 : ℝ) / 2 * t * (1 - t) * d ^ 2 = 0 :=
  by
  field_simp
  ring

/-! ### 2. Combinatorial $1$-Skeleton Metric Carrier `CombGraphVertex` -/

private theorem walk_eq_of_length_zero {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

/-- Type synonym of `P.Vertex` equipped with the combinatorial shortest-path `MetricSpace`
structure $d_G(u, v) = (P.\mathrm{oneSkeleton}.\mathrm{dist}\, u\, v : \mathbb{R})$. -/
def CombGraphVertex {N : ℕ} (P : ConvexPolytope N) : Type :=
  P.Vertex

namespace CombGraphVertex

variable {N : ℕ} {P : ConvexPolytope N}

/-- Conversion to `P.Vertex`. -/
def toVertex (u : CombGraphVertex P) : P.Vertex := u

/-- Conversion from `P.Vertex`. -/
def ofVertex (u : P.Vertex) : CombGraphVertex P := u

instance instFintype : Fintype (CombGraphVertex P) :=
  ConvexPolytope.instFintypeVertex P

instance instDecidableEq : DecidableEq (CombGraphVertex P) :=
  ConvexPolytope.instDecidableEqVertex P

instance instNonempty : Nonempty (CombGraphVertex P) :=
  ConvexPolytope.instNonemptyVertex P

instance instMetricSpace (P : ConvexPolytope N) : MetricSpace (CombGraphVertex P) where
  dist u v := (P.oneSkeleton.dist u v : ℝ)
  dist_self u := by
    let u' : P.Vertex := u
    change (P.oneSkeleton.dist u' u' : ℝ) = 0
    simp
  dist_comm u v := by
    let u' : P.Vertex := u
    let v' : P.Vertex := v
    change (P.oneSkeleton.dist u' v' : ℝ) = (P.oneSkeleton.dist v' u' : ℝ)
    rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    let u' : P.Vertex := u
    let v' : P.Vertex := v
    let w' : P.Vertex := w
    change (P.oneSkeleton.dist u' w' : ℝ) ≤
      (P.oneSkeleton.dist u' v' : ℝ) + (P.oneSkeleton.dist v' w' : ℝ)
    exact_mod_cast P.oneSkeleton_connected.dist_triangle
  eq_of_dist_eq_zero {u v} h0 := by
    obtain ⟨p, hp⟩ := P.oneSkeleton_connected.exists_walk_length_eq_dist u v
    exact walk_eq_of_length_zero p (hp.trans (Nat.cast_eq_zero.mp h0))

@[simp]
theorem dist_eq (u v : CombGraphVertex P) :
    dist u v = (P.oneSkeleton.dist u v : ℝ) :=
  rfl

instance instDiscreteTopology : DiscreteTopology (CombGraphVertex P) :=
  Finite.instDiscreteTopology

instance instMeasurableSpace : MeasurableSpace (CombGraphVertex P) :=
  borel (CombGraphVertex P)

instance instBorelSpace : BorelSpace (CombGraphVertex P) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (CombGraphVertex P) :=
  inferInstance

instance instCompactSpace : CompactSpace (CombGraphVertex P) :=
  ⟨(Set.toFinite (Set.univ : Set (CombGraphVertex P))).isCompact⟩

instance instCompleteSpace : CompleteSpace (CombGraphVertex P) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology : SecondCountableTopology (CombGraphVertex P) :=
  letI : TopologicalSpace.SeparableSpace (CombGraphVertex P) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable (CombGraphVertex P)

instance instBoundedSpace : BoundedSpace (CombGraphVertex P) :=
  ⟨isCompact_univ.isBounded⟩

theorem diam_univ_eq_combDiam (P : ConvexPolytope N) :
    Metric.diam (Set.univ : Set (CombGraphVertex P)) = (P.combDiam : ℝ) := by
  have hediam : P.oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) fun u _ v _ ↦ ?_
    rw [dist_eq]
    exact_mod_cast (SimpleGraph.dist_le_diam hediam : P.oneSkeleton.dist u v ≤ P.combDiam)
  · obtain ⟨u, v, huv⟩ := P.oneSkeleton.exists_dist_eq_diam
    have hd : ((P.oneSkeleton.dist u v : ℕ) : ℝ) = dist (ofVertex u) (ofVertex v) := rfl
    rw [ConvexPolytope.combDiam, ← huv, hd]
    exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
      (mem_univ (ofVertex u)) (mem_univ (ofVertex v))

theorem combDiam_pos (P : ConvexPolytope N) (hN : 2 ≤ N) : 0 < P.combDiam := by
  have hediam : P.oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected
  have : Nontrivial P.Vertex :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le (by omega : 1 < 3) (P.card_vertex_ge_three hN))
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  obtain ⟨w, hw⟩ := P.oneSkeleton_connected.exists_walk_length_eq_dist u v
  have hpos : 0 < P.oneSkeleton.dist u v := by
    rw [← hw]
    cases w with
    | nil => exact (huv rfl).elim
    | cons _ _ => simp
  exact hpos.trans_le (SimpleGraph.dist_le_diam hediam)

end CombGraphVertex

/-! ### 3. Compact Convex Euclidean Box `BoxMMS` and Unconditional `CD(0, m)` -/

section EuclideanBox

/-- Compact axis-aligned cube $B = [-R, R]^m \subseteq \mathbb{R}^m$. -/
def boxSet (m : ℕ) (R : ℝ) : Set (Euc m) :=
  {x : Euc m | ∀ i : Fin m, x i ∈ Set.Icc (-R) R}

theorem isClosed_boxSet (m : ℕ) (R : ℝ) : IsClosed (boxSet m R) := by
  have heq : boxSet m R = ⋂ i : Fin m, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-R) R := by
    ext x
    simp [boxSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

theorem measurableSet_boxSet (m : ℕ) (R : ℝ) : MeasurableSet (boxSet m R) :=
  (isClosed_boxSet m R).measurableSet

theorem convex_boxSet (m : ℕ) (R : ℝ) : Convex ℝ (boxSet m R) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Set.Icc (-R) R
  exact (convex_Icc (-R) R) (hx i) (hy i) ha hb hab

theorem norm_le_of_mem_boxSet {m : ℕ} {R : ℝ} {x : Euc m} (hx : x ∈ boxSet m R) :
    ‖x‖ ≤ Real.sqrt (m : ℝ) * max R 0 := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * max R 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hterm (i : Fin m) : ‖x i‖ ^ 2 ≤ (max R 0) ^ 2 := by
      rw [Real.norm_eq_abs]
      have habs : |x i| ≤ max R 0 :=
        abs_le.mpr ⟨by linarith [(hx i).1, le_max_left R 0],
          (hx i).2.trans (le_max_left R 0)⟩
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin m, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin m, (max R 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * (max R 0) ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (le_max_right R 0))

theorem isBounded_boxSet (m : ℕ) (R : ℝ) : Bornology.IsBounded (boxSet m R) := by
  refine (Metric.isBounded_closedBall (x := (0 : Euc m))
    (r := Real.sqrt (m : ℝ) * max R 0)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_boxSet hx

theorem isCompact_boxSet (m : ℕ) (R : ℝ) : IsCompact (boxSet m R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet m R) (isBounded_boxSet m R)

/-- Subtype carrier of the compact box `[-R, R]^m ⊆ Euc m`. -/
abbrev BoxCarrier (m : ℕ) (R : ℝ) : Type :=
  ↥(boxSet m R)

instance instCompactSpaceBoxCarrier (m : ℕ) (R : ℝ) : CompactSpace (BoxCarrier m R) :=
  isCompact_iff_compactSpace.mp (isCompact_boxSet m R)

instance instCompleteSpaceBoxCarrier (m : ℕ) (R : ℝ) : CompleteSpace (BoxCarrier m R) :=
  (isClosed_boxSet m R).isComplete.completeSpace_coe

instance instBoundedSpaceBoxCarrier (m : ℕ) (R : ℝ) : BoundedSpace (BoxCarrier m R) :=
  ⟨isCompact_univ.isBounded⟩

theorem nonempty_boxCarrier (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : Nonempty (BoxCarrier m R) :=
  ⟨⟨0, fun _ ↦ ⟨by simp [hR], by simp [hR]⟩⟩⟩

theorem diam_univ_boxCarrier_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Metric.diam (Set.univ : Set (BoxCarrier m R)) ≤ 2 * Real.sqrt (m : ℝ) * R := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
  have hx : ‖x.1‖ ≤ Real.sqrt (m : ℝ) * R := by
    simpa [max_eq_left hR] using norm_le_of_mem_boxSet x.2
  have hy : ‖y.1‖ ≤ Real.sqrt (m : ℝ) * R := by
    simpa [max_eq_left hR] using norm_le_of_mem_boxSet y.2
  calc dist x y = ‖x.1 - y.1‖ := rfl
    _ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (m : ℝ) * R + Real.sqrt (m : ℝ) * R := add_le_add hx hy
    _ = 2 * Real.sqrt (m : ℝ) * R := by ring

/-- Coordinatewise clamping retraction `Euc m → BoxCarrier m R` (`0 ≤ R`). -/
def clampBox (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (x : Euc m) : BoxCarrier m R :=
  ⟨WithLp.toLp 2 (fun i : Fin m ↦ max (-R) (min R (x i))),
    fun _ ↦ clamp_mem_Icc_neg_self hR⟩

private theorem abs_clamp_sub_le (R a b : ℝ) :
    |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := by
  have h1 : |min R a - min R b| ≤ |a - b| := by
    rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
      exact (by linarith : R - b ≤ a - b).trans (le_abs_self _)
    · rw [min_eq_right ha, min_eq_left hb, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ((by linarith : R - a ≤ b - a).trans (le_abs_self _)).trans_eq (abs_sub_comm b a)
    · rw [min_eq_right ha, min_eq_right hb]
  rcases le_total (-R) (min R a) with ha | ha <;> rcases le_total (-R) (min R b) with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact h1
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]
    exact ((by linarith : min R a - (-R) ≤ min R a - min R b).trans (le_abs_self _)).trans h1
  · rw [max_eq_left ha, max_eq_right hb, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact ((by linarith : min R b - (-R) ≤ min R b - min R a).trans (le_abs_self _)).trans
      (abs_sub_comm (min R a) (min R b) ▸ h1)
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

theorem lipschitz_clampBox (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clampBox m hR) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (clampBox m hR x) (clampBox m hR y) ^ 2 ≤ dist x y ^ 2 := by
    change ‖(clampBox m hR x).1 - (clampBox m hR y).1‖ ^ 2 ≤ ‖x - y‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [clampBox, PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le R (x i) (y i)) 2
  exact le_of_sq_le_sq hsq dist_nonneg

theorem continuous_clampBox (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (clampBox m hR) :=
  (lipschitz_clampBox m hR).continuous

theorem coe_clampBox_of_mem {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Euc m} (hx : x ∈ boxSet m R) :
    (clampBox m hR x).1 = x := by
  ext i
  exact clamp_eq_self_of_mem_Icc (hx i)

@[simp]
theorem clampBox_coe {m : ℕ} {R : ℝ} (hR : 0 ≤ R) (y : BoxCarrier m R) :
    clampBox m hR y.1 = y :=
  Subtype.ext (coe_clampBox_of_mem hR y.2)

/-- Restricted Lebesgue measure `(volume : Measure (Euc m)).comap Subtype.val` on `BoxCarrier m R`.
-/
def boxMeasure (m : ℕ) (R : ℝ) : Measure (BoxCarrier m R) :=
  (volume : Measure (Euc m)).comap Subtype.val

theorem boxMeasure_apply {m : ℕ} {R : ℝ} (s : Set (BoxCarrier m R)) :
    boxMeasure m R s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_boxSet m R)).comap_apply _ _

theorem map_subtype_boxMeasure (m : ℕ) (R : ℝ) :
    (boxMeasure m R).map Subtype.val = (volume : Measure (Euc m)).restrict (boxSet m R) := by
  rw [boxMeasure]
  simpa [Subtype.range_val] using
    (MeasurableEmbedding.subtype_coe (measurableSet_boxSet m R)).map_comap
      (volume : Measure (Euc m))

instance instIsFiniteMeasureBoxMeasure (m : ℕ) (R : ℝ) : IsFiniteMeasure (boxMeasure m R) := by
  refine ⟨?_⟩
  rw [boxMeasure_apply, Set.image_univ, Subtype.range_val]
  exact (isCompact_boxSet m R).measure_lt_top

/-- When `0 < R`, every nonempty open subset of `BoxCarrier m R` contains an interior open
Euclidean ball, so `boxMeasure m R` is strictly positive on nonempty open sets. -/
theorem isOpenPosMeasure_boxMeasure (m : ℕ) {R : ℝ} (hR : 0 < R) :
    (boxMeasure m R).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set t : ℝ := min (1 / 2) (r / (2 * (‖x₀.1‖ + R + 1)))
  have hden : 0 < 2 * (‖x₀.1‖ + R + 1) := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr hden)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let c₀ : Euc m := (1 - t) • x₀.1
  have hsub : Metric.ball c₀ (t * R) ⊆ Subtype.val '' U := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_box : z ∈ boxSet m R := by
      intro i
      have hcoord : |z i - (1 - t) * x₀.1 i| < t * R := by
        have hle := PiLp.norm_apply_le (z - c₀) i
        simpa [c₀, Real.norm_eq_abs] using hle.trans_lt hz
      obtain ⟨h1, h2⟩ := abs_lt.mp hcoord
      exact ball_coord_mem_Icc_of_lt hR ht0 ht1 (x₀.2 i) h1 h2
    refine ⟨⟨z, hz_box⟩, hball_U ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hsplit : z - x₀.1 = (z - c₀) - t • x₀.1 := by
      dsimp [c₀]; module
    have ht_le : t ≤ r / (2 * (‖x₀.1‖ + R + 1)) := min_le_right _ _
    have hmul_le : t * (‖x₀.1‖ + R + 1) ≤ r / 2 := by
      have h1 := (le_div_iff₀ hden).mp ht_le
      linarith
    calc ‖z - x₀.1‖
        ≤ ‖z - c₀‖ + ‖t • x₀.1‖ := by rw [hsplit]; exact norm_sub_le _ _
      _ < t * R + t * ‖x₀.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
          linarith
      _ < t * (‖x₀.1‖ + R + 1) := by linarith
      _ ≤ r / 2 := hmul_le
      _ < r := half_lt_self hr
  rw [boxMeasure_apply]
  exact (lt_of_lt_of_le (Metric.measure_ball_pos volume c₀ (mul_pos ht0 hR))
    (measure_mono hsub)).ne'

/-- Bundled compact box metric-measure space $([-R, R]^m, d_{\mathrm{Euc}}, \mathcal{L}^m|_B)$. -/
def BoxMMS (m : ℕ) (R : ℝ) : TauCeti.MetricMeasureSpace (BoxCarrier m R) where
  reference := boxMeasure m R
  finite_bounded s _ := measure_lt_top (boxMeasure m R) s

@[simp]
theorem BoxMMS_reference (m : ℕ) (R : ℝ) : (BoxMMS m R).reference = boxMeasure m R :=
  rfl

instance instIsFiniteMeasureBoxMMS (m : ℕ) (R : ℝ) : IsFiniteMeasure (BoxMMS m R).reference :=
  instIsFiniteMeasureBoxMeasure m R

theorem support_boxMMS_eq_univ (m : ℕ) {R : ℝ} (hR : 0 < R) :
    (BoxMMS m R).support = Set.univ := by
  have := isOpenPosMeasure_boxMeasure m hR
  rw [TauCeti.MetricMeasureSpace.support_def, BoxMMS_reference]
  exact Measure.support_eq_univ

/-- Ambient Euclidean metric-measure space $(\mathbb{R}^m, d_{\mathrm{Euc}}, \mathrm{volume})$. -/
def EucMMS (m : ℕ) : TauCeti.MetricMeasureSpace (Euc m) where
  reference := volume
  finite_bounded _ hs := hs.measure_lt_top

@[simp]
theorem EucMMS_reference (m : ℕ) : (EucMMS m).reference = volume := rfl

instance instIsAddHaarMeasureEucMMS (m : ℕ) : (EucMMS m).reference.IsAddHaarMeasure := by
  rw [EucMMS_reference]
  infer_instance

private theorem map_subtype_eq_withDensity {m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {ν : Measure (BoxCarrier m R)} [IsFiniteMeasure ν] (hν_ac : ν ≪ boxMeasure m R) :
    ν.map Subtype.val =
      (volume : Measure (Euc m)).withDensity
        ((boxSet m R).indicator (ν.rnDeriv (boxMeasure m R) ∘ clampBox m hR)) := by
  set f := ν.rnDeriv (boxMeasure m R)
  have hf : Measurable f := Measure.measurable_rnDeriv ν (boxMeasure m R)
  set f_E : Euc m → ℝ≥0∞ := (boxSet m R).indicator (f ∘ clampBox m hR)
  have hf_E : Measurable f_E :=
    (hf.comp (continuous_clampBox m hR).measurable).indicator (measurableSet_boxSet m R)
  ext A hA
  have : ν.HaveLebesgueDecomposition (boxMeasure m R) :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, withDensity_apply _ hA]
  have hnu_eq : ν (Subtype.val ⁻¹' A) = ∫⁻ y in Subtype.val ⁻¹' A, f y ∂(boxMeasure m R) := by
    rw [← withDensity_apply _ (hA.preimage measurable_subtype_coe),
      Measure.withDensity_rnDeriv_eq ν (boxMeasure m R) hν_ac]
  rw [hnu_eq, ← lintegral_indicator (hA.preimage measurable_subtype_coe)]
  have hcongr (y : BoxCarrier m R) : (Subtype.val ⁻¹' A).indicator f y = A.indicator f_E y.1 := by
    by_cases hyA : y.1 ∈ A
    · simp [hyA, f_E, y.2, clampBox_coe hR y]
    · simp [hyA]
  rw [lintegral_congr hcongr,
    ← lintegral_map (hf_E.indicator hA) measurable_subtype_coe,
    map_subtype_boxMeasure, ← lintegral_indicator (measurableSet_boxSet m R)]
  have hind_eq (z : Euc m) : (boxSet m R).indicator (A.indicator f_E) z = A.indicator f_E z := by
    by_cases hzB : z ∈ boxSet m R
    · simp [hzB]
    · by_cases hzA : z ∈ A <;> simp [hzB, hzA, f_E]
  rw [lintegral_congr hind_eq, lintegral_indicator hA]

private theorem renyiEntropy_boxMeasure_eq_map {m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {N' : ℝ} (hN' : 0 < N') {ν : Measure (BoxCarrier m R)} [IsFiniteMeasure ν]
    (hν_ac : ν ≪ boxMeasure m R) :
    TauCeti.renyiEntropy N' (boxMeasure m R) ν =
      TauCeti.renyiEntropy N' (volume : Measure (Euc m)) (ν.map Subtype.val) := by
  set f := ν.rnDeriv (boxMeasure m R)
  have hf : Measurable f := Measure.measurable_rnDeriv ν (boxMeasure m R)
  set f_E : Euc m → ℝ≥0∞ := (boxSet m R).indicator (f ∘ clampBox m hR)
  have hf_E : Measurable f_E :=
    (hf.comp (continuous_clampBox m hR).measurable).indicator (measurableSet_boxSet m R)
  rw [map_subtype_eq_withDensity hR hν_ac,
    TauCeti.renyiEntropy_withDensity hf_E.aemeasurable (Or.inl hN'),
    TauCeti.renyiEntropy_eq_neg_lintegral hN']
  congr 2
  have hprod_eq (z : Euc m) :
      f_E z * f_E z ^ (-N'⁻¹) =
        (boxSet m R).indicator (fun w ↦ f (clampBox m hR w) * f (clampBox m hR w) ^ (-N'⁻¹)) z := by
    by_cases hz : z ∈ boxSet m R <;> simp [hz, f_E]
  symm
  calc ∫⁻ z, f_E z * f_E z ^ (-N'⁻¹) ∂volume
      = ∫⁻ z in boxSet m R, f (clampBox m hR z) * f (clampBox m hR z) ^ (-N'⁻¹) ∂volume := by
          rw [lintegral_congr hprod_eq, lintegral_indicator (measurableSet_boxSet m R)]
    _ = ∫⁻ z, f (clampBox m hR z) * f (clampBox m hR z) ^ (-N'⁻¹)
          ∂((boxMeasure m R).map Subtype.val) := by
          rw [map_subtype_boxMeasure]
    _ = ∫⁻ y, f y * f y ^ (-N'⁻¹) ∂(boxMeasure m R) := by
          have hg : Measurable fun z : Euc m ↦
              f (clampBox m hR z) * f (clampBox m hR z) ^ (-N'⁻¹) :=
            (hf.comp (continuous_clampBox m hR).measurable).mul
              ((hf.comp (continuous_clampBox m hR).measurable).pow_const _)
          rw [lintegral_map hg measurable_subtype_coe]
          exact lintegral_congr fun y ↦ by simp [clampBox_coe hR y]

/-- **Unconditional `CD(0, m)` on the Compact Convex Box `[-R, R]^m`** (`1 ≤ m`, `0 < R`):
proved by transferring
`TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_of_nonpos_of_finrank_le` on `EucMMS m` to
`BoxMMS m R` via convexity of `boxSet m R` and Brenier displacement absolute continuity. -/
theorem boxMMS_curvatureDimension_zero {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    (BoxMMS m R).CurvatureDimension 0 (m : ℝ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have : Nontrivial (Euc m) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : Euc m ↦ x ⟨0, hm⟩) h
    simp at h0
  -- Invoke `dynamicCurvatureDimension_of_nonpos_of_finrank_le` on `EucMMS m`.
  have hDyn : (EucMMS m).DynamicCurvatureDimension 0 (m : ℝ) :=
    TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_of_nonpos_of_finrank_le
      (le_rfl : (0 : ℝ) ≤ 0) (by rw [finrank_euclideanSpace_fin])
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀ hac₁ _ _
  change ((μ₀ : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R)) ≪ boxMeasure m R
    at hac₀
  change ((μ₁ : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R)) ≪ boxMeasure m R
    at hac₁
  set ν₀ : Measure (BoxCarrier m R) :=
    ((μ₀ : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R))
  set ν₁ : Measure (BoxCarrier m R) :=
    ((μ₁ : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R))
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have hemb : MeasurableEmbedding (Subtype.val : BoxCarrier m R → Euc m) :=
    MeasurableEmbedding.subtype_coe (measurableSet_boxSet m R)
  have : IsProbabilityMeasure (ν₀.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (ν₁.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let p0_E : ProbabilityMeasure (Euc m) := (ν₀.map Subtype.val).toProbabilityMeasure
  let p1_E : ProbabilityMeasure (Euc m) := (ν₁.map Subtype.val).toProbabilityMeasure
  have hp0_coe : (p0_E : Measure (Euc m)) = ν₀.map Subtype.val := by simp [p0_E]
  have hp1_coe : (p1_E : Measure (Euc m)) = ν₁.map Subtype.val := by simp [p1_E]
  have hp0_ac : (p0_E : Measure (Euc m)) ≪ (EucMMS m).reference := by
    rw [hp0_coe, EucMMS_reference, map_subtype_eq_withDensity hR.le hac₀]
    exact withDensity_absolutelyContinuous _ _
  have hp1_ac : (p1_E : Measure (Euc m)) ≪ (EucMMS m).reference := by
    rw [hp1_coe, EucMMS_reference, map_subtype_eq_withDensity hR.le hac₁]
    exact withDensity_absolutelyContinuous _ _
  have hsupp_in_box (ν : Measure (BoxCarrier m R)) :
      (ν.map Subtype.val).support ⊆ boxSet m R :=
    Measure.support_subset_of_isClosed (isClosed_boxSet m R)
      ((ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_boxSet m R)).mpr
        (.of_forall fun y ↦ y.2))
  have hb0_E : Bornology.IsBounded (p0_E : Measure (Euc m)).support :=
    (isBounded_boxSet m R).subset (hp0_coe ▸ hsupp_in_box ν₀)
  have hb1_E : Bornology.IsBounded (p1_E : Measure (Euc m)).support :=
    (isBounded_boxSet m R).subset (hp1_coe ▸ hsupp_in_box ν₁)
  -- Extract the optimal dynamic plan `η` on `Euc m` from `hDyn`.
  obtain ⟨η, hη, hrenyi_E⟩ :=
    ((TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_zero_iff hm_pos).mp hDyn).2
      hp0_ac hp1_ac hb0_E hb1_E
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  -- Every geodesic path in `Euc m` with endpoints in `boxSet m R` stays in `boxSet m R`.
  have hae_0_box : ∀ᵐ γ ∂η, γ 0 ∈ boxSet m R := by
    rw [← Measure.ae_timeMarginal_iff (p := (· ∈ boxSet m R)) (measurableSet_boxSet m R),
      hη.timeMarginal_zero, hp0_coe]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_boxSet m R)).mpr
      (.of_forall fun y ↦ y.2)
  have hae_1_box : ∀ᵐ γ ∂η, γ 1 ∈ boxSet m R := by
    rw [← Measure.ae_timeMarginal_iff (p := (· ∈ boxSet m R)) (measurableSet_boxSet m R),
      hη.timeMarginal_one, hp1_coe]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_boxSet m R)).mpr
      (.of_forall fun y ↦ y.2)
  have hae_stay_box : ∀ᵐ γ ∂η, ∀ s : I, γ s ∈ boxSet m R := by
    filter_upwards [hη.ae_mem_geodesicPaths, hae_0_box, hae_1_box] with γ hγ h0 h1 s
    rw [TauCeti.eq_segmentPath_of_mem_geodesicPaths hγ, TauCeti.segmentPath_apply,
      AffineMap.lineMap_apply_module]
    exact convex_boxSet m R h0 h1 (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
  -- Prove `η.timeMarginal t ≪ volume` for all `t : I` via Brenier's gradient representation.
  have hm_t_ac (t : I) : η.timeMarginal t ≪ (volume : Measure (Euc m)) := by
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt1
    · have ht_eq1 : t = 1 := Subtype.ext ht1
      rw [ht_eq1, hη.timeMarginal_one]
      simpa [EucMMS_reference] using hp1_ac
    · have hm0 : TauCeti.HasFiniteMoment 2 (p0_E : Measure (Euc m)) :=
        TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hb0_E Measure.support_mem_ae
      have hm1 : TauCeti.HasFiniteMoment 2 (p1_E : Measure (Euc m)) :=
        TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hb1_E Measure.support_mem_ae
      have hfin := TauCeti.transportCost_norm_sub_sq_div_two_ne_top
        (TauCeti.WassersteinSpace.mk p0_E hm0) (TauCeti.WassersteinSpace.mk p1_E hm1)
      simp only [TauCeti.WassersteinSpace.coe_mk] at hfin
      have hopt_half := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two
        hη.endpointLaw_isOptimalCoupling
      have hp0_vol : (p0_E : Measure (Euc m)) ≪ volume := by simpa [EucMMS_reference] using hp0_ac
      obtain ⟨u, hconv, _, hbot, hdiff, hgraph⟩ :=
        hopt_half.exists_eq_graphPlan_gradient hp0_vol hfin
      have hμD : ∀ᵐ x ∂(p0_E : Measure (Euc m)), x ∈ interior {x | u x ≠ ⊤} :=
        hdiff.mono fun x hx ↦ mem_interior_iff_mem_nhds.mpr hx.1
      have hmarg_eq : η.timeMarginal t =
          (p0_E : Measure (Euc m)).map
            (fun x ↦ (1 - (t : ℝ)) • x + (t : ℝ) • (∇ fun x' ↦ (u x').toReal) x) := by
        have hlin : Measurable fun z : Euc m × Euc m ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2 := by
          fun_prop
        have hseg : η.timeMarginal t =
            η.endpointLaw.map fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2 := by
          rw [Measure.timeMarginal_def, Measure.endpointLaw_def,
            Measure.map_map hlin ContinuousMap.measurable_endpoints]
          refine Measure.map_congr (hη.ae_mem_geodesicPaths.mono fun γ hγ ↦ ?_)
          dsimp only [Function.comp_apply]
          conv_lhs => rw [TauCeti.eq_segmentPath_of_mem_geodesicPaths hγ]
          rw [TauCeti.segmentPath_apply, AffineMap.lineMap_apply_module]
        rw [hseg, hgraph,
          TauCeti.map_graphPlan (TauCeti.measurable_gradient _).aemeasurable hlin.aemeasurable]
      rw [hmarg_eq]
      exact TauCeti.map_smul_add_smul_gradient_absolutelyContinuous volume hconv hbot hp0_vol
        hμD t.2.1 ht_lt1
  -- Retract `η` along `pathClamp` to `C(I, BoxCarrier m R)`.
  let clampC : C(Euc m, BoxCarrier m R) := ⟨clampBox m hR.le, continuous_clampBox m hR.le⟩
  let pathClamp : C(I, Euc m) → C(I, BoxCarrier m R) := fun γ ↦ clampC.comp γ
  have hpathClamp_lip : LipschitzWith 1 pathClamp := by
    refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
    rw [NNReal.coe_one, one_mul]
    refine ContinuousMap.dist_le dist_nonneg |>.mpr fun s ↦ ?_
    exact ((lipschitz_clampBox m hR.le).dist_le_mul (γ₁ s) (γ₂ s)).trans
      (by simpa using ContinuousMap.dist_apply_le_dist s)
  have hm_pathClamp : Measurable pathClamp := hpathClamp_lip.continuous.measurable
  set η_box : Measure C(I, BoxCarrier m R) := η.map pathClamp
  have hη_box_geod : ∀ᵐ c ∂η_box, c ∈ TauCeti.geodesicPaths (BoxCarrier m R) := by
    refine (ae_map_iff hm_pathClamp.aemeasurable
      TauCeti.isClosed_geodesicPaths.measurableSet).mpr ?_
    filter_upwards [hη.ae_mem_geodesicPaths, hae_stay_box] with γ hγ hstay
    change pathClamp γ ∈ TauCeti.geodesicPaths (BoxCarrier m R)
    rw [TauCeti.mem_geodesicPaths_iff]
    intro s t
    have heq (r : I) : (pathClamp γ r).1 = γ r := coe_clampBox_of_mem hR.le (hstay r)
    change dist (pathClamp γ s).1 (pathClamp γ t).1 =
      |(s : ℝ) - t| * dist (pathClamp γ 0).1 (pathClamp γ 1).1
    rw [heq s, heq t, heq 0, heq 1]
    exact TauCeti.mem_geodesicPaths_iff.mp hγ s t
  -- Time marginals and endpoint law of `η_box`.
  have hmap_marg (t : I) : (η_box.timeMarginal t).map Subtype.val = η.timeMarginal t := by
    dsimp only [η_box]
    rw [Measure.timeMarginal_def, Measure.map_map (ContinuousMap.measurable_eval t) hm_pathClamp,
      Measure.map_map measurable_subtype_coe
        ((ContinuousMap.measurable_eval t).comp hm_pathClamp),
      Measure.timeMarginal_def]
    refine Measure.map_congr (hae_stay_box.mono fun γ hstay ↦ ?_)
    exact coe_clampBox_of_mem hR.le (hstay t)
  have hinj_map {α β : Measure (BoxCarrier m R)}
      (h : α.map Subtype.val = β.map Subtype.val) : α = β := by
    ext s hs
    have hs_img : MeasurableSet (Subtype.val '' s) := hemb.measurableSet_image.mpr hs
    have h1 := congrArg (· (Subtype.val '' s)) h
    rwa [Measure.map_apply measurable_subtype_coe hs_img,
      Measure.map_apply measurable_subtype_coe hs_img,
      Set.preimage_image_eq s Subtype.val_injective] at h1
  have hη_box_0 : η_box.timeMarginal 0 = ν₀ :=
    hinj_map ((hmap_marg 0).trans (hη.timeMarginal_zero.trans hp0_coe))
  have hη_box_1 : η_box.timeMarginal 1 = ν₁ :=
    hinj_map ((hmap_marg 1).trans (hη.timeMarginal_one.trans hp1_coe))
  set q_box : Measure (BoxCarrier m R × BoxCarrier m R) := η_box.endpointLaw
  have hq_box_coup : TauCeti.IsCoupling q_box ν₀ ν₁ := by
    simpa [q_box, Measure.endpointLaw_def, hη_box_0, hη_box_1] using
      η_box.isCoupling_map_timeMarginal 0 1
  have hq_box_map : q_box.map (Prod.map Subtype.val Subtype.val) = η.endpointLaw := by
    dsimp only [q_box, η_box]
    rw [Measure.endpointLaw_def, Measure.map_map ContinuousMap.measurable_endpoints hm_pathClamp,
      Measure.map_map (measurable_subtype_coe.prodMap measurable_subtype_coe)
        (ContinuousMap.measurable_endpoints.comp hm_pathClamp),
      Measure.endpointLaw_def]
    refine Measure.map_congr (hae_stay_box.mono fun γ hstay ↦ Prod.ext ?_ ?_)
    · exact coe_clampBox_of_mem hR.le (hstay 0)
    · exact coe_clampBox_of_mem hR.le (hstay 1)
  have hq_E_opt := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).mp (by simpa only [ENNReal.toReal_ofNat] using
      hη.endpointLaw_isOptimalCoupling)
  have hq_box_w2 : eLpNorm (fun z : BoxCarrier m R × BoxCarrier m R ↦ edist z.1 z.2) 2 q_box =
      TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
    apply le_antisymm
    · refine TauCeti.le_wassersteinEDist fun π_box hπ_box ↦ ?_
      have hπ_E : TauCeti.IsCoupling (π_box.map (Prod.map Subtype.val Subtype.val))
          (p0_E : Measure (Euc m)) (p1_E : Measure (Euc m)) := by
        simpa only [hp0_coe, hp1_coe] using
          hπ_box.map measurable_subtype_coe measurable_subtype_coe
      have hnorm_q : eLpNorm (fun z : BoxCarrier m R × BoxCarrier m R ↦ edist z.1 z.2) 2 q_box =
          eLpNorm (fun w : Euc m × Euc m ↦ edist w.1 w.2) 2 η.endpointLaw := by
        rw [← hq_box_map, eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable]
        rfl
      have hnorm_π : eLpNorm (fun w : Euc m × Euc m ↦ edist w.1 w.2) 2
          (π_box.map (Prod.map Subtype.val Subtype.val)) =
          eLpNorm (fun z : BoxCarrier m R × BoxCarrier m R ↦ edist z.1 z.2) 2 π_box := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable]
        rfl
      rw [hnorm_q, hq_E_opt.2, ← hnorm_π]
      exact TauCeti.wassersteinEDist_le hπ_E 2
    · exact TauCeti.wassersteinEDist_le hq_box_coup 2
  have hq_box_opt : TauCeti.IsOptimalCoupling
      (fun z : BoxCarrier m R × BoxCarrier m R ↦ edist z.1 z.2 ^ (2 : ℝ)) q_box ν₀ ν₁ := by
    simpa only [ENNReal.toReal_ofNat] using
      (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).mpr ⟨hq_box_coup, hq_box_w2⟩
  obtain ⟨γ_W, hγ_W, hγ_W_marg⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_timeMarginal hη_box_geod hη_box_0 hη_box_1
      hq_box_w2
  refine ⟨q_box, hq_box_opt, γ_W, hγ_W, fun t ht ↦ ?_⟩
  let tI : I := ⟨t, ht⟩
  have hγt_eq : ((γ_W t : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R)) =
      η_box.timeMarginal tI := hγ_W_marg tI
  have hac_t : η_box.timeMarginal tI ≪ boxMeasure m R := by
    intro S hS0
    rw [boxMeasure_apply] at hS0
    set S_m := toMeasurable (boxMeasure m R) S
    have hSm_meas : MeasurableSet S_m := measurableSet_toMeasurable _ _
    have hSm0 : volume (Subtype.val '' S_m) = 0 := by
      rw [← boxMeasure_apply, measure_toMeasurable, boxMeasure_apply]
      exact hS0
    have h1 : (η.timeMarginal tI) (Subtype.val '' S_m) = 0 := hm_t_ac tI hSm0
    rw [← hmap_marg tI, Measure.map_apply measurable_subtype_coe
      (hemb.measurableSet_image.mpr hSm_meas),
      Set.preimage_image_eq S_m Subtype.val_injective] at h1
    exact measure_mono_null (subset_toMeasurable _ S) h1
  refine ⟨hγt_eq ▸ hac_t, BoundedSpace.bounded_univ.subset (subset_univ _), fun N' hN' ↦ ?_⟩
  have hN'0 : 0 < N' := hm_pos.trans_le hN'
  -- Identify `BoxMMS` Rényi entropies with `EucMMS` Rényi entropies and evaluate `distortionTau 0`.
  have hren_t : TauCeti.renyiEntropy N' (BoxMMS m R).reference
      ((γ_W t : ProbabilityMeasure (BoxCarrier m R)) : Measure (BoxCarrier m R)) =
      TauCeti.renyiEntropy N' (EucMMS m).reference (η.timeMarginal tI) := by
    rw [hγt_eq, BoxMMS_reference,
      renyiEntropy_boxMeasure_eq_map hR.le hN'0 hac_t, hmap_marg tI, EucMMS_reference]
  have hren_0 : TauCeti.renyiEntropy N' (BoxMMS m R).reference ν₀ =
      TauCeti.renyiEntropy N' (EucMMS m).reference (p0_E : Measure (Euc m)) := by
    rw [BoxMMS_reference, renyiEntropy_boxMeasure_eq_map hR.le hN'0 hac₀, ← hp0_coe,
      EucMMS_reference]
  have hren_1 : TauCeti.renyiEntropy N' (BoxMMS m R).reference ν₁ =
      TauCeti.renyiEntropy N' (EucMMS m).reference (p1_E : Measure (Euc m)) := by
    rw [BoxMMS_reference, renyiEntropy_boxMeasure_eq_map hR.le hN'0 hac₁, ← hp1_coe,
      EucMMS_reference]
  have hrhs_zero : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
        ν₀.rnDeriv (BoxMMS m R).reference z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
        ν₁.rnDeriv (BoxMMS m R).reference z.2 ^ (-N'⁻¹)) ∂q_box : ℝ≥0∞) : EReal) =
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' (BoxMMS m R).reference ν₀ +
        (t : ℝ) * TauCeti.renyiEntropy N' (BoxMMS m R).reference ν₁ := by
    simp only [TauCeti.distortionTau_zero_left, BoxMMS_reference]
    have hf₀ : Measurable fun z : BoxCarrier m R × BoxCarrier m R ↦
        ν₀.rnDeriv (boxMeasure m R) z.1 ^ (-N'⁻¹) :=
      ((Measure.measurable_rnDeriv _ _).pow_const _).comp measurable_fst
    have hf₁ : Measurable fun z : BoxCarrier m R × BoxCarrier m R ↦
        ν₁.rnDeriv (boxMeasure m R) z.2 ^ (-N'⁻¹) :=
      ((Measure.measurable_rnDeriv _ _).pow_const _).comp measurable_snd
    have hm0_q : ∫⁻ z, ν₀.rnDeriv (boxMeasure m R) z.1 ^ (-N'⁻¹) ∂q_box =
        ∫⁻ x, ν₀.rnDeriv (boxMeasure m R) x ^ (-N'⁻¹) ∂ν₀ := by
      rw [← hq_box_coup.fst_eq, Measure.fst,
        lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_fst]
    have hm1_q : ∫⁻ z, ν₁.rnDeriv (boxMeasure m R) z.2 ^ (-N'⁻¹) ∂q_box =
        ∫⁻ y, ν₁.rnDeriv (boxMeasure m R) y ^ (-N'⁻¹) ∂ν₁ := by
      rw [← hq_box_coup.snd_eq, Measure.snd,
        lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_snd]
    have : ν₀.HaveLebesgueDecomposition (boxMeasure m R) :=
      Measure.haveLebesgueDecomposition_of_finiteMeasure
    have : ν₁.HaveLebesgueDecomposition (boxMeasure m R) :=
      Measure.haveLebesgueDecomposition_of_finiteMeasure
    rw [lintegral_add_left (hf₀.const_mul _), lintegral_const_mul _ hf₀,
      lintegral_const_mul _ hf₁, hm0_q, hm1_q,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₁]
    exact EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1 _ _
  rw [hrhs_zero, hren_t, hren_0, hren_1]
  exact hrenyi_E tI N' hN'

end EuclideanBox

/-! ### 4. Flat Finite-to-Infinite Dimension Passage: `RoughCD M h₀ 0 N → RoughCurv M h₀ 0` -/

section FlatRoughCDToRoughCurv

private theorem tendsto_real_of_tendsto_ereal_coe {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : Tendsto (fun a ↦ (f a : EReal)) l (𝓝 (c : EReal))) :
    Tendsto f l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Set.Ioo ((c - ε : ℝ) : EReal) ((c + ε : ℝ) : EReal) ∈ 𝓝 (c : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
      (EReal.coe_lt_coe_iff.mpr (by linarith))
  filter_upwards [h hmem] with a ha
  rw [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at ha
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

private theorem boltzmannEntropy_ne_bot_of_isFiniteMeasure {Y : Type*} [MeasurableSpace Y]
    (m ν : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure ν] :
    TauCeti.boltzmannEntropy m ν ≠ ⊥ := by
  intro hbot
  have hkl := TauCeti.klDiv_eq_boltzmannEntropy_add_sub (m := m) (μ := ν)
  simp [hbot] at hkl

/-- On any finite-measure space, flat weak rough curvature `RoughCD M h₀ 0 N` (`1 ≤ N`) implies
flat Bonciocat–Sturm rough Boltzmann curvature `RoughCurv M h₀ 0` by passing `N' → ∞`. -/
theorem roughCurv_zero_of_roughCD_zero {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {M : TauCeti.MetricMeasureSpace Y} [IsFiniteMeasure M.reference]
    {h₀ N : ℝ} (hN : 1 ≤ N) (hCD : RoughCD M h₀ 0 N) :
    RoughCurv M h₀ 0 := by
  set m := M.reference
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hEnt₀ hEnt₁ t ht
  set ν₀ : Measure Y := ((μ₀ : ProbabilityMeasure Y) : Measure Y)
  set ν₁ : Measure Y := ((μ₁ : ProbabilityMeasure Y) : Measure Y)
  have : IsProbabilityMeasure ν₀ := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  obtain ⟨q, hq, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  obtain ⟨η, hacη, hbη, hrough, hS⟩ := hall t ht
  set ν_η : Measure Y := ((η : ProbabilityMeasure Y) : Measure Y)
  have : IsProbabilityMeasure ν_η := inferInstance
  refine ⟨η, hacη, hbη, hrough, ?_⟩
  -- Lift endpoint Boltzmann entropies to `ℝ` and eliminate the `K = 0` Wasserstein term.
  have hbot₀ : TauCeti.boltzmannEntropy m ν₀ ≠ ⊥ :=
    boltzmannEntropy_ne_bot_of_isFiniteMeasure m ν₀
  have hbot₁ : TauCeti.boltzmannEntropy m ν₁ ≠ ⊥ :=
    boltzmannEntropy_ne_bot_of_isFiniteMeasure m ν₁
  lift TauCeti.boltzmannEntropy m ν₀ to ℝ using ⟨hEnt₀, hbot₀⟩ with E₀ hE₀
  lift TauCeti.boltzmannEntropy m ν₁ to ℝ using ⟨hEnt₁, hbot₁⟩ with E₁ hE₁
  change TauCeti.boltzmannEntropy m ν_η ≤
    ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy m ν₀ +
      (t : ℝ) * TauCeti.boltzmannEntropy m ν₁ -
      (((0 : ℝ) / 2 * t * (1 - t) * (perturbedWassersteinSigned 0 h₀ ν₀ ν₁) ^ 2 : ℝ) : EReal)
  rw [← hE₀, ← hE₁, nonneg_curv_zero_term t (perturbedWassersteinSigned 0 h₀ ν₀ ν₁)]
  have hrhs_real : ((1 - t : ℝ) : EReal) * (E₀ : EReal) + (t : ℝ) * (E₁ : EReal) -
      ((0 : ℝ) : EReal) = (((1 - t) * E₀ + t * E₁ : ℝ) : EReal) := by
    norm_cast
    ring
  rw [hrhs_real]
  -- Pass `N' → ∞` in `(N' : EReal) * (renyiEntropy N' m · + 1)`.
  let g_real (ν : Measure Y) (N' : ℝ) : ℝ :=
    N' * (1 - (∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m).toReal)
  have hg_eq (ν : Measure Y) [IsProbabilityMeasure ν] {N' : ℝ} (hN'1 : 1 ≤ N') :
      (N' : EReal) * (TauCeti.renyiEntropy N' m ν + (ν.real Set.univ : EReal)) =
        ((g_real ν N' : ℝ) : EReal) := by
    have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
    have hne_bot : TauCeti.renyiEntropy N' m ν ≠ ⊥ := TauCeti.renyiEntropy_ne_bot hN'1
    rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0] at hne_bot ⊢
    have hfin : (∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m) ≠ ∞ := by
      intro htop; exact hne_bot (by simp [htop])
    rw [probReal_univ, ← EReal.coe_ennreal_toReal hfin]
    dsimp only [g_real]
    norm_cast
    ring
  have hlim_η : Tendsto (fun N' : ℝ ↦
      (N' : EReal) * (TauCeti.renyiEntropy N' m ν_η + (ν_η.real Set.univ : EReal)))
      atTop (𝓝 (TauCeti.boltzmannEntropy m ν_η)) :=
    TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
      (A := Set.univ) (by simp) (measure_ne_top m Set.univ)
  have hlim_0 : Tendsto (g_real ν₀) atTop (𝓝 E₀) := by
    refine tendsto_real_of_tendsto_ereal_coe ?_
    have h := TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
      (m := m) (μ := ν₀) (A := Set.univ) (by simp) (measure_ne_top m Set.univ)
    rw [← hE₀] at h
    exact h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun N' hN' ↦ hg_eq ν₀ hN')
  have hlim_1 : Tendsto (g_real ν₁) atTop (𝓝 E₁) := by
    refine tendsto_real_of_tendsto_ereal_coe ?_
    have h := TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
      (m := m) (μ := ν₁) (A := Set.univ) (by simp) (measure_ne_top m Set.univ)
    rw [← hE₁] at h
    exact h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun N' hN' ↦ hg_eq ν₁ hN')
  have hlim_rhs : Tendsto
      (fun N' : ℝ ↦ (((1 - t) * g_real ν₀ N' + t * g_real ν₁ N' : ℝ) : EReal))
      atTop (𝓝 (((1 - t) * E₀ + t * E₁ : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr ((hlim_0.const_mul (1 - t)).add (hlim_1.const_mul t))
  refine le_of_tendsto_of_tendsto hlim_η hlim_rhs ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with N' hN'_ge
  have hN'_N : N ≤ N' := (le_max_left _ _).trans hN'_ge
  have hN'1 : 1 ≤ N' := (le_max_right _ _).trans hN'_ge
  have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
  rw [hg_eq ν_η hN'1, EReal.coe_le_coe_iff]
  -- Evaluate `hS N' hN'_N` at `K = 0`.
  have hstep := hS N' hN'_N
  have hne_bot_η : TauCeti.renyiEntropy N' m ν_η ≠ ⊥ := TauCeti.renyiEntropy_ne_bot hN'1
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0] at hstep hne_bot_η
  simp only [TauCeti.distortionTau_zero_left] at hstep
  have hf₀ : Measurable fun z : Y × Y ↦ ν₀.rnDeriv m z.1 ^ (-N'⁻¹) :=
    ((Measure.measurable_rnDeriv _ _).pow_const _).comp measurable_fst
  have hf₁ : Measurable fun z : Y × Y ↦ ν₁.rnDeriv m z.2 ^ (-N'⁻¹) :=
    ((Measure.measurable_rnDeriv _ _).pow_const _).comp measurable_snd
  have : ν₀.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have : ν₁.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hm0_q : ∫⁻ z, ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ∂q =
      ∫⁻ x, ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹) ∂m := by
    have hfst : q.map Prod.fst = ν₀ := hq.fst_eq
    calc ∫⁻ z, ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ∂q
        = ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ := by
            rw [← hfst, lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _)
              measurable_fst]
      _ = ∫⁻ x, ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹) ∂m := by
            have h1 := TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg
              (m := m) (μ := ν₀) hN'0 hac₀
            rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0, neg_inj] at h1
            exact le_antisymm
              (EReal.coe_ennreal_le_coe_ennreal_iff.mp h1.ge)
              (EReal.coe_ennreal_le_coe_ennreal_iff.mp h1.le)
  have hm1_q : ∫⁻ z, ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ∂q =
      ∫⁻ y, ν₁.rnDeriv m y * ν₁.rnDeriv m y ^ (-N'⁻¹) ∂m := by
    have hsnd : q.map Prod.snd = ν₁ := hq.snd_eq
    calc ∫⁻ z, ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ∂q
        = ∫⁻ y, ν₁.rnDeriv m y ^ (-N'⁻¹) ∂ν₁ := by
            rw [← hsnd, lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _)
              measurable_snd]
      _ = ∫⁻ y, ν₁.rnDeriv m y * ν₁.rnDeriv m y ^ (-N'⁻¹) ∂m := by
            have h1 := TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg
              (m := m) (μ := ν₁) hN'0 hac₁
            rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0, neg_inj] at h1
            exact le_antisymm
              (EReal.coe_ennreal_le_coe_ennreal_iff.mp h1.ge)
              (EReal.coe_ennreal_le_coe_ennreal_iff.mp h1.le)
  rw [lintegral_add_left (hf₀.const_mul _), lintegral_const_mul _ hf₀,
    lintegral_const_mul _ hf₁, hm0_q, hm1_q, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff] at hstep
  set I_η := ∫⁻ x, ν_η.rnDeriv m x * ν_η.rnDeriv m x ^ (-N'⁻¹) ∂m
  set I_0 := ∫⁻ x, ν₀.rnDeriv m x * ν₀.rnDeriv m x ^ (-N'⁻¹) ∂m
  set I_1 := ∫⁻ y, ν₁.rnDeriv m y * ν₁.rnDeriv m y ^ (-N'⁻¹) ∂m
  have hI_η_fin : I_η ≠ ∞ := fun htop ↦ hne_bot_η (by simp [htop])
  have hI_0_fin : I_0 ≠ ∞ := by
    have hb := TauCeti.renyiEntropy_ne_bot (m := m) (μ := ν₀) hN'1
    rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0] at hb
    change -(I_0 : EReal) ≠ ⊥ at hb
    exact fun htop ↦ hb (by simp [htop])
  have hI_1_fin : I_1 ≠ ∞ := by
    have hb := TauCeti.renyiEntropy_ne_bot (m := m) (μ := ν₁) hN'1
    rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0] at hb
    change -(I_1 : EReal) ≠ ⊥ at hb
    exact fun htop ↦ hb (by simp [htop])
  have hreal_le := ENNReal.toReal_mono hI_η_fin hstep
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_0_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_1_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1] at hreal_le
  dsimp only [g_real]
  nlinarith

end FlatRoughCDToRoughCurv

/-! ### 5. Non-Negative Rough Curvature on Polytopal Graphs (`lem_nPolytopal_graph_nonnegBS`) -/

section PolytopalGraphNonnegCurvature

/-- Canonical linear isometry `Euc a ≃ₗᵢ[ℝ] Euc b` along `a = b`. -/
def eucDimCast {a b : ℕ} (hab : a = b) : Euc a ≃ₗᵢ[ℝ] Euc b := by
  subst hab
  exact LinearIsometryEquiv.refl ℝ (Euc a)

/-- Injective vertex embedding `P.Vertex ↪ Euc (N - 1)` for `2 ≤ N`: uses `schlegelVertexEmbedding`
(hence `schlegelEmbedding`) for `3 ≤ N`, and unwraps radial directions on `RoundSphere 1 0 1` via
`circleUnwrap 0` for `N = 2`. -/
def polytopePlanarVertexEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    P.Vertex ↪ Euc (N - 1) :=
  if hN3 : 3 ≤ N then
    schlegelVertexEmbedding P hN3
  else
    let L₂ : Euc N ≃ₗᵢ[ℝ] Euc 2 := eucDimCast (by omega : N = 2)
    let L₁ : Euc 1 ≃ₗᵢ[ℝ] Euc (N - 1) := eucDimCast (by omega : 1 = N - 1)
    let c₀ := schlegelCenter P
    let hc₀ := schlegelCenter_mem_interior P
    let toSphere2 (v : P.Vertex) : Metric.sphere (0 : Euc 2) 1 :=
      ⟨L₂ (unitRadialProj c₀ v.1), by
        rw [mem_sphere_zero_iff_norm, L₂.norm_map]
        exact mem_sphere_zero_iff_norm.mp
          (unitRadialProj_mem_sphere (frontier_ne_center hc₀
            (P.vertex_mem_frontier (by omega) v)))⟩
    { toFun := fun v ↦
        L₁ (EuclideanSpace.single (0 : Fin 1)
          (circleUnwrap 0 (RoundSphere.ofSphere (toSphere2 v))))
      inj' := fun u v huv ↦ by
        have h1 := L₁.injective huv
        have h2 : circleUnwrap 0 (RoundSphere.ofSphere (toSphere2 u)) =
            circleUnwrap 0 (RoundSphere.ofSphere (toSphere2 v)) := by
          simpa using congrArg (fun z : Euc 1 ↦ z (0 : Fin 1)) h1
        have h3 := congrArg circleParam h2
        rw [circleParam_circleUnwrap, circleParam_circleUnwrap] at h3
        have h4 : L₂ (unitRadialProj c₀ u.1) = L₂ (unitRadialProj c₀ v.1) :=
          congrArg (fun p : RoundSphere 1 0 1 ↦ p.toSphere.1) h3
        have h5 : radialProj c₀ 1 u.1 = radialProj c₀ 1 v.1 := by
          have := L₂.injective h4
          rw [unitRadialProj_eq_radialProj_sub, unitRadialProj_eq_radialProj_sub] at this
          exact sub_left_inj.mp this
        exact Subtype.ext (radialProj_injOn_frontier P hc₀ one_pos
          (P.vertex_mem_frontier (by omega) u)
          (P.vertex_mem_frontier (by omega) v) h5) }

/-- Half-width $R_B > 0$ of a compact cube $[-R_B, R_B]^{N-1} \subset \mathbb{R}^{N-1}$ strictly
enclosing the embedded vertices of `P`. -/
def polytopeBoxHalfWidth {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun v : P.Vertex ↦
    ‖polytopePlanarVertexEmbedding P hN v‖) + 1

theorem polytopeBoxHalfWidth_pos {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    0 < polytopeBoxHalfWidth P hN := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  have hle : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun v : P.Vertex ↦
      ‖polytopePlanarVertexEmbedding P hN v‖ :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun v : P.Vertex ↦ ‖polytopePlanarVertexEmbedding P hN v‖)
        (Finset.mem_univ v₀))
  unfold polytopeBoxHalfWidth
  linarith

/-- Injective vertex embedding into `BoxCarrier (N - 1) (polytopeBoxHalfWidth P hN)`. -/
def polytopeBoxVertexEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    P.Vertex ↪ BoxCarrier (N - 1) (polytopeBoxHalfWidth P hN) where
  toFun v :=
    ⟨polytopePlanarVertexEmbedding P hN v, fun i ↦ by
      have hcoord : |polytopePlanarVertexEmbedding P hN v i| ≤
          ‖polytopePlanarVertexEmbedding P hN v‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (polytopePlanarVertexEmbedding P hN v) i
      have hsup : ‖polytopePlanarVertexEmbedding P hN v‖ ≤
          Finset.univ.sup' Finset.univ_nonempty fun q : P.Vertex ↦
            ‖polytopePlanarVertexEmbedding P hN q‖ :=
        Finset.le_sup' (fun q : P.Vertex ↦ ‖polytopePlanarVertexEmbedding P hN q‖)
          (Finset.mem_univ v)
      obtain ⟨h1, h2⟩ := abs_le.mp (hcoord.trans hsup)
      unfold polytopeBoxHalfWidth
      exact ⟨by linarith, by linarith⟩⟩
  inj' u v huv :=
    (polytopePlanarVertexEmbedding P hN).injective (congrArg Subtype.val huv)

/-- Indexed finite net `Fin (Fintype.card P.Vertex) ↪ BoxCarrier (N - 1) R_B`. -/
def polytopeBoxNet {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    Fin (Fintype.card P.Vertex) ↪ BoxCarrier (N - 1) (polytopeBoxHalfWidth P hN) :=
  (Fintype.equivFin P.Vertex).symm.toEmbedding.trans (polytopeBoxVertexEmbedding P hN)

/-- Tie-broken Euclidean Voronoi cell on `BoxCarrier (N - 1) R_B` associated to
`u : CombGraphVertex P`. -/
def combGraphBoxCell {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) (u : CombGraphVertex P) :
    Set (BoxCarrier (N - 1) (polytopeBoxHalfWidth P hN)) :=
  voronoiCell (polytopeBoxNet P hN) (Fintype.equivFin P.Vertex u)

theorem measurableSet_combGraphBoxCell {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    (u : CombGraphVertex P) :
    MeasurableSet (combGraphBoxCell P hN u) :=
  measurableSet_voronoiCell (polytopeBoxNet P hN) _

theorem pairwise_disjoint_combGraphBoxCell {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    Pairwise (Disjoint on combGraphBoxCell P hN) :=
  fun _ _ hne ↦ pairwise_disjoint_voronoiCell (polytopeBoxNet P hN)
    ((Fintype.equivFin P.Vertex).injective.ne hne)

theorem iUnion_combGraphBoxCell {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    (⋃ u : CombGraphVertex P, combGraphBoxCell P hN u) = Set.univ := by
  have hk : 0 < Fintype.card P.Vertex :=
    lt_of_lt_of_le (by omega : 0 < 3) (P.card_vertex_ge_three hN)
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (iUnion_voronoiCell hk (polytopeBoxNet P hN) ▸ mem_univ x)
  exact ⟨(Fintype.equivFin P.Vertex).symm i, by simpa [combGraphBoxCell] using hi⟩

theorem combGraphBoxCell_mass_pos {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    (u : CombGraphVertex P) :
    0 < (BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference (combGraphBoxCell P hN u) := by
  have := isOpenPosMeasure_boxMeasure (N - 1) (polytopeBoxHalfWidth_pos P hN)
  rw [BoxMMS_reference]
  obtain ⟨r, hr, hsub⟩ :=
    exists_ball_subset_voronoiCell (polytopeBoxNet P hN) (Fintype.equivFin P.Vertex u)
  exact lt_of_lt_of_le
    (Metric.measure_ball_pos (boxMeasure (N - 1) (polytopeBoxHalfWidth P hN)) _ hr)
    (measure_mono hsub)

/-- Discretized Euclidean-box Voronoi measure on `CombGraphVertex P`. -/
def combGraphBoxMeasure {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    Measure (CombGraphVertex P) :=
  ∑ u : CombGraphVertex P,
    (BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference (combGraphBoxCell P hN u) •
      Measure.dirac u

instance instIsFiniteMeasureCombGraphBoxMeasure {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    IsFiniteMeasure (combGraphBoxMeasure P hN) :=
  isFiniteMeasure_sum_smul_dirac _ (combGraphBoxCell P hN)

/-- Bundled combinatorial $1$-skeleton metric-measure space $(V(G), d_G, m_h)$ induced by Voronoi
discretization of the Euclidean box $[-R_B, R_B]^{N-1}$. -/
def combGraphBoxMMS {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    TauCeti.MetricMeasureSpace (CombGraphVertex P) :=
  TauCeti.MetricMeasureSpace.ofFinite (combGraphBoxMeasure P hN)

@[simp]
theorem combGraphBoxMMS_support_eq_univ {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    (combGraphBoxMMS P hN).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, combGraphBoxMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  ext u
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have huU : u ∈ U := mem_of_mem_nhds hU
  have hU_meas : MeasurableSet U := DiscreteMeasurableSpace.forall_measurableSet U
  have hpos := combGraphBoxCell_mass_pos P hN u
  have hle : (BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference (combGraphBoxCell P hN u) ≤
      combGraphBoxMeasure P hN U := by
    have hterm : (BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference
        (combGraphBoxCell P hN u) =
        ((BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference (combGraphBoxCell P hN u) •
          Measure.dirac u) U := by
      simp [Measure.dirac_apply' u hU_meas, huU]
    rw [hterm, combGraphBoxMeasure, VoronoiDiscretization.measure_finset_sum_apply]
    exact Finset.single_le_sum
      (f := fun v : CombGraphVertex P ↦
        ((BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)).reference (combGraphBoxCell P hN v) •
          Measure.dirac v) U)
      (fun _ _ ↦ zero_le) (Finset.mem_univ u)
  exact lt_of_lt_of_le hpos hle

/-- Weak additive Euclidean-vs.-combinatorial metric distortion scale $h_0(G) > 0$. -/
def polytopeGraphWeakScale {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) : ℝ :=
  let R_vor := 2 * Real.sqrt ((N - 1 : ℕ) : ℝ) * polytopeBoxHalfWidth P hN
  let D_lift := Finset.univ.sup' Finset.univ_nonempty
    fun p : CombGraphVertex P × CombGraphVertex P ↦
      dist (polytopeBoxVertexEmbedding P hN p.1) (polytopeBoxVertexEmbedding P hN p.2) -
        dist p.1 p.2
  let D_push := Finset.univ.sup' Finset.univ_nonempty
    fun p : CombGraphVertex P × CombGraphVertex P ↦
      dist p.1 p.2 -
        dist (polytopeBoxVertexEmbedding P hN p.1) (polytopeBoxVertexEmbedding P hN p.2)
  4 * R_vor + D_lift + D_push

/-- Explicit rough distortion constant $C_G > 0$ for `lem_nPolytopal_graph_nonnegBS` and
`lem_threePolytopal_graph_nonnegBS`. -/
def polytopeGraphDistortion {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) : ℝ :=
  max (polytopeGraphWeakScale P hN)
    (Real.sqrt (2 * (P.combDiam : ℝ) * polytopeGraphWeakScale P hN))

/-- **Lemma (`lem_nPolytopal_graph_nonnegBS`, `lem:n-polytopal-graph-nonnegBS`)**:
For every full-dimensional convex $N$-polytope `P` (`2 ≤ N`), embedding `P.Vertex` into the
compact Euclidean box `BoxMMS (N - 1) (polytopeBoxHalfWidth P hN)` (via `schlegelEmbedding` for
`3 ≤ N` and `circleUnwrap` for `N = 2`) yields an explicit rough scale
`C_G := polytopeGraphDistortion P hN > 0` such that `(combGraphBoxMMS P hN)` has full support
`Set.univ`, satisfies strong `RoughCDs (combGraphBoxMMS P hN) C_G 0 (N - 1)`, and satisfies
`RoughCurv (combGraphBoxMMS P hN) h 0` for all `h > C_G`. -/
theorem lem_nPolytopal_graph_nonnegBS {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    let C_G := polytopeGraphDistortion P hN
    0 < C_G ∧
      (combGraphBoxMMS P hN).support = Set.univ ∧
      RoughCDs (combGraphBoxMMS P hN) C_G 0 ((N - 1 : ℕ) : ℝ) ∧
      ∀ ⦃h : ℝ⦄, C_G < h → RoughCurv (combGraphBoxMMS P hN) h 0 := by
  dsimp only
  have hm1 : 1 ≤ N - 1 := by omega
  have hm1_real : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  set R_B := polytopeBoxHalfWidth P hN
  have hR_B : 0 < R_B := polytopeBoxHalfWidth_pos P hN
  set R_vor := 2 * Real.sqrt ((N - 1 : ℕ) : ℝ) * R_B
  have hR_vor_pos : 0 < R_vor :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by exact_mod_cast hm1))) hR_B
  obtain ⟨u₀⟩ := (inferInstance : Nonempty (CombGraphVertex P))
  let f_lift (p : CombGraphVertex P × CombGraphVertex P) : ℝ :=
    dist (polytopeBoxVertexEmbedding P hN p.1) (polytopeBoxVertexEmbedding P hN p.2) - dist p.1 p.2
  let f_push (p : CombGraphVertex P × CombGraphVertex P) : ℝ :=
    dist p.1 p.2 - dist (polytopeBoxVertexEmbedding P hN p.1) (polytopeBoxVertexEmbedding P hN p.2)
  set D_lift := Finset.univ.sup' Finset.univ_nonempty f_lift
  set D_push := Finset.univ.sup' Finset.univ_nonempty f_push
  have hD_lift_nn : 0 ≤ D_lift := by
    have h0 : 0 ≤ f_lift (u₀, u₀) := by
      dsimp only [f_lift]
      rw [dist_self, dist_self, sub_self]
    exact h0.trans (Finset.le_sup' f_lift (Finset.mem_univ (u₀, u₀)))
  have hD_push_nn : 0 ≤ D_push := by
    have h0 : 0 ≤ f_push (u₀, u₀) := by
      dsimp only [f_push]
      rw [dist_self, dist_self, sub_self]
    exact h0.trans (Finset.le_sup' f_push (Finset.mem_univ (u₀, u₀)))
  set h₀ := polytopeGraphWeakScale P hN
  have hh₀_eq : h₀ = 4 * R_vor + D_lift + D_push := rfl
  have hh₀_pos : 0 < h₀ := by rw [hh₀_eq]; linarith
  set C_G := polytopeGraphDistortion P hN
  have hC_G_pos : 0 < C_G := hh₀_pos.trans_le (le_max_left _ _)
  -- Step 1: Transfer `CD(0, N - 1)` from `BoxMMS` to `combGraphBoxMMS` via metric coupling.
  have hCD_box : (BoxMMS (N - 1) R_B).CurvatureDimension 0 ((N - 1 : ℕ) : ℝ) :=
    boxMMS_curvatureDimension_zero hm1 hR_B
  have hbox_dist (x y : BoxCarrier (N - 1) R_B) : dist x y ≤ R_vor :=
    (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ x) (mem_univ y)).trans
      (diam_univ_boxCarrier_le (N - 1) hR_B.le)
  have hlift (u v : CombGraphVertex P)
      (x₁ : BoxCarrier (N - 1) R_B) (_hx₁ : x₁ ∈ combGraphBoxCell P hN u)
      (x₂ : BoxCarrier (N - 1) R_B) (_hx₂ : x₂ ∈ combGraphBoxCell P hN v) :
      dist x₁ x₂ ≤ dist u v + (2 * R_vor + D_lift) := by
    set pu := polytopeBoxVertexEmbedding P hN u
    set pv := polytopeBoxVertexEmbedding P hN v
    have h1 : dist x₁ pu ≤ R_vor := hbox_dist x₁ pu
    have h2 : dist pv x₂ ≤ R_vor := hbox_dist pv x₂
    have htri := dist_triangle4 x₁ pu pv x₂
    have hdiff : dist pu pv - dist u v ≤ D_lift :=
      Finset.le_sup' f_lift (Finset.mem_univ (u, v))
    linarith
  have hpush (u v : CombGraphVertex P)
      (x₁ : BoxCarrier (N - 1) R_B) (_hx₁ : x₁ ∈ combGraphBoxCell P hN u)
      (x₂ : BoxCarrier (N - 1) R_B) (_hx₂ : x₂ ∈ combGraphBoxCell P hN v) :
      dist u v ≤ dist x₁ x₂ + (2 * R_vor + D_push) := by
    set pu := polytopeBoxVertexEmbedding P hN u
    set pv := polytopeBoxVertexEmbedding P hN v
    have h1 : dist pu x₁ ≤ R_vor := hbox_dist pu x₁
    have h2 : dist x₂ pv ≤ R_vor := hbox_dist x₂ pv
    have htri := dist_triangle4 pu x₁ x₂ pv
    have hdiff : dist u v - dist pu pv ≤ D_push :=
      Finset.le_sup' f_push (Finset.mem_univ (u, v))
    linarith
  have hweak : RoughCD (combGraphBoxMMS P hN) h₀ 0 ((N - 1 : ℕ) : ℝ) :=
    roughCD_of_metricCoupling_partition
      (BoxMMS (N - 1) R_B) hm1_real hCD_box
      (combGraphBoxCell P hN) (measurableSet_combGraphBoxCell P hN)
      (pairwise_disjoint_combGraphBoxCell P hN) (iUnion_combGraphBoxCell P hN)
      (combGraphBoxCell_mass_pos P hN)
      (by positivity : 0 ≤ 2 * R_vor + D_lift) (by positivity : 0 ≤ 2 * R_vor + D_push)
      (by rw [hh₀_eq]; linarith)
      hlift hpush
  -- Step 2: Upgrade weak `h₀-CD` to strong `C_G-CD^s(0, N - 1)`.
  have hstrong_raw := roughCDs_of_roughCD_of_diam_le
    (Nat.cast_nonneg P.combDiam) hh₀_pos.le le_rfl hm1_real
    (CombGraphVertex.diam_univ_eq_combDiam P).le hweak
  have hCDs : RoughCDs (combGraphBoxMMS P hN) C_G 0 ((N - 1 : ℕ) : ℝ) :=
    hstrong_raw.mono_h hm1_real (Real.sqrt_nonneg _) (le_max_right _ _)
  -- Step 3: For every `h > C_G`, `h₀ ≤ C_G ≤ h` gives `RoughCD ... h 0 (N - 1)` hence `RoughCurv`.
  refine ⟨hC_G_pos, combGraphBoxMMS_support_eq_univ P hN, hCDs, fun h hh ↦ ?_⟩
  have hh_ge : h₀ ≤ h := (le_max_left _ _).trans hh.le
  exact roughCurv_zero_of_roughCD_zero hm1_real (hweak.mono_h hm1_real hh₀_pos.le hh_ge)

/-- **Lemma (`lem_threePolytopal_graph_nonnegBS`, `lem:3-polytopal-graph-nonnegBS`)**:
Specializing `lem_nPolytopal_graph_nonnegBS` to full-dimensional convex $3$-polytopes
`P : ConvexPolytope 3` (`N = 3`, ambient box dimension `N - 1 = 2`) gives `C_G > 0` such that
`combGraphBoxMMS P` satisfies strong `RoughCDs (combGraphBoxMMS P _) C_G 0 2` and
`RoughCurv (combGraphBoxMMS P _) h 0` for all `h > C_G`. -/
theorem lem_threePolytopal_graph_nonnegBS (P : ConvexPolytope 3) :
    let C_G := polytopeGraphDistortion P (by decide)
    0 < C_G ∧
      (combGraphBoxMMS P (by decide)).support = Set.univ ∧
      RoughCDs (combGraphBoxMMS P (by decide)) C_G 0 2 ∧
      ∀ ⦃h : ℝ⦄, C_G < h → RoughCurv (combGraphBoxMMS P (by decide)) h 0 := by
  obtain ⟨hC, hsupp, hCDs, hcurv⟩ := lem_nPolytopal_graph_nonnegBS P (by decide)
  have htwo : (((3 - 1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [htwo] at hCDs
  exact ⟨hC, hsupp, hCDs, hcurv⟩

end PolytopalGraphNonnegCurvature

end RoughRicciPolytopes

end
