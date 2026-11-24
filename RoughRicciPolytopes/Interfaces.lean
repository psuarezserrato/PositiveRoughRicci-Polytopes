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

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Analysis.Convex.Polyhedron.Face
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance

/-!
# Shared Interfaces for Positive Rough Ricci Curvature on Polytopal Graphs

This module freezes the core definitions and type contracts (`M0`) shared across all formalization
modules for Pablo Suárez-Serrato, *"Positive rough Ricci curvature on polytopal graphs"*
(`RoughRicciPolytopal-Nov26.tex`, November 2026):

1. `Euc N`, `ConvexPolytope N`, `ConvexPolytope.vertices`, `ConvexPolytope.Vertex`,
   `ConvexPolytope.oneSkeleton`, and `ConvexPolytope.combDiam` ($\Delta$).
2. Weak and strong $h$-rough $t$-intermediate points (`IsRoughIntermediate`,
   `IsRoughGeodesicSpace`, `IsStrongRoughIntermediate`, Definition 1).
3. Perturbed $2$-Wasserstein distances $d_W^{\pm h}$ (`perturbedWassersteinEDistPlus`,
   `perturbedWassersteinEDistMinus`, `perturbedWassersteinPlus`, `perturbedWassersteinMinus`,
   Definition 2).
4. Bounded-support absolutely continuous probability domain $\mathcal{P}_\infty(M)$
   (`IsBoundedSupportAbsCont`, coinciding with $\mathcal{P}_2^{\mathrm{ac}}(M)$ on bounded/compact
   or finite spaces) and rough synthetic curvature conditions (`roughTheta`, `RoughCurv`,
   `RoughCD`, `RoughCDs`, Definitions 3 and 4).
5. Tie-broken disjoint Borel Voronoi discretizations (`voronoiCell`, `VoronoiDiscretization`,
   Definition 5) together with measurability, pairwise disjointness, partition covering, and
   unconditional full support under `IsOpenPosMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal BigOperators Function

namespace RoughRicciPolytopes

/-! ### 1. Full-Dimensional Convex $N$-Polytopes and $1$-Skeleta -/

/-- Ambient Euclidean space $\mathbb{R}^N$ equipped with the standard $\ell^2$ inner product. -/
abbrev Euc (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- A full-dimensional compact convex $N$-polytope $P \subset \mathbb{R}^N$, presented as the
convex hull of a finite spanning point set with nonempty topological interior. -/
structure ConvexPolytope (N : ℕ) where
  /-- Underlying compact convex polytope $P \subseteq \mathbb{R}^N$. -/
  carrier : Set (Euc N)
  /-- Witnessing finite spanning set with `carrier = convexHull ℝ ↑pts`. -/
  pts : Finset (Euc N)
  /-- Convex-hull presentation of `carrier`. -/
  carrier_eq_convexHull : carrier = convexHull ℝ (pts : Set (Euc N))
  /-- Full-dimensionality: $\mathrm{int}(P) \neq \emptyset$. -/
  interior_nonempty : (interior carrier).Nonempty

namespace ConvexPolytope

variable {N : ℕ} (P : ConvexPolytope N)

/-- Every `ConvexPolytope` is a convex subset of $\mathbb{R}^N$. -/
theorem convex : Convex ℝ P.carrier := by
  rw [P.carrier_eq_convexHull]
  exact convex_convexHull ℝ (P.pts : Set (Euc N))

/-- Every `ConvexPolytope` is nonempty, since its interior is nonempty. -/
theorem nonempty : P.carrier.Nonempty :=
  P.interior_nonempty.mono interior_subset

/-- Every `ConvexPolytope` is compact, being the convex hull of a finite set. -/
theorem isCompact : IsCompact P.carrier := by
  rw [P.carrier_eq_convexHull]
  exact P.pts.finite_toSet.isCompact_convexHull ℝ

/-- Every `ConvexPolytope` is closed. -/
theorem isClosed : IsClosed P.carrier :=
  P.isCompact.isClosed

/-- Every `ConvexPolytope` is bounded. -/
theorem isBounded : Bornology.IsBounded P.carrier :=
  P.isCompact.isBounded

/-- The $0$-dimensional faces (extreme points / vertices) of $P$. -/
def vertices : Set (Euc N) :=
  P.carrier.extremePoints ℝ

/-- A convex polytope has finitely many vertices, as extreme points of `convexHull ℝ ↑P.pts`
belong to `P.pts`. -/
theorem finite_vertices : P.vertices.Finite := by
  refine P.pts.finite_toSet.subset ?_
  rw [vertices, P.carrier_eq_convexHull]
  exact extremePoints_convexHull_subset

/-- The finite type of vertices of $P$. -/
abbrev Vertex : Type := ↥P.vertices

instance instFintypeVertex : Fintype P.Vertex :=
  P.finite_vertices.fintype

instance instDecidableEqVertex : DecidableEq P.Vertex :=
  Classical.decEq P.Vertex

/-- The $1$-skeleton graph $G(P) = (V, E)$ of a convex polytope $P$: distinct vertices $u \neq v$
are adjacent iff the closed segment $[u, v]$ is an exposed $1$-face of $P$. -/
def oneSkeleton : SimpleGraph P.Vertex where
  Adj u v := u ≠ v ∧ IsExposed ℝ P.carrier (segment ℝ u.1 v.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [segment_symm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Combinatorial diameter $\Delta := \mathrm{diam}(G(P))$ of the $1$-skeleton of $P$. -/
def combDiam : ℕ :=
  P.oneSkeleton.diam

end ConvexPolytope

/-! ### 2. Weak and Strong $h$-Rough Intermediate Points (Definition 1) -/

/-- Weak $h$-rough $t$-intermediate point (`def:h-rough-geodesic-space`):
$d(x_0, x_t) \le t\,d(x_0, x_1) + h$ and $d(x_t, x_1) \le (1 - t)\,d(x_0, x_1) + h$. -/
def IsRoughIntermediate {X : Type*} [PseudoMetricSpace X]
    (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
  dist x₀ xₜ ≤ t * dist x₀ x₁ + h ∧ dist xₜ x₁ ≤ (1 - t) * dist x₀ x₁ + h

/-- An $h$-rough geodesic space (`def:h-rough-geodesic-space`): every pair of points admits an
$h$-rough $t$-intermediate point for every $t \in [0, 1]$. -/
def IsRoughGeodesicSpace (X : Type*) [PseudoMetricSpace X] (h : ℝ) : Prop :=
  ∀ (x₀ x₁ : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ xₜ : X, IsRoughIntermediate h x₀ x₁ t xₜ

/-- Strong $h$-rough $t$-intermediate point (Bonciocat 2014):
$(1 - t)\,d(x_0, x_t)^2 + t\,d(x_t, x_1)^2 \le t(1 - t)\,d(x_0, x_1)^2 + h^2$. -/
def IsStrongRoughIntermediate {X : Type*} [PseudoMetricSpace X]
    (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
  (1 - t) * (dist x₀ xₜ) ^ 2 + t * (dist xₜ x₁) ^ 2 ≤
    t * (1 - t) * (dist x₀ x₁) ^ 2 + h ^ 2

/-! ### 3. Perturbed Wasserstein Distances $d_W^{\pm h}$ (Definition 2) -/

/-- Extended-real perturbed $2$-Wasserstein distance $d_W^{+h}(\nu_0, \nu_1)$ with truncated cost
$((d(x_0, x_1) - h)_+)^2$ (`def:h-Wasserstein-distance`). -/
def perturbedWassersteinEDistPlus {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (h : ℝ) (ν₀ ν₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
    (∫⁻ p, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) ∂q) ^ (1 / 2 : ℝ)

/-- Extended-real perturbed $2$-Wasserstein distance $d_W^{-h}(\nu_0, \nu_1)$ with shifted cost
$((d(x_0, x_1) + h)_+)^2$ (`def:h-Wasserstein-distance`). -/
def perturbedWassersteinEDistMinus {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (h : ℝ) (ν₀ ν₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (q : Measure (X × X)) (_ : TauCeti.IsCoupling q ν₀ ν₁),
    (∫⁻ p, ENNReal.ofReal ((max (dist p.1 p.2 + h) 0) ^ 2) ∂q) ^ (1 / 2 : ℝ)

/-- Real-valued perturbed $2$-Wasserstein distance $d_W^{+h}(\nu_0, \nu_1)$. -/
def perturbedWassersteinPlus {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  (perturbedWassersteinEDistPlus h ν₀ ν₁).toReal

/-- Real-valued perturbed $2$-Wasserstein distance $d_W^{-h}(\nu_0, \nu_1)$. -/
def perturbedWassersteinMinus {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  (perturbedWassersteinEDistMinus h ν₀ ν₁).toReal

/-- Signed choice of $d_W^{+h}$ (when $K \ge 0$) vs. $d_W^{-h}$ (when $K < 0$) entering the
Bonciocat–Sturm rough Boltzmann curvature inequality. -/
def perturbedWassersteinSigned {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (K h : ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  if 0 ≤ K then perturbedWassersteinPlus h ν₀ ν₁ else perturbedWassersteinMinus h ν₀ ν₁

/-! ### 4. Bounded-Support Domain $\mathcal{P}_\infty(M)$ and Rough Curvature (Defs. 3 & 4) -/

section RoughCurvature

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Membership in Sturm's bounded-support absolutely continuous probability space
$\mathcal{P}_\infty(M, d, m)$, matching the endpoint hypotheses of
`TauCeti.MetricMeasureSpace.CurvatureDimension`. -/
structure IsBoundedSupportAbsCont (M : TauCeti.MetricMeasureSpace X) (ν : Measure X) : Prop where
  /-- $\nu$ is a probability measure. -/
  isProbability : IsProbabilityMeasure ν
  /-- $\nu$ is absolutely continuous with respect to the reference measure $m$. -/
  absCont : ν ≪ M.reference
  /-- The topological support of $\nu$ is bounded in $(X, d)$. -/
  bounded_support : Bornology.IsBounded ν.support

/-- On any bounded metric space (in particular on every compact or finite metric space such as
$S^N$, compact boxes $B \subset \mathbb{R}^{N-1}$, and finite graphs), $\mathcal{P}_\infty(M)$
coincides identically with the space of absolutely continuous probability measures
$\mathcal{P}_2^{\mathrm{ac}}(M)$. -/
theorem isBoundedSupportAbsCont_iff_absCont_of_boundedSpace [BoundedSpace X]
    (M : TauCeti.MetricMeasureSpace X) (ν : Measure X) :
    IsBoundedSupportAbsCont M ν ↔ IsProbabilityMeasure ν ∧ ν ≪ M.reference :=
  ⟨fun h => ⟨h.isProbability, h.absCont⟩,
    fun h => ⟨h.1, h.2, BoundedSpace.bounded_univ.subset (subset_univ _)⟩⟩

/-- Rough distance shift $\theta_h(\theta)$ from Definition 4 (`def:h-CDs-KN`):
$(d - h)_+$ when $K \ge 0$, and $d + h$ when $K < 0$. -/
def roughTheta (K h θ : ℝ) : ℝ :=
  if 0 ≤ K then max (θ - h) 0 else θ + h

/-- Bonciocat–Sturm rough Boltzmann curvature bound $\mathrm{h\text{-}Curv}(M, d, m) \ge K$
(Definition 3, `def:h-curv`). -/
def RoughCurv (M : TauCeti.MetricMeasureSpace X) (h K : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ →
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ η : TauCeti.WassersteinSpace 2 X,
        ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
        Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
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

/-- Weak rough curvature-dimension condition $h\text{-}CD(K, N)$ (Bonciocat 2014, Definition 4,
`def:h-CDs-KN`). -/
def RoughCD (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

/-- Strong rough curvature-dimension condition $h\text{-}CD^s(K, N)$ (Bonciocat 2014,
Definition 4, `def:h-CDs-KN`), replacing weak $h$-rough intermediate points in
$(\mathcal{P}_2(X), d_W)$ by strong $h$-rough intermediate points. -/
def RoughCDs (M : TauCeti.MetricMeasureSpace X) (h K N : ℝ) : Prop :=
  ∀ ⦃μ₀ μ₁ : TauCeti.WassersteinSpace 2 X⦄,
    ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference →
    Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support →
    Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support →
    ∃ q : Measure (X × X),
      TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ η : TauCeti.WassersteinSpace 2 X,
          ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((η : ProbabilityMeasure X) : Measure X).support ∧
          IsStrongRoughIntermediate h μ₀ μ₁ t η ∧
          ∀ N' ≥ N,
            TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
              -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (roughTheta K h (dist z.1 z.2)) *
                  ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
                TauCeti.distortionTau K N' t (roughTheta K h (dist z.1 z.2)) *
                  ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹))
                  ∂q : ℝ≥0∞) : EReal)

end RoughCurvature

/-! ### 5. Tie-Broken Disjoint Borel Voronoi Discretizations (Definition 5) -/

section Voronoi

/-- Canonical tie-broken Borel Voronoi cell associated to an injective finite net `pts : Fin k ↪ X`:
$A_i := \{x \in X \mid (\forall j,\, d(x, x_i) \le d(x, x_j)) \land
(\forall j < i,\, d(x, x_i) < d(x, x_j))\}$. -/
def voronoiCell {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (pts : Fin k ↪ X) (i : Fin k) : Set X :=
  {x : X | (∀ j : Fin k, dist x (pts i) ≤ dist x (pts j)) ∧
    (∀ j : Fin k, j < i → dist x (pts i) < dist x (pts j))}

/-- Every tie-broken Voronoi cell is a Borel measurable set. -/
theorem measurableSet_voronoiCell {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {k : ℕ} (pts : Fin k ↪ X) (i : Fin k) :
    MeasurableSet (voronoiCell pts i) := by
  have hle : MeasurableSet {x : X | ∀ j : Fin k, dist x (pts i) ≤ dist x (pts j)} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun j =>
      (isClosed_le (continuous_id'.dist continuous_const)
        (continuous_id'.dist continuous_const)).measurableSet
  have hlt : MeasurableSet {x : X | ∀ j : Fin k, j < i → dist x (pts i) < dist x (pts j)} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_id'.dist continuous_const)
          (continuous_id'.dist continuous_const)).measurableSet
  exact hle.inter hlt

/-- Distinct tie-broken Voronoi cells are disjoint. -/
theorem pairwise_disjoint_voronoiCell {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (pts : Fin k ↪ X) : Pairwise (Disjoint on voronoiCell pts) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (lt_of_le_of_lt (hxi.1 j) (hxj.2 i hlt)).false
  · exact (lt_of_le_of_lt (hxj.1 i) (hxi.2 j hgt)).false

/-- When $k \ge 1$, the tie-broken Voronoi cells cover the entire space $X$. -/
theorem iUnion_voronoiCell {X : Type*} [PseudoMetricSpace X] {k : ℕ} (hk : 0 < k)
    (pts : Fin k ↪ X) : (⋃ i : Fin k, voronoiCell pts i) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k => dist x (pts j)) hne
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun i => ∀ j : Fin k, dist x (pts i) ≤ dist x (pts j))
  have hSne : S.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun j => hm j (Finset.mem_univ j)⟩⟩
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, ?_⟩
  intro j hj
  by_contra hnot
  have hle : dist x (pts j) ≤ dist x (pts (S.min' hSne)) := le_of_not_gt hnot
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun l =>
    hle.trans ((Finset.mem_filter.mp (Finset.min'_mem S hSne)).2 l)⟩
  exact (not_le_of_gt hj) (Finset.min'_le S j hjS)

/-- Each net center `pts i` belongs to its own tie-broken Voronoi cell. -/
theorem pts_mem_voronoiCell {X : Type*} [MetricSpace X] {k : ℕ}
    (pts : Fin k ↪ X) (i : Fin k) : pts i ∈ voronoiCell pts i := by
  refine ⟨fun j => by simp [dist_nonneg], fun j hj => ?_⟩
  simpa [dist_self] using dist_pos.mpr (pts.injective.ne hj.ne')

/-- For each center `pts i` of an injective finite net, an open ball around `pts i` of positive
radius is contained inside `voronoiCell pts i`. -/
theorem exists_ball_subset_voronoiCell {X : Type*} [MetricSpace X] {k : ℕ}
    (pts : Fin k ↪ X) (i : Fin k) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (pts i) r ⊆ voronoiCell pts i := by
  classical
  let others : Finset (Fin k) := Finset.univ.erase i
  by_cases hne : others.Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ :=
      Finset.exists_min_image others (fun j => dist (pts i) (pts j)) hne
    have hpos : 0 < dist (pts i) (pts j₀) :=
      dist_pos.mpr (pts.injective.ne (Finset.ne_of_mem_erase hj₀).symm)
    refine ⟨dist (pts i) (pts j₀) / 2, half_pos hpos, fun x hx => ?_⟩
    have hxi : dist x (pts i) < dist (pts i) (pts j₀) / 2 := mem_ball.mp hx
    have hlt_all : ∀ j : Fin k, j ≠ i → dist x (pts i) < dist x (pts j) := by
      intro j hji
      have hge : dist (pts i) (pts j₀) ≤ dist (pts i) (pts j) :=
        hmin j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have htri : dist (pts i) (pts j) ≤ dist x (pts i) + dist x (pts j) := by
        simpa [dist_comm] using dist_triangle (pts i) x (pts j)
      linarith
    refine ⟨fun j => ?_, fun j hj => hlt_all j hj.ne⟩
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact (hlt_all j hji).le
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    have hall : ∀ j : Fin k, j = i := by
      intro j
      by_contra hji
      exact hne ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    exact ⟨fun j => by rw [hall j], fun j hj => (hj.ne (hall j)).elim⟩

/-- Bundled standard Voronoi discretization (`def:voronoi-discretization`) of a finite-measure
metric-measure space $(X, d, m)$ at an injective finite net `pts : Fin k ↪ X` of cell radius
bound $R$. -/
structure VoronoiDiscretization {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference] where
  /-- Number of Voronoi centers ($k \ge 1$). -/
  k : ℕ
  /-- Positivity of the number of centers. -/
  hk : 0 < k
  /-- Injective finite net of centers in $X$. -/
  pts : Fin k ↪ X
  /-- Upper bound $R$ on the radius of every Voronoi cell around its center. -/
  radius : ℝ
  /-- Nonnegativity of the cell radius bound. -/
  radius_nonneg : 0 ≤ radius
  /-- Every point in the $i$-th Voronoi cell lies within distance `radius` of `pts i`. -/
  dist_le_radius : ∀ (i : Fin k) (x : X), x ∈ voronoiCell pts i → dist (pts i) x ≤ radius

namespace VoronoiDiscretization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {M : TauCeti.MetricMeasureSpace X} [IsFiniteMeasure M.reference]
  (D : VoronoiDiscretization M)

/-- The $i$-th Borel Voronoi cell $A_i \subseteq X$. -/
def cell (i : Fin D.k) : Set X :=
  voronoiCell D.pts i

/-- Measurability of the $i$-th Voronoi cell. -/
theorem measurableSet_cell (i : Fin D.k) : MeasurableSet (D.cell i) :=
  measurableSet_voronoiCell D.pts i

/-- Pairwise disjointness of the Voronoi cells. -/
theorem pairwise_disjoint_cell : Pairwise (Disjoint on D.cell) :=
  pairwise_disjoint_voronoiCell D.pts

/-- Covering property $\bigcup_i A_i = X$. -/
theorem iUnion_cell : (⋃ i : Fin D.k, D.cell i) = Set.univ :=
  iUnion_voronoiCell D.hk D.pts

/-- Reference mass $m(A_i)$ assigned to the $i$-th Voronoi cell. -/
def cellMass (i : Fin D.k) : ℝ≥0∞ :=
  M.reference (D.cell i)

/-- Every Voronoi cell has finite reference mass. -/
theorem cellMass_lt_top (i : Fin D.k) : D.cellMass i < ∞ :=
  measure_lt_top M.reference (D.cell i)

/-- Whenever `M.reference` is positive on nonempty open sets, every Voronoi cell has strictly
positive mass $m(A_i) > 0$. -/
theorem cellMass_pos [M.reference.IsOpenPosMeasure] (i : Fin D.k) : 0 < D.cellMass i := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_voronoiCell D.pts i
  exact lt_of_lt_of_le (Metric.measure_ball_pos M.reference (D.pts i) hr) (measure_mono hsub)

/-- Finite subtype carrier $M_h = \mathrm{range}(\mathrm{pts}) \subseteq X$ of the discretized
metric-measure space, inheriting the restricted metric $d$. -/
abbrev NetCarrier : Type _ := ↥(Set.range D.pts)

instance instCompleteSpaceNetCarrier : CompleteSpace D.NetCarrier :=
  (Set.finite_range D.pts).isClosed.isComplete.completeSpace_coe

instance instFintypeNetCarrier : Fintype D.NetCarrier :=
  Fintype.ofFinite D.NetCarrier

/-- The $i$-th center viewed in `D.NetCarrier`. -/
def netPoint (i : Fin D.k) : D.NetCarrier :=
  ⟨D.pts i, ⟨i, rfl⟩⟩

/-- Canonical bijection `Fin D.k ≃ D.NetCarrier`. -/
def netEquiv : Fin D.k ≃ D.NetCarrier :=
  Equiv.ofInjective D.pts D.pts.injective

/-- Evaluation of a finite sum of measures on any set. -/
theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih => simp [Finset.sum_insert hni, ih]

/-- Discretized Voronoi measure $m_h := \sum_i m(A_i)\,\delta_{x_i}$ on `D.NetCarrier`. -/
def discreteMeasure : Measure D.NetCarrier :=
  ∑ i : Fin D.k, D.cellMass i • Measure.dirac (D.netPoint i)

instance instIsFiniteMeasureDiscreteMeasure : IsFiniteMeasure D.discreteMeasure := by
  refine ⟨?_⟩
  rw [discreteMeasure, measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => D.cellMass_lt_top i

/-- Bundled discrete `TauCeti.MetricMeasureSpace` $(M_h, d, m_h)$ on `D.NetCarrier`. -/
def discreteMMS : TauCeti.MetricMeasureSpace D.NetCarrier :=
  TauCeti.MetricMeasureSpace.ofFinite D.discreteMeasure

/-- **Unconditional Full-Support Theorem**: when `M.reference` is positive on open sets, every
center in `D.NetCarrier` lies in the topological support of `D.discreteMeasure` (`supp m_h = M_h`).
-/
theorem support_discreteMeasure_eq_univ [M.reference.IsOpenPosMeasure] :
    D.discreteMeasure.support = Set.univ := by
  ext y
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  obtain ⟨i, rfl⟩ : ∃ i : Fin D.k, D.netPoint i = y := by
    rcases y with ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  intro U hU
  obtain ⟨O, hOU, hOopen, hyO⟩ := _root_.mem_nhds_iff.mp hU
  have hpos : 0 < D.cellMass i := D.cellMass_pos i
  have hle1 : D.cellMass i ≤ D.discreteMeasure O := by
    have hterm : D.cellMass i = (D.cellMass i • Measure.dirac (D.netPoint i)) O := by
      simp [Measure.dirac_apply' (D.netPoint i) hOopen.measurableSet, hyO]
    rw [hterm, discreteMeasure, measure_finset_sum_apply]
    exact Finset.single_le_sum
      (f := fun j : Fin D.k => (D.cellMass j • Measure.dirac (D.netPoint j)) O)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos (hle1.trans (measure_mono hOU))

/-- Unconditional full support of `D.discreteMMS`. -/
theorem support_discreteMMS_eq_univ [M.reference.IsOpenPosMeasure] :
    D.discreteMMS.support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  exact D.support_discreteMeasure_eq_univ

end VoronoiDiscretization

end Voronoi

end RoughRicciPolytopes

end
