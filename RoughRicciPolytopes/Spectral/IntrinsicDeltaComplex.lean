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

public import RoughRicciPolytopes.Spectral.SimplexFEM
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryCDAndRCD
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Intrinsic Geodesic $\Delta$-Complexes, Lipschitz Slope, and 3D Delaunay Positivity

This module implements Section 2.2 (`def:intrinsic-delta-complex`, `lem:lip-extension-slope`,
`eq:p1-dirichlet-cotan`, and `IntrinsicDelaunay3`) of `AlexandrovSpectralPolytopes-2026.tex`:

1. **`IntrinsicDeltaComplex P`** (`3 ≤ d`):
   Finite geodesic Euclidean $(d - 1)$-triangulations / $\Delta$-complexes on
   `(BoundaryPoint P, d_∂P)` with vertex set $V(P)$, allowing parallel edges and self-loops on
   model $(d - 1)$-simplices (`cellVertex` is NOT required injective on `Fin d`).
2. **Piecewise-Affine $P_1$ Extensions, Barycentric Measure, Mass & Cotangent Stiffness**:
   Defines `baryBasis`, `deltaComplexExt`, `baryWeight`, `baryMeasure` (`IsProbabilityMeasure`,
   `0 < baryMeasure {v}` for every `v`, `Measure.support = Set.univ`), consistent mass form
   `massForm`, lumped variance `baryVar`, exact global mass-lumping deficit identity, conforming
   Dirichlet energy `dirichletEnergyP1`, aggregated vertex-pair cotangent weights `cotanWeight`
   (parallel multi-edges summed; self-loops contribute `0`), and mesh size `maxEdgeLen`.
3. **Lemma `lem_lip_extension_slope_deltaComplex`**:
   Proves unconditionally that every piecewise-affine extension `deltaComplexExt T f` is globally
   $L$-Lipschitz on `(BoundaryPoint P, d_∂P)` with
   $L = \max_{\sigma \in \mathcal{T}} \|\nabla(\tilde{f} \circ \iota_\sigma)\|_2$, and that its
   local metric slope `TauCeti.localLipschitzConstant` equals $\|\nabla(\tilde{f} \circ
   \iota_\sigma)\|_2$ everywhere on open cells (and hence `boundaryMeasure P`-a.e.).
4. **`IntrinsicDelaunay3 P`** (`d = 3`):
   Formalizes intrinsic Delaunay $\Delta$-complexes on closed polyhedral surfaces $\partial P$
   (`opposite-angle sum ≤ π` across every interior $1$-cell), proving Pinkall–Polthier /
   Bobenko–Springborn edge positivity
   $w_e^{\mathrm{Del}} = (\cot \alpha_e + \cot \beta_e) / (2 \mathcal{H}^2(\partial P)) \ge 0$ and
   aggregated vertex-pair positivity $W_{uv}^{\mathrm{Del}} \ge 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Function

namespace RoughRicciPolytopes

/-! ### 1. Definition of `IntrinsicDeltaComplex P` -/

/-- Finite intrinsic Euclidean $(d - 1)$-triangulation / $\Delta$-complex on
`(BoundaryPoint P, d_∂P)` (`3 ≤ d`, `AlexandrovSpectralPolytopes-2026.tex` L506–511).
Note that `cellVertex c : Fin d → P.Vertex` is **not** required to be injective, so cells whose
boundary vertices or edges are glued together (producing self-loops or parallel multi-edges, as in
Bobenko–Springborn intrinsic Delaunay triangulations) are natively supported. -/
structure IntrinsicDeltaComplex {d : ℕ} (P : ConvexPolytope d) where
  /-- Ambient polytope dimension satisfies `3 ≤ d`. -/
  three_le_dim : 3 ≤ d
  /-- Finite index type of $(d - 1)$-cells $\sigma \in \mathcal{T}$. -/
  Cell : Type
  /-- Finiteness of `Cell`. -/
  instFintypeCell : Fintype Cell
  /-- Decidable equality on `Cell`. -/
  instDecidableEqCell : DecidableEq Cell
  /-- Nonemptiness of `Cell`. -/
  cell_nonempty : Nonempty Cell
  /-- Reference non-degenerate Euclidean $(d - 1)$-simplex $\hat{\sigma}_c \subset \mathbb{R}^{d-1}$
  for each cell `c`. -/
  simplex : Cell → EuclideanSimplex d
  /-- Vertex assignment mapping the `d` model vertices of `simplex c` onto `P.Vertex`. -/
  cellVertex : Cell → Fin d → P.Vertex
  /-- Every vertex of `P` occurs as a vertex of at least one cell ($V(\mathcal{T}) = V(P)$). -/
  vertex_surjective : ∀ v : P.Vertex, ∃ (c : Cell) (i : Fin d), cellVertex c i = v
  /-- Characteristic map $\iota_c : \mathbb{R}^{d-1} \to \partial P$ on `simplex c`. -/
  chart : Cell → Euc (d - 1) → BoundaryPoint P
  /-- Continuity of $\iota_c$ on the compact reference simplex `(simplex c).carrier`. -/
  continuousOn_chart : ∀ c : Cell, ContinuousOn (chart c) (simplex c).carrier
  /-- Each model vertex maps to its assigned polytope vertex in `BoundaryPoint P`. -/
  chart_vertex :
    ∀ (c : Cell) (i : Fin d),
      chart c ((simplex c).vertex i) =
        vertexBoundaryPoint P (Nat.le_trans (by decide : 1 ≤ 3) three_le_dim) (cellVertex c i)
  /-- Every open $(d - 1)$-cell $\sigma_c^\circ = \iota_c(\hat{\sigma}_c^\circ)$ is open in
  `BoundaryPoint P`. -/
  isOpen_openCell : ∀ c : Cell, IsOpen (chart c '' (simplex c).openCarrier)
  /-- Injectivity of $\iota_c$ on the open model simplex `(simplex c).openCarrier`. -/
  injOn_openCell : ∀ c : Cell, Set.InjOn (chart c) (simplex c).openCarrier
  /-- Pairwise disjointness of distinct open $(d - 1)$-cells. -/
  openCell_pairwiseDisjoint :
    Pairwise fun c₁ c₂ : Cell ↦
      Disjoint (chart c₁ '' (simplex c₁).openCarrier) (chart c₂ '' (simplex c₂).openCarrier)
  /-- Closed $(d - 1)$-cells cover `BoundaryPoint P`. -/
  closedCell_cover : (⋃ c : Cell, chart c '' (simplex c).carrier) = Set.univ
  /-- The $(d - 2)$-skeleton complement $\partial P \setminus \bigcup_c \sigma_c^\circ$ has zero
  $(d - 1)$-dimensional Hausdorff measure. -/
  skeleton_null :
    boundaryHausdorffMeasure P (Set.univ \ ⋃ c : Cell, chart c '' (simplex c).openCarrier) = 0
  /-- Consistent face gluing of barycentric vertex weights across overlapping closed cells:
  whenever $\iota_{c_1}(x_1) = \iota_{c_2}(x_2)$ for $x_1 \in \hat{\sigma}_{c_1}$,
  $x_2 \in \hat{\sigma}_{c_2}$ (including $c_1 = c_2$), every vertex $v \in V(P)$ receives the same
  summed barycentric coordinate weight. -/
  baryWeight_consistent :
    ∀ {c₁ c₂ : Cell} {x₁ x₂ : Euc (d - 1)},
      x₁ ∈ (simplex c₁).carrier → x₂ ∈ (simplex c₂).carrier →
      chart c₁ x₁ = chart c₂ x₂ →
      ∀ v : P.Vertex,
        (∑ i ∈ Finset.univ.filter (fun i ↦ cellVertex c₁ i = v),
          baryCoord (simplex c₁) i x₁) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ cellVertex c₂ j = v),
          baryCoord (simplex c₂) j x₂)
  /-- Local ball isometry of $\iota_c$ on the open model simplex `(simplex c).openCarrier`. -/
  chart_localIsometry_open :
    ∀ (c : Cell), ∀ x₀ ∈ (simplex c).openCarrier,
      ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ (simplex c).openCarrier ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
          dist (chart c x) (chart c y) = dist x y) ∧
        Metric.ball (chart c x₀) r ⊆ chart c '' Metric.ball x₀ r
  /-- Local radial sector sub-isometry (`AlexandrovSpectralPolytopes-2026.tex` L528–532): around
  every $p \in \partial P$, within a small intrinsic radius $r_p > 0$, every $z \in B_{\partial P}
  (p, r_p)$ shares a closed cell `c` with `p` via preimages $x_p, x_z \in \hat{\sigma}_c$
  satisfying $\|x_z - x_p\|_2 \le d_{\partial P}(p, z)$. -/
  local_radial_subisometry :
    ∀ p : BoundaryPoint P, ∃ r_p : ℝ, 0 < r_p ∧
      ∀ z ∈ Metric.ball p r_p, ∃ (c : Cell) (x_p x_z : Euc (d - 1)),
        x_p ∈ (simplex c).carrier ∧ x_z ∈ (simplex c).carrier ∧
        chart c x_p = p ∧ chart c x_z = z ∧
        ‖x_z - x_p‖ ≤ dist p z

attribute [instance] IntrinsicDeltaComplex.instFintypeCell
attribute [instance] IntrinsicDeltaComplex.instDecidableEqCell
attribute [instance] IntrinsicDeltaComplex.cell_nonempty

namespace IntrinsicDeltaComplex

section GeneralDimension

variable {d : ℕ} {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P)

theorem two_le_dim {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) : 2 ≤ d :=
  Nat.le_trans (Nat.le_succ 2) T.three_le_dim

theorem one_le_dim {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) : 1 ≤ d :=
  Nat.le_trans (Nat.le_of_lt Nat.one_lt_two) T.two_le_dim

/-- Open $(d - 1)$-cell $\sigma_c^\circ = \iota_c(\hat{\sigma}_c^\circ) \subseteq \partial P$. -/
def openCell (c : T.Cell) : Set (BoundaryPoint P) :=
  T.chart c '' (T.simplex c).openCarrier

/-- Closed $(d - 1)$-cell $\sigma_c = \iota_c(\hat{\sigma}_c) \subseteq \partial P$. -/
def closedCell (c : T.Cell) : Set (BoundaryPoint P) :=
  T.chart c '' (T.simplex c).carrier

theorem isCompact_closedCell (c : T.Cell) : IsCompact (T.closedCell c) :=
  (T.simplex c).isCompact_carrier.image_of_continuousOn (T.continuousOn_chart c)

theorem isClosed_closedCell (c : T.Cell) : IsClosed (T.closedCell c) :=
  (T.isCompact_closedCell c).isClosed

theorem openCell_subset_closedCell (c : T.Cell) : T.openCell c ⊆ T.closedCell c :=
  Set.image_mono (T.simplex c).openCarrier_subset_carrier

theorem exists_closedCell_preimage (x : BoundaryPoint P) :
    ∃ (c : T.Cell) (y : Euc (d - 1)), y ∈ (T.simplex c).carrier ∧ T.chart c y = x := by
  have hx : x ∈ ⋃ c : T.Cell, T.chart c '' (T.simplex c).carrier := by
    rw [T.closedCell_cover]
    exact Set.mem_univ x
  obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨c, y, hy, rfl⟩

/-! ### 2. Mesh Size, Piecewise-Affine Extension, and Continuity -/

/-- Mesh size $L_T(\mathcal{T}) := \max_{c \in \mathcal{T}} \max_{i, j} \|\hat{v}_i - \hat{v}_j\|_2$
(`AlexandrovSpectralPolytopes-2026.tex` L551). -/
def maxEdgeLen : ℝ :=
  (Finset.univ : Finset T.Cell).sup'
    ⟨T.cell_nonempty.some, Finset.mem_univ _⟩
    fun c ↦ maxSimplexEdge (T.simplex c)

theorem maxSimplexEdge_le_maxEdgeLen (c : T.Cell) :
    maxSimplexEdge (T.simplex c) ≤ T.maxEdgeLen :=
  Finset.le_sup' (fun c : T.Cell ↦ maxSimplexEdge (T.simplex c)) (Finset.mem_univ c)

theorem maxEdgeLen_pos : 0 < T.maxEdgeLen :=
  lt_of_lt_of_le
    (maxSimplexEdge_pos (T.simplex T.cell_nonempty.some) T.two_le_dim)
    (T.maxSimplexEdge_le_maxEdgeLen T.cell_nonempty.some)

theorem simplexAltitude_le_maxEdgeLen (c : T.Cell) (i : Fin d) :
    simplexAltitude (T.simplex c) i ≤ T.maxEdgeLen :=
  (simplexAltitude_le_maxSimplexEdge (T.simplex c) T.two_le_dim i).trans
    (T.maxSimplexEdge_le_maxEdgeLen c)

/-- Global hat / barycentric basis function $\beta_v : \partial P \to \mathbb{R}$ associated to a
vertex $v \in V(P)$ (`AlexandrovSpectralPolytopes-2026.tex` L557). -/
def baryBasis (v : P.Vertex) (x : BoundaryPoint P) : ℝ :=
  let c := (T.exists_closedCell_preimage x).choose
  let y := (T.exists_closedCell_preimage x).choose_spec.choose
  ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
    baryCoord (T.simplex c) i y

/-- On every closed cell `c` and `y ∈ (T.simplex c).carrier`, `T.baryBasis v (T.chart c y)` agrees
with the summed barycentric coordinate over indices mapped to `v`. -/
theorem baryBasis_chart {c : T.Cell} {y : Euc (d - 1)} (hy : y ∈ (T.simplex c).carrier)
    (v : P.Vertex) :
    T.baryBasis v (T.chart c y) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
        baryCoord (T.simplex c) i y := by
  unfold baryBasis
  set c₀ := (T.exists_closedCell_preimage (T.chart c y)).choose
  set y₀ := (T.exists_closedCell_preimage (T.chart c y)).choose_spec.choose
  obtain ⟨hy₀, hchart₀⟩ := (T.exists_closedCell_preimage (T.chart c y)).choose_spec.choose_spec
  exact T.baryWeight_consistent hy₀ hy hchart₀ v

theorem baryBasis_nonneg (v : P.Vertex) (x : BoundaryPoint P) :
    0 ≤ T.baryBasis v x := by
  obtain ⟨c, y, hy, rfl⟩ := T.exists_closedCell_preimage x
  rw [T.baryBasis_chart hy v]
  exact Finset.sum_nonneg fun i _ ↦
    ((mem_carrier_iff_baryCoord_nonneg (T.simplex c) y).mp hy) i

theorem sum_baryBasis_eq_one (x : BoundaryPoint P) :
    ∑ v : P.Vertex, T.baryBasis v x = 1 := by
  obtain ⟨c, y, hy, rfl⟩ := T.exists_closedCell_preimage x
  simp_rw [T.baryBasis_chart hy]
  rw [Finset.sum_fiberwise_of_maps_to (g := T.cellVertex c)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact sum_baryCoord_eq_one (T.simplex c) y

@[simp]
theorem baryBasis_vertex (v u : P.Vertex) :
    T.baryBasis v (vertexBoundaryPoint P T.one_le_dim u) = if u = v then 1 else 0 := by
  obtain ⟨c, i₀, rfl⟩ := T.vertex_surjective u
  rw [← T.chart_vertex c i₀, T.baryBasis_chart ((T.simplex c).vertex_mem_carrier i₀) v]
  by_cases huv : T.cellVertex c i₀ = v
  · simp only [huv, ↓reduceIte]
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, huv⟩
    rw [← Finset.add_sum_erase _ _ hmem, baryCoord_vertex_eq]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i ↦ T.cellVertex c i = v)).erase i₀,
        baryCoord (T.simplex c) i ((T.simplex c).vertex i₀) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        baryCoord_vertex_ne (T.simplex c) (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero]
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ i₀ := fun h ↦ huv (h ▸ (Finset.mem_filter.mp hi).2)
    exact baryCoord_vertex_ne (T.simplex c) hne

/-- Continuity of `T.baryBasis v` on `BoundaryPoint P`, proved by pasting across the finite compact
closed-cell cover. -/
theorem continuous_baryBasis (v : P.Vertex) : Continuous (T.baryBasis v) := by
  rw [continuous_iff_isClosed]
  intro F hF
  have hdecomp : T.baryBasis v ⁻¹' F =
      ⋃ c : T.Cell, T.chart c ''
        ((T.simplex c).carrier ∩
          (fun y ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            baryCoord (T.simplex c) i y) ⁻¹' F) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hxF
      obtain ⟨c, y, hy, rfl⟩ := T.exists_closedCell_preimage x
      refine ⟨c, y, ⟨hy, ?_⟩, rfl⟩
      rwa [← T.baryBasis_chart hy v]
    · rintro ⟨c, y, ⟨hy, hyF⟩, rfl⟩
      rwa [T.baryBasis_chart hy v]
  rw [hdecomp]
  refine isClosed_iUnion_of_finite fun c ↦ ?_
  have hcont_g : Continuous (fun y : Euc (d - 1) ↦
      ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
        baryCoord (T.simplex c) i y) := by
    have := fun i : Fin d ↦ continuous_baryCoord (T.simplex c) i
    fun_prop
  have hcomp_sub : IsCompact
      ((T.simplex c).carrier ∩
        (fun y ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
          baryCoord (T.simplex c) i y) ⁻¹' F) :=
    (T.simplex c).isCompact_carrier.inter_right (hF.preimage hcont_g)
  exact (hcomp_sub.image_of_continuousOn
    ((T.continuousOn_chart c).mono Set.inter_subset_left)).isClosed

/-- Piecewise-affine $P_1$ extension $\tilde{f} : \partial P \to \mathbb{R}$ of a vertex function
`f : P.Vertex → ℝ` (`AlexandrovSpectralPolytopes-2026.tex` L514). -/
def deltaComplexExt (f : P.Vertex → ℝ) (x : BoundaryPoint P) : ℝ :=
  ∑ v : P.Vertex, f v * T.baryBasis v x

/-- On every closed cell `c` and `y ∈ (T.simplex c).carrier`, `T.deltaComplexExt f (T.chart c y)`
agrees with the model affine extension `affineExt (T.simplex c) (f ∘ T.cellVertex c) y`. -/
theorem deltaComplexExt_chart {c : T.Cell} {y : Euc (d - 1)} (hy : y ∈ (T.simplex c).carrier)
    (f : P.Vertex → ℝ) :
    T.deltaComplexExt f (T.chart c y) =
      affineExt (T.simplex c) (f ∘ T.cellVertex c) y := by
  unfold deltaComplexExt affineExt
  simp_rw [T.baryBasis_chart hy, Finset.mul_sum]
  have hcongr : ∀ v : P.Vertex,
      ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
        f v * baryCoord (T.simplex c) i y =
      ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
        f (T.cellVertex c i) * baryCoord (T.simplex c) i y := fun v ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hcongr]
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.cellVertex c) (fun _ _ ↦ Finset.mem_univ _)]
  rfl

@[simp]
theorem deltaComplexExt_vertex (f : P.Vertex → ℝ) (u : P.Vertex) :
    T.deltaComplexExt f (vertexBoundaryPoint P T.one_le_dim u) = f u := by
  unfold deltaComplexExt
  simp only [T.baryBasis_vertex, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

theorem deltaComplexExt_const (c₀ : ℝ) (x : BoundaryPoint P) :
    T.deltaComplexExt (fun _ ↦ c₀) x = c₀ := by
  unfold deltaComplexExt
  rw [← Finset.mul_sum, T.sum_baryBasis_eq_one, mul_one]

theorem deltaComplexExt_sub_const (f : P.Vertex → ℝ) (c₀ : ℝ) (x : BoundaryPoint P) :
    T.deltaComplexExt (fun v ↦ f v - c₀) x = T.deltaComplexExt f x - c₀ := by
  unfold deltaComplexExt
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, T.sum_baryBasis_eq_one, mul_one]

theorem continuous_deltaComplexExt (f : P.Vertex → ℝ) :
    Continuous (T.deltaComplexExt f) := by
  unfold deltaComplexExt
  have := fun v : P.Vertex ↦ T.continuous_baryBasis v
  fun_prop

/-! ### 3. Lemma `lem_lip_extension_slope_deltaComplex` -/

/-- Maximum Euclidean model gradient norm
$L := \max_{c \in \mathcal{T}} \|\nabla(\tilde{f} \circ \iota_c)\|_2$
(`AlexandrovSpectralPolytopes-2026.tex` L515). -/
def maxExtGradNorm (f : P.Vertex → ℝ) : ℝ :=
  (Finset.univ : Finset T.Cell).sup'
    ⟨T.cell_nonempty.some, Finset.mem_univ _⟩
    fun c ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖

theorem maxExtGradNorm_nonneg (f : P.Vertex → ℝ) : 0 ≤ T.maxExtGradNorm f :=
  (norm_nonneg _).trans
    (Finset.le_sup' (fun c : T.Cell ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖)
      (Finset.mem_univ T.cell_nonempty.some))

theorem norm_affineExtGrad_le_maxExtGradNorm (f : P.Vertex → ℝ) (c : T.Cell) :
    ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ≤ T.maxExtGradNorm f :=
  Finset.le_sup' (fun c : T.Cell ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖)
    (Finset.mem_univ c)

/-- Exact local Lipschitz constant of an affine extension `affineExt σ g` at every `y₀ : Euc (d-1)`.
-/
private theorem localLipschitzConstant_affineExt {σ : EuclideanSimplex d} (g : Fin d → ℝ)
    (y₀ : Euc (d - 1)) :
    TauCeti.localLipschitzConstant (affineExt σ g) y₀ =
      ENNReal.ofReal ‖affineExtGrad σ g‖ := by
  apply le_antisymm
  · -- Upper bound from global `LipschitzWith ‖affineExtGrad σ g‖.toNNReal`:
    have hlip := lipschitzWith_affineExt σ g
    rw [TauCeti.localLipschitzConstant_def]
    refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : edist y y₀ ≠ 0 := by
      rw [edist_dist]
      exact (ENNReal.ofReal_pos.mpr (dist_pos.mpr hy)).ne'
    have htop : edist y y₀ ≠ ∞ := edist_ne_top y y₀
    rw [ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl htop)]
    exact hlip y y₀
  · -- Lower bound by probing along `affineExtGrad σ g`:
    rcases eq_or_ne (affineExtGrad σ g) 0 with hg0 | hg_ne
    · simp [hg0]
    · have hg_pos : 0 < ‖affineExtGrad σ g‖ := norm_pos_iff.mpr hg_ne
      let u : Euc (d - 1) := (‖affineExtGrad σ g‖)⁻¹ • affineExtGrad σ g
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne']
      have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
      have hinner_u : ⟪affineExtGrad σ g, u⟫ = ‖affineExtGrad σ g‖ := by
        dsimp only [u]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hg_pos.ne']
      let t_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      let y_seq : ℕ → Euc (d - 1) := fun n ↦ y₀ + t_seq n • u
      have ht_pos : ∀ n : ℕ, 0 < t_seq n := fun n ↦ by dsimp [t_seq]; positivity
      have ht_zero : Tendsto t_seq atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
      have hy_tendsto : Tendsto y_seq atTop (𝓝[≠] y₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have h0 : Tendsto (fun n ↦ y₀ + t_seq n • u) atTop (𝓝 (y₀ + (0 : ℝ) • u)) :=
            tendsto_const_nhds.add (ht_zero.smul_const u)
          simpa using h0
        · intro heq
          rw [Set.mem_singleton_iff] at heq
          exact smul_ne_zero (ht_pos n).ne' hu_ne (add_left_cancel (heq.trans (add_zero y₀).symm))
      have hfreq : ∃ᶠ y in 𝓝[≠] y₀,
          ENNReal.ofReal ‖affineExtGrad σ g‖ ≤
            edist (affineExt σ g y) (affineExt σ g y₀) / edist y y₀ := by
        rw [Filter.frequently_iff]
        intro V hV
        obtain ⟨n, hn⟩ := (hy_tendsto.eventually hV).exists
        refine ⟨y_seq n, hn, ?_⟩
        have hdiff : y_seq n - y₀ = t_seq n • u := by simp [y_seq]
        have hnorm_sub : dist (y_seq n) y₀ = t_seq n := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n), hu_norm,
            mul_one]
        have hval_sub : dist (affineExt σ g (y_seq n)) (affineExt σ g y₀) =
            ‖affineExtGrad σ g‖ * t_seq n := by
          rw [Real.dist_eq, affineExt_sub_eq_inner, hdiff, inner_smul_right, hinner_u,
            abs_of_pos (mul_pos (ht_pos n) hg_pos), mul_comm]
        rw [edist_dist, edist_dist, hnorm_sub, hval_sub,
          ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (ht_pos n)).ne'
            ENNReal.ofReal_ne_top]
      rw [TauCeti.localLipschitzConstant_def]
      exact le_limsup_of_frequently_le hfreq

/-- Local ball-isometry invariance of `TauCeti.localLipschitzConstant`. -/
private theorem localLipschitzConstant_chart_eq {c : T.Cell} {y₀ : Euc (d - 1)}
    (hy₀ : y₀ ∈ (T.simplex c).openCarrier) (f : P.Vertex → ℝ) :
    TauCeti.localLipschitzConstant (T.deltaComplexExt f) (T.chart c y₀) =
      ENNReal.ofReal ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ := by
  classical
  obtain ⟨r, hr, hball_open, hdist_eq, hball_surj⟩ := T.chart_localIsometry_open c y₀ hy₀
  set x₀ := T.chart c y₀
  set g := affineExt (T.simplex c) (f ∘ T.cellVertex c)
  have hball_car : ∀ y ∈ Metric.ball y₀ r, y ∈ (T.simplex c).carrier :=
    fun y hy ↦ (T.simplex c).openCarrier_subset_carrier (hball_open hy)
  -- Define local inverse `φ : BoundaryPoint P → Euc (d - 1)` on `Metric.ball x₀ r`:
  let φ : BoundaryPoint P → Euc (d - 1) := fun x ↦
    if hx : x ∈ Metric.ball x₀ r then (hball_surj hx).choose else y₀
  have hφ_spec : ∀ x (hx : x ∈ Metric.ball x₀ r),
      φ x ∈ Metric.ball y₀ r ∧ T.chart c (φ x) = x := by
    intro x hx
    dsimp only [φ]
    rw [dite_eq_left hx]
    exact (hball_surj hx).choose_spec
  have hφ_chart : ∀ y ∈ Metric.ball y₀ r, φ (T.chart c y) = y := by
    intro y hy
    have hx_mem : T.chart c y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, hdist_eq y hy y₀ (Metric.mem_ball_self hr)]
      exact Metric.mem_ball.mp hy
    obtain ⟨hφ_mem, hchart_φ⟩ := hφ_spec (T.chart c y) hx_mem
    have hd0 : dist (φ (T.chart c y)) y = 0 := by
      rw [← hdist_eq (φ (T.chart c y)) hφ_mem y hy, hchart_φ, dist_self]
    exact dist_eq_zero.mp hd0
  have hψ_tendsto : Tendsto (T.chart c) (𝓝[≠] y₀) (𝓝[≠] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y₀ (lt_min hr hε))] with y hy
      rw [hdist_eq y (Metric.ball_subset_ball (min_le_left _ _) hy) y₀ (Metric.mem_ball_self hr)]
      exact (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y₀ hr), self_mem_nhdsWithin]
        with y hy hne
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne ⊢
      intro heq
      have hd0 : dist y y₀ = 0 := by
        rw [← hdist_eq y hy y₀ (Metric.mem_ball_self hr), heq, dist_self]
      exact hne (dist_eq_zero.mp hd0)
  have hφ_tendsto : Tendsto φ (𝓝[≠] x₀) (𝓝[≠] y₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ (lt_min hr hε))] with x hx
      have hx_r : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hx
      obtain ⟨hφ_mem, hchart_φ⟩ := hφ_spec x hx_r
      have hd_eq : dist (φ x) y₀ = dist x x₀ := by
        rw [← hdist_eq (φ x) hφ_mem y₀ (Metric.mem_ball_self hr), hchart_φ]
      rw [hd_eq]
      exact (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr), self_mem_nhdsWithin]
        with x hx hne
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne ⊢
      intro heq
      obtain ⟨_, hchart_φ⟩ := hφ_spec x hx
      rw [heq] at hchart_φ
      exact hne hchart_φ.symm
  have hslope_eq :
      TauCeti.localLipschitzConstant (T.deltaComplexExt f) x₀ =
        TauCeti.localLipschitzConstant g y₀ := by
    let Q_u : BoundaryPoint P → ℝ≥0∞ :=
      fun x ↦ edist (T.deltaComplexExt f x) (T.deltaComplexExt f x₀) / edist x x₀
    let Q_g : Euc (d - 1) → ℝ≥0∞ := fun y ↦ edist (g y) (g y₀) / edist y y₀
    have hu0 : T.deltaComplexExt f x₀ = g y₀ :=
      T.deltaComplexExt_chart (hball_car y₀ (Metric.mem_ball_self hr)) f
    have h_le : ∀ {α β : Type} {l₁ : Filter α} {l₂ : Filter β} {h : α → β}
        (hh : Tendsto h l₁ l₂) (q : β → ℝ≥0∞), limsup (q ∘ h) l₁ ≤ limsup q l₂ :=
      fun hh _ ↦ by rw [limsup_eq, limsup_eq]; exact sInf_le_sInf fun a ha ↦ hh.eventually ha
    apply le_antisymm
    · have hev : Q_u =ᶠ[𝓝[≠] x₀] (Q_g ∘ φ) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr)] with x hx
        obtain ⟨hφ_mem, hchart_φ⟩ := hφ_spec x hx
        have hu_x : T.deltaComplexExt f x = g (φ x) := by
          conv_lhs => rw [← hchart_φ]
          exact T.deltaComplexExt_chart (hball_car (φ x) hφ_mem) f
        have hd_x : dist x x₀ = dist (φ x) y₀ := by
          conv_lhs => rw [← hchart_φ]
          exact hdist_eq (φ x) hφ_mem y₀ (Metric.mem_ball_self hr)
        dsimp only [Q_u, Q_g, Function.comp_apply]
        rw [hu_x, hu0, edist_dist x x₀, edist_dist (φ x) y₀, hd_x]
      rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def]
      exact (limsup_congr hev).trans_le (h_le hφ_tendsto Q_g)
    · have hev : Q_g =ᶠ[𝓝[≠] y₀] (Q_u ∘ T.chart c) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y₀ hr)] with y hy
        have hu_y : T.deltaComplexExt f (T.chart c y) = g y :=
          T.deltaComplexExt_chart (hball_car y hy) f
        have hd_y : dist (T.chart c y) x₀ = dist y y₀ :=
          hdist_eq y hy y₀ (Metric.mem_ball_self hr)
        dsimp only [Q_u, Q_g, Function.comp_apply]
        rw [hu_y, hu0, edist_dist (T.chart c y) x₀, edist_dist y y₀, hd_y]
      rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def]
      exact (limsup_congr hev).trans_le (h_le hψ_tendsto Q_u)
  rw [hslope_eq, localLipschitzConstant_affineExt]

/-- Global $L$-Lipschitz regularity of `T.deltaComplexExt f` on `(BoundaryPoint P, d_∂P)`
(`AlexandrovSpectralPolytopes-2026.tex` L526–536). -/
theorem lipschitzWith_deltaComplexExt (f : P.Vertex → ℝ) :
    LipschitzWith (T.maxExtGradNorm f).toNNReal (T.deltaComplexExt f) := by
  set L := T.maxExtGradNorm f
  have hL_nn : 0 ≤ L := T.maxExtGradNorm_nonneg f
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, Real.dist_eq]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    obtain ⟨γ, hγ⟩ := (thm_boundary_geodesic_proper P T.two_le_dim).2.2.2 x y
    let S : Set ℝ :=
      {t ∈ Set.Icc (0 : ℝ) 1 | |T.deltaComplexExt f (γ t) - T.deltaComplexExt f x| ≤
        L * (t * dist x y)}
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hγ.source, sub_self, abs_zero, zero_mul, mul_zero]
    have hS_closed : IsClosed S := by
      have hcont_lhs : ContinuousOn
          (fun t : ℝ ↦ |T.deltaComplexExt f (γ t) - T.deltaComplexExt f x|) (Set.Icc 0 1) :=
        continuous_abs.comp_continuousOn
          (((T.continuous_deltaComplexExt f).comp_continuousOn hγ.continuousOn).sub
            continuousOn_const)
      have hcont_rhs : ContinuousOn (fun t : ℝ ↦ L * (t * dist x y)) (Set.Icc 0 1) := by
        fun_prop
      exact isClosed_Icc.isClosed_le hcont_lhs hcont_rhs
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
    set t_star := sSup S
    have ht_star_mem : t_star ∈ S := hS_comp.sSup_mem ⟨0, h0_mem⟩
    have ht_star_eq_one : t_star = 1 := by
      by_contra hne1
      have ht_lt_one : t_star < 1 := lt_of_le_of_ne ht_star_mem.1.2 hne1
      obtain ⟨r_p, hr_p, hrad⟩ := T.local_radial_subisometry (γ t_star)
      let δ : ℝ := min (1 - t_star) (r_p / (2 * dist x y))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht_lt_one) (by positivity)
      let t' : ℝ := t_star + δ
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg ht_star_mem.1.1 hδ_pos.le, ?_⟩
        have hle : δ ≤ 1 - t_star := min_le_left _ _
        dsimp only [t']
        linarith
      have hdist_step : dist (γ t_star) (γ t') = δ * dist x y := by
        rw [hγ.dist_eq t_star ht_star_mem.1 t' ht'_Icc, abs_sub_comm,
          abs_of_pos (by dsimp only [t']; linarith)]
        dsimp only [t']
        ring
      have hmem_ball : γ t' ∈ Metric.ball (γ t_star) r_p := by
        rw [Metric.mem_ball, dist_comm, hdist_step]
        have hδ_le : δ ≤ r_p / (2 * dist x y) := min_le_right _ _
        calc δ * dist x y
            ≤ (r_p / (2 * dist x y)) * dist x y :=
              mul_le_mul_of_nonneg_right hδ_le hd_pos.le
          _ = r_p / 2 := by field_simp [hd_pos.ne']
          _ < r_p := half_lt_self hr_p
      obtain ⟨c, x_p, x_z, hxp, hxz, hcp, hcz, hnorm_le⟩ := hrad (γ t') hmem_ball
      have hstep_f :
          |T.deltaComplexExt f (γ t') - T.deltaComplexExt f (γ t_star)| ≤
            L * (δ * dist x y) := by
        rw [← hcz, ← hcp, T.deltaComplexExt_chart hxz f, T.deltaComplexExt_chart hxp f,
          affineExt_sub_eq_inner]
        calc |⟪affineExtGrad (T.simplex c) (f ∘ T.cellVertex c), x_z - x_p⟫|
            ≤ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ * ‖x_z - x_p‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ L * (δ * dist x y) := by
              refine mul_le_mul (T.norm_affineExtGrad_le_maxExtGradNorm f c)
                (hnorm_le.trans_eq hdist_step) (norm_nonneg _) hL_nn
      have ht'_S : t' ∈ S := by
        refine ⟨ht'_Icc, ?_⟩
        calc |T.deltaComplexExt f (γ t') - T.deltaComplexExt f x|
            = |(T.deltaComplexExt f (γ t') - T.deltaComplexExt f (γ t_star)) +
                (T.deltaComplexExt f (γ t_star) - T.deltaComplexExt f x)| := by ring_nf
          _ ≤ |T.deltaComplexExt f (γ t') - T.deltaComplexExt f (γ t_star)| +
                |T.deltaComplexExt f (γ t_star) - T.deltaComplexExt f x| := abs_add_le _ _
          _ ≤ L * (δ * dist x y) + L * (t_star * dist x y) :=
              add_le_add hstep_f ht_star_mem.2
          _ = L * (t' * dist x y) := by dsimp only [t']; ring
      have hle_sup : t' ≤ t_star := le_csSup hS_comp.bddAbove ht'_S
      dsimp only [t'] at hle_sup
      linarith
    have h1_S : (1 : ℝ) ∈ S := ht_star_eq_one ▸ ht_star_mem
    have hres := h1_S.2
    rw [abs_sub_comm]
    rwa [hγ.target, one_mul] at hres

/-- **Lemma `lem:lip-extension-slope` (Lipschitz Regularity and Local Slope on Euclidean
$\Delta$-Complexes, `AlexandrovSpectralPolytopes-2026.tex` L512–520)**:
for every finite intrinsic Euclidean $(d - 1)$-triangulation `T : IntrinsicDeltaComplex P` and
every `f : P.Vertex → ℝ`:
1. `T.deltaComplexExt f` is globally $L$-Lipschitz on `(BoundaryPoint P, d_∂P)` with
   $L = \max_c \|\nabla(\tilde{f} \circ \iota_c)\|_2$;
2. on every open cell `T.openCell c`, the local metric slope equals
   $\|\nabla(\tilde{f} \circ \iota_c)\|_2$;
3. for `boundaryMeasure P`-almost every `x : BoundaryPoint P`, there exists a cell `c` with
   `x ∈ T.openCell c` and `(TauCeti.localLipschitzConstant (T.deltaComplexExt f) x).toReal =
   ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖`. -/
theorem lem_lip_extension_slope_deltaComplex (f : P.Vertex → ℝ) :
    LipschitzWith (T.maxExtGradNorm f).toNNReal (T.deltaComplexExt f) ∧
    (∀ (c : T.Cell), ∀ y ∈ (T.simplex c).openCarrier,
      TauCeti.localLipschitzConstant (T.deltaComplexExt f) (T.chart c y) =
        ENNReal.ofReal ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖) ∧
    (∀ᵐ x ∂(boundaryMeasure P),
      ∃ c : T.Cell, x ∈ T.openCell c ∧
        (TauCeti.localLipschitzConstant (T.deltaComplexExt f) x).toReal =
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖) := by
  refine ⟨T.lipschitzWith_deltaComplexExt f, fun c y hy ↦ localLipschitzConstant_chart_eq T hy f,
    ?_⟩
  have hnull_m : boundaryMeasure P (Set.univ \ ⋃ c : T.Cell, T.openCell c) = 0 := by
    simp only [boundaryMeasure, smul_apply, smul_eq_mul, openCell]
    rw [T.skeleton_null, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull_m
  push Not at hx
  refine ⟨Set.mem_univ x, fun hx_u ↦ ?_⟩
  obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.mp hx_u
  refine hx c ⟨y, hy, rfl⟩ ?_
  rw [localLipschitzConstant_chart_eq T hy f, ENNReal.toReal_ofReal (norm_nonneg _)]

/-! ### 4. Open-Cell Measure Pushforward & Integral Decomposition -/

private theorem finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Extending `T.chart c` by a constant outside `(T.simplex c).carrier` produces a globally
measurable map agreeing with `T.chart c` everywhere on `(T.simplex c).carrier`. -/
private theorem aemeasurable_chart_carrier (c : T.Cell) :
    AEMeasurable (T.chart c) ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier) := by
  classical
  let p₀ : BoundaryPoint P := (BoundaryPoint.nonempty P T.one_le_dim).some
  let g : Euc (d - 1) → BoundaryPoint P :=
    ((T.simplex c).carrier).piecewise (T.chart c) (fun _ ↦ p₀)
  have hg_meas : Measurable g :=
    (T.continuousOn_chart c).measurable_piecewise continuousOn_const
      (T.simplex c).isClosed_carrier.measurableSet
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [ae_restrict_mem (T.simplex c).isClosed_carrier.measurableSet] with y hy
  exact (Set.piecewise_eq_of_mem _ _ _ hy).symm

private theorem aemeasurable_chart_openCarrier (c : T.Cell) :
    AEMeasurable (T.chart c)
      ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).openCarrier) :=
  (T.aemeasurable_chart_carrier c).mono_measure
    (Measure.restrict_mono (T.simplex c).openCarrier_subset_carrier le_rfl)

/-- On every open cell `c`, the pushforward of Lebesgue measure on `(T.simplex c).openCarrier`
equals `(boundaryHausdorffMeasure P).restrict (T.openCell c)`. -/
theorem chart_measurePreserving_open (c : T.Cell) :
    ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).openCarrier).map (T.chart c) =
      (boundaryHausdorffMeasure P).restrict (T.openCell c) := by
  classical
  set U := (T.simplex c).openCarrier
  have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
    rwa [finrank_euclideanSpace_fin] at h
  -- Choose local isometric ball radius `r x` for each `x ∈ U`:
  let r_of : Euc (d - 1) → ℝ := fun x ↦
    if hx : x ∈ U then (T.chart_localIsometry_open c x hx).choose else 1
  have hr_spec : ∀ x (hx : x ∈ U),
      0 < r_of x ∧ Metric.ball x (r_of x) ⊆ U ∧
        (∀ y ∈ Metric.ball x (r_of x), ∀ z ∈ Metric.ball x (r_of x),
          dist (T.chart c y) (T.chart c z) = dist y z) ∧
        Metric.ball (T.chart c x) (r_of x) ⊆ T.chart c '' Metric.ball x (r_of x) := by
    intro x hx
    dsimp only [r_of]
    rw [dite_eq_left hx]
    exact (T.chart_localIsometry_open c x hx).choose_spec
  -- Extract a countable subcover of `U` by isometric balls `Metric.ball x (r_of x)`:
  have hnhds : ∀ x ∈ U, U ∩ Metric.ball x (r_of x) ∈ 𝓝[U] x := fun x hx ↦
    inter_mem_nhdsWithin U (Metric.ball_mem_nhds x (hr_spec x hx).1)
  obtain ⟨centers, hcenters_sub, hcenters_cnt, hcover_U⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hnhds
  -- Note `U` is nonempty (`openCarrier_nonempty`), hence `centers` is nonempty:
  have hcenters_ne : centers.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := (T.simplex c).openCarrier_nonempty
    obtain ⟨x, hx_c, _⟩ := Set.mem_iUnion₂.mp (hcover_U hy₀)
    exact ⟨x, hx_c⟩
  obtain ⟨x_seq, rfl⟩ := hcenters_cnt.exists_eq_range hcenters_ne
  have hx_U : ∀ n : ℕ, x_seq n ∈ U := fun n ↦ hcenters_sub (Set.mem_range_self n)
  let B : ℕ → Set (Euc (d - 1)) := fun n ↦ Metric.ball (x_seq n) (r_of (x_seq n))
  have hB_open : ∀ n : ℕ, IsOpen (B n) := fun _ ↦ Metric.isOpen_ball
  have hB_union : (⋃ n : ℕ, B n) = U := by
    apply Subset.antisymm
    · exact Set.iUnion_subset fun n ↦ (hr_spec (x_seq n) (hx_U n)).2.1
    · intro y hy
      obtain ⟨_, ⟨n, rfl⟩, _, hyB⟩ := Set.mem_iUnion₂.mp (hcover_U hy)
      exact Set.mem_iUnion.mpr ⟨n, hyB⟩
  -- Local measure equality and measurable-image property on each ball `B n`:
  have hball_eq : ∀ (n : ℕ) (E : Set (Euc (d - 1))),
      E ⊆ B n → MeasurableSet E →
      MeasurableSet (T.chart c '' E) ∧
        boundaryHausdorffMeasure P (T.chart c '' E) = (volume : Measure (Euc (d - 1))) E := by
    intro n E hEB hE_meas
    obtain ⟨hrn, hBn_U, hdist_n, hsurj_n⟩ := hr_spec (x_seq n) (hx_U n)
    let Vn : Set (BoundaryPoint P) := Metric.ball (T.chart c (x_seq n)) (r_of (x_seq n))
    let inv_raw : BoundaryPoint P → Euc (d - 1) := fun p ↦
      if hp : p ∈ Vn then (hsurj_n hp).choose else x_seq n
    have hinv_spec : ∀ p (hp : p ∈ Vn), inv_raw p ∈ B n ∧ T.chart c (inv_raw p) = p := by
      intro p hp
      dsimp only [inv_raw]
      rw [dite_eq_left hp]
      exact (hsurj_n hp).choose_spec
    have hinv_chart : ∀ y ∈ B n, inv_raw (T.chart c y) = y := by
      intro y hy
      have hp : T.chart c y ∈ Vn := by
        rw [Metric.mem_ball, hdist_n y hy (x_seq n) (Metric.mem_ball_self hrn)]
        exact Metric.mem_ball.mp hy
      obtain ⟨hmem_inv, hchart_inv⟩ := hinv_spec (T.chart c y) hp
      exact T.injOn_openCell c (hBn_U hmem_inv) (hBn_U hy) hchart_inv
    have hinv_lip_Vn : LipschitzOnWith 1 inv_raw Vn := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      obtain ⟨hpB, hp_eq⟩ := hinv_spec p hp
      obtain ⟨hqB, hq_eq⟩ := hinv_spec q hq
      rw [NNReal.coe_one, one_mul, ← hdist_n (inv_raw p) hpB (inv_raw q) hqB, hp_eq, hq_eq]
    let inv_pw : BoundaryPoint P → Euc (d - 1) := Vn.piecewise inv_raw (fun _ ↦ x_seq n)
    have hinv_meas : Measurable inv_pw :=
      hinv_lip_Vn.continuousOn.measurable_piecewise continuousOn_const
        Metric.isOpen_ball.measurableSet
    have himg_eq : T.chart c '' E = Vn ∩ inv_pw ⁻¹' E := by
      ext p
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨y, hyE, rfl⟩
        have hyB : y ∈ B n := hEB hyE
        have hpV : T.chart c y ∈ Vn := by
          rw [Metric.mem_ball, hdist_n y hyB (x_seq n) (Metric.mem_ball_self hrn)]
          exact Metric.mem_ball.mp hyB
        refine ⟨hpV, ?_⟩
        dsimp only [inv_pw]
        rw [Set.piecewise_eq_of_mem _ _ _ hpV, hinv_chart y hyB]
        exact hyE
      · rintro ⟨hpV, hpre⟩
        dsimp only [inv_pw] at hpre
        rw [Set.piecewise_eq_of_mem _ _ _ hpV] at hpre
        exact ⟨inv_raw p, hpre, (hinv_spec p hpV).2⟩
    refine ⟨himg_eq ▸ Metric.isOpen_ball.measurableSet.inter (hinv_meas hE_meas), ?_⟩
    apply le_antisymm
    · have hlip_E : LipschitzOnWith 1 (T.chart c) E := by
        refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
        rw [NNReal.coe_one, one_mul, hdist_n y (hEB hy) z (hEB hz)]
      have hle := hlip_E.euclideanHausdorffMeasure_image_le (d - 1)
      simpa [boundaryHausdorffMeasure, hvol_euc] using hle
    · have himg_sub_Vn : T.chart c '' E ⊆ Vn := by
        rw [himg_eq]
        exact Set.inter_subset_left
      have hlip_inv : LipschitzOnWith 1 inv_raw (T.chart c '' E) :=
        hinv_lip_Vn.mono himg_sub_Vn
      have hinv_img : inv_raw '' (T.chart c '' E) = E := by
        ext y
        constructor
        · rintro ⟨_, ⟨z, hzE, rfl⟩, rfl⟩
          rwa [hinv_chart z (hEB hzE)]
        · intro hyE
          exact ⟨T.chart c y, ⟨y, hyE, rfl⟩, hinv_chart y (hEB hyE)⟩
      have hle := hlip_inv.euclideanHausdorffMeasure_image_le (d - 1)
      rw [hinv_img] at hle
      simpa [boundaryHausdorffMeasure, hvol_euc] using hle
  -- Disjointify `B` into `D n := disjointed B n` and sum across `n : ℕ`:
  let D : ℕ → Set (Euc (d - 1)) := disjointed B
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n ↦ (hB_open n).measurableSet
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed B
  have hD_union : (⋃ n : ℕ, D n) = U := (iUnion_disjointed).trans hB_union
  have hD_sub_B : ∀ n : ℕ, D n ⊆ B n := disjointed_subset B
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (T.aemeasurable_chart_openCarrier c) hA,
    Measure.restrict_apply' (T.simplex c).isOpen_openCarrier.measurableSet,
    Measure.restrict_apply hA]
  set S : Set (Euc (d - 1)) := T.chart c ⁻¹' A ∩ U
  have hS_meas : MeasurableSet S := by
    let g := ((T.simplex c).carrier).piecewise (T.chart c)
      (fun _ ↦ (BoundaryPoint.nonempty P T.one_le_dim).some)
    have hg_meas : Measurable g :=
      (T.continuousOn_chart c).measurable_piecewise continuousOn_const
        (T.simplex c).isClosed_carrier.measurableSet
    have hS_eq : S = g ⁻¹' A ∩ U := by
      ext y
      simp only [S, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨hyA, hyU⟩ ↦ ⟨?_, hyU⟩, fun ⟨hyg, hyU⟩ ↦ ⟨?_, hyU⟩⟩
      · dsimp only [g]
        rwa [Set.piecewise_eq_of_mem _ _ _ ((T.simplex c).openCarrier_subset_carrier hyU)]
      · dsimp only [g] at hyg
        rwa [Set.piecewise_eq_of_mem _ _ _ ((T.simplex c).openCarrier_subset_carrier hyU)] at hyg
    rw [hS_eq]
    exact (hg_meas hA).inter (T.simplex c).isOpen_openCarrier.measurableSet
  have himg_S : T.chart c '' S = A ∩ T.openCell c := by
    ext p
    simp only [S, openCell, U, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyA, hyU⟩, rfl⟩
      exact ⟨hyA, y, hyU, rfl⟩
    · rintro ⟨hpA, y, hyU, rfl⟩
      exact ⟨y, ⟨hpA, hyU⟩, rfl⟩
  have hS_union : (⋃ n : ℕ, S ∩ D n) = S := by
    rw [← Set.inter_iUnion, hD_union]
    exact Set.inter_eq_left.mpr Set.inter_subset_right
  have hSD_disj : Pairwise (Disjoint on fun n : ℕ ↦ S ∩ D n) :=
    fun m n hmn ↦ (hD_disj hmn).mono Set.inter_subset_right Set.inter_subset_right
  have himg_disj : Pairwise (Disjoint on fun n : ℕ ↦ T.chart c '' (S ∩ D n)) := by
    intro m n hmn
    dsimp only [Function.onFun]
    rw [Set.disjoint_iff_inter_eq_empty]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨ym, hym, rfl⟩ ⟨yn, hyn, heq⟩
    have hym_eq_yn : ym = yn :=
      T.injOn_openCell c hym.1.2 hyn.1.2 heq.symm
    subst hym_eq_yn
    exact Set.disjoint_left.mp (hSD_disj hmn) hym hyn
  have hSD_meas : ∀ n : ℕ, MeasurableSet (S ∩ D n) := fun n ↦ hS_meas.inter (hD_meas n)
  have hSD_sub_B : ∀ n : ℕ, S ∩ D n ⊆ B n :=
    fun n ↦ Set.inter_subset_right.trans (hD_sub_B n)
  have himg_meas : ∀ n : ℕ, MeasurableSet (T.chart c '' (S ∩ D n)) :=
    fun n ↦ (hball_eq n (S ∩ D n) (hSD_sub_B n) (hSD_meas n)).1
  have himg_vol : ∀ n : ℕ,
      boundaryHausdorffMeasure P (T.chart c '' (S ∩ D n)) =
        (volume : Measure (Euc (d - 1))) (S ∩ D n) :=
    fun n ↦ (hball_eq n (S ∩ D n) (hSD_sub_B n) (hSD_meas n)).2
  rw [← himg_S, ← hS_union, Set.image_iUnion,
    measure_iUnion himg_disj himg_meas,
    measure_iUnion hSD_disj hSD_meas]
  exact tsum_congr fun n ↦ (himg_vol n).symm

/-- Exact global decomposition of `boundaryHausdorffMeasure P` as the sum over `c : T.Cell` of
pushed-forward Lebesgue measures on `(T.simplex c).carrier`. -/
theorem boundaryHausdorffMeasure_eq_sum_cells :
    boundaryHausdorffMeasure P =
      ∑ c : T.Cell,
        ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier).map (T.chart c) := by
  have hrest_eq : ∀ c : T.Cell,
      ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier).map (T.chart c) =
        (boundaryHausdorffMeasure P).restrict (T.openCell c) := by
    intro c
    have hconv : (volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier =
        (volume : Measure (Euc (d - 1))).restrict (T.simplex c).openCarrier :=
      (T.simplex c).convex_carrier.restrict_eq_restrict_interior volume
    rw [hconv]
    exact T.chart_measurePreserving_open c
  ext A hA
  rw [finset_sum_measure_apply']
  simp_rw [hrest_eq, Measure.restrict_apply hA]
  set U_all : Set (BoundaryPoint P) := ⋃ c : T.Cell, T.openCell c
  have hU_open : IsOpen U_all := isOpen_iUnion fun c ↦ T.isOpen_openCell c
  have hsplit := measure_inter_add_sdiff A hU_open.measurableSet (μ := boundaryHausdorffMeasure P)
  have hsdiff_zero : boundaryHausdorffMeasure P (A \ U_all) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff (Set.subset_univ A) Subset.rfl) T.skeleton_null
  rw [← hsplit, hsdiff_zero, add_zero, Set.inter_iUnion]
  have hdisj : Pairwise (Disjoint on fun c : T.Cell ↦ A ∩ T.openCell c) := by
    intro c₁ c₂ hne
    dsimp only [Function.onFun, openCell]
    exact (T.openCell_pairwiseDisjoint hne).mono Set.inter_subset_right Set.inter_subset_right
  rw [measure_iUnion hdisj (fun c ↦ hA.inter (T.isOpen_openCell c).measurableSet),
    tsum_fintype]

/-- Total surface area `(boundaryArea P).toReal` equals the sum of model $(d - 1)$-simplex volumes
across `T.Cell`. -/
theorem boundaryArea_toReal_eq_sum_simplexVolume :
    (boundaryArea P).toReal = ∑ c : T.Cell, simplexVolume (T.simplex c) := by
  have harea : boundaryArea P = ∑ c : T.Cell, ENNReal.ofReal (simplexVolume (T.simplex c)) := by
    rw [boundaryArea, T.boundaryHausdorffMeasure_eq_sum_cells, finset_sum_measure_apply']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Measure.map_apply_of_aemeasurable (T.aemeasurable_chart_carrier c) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ,
      volume_carrier_eq_ofReal_simplexVolume (T.simplex c)]
  rw [harea, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun c _ ↦ ENNReal.toReal_ofReal (simplexVolume_pos (T.simplex c)).le

theorem boundaryArea_toReal_pos {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) :
    0 < (boundaryArea P).toReal :=
  ENNReal.toReal_pos (boundaryArea_pos P T.two_le_dim).ne' (boundaryArea_lt_top P T.two_le_dim).ne

/-- Bochner integral over `(BoundaryPoint P, boundaryMeasure P)` equals
`((boundaryArea P).toReal)⁻¹` times the sum of Euclidean simplex integrals over `c : T.Cell` for
every bounded Borel measurable function `u : BoundaryPoint P → ℝ`. -/
theorem integral_boundaryMeasure_eq_sum_cells {u : BoundaryPoint P → ℝ}
    (hu_meas : Measurable u) {B : ℝ} (hu_bdd : ∀ x : BoundaryPoint P, ‖u x‖ ≤ B) :
    ∫ x, u x ∂(boundaryMeasure P) =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : T.Cell,
          ∫ y in (T.simplex c).carrier, u (T.chart c y) ∂(volume : Measure (Euc (d - 1))) := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hu_bdd (BoundaryPoint.nonempty P T.one_le_dim).some)
  -- Decompose via `boundaryMeasure P = (boundaryArea P)⁻¹ • boundaryHausdorffMeasure P`:
  have hsum_meas : ∀ (s : Finset T.Cell),
      ∫ x, u x ∂(∑ c ∈ s,
        ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier).map (T.chart c)) =
      ∑ c ∈ s,
        ∫ y in (T.simplex c).carrier, u (T.chart c y) ∂(volume : Measure (Euc (d - 1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      let μ_c : Measure (BoundaryPoint P) :=
        ((volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier).map (T.chart c)
      let μ_s : Measure (BoundaryPoint P) :=
        ∑ c' ∈ s,
          ((volume : Measure (Euc (d - 1))).restrict (T.simplex c').carrier).map (T.chart c')
      have hfin_c : IsFiniteMeasure μ_c := by
        refine ⟨?_⟩
        rw [Measure.map_apply_of_aemeasurable (T.aemeasurable_chart_carrier c) MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact (T.simplex c).isCompact_carrier.measure_lt_top
      have hfin_s : IsFiniteMeasure μ_s := by
        refine ⟨?_⟩
        rw [finset_sum_measure_apply']
        refine ENNReal.sum_lt_top.mpr fun c' _ ↦ ?_
        rw [Measure.map_apply_of_aemeasurable (T.aemeasurable_chart_carrier c') MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact (T.simplex c').isCompact_carrier.measure_lt_top
      have hint_c : Integrable u μ_c :=
        Integrable.of_bound hu_meas.aestronglyMeasurable B (Eventually.of_forall hu_bdd)
      have hint_s : Integrable u μ_s :=
        Integrable.of_bound hu_meas.aestronglyMeasurable B (Eventually.of_forall hu_bdd)
      rw [Finset.sum_insert hc, integral_add_measure hint_c hint_s, ih, Finset.sum_insert hc,
        integral_map (T.aemeasurable_chart_carrier c) hu_meas.aestronglyMeasurable]
  rw [boundaryMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    T.boundaryHausdorffMeasure_eq_sum_cells, hsum_meas Finset.univ]

/-- Specialization of `integral_boundaryMeasure_eq_sum_cells` to continuous functions on the compact
space `BoundaryPoint P`. -/
theorem integral_boundaryMeasure_eq_sum_cells_of_continuous {u : BoundaryPoint P → ℝ}
    (hu : Continuous u) :
    ∫ x, u x ∂(boundaryMeasure P) =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : T.Cell,
          ∫ y in (T.simplex c).carrier, u (T.chart c y) ∂(volume : Measure (Euc (d - 1))) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact T.integral_boundaryMeasure_eq_sum_cells hu.measurable fun x ↦ hB x (Set.mem_univ x)

/-! ### 5. Barycentric Vertex Measure `baryMeasure`, Mass Form, and Cotangent Stiffness -/

/-- Barycentric vertex weight
$m_{\mathrm{bar}}^{\mathcal{T}}(\{v\}) := \int_{\partial P} \beta_v \, d\mu$
(`AlexandrovSpectralPolytopes-2026.tex` L554). -/
def baryWeight (v : P.Vertex) : ℝ :=
  ∫ x, T.baryBasis v x ∂(boundaryMeasure P)

/-- Exact cell-volume formula for `T.baryWeight v` (`AlexandrovSpectralPolytopes-2026.tex` L555).
-/
theorem baryWeight_eq_sum_cells (v : P.Vertex) :
    T.baryWeight v =
      (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ c : T.Cell,
          ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            simplexVolume (T.simplex c) := by
  unfold baryWeight
  rw [T.integral_boundaryMeasure_eq_sum_cells_of_continuous (T.continuous_baryBasis v)]
  have hcell : ∀ c : T.Cell,
      ∫ y in (T.simplex c).carrier, T.baryBasis v (T.chart c y) ∂(volume : Measure (Euc (d - 1))) =
        (1 / (d : ℝ)) *
          ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            simplexVolume (T.simplex c) := by
    intro c
    have hcongr : Set.EqOn (fun y ↦ T.baryBasis v (T.chart c y))
        (fun y ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
          baryCoord (T.simplex c) i y) (T.simplex c).carrier :=
      fun y hy ↦ T.baryBasis_chart hy v
    rw [setIntegral_congr_fun (T.simplex c).isClosed_carrier.measurableSet hcongr]
    let S := Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = v)
    have hsum : ∀ s : Finset (Fin d),
        ∫ y in (T.simplex c).carrier, (∑ i ∈ s, baryCoord (T.simplex c) i y)
          ∂(volume : Measure (Euc (d - 1))) =
        ∑ _i ∈ s, simplexVolume (T.simplex c) / (d : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have hint_i : IntegrableOn (baryCoord (T.simplex c) i) (T.simplex c).carrier volume :=
          (continuous_baryCoord (T.simplex c) i).continuousOn.integrableOn_compact
            (T.simplex c).isCompact_carrier
        have hint_s : IntegrableOn (fun y ↦ ∑ j ∈ s, baryCoord (T.simplex c) j y)
            (T.simplex c).carrier volume := by
          have hcont_s : Continuous (fun y ↦ ∑ j ∈ s, baryCoord (T.simplex c) j y) := by
            have := fun j : Fin d ↦ continuous_baryCoord (T.simplex c) j
            fun_prop
          exact hcont_s.continuousOn.integrableOn_compact (T.simplex c).isCompact_carrier
        rw [integral_add hint_i hint_s, integral_baryCoord (T.simplex c) i, ih]
    rw [hsum S]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  simp_rw [hcell, ← Finset.mul_sum]
  ring

theorem baryWeight_pos (v : P.Vertex) : 0 < T.baryWeight v := by
  rw [T.baryWeight_eq_sum_cells v]
  obtain ⟨c₀, i₀, hi₀⟩ := T.vertex_surjective v
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr T.one_le_dim
  have harea_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  have hmem_i : i₀ ∈ Finset.univ.filter (fun i ↦ T.cellVertex c₀ i = v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hc₀_pos : 0 < ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c₀ i = v),
      simplexVolume (T.simplex c₀) :=
    lt_of_lt_of_le (simplexVolume_pos (T.simplex c₀))
      (Finset.single_le_sum (fun _ _ ↦ (simplexVolume_pos (T.simplex c₀)).le) hmem_i)
  have htot_pos : 0 < ∑ c : T.Cell,
      ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
        simplexVolume (T.simplex c) :=
    lt_of_lt_of_le hc₀_pos
      (Finset.single_le_sum
        (f := fun c : T.Cell ↦
          ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            simplexVolume (T.simplex c))
        (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ (simplexVolume_pos (T.simplex c)).le)
        (Finset.mem_univ c₀))
  exact mul_pos (div_pos one_pos (mul_pos hd_pos harea_pos)) htot_pos

theorem sum_baryWeight_eq_one : ∑ v : P.Vertex, T.baryWeight v = 1 := by
  simp_rw [T.baryWeight_eq_sum_cells, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ c : T.Cell,
      (∑ v : P.Vertex,
        ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
          simplexVolume (T.simplex c)) =
      (d : ℝ) * simplexVolume (T.simplex c) := by
    intro c
    rw [Finset.sum_fiberwise_of_maps_to (g := T.cellVertex c) (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, ← T.boundaryArea_toReal_eq_sum_simplexVolume]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp T.one_le_dim)
  have ha_ne : (boundaryArea P).toReal ≠ 0 := T.boundaryArea_toReal_pos.ne'
  field_simp [hd_ne, ha_ne]

/-- Barycentric vertex probability measure $m_{\mathrm{bar}}^{\mathcal{T}}$ on `P.Vertex`
(`AlexandrovSpectralPolytopes-2026.tex` L554). -/
def baryMeasure : Measure P.Vertex :=
  ∑ v : P.Vertex, ENNReal.ofReal (T.baryWeight v) • Measure.dirac v

@[simp]
theorem baryMeasure_singleton (v : P.Vertex) :
    T.baryMeasure {v} = ENNReal.ofReal (T.baryWeight v) := by
  classical
  rw [baryMeasure, finset_sum_measure_apply']
  have hterm : ∀ w : P.Vertex,
      (ENNReal.ofReal (T.baryWeight w) • Measure.dirac w) {v} =
        if w = v then ENNReal.ofReal (T.baryWeight w) else 0 := by
    intro w
    rw [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton v)]
    by_cases hwv : w = v <;> simp [hwv]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem baryMeasure_real_singleton (v : P.Vertex) :
    T.baryMeasure.real {v} = T.baryWeight v := by
  rw [Measure.real, T.baryMeasure_singleton v, ENNReal.toReal_ofReal (T.baryWeight_pos v).le]

theorem baryMeasure_singleton_pos (v : P.Vertex) : 0 < T.baryMeasure {v} := by
  rw [T.baryMeasure_singleton v]
  exact ENNReal.ofReal_pos.mpr (T.baryWeight_pos v)

instance isProbabilityMeasure_baryMeasure : IsProbabilityMeasure T.baryMeasure := by
  refine ⟨?_⟩
  rw [baryMeasure, finset_sum_measure_apply']
  simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg
      (fun v _ ↦ (T.baryWeight_pos v).le), T.sum_baryWeight_eq_one, ENNReal.ofReal_one]

theorem isOpenPosMeasure_baryMeasure : T.baryMeasure.IsOpenPosMeasure := by
  refine ⟨fun U _ ⟨v, hv⟩ ↦ ?_⟩
  exact ((T.baryMeasure_singleton_pos v).trans_le
    (measure_mono (Set.singleton_subset_iff.mpr hv))).ne'

theorem support_baryMeasure_eq_univ : T.baryMeasure.support = Set.univ := by
  have := T.isOpenPosMeasure_baryMeasure
  exact Measure.support_eq_univ

/-- Exact mean preservation: $\int_{\partial P} \tilde{f} \, d\mu = \sum_{v \in V} f(v)
m_{\mathrm{bar}}^{\mathcal{T}}(\{v\})$. -/
theorem integral_deltaComplexExt_eq_sum_baryWeight (f : P.Vertex → ℝ) :
    ∫ x, T.deltaComplexExt f x ∂(boundaryMeasure P) =
      ∑ v : P.Vertex, f v * T.baryWeight v := by
  have : IsProbabilityMeasure (boundaryMeasure P) :=
    isProbabilityMeasure_boundaryMeasure P T.two_le_dim
  unfold deltaComplexExt baryWeight
  have hsum : ∀ s : Finset P.Vertex,
      ∫ x, (∑ v ∈ s, f v * T.baryBasis v x) ∂(boundaryMeasure P) =
        ∑ v ∈ s, f v * ∫ x, T.baryBasis v x ∂(boundaryMeasure P) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp_rw [Finset.sum_insert hv]
      have hint_v : Integrable (fun x ↦ f v * T.baryBasis v x) (boundaryMeasure P) :=
        ((T.continuous_baryBasis v).const_mul (f v)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_s : Integrable (fun x ↦ ∑ u ∈ s, f u * T.baryBasis u x) (boundaryMeasure P) := by
        have hcont_s : Continuous (fun x ↦ ∑ u ∈ s, f u * T.baryBasis u x) := by
          have := fun u : P.Vertex ↦ T.continuous_baryBasis u
          fun_prop
        exact hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint_v hint_s, integral_const_mul, ih]
  exact hsum Finset.univ

/-- Barycentric vertex expectation $\mathbb{E}_{m_{\mathrm{bar}}^{\mathcal{T}}}[f]$. -/
def baryMean (f : P.Vertex → ℝ) : ℝ :=
  ∑ v : P.Vertex, f v * T.baryWeight v

/-- Barycentric vertex variance $\operatorname{Var}_{m_{\mathrm{bar}}^{\mathcal{T}}}(f)$. -/
def baryVar (f : P.Vertex → ℝ) : ℝ :=
  ∑ v : P.Vertex, (f v - T.baryMean f) ^ 2 * T.baryWeight v

/-- Consistent $P_1$ mass form $\mathcal{M}^{\mathcal{T}}(f) := \int_{\partial P} \tilde{f}^2\,d\mu$
(`AlexandrovSpectralPolytopes-2026.tex` L558). -/
def massForm (f : P.Vertex → ℝ) : ℝ :=
  ∫ x, (T.deltaComplexExt f x) ^ 2 ∂(boundaryMeasure P)

theorem baryVar_nonneg (f : P.Vertex → ℝ) : 0 ≤ T.baryVar f :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le

theorem baryVar_eq_zero_iff_const (f : P.Vertex → ℝ) :
    T.baryVar f = 0 ↔ ∀ v : P.Vertex, f v = T.baryMean f := by
  unfold baryVar
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le)]
  constructor
  · intro h v
    have hv := mul_eq_zero.mp (h v (Finset.mem_univ v)) |>.resolve_right (T.baryWeight_pos v).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · intro h v _
    rw [h v, sub_self, sq, zero_mul, zero_mul]

theorem baryMean_sub_baryMean (f : P.Vertex → ℝ) :
    T.baryMean (fun v ↦ f v - T.baryMean f) = 0 := by
  unfold baryMean
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, T.sum_baryWeight_eq_one, mul_one,
    sub_self]

theorem baryVar_sub_const {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P)
    (f : P.Vertex → ℝ) (c₀ : ℝ) :
    T.baryVar (fun v ↦ f v - c₀) = T.baryVar f := by
  have hm : T.baryMean (fun v ↦ f v - c₀) = T.baryMean f - c₀ := by
    unfold baryMean
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, T.sum_baryWeight_eq_one, mul_one]
  unfold baryVar
  rw [hm]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Exact cell-wise formula for `T.massForm f` via `lem_simplex_fem_mass_grad`. -/
theorem massForm_eq_sum_cells (f : P.Vertex → ℝ) :
    T.massForm f =
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : T.Cell,
          simplexVolume (T.simplex c) *
            ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (T.cellVertex c i)) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr T.one_le_dim
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have ha_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  unfold massForm
  have hcont_sq : Continuous (fun x ↦ (T.deltaComplexExt f x) ^ 2) := by
    have := T.continuous_deltaComplexExt f
    fun_prop
  rw [T.integral_boundaryMeasure_eq_sum_cells_of_continuous hcont_sq]
  have hcell : ∀ c : T.Cell,
      ∫ y in (T.simplex c).carrier, (T.deltaComplexExt f (T.chart c y)) ^ 2
        ∂(volume : Measure (Euc (d - 1))) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        (simplexVolume (T.simplex c) *
          ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
            (∑ i : Fin d, f (T.cellVertex c i)) ^ 2)) := by
    intro c
    have hcongr : Set.EqOn (fun y ↦ (T.deltaComplexExt f (T.chart c y)) ^ 2)
        (fun y ↦ (affineExt (T.simplex c) (f ∘ T.cellVertex c) y) ^ 2)
        (T.simplex c).carrier :=
      fun y hy ↦ by dsimp only; rw [T.deltaComplexExt_chart hy f]
    rw [setIntegral_congr_fun (T.simplex c).isClosed_carrier.measurableSet hcongr,
      (lem_simplex_fem_mass_grad T.two_le_dim (T.simplex c) (f ∘ T.cellVertex c)).2.2.2.1]
    dsimp only [Function.comp_apply]
    ring
  simp_rw [hcell]
  rw [← Finset.mul_sum]
  field_simp [hd_pos.ne', hd1_pos.ne', ha_pos.ne']

/-- Global mass-lumping lower bound:
$\frac{1}{d + 1} \sum_v f(v)^2 m_{\mathrm{bar}}^{\mathcal{T}}(\{v\}) \le
\mathcal{M}^{\mathcal{T}}(f)$. -/
theorem sum_sq_baryWeight_div_le_massForm (f : P.Vertex → ℝ) :
    (1 / ((d : ℝ) + 1)) * (∑ v : P.Vertex, (f v) ^ 2 * T.baryWeight v) ≤ T.massForm f := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr T.one_le_dim
  have ha_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  have hlhs : ∑ v : P.Vertex, (f v) ^ 2 * T.baryWeight v =
      (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ c : T.Cell, simplexVolume (T.simplex c) * ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2 := by
    have hexp_v : ∀ v : P.Vertex,
        (f v) ^ 2 * T.baryWeight v =
          (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
            ∑ c : T.Cell,
              (f v) ^ 2 * ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
                simplexVolume (T.simplex c) := fun v ↦ by
      rw [T.baryWeight_eq_sum_cells, ← mul_assoc, mul_comm ((f v) ^ 2), mul_assoc, Finset.mul_sum]
    simp_rw [hexp_v]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.mul_sum]
    have hcongr : ∀ v : P.Vertex,
        ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
          (f v) ^ 2 * simplexVolume (T.simplex c) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
          simplexVolume (T.simplex c) * (f (T.cellVertex c i)) ^ 2 := fun v ↦
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_comm]
    simp_rw [hcongr]
    rw [Finset.sum_fiberwise_of_maps_to (g := T.cellVertex c) (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.mul_sum]
  rw [hlhs, T.massForm_eq_sum_cells f, ← mul_assoc]
  have heq_c : (1 / ((d : ℝ) + 1)) * (1 / ((d : ℝ) * (boundaryArea P).toReal)) =
      1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal) := by
    field_simp [hd_pos.ne', ha_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne']
  rw [heq_c]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left simplex_mass_sum_sq_ge (simplexVolume_pos (T.simplex c)).le

/-- Exact global mass-lumping deficit identity (`eq:global-lumping-identity`, L668–671):
$$\sum_{v \in V} f(v)^2 m_{\mathrm{bar}}^{\mathcal{T}}(\{v\}) - \mathcal{M}^{\mathcal{T}}(f) =
  \frac{1}{d(d+1)\mathcal{H}^{d-1}(\partial P)} \sum_{c \in \mathcal{T}}
  \mathcal{H}^{d-1}(\hat{\sigma}_c) \sum_{i < j} (f(v_{c,i}) - f(v_{c,j}))^2.$$ -/
theorem global_mass_lumping_deficit_eq (f : P.Vertex → ℝ) :
    (∑ v : P.Vertex, (f v) ^ 2 * T.baryWeight v) - T.massForm f =
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : T.Cell,
          simplexVolume (T.simplex c) *
            ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
              (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr T.one_le_dim
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have ha_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  have hlhs : ∑ v : P.Vertex, (f v) ^ 2 * T.baryWeight v =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ((1 / (d : ℝ)) * ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) := by
    have hexp_v : ∀ v : P.Vertex,
        (f v) ^ 2 * T.baryWeight v =
          (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
            ∑ c : T.Cell,
              (f v) ^ 2 * ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
                simplexVolume (T.simplex c) := fun v ↦ by
      rw [T.baryWeight_eq_sum_cells, ← mul_assoc, mul_comm ((f v) ^ 2), mul_assoc, Finset.mul_sum]
    simp_rw [hexp_v]
    rw [← Finset.mul_sum]
    have hinner : ∑ v : P.Vertex, ∑ c : T.Cell,
          (f v) ^ 2 * ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            simplexVolume (T.simplex c) =
        ∑ c : T.Cell, simplexVolume (T.simplex c) * ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [Finset.mul_sum]
      have hcongr : ∀ v : P.Vertex,
          ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            (f v) ^ 2 * simplexVolume (T.simplex c) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = v),
            simplexVolume (T.simplex c) * (f (T.cellVertex c i)) ^ 2 := fun v ↦
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_comm]
      simp_rw [hcongr]
      rw [Finset.sum_fiberwise_of_maps_to (g := T.cellVertex c) (fun _ _ ↦ Finset.mem_univ _),
        ← Finset.mul_sum]
    rw [hinner]
    have hpull : ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ((1 / (d : ℝ)) * ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) =
        (1 / (d : ℝ)) * ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpull]
    field_simp [hd_pos.ne', ha_pos.ne']
  rw [hlhs, T.massForm_eq_sum_cells f]
  have hrw : (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        (∑ c : T.Cell, simplexVolume (T.simplex c) *
          ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
            (∑ i : Fin d, f (T.cellVertex c i)) ^ 2)) =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ((1 / ((d : ℝ) * ((d : ℝ) + 1))) *
            ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (T.cellVertex c i)) ^ 2)) := by
    have hpull : ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ((1 / ((d : ℝ) * ((d : ℝ) + 1))) *
            ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (T.cellVertex c i)) ^ 2)) =
        (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
          ∑ c : T.Cell, simplexVolume (T.simplex c) *
            ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (T.cellVertex c i)) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpull]
    field_simp [hd_pos.ne', hd1_pos.ne', ha_pos.ne']
  rw [hrw, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_def : ∑ c : T.Cell,
        (simplexVolume (T.simplex c) *
            ((1 / (d : ℝ)) * ∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) -
          simplexVolume (T.simplex c) *
            ((1 / ((d : ℝ) * ((d : ℝ) + 1))) *
              ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
                (∑ i : Fin d, f (T.cellVertex c i)) ^ 2))) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_sub,
      mass_lumping_deficit_identity (T.simplex c) (fun i ↦ f (T.cellVertex c i))]
    ring
  rw [hsum_def]
  field_simp [hd_pos.ne', hd1_pos.ne', ha_pos.ne']

/-- Conforming $P_1$ Dirichlet energy
$\mathcal{E}_{P_1}^{\mathcal{T}}(f) := \int_{\partial P} |\nabla \tilde{f}|^2 \, d\mu$
(`eq:p1-dirichlet-cotan`, L561). -/
def dirichletEnergyP1 (f : P.Vertex → ℝ) : ℝ :=
  ∫ x, ((TauCeti.localLipschitzConstant (T.deltaComplexExt f) x).toReal) ^ 2 ∂(boundaryMeasure P)

theorem dirichletEnergyP1_nonneg (f : P.Vertex → ℝ) : 0 ≤ T.dirichletEnergyP1 f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem dirichletEnergyP1_sub_const (f : P.Vertex → ℝ) (c₀ : ℝ) :
    T.dirichletEnergyP1 (fun v ↦ f v - c₀) = T.dirichletEnergyP1 f := by
  unfold dirichletEnergyP1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hsl : TauCeti.localLipschitzConstant (T.deltaComplexExt (fun v ↦ f v - c₀)) x =
      TauCeti.localLipschitzConstant (T.deltaComplexExt f) x := by
    rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def]
    congr 1
    ext y
    simp only [T.deltaComplexExt_sub_const, edist_dist, Real.dist_eq]
    ring_nf
  dsimp only
  rw [hsl]

/-- Exact cell-wise Euclidean gradient representation of `T.dirichletEnergyP1 f`. -/
theorem dirichletEnergyP1_eq_sum_cells (f : P.Vertex → ℝ) :
    T.dirichletEnergyP1 f =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : T.Cell,
          simplexVolume (T.simplex c) *
            ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2 := by
  classical
  -- Construct piecewise-constant energy density agreeing `boundaryMeasure P`-a.e. with
  -- `(localLipschitzConstant (T.deltaComplexExt f) x).toReal ^ 2`:
  let g_ae : BoundaryPoint P → ℝ := fun x ↦
    ∑ c : T.Cell, (T.openCell c).indicator
      (fun _ ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) x
  have hg_meas : Measurable g_ae := by
    unfold g_ae
    refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
    exact measurable_const.indicator (T.isOpen_openCell c).measurableSet
  have hae_eq : (fun x ↦ ((TauCeti.localLipschitzConstant (T.deltaComplexExt f) x).toReal) ^ 2) =ᵐ[
      boundaryMeasure P] g_ae := by
    filter_upwards [(T.lem_lip_extension_slope_deltaComplex f).2.2] with x ⟨c₀, hx_c₀, hx_eq⟩
    dsimp only [g_ae]
    rw [hx_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Set.indicator_of_mem hx_c₀]
    have hrest : ∑ c ∈ Finset.univ.erase c₀,
        (T.openCell c).indicator
          (fun _ ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) x = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ Set.indicator_of_notMem ?_ _
      intro hxc
      exact Set.disjoint_left.mp
        (T.openCell_pairwiseDisjoint (Finset.mem_erase.mp hc).1.symm) hx_c₀ hxc
    rw [hrest, add_zero]
  have hg_bdd : ∀ x : BoundaryPoint P,
      ‖g_ae x‖ ≤ ∑ c : T.Cell, ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2 := by
    intro x
    dsimp only [g_ae]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    by_cases hx : x ∈ T.openCell c
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  unfold dirichletEnergyP1
  rw [integral_congr_ae hae_eq, T.integral_boundaryMeasure_eq_sum_cells hg_meas hg_bdd]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  -- Restrict from `(T.simplex c).carrier` to `(T.simplex c).openCarrier`:
  have hconv : (volume : Measure (Euc (d - 1))).restrict (T.simplex c).carrier =
      (volume : Measure (Euc (d - 1))).restrict (T.simplex c).openCarrier :=
    (T.simplex c).convex_carrier.restrict_eq_restrict_interior volume
  have hval_open : Set.EqOn (fun y ↦ g_ae (T.chart c y))
      (fun _ ↦ ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2)
      (T.simplex c).openCarrier := by
    intro y hy
    have hxc : T.chart c y ∈ T.openCell c := ⟨y, hy, rfl⟩
    dsimp only [g_ae]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Set.indicator_of_mem hxc]
    have hrest : ∑ c' ∈ Finset.univ.erase c,
        (T.openCell c').indicator
          (fun _ ↦ ‖affineExtGrad (T.simplex c') (f ∘ T.cellVertex c')‖ ^ 2) (T.chart c y) = 0 := by
      refine Finset.sum_eq_zero fun c' hc' ↦ Set.indicator_of_notMem ?_ _
      intro hxc'
      exact Set.disjoint_left.mp
        (T.openCell_pairwiseDisjoint (Finset.mem_erase.mp hc').1.symm) hxc hxc'
    rw [hrest, add_zero]
  have hreal_vol : (volume : Measure (Euc (d - 1))).real (T.simplex c).openCarrier =
      simplexVolume (T.simplex c) := by
    rw [Measure.real, ← Measure.restrict_apply_univ, ← hconv, Measure.restrict_apply_univ,
      volume_carrier_eq_ofReal_simplexVolume (T.simplex c),
      ENNReal.toReal_ofReal (simplexVolume_pos (T.simplex c)).le]
  rw [hconv, setIntegral_congr_fun (T.simplex c).isOpen_openCarrier.measurableSet hval_open,
    setIntegral_const, hreal_vol, smul_eq_mul]

/-- Cell-pair cotangent stiffness contribution
$-\mathcal{H}^{d-1}(\hat{\sigma}_c)\,\langle \nabla \hat{\beta}_i, \nabla \hat{\beta}_j \rangle /
\mathcal{H}^{d-1}(\partial P)$. -/
def cotanPairWeight (c : T.Cell) (i j : Fin d) : ℝ :=
  -(simplexVolume (T.simplex c) * ⟪baryGrad (T.simplex c) i, baryGrad (T.simplex c) j⟫) /
    (boundaryArea P).toReal

theorem cotanPairWeight_symm (c : T.Cell) (i j : Fin d) :
    T.cotanPairWeight c i j = T.cotanPairWeight c j i := by
  unfold cotanPairWeight
  rw [real_inner_comm]

/-- Aggregated symmetric vertex-pair cotangent weight $W_{uv}^{\mathrm{cot}}(\mathcal{T})$
(`AlexandrovSpectralPolytopes-2026.tex` L563–567): sums parallel multi-edges across cells and model
edge pairs $\{i, j\}$ mapped onto $\{u, v\}$ for $u \neq v$, while setting diagonal / self-loop
entries $u = v$ to `0`. -/
def cotanWeight (u v : P.Vertex) : ℝ :=
  if u = v then 0
  else
    ∑ c : T.Cell,
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
        (fun p ↦ p.1 < p.2 ∧
          ((T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
           (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))),
        T.cotanPairWeight c p.1 p.2

@[simp]
theorem cotanWeight_self (u : P.Vertex) : T.cotanWeight u u = 0 := by
  simp [cotanWeight]

theorem cotanWeight_symm (u v : P.Vertex) : T.cotanWeight u v = T.cotanWeight v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv
    simp only [cotanWeight, huv, hvu, ↓reduceIte]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

/-- **Exact Pinkall–Polthier / Dziuk Cotangent Stiffness Decomposition**
(`eq:p1-dirichlet-cotan`, L560–567):
$$\mathcal{E}_{P_1}^{\mathcal{T}}(f) = \frac{1}{2} \sum_{u, v \in V(P)}
  W_{uv}^{\mathrm{cot}}(\mathcal{T})\,(f(u) - f(v))^2,$$
where parallel edges between $u \neq v$ are aggregated into $W_{uv}^{\mathrm{cot}}(\mathcal{T})$ and
any self-loop ($u = v$) contributes $0$. -/
theorem dirichletEnergyP1_eq_sum_cotanWeight (f : P.Vertex → ℝ) :
    T.dirichletEnergyP1 f =
      (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v : P.Vertex,
        T.cotanWeight u v * (f u - f v) ^ 2 := by
  rw [T.dirichletEnergyP1_eq_sum_cells f]
  -- Expand each cell's stiffness via `lem_simplex_fem_mass_grad` (`exact_stiffness_identity`):
  have hcell_stiff : ∀ c : T.Cell,
      ((boundaryArea P).toReal)⁻¹ *
        (simplexVolume (T.simplex c) *
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        T.cotanPairWeight c p.1 p.2 *
          (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2 := by
    intro c
    rw [(lem_simplex_fem_mass_grad T.two_le_dim (T.simplex c) (f ∘ T.cellVertex c)).2.2.2.2.2.2.2.1,
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    -- Convert `∑ i, ∑ j, if i < j ...` to `∑ p, if p.1 < p.2 ...`:
    rw [← Finset.sum_product', Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 < p.2
    · simp only [hp, ↓reduceIte, cotanPairWeight, Function.comp_apply]
      ring
    · simp only [hp, ↓reduceIte]
  rw [Finset.mul_sum]
  simp_rw [hcell_stiff]
  -- Match cell-by-cell with `(1/2) ∑ u, ∑ v` by interchanging `c` and `(u, v)`:
  have hrhs : (1 / 2 : ℝ) *
        (∑ u : P.Vertex, ∑ v : P.Vertex, T.cotanWeight u v * (f u - f v) ^ 2) =
      ∑ c : T.Cell, (1 / 2 : ℝ) *
        ∑ u : P.Vertex, ∑ v : P.Vertex,
          (if u = v then 0
           else ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
             (fun p ↦ p.1 < p.2 ∧
               ((T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))),
             T.cotanPairWeight c p.1 p.2) * (f u - f v) ^ 2 := by
    have hexpand : ∀ u v : P.Vertex,
        T.cotanWeight u v * (f u - f v) ^ 2 =
          ∑ c : T.Cell,
            (if u = v then 0
             else ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
               (fun p ↦ p.1 < p.2 ∧
                 ((T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                  (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))),
               T.cotanPairWeight c p.1 p.2) * (f u - f v) ^ 2 := by
      intro u v
      by_cases huv : u = v
      · simp [cotanWeight, huv]
      · simp only [cotanWeight, huv, ↓reduceIte, Finset.sum_mul]
    simp_rw [hexpand]
    conv_lhs =>
      arg 2
      rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  -- Now fix `c : T.Cell` and interchange `∑ u, ∑ v` with `∑ p with p.1 < p.2`:
  let P_lt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hswap_p : ∀ u v : P.Vertex,
      (if u = v then 0
       else ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
         (fun p ↦ p.1 < p.2 ∧
           ((T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
            (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))),
         T.cotanPairWeight c p.1 p.2) * (f u - f v) ^ 2 =
      ∑ p ∈ P_lt,
        if u ≠ v ∧ ((T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
          (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))
        then T.cotanPairWeight c p.1 p.2 * (f u - f v) ^ 2
        else 0 := by
    intro u v
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.sum_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [P_lt, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hswap_p]
  conv_rhs =>
    arg 2
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  set a := T.cellVertex c p.1
  set b := T.cellVertex c p.2
  by_cases hab : a = b
  · -- Self-loop (`cellVertex c p.1 = cellVertex c p.2`): both sides vanish!
    have hlhs0 : T.cotanPairWeight c p.1 p.2 * (f a - f b) ^ 2 = 0 := by
      rw [hab, sub_self, sq, mul_zero, mul_zero]
    have hrhs0 : (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v : P.Vertex,
        (if u ≠ v ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
         then T.cotanPairWeight c p.1 p.2 * (f u - f v) ^ 2 else 0) = 0 := by
      have h0 : ∀ u v : P.Vertex,
          (if u ≠ v ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
           then T.cotanPairWeight c p.1 p.2 * (f u - f v) ^ 2 else 0) = 0 := by
        intro u v
        by_cases hcnd : u ≠ v ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
        · rcases hcnd with ⟨huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact absurd hab huv
          · exact absurd hab.symm huv
        · simp [hcnd]
      simp [h0]
    rw [hlhs0, hrhs0]
  · -- Distinct endpoints `a ≠ b`: exactly `(u, v) = (a, b)` and `(u, v) = (b, a)` survive!
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let pair_set : Finset (P.Vertex × P.Vertex) := {(a, b), (b, a)}
    have hne_pair : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
    have hnot_mem : (a, b) ∉ ({(b, a)} : Finset (P.Vertex × P.Vertex)) := by simp [hne_pair]
    have hsub_zero : ∑ q ∈ (Finset.univ : Finset (P.Vertex × P.Vertex)),
          (if q.1 ≠ q.2 ∧ ((a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1))
           then T.cotanPairWeight c p.1 p.2 * (f q.1 - f q.2) ^ 2 else 0) =
        ∑ q ∈ pair_set,
          (if q.1 ≠ q.2 ∧ ((a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1))
           then T.cotanPairWeight c p.1 p.2 * (f q.1 - f q.2) ^ 2 else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not ↦ ?_).symm
      have hnot_cond : ¬ (q.1 ≠ q.2 ∧ ((a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1))) := by
        rintro ⟨_, ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩⟩
        · have hq_eq : q = (a, b) := Prod.ext ha_eq.symm hb_eq.symm
          exact hq_not (by rw [hq_eq]; simp [pair_set])
        · have hq_eq : q = (b, a) := Prod.ext hb_eq.symm ha_eq.symm
          exact hq_not (by rw [hq_eq]; simp [pair_set])
      simp [hnot_cond]
    rw [hsub_zero]
    dsimp only [pair_set]
    rw [Finset.sum_insert hnot_mem, Finset.sum_singleton]
    have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ne_eq, not_false_eq_true, and_self, true_or, or_true, ↓reduceIte]
    ring

/-- General non-obtuse cotangent weight non-negativity (`AlexandrovSpectralPolytopes-2026.tex`
L617): whenever $-\langle \nabla \hat{\beta}_i, \nabla \hat{\beta}_j \rangle \ge 0$ for all
$i < j$ on every model simplex of `T`, all `cotanWeight T u v ≥ 0`. -/
theorem cotanWeight_nonneg_of_nonobtuse
    (h : ∀ (c : T.Cell) (i j : Fin d), i < j →
      0 ≤ -⟪baryGrad (T.simplex c) i, baryGrad (T.simplex c) j⟫)
    (u v : P.Vertex) :
    0 ≤ T.cotanWeight u v := by
  unfold cotanWeight
  split_ifs with huv
  · exact le_rfl
  · refine Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
    unfold cotanPairWeight
    have hnum : 0 ≤ -(simplexVolume (T.simplex c) *
        ⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫) := by
      have h1 : -(simplexVolume (T.simplex c) *
          ⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫) =
        simplexVolume (T.simplex c) *
          (-⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫) := by ring
      rw [h1]
      exact mul_nonneg (simplexVolume_pos (T.simplex c)).le (h c p.1 p.2 hlt)
    exact div_nonneg hnum T.boundaryArea_toReal_pos.le

end GeneralDimension

end IntrinsicDeltaComplex

/-! ### 6. 3D Intrinsic Delaunay $\Delta$-Complexes (`IntrinsicDelaunay3`) -/

section Delaunay3D

/-- First endpoint index `< sideIdx2 k` of the side of a model triangle `Fin 3` opposite vertex
`k : Fin 3`. -/
def triangleSideIdx1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- Second endpoint index `> sideIdx1 k` of the side of a model triangle `Fin 3` opposite vertex
`k : Fin 3`. -/
def triangleSideIdx2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Interior angle $\theta_k \in (0, \pi)$ opposite triangle side `s = (c, k) : T.Cell × Fin 3` in
a 3D intrinsic $\Delta$-complex. -/
def sideOppositeAngle {P : ConvexPolytope 3} (T : IntrinsicDeltaComplex P)
    (s : T.Cell × Fin 3) : ℝ :=
  triangleOppositeAngle (T.simplex s.1) (triangleSideIdx1 s.2) (triangleSideIdx2 s.2) s.2

theorem sideOppositeAngle_mem_Ioo {P : ConvexPolytope 3} (T : IntrinsicDeltaComplex P)
    (s : T.Cell × Fin 3) :
    sideOppositeAngle T s ∈ Set.Ioo 0 Real.pi := by
  have hne : triangleSideIdx1 s.2 ≠ triangleSideIdx2 s.2 ∧
      triangleSideIdx1 s.2 ≠ s.2 ∧ triangleSideIdx2 s.2 ≠ s.2 :=
    (by decide : ∀ k : Fin 3, triangleSideIdx1 k ≠ triangleSideIdx2 k ∧
      triangleSideIdx1 k ≠ k ∧ triangleSideIdx2 k ≠ k) s.2
  exact triangleOppositeAngle_mem_Ioo (T.simplex s.1) hne.1 hne.2.1 hne.2.2

/-- Bobenko–Springborn intrinsic Delaunay $\Delta$-complex on the closed polyhedral surface
$\partial P$ (`d = 3`, `AlexandrovSpectralPolytopes-2026.tex` L618, L686–687):
extends `IntrinsicDeltaComplex P` with the fixed-point-free edge-gluing involution `twin` pairing
the two triangle sides incident to each interior $1$-cell $e \in E(\mathcal{T})$, satisfying the
intrinsic Delaunay condition $\alpha_e + \beta_e \le \pi$ on every $1$-cell. -/
structure IntrinsicDelaunay3 (P : ConvexPolytope 3) extends IntrinsicDeltaComplex P where
  /-- Fixed-point-free involution pairing the two half-edges / triangle-sides across each interior
  $1$-cell $e \in E(\mathcal{T})$ of the closed surface $\partial P$. -/
  twin : Cell × Fin 3 → Cell × Fin 3
  /-- `twin` is an involution (`twin (twin s) = s`). -/
  twin_involutive : Function.Involutive twin
  /-- No triangle side is glued to itself (`twin s ≠ s`). -/
  twin_ne_self : ∀ s : Cell × Fin 3, twin s ≠ s
  /-- Glued sides have the same unordered pair of endpoint vertices in `P.Vertex`: either in
  matching orientation or reversed orientation. -/
  twin_endpoints :
    ∀ s : Cell × Fin 3,
      let u₁ := toIntrinsicDeltaComplex.cellVertex s.1 (triangleSideIdx1 s.2)
      let v₁ := toIntrinsicDeltaComplex.cellVertex s.1 (triangleSideIdx2 s.2)
      let u₂ := toIntrinsicDeltaComplex.cellVertex (twin s).1 (triangleSideIdx1 (twin s).2)
      let v₂ := toIntrinsicDeltaComplex.cellVertex (twin s).1 (triangleSideIdx2 (twin s).2)
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)
  /-- **Intrinsic Delaunay angle-sum condition**: for every interior $1$-cell $e$ represented by
  paired sides `s` and `twin s`, the sum of opposite interior angles satisfies
  $\alpha_e + \beta_e \le \pi$. -/
  delaunay_angle_sum_le_pi :
    ∀ s : Cell × Fin 3,
      sideOppositeAngle toIntrinsicDeltaComplex s +
        sideOppositeAngle toIntrinsicDeltaComplex (twin s) ≤ Real.pi

namespace IntrinsicDelaunay3

variable {P : ConvexPolytope 3} (D : IntrinsicDelaunay3 P)

/-- $1$-cell Delaunay cotangent weight $w_e^{\mathrm{Del}}$ across the paired triangle sides `s`
and `D.twin s` (`AlexandrovSpectralPolytopes-2026.tex` L687). -/
def delaunayEdgeWeight (s : D.Cell × Fin 3) : ℝ :=
  D.cotanPairWeight s.1 (triangleSideIdx1 s.2) (triangleSideIdx2 s.2) +
    D.cotanPairWeight (D.twin s).1 (triangleSideIdx1 (D.twin s).2)
      (triangleSideIdx2 (D.twin s).2)

theorem delaunayEdgeWeight_twin (s : D.Cell × Fin 3) :
    D.delaunayEdgeWeight (D.twin s) = D.delaunayEdgeWeight s := by
  unfold delaunayEdgeWeight
  rw [D.twin_involutive s, add_comm]

/-- **Pinkall–Polthier 3D Delaunay Edge Formula**:
$$w_e^{\mathrm{Del}} = \frac{\cot \alpha_e + \cot \beta_e}{2\,\mathcal{H}^2(\partial P)}.$$ -/
theorem delaunayEdgeWeight_eq_cot_sum (s : D.Cell × Fin 3) :
    D.delaunayEdgeWeight s =
      (Real.cot (sideOppositeAngle D.toIntrinsicDeltaComplex s) +
        Real.cot (sideOppositeAngle D.toIntrinsicDeltaComplex (D.twin s))) /
        (2 * (boundaryArea P).toReal) := by
  have hne_s : triangleSideIdx1 s.2 ≠ triangleSideIdx2 s.2 ∧
      triangleSideIdx1 s.2 ≠ s.2 ∧ triangleSideIdx2 s.2 ≠ s.2 :=
    (by decide : ∀ k : Fin 3, triangleSideIdx1 k ≠ triangleSideIdx2 k ∧
      triangleSideIdx1 k ≠ k ∧ triangleSideIdx2 k ≠ k) s.2
  have hne_t : triangleSideIdx1 (D.twin s).2 ≠ triangleSideIdx2 (D.twin s).2 ∧
      triangleSideIdx1 (D.twin s).2 ≠ (D.twin s).2 ∧
      triangleSideIdx2 (D.twin s).2 ≠ (D.twin s).2 :=
    (by decide : ∀ k : Fin 3, triangleSideIdx1 k ≠ triangleSideIdx2 k ∧
      triangleSideIdx1 k ≠ k ∧ triangleSideIdx2 k ≠ k) (D.twin s).2
  unfold delaunayEdgeWeight IntrinsicDeltaComplex.cotanPairWeight sideOppositeAngle
  rw [triangle_neg_area_inner_baryGrad_eq_half_cot (D.simplex s.1) hne_s.1 hne_s.2.1 hne_s.2.2,
    triangle_neg_area_inner_baryGrad_eq_half_cot (D.simplex (D.twin s).1)
      hne_t.1 hne_t.2.1 hne_t.2.2]
  have ha_ne : (boundaryArea P).toReal ≠ 0 := D.toIntrinsicDeltaComplex.boundaryArea_toReal_pos.ne'
  field_simp [ha_ne]

/-- **Non-Negativity of Every $1$-Cell Delaunay Weight** (`w_e^{Del} ≥ 0`):
follows unconditionally from $\alpha_e, \beta_e \in (0, \pi)$, $\alpha_e + \beta_e \le \pi$, and
$\mathcal{H}^2(\partial P) > 0$. -/
theorem delaunayEdgeWeight_nonneg (s : D.Cell × Fin 3) :
    0 ≤ D.delaunayEdgeWeight s := by
  rw [D.delaunayEdgeWeight_eq_cot_sum s]
  have hα := sideOppositeAngle_mem_Ioo D.toIntrinsicDeltaComplex s
  have hβ := sideOppositeAngle_mem_Ioo D.toIntrinsicDeltaComplex (D.twin s)
  have hnum := cot_add_cot_nonneg_of_add_le_pi hα.1 hα.2 hβ.1 hβ.2 (D.delaunay_angle_sum_le_pi s)
  have hden : 0 < 2 * (boundaryArea P).toReal :=
    mul_pos two_pos D.toIntrinsicDeltaComplex.boundaryArea_toReal_pos
  exact div_nonneg hnum hden.le

/-- **Aggregated Simple-Edge Delaunay Non-Negativity** (`W_{uv}^{Del} ≥ 0`,
`AlexandrovSpectralPolytopes-2026.tex` L618, L687):
for every pair of vertices `u, v : P.Vertex`, the aggregated cotangent weight `D.cotanWeight u v`
equals $\frac{1}{2}$ times the sum of $w_e^{\mathrm{Del}}$ over half-edges spanning `{u, v}`, hence
satisfies `0 ≤ D.cotanWeight u v`. -/
theorem cotanWeight_eq_half_sum_delaunayEdgeWeight {u v : P.Vertex} (huv : u ≠ v) :
    D.cotanWeight u v =
      (1 / 2 : ℝ) *
        ∑ s ∈ (Finset.univ : Finset (D.Cell × Fin 3)).filter
          (fun s ↦
            (D.cellVertex s.1 (triangleSideIdx1 s.2) = u ∧
              D.cellVertex s.1 (triangleSideIdx2 s.2) = v) ∨
            (D.cellVertex s.1 (triangleSideIdx1 s.2) = v ∧
              D.cellVertex s.1 (triangleSideIdx2 s.2) = u)),
          D.delaunayEdgeWeight s := by
  -- Bijection between `{p : Fin 3 × Fin 3 | p.1 < p.2}` and `Fin 3`
  -- (`k ↦ (sideIdx1 k, sideIdx2 k)`):
  have hp_bij : ∀ c : D.Cell,
      ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
        (fun p ↦ p.1 < p.2 ∧
          ((D.cellVertex c p.1 = u ∧ D.cellVertex c p.2 = v) ∨
           (D.cellVertex c p.1 = v ∧ D.cellVertex c p.2 = u))),
        D.cotanPairWeight c p.1 p.2 =
      ∑ k ∈ (Finset.univ : Finset (Fin 3)).filter
        (fun k ↦
          (D.cellVertex c (triangleSideIdx1 k) = u ∧
            D.cellVertex c (triangleSideIdx2 k) = v) ∨
          (D.cellVertex c (triangleSideIdx1 k) = v ∧
            D.cellVertex c (triangleSideIdx2 k) = u)),
        D.cotanPairWeight c (triangleSideIdx1 k) (triangleSideIdx2 k) := by
    intro c
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three]
    have hexp_pair : ∀ f : Fin 3 × Fin 3 → ℝ,
        ∑ p : Fin 3 × Fin 3, f p =
          f (0, 0) + f (0, 1) + f (0, 2) +
          f (1, 0) + f (1, 1) + f (1, 2) +
          f (2, 0) + f (2, 1) + f (2, 2) := fun f ↦ by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    rw [hexp_pair]
    have h00 : ¬ ((0 : Fin 3) < 0) := by decide
    have h10 : ¬ ((1 : Fin 3) < 0) := by decide
    have h11 : ¬ ((1 : Fin 3) < 1) := by decide
    have h20 : ¬ ((2 : Fin 3) < 0) := by decide
    have h21 : ¬ ((2 : Fin 3) < 1) := by decide
    have h22 : ¬ ((2 : Fin 3) < 2) := by decide
    have h01 : (0 : Fin 3) < 1 := by decide
    have h02 : (0 : Fin 3) < 2 := by decide
    have h12 : (1 : Fin 3) < 2 := by decide
    have hs10 : triangleSideIdx1 0 = 1 := rfl
    have hs20 : triangleSideIdx2 0 = 2 := rfl
    have hs11 : triangleSideIdx1 1 = 0 := rfl
    have hs21 : triangleSideIdx2 1 = 2 := rfl
    have hs12 : triangleSideIdx1 2 = 0 := rfl
    have hs22 : triangleSideIdx2 2 = 1 := rfl
    simp only [h00, h10, h11, h20, h21, h22, h01, h02, h12,
      hs10, hs20, hs11, hs21, hs12, hs22, false_and, true_and, ↓reduceIte]
    ring
  let S_uv : Finset (D.Cell × Fin 3) :=
    (Finset.univ : Finset (D.Cell × Fin 3)).filter
      (fun s ↦
        (D.cellVertex s.1 (triangleSideIdx1 s.2) = u ∧
          D.cellVertex s.1 (triangleSideIdx2 s.2) = v) ∨
        (D.cellVertex s.1 (triangleSideIdx1 s.2) = v ∧
          D.cellVertex s.1 (triangleSideIdx2 s.2) = u))
  have hcot_sum : D.cotanWeight u v =
      ∑ s ∈ S_uv, D.cotanPairWeight s.1 (triangleSideIdx1 s.2) (triangleSideIdx2 s.2) := by
    simp only [IntrinsicDeltaComplex.cotanWeight, huv, ↓reduceIte]
    simp_rw [hp_bij, Finset.sum_filter]
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
  -- `D.twin` maps `S_uv` bijectively onto `S_uv`:
  have htwin_mem : ∀ s ∈ S_uv, D.twin s ∈ S_uv := by
    intro s hs
    have hs_end := (Finset.mem_filter.mp hs).2
    have htw := D.twin_endpoints s
    dsimp only at htw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hs_end with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases htw with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · exact Or.inl ⟨he1.symm.trans hu1, he2.symm.trans hv1⟩
    · exact Or.inr ⟨he2.symm.trans hv1, he1.symm.trans hu1⟩
    · exact Or.inr ⟨he1.symm.trans hv1, he2.symm.trans hu1⟩
    · exact Or.inl ⟨he2.symm.trans hu1, he1.symm.trans hv1⟩
  have hsum_twin : ∑ s ∈ S_uv,
        D.cotanPairWeight (D.twin s).1 (triangleSideIdx1 (D.twin s).2)
          (triangleSideIdx2 (D.twin s).2) =
      ∑ s ∈ S_uv, D.cotanPairWeight s.1 (triangleSideIdx1 s.2) (triangleSideIdx2 s.2) :=
    Finset.sum_bij (fun s _ ↦ D.twin s) htwin_mem
      (fun _ _ _ _ h ↦ D.twin_involutive.injective h)
      (fun s hs ↦ ⟨D.twin s, htwin_mem s hs, D.twin_involutive s⟩)
      (fun _ _ ↦ rfl)
  rw [hcot_sum]
  dsimp only [delaunayEdgeWeight]
  rw [Finset.sum_add_distrib, hsum_twin]
  change _ = (1 / 2 : ℝ) * (_ + _)
  ring

theorem cotanWeight_nonneg {P : ConvexPolytope 3} (D : IntrinsicDelaunay3 P) (u v : P.Vertex) :
    0 ≤ D.cotanWeight u v := by
  by_cases huv : u = v
  · rw [huv, D.toIntrinsicDeltaComplex.cotanWeight_self]
  · rw [D.cotanWeight_eq_half_sum_delaunayEdgeWeight huv]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ D.delaunayEdgeWeight_nonneg s)

end IntrinsicDelaunay3

end Delaunay3D

export IntrinsicDeltaComplex
  (deltaComplexExt baryWeight baryMeasure baryMean baryVar massForm dirichletEnergyP1 cotanWeight
   maxEdgeLen)

/-- Top-level export of `IntrinsicDeltaComplex.lem_lip_extension_slope_deltaComplex`
(`lem:lip-extension-slope`, `AlexandrovSpectralPolytopes-2026.tex` L512–520). -/
theorem lem_lip_extension_slope_deltaComplex {d : ℕ} {P : ConvexPolytope d}
    (T : IntrinsicDeltaComplex P) (f : P.Vertex → ℝ) :
    LipschitzWith (T.maxExtGradNorm f).toNNReal (T.deltaComplexExt f) ∧
    (∀ (c : T.Cell), ∀ y ∈ (T.simplex c).openCarrier,
      TauCeti.localLipschitzConstant (T.deltaComplexExt f) (T.chart c y) =
        ENNReal.ofReal ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖) ∧
    (∀ᵐ x ∂(boundaryMeasure P),
      ∃ c : T.Cell, x ∈ T.openCell c ∧
        (TauCeti.localLipschitzConstant (T.deltaComplexExt f) x).toReal =
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖) :=
  T.lem_lip_extension_slope_deltaComplex f

end RoughRicciPolytopes

end
