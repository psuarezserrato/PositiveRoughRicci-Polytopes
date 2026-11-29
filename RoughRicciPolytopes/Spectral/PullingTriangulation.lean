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

public import RoughRicciPolytopes.Spectral.IntrinsicDeltaComplex
public import RoughRicciPolytopes.BoundaryRoughCD.JungVoronoi

/-!
# Vertex-Preserving Pulling Triangulations of Convex Polytope Boundaries

This module implements Lee (1997) / De Loera–Rambau–Santos Lemma 4.3.2
(`AlexandrovSpectralPolytopes-2026.tex` L689–701) unconditionally for every full-dimensional convex
$d$-polytope `P : ConvexPolytope d` (`3 ≤ d`):

1. **Recursive Cone-Pulling on Exposed Faces (`pullSimplices`)**:
   Fixes a global vertex order `vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)` and constructs, by
   recursion on face dimension $k \in \mathbb{N}$, a canonical family of $(k + 1)$-vertex simplices
   on every nonempty $k$-dimensional exposed face $G$ of $P$ by coning the $\prec$-minimum vertex
   $v_{\min}(G) \in V(G)$ over the $(k - 1)$-subfacets of $G$ not containing $v_{\min}(G)$.
2. **Master Barycentric Consistency & Open-Cell Disjointness**:
   Proves by strong induction on $k_1 + k_2$ using `IsExposed.isExtreme` and strict monotonicity of
   `vOrd ∘ σ` that whenever two pulling simplices (possibly in distinct faces/facets!) represent the
   same ambient point $x \in \mathbb{R}^d$ via non-negative convex weights, they assign identical
   weights to every vertex $v \in V(P)$.
3. **Edge Coverage & Simplicial Polytope Specialization**:
   Every $1$-skeleton edge $\{u, v\} \in E(P)$ (`P.oneSkeleton.Adj u v`) occurs as a $1$-face of at
   least one $(d - 1)$-simplex, each $(d - 1)$-simplex lies in a unique facet $F(\sigma) \in
   \mathcal{F}(P)$, and when `IsSimplicialPolytope P` holds, each facet contains a unique cell.
4. **Canonical `IntrinsicDeltaComplex P` (`PullingTriangulation.toIntrinsicDeltaComplex`)**:
   Equips every facet $F \in \mathcal{F}(P)$ with an explicit Euclidean isometric affine chart
   $\mathbb{R}^{d-1} \simeq \operatorname{aff}(F)$ and proves **`exists_pullingTriangulation`**.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology AffineSubspace
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Function

namespace RoughRicciPolytopes

/-! ### 1. Exposed Faces & Minimum-Vertex Pulling Infrastructure -/

/-- Bundled nonempty exposed face of `P.carrier`. -/
@[ext]
structure ExposedFace {d : ℕ} (P : ConvexPolytope d) where
  /-- Underlying subset $G \subseteq \mathbb{R}^d$. -/
  carrier : Set (Euc d)
  /-- Nonemptiness of $G$. -/
  nonempty : carrier.Nonempty
  /-- Exposed-face property in `P.carrier`. -/
  isExposed : IsExposed ℝ P.carrier carrier

namespace ExposedFace

section Instances

variable {d : ℕ} (P : ConvexPolytope d)

instance instFinite : Finite (ExposedFace P) := by
  have : Finite {S : Set (Euc d) // IsExposed ℝ P.carrier S} :=
    P.isConvexPolyhedron.finite_setOf_isExposed
  refine Finite.of_injective (fun G : ExposedFace P ↦ (⟨G.carrier, G.isExposed⟩ :
    {S : Set (Euc d) // IsExposed ℝ P.carrier S})) ?_
  intro G₁ G₂ h
  exact ExposedFace.ext (congrArg Subtype.val h)

instance instFintype : Fintype (ExposedFace P) :=
  Fintype.ofFinite (ExposedFace P)

end Instances

section API

variable {d : ℕ} {P : ConvexPolytope d}

theorem subset_carrier (G : ExposedFace P) : G.carrier ⊆ P.carrier :=
  G.isExposed.subset

theorem convex (G : ExposedFace P) : Convex ℝ G.carrier :=
  G.isExposed.convex P.convex

theorem isClosed (G : ExposedFace P) : IsClosed G.carrier :=
  G.isExposed.isClosed P.isClosed

theorem isCompact (G : ExposedFace P) : IsCompact G.carrier :=
  P.isCompact.of_isClosed_subset G.isClosed G.subset_carrier

/-- Dimension $\dim(\operatorname{aff} G) = \operatorname{finrank}_{\mathbb{R}}
(\operatorname{vectorSpan}_{\mathbb{R}} G)$. -/
def dim (G : ExposedFace P) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ G.carrier)

/-- Finite set of vertices of `P` lying in `G.carrier`. -/
def vertices (G : ExposedFace P) : Finset P.Vertex :=
  Finset.univ.filter fun v ↦ v.1 ∈ G.carrier

@[simp]
theorem mem_vertices_iff (G : ExposedFace P) (v : P.Vertex) :
    v ∈ G.vertices ↔ v.1 ∈ G.carrier := by
  simp [vertices]

theorem carrier_eq_convexHull_vertices (G : ExposedFace P) :
    G.carrier =
      convexHull ℝ ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex)) := by
  have himg : ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex)) =
      P.vertices ∩ G.carrier := by
    ext x
    constructor
    · rintro ⟨v, hvG, rfl⟩
      exact ⟨v.2, (G.mem_vertices_iff v).mp hvG⟩
    · rintro ⟨hxV, hxG⟩
      exact ⟨⟨x, hxV⟩, (G.mem_vertices_iff ⟨x, hxV⟩).mpr hxG, rfl⟩
  rw [himg]
  exact P.exposed_eq_convexHull_vertices G.isExposed

theorem vertices_nonempty (G : ExposedFace P) : G.vertices.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hemp : G.carrier = ∅ := by
    rw [G.carrier_eq_convexHull_vertices, h]
    simp
  exact G.nonempty.ne_empty hemp

/-- Minimum vertex $v_{\min}(G) \in V(G)$ under a global vertex ordering
`vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)`. -/
def minVertex (G : ExposedFace P) (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) : P.Vertex :=
  (Finset.exists_min_image G.vertices vOrd G.vertices_nonempty).choose

theorem minVertex_mem_vertices (G : ExposedFace P)
    (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    G.minVertex vOrd ∈ G.vertices :=
  (Finset.exists_min_image G.vertices vOrd G.vertices_nonempty).choose_spec.1

theorem minVertex_mem_carrier (G : ExposedFace P)
    (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    (G.minVertex vOrd).1 ∈ G.carrier :=
  (G.mem_vertices_iff _).mp (G.minVertex_mem_vertices vOrd)

theorem vOrd_minVertex_le (G : ExposedFace P)
    (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) {v : P.Vertex} (hv : v.1 ∈ G.carrier) :
    vOrd (G.minVertex vOrd) ≤ vOrd v :=
  (Finset.exists_min_image G.vertices vOrd G.vertices_nonempty).choose_spec.2
    v ((G.mem_vertices_iff v).mpr hv)

theorem vOrd_minVertex_lt_of_ne (G : ExposedFace P)
    (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) {v : P.Vertex} (hv : v.1 ∈ G.carrier)
    (hne : v ≠ G.minVertex vOrd) :
    vOrd (G.minVertex vOrd) < vOrd v :=
  lt_of_le_of_ne (G.vOrd_minVertex_le vOrd hv) fun h ↦ hne (vOrd.injective h.symm)

/-- Every exposed face equals `P.carrier ∩ affineSpan ℝ G.carrier`. -/
theorem inter_affineSpan_eq_self (G : ExposedFace P) :
    P.carrier ∩ (affineSpan ℝ G.carrier : Set (Euc d)) = G.carrier := by
  apply Subset.antisymm
  · obtain ⟨y₀, hy₀⟩ := G.nonempty
    obtain ⟨ℓ, hℓ⟩ := G.isExposed G.nonempty
    have hy₀_mem : y₀ ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hy₀
    have hon : Set.EqOn ℓ.toLinearMap.toAffineMap
        (AffineMap.const ℝ (Euc d) (ℓ y₀)) G.carrier := fun y hy ↦ by
      have hy_mem : y ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hy
      exact le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
    rintro x ⟨hxP, hx_aff⟩
    have hx_eq : ℓ x = ℓ y₀ := AffineMap.eqOn_affineSpan hon hx_aff
    rw [hℓ]
    exact ⟨hxP, fun z hz ↦ (hy₀_mem.2 z hz).trans_eq hx_eq.symm⟩
  · exact fun x hx ↦ ⟨G.subset_carrier hx, subset_affineSpan ℝ G.carrier hx⟩

end API

/-- Every facet `F : P.Facet` canonically defines a `(d - 1)`-dimensional `ExposedFace P`. -/
def ofFacet {d : ℕ} (P : ConvexPolytope d) (F : P.Facet) : ExposedFace P where
  carrier := F.carrier
  nonempty := F.nonempty
  isExposed := F.isExposed

@[simp]
theorem ofFacet_carrier {d : ℕ} (P : ConvexPolytope d) (F : P.Facet) :
    (ofFacet P F).carrier = F.carrier := rfl

theorem ofFacet_dim {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (F : P.Facet) :
    (ofFacet P F).dim = d - 1 := by
  unfold dim ofFacet
  dsimp only
  have := F.finrank_add_one
  omega

end ExposedFace

section PullingRecursion

variable {d : ℕ} (P : ConvexPolytope d)

/-- Recursive Lee / De Loera–Rambau–Santos pulling simplices of dimension `k` on an exposed face
`G : ExposedFace P`:
- at `k = 0`: `{fun _ ↦ G.minVertex vOrd}`;
- at `k + 1`: cones `v₀ := G.minVertex vOrd` over `pullSimplices k H` across all exposed
  `k`-subfaces `H` of `G` with `v₀.1 ∉ H.carrier`. -/
def pullSimplices (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    (k : ℕ) → ExposedFace P → Finset (Fin (k + 1) → P.Vertex)
  | 0, G => {fun _ : Fin 1 ↦ G.minVertex vOrd}
  | k + 1, G =>
    let v₀ := G.minVertex vOrd
    let subs : Finset (ExposedFace P) :=
      Finset.univ.filter fun H : ExposedFace P ↦
        H.carrier ⊆ G.carrier ∧ H.dim = k ∧ v₀.1 ∉ H.carrier
    subs.biUnion fun H ↦ (pullSimplices vOrd k H).image (Fin.cons v₀)

/-! ### 2. Ray-Shooting & Subfacet Decomposition Inside Any $k$-Dimensional Exposed Face -/

/-- Prepending a point `p₀ ∉ affineSpan ℝ (Set.range q)` to an affinely independent tuple
`q : Fin m → E` preserves `AffineIndependent ℝ`. -/
private theorem affineIndependent_fin_cons {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} {p₀ : E} {q : Fin m → E}
    (hq : AffineIndependent ℝ q) (hp₀ : p₀ ∉ affineSpan ℝ (Set.range q)) :
    AffineIndependent ℝ (Fin.cons p₀ q) := by
  let f : Fin (m + 1) → E := Fin.cons p₀ q
  have hsub : AffineIndepOn ℝ f (Set.range (Fin.succ : Fin m → Fin (m + 1))) := by
    let e : Fin m ≃ ↥(Set.range (Fin.succ : Fin m → Fin (m + 1))) :=
      Equiv.ofInjective Fin.succ (Fin.succ_injective m)
    have hcomp : (fun x : ↥(Set.range Fin.succ) ↦ f x.1) = q ∘ e.symm := by
      ext x
      have hx : Fin.succ (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
      dsimp only [Function.comp_apply, f]
      rw [← hx, Fin.cons_succ]
    change AffineIndependent ℝ (fun x : ↥(Set.range Fin.succ) ↦ f x.1)
    rw [hcomp]
    exact hq.comp_embedding e.symm.toEmbedding
  have himg : f '' Set.range (Fin.succ : Fin m → Fin (m + 1)) = Set.range q := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.succ i, ⟨i, rfl⟩, rfl⟩
  have hins : AffineIndepOn ℝ f (insert (0 : Fin (m + 1)) (Set.range Fin.succ)) := by
    refine hsub.insert ?_
    rw [himg]
    exact hp₀
  have huniv : insert (0 : Fin (m + 1)) (Set.range Fin.succ) = Set.univ := by
    ext j
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
    exact Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j
  rwa [huniv, affineIndepOn_univ_iff] at hins

/-- Viewing any nonempty exposed face `G : ExposedFace P` of dimension `k ≥ 1` inside an isometric
coordinate chart `Euc k ≃ᵃⁱ[ℝ] affineSpan ℝ G.carrier` yields a genuine `ConvexPolytope k`, giving
ray-shooting onto `(k - 1)`-dimensional exposed subfaces `H ⊆ G` avoiding `v₀`. -/
private theorem exists_ray_subfacet_of_ne {k : ℕ} (hk : 1 ≤ k) (G : ExposedFace P)
    (hdim : G.dim = k) {v₀ : P.Vertex} (hv₀ : v₀.1 ∈ G.carrier)
    {x : Euc d} (hx : x ∈ G.carrier) (hne : x ≠ v₀.1) :
    ∃ (H : ExposedFace P) (y : Euc d) (s : ℝ),
      H.carrier ⊆ G.carrier ∧ H.dim = k - 1 ∧ v₀.1 ∉ H.carrier ∧
      y ∈ H.carrier ∧ 0 < s ∧ s ≤ 1 ∧
      x = (1 - s) • v₀.1 + s • y := by
  classical
  -- Step 1: Identify `A := affineSpan ℝ G.carrier` (`finrank A.direction = k`) with `Euc k`.
  set A : AffineSubspace ℝ (Euc d) := affineSpan ℝ G.carrier
  have hp₀_A : v₀.1 ∈ A := subset_affineSpan ℝ G.carrier hv₀
  let p₀ : A := ⟨v₀.1, hp₀_A⟩
  have hfinrank_A : Module.finrank ℝ A.direction = k := by
    rw [direction_affineSpan]
    exact hdim
  let b_onb := stdOrthonormalBasis ℝ A.direction
  let e_lin : A.direction ≃ₗᵢ[ℝ] Euc k :=
    b_onb.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfinrank_A))
  let toEuc : Euc d → Euc k := fun z ↦
    if hz : z -ᵥ (p₀ : Euc d) ∈ A.direction then e_lin ⟨z -ᵥ (p₀ : Euc d), hz⟩ else 0
  let fromEuc : Euc k → Euc d := fun u ↦ (e_lin.symm u : Euc d) + v₀.1
  have hto_from : ∀ u : Euc k, toEuc (fromEuc u) = u := by
    intro u
    have hmem : fromEuc u -ᵥ (p₀ : Euc d) ∈ A.direction := by
      change ((e_lin.symm u : Euc d) + v₀.1) - v₀.1 ∈ A.direction
      rw [add_sub_cancel_right]
      exact (e_lin.symm u).2
    dsimp only [toEuc]
    rw [dite_eq_left hmem]
    have hsub : (⟨fromEuc u -ᵥ (p₀ : Euc d), hmem⟩ : A.direction) = e_lin.symm u := by
      apply Subtype.ext
      change ((e_lin.symm u : Euc d) + v₀.1) - v₀.1 = (e_lin.symm u : Euc d)
      exact add_sub_cancel_right _ _
    rw [hsub, e_lin.apply_symm_apply]
  have hfrom_to : ∀ z ∈ (A : Set (Euc d)), fromEuc (toEuc z) = z := by
    intro z hz
    have hmem : z -ᵥ (p₀ : Euc d) ∈ A.direction := AffineSubspace.vsub_mem_direction hz hp₀_A
    dsimp only [fromEuc, toEuc]
    rw [dite_eq_left hmem, e_lin.symm_apply_apply]
    exact sub_add_cancel z v₀.1
  -- Express `fromEuc` as a continuous affine map `Euc k →ᴬ[ℝ] Euc d`:
  let φ_clm : Euc k →L[ℝ] Euc d :=
    A.direction.subtypeL.comp e_lin.symm.toLinearIsometry.toContinuousLinearMap
  let φ_cam : Euc k →ᴬ[ℝ] Euc d :=
    φ_clm.toContinuousAffineMap + ContinuousAffineMap.const ℝ (Euc k) v₀.1
  have hφ_apply : ∀ u : Euc k, φ_cam u = fromEuc u := fun _ ↦ rfl
  -- Step 2: Construct `Q : ConvexPolytope k` with `Q.carrier = fromEuc ⁻¹' G.carrier`.
  let pts_k : Finset (Euc k) := G.vertices.image (fun v ↦ toEuc v.1)
  have hQ_eq : convexHull ℝ (pts_k : Set (Euc k)) = fromEuc ⁻¹' G.carrier := by
    apply Subset.antisymm
    · refine convexHull_min ?_ (G.convex.affine_preimage φ_cam.toAffineMap)
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      show fromEuc (toEuc v.1) ∈ G.carrier
      have hvG : v.1 ∈ G.carrier := (G.mem_vertices_iff v).mp hv
      rwa [hfrom_to v.1 (subset_affineSpan ℝ G.carrier hvG)]
    · intro u hu
      have huG : fromEuc u ∈ G.carrier := hu
      rw [G.carrier_eq_convexHull_vertices, convexHull_eq] at huG
      obtain ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩ := huG
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcomb
      -- Apply the affine map `u' ↦ e_lin (u' - v₀)` on `A` by comparing with `fromEuc`:
      have hu_comb : u = ∑ i ∈ t, w i • toEuc (z i) := by
        apply (show Function.Injective fromEuc from Function.LeftInverse.injective hto_from)
        have hrhs : fromEuc (∑ i ∈ t, w i • toEuc (z i)) = ∑ i ∈ t, w i • z i := by
          change (e_lin.symm (∑ i ∈ t, w i • toEuc (z i)) : Euc d) + v₀.1 = _
          rw [map_sum, Submodule.coe_sum]
          have h1 : v₀.1 = ∑ i ∈ t, w i • v₀.1 := by rw [← Finset.sum_smul, hw1, one_smul]
          conv_lhs => rw [h1]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [map_smul, Submodule.coe_smul_of_tower, ← smul_add]
          congr 1
          obtain ⟨vi, hvi, hvi_eq⟩ := hz i hi
          rw [← hvi_eq]
          have hviG : vi.1 ∈ G.carrier := (G.mem_vertices_iff vi).mp hvi
          exact hfrom_to vi.1 (subset_affineSpan ℝ G.carrier hviG)
        rw [hrhs, hcomb]
      rw [hu_comb, ← Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact convex_convexHull ℝ (pts_k : Set (Euc k))
        |>.centerMass_mem hw0 (by linarith) fun i hi ↦ subset_convexHull ℝ _ (by
          obtain ⟨vi, hvi, hvi_eq⟩ := hz i hi
          rw [← hvi_eq]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvi))
  -- Show `affineSpan ℝ (convexHull ℝ pts_k) = ⊤`, so `interior (convexHull ℝ pts_k)` is nonempty:
  have hspan_k_top : affineSpan ℝ (pts_k : Set (Euc k)) = ⊤ := by
    have h0_mem : (0 : Euc k) ∈ (pts_k : Set (Euc k)) := by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v₀, (G.mem_vertices_iff v₀).mpr hv₀, ?_⟩)
      dsimp only [toEuc]
      simp [p₀]
    have hdir_top : (affineSpan ℝ (pts_k : Set (Euc k))).direction = ⊤ := by
      rw [eq_top_iff]
      intro u _
      -- `e_lin.symm u ∈ A.direction = vectorSpan ℝ (verts_G)`:
      have hu_dir : (e_lin.symm u : Euc d) ∈
          vectorSpan ℝ ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex)) := by
        have h1 : A.direction =
            vectorSpan ℝ ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex)) := by
          rw [direction_affineSpan, G.carrier_eq_convexHull_vertices, ← direction_affineSpan,
            affineSpan_convexHull, direction_affineSpan]
        rw [← h1]
        exact (e_lin.symm u).2
      have hv₀_img : v₀.1 ∈ (Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex) :=
        ⟨v₀, (G.mem_vertices_iff v₀).mpr hv₀, rfl⟩
      rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀_img] at hu_dir
      -- Map through `e_lin`:
      let ψ : A.direction →ₗ[ℝ] Euc k := e_lin.toLinearEquiv.toLinearMap
      have hsub_span : Submodule.span ℝ
          ((· -ᵥ v₀.1) '' ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex))) ≤
          Submodule.map A.direction.subtype (Submodule.comap ψ
            (affineSpan ℝ (pts_k : Set (Euc k))).direction) := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwG : w.1 ∈ G.carrier := (G.mem_vertices_iff w).mp hw
        have hw_dir : w.1 -ᵥ v₀.1 ∈ A.direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ G.carrier hwG) hp₀_A
        refine ⟨⟨w.1 -ᵥ v₀.1, hw_dir⟩, ?_, rfl⟩
        show e_lin ⟨w.1 -ᵥ v₀.1, hw_dir⟩ ∈ (affineSpan ℝ (pts_k : Set (Euc k))).direction
        have hto_w : toEuc w.1 = e_lin ⟨w.1 -ᵥ v₀.1, hw_dir⟩ := by
          dsimp only [toEuc]; rw [dite_eq_left hw_dir]
        have hw_pts : toEuc w.1 ∈ (pts_k : Set (Euc k)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)
        have hvsub := AffineSubspace.vsub_mem_direction
          (s := affineSpan ℝ (pts_k : Set (Euc k)))
          (subset_affineSpan ℝ _ hw_pts) (subset_affineSpan ℝ _ h0_mem)
        simpa [hto_w] using hvsub
      obtain ⟨w_dir, hw_mem, hw_eq⟩ := hsub_span hu_dir
      have hw_u : ψ w_dir = u := by
        have hval : w_dir = e_lin.symm u := Subtype.ext hw_eq
        rw [hval]
        exact e_lin.apply_symm_apply u
      rwa [← hw_u]
    have htop_dir : (⊤ : AffineSubspace ℝ (Euc k)).direction = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have hv := AffineSubspace.vsub_mem_direction (s := (⊤ : AffineSubspace ℝ (Euc k)))
        (AffineSubspace.mem_top ℝ (Euc k) u) (AffineSubspace.mem_top ℝ (Euc k) 0)
      rwa [vsub_eq_sub, sub_zero] at hv
    exact AffineSubspace.ext_of_direction_eq (hdir_top.trans htop_dir.symm)
      ⟨0, subset_affineSpan ℝ _ h0_mem, AffineSubspace.mem_top _ _ _⟩
  have hint_Q : (interior (convexHull ℝ (pts_k : Set (Euc k)))).Nonempty := by
    obtain ⟨s_aff, hs_sub, hs_tot, hs_ind⟩ := exists_affineIndependent ℝ (Euc k)
      (pts_k : Set (Euc k))
    have hs_tot' : affineSpan ℝ (Set.range (Subtype.val : ↥s_aff → Euc k)) = ⊤ := by
      rw [Subtype.range_val, hs_tot, hspan_k_top]
    let b_aff : AffineBasis ↥s_aff ℝ (Euc k) := ⟨Subtype.val, hs_ind, hs_tot'⟩
    have : Fintype ↥s_aff := Set.Finite.fintype (pts_k.finite_toSet.subset hs_sub)
    have : Nonempty ↥s_aff := b_aff.nonempty
    refine ⟨Finset.univ.centroid ℝ b_aff, ?_⟩
    exact interior_mono (convexHull_mono (by rintro _ ⟨z, rfl⟩; exact hs_sub z.2))
      b_aff.centroid_mem_interior_convexHull
  let Q : ConvexPolytope k :=
    { pts := pts_k
      carrier := convexHull ℝ (pts_k : Set (Euc k))
      carrier_eq_convexHull := rfl
      interior_nonempty := hint_Q }
  have hQ_car : Q.carrier = fromEuc ⁻¹' G.carrier := hQ_eq
  -- Step 3: Ray-shoot in `Q` from `0 = toEuc v₀.1` through `u_x := toEuc x ≠ 0`.
  let u_x : Euc k := toEuc x
  have h0_Q : (0 : Euc k) ∈ Q.carrier := by
    rw [hQ_car]; show fromEuc 0 ∈ G.carrier; simpa [fromEuc] using hv₀
  have hux_Q : u_x ∈ Q.carrier := by
    rw [hQ_car]; show fromEuc (toEuc x) ∈ G.carrier
    rwa [hfrom_to x (subset_affineSpan ℝ G.carrier hx)]
  have hux_ne0 : u_x ≠ 0 := by
    intro h0
    apply hne
    rw [← hfrom_to x (subset_affineSpan ℝ G.carrier hx)]
    change fromEuc u_x = v₀.1
    rw [h0]
    simp [fromEuc]
  obtain ⟨c_Q, hc_Q⟩ := Q.interior_nonempty
  -- Half-space characterization `Q.carrier = {u | ∀ F ∈ Q.facets, ⟪n_F, u - c_Q⟫ ≤ δ_F}`:
  let n_of (F : Q.Facet) : Euc k := (F.exists_unit_normal hc_Q).choose
  let δ_of (F : Q.Facet) : ℝ := (F.exists_unit_normal hc_Q).choose_spec.choose
  have hnδ_spec (F : Q.Facet) :
      ‖n_of F‖ = 1 ∧ 0 < δ_of F ∧
        (∀ u ∈ F.carrier, ⟪n_of F, u - c_Q⟫ = δ_of F) ∧
        (∀ u ∈ Q.carrier, ⟪n_of F, u - c_Q⟫ ≤ δ_of F) :=
    (F.exists_unit_normal hc_Q).choose_spec.choose_spec
  have hQ_half : ∀ u : Euc k, u ∈ Q.carrier ↔ ∀ F : Q.Facet, ⟪n_of F, u - c_Q⟫ ≤ δ_of F := by
    intro u
    refine ⟨fun hu F ↦ (hnδ_spec F).2.2.2 u hu, fun hall ↦ ?_⟩
    by_contra hu_not
    -- Shoot segment from `c_Q ∈ interior Q.carrier` to `u ∉ Q.carrier`:
    let T_seg : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | (1 - r) • c_Q + r • u ∈ Q.carrier}
    have hT_closed : IsClosed T_seg := by
      have hcont : Continuous (fun r : ℝ ↦ (1 - r) • c_Q + r • u) := by fun_prop
      exact isClosed_Icc.inter (Q.isClosed.preimage hcont)
    have hT_comp : IsCompact T_seg := isCompact_Icc.of_isClosed_subset hT_closed fun _ hr ↦ hr.1
    have h0_T : (0 : ℝ) ∈ T_seg := ⟨⟨le_rfl, zero_le_one⟩, by simpa using interior_subset hc_Q⟩
    set r_star := sSup T_seg
    have hr_mem : r_star ∈ T_seg := hT_comp.sSup_mem ⟨0, h0_T⟩
    have hr_lt1 : r_star < 1 := lt_of_le_of_ne hr_mem.1.2 fun hr1 ↦ hu_not (by
      have := hr_mem.2; rwa [hr1, sub_self, zero_smul, zero_add, one_smul] at this)
    -- `p_star := (1 - r_star) • c_Q + r_star • u` lies in `frontier Q.carrier`:
    let p_star : Euc k := (1 - r_star) • c_Q + r_star • u
    have hp_not_int : p_star ∉ interior Q.carrier := by
      intro hp_int
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      let η : ℝ := min (1 - r_star) (ε / (2 * (‖u - c_Q‖ + 1)))
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hr_lt1) (by positivity)
      have hη_le1 : η ≤ 1 - r_star := min_le_left _ _
      have hmem_η : r_star + η ∈ T_seg := by
        refine ⟨⟨by linarith [hr_mem.1.1], by linarith⟩, hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : ((1 - (r_star + η)) • c_Q + (r_star + η) • u) - p_star =
            η • (u - c_Q) := by dsimp only [p_star]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
        have hη_le : η ≤ ε / (2 * (‖u - c_Q‖ + 1)) := min_le_right _ _
        calc η * ‖u - c_Q‖
            ≤ (ε / (2 * (‖u - c_Q‖ + 1))) * (‖u - c_Q‖ + 1) :=
              mul_le_mul hη_le (by linarith) (norm_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < ‖u - c_Q‖ + 1).ne']
          _ < ε := half_lt_self hε
      have := le_csSup hT_comp.bddAbove hmem_η
      linarith
    have hp_fr : p_star ∈ frontier Q.carrier := by
      rw [frontier, Q.isClosed.closure_eq]
      exact ⟨hr_mem.2, hp_not_int⟩
    rw [Q.frontier_eq_biUnion_facets] at hp_fr
    obtain ⟨F, _, hpF⟩ := Set.mem_iUnion₂.mp hp_fr
    have heq_δ := (hnδ_spec F).2.2.1 p_star hpF
    have hp_sub : p_star - c_Q = r_star • (u - c_Q) := by dsimp only [p_star]; module
    rw [hp_sub, inner_smul_right] at heq_δ
    have hδ_pos := (hnδ_spec F).2.1
    have hr_pos : 0 < r_star := by
      by_contra hnp
      have hr0 : r_star = 0 := le_antisymm (not_lt.mp hnp) hr_mem.1.1
      rw [hr0, zero_mul] at heq_δ
      linarith
    have hu_le := hall F
    nlinarith
  -- Now let `R_ray := {t : ℝ | 1 ≤ t ∧ t • u_x ∈ Q.carrier}`:
  let R_ray : Set ℝ := {t : ℝ | 1 ≤ t ∧ t • u_x ∈ Q.carrier}
  have h1_ray : (1 : ℝ) ∈ R_ray := ⟨le_rfl, by simpa using hux_Q⟩
  obtain ⟨B_rad, hB_rad⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp Q.isBounded
  have hux_pos : 0 < ‖u_x‖ := norm_pos_iff.mpr hux_ne0
  have hR_sub : R_ray ⊆ Set.Icc 1 (max 1 (B_rad / ‖u_x‖)) := by
    rintro t ⟨ht1, htQ⟩
    refine ⟨ht1, le_trans ?_ (le_max_right 1 _)⟩
    have hnorm : ‖t • u_x‖ ≤ B_rad := by
      simpa using Metric.mem_closedBall.mp (hB_rad htQ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos ht1)] at hnorm
    exact (le_div_iff₀ hux_pos).mpr hnorm
  have hR_closed : IsClosed R_ray :=
    (isClosed_Ici (a := (1 : ℝ))).inter (Q.isClosed.preimage (by fun_prop))
  have hR_comp : IsCompact R_ray :=
    isCompact_Icc.of_isClosed_subset hR_closed hR_sub
  set t_max := sSup R_ray
  have ht_mem : t_max ∈ R_ray := hR_comp.sSup_mem ⟨1, h1_ray⟩
  let u_y : Euc k := t_max • u_x
  -- Pick small `ε > 0` preserving `< δ_of F` for all facets where `u_y` is strict:
  let S_strict : Finset Q.Facet :=
    Finset.univ.filter fun F : Q.Facet ↦ ⟪n_of F, u_y - c_Q⟫ < δ_of F
  let ε : ℝ :=
    if hS : S_strict.Nonempty then
      min 1 (S_strict.inf' hS fun F ↦ (δ_of F - ⟪n_of F, u_y - c_Q⟫) / (2 * (‖u_x‖ + 1)))
    else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hS
    · refine lt_min one_pos ((Finset.lt_inf'_iff hS).mpr fun F hF ↦ ?_)
      have hlt : ⟪n_of F, u_y - c_Q⟫ < δ_of F := (Finset.mem_filter.mp hF).2
      exact div_pos (sub_pos.mpr hlt) (by positivity)
    · exact one_pos
  have hnot_Q : (t_max + ε) • u_x ∉ Q.carrier := by
    intro hmem
    have hle := le_csSup hR_comp.bddAbove ⟨by linarith [ht_mem.1], hmem⟩
    linarith
  have hex_F : ∃ F : Q.Facet, δ_of F < ⟪n_of F, (t_max + ε) • u_x - c_Q⟫ := by
    by_contra hall_le
    push Not at hall_le
    exact hnot_Q ((hQ_half _).mpr hall_le)
  obtain ⟨F_hit, hF_gt⟩ := hex_F
  -- Show `F_hit ∉ S_strict`, hence `⟪n_of F_hit, u_y - c_Q⟫ = δ_of F_hit` and `u_y ∈ F_hit`:
  have hF_not_strict : F_hit ∉ S_strict := by
    intro hmem_S
    have hS_ne : S_strict.Nonempty := ⟨F_hit, hmem_S⟩
    have hε_le : ε ≤ (δ_of F_hit - ⟪n_of F_hit, u_y - c_Q⟫) / (2 * (‖u_x‖ + 1)) := by
      dsimp only [ε]
      rw [dite_eq_left hS_ne]
      exact (min_le_right _ _).trans (Finset.inf'_le _ hmem_S)
    have hlt_S : ⟪n_of F_hit, u_y - c_Q⟫ < δ_of F_hit := (Finset.mem_filter.mp hmem_S).2
    have hstep_in : ⟪n_of F_hit, (t_max + ε) • u_x - c_Q⟫ =
        ⟪n_of F_hit, u_y - c_Q⟫ + ε * ⟪n_of F_hit, u_x⟫ := by
      have : (t_max + ε) • u_x - c_Q = (u_y - c_Q) + ε • u_x := by dsimp only [u_y]; module
      rw [this, inner_add_right, inner_smul_right]
    have hcs_n : ⟪n_of F_hit, u_x⟫ ≤ ‖u_x‖ := by
      calc ⟪n_of F_hit, u_x⟫ ≤ ‖n_of F_hit‖ * ‖u_x‖ := real_inner_le_norm _ _
        _ = ‖u_x‖ := by rw [(hnδ_spec F_hit).1, one_mul]
    have hbound : ε * ⟪n_of F_hit, u_x⟫ ≤ (δ_of F_hit - ⟪n_of F_hit, u_y - c_Q⟫) / 2 := by
      calc ε * ⟪n_of F_hit, u_x⟫
          ≤ ε * (‖u_x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ ≤ ((δ_of F_hit - ⟪n_of F_hit, u_y - c_Q⟫) / (2 * (‖u_x‖ + 1))) * (‖u_x‖ + 1) :=
            mul_le_mul_of_nonneg_right hε_le (by positivity)
        _ = (δ_of F_hit - ⟪n_of F_hit, u_y - c_Q⟫) / 2 := by
            field_simp [(by positivity : (0 : ℝ) < ‖u_x‖ + 1).ne']
    linarith
  have huy_eq_δ : ⟪n_of F_hit, u_y - c_Q⟫ = δ_of F_hit := by
    have hle := (hnδ_spec F_hit).2.2.2 u_y ht_mem.2
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    exact hF_not_strict (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  -- Moreover `F_hit.carrier = {u ∈ Q.carrier | ⟪n_of F_hit, u - c_Q⟫ = δ_of F_hit}`:
  have hF_hit_char : F_hit.carrier =
      {u ∈ Q.carrier | ⟪n_of F_hit, u - c_Q⟫ = δ_of F_hit} := by
    let H_set : Set (Euc k) := {u ∈ Q.carrier | ⟪n_of F_hit, u - c_Q⟫ = δ_of F_hit}
    have hsub1 : F_hit.carrier ⊆ H_set :=
      fun u hu ↦ ⟨F_hit.subset_carrier hu, (hnδ_spec F_hit).2.2.1 u hu⟩
    -- Notice `H_set ⊆ Q.carrier ∩ affineSpan ℝ H_set` and `H_set` lies in the hyperplane
    -- `{u | ⟪n_of F_hit, u - c_Q⟫ = δ_of F_hit}`, which has dimension `k - 1 = dim F_hit`!
    have haff_eq : affineSpan ℝ F_hit.carrier = affineSpan ℝ H_set := by
      refine AffineSubspace.ext_of_direction_eq ?_
        ⟨F_hit.nonempty.some, subset_affineSpan ℝ _ F_hit.nonempty.some_mem,
          subset_affineSpan ℝ _ (hsub1 F_hit.nonempty.some_mem)⟩
      apply Submodule.eq_of_le_of_finrank_eq
        (by rw [direction_affineSpan, direction_affineSpan]; exact vectorSpan_mono ℝ hsub1)
      have hdim_F : Module.finrank ℝ (affineSpan ℝ F_hit.carrier).direction = k - 1 := by
        rw [direction_affineSpan]
        have := F_hit.finrank_add_one
        omega
      have hker : (affineSpan ℝ H_set).direction ≤
          LinearMap.ker (innerSL ℝ (n_of F_hit)).toLinearMap := by
        rw [direction_affineSpan,
          vectorSpan_eq_span_vsub_set_right ℝ (hsub1 F_hit.nonempty.some_mem),
          Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        show ⟪n_of F_hit, w - F_hit.nonempty.some⟫ = 0
        have hw1 := hw.2
        have hw0 := (hsub1 F_hit.nonempty.some_mem).2
        have : w - F_hit.nonempty.some = (w - c_Q) - (F_hit.nonempty.some - c_Q) := by abel
        rw [this, inner_sub_right, hw1, hw0, sub_self]
      have hn_ne : n_of F_hit ≠ 0 := by
        intro h0; have := (hnδ_spec F_hit).1; rw [h0, norm_zero] at this; norm_num at this
      have hsurj : Function.Surjective (innerSL ℝ (n_of F_hit)).toLinearMap := fun r ↦
        ⟨r • n_of F_hit, by
          show ⟪n_of F_hit, r • n_of F_hit⟫ = r
          rw [inner_smul_right, real_inner_self_eq_norm_sq, (hnδ_spec F_hit).1]; ring⟩
      have hdim_ker : Module.finrank ℝ (LinearMap.ker (innerSL ℝ (n_of F_hit)).toLinearMap) =
          k - 1 := by
        have hrk := (innerSL ℝ (n_of F_hit)).toLinearMap.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          finrank_euclideanSpace_fin] at hrk
        omega
      have hle_dir : (affineSpan ℝ F_hit.carrier).direction ≤ (affineSpan ℝ H_set).direction := by
        rw [direction_affineSpan, direction_affineSpan]
        exact vectorSpan_mono ℝ hsub1
      apply le_antisymm
      · exact Submodule.finrank_mono hle_dir
      · exact (Submodule.finrank_mono hker).trans_eq (hdim_ker.trans hdim_F.symm)
    apply Subset.antisymm hsub1
    intro u hu
    have hu_inter : u ∈ Q.carrier ∩ (affineSpan ℝ F_hit.carrier : Set (Euc k)) := by
      rw [haff_eq]
      exact ⟨hu.1, subset_affineSpan ℝ H_set hu⟩
    have hF_inter : Q.carrier ∩ (affineSpan ℝ F_hit.carrier : Set (Euc k)) = F_hit.carrier :=
      (ExposedFace.ofFacet Q F_hit).inter_affineSpan_eq_self
    rwa [hF_inter] at hu_inter
  have huy_F : u_y ∈ F_hit.carrier := by
    rw [hF_hit_char]
    exact ⟨ht_mem.2, huy_eq_δ⟩
  -- Also `0 ∉ F_hit.carrier` because `⟪n_of F_hit, u_x⟫ > 0`:
  have hux_pos_in : 0 < ⟪n_of F_hit, u_x⟫ := by
    have hstep : ⟪n_of F_hit, (t_max + ε) • u_x - c_Q⟫ =
        δ_of F_hit + ε * ⟪n_of F_hit, u_x⟫ := by
      have : (t_max + ε) • u_x - c_Q = (u_y - c_Q) + ε • u_x := by dsimp only [u_y]; module
      rw [this, inner_add_right, inner_smul_right, huy_eq_δ]
    nlinarith
  have h0_not_F : (0 : Euc k) ∉ F_hit.carrier := by
    rw [hF_hit_char]
    rintro ⟨_, h0_eq⟩
    have huy_sub : u_y - c_Q = t_max • u_x + (0 - c_Q) := by dsimp only [u_y]; abel
    rw [huy_sub, inner_add_right, inner_smul_right, h0_eq] at huy_eq_δ
    have ht_pos : 0 < t_max := lt_of_lt_of_le one_pos ht_mem.1
    nlinarith
  -- Step 4: Push `F_hit.carrier` forward to `H_set := fromEuc '' F_hit.carrier ⊆ G.carrier`!
  let H_car : Set (Euc d) := fromEuc '' F_hit.carrier
  have hH_sub_G : H_car ⊆ G.carrier := by
    rintro _ ⟨u, hu, rfl⟩
    have huQ : u ∈ Q.carrier := F_hit.subset_carrier hu
    rwa [hQ_car] at huQ
  -- Express `H_car` as `{z ∈ G.carrier | L_d z = M}` to prove `IsExposed ℝ G.carrier H_car`:
  let w_d : Euc d := (e_lin.symm (n_of F_hit) : Euc d)
  let L_d : Euc d →L[ℝ] ℝ := innerSL ℝ w_d
  have hLd_from : ∀ u : Euc k, L_d (fromEuc u) = ⟪n_of F_hit, u⟫ + L_d v₀.1 := by
    intro u
    show ⟪w_d, (e_lin.symm u : Euc d) + v₀.1⟫ = ⟪n_of F_hit, u⟫ + ⟪w_d, v₀.1⟫
    rw [inner_add_right]
    congr 1
    have h1 : ⟪(e_lin.symm (n_of F_hit) : A.direction), e_lin.symm u⟫ = ⟪n_of F_hit, u⟫ :=
      e_lin.symm.inner_map_map (n_of F_hit) u
    exact h1
  let M_val : ℝ := δ_of F_hit + ⟪n_of F_hit, c_Q⟫ + L_d v₀.1
  have hH_exp_G : IsExposed ℝ G.carrier H_car := by
    intro _
    refine ⟨L_d, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨u, huF, rfl⟩
      refine ⟨hH_sub_G ⟨u, huF, rfl⟩, fun z hzG ↦ ?_⟩
      have hz_from : z = fromEuc (toEuc z) :=
        (hfrom_to z (subset_affineSpan ℝ G.carrier hzG)).symm
      have hto_Q : toEuc z ∈ Q.carrier := by
        rw [hQ_car]; show fromEuc (toEuc z) ∈ G.carrier; rwa [← hz_from]
      have hle_Q := (hnδ_spec F_hit).2.2.2 (toEuc z) hto_Q
      have heq_F := (hnδ_spec F_hit).2.2.1 u huF
      rw [inner_sub_right] at hle_Q heq_F
      rw [hz_from, hLd_from, hLd_from]
      linarith
    · rintro z ⟨hzG, hz_max⟩
      have hz_from : z = fromEuc (toEuc z) :=
        (hfrom_to z (subset_affineSpan ℝ G.carrier hzG)).symm
      have hto_Q : toEuc z ∈ Q.carrier := by
        rw [hQ_car]; show fromEuc (toEuc z) ∈ G.carrier; rwa [← hz_from]
      have hge_uy := hz_max (fromEuc u_y) (hH_sub_G ⟨u_y, huy_F, rfl⟩)
      have hle_Q := (hnδ_spec F_hit).2.2.2 (toEuc z) hto_Q
      have heq_uy := (hnδ_spec F_hit).2.2.1 u_y huy_F
      rw [inner_sub_right] at hle_Q heq_uy
      rw [hz_from, hLd_from, hLd_from] at hge_uy
      have hto_F : toEuc z ∈ F_hit.carrier := by
        rw [hF_hit_char]
        exact ⟨hto_Q, by rw [inner_sub_right]; linarith⟩
      exact ⟨toEuc z, hto_F, hz_from.symm⟩
  have hG_poly : TauCeti.IsConvexPolyhedron G.carrier := by
    rw [G.carrier_eq_convexHull_vertices]
    have himg_fin : ((Subtype.val : P.Vertex → Euc d) '' (G.vertices : Set P.Vertex)) =
        ((G.vertices.image Subtype.val : Finset (Euc d)) : Set (Euc d)) := by
      simp
    rw [himg_fin]
    exact isConvexPolyhedron_convexHull_finset _
  have hH_exp_P : IsExposed ℝ P.carrier H_car :=
    G.isExposed.trans_of_isConvexPolyhedron hH_exp_G P.isConvexPolyhedron
  let H_face : ExposedFace P := ⟨H_car, ⟨fromEuc u_y, u_y, huy_F, rfl⟩, hH_exp_P⟩
  -- Compute `H_face.dim = k - 1`:
  have hH_dim : H_face.dim = k - 1 := by
    unfold ExposedFace.dim
    -- `vectorSpan ℝ H_car` is the isometric image of `vectorSpan ℝ F_hit.carrier` under
    -- `A.direction.subtype ∘ e_lin.symm`:
    let ι_lin : Euc k →ₗᵢ[ℝ] Euc d :=
      A.direction.subtypeₗᵢ.comp e_lin.symm.toLinearIsometry
    have himg_vs : vectorSpan ℝ H_car = Submodule.map ι_lin.toLinearMap
        (vectorSpan ℝ F_hit.carrier) := by
      obtain ⟨u₀, hu₀⟩ := F_hit.nonempty
      have hv₀_H : fromEuc u₀ ∈ H_car := ⟨u₀, hu₀, rfl⟩
      rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀_H,
        vectorSpan_eq_span_vsub_set_right ℝ hu₀, Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u -ᵥ u₀, ⟨u, hu, rfl⟩, ?_⟩
        show (e_lin.symm (u - u₀) : Euc d) = ((e_lin.symm u : Euc d) + v₀.1) -
          ((e_lin.symm u₀ : Euc d) + v₀.1)
        rw [map_sub, Submodule.coe_sub]
        abel
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨fromEuc u, ⟨u, hu, rfl⟩, ?_⟩
        show ((e_lin.symm u : Euc d) + v₀.1) - ((e_lin.symm u₀ : Euc d) + v₀.1) =
          (e_lin.symm (u - u₀) : Euc d)
        rw [map_sub, Submodule.coe_sub]
        abel
    rw [himg_vs, ← (Submodule.equivMapOfInjective ι_lin.toLinearMap ι_lin.injective
      (vectorSpan ℝ F_hit.carrier)).finrank_eq]
    have := F_hit.finrank_add_one
    omega
  have hv₀_not_H : v₀.1 ∉ H_face.carrier := by
    rintro ⟨u, huF, hu_eq⟩
    have hu0 : u = 0 := by
      apply (show Function.Injective fromEuc from Function.LeftInverse.injective hto_from)
      have h0_from : fromEuc 0 = v₀.1 := by
        change (e_lin.symm 0 : Euc d) + v₀.1 = v₀.1
        simp
      exact hu_eq.trans h0_from.symm
    exact h0_not_F (hu0 ▸ huF)
  -- Finally `x = (1 - s) • v₀.1 + s • fromEuc u_y` with `s = t_max⁻¹ ∈ (0, 1]`:
  let s : ℝ := t_max⁻¹
  have ht_pos : 0 < t_max := lt_of_lt_of_le one_pos ht_mem.1
  have hs_pos : 0 < s := inv_pos.mpr ht_pos
  have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ ht_mem.1
  refine ⟨H_face, fromEuc u_y, s, hH_sub_G, hH_dim, hv₀_not_H, ⟨u_y, huy_F, rfl⟩,
    hs_pos, hs_le1, ?_⟩
  have hx_from : x = fromEuc u_x :=
    (hfrom_to x (subset_affineSpan ℝ G.carrier hx)).symm
  have hs_uy : s • u_y = u_x := by
    dsimp only [s, u_y]
    rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  rw [hx_from]
  dsimp only [fromEuc]
  have hlin_s : (e_lin.symm u_x : Euc d) = s • (e_lin.symm u_y : Euc d) := by
    rw [← hs_uy, map_smul, Submodule.coe_smul_of_tower]
  rw [hlin_s]
  module

/-! ### 3. Structural & Consistency Theorems for `pullSimplices` -/

/-- Every simplex `σ ∈ pullSimplices P vOrd k G` (`G.dim = k`) has vertices in `G.carrier`,
is strictly increasing with respect to `vOrd`, and is affinely independent in `Euc d`. -/
theorem pullSimplices_basic_props (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    ∀ (k : ℕ) (G : ExposedFace P), G.dim = k →
      ∀ σ ∈ pullSimplices P vOrd k G,
        (∀ i : Fin (k + 1), (σ i).1 ∈ G.carrier) ∧
        StrictMono (vOrd ∘ σ) ∧
        AffineIndependent ℝ (fun i : Fin (k + 1) ↦ (σ i).1) := by
  intro k
  induction k with
  | zero =>
    intro G _ σ hσ
    rw [pullSimplices, Finset.mem_singleton] at hσ
    subst hσ
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ ↦ G.minVertex_mem_carrier vOrd, fun i j hij ↦ by omega, ?_⟩
    exact affineIndependent_of_subsingleton ℝ _
  | succ k ih =>
    intro G hdim σ hσ
    rw [pullSimplices, Finset.mem_biUnion] at hσ
    obtain ⟨H, hH_mem, hσ_img⟩ := hσ
    obtain ⟨hH_sub, hH_dim, hv₀_not_H⟩ := (Finset.mem_filter.mp hH_mem).2
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ_img
    obtain ⟨hτ_mem, hτ_mono, hτ_ind⟩ := ih H hH_dim τ hτ
    set v₀ := G.minVertex vOrd
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases (G.minVertex_mem_carrier vOrd) (fun j ↦ hH_sub (hτ_mem j)) i
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (lt_irrefl _)
        · dsimp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
          have hne : τ j' ≠ v₀ := fun h ↦ hv₀_not_H (h ▸ hτ_mem j')
          exact G.vOrd_minVertex_lt_of_ne vOrd (hH_sub (hτ_mem j')) hne
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (Fin.not_lt_zero _)
        · dsimp only [Function.comp_apply, Fin.cons_succ]
          exact hτ_mono (Fin.succ_lt_succ_iff.mp hij)
    · -- `v₀.1 ∉ affineSpan ℝ (range τ)` because `range τ ⊆ H.carrier` and
      -- `P.carrier ∩ affineSpan H = H`:
      have hv₀_not_aff : v₀.1 ∉ affineSpan ℝ (Set.range fun j : Fin (k + 1) ↦ (τ j).1) := by
        intro hv₀_aff
        have hsub_aff : affineSpan ℝ (Set.range fun j : Fin (k + 1) ↦ (τ j).1) ≤
            affineSpan ℝ H.carrier :=
          affineSpan_mono ℝ (by rintro _ ⟨j, rfl⟩; exact hτ_mem j)
        have hv₀_H : v₀.1 ∈ P.carrier ∩ (affineSpan ℝ H.carrier : Set (Euc d)) :=
          ⟨v₀.2.1, hsub_aff hv₀_aff⟩
        rw [H.inter_affineSpan_eq_self] at hv₀_H
        exact hv₀_not_H hv₀_H
      have hfn : (fun i : Fin (k + 2) ↦ ((Fin.cons v₀ τ : Fin (k + 2) → P.Vertex) i).1) =
          Fin.cons v₀.1 (fun j : Fin (k + 1) ↦ (τ j).1) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfn]
      exact affineIndependent_fin_cons hτ_ind hv₀_not_aff

/-- Nonemptiness, closed convex-hull cover, and vertex surjectivity of `pullSimplices P vOrd k G`.
-/
theorem pullSimplices_cover_and_vertices (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    ∀ (k : ℕ) (G : ExposedFace P), G.dim = k →
      (pullSimplices P vOrd k G).Nonempty ∧
      G.carrier = (⋃ σ ∈ pullSimplices P vOrd k G,
        convexHull ℝ (Set.range fun i : Fin (k + 1) ↦ (σ i).1)) ∧
      (∀ v : P.Vertex, v.1 ∈ G.carrier →
        ∃ σ ∈ pullSimplices P vOrd k G, ∃ i : Fin (k + 1), σ i = v) := by
  intro k
  induction k with
  | zero =>
    intro G hdim
    have hsing : ∀ x ∈ G.carrier, x = (G.minVertex vOrd).1 := by
      intro x hx
      have hbot : vectorSpan ℝ G.carrier = ⊥ := Submodule.finrank_eq_zero.mp hdim
      have hvsub : x -ᵥ (G.minVertex vOrd).1 ∈ vectorSpan ℝ G.carrier :=
        vsub_mem_vectorSpan ℝ hx (G.minVertex_mem_carrier vOrd)
      rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
      exact hvsub
    refine ⟨⟨fun _ ↦ G.minVertex vOrd, by simp [pullSimplices]⟩, ?_, ?_⟩
    · apply Subset.antisymm
      · intro x hx
        rw [hsing x hx]
        refine Set.mem_iUnion₂.mpr ⟨fun _ ↦ G.minVertex vOrd, by simp [pullSimplices], ?_⟩
        exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · refine Set.iUnion₂_subset fun σ hσ ↦ convexHull_min ?_ G.convex
        rintro _ ⟨i, rfl⟩
        exact (pullSimplices_basic_props P vOrd 0 G hdim σ hσ).1 i
    · intro v hv
      have hveq : v = G.minVertex vOrd := Subtype.ext (hsing v.1 hv)
      exact ⟨fun _ ↦ G.minVertex vOrd, by simp [pullSimplices], 0, hveq.symm⟩
  | succ k ih =>
    intro G hdim
    set v₀ := G.minVertex vOrd
    have hv₀ : v₀.1 ∈ G.carrier := G.minVertex_mem_carrier vOrd
    -- Because `G.dim = k + 1 ≥ 1`, `G` contains a point `x₁ ≠ v₀.1`:
    have hex_ne : ∃ x₁ ∈ G.carrier, x₁ ≠ v₀.1 := by
      by_contra hall_eq
      push Not at hall_eq
      have hbot : vectorSpan ℝ G.carrier ≤ ⊥ := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀, Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        simp [hall_eq z hz]
      have hd0 : G.dim = 0 :=
        Nat.eq_zero_of_le_zero ((Submodule.finrank_mono hbot).trans (by simp))
      omega
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hex_ne
    obtain ⟨H₀, _, _, hH₀_sub, hH₀_dim, hv₀_not_H₀, _, _, _, _⟩ :=
      exists_ray_subfacet_of_ne P (by omega : 1 ≤ k + 1) G hdim hv₀ hx₁ hx₁_ne
    obtain ⟨⟨τ₀, hτ₀⟩, _, _⟩ := ih H₀ hH₀_dim
    have hH₀_mem : H₀ ∈ Finset.univ.filter (fun H : ExposedFace P ↦
        H.carrier ⊆ G.carrier ∧ H.dim = k ∧ v₀.1 ∉ H.carrier) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀_sub, hH₀_dim, hv₀_not_H₀⟩
    have hσ₀_mem : Fin.cons v₀ τ₀ ∈ pullSimplices P vOrd (k + 1) G := by
      rw [pullSimplices]
      exact Finset.mem_biUnion.mpr ⟨H₀, hH₀_mem, Finset.mem_image_of_mem _ hτ₀⟩
    refine ⟨⟨Fin.cons v₀ τ₀, hσ₀_mem⟩, ?_, ?_⟩
    · apply Subset.antisymm
      · intro x hx
        rcases eq_or_ne x v₀.1 with rfl | hne
        · refine Set.mem_iUnion₂.mpr ⟨Fin.cons v₀ τ₀, hσ₀_mem, ?_⟩
          exact subset_convexHull ℝ _ ⟨0, rfl⟩
        · obtain ⟨H, y, s, hH_sub, hH_dim, hv₀_not_H, hyH, hs0, hs1, hx_eq⟩ :=
            exists_ray_subfacet_of_ne P (by omega : 1 ≤ k + 1) G hdim hv₀ hx hne
          obtain ⟨_, hH_cov, _⟩ := ih H hH_dim
          rw [hH_cov] at hyH
          obtain ⟨τ, hτ, hy_hull⟩ := Set.mem_iUnion₂.mp hyH
          have hH_mem : H ∈ Finset.univ.filter (fun H' : ExposedFace P ↦
              H'.carrier ⊆ G.carrier ∧ H'.dim = k ∧ v₀.1 ∉ H'.carrier) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_sub, hH_dim, hv₀_not_H⟩
          have hσ_mem : Fin.cons v₀ τ ∈ pullSimplices P vOrd (k + 1) G := by
            rw [pullSimplices]
            exact Finset.mem_biUnion.mpr ⟨H, hH_mem, Finset.mem_image_of_mem _ hτ⟩
          refine Set.mem_iUnion₂.mpr ⟨Fin.cons v₀ τ, hσ_mem, ?_⟩
          have hv₀_in : v₀.1 ∈ convexHull ℝ
              (Set.range fun i : Fin (k + 2) ↦
                ((Fin.cons v₀ τ : Fin (k + 2) → P.Vertex) i).1) :=
            subset_convexHull ℝ _ ⟨0, rfl⟩
          have hy_in : y ∈ convexHull ℝ
              (Set.range fun i : Fin (k + 2) ↦
                ((Fin.cons v₀ τ : Fin (k + 2) → P.Vertex) i).1) :=
            convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩) hy_hull
          rw [hx_eq]
          exact (convex_convexHull ℝ _) hv₀_in hy_in
            (sub_nonneg.mpr hs1) hs0.le (sub_add_cancel 1 s)
      · refine Set.iUnion₂_subset fun σ hσ ↦ convexHull_min ?_ G.convex
        rintro _ ⟨i, rfl⟩
        exact (pullSimplices_basic_props P vOrd (k + 1) G hdim σ hσ).1 i
    · intro v hv
      rcases eq_or_ne v v₀ with rfl | hv_ne
      · exact ⟨Fin.cons v₀ τ₀, hσ₀_mem, 0, rfl⟩
      · have hne_val : v.1 ≠ v₀.1 := Subtype.coe_ne_coe.mpr hv_ne
        obtain ⟨H, y, s, hH_sub, hH_dim, hv₀_not_H, hyH, hs0, hs1, hv_eq⟩ :=
          exists_ray_subfacet_of_ne P (by omega : 1 ≤ k + 1) G hdim hv₀ hv hne_val
        -- Because `v` is an extreme point of `P.carrier`, `s` MUST equal `1`, hence `v.1 = y ∈ H`!
        have hs_eq1 : s = 1 := by
          by_contra hs_ne1
          have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_ne1
          have hopen : v.1 ∈ openSegment ℝ v₀.1 y :=
            ⟨1 - s, s, sub_pos.mpr hs_lt1, hs0, sub_add_cancel 1 s, hv_eq.symm⟩
          exact hne_val (v.2.2 v₀.2.1 (H.subset_carrier hyH) hopen).symm
        have hv_y : v.1 = y := by rw [hv_eq, hs_eq1, sub_self, zero_smul, one_smul, zero_add]
        obtain ⟨_, _, hH_verts⟩ := ih H hH_dim
        obtain ⟨τ, hτ, j, rfl⟩ := hH_verts v (hv_y ▸ hyH)
        have hH_mem : H ∈ Finset.univ.filter (fun H' : ExposedFace P ↦
            H'.carrier ⊆ G.carrier ∧ H'.dim = k ∧ v₀.1 ∉ H'.carrier) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_sub, hH_dim, hv₀_not_H⟩
        have hσ_mem : Fin.cons v₀ τ ∈ pullSimplices P vOrd (k + 1) G := by
          rw [pullSimplices]
          exact Finset.mem_biUnion.mpr ⟨H, hH_mem, Finset.mem_image_of_mem _ hτ⟩
        exact ⟨Fin.cons v₀ τ, hσ_mem, j.succ, rfl⟩

/-- If an extreme point `u : P.Vertex` is written as a non-negative convex combination
`u.1 = ∑ j, w j • (σ j).1` of vertices of `P`, then `w j = 0` whenever `σ j ≠ u`. -/
private theorem vertex_convex_comb_weight_eq_zero {m : ℕ} {u : P.Vertex} {σ : Fin m → P.Vertex}
    {w : Fin m → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hcomb : ∑ j, w j • (σ j).1 = u.1) {j₀ : Fin m} (hne : σ j₀ ≠ u) :
    w j₀ = 0 := by
  by_contra hw_ne
  have hw_pos : 0 < w j₀ := lt_of_le_of_ne (hw0 j₀) (Ne.symm hw_ne)
  by_cases hw_ge1 : 1 ≤ w j₀
  · have hrest0 : ∑ j ∈ Finset.univ.erase j₀, w j = 0 := by
      have htot := hw1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at htot
      have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, w j :=
        Finset.sum_nonneg fun j _ ↦ hw0 j
      linarith
    have hw_eq1 : w j₀ = 1 := by
      have htot := hw1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hrest0, add_zero] at htot
      exact htot
    have hall0 : ∀ j ∈ Finset.univ.erase j₀, w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp hrest0
    have hsum_eq : ∑ j, w j • (σ j).1 = (σ j₀).1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hw_eq1, one_smul,
        Finset.sum_eq_zero (fun j hj ↦ by rw [hall0 j hj, zero_smul]), add_zero]
    rw [hsum_eq] at hcomb
    exact hne (Subtype.ext hcomb)
  · push Not at hw_ge1
    let r : ℝ := 1 - w j₀
    have hr_pos : 0 < r := sub_pos.mpr hw_ge1
    let z : Euc d := ∑ j ∈ Finset.univ.erase j₀, (w j / r) • (σ j).1
    have hz_P : z ∈ P.carrier := by
      have hsum_r : ∑ j ∈ Finset.univ.erase j₀, w j / r = 1 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        have htot := hw1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at htot
        have : ∑ j ∈ Finset.univ.erase j₀, w j = r := by dsimp [r]; linarith
        rw [this, mul_inv_cancel₀ hr_pos.ne']
      have hcm := P.convex.centerMass_mem
        (t := Finset.univ.erase j₀) (w := fun j ↦ w j / r) (z := fun j ↦ (σ j).1)
        (fun j _ ↦ div_nonneg (hw0 j) hr_pos.le) (by linarith) (fun j _ ↦ (σ j).2.1)
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum_r] at hcm
    have hu_split : u.1 = w j₀ • (σ j₀).1 + r • z := by
      rw [← hcomb, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      dsimp only [z]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
    have hopen : u.1 ∈ openSegment ℝ (σ j₀).1 z :=
      ⟨w j₀, r, hw_pos, hr_pos, by dsimp [r]; ring, hu_split.symm⟩
    exact hne (Subtype.ext (u.2.2 (σ j₀).2.1 hz_P hopen))

/-- **Master Barycentric Consistency Theorem for Pulling Triangulations**:
for any two exposed faces `G₁` (dimension `k₁`) and `G₂` (dimension `k₂`), any simplices
`σ₁ ∈ pullSimplices P vOrd k₁ G₁` and `σ₂ ∈ pullSimplices P vOrd k₂ G₂`, and any non-negative
barycentric weight tuples `w₁, w₂` summing to `1` with
$\sum_i w_{1,i} \sigma_1(i) = \sum_j w_{2,j} \sigma_2(j)$,
every vertex `v : P.Vertex` receives identical weight on both sides! -/
theorem pullSimplices_barycentric_consistent (vOrd : P.Vertex ≃ Fin (Fintype.card P.Vertex)) :
    ∀ (N_sum : ℕ) {k₁ k₂ : ℕ}, k₁ + k₂ = N_sum →
      ∀ {G₁ G₂ : ExposedFace P}, G₁.dim = k₁ → G₂.dim = k₂ →
      ∀ {σ₁ : Fin (k₁ + 1) → P.Vertex}, σ₁ ∈ pullSimplices P vOrd k₁ G₁ →
      ∀ {σ₂ : Fin (k₂ + 1) → P.Vertex}, σ₂ ∈ pullSimplices P vOrd k₂ G₂ →
      ∀ {w₁ : Fin (k₁ + 1) → ℝ} {w₂ : Fin (k₂ + 1) → ℝ},
        (∀ i, 0 ≤ w₁ i) → ∑ i, w₁ i = 1 →
        (∀ j, 0 ≤ w₂ j) → ∑ j, w₂ j = 1 →
        (∑ i, w₁ i • (σ₁ i).1) = (∑ j, w₂ j • (σ₂ j).1) →
        ∀ v : P.Vertex,
          (∑ i ∈ Finset.univ.filter (fun i ↦ σ₁ i = v), w₁ i) =
          (∑ j ∈ Finset.univ.filter (fun j ↦ σ₂ j = v), w₂ j) := by
  intro N_sum
  induction N_sum using Nat.strong_induction_on with
  | _ N_sum ih =>
    intro k₁ k₂ hsum G₁ G₂ hd₁ hd₂ σ₁ hσ₁ σ₂ hσ₂ w₁ w₂ hw₁0 hw₁1 hw₂0 hw₂1 hcomb v
    -- Helper when one side collapses to a single vertex `u`:
    have single_vertex_case :
        ∀ {m₁ m₂ : ℕ} {τ₁ : Fin (m₁ + 1) → P.Vertex} {τ₂ : Fin (m₂ + 1) → P.Vertex}
          {a₁ : Fin (m₁ + 1) → ℝ} {a₂ : Fin (m₂ + 1) → ℝ} (u : P.Vertex),
          (∀ i, 0 ≤ a₁ i) → ∑ i, a₁ i = 1 →
          (∀ j, 0 ≤ a₂ j) → ∑ j, a₂ j = 1 →
          (∑ i, a₁ i • (τ₁ i).1) = u.1 →
          (∑ j, a₂ j • (τ₂ j).1) = u.1 →
          (∑ i ∈ Finset.univ.filter (fun i ↦ τ₁ i = v), a₁ i) =
            (∑ j ∈ Finset.univ.filter (fun j ↦ τ₂ j = v), a₂ j) := by
      intro m₁ m₂ τ₁ τ₂ a₁ a₂ u ha₁0 ha₁1 ha₂0 ha₂1 hc₁ hc₂
      have heval : ∀ {m : ℕ} {τ : Fin (m + 1) → P.Vertex} {a : Fin (m + 1) → ℝ},
          (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → (∑ i, a i • (τ i).1) = u.1 →
          (∑ i ∈ Finset.univ.filter (fun i ↦ τ i = v), a i) = if v = u then 1 else 0 := by
        intro m τ a ha0 ha1 hc
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          rw [← ha1]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not ↦ ?_
          have hne : τ i ≠ v := fun h ↦ hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact vertex_convex_comb_weight_eq_zero P ha0 ha1 hc hne
        · simp only [hvu, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : τ i ≠ u := by rw [(Finset.mem_filter.mp hi).2]; exact hvu
          exact vertex_convex_comb_weight_eq_zero P ha0 ha1 hc hne
      rw [heval ha₁0 ha₁1 hc₁, heval ha₂0 ha₂1 hc₂]
    cases k₁ with
    | zero =>
      have hw₁_0 : w₁ 0 = 1 := by simpa using hw₁1
      have hc₁ : (∑ i : Fin 1, w₁ i • (σ₁ i).1) = (σ₁ 0).1 := by
        rw [Fin.sum_univ_one, hw₁_0, one_smul]
      exact single_vertex_case (σ₁ 0) hw₁0 hw₁1 hw₂0 hw₂1 hc₁ (hcomb.symm.trans hc₁)
    | succ k₁' =>
      cases k₂ with
      | zero =>
        have hw₂_0 : w₂ 0 = 1 := by simpa using hw₂1
        have hc₂ : (∑ j : Fin 1, w₂ j • (σ₂ j).1) = (σ₂ 0).1 := by
          rw [Fin.sum_univ_one, hw₂_0, one_smul]
        exact single_vertex_case (σ₂ 0) hw₁0 hw₁1 hw₂0 hw₂1 (hcomb.trans hc₂) hc₂
      | succ k₂' =>
        -- Unpack `σ₁ = Fin.cons v₁ τ₁` and `σ₂ = Fin.cons v₂ τ₂`:
        have hσ₁' := hσ₁
        rw [pullSimplices, Finset.mem_biUnion] at hσ₁'
        obtain ⟨H₁, hH₁_mem, hσ₁_img⟩ := hσ₁'
        obtain ⟨hH₁_sub, hH₁_dim, hv₁_not_H₁⟩ := (Finset.mem_filter.mp hH₁_mem).2
        obtain ⟨τ₁, hτ₁, hσ₁_eq⟩ := Finset.mem_image.mp hσ₁_img
        set v₁ := G₁.minVertex vOrd
        have hσ₂' := hσ₂
        rw [pullSimplices, Finset.mem_biUnion] at hσ₂'
        obtain ⟨H₂, hH₂_mem, hσ₂_img⟩ := hσ₂'
        obtain ⟨hH₂_sub, hH₂_dim, hv₂_not_H₂⟩ := (Finset.mem_filter.mp hH₂_mem).2
        obtain ⟨τ₂, hτ₂, hσ₂_eq⟩ := Finset.mem_image.mp hσ₂_img
        set v₂ := G₂.minVertex vOrd
        -- Check boundary cases `w₁ 0 = 0`, `w₂ 0 = 0`, `w₁ 0 = 1`, `w₂ 0 = 1`:
        by_cases hw₁_z : w₁ 0 = 0
        · let w₁_tail : Fin (k₁' + 1) → ℝ := fun i ↦ w₁ i.succ
          have hw₁_tail1 : ∑ i, w₁_tail i = 1 := by
            have := hw₁1; rw [Fin.sum_univ_succ, hw₁_z, zero_add] at this; exact this
          have hcomb_tail : (∑ i, w₁_tail i • (τ₁ i).1) = ∑ j, w₂ j • (σ₂ j).1 := by
            rw [← hcomb, ← hσ₁_eq]
            symm
            rw [Fin.sum_univ_succ, Fin.cons_zero, hw₁_z, zero_smul, zero_add]
            rfl
          have hih := ih (k₁' + (k₂' + 1)) (by omega) rfl hH₁_dim hd₂ hτ₁ hσ₂
            (fun i ↦ hw₁0 i.succ) hw₁_tail1 hw₂0 hw₂1 hcomb_tail v
          rw [← hih, ← hσ₁_eq, Finset.sum_filter, Fin.sum_univ_succ]
          simp [Finset.sum_filter, hw₁_z]
        by_cases hw₂_z : w₂ 0 = 0
        · let w₂_tail : Fin (k₂' + 1) → ℝ := fun j ↦ w₂ j.succ
          have hw₂_tail1 : ∑ j, w₂_tail j = 1 := by
            have := hw₂1; rw [Fin.sum_univ_succ, hw₂_z, zero_add] at this; exact this
          have hcomb_tail : (∑ i, w₁ i • (σ₁ i).1) = ∑ j, w₂_tail j • (τ₂ j).1 := by
            rw [hcomb, ← hσ₂_eq, Fin.sum_univ_succ, Fin.cons_zero, hw₂_z, zero_smul, zero_add]
            rfl
          have hih := ih ((k₁' + 1) + k₂') (by omega) rfl hd₁ hH₂_dim hσ₁ hτ₂
            hw₁0 hw₁1 (fun j ↦ hw₂0 j.succ) hw₂_tail1 hcomb_tail v
          rw [hih]
          symm
          rw [← hσ₂_eq, Finset.sum_filter, Fin.sum_univ_succ]
          simp [Finset.sum_filter, hw₂_z]
        have hw₁_le1 : w₁ 0 ≤ 1 := by
          have hrest : 0 ≤ ∑ i : Fin (k₁' + 1), w₁ i.succ :=
            Finset.sum_nonneg fun i _ ↦ hw₁0 i.succ
          have := hw₁1; rw [Fin.sum_univ_succ] at this; linarith
        have hw₂_le1 : w₂ 0 ≤ 1 := by
          have hrest : 0 ≤ ∑ j : Fin (k₂' + 1), w₂ j.succ :=
            Finset.sum_nonneg fun j _ ↦ hw₂0 j.succ
          have := hw₂1; rw [Fin.sum_univ_succ] at this; linarith
        by_cases hw₁_one : w₁ 0 = 1
        · have hrest0 : ∑ i : Fin (k₁' + 1), w₁ i.succ = 0 := by
            have := hw₁1; rw [Fin.sum_univ_succ, hw₁_one] at this; linarith
          have hall0 : ∀ i : Fin (k₁' + 1), w₁ i.succ = 0 := fun i ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hw₁0 m.succ).mp hrest0 i
              (Finset.mem_univ i)
          have hc₁ : (∑ i, w₁ i • (σ₁ i).1) = v₁.1 := by
            rw [← hσ₁_eq, Fin.sum_univ_succ, hw₁_one, one_smul]
            simp [hall0]
          exact single_vertex_case v₁ hw₁0 hw₁1 hw₂0 hw₂1 hc₁ (hcomb.symm.trans hc₁)
        by_cases hw₂_one : w₂ 0 = 1
        · have hrest0 : ∑ j : Fin (k₂' + 1), w₂ j.succ = 0 := by
            have := hw₂1; rw [Fin.sum_univ_succ, hw₂_one] at this; linarith
          have hall0 : ∀ j : Fin (k₂' + 1), w₂ j.succ = 0 := fun j ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hw₂0 m.succ).mp hrest0 j
              (Finset.mem_univ j)
          have hc₂ : (∑ j, w₂ j • (σ₂ j).1) = v₂.1 := by
            rw [← hσ₂_eq, Fin.sum_univ_succ, hw₂_one, one_smul]
            simp [hall0]
          exact single_vertex_case v₂ hw₁0 hw₁1 hw₂0 hw₂1 (hcomb.trans hc₂) hc₂
        -- Interior cone case: `0 < w₁ 0 < 1` and `0 < w₂ 0 < 1`!
        have hw₁_pos : 0 < w₁ 0 := lt_of_le_of_ne (hw₁0 0) (Ne.symm hw₁_z)
        have hw₁_lt1 : w₁ 0 < 1 := lt_of_le_of_ne hw₁_le1 hw₁_one
        have hw₂_pos : 0 < w₂ 0 := lt_of_le_of_ne (hw₂0 0) (Ne.symm hw₂_z)
        have hw₂_lt1 : w₂ 0 < 1 := lt_of_le_of_ne hw₂_le1 hw₂_one
        let r₁ : ℝ := 1 - w₁ 0
        let r₂ : ℝ := 1 - w₂ 0
        have hr₁_pos : 0 < r₁ := sub_pos.mpr hw₁_lt1
        have hr₂_pos : 0 < r₂ := sub_pos.mpr hw₂_lt1
        let a₁ : Fin (k₁' + 1) → ℝ := fun i ↦ w₁ i.succ / r₁
        let a₂ : Fin (k₂' + 1) → ℝ := fun j ↦ w₂ j.succ / r₂
        have ha₁0 : ∀ i, 0 ≤ a₁ i := fun i ↦ div_nonneg (hw₁0 i.succ) hr₁_pos.le
        have ha₂0 : ∀ j, 0 ≤ a₂ j := fun j ↦ div_nonneg (hw₂0 j.succ) hr₂_pos.le
        have ha₁1 : ∑ i, a₁ i = 1 := by
          dsimp only [a₁]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have htot := hw₁1; rw [Fin.sum_univ_succ] at htot
          have : ∑ i : Fin (k₁' + 1), w₁ i.succ = r₁ := by dsimp [r₁]; linarith
          rw [this, mul_inv_cancel₀ hr₁_pos.ne']
        have ha₂1 : ∑ j, a₂ j = 1 := by
          dsimp only [a₂]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have htot := hw₂1; rw [Fin.sum_univ_succ] at htot
          have : ∑ j : Fin (k₂' + 1), w₂ j.succ = r₂ := by dsimp [r₂]; linarith
          rw [this, mul_inv_cancel₀ hr₂_pos.ne']
        let y₁ : Euc d := ∑ i, a₁ i • (τ₁ i).1
        let y₂ : Euc d := ∑ j, a₂ j • (τ₂ j).1
        have hy₁_H₁ : y₁ ∈ H₁.carrier := by
          have hτ₁_in := (pullSimplices_basic_props P vOrd k₁' H₁ hH₁_dim τ₁ hτ₁).1
          have hcm := H₁.convex.centerMass_mem (t := Finset.univ) (w := a₁)
            (z := fun i ↦ (τ₁ i).1) (fun i _ ↦ ha₁0 i) (by linarith) (fun i _ ↦ hτ₁_in i)
          rwa [Finset.centerMass_eq_of_sum_1 _ _ ha₁1] at hcm
        have hy₂_H₂ : y₂ ∈ H₂.carrier := by
          have hτ₂_in := (pullSimplices_basic_props P vOrd k₂' H₂ hH₂_dim τ₂ hτ₂).1
          have hcm := H₂.convex.centerMass_mem (t := Finset.univ) (w := a₂)
            (z := fun j ↦ (τ₂ j).1) (fun j _ ↦ ha₂0 j) (by linarith) (fun j _ ↦ hτ₂_in j)
          rwa [Finset.centerMass_eq_of_sum_1 _ _ ha₂1] at hcm
        have hx₁_eq : (∑ i, w₁ i • (σ₁ i).1) = w₁ 0 • v₁.1 + r₁ • y₁ := by
          rw [← hσ₁_eq, Fin.sum_univ_succ, Fin.cons_zero]
          congr 1
          dsimp only [y₁, a₁]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hr₁_pos.ne', Fin.cons_succ]
        have hx₂_eq : (∑ j, w₂ j • (σ₂ j).1) = w₂ 0 • v₂.1 + r₂ • y₂ := by
          rw [← hσ₂_eq, Fin.sum_univ_succ, Fin.cons_zero]
          congr 1
          dsimp only [y₂, a₂]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hr₂_pos.ne', Fin.cons_succ]
        have hcone_eq : w₁ 0 • v₁.1 + r₁ • y₁ = w₂ 0 • v₂.1 + r₂ • y₂ :=
          hx₁_eq.symm.trans (hcomb.trans hx₂_eq)
        -- Step A: Extremality of `G₁` and `G₂` forces `v₂ ∈ G₁` and `v₁ ∈ G₂`, hence `v₁ = v₂`!
        have hx_G₁ : w₂ 0 • v₂.1 + r₂ • y₂ ∈ G₁.carrier := by
          rw [← hcone_eq]
          exact G₁.convex (G₁.minVertex_mem_carrier vOrd) (hH₁_sub hy₁_H₁)
            hw₁_pos.le hr₁_pos.le (by dsimp [r₁]; ring)
        have hv₂_G₁ : v₂.1 ∈ G₁.carrier :=
          G₁.isExposed.isExtreme.left_mem_of_mem_openSegment v₂.2.1 (H₂.subset_carrier hy₂_H₂)
            hx_G₁ ⟨w₂ 0, r₂, hw₂_pos, hr₂_pos, by dsimp [r₂]; ring, rfl⟩
        have hx_G₂ : w₁ 0 • v₁.1 + r₁ • y₁ ∈ G₂.carrier := by
          rw [hcone_eq]
          exact G₂.convex (G₂.minVertex_mem_carrier vOrd) (hH₂_sub hy₂_H₂)
            hw₂_pos.le hr₂_pos.le (by dsimp [r₂]; ring)
        have hv₁_G₂ : v₁.1 ∈ G₂.carrier :=
          G₂.isExposed.isExtreme.left_mem_of_mem_openSegment v₁.2.1 (H₁.subset_carrier hy₁_H₁)
            hx_G₂ ⟨w₁ 0, r₁, hw₁_pos, hr₁_pos, by dsimp [r₁]; ring, rfl⟩
        have hv12 : v₁ = v₂ := vOrd.injective (le_antisymm
          (G₁.vOrd_minVertex_le vOrd hv₂_G₁) (G₂.vOrd_minVertex_le vOrd hv₁_G₂))
        -- Step B: Extremality of `H₁` and `H₂` forces `w₁ 0 = w₂ 0`, hence `y₁ = y₂`!
        have hw0_eq : w₁ 0 = w₂ 0 := by
          apply le_antisymm
          · by_contra hgt
            push Not at hgt
            have hy₂_open : y₂ ∈ openSegment ℝ v₁.1 y₁ := by
              refine ⟨(w₁ 0 - w₂ 0) / r₂, r₁ / r₂, div_pos (sub_pos.mpr hgt) hr₂_pos,
                div_pos hr₁_pos hr₂_pos, ?_, ?_⟩
              · dsimp only [r₁, r₂]; field_simp [hr₂_pos.ne']; ring
              · rw [← hv12] at hcone_eq
                have hsub : r₂ • y₂ = (w₁ 0 - w₂ 0) • v₁.1 + r₁ • y₁ := by
                  calc r₂ • y₂ = (w₂ 0 • v₁.1 + r₂ • y₂) - w₂ 0 • v₁.1 := by abel
                    _ = (w₁ 0 • v₁.1 + r₁ • y₁) - w₂ 0 • v₁.1 := by rw [hcone_eq]
                    _ = (w₁ 0 - w₂ 0) • v₁.1 + r₁ • y₁ := by module
                have := congrArg (r₂⁻¹ • ·) hsub
                rw [inv_smul_smul₀ hr₂_pos.ne', smul_add, smul_smul, smul_smul] at this
                simpa [div_eq_inv_mul] using this.symm
            exact hv₂_not_H₂ (hv12 ▸ H₂.isExposed.isExtreme.left_mem_of_mem_openSegment
              v₁.2.1 (H₁.subset_carrier hy₁_H₁) hy₂_H₂ hy₂_open)
          · by_contra hgt
            push Not at hgt
            have hy₁_open : y₁ ∈ openSegment ℝ v₁.1 y₂ := by
              refine ⟨(w₂ 0 - w₁ 0) / r₁, r₂ / r₁, div_pos (sub_pos.mpr hgt) hr₁_pos,
                div_pos hr₂_pos hr₁_pos, ?_, ?_⟩
              · dsimp only [r₁, r₂]; field_simp [hr₁_pos.ne']; ring
              · rw [← hv12] at hcone_eq
                have hsub : r₁ • y₁ = (w₂ 0 - w₁ 0) • v₁.1 + r₂ • y₂ := by
                  calc r₁ • y₁ = (w₁ 0 • v₁.1 + r₁ • y₁) - w₁ 0 • v₁.1 := by abel
                    _ = (w₂ 0 • v₁.1 + r₂ • y₂) - w₁ 0 • v₁.1 := by rw [hcone_eq]
                    _ = (w₂ 0 - w₁ 0) • v₁.1 + r₂ • y₂ := by module
                have := congrArg (r₁⁻¹ • ·) hsub
                rw [inv_smul_smul₀ hr₁_pos.ne', smul_add, smul_smul, smul_smul] at this
                simpa [div_eq_inv_mul] using this.symm
            exact hv₁_not_H₁ (H₁.isExposed.isExtreme.left_mem_of_mem_openSegment
              v₁.2.1 (H₂.subset_carrier hy₂_H₂) hy₁_H₁ hy₁_open)
        have hr12 : r₁ = r₂ := by dsimp [r₁, r₂]; rw [hw0_eq]
        have hy12 : y₁ = y₂ := by
          rw [← hv12, hw0_eq, hr12] at hcone_eq
          have hsub : r₂ • y₁ = r₂ • y₂ := add_left_cancel hcone_eq
          have := congrArg (r₂⁻¹ • ·) hsub
          rwa [inv_smul_smul₀ hr₂_pos.ne', inv_smul_smul₀ hr₂_pos.ne'] at this
        -- Step C: Conclude from the `(k₁' + k₂')` induction hypothesis on `(H₁, τ₁, a₁)` and
        -- `(H₂, τ₂, a₂)`:
        have hih := ih (k₁' + k₂') (by omega) rfl hH₁_dim hH₂_dim hτ₁ hτ₂
          ha₁0 ha₁1 ha₂0 ha₂1 hy12 v
        have hscale : r₁ * (∑ i ∈ Finset.univ.filter (fun i ↦ τ₁ i = v), a₁ i) =
            r₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ τ₂ j = v), a₂ j) := by
          rw [hr12, hih]
        have hlhs_tail : r₁ * (∑ i ∈ Finset.univ.filter (fun i ↦ τ₁ i = v), a₁ i) =
            ∑ i ∈ Finset.univ.filter (fun i ↦ τ₁ i = v), w₁ i.succ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a₁]
          exact mul_div_cancel₀ _ hr₁_pos.ne'
        have hrhs_tail : r₂ * (∑ j ∈ Finset.univ.filter (fun j ↦ τ₂ j = v), a₂ j) =
            ∑ j ∈ Finset.univ.filter (fun j ↦ τ₂ j = v), w₂ j.succ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [a₂]
          exact mul_div_cancel₀ _ hr₂_pos.ne'
        rw [hlhs_tail, hrhs_tail] at hscale
        have hlhs_f : (∑ i ∈ Finset.univ.filter (fun i ↦ σ₁ i = v), w₁ i) =
            (if v₁ = v then w₁ 0 else 0) +
              ∑ i ∈ Finset.univ.filter (fun i ↦ τ₁ i = v), w₁ i.succ := by
          rw [← hσ₁_eq, Finset.sum_filter, Fin.sum_univ_succ]
          simp [Finset.sum_filter]
        have hrhs_f : (∑ j ∈ Finset.univ.filter (fun j ↦ σ₂ j = v), w₂ j) =
            (if v₂ = v then w₂ 0 else 0) +
              ∑ j ∈ Finset.univ.filter (fun j ↦ τ₂ j = v), w₂ j.succ := by
          rw [← hσ₂_eq, Finset.sum_filter, Fin.sum_univ_succ]
          simp [Finset.sum_filter]
        rw [hlhs_f, hrhs_f, hv12, hw0_eq, hscale]

end PullingRecursion

/-! ### 4. Bundled `PullingTriangulation P` & Canonical `IntrinsicDeltaComplex P` (`3 ≤ d`) -/

/-- Bundled vertex-preserving pulling triangulation of a convex $d$-polytope `P` (`3 ≤ d`),
extending `IntrinsicDeltaComplex P` with its canonical facet assignment `cellFacet`, injectivity on
each simplex, $1$-skeleton edge coverage, and simplicial-polytope cardinality specialization. -/
structure PullingTriangulation {d : ℕ} (P : ConvexPolytope d) extends IntrinsicDeltaComplex P where
  /-- Unique facet $F(\sigma) \in \mathcal{F}(P)$ containing each $(d - 1)$-simplex `c`. -/
  cellFacet : Cell → P.Facet
  /-- Every vertex of cell `c` belongs to `(cellFacet c).vertices`. -/
  cellVertex_mem_facet :
    ∀ (c : Cell) (i : Fin d), toIntrinsicDeltaComplex.cellVertex c i ∈ (cellFacet c).vertices
  /-- Uniqueness of the facet containing all `d` vertices of cell `c`. -/
  cellFacet_unique :
    ∀ (c : Cell) (F' : P.Facet),
      (∀ i : Fin d, toIntrinsicDeltaComplex.cellVertex c i ∈ F'.vertices) → F' = cellFacet c
  /-- Every closed cell `closedCell c` lies inside `facetSet P (cellFacet c)`. -/
  closedCell_subset_facetSet :
    ∀ c : Cell, toIntrinsicDeltaComplex.closedCell c ⊆ facetSet P (cellFacet c)
  /-- On every cell `c`, `cellVertex c : Fin d → P.Vertex` is injective (no self-loops). -/
  cellVertex_injective : ∀ c : Cell, Function.Injective (toIntrinsicDeltaComplex.cellVertex c)
  /-- Every $1$-skeleton edge $\{u, v\} \in E(P)$ (`P.oneSkeleton.Adj u v`) occurs as a $1$-face of
  at least one $(d - 1)$-simplex `c`. -/
  edge_covered :
    ∀ {u v : P.Vertex}, P.oneSkeleton.Adj u v →
      ∃ (c : Cell) (i j : Fin d),
        i ≠ j ∧ toIntrinsicDeltaComplex.cellVertex c i = u ∧
          toIntrinsicDeltaComplex.cellVertex c j = v
  /-- When `IsSimplicialPolytope P` holds, every facet `F : P.Facet` contains a unique cell. -/
  simplicial_card_cell_per_facet :
    IsSimplicialPolytope P →
      ∀ F : P.Facet, (Finset.univ.filter (fun c : Cell ↦ cellFacet c = F)).card = 1

section Construction3Le

/-- Any two strictly increasing maps `Fin m → Fin N` with identical ranges are equal. -/
theorem strictMono_eq_of_range_eq :
    ∀ {m N : ℕ} {f g : Fin m → Fin N},
      StrictMono f → StrictMono g → Set.range f = Set.range g → f = g
  | 0, _, f, g, _, _, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, N, f, g, hf, hg, hr => by
    have hf0_le : f 0 ≤ g 0 := by
      have hg0 : g 0 ∈ Set.range f := hr ▸ Set.mem_range_self 0
      obtain ⟨k, hk⟩ := hg0
      exact hk ▸ (hf.monotone (Fin.zero_le k))
    have hg0_le : g 0 ≤ f 0 := by
      have hf0 : f 0 ∈ Set.range g := hr.symm ▸ Set.mem_range_self 0
      obtain ⟨k, hk⟩ := hf0
      exact hk ▸ (hg.monotone (Fin.zero_le k))
    have h0 : f 0 = g 0 := le_antisymm hf0_le hg0_le
    have hr_tail : Set.range (f ∘ Fin.succ) = Set.range (g ∘ Fin.succ) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : f i.succ ∈ Set.range g := hr ▸ Set.mem_range_self i.succ
        obtain ⟨k, hk⟩ := hmem
        refine Fin.cases ?_ (fun j hj ↦ ⟨j, hj⟩) k hk
        intro hk0
        have hlt : f 0 < f i.succ := hf (Fin.succ_pos i)
        rw [h0, ← hk0] at hlt
        exact absurd hlt (lt_irrefl _)
      · rintro ⟨j, rfl⟩
        have hmem : g j.succ ∈ Set.range f := hr.symm ▸ Set.mem_range_self j.succ
        obtain ⟨k, hk⟩ := hmem
        refine Fin.cases ?_ (fun i hi ↦ ⟨i, hi⟩) k hk
        intro hk0
        have hlt : g 0 < g j.succ := hg (Fin.succ_pos j)
        rw [← h0, ← hk0] at hlt
        exact absurd hlt (lt_irrefl _)
    have htail : f ∘ Fin.succ = g ∘ Fin.succ :=
      strictMono_eq_of_range_eq
        (fun a b hab ↦ hf (Fin.succ_lt_succ_iff.mpr hab))
        (fun a b hab ↦ hg (Fin.succ_lt_succ_iff.mpr hab))
        hr_tail
    exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- If a non-negative convex combination `∑ i, w i • p i` of points of `P.carrier` belongs to an
exposed face `G` of `P.carrier`, then every summand with strictly positive weight belongs to `G`. -/
private theorem mem_exposed_of_pos_convex_weight {d m : ℕ} (P : ConvexPolytope d)
    {G : Set (Euc d)} (hG : IsExposed ℝ P.carrier G) {p : Fin m → Euc d}
    (hp : ∀ i, p i ∈ P.carrier) {w : Fin m → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hmem : (∑ i, w i • p i) ∈ G) {i₀ : Fin m} (hpos : 0 < w i₀) :
    p i₀ ∈ G := by
  by_cases hw_ge1 : 1 ≤ w i₀
  · have hrest0 : ∑ i ∈ Finset.univ.erase i₀, w i = 0 := by
      have htot := hw1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
      have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, w i :=
        Finset.sum_nonneg fun i _ ↦ hw0 i
      linarith
    have hw_eq1 : w i₀ = 1 := by
      have htot := hw1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrest0, add_zero] at htot
      exact htot
    have hall0 : ∀ i ∈ Finset.univ.erase i₀, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).mp hrest0
    have hsum_eq : ∑ i, w i • p i = p i₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hw_eq1, one_smul,
        Finset.sum_eq_zero (fun i hi ↦ by rw [hall0 i hi, zero_smul]), add_zero]
    rwa [hsum_eq] at hmem
  · push Not at hw_ge1
    let r : ℝ := 1 - w i₀
    have hr_pos : 0 < r := sub_pos.mpr hw_ge1
    let z : Euc d := ∑ i ∈ Finset.univ.erase i₀, (w i / r) • p i
    have hz_P : z ∈ P.carrier := by
      have hsum_r : ∑ i ∈ Finset.univ.erase i₀, w i / r = 1 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        have htot := hw1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
        have : ∑ i ∈ Finset.univ.erase i₀, w i = r := by dsimp [r]; linarith
        rw [this, mul_inv_cancel₀ hr_pos.ne']
      have hcm := P.convex.centerMass_mem
        (t := Finset.univ.erase i₀) (w := fun i ↦ w i / r) (z := p)
        (fun i _ ↦ div_nonneg (hw0 i) hr_pos.le) (by linarith) (fun i _ ↦ hp i)
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum_r] at hcm
    have hsplit : (∑ i, w i • p i) = w i₀ • p i₀ + r • z := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      dsimp only [z]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
    have hopen : (∑ i, w i • p i) ∈ openSegment ℝ (p i₀) z :=
      ⟨w i₀, r, hpos, hr_pos, by dsimp [r]; ring, hsplit.symm⟩
    exact hG.isExtreme.left_mem_of_mem_openSegment (hp i₀) hz_P hmem hopen

variable {d : ℕ} (P : ConvexPolytope d)

/-- Canonical vertex ordering `P.Vertex ≃ Fin (Fintype.card P.Vertex)`. -/
def canonicalVertOrder : P.Vertex ≃ Fin (Fintype.card P.Vertex) :=
  Fintype.equivFin P.Vertex

/-- Canonical index cast `Fin d ≃ Fin ((d - 1) + 1)` for `1 ≤ d`. -/
def finSubAddEquiv {d : ℕ} (hd1 : 1 ≤ d) : Fin d ≃ Fin ((d - 1) + 1) :=
  finCongr (Nat.sub_add_cancel hd1).symm

/-- Finite cell type of `canonicalPullingTriangulation P hd`. -/
def PullingCellType : Type :=
  {p : P.Facet × (Fin ((d - 1) + 1) → P.Vertex) //
    p.2 ∈ pullSimplices P (canonicalVertOrder P) (d - 1) (ExposedFace.ofFacet P p.1)}

instance instFintypePullingCellType : Fintype (PullingCellType P) :=
  Subtype.fintype _

instance instDecidableEqPullingCellType : DecidableEq (PullingCellType P) :=
  Classical.decEq (PullingCellType P)

theorem one_le_of_three_le {n : ℕ} (h : 3 ≤ n) : 1 ≤ n :=
  Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) h)

theorem two_le_of_three_le {n : ℕ} (h : 3 ≤ n) : 2 ≤ n :=
  Nat.le_trans (Nat.le_succ 2) h

theorem pullingCellType_nonempty (hd : 3 ≤ d) : Nonempty (PullingCellType P) := by
  have hd1 : 1 ≤ d := one_le_of_three_le hd
  obtain ⟨F, _⟩ := P.facets_nonempty hd1
  have hdim : (ExposedFace.ofFacet P F).dim = d - 1 := ExposedFace.ofFacet_dim P hd1 F
  obtain ⟨σ, hσ⟩ :=
    (pullSimplices_cover_and_vertices P (canonicalVertOrder P) (d - 1)
      (ExposedFace.ofFacet P F) hdim).1
  exact ⟨⟨(F, σ), hσ⟩⟩

/-- Vertex assignment on `PullingCellType P`. -/
def pullingCellVertex (hd1 : 1 ≤ d) (c : PullingCellType P) (i : Fin d) : P.Vertex :=
  c.1.2 (finSubAddEquiv hd1 i)

theorem pullingCell_basic (hd1 : 1 ≤ d) (c : PullingCellType P) :
    (∀ i : Fin d, (pullingCellVertex P hd1 c i).1 ∈ c.1.1.carrier) ∧
    StrictMono (canonicalVertOrder P ∘ c.1.2) ∧
    StrictMono (canonicalVertOrder P ∘ pullingCellVertex P hd1 c) ∧
    AffineIndependent ℝ (fun i : Fin d ↦ (pullingCellVertex P hd1 c i).1) := by
  have hdim : (ExposedFace.ofFacet P c.1.1).dim = d - 1 := ExposedFace.ofFacet_dim P hd1 c.1.1
  obtain ⟨hmem, hmono, hind⟩ :=
    pullSimplices_basic_props P (canonicalVertOrder P) (d - 1)
      (ExposedFace.ofFacet P c.1.1) hdim c.1.2 c.2
  refine ⟨fun i ↦ hmem (finSubAddEquiv hd1 i), hmono, ?_, ?_⟩
  · intro i j hij
    exact hmono (by simpa [finSubAddEquiv] using hij)
  · exact hind.comp_embedding (finSubAddEquiv hd1).toEmbedding

theorem pullingCellFacet_unique (hd1 : 1 ≤ d) (c : PullingCellType P) (F' : P.Facet)
    (hverts : ∀ i : Fin d, (pullingCellVertex P hd1 c i).1 ∈ F'.carrier) :
    F' = c.1.1 := by
  obtain ⟨hmem_c, _, _, hind⟩ := pullingCell_basic P hd1 c
  set S : Set (Euc d) := Set.range fun i : Fin d ↦ (pullingCellVertex P hd1 c i).1
  have hS_F : S ⊆ c.1.1.carrier := by rintro _ ⟨i, rfl⟩; exact hmem_c i
  have hS_F' : S ⊆ F'.carrier := by rintro _ ⟨i, rfl⟩; exact hverts i
  have hcard : Fintype.card (Fin d) = (d - 1) + 1 := by
    rw [Fintype.card_fin, Nat.sub_add_cancel hd1]
  have hrank_S : Module.finrank ℝ (vectorSpan ℝ S) = d - 1 :=
    hind.finrank_vectorSpan hcard
  have haff_eq : ∀ (H : P.Facet), S ⊆ H.carrier → affineSpan ℝ S = affineSpan ℝ H.carrier := by
    intro H hSH
    have hle : affineSpan ℝ S ≤ affineSpan ℝ H.carrier := affineSpan_mono ℝ hSH
    have hdir_le : (affineSpan ℝ S).direction ≤ (affineSpan ℝ H.carrier).direction :=
      AffineSubspace.direction_le hle
    have hrank_H : Module.finrank ℝ (affineSpan ℝ H.carrier).direction = d - 1 := by
      rw [direction_affineSpan]
      have := H.finrank_add_one
      omega
    have hdir_eq : (affineSpan ℝ S).direction = (affineSpan ℝ H.carrier).direction := by
      refine Submodule.eq_of_le_of_finrank_eq hdir_le ?_
      rw [direction_affineSpan, hrank_S, hrank_H]
    let i₀ : Fin d := ⟨0, hd1⟩
    exact AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨(pullingCellVertex P hd1 c i₀).1,
        subset_affineSpan ℝ S ⟨i₀, rfl⟩,
        subset_affineSpan ℝ H.carrier (hSH ⟨i₀, rfl⟩)⟩
  have hspan12 : affineSpan ℝ F'.carrier = affineSpan ℝ c.1.1.carrier :=
    (haff_eq F' hS_F').symm.trans (haff_eq c.1.1 hS_F)
  apply ConvexPolytope.Facet.ext
  calc F'.carrier
      = P.carrier ∩ (affineSpan ℝ F'.carrier : Set (Euc d)) :=
        ((ExposedFace.ofFacet P F').inter_affineSpan_eq_self).symm
    _ = P.carrier ∩ (affineSpan ℝ c.1.1.carrier : Set (Euc d)) := by rw [hspan12]
    _ = c.1.1.carrier := (ExposedFace.ofFacet P c.1.1).inter_affineSpan_eq_self

/-- Chosen Euclidean coordinate isometry `(facetAffineSpan P F).direction ≃ₗᵢ[ℝ] Euc (d - 1)` for
each facet `F : P.Facet` (`2 ≤ d`). -/
def facetCoordIso (hd2 : 2 ≤ d) (F : P.Facet) :
    (facetAffineSpan P F).direction ≃ₗᵢ[ℝ] Euc (d - 1) :=
  have hdim : Module.finrank ℝ (facetAffineSpan P F).direction = d - 1 := by
    rw [facetAffineSpan, direction_affineSpan]
    have := F.finrank_add_one
    omega
  (stdOrthonormalBasis ℝ (facetAffineSpan P F).direction).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim))

/-- Isometric affine coordinate projection onto `Euc (d - 1)` for `F : P.Facet`. -/
def facetToModel (hd2 : 2 ≤ d) (F : P.Facet) (z : Euc d) : Euc (d - 1) :=
  if hz : z -ᵥ (facetBasepoint P F : Euc d) ∈ (facetAffineSpan P F).direction then
    facetCoordIso P hd2 F ⟨z -ᵥ (facetBasepoint P F : Euc d), hz⟩
  else 0

def modelToFacet (hd2 : 2 ≤ d) (F : P.Facet) (y : Euc (d - 1)) : Euc d :=
  ((facetCoordIso P hd2 F).symm y : Euc d) + (facetBasepoint P F : Euc d)

def modelToFacetAffine (hd2 : 2 ≤ d) (F : P.Facet) : Euc (d - 1) →ᵃ[ℝ] Euc d :=
  ((facetAffineSpan P F).direction.subtype.comp
    (facetCoordIso P hd2 F).symm.toLinearIsometry.toLinearMap).toAffineMap +
    AffineMap.const ℝ (Euc (d - 1)) (facetBasepoint P F : Euc d)

theorem modelToFacetAffine_apply (hd2 : 2 ≤ d) (F : P.Facet) (y : Euc (d - 1)) :
    modelToFacetAffine P hd2 F y = modelToFacet P hd2 F y := rfl

theorem modelToFacet_eq_facetEmbed (hd2 : 2 ≤ d) (F : P.Facet) (y : Euc (d - 1)) :
    modelToFacet P hd2 F y = facetEmbed P F ((facetCoordIso P hd2 F).symm y) := rfl

theorem modelToFacet_facetToModel (hd2 : 2 ≤ d) (F : P.Facet) {z : Euc d}
    (hz : z ∈ facetAffineSpan P F) :
    modelToFacet P hd2 F (facetToModel P hd2 F z) = z := by
  have hmem : z -ᵥ (facetBasepoint P F : Euc d) ∈ (facetAffineSpan P F).direction :=
    AffineSubspace.vsub_mem_direction hz (facetBasepoint P F).2
  dsimp only [modelToFacet, facetToModel]
  rw [dite_eq_left hmem, (facetCoordIso P hd2 F).symm_apply_apply]
  exact sub_add_cancel z (facetBasepoint P F : Euc d)

private theorem facetToModel_modelToFacet (hd2 : 2 ≤ d) (F : P.Facet) (y : Euc (d - 1)) :
    facetToModel P hd2 F (modelToFacet P hd2 F y) = y := by
  have hmem : modelToFacet P hd2 F y -ᵥ (facetBasepoint P F : Euc d) ∈
      (facetAffineSpan P F).direction := by
    change (((facetCoordIso P hd2 F).symm y : Euc d) + _) - _ ∈ _
    rw [add_sub_cancel_right]
    exact ((facetCoordIso P hd2 F).symm y).2
  dsimp only [facetToModel]
  rw [dite_eq_left hmem]
  have hsub : (⟨modelToFacet P hd2 F y -ᵥ (facetBasepoint P F : Euc d), hmem⟩ :
      (facetAffineSpan P F).direction) = (facetCoordIso P hd2 F).symm y := by
    apply Subtype.ext
    change (((facetCoordIso P hd2 F).symm y : Euc d) + _) - _ = _
    exact add_sub_cancel_right _ _
  rw [hsub, (facetCoordIso P hd2 F).apply_symm_apply]

private theorem norm_modelToFacet_sub (hd2 : 2 ≤ d) (F : P.Facet) (y₁ y₂ : Euc (d - 1)) :
    ‖modelToFacet P hd2 F y₁ - modelToFacet P hd2 F y₂‖ = ‖y₁ - y₂‖ := by
  dsimp only [modelToFacet]
  rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
    ← map_sub, LinearIsometryEquiv.norm_map]

private theorem modelToFacet_affine_comb (hd2 : 2 ≤ d) (F : P.Facet) {m : ℕ}
    (y : Fin m → Euc (d - 1)) {w : Fin m → ℝ} (hw : ∑ i, w i = 1) :
    modelToFacet P hd2 F (∑ i, w i • y i) =
      ∑ i, w i • modelToFacet P hd2 F (y i) := by
  dsimp only [modelToFacet]
  rw [map_sum, Submodule.coe_sum]
  have hp : (facetBasepoint P F : Euc d) = ∑ i, w i • (facetBasepoint P F : Euc d) := by
    rw [← Finset.sum_smul, hw, one_smul]
  conv_lhs => rw [hp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Submodule.coe_smul_of_tower, smul_add]

/-- Model `EuclideanSimplex d` associated to a pulling cell `c : PullingCellType P`. -/
def pullingCellSimplex (hd : 3 ≤ d) (c : PullingCellType P) : EuclideanSimplex d where
  one_le_dim := by omega
  vertex i := facetToModel P (two_le_of_three_le hd) c.1.1
    (pullingCellVertex P (one_le_of_three_le hd) c i).1
  affineIndependent := by
    have hd1 : 1 ≤ d := one_le_of_three_le hd
    have hd2 : 2 ≤ d := two_le_of_three_le hd
    obtain ⟨hmem_c, _, _, hind⟩ := pullingCell_basic P hd1 c
    have hcomp :
        (modelToFacetAffine P hd2 c.1.1 ∘
          fun i : Fin d ↦ facetToModel P hd2 c.1.1 (pullingCellVertex P hd1 c i).1) =
        fun i : Fin d ↦ (pullingCellVertex P hd1 c i).1 :=
      funext fun i ↦ modelToFacet_facetToModel P hd2 c.1.1
        (subset_affineSpan ℝ c.1.1.carrier (hmem_c i))
    exact AffineIndependent.of_comp (modelToFacetAffine P hd2 c.1.1) (hcomp ▸ hind)

theorem modelToFacet_pullingCellSimplex_vertex (hd : 3 ≤ d) (c : PullingCellType P)
    (i : Fin d) :
    modelToFacet P (two_le_of_three_le hd) c.1.1 ((pullingCellSimplex P hd c).vertex i) =
      (pullingCellVertex P (one_le_of_three_le hd) c i).1 :=
  modelToFacet_facetToModel P (two_le_of_three_le hd) c.1.1
    (subset_affineSpan ℝ c.1.1.carrier ((pullingCell_basic P (one_le_of_three_le hd) c).1 i))

theorem modelToFacet_eq_baryComb (hd : 3 ≤ d) (c : PullingCellType P) (y : Euc (d - 1)) :
    modelToFacet P (two_le_of_three_le hd) c.1.1 y =
      ∑ i : Fin d,
        baryCoord (pullingCellSimplex P hd c) i y •
          (pullingCellVertex P (one_le_of_three_le hd) c i).1 := by
  have hd2 : 2 ≤ d := two_le_of_three_le hd
  set σ := pullingCellSimplex P hd c
  conv_lhs => rw [← sum_baryCoord_smul_vertex σ y]
  rw [modelToFacet_affine_comb P hd2 c.1.1 σ.vertex (sum_baryCoord_eq_one σ y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modelToFacet_pullingCellSimplex_vertex P hd c i]

theorem modelToFacet_mem_facet_of_mem_carrier (hd : 3 ≤ d) (c : PullingCellType P)
    {y : Euc (d - 1)} (hy : y ∈ (pullingCellSimplex P hd c).carrier) :
    modelToFacet P (two_le_of_three_le hd) c.1.1 y ∈ c.1.1.carrier := by
  have hd1 : 1 ≤ d := one_le_of_three_le hd
  set σ := pullingCellSimplex P hd c
  have hw0 := (mem_carrier_iff_baryCoord_nonneg σ y).mp hy
  have hw1 := sum_baryCoord_eq_one σ y
  have hmem_v := (pullingCell_basic P hd1 c).1
  rw [modelToFacet_eq_baryComb P hd c y]
  have hcm := c.1.1.convex.centerMass_mem (t := Finset.univ) (w := fun i ↦ baryCoord σ i y)
    (z := fun i ↦ (pullingCellVertex P hd1 c i).1)
    (fun i _ ↦ hw0 i) (by linarith) (fun i _ ↦ hmem_v i)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm

/-- Characteristic map $\iota_c : \mathbb{R}^{d-1} \to \partial P$ of a pulling cell `c`. -/
def pullingCellChart (hd : 3 ≤ d) (c : PullingCellType P) (y : Euc (d - 1)) :
    BoundaryPoint P :=
  facetChartMap P (one_le_of_three_le hd) c.1.1
    ((facetCoordIso P (two_le_of_three_le hd) c.1.1).symm y)

theorem pullingCellChart_val_of_model_mem_facet (hd : 3 ≤ d) (c : PullingCellType P)
    {y : Euc (d - 1)} (hy : modelToFacet P (two_le_of_three_le hd) c.1.1 y ∈ c.1.1.carrier) :
    (pullingCellChart P hd c y).val = modelToFacet P (two_le_of_three_le hd) c.1.1 y ∧
      (pullingCellChart P hd c y).val ∈ c.1.1.carrier := by
  have hfr : facetEmbed P c.1.1 ((facetCoordIso P (two_le_of_three_le hd) c.1.1).symm y) ∈
      frontier P.carrier := c.1.1.subset_frontier hy
  have hval : (pullingCellChart P hd c y).val = modelToFacet P (two_le_of_three_le hd) c.1.1 y := by
    dsimp only [pullingCellChart, facetChartMap]
    rw [dite_eq_left hfr]
    rfl
  exact ⟨hval, hval ▸ hy⟩

theorem dist_pullingCellChart_eq_norm_of_model_mem_facet (hd : 3 ≤ d)
    (c : PullingCellType P) {y₁ y₂ : Euc (d - 1)}
    (hy₁ : modelToFacet P (two_le_of_three_le hd) c.1.1 y₁ ∈ c.1.1.carrier)
    (hy₂ : modelToFacet P (two_le_of_three_le hd) c.1.1 y₂ ∈ c.1.1.carrier) :
    dist (pullingCellChart P hd c y₁) (pullingCellChart P hd c y₂) = ‖y₁ - y₂‖ := by
  have hd2 : 2 ≤ d := two_le_of_three_le hd
  obtain ⟨hv₁, hm₁⟩ := pullingCellChart_val_of_model_mem_facet P hd c hy₁
  obtain ⟨hv₂, hm₂⟩ := pullingCellChart_val_of_model_mem_facet P hd c hy₂
  rw [facet_segment_boundaryDist_eq_norm P hd2 c.1.1 hm₁ hm₂, hv₁, hv₂,
    norm_modelToFacet_sub P hd2 c.1.1 y₁ y₂]

theorem lipschitzOnWith_pullingCellChart (hd : 3 ≤ d) (c : PullingCellType P) :
    LipschitzOnWith 1 (pullingCellChart P hd c) (pullingCellSimplex P hd c).carrier := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm,
    dist_pullingCellChart_eq_norm_of_model_mem_facet P hd c
      (modelToFacet_mem_facet_of_mem_carrier P hd c hy₁)
      (modelToFacet_mem_facet_of_mem_carrier P hd c hy₂)]

theorem openCell_disjoint_other_facet (hd : 3 ≤ d) (c : PullingCellType P)
    {y₀ : Euc (d - 1)} (hy₀ : y₀ ∈ (pullingCellSimplex P hd c).openCarrier)
    {G : P.Facet} (hG : (pullingCellChart P hd c y₀).val ∈ G.carrier) :
    G = c.1.1 := by
  have hd1 : 1 ≤ d := by omega
  set σ := pullingCellSimplex P hd c
  have hw_pos := (mem_openCarrier_iff_baryCoord_pos σ y₀).mp hy₀
  have hw0 : ∀ i : Fin d, 0 ≤ baryCoord σ i y₀ := fun i ↦ (hw_pos i).le
  have hw1 := sum_baryCoord_eq_one σ y₀
  obtain ⟨hval, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
    (modelToFacet_mem_facet_of_mem_carrier P hd c (σ.openCarrier_subset_carrier hy₀))
  rw [hval, modelToFacet_eq_baryComb P hd c y₀] at hG
  have hverts_G : ∀ i : Fin d, (pullingCellVertex P hd1 c i).1 ∈ G.carrier := fun i ↦
    mem_exposed_of_pos_convex_weight P G.isExposed
      (fun j ↦ (pullingCellVertex P hd1 c j).2.1) hw0 hw1 hG (hw_pos i)
  exact pullingCellFacet_unique P hd1 c G hverts_G

theorem pullingCellChart_localIsometry_open (hd : 3 ≤ d) (c : PullingCellType P)
    {x₀ : Euc (d - 1)} (hx₀ : x₀ ∈ (pullingCellSimplex P hd c).openCarrier) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ (pullingCellSimplex P hd c).openCarrier ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        dist (pullingCellChart P hd c x) (pullingCellChart P hd c y) = dist x y) ∧
      Metric.ball (pullingCellChart P hd c x₀) r ⊆
        pullingCellChart P hd c '' Metric.ball x₀ r := by
  have hd2 : 2 ≤ d := by omega
  set F := c.1.1
  set σ := pullingCellSimplex P hd c
  set p₀ := pullingCellChart P hd c x₀
  let U_open : Set (BoundaryPoint P) := (⋃ G ∈ P.facets.erase F, facetSet P G)ᶜ
  have hU_open : IsOpen U_open :=
    (isClosed_biUnion_finset fun G _ ↦ isClosed_facetSet P G).isOpen_compl
  have hp₀_U : p₀ ∈ U_open := by
    simp only [U_open, mem_compl_iff, mem_iUnion, facetSet, mem_ofPred_eq, not_exists]
    intro G hG hpG
    have hGF : G = F := openCell_disjoint_other_facet P hd c hx₀ hpG
    exact (Finset.mem_erase.mp hG).1 hGF
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  obtain ⟨r₂, hr₂, hball_σ⟩ := Metric.isOpen_iff.mp σ.isOpen_openCarrier x₀ hx₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr_le₁ : r ≤ r₁ := min_le_left _ _
  have hr_le₂ : r ≤ r₂ := min_le_right _ _
  have hsub_open : Metric.ball x₀ r ⊆ σ.openCarrier :=
    (Metric.ball_subset_ball hr_le₂).trans hball_σ
  refine ⟨r, hr, hsub_open, ?_, ?_⟩
  · intro x hx y hy
    rw [dist_eq_norm]
    exact dist_pullingCellChart_eq_norm_of_model_mem_facet P hd c
      (modelToFacet_mem_facet_of_mem_carrier P hd c (σ.openCarrier_subset_carrier (hsub_open hx)))
      (modelToFacet_mem_facet_of_mem_carrier P hd c (σ.openCarrier_subset_carrier (hsub_open hy)))
  · intro p hp
    have hp_U : p ∈ U_open := hball_U (Metric.ball_subset_ball hr_le₁ hp)
    have hp_F : p.val ∈ F.carrier := by
      obtain ⟨H, hH, hpH⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ P ▸ mem_univ p)
      by_cases hHF : H = F
      · exact hHF ▸ hpH
      · exact (hp_U (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_erase.mpr ⟨hHF, hH⟩, hpH⟩)).elim
    let y : Euc (d - 1) := facetToModel P hd2 F p.val
    have hmod_y : modelToFacet P hd2 F y = p.val :=
      modelToFacet_facetToModel P hd2 F (subset_affineSpan ℝ F.carrier hp_F)
    have hy_F : modelToFacet P hd2 F y ∈ F.carrier := hmod_y.symm ▸ hp_F
    obtain ⟨hval_y, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c hy_F
    have hchart_y : pullingCellChart P hd c y = p :=
      BoundaryPoint.val_injective (hval_y.trans hmod_y)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm,
        ← dist_pullingCellChart_eq_norm_of_model_mem_facet P hd c hy_F
          (modelToFacet_mem_facet_of_mem_carrier P hd c (σ.openCarrier_subset_carrier hx₀)),
        hchart_y]
      exact Metric.mem_ball.mp hp
    exact ⟨y, hy_ball, hchart_y⟩

theorem pullingClosedCell_cover (hd : 3 ≤ d) :
    (⋃ c : PullingCellType P,
      pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier) = Set.univ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  apply Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨F, _, hpF⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ P ▸ mem_univ p)
  have hdim_F : (ExposedFace.ofFacet P F).dim = d - 1 := ExposedFace.ofFacet_dim P hd1 F
  obtain ⟨_, hcov_F, _⟩ :=
    pullSimplices_cover_and_vertices P (canonicalVertOrder P) (d - 1)
      (ExposedFace.ofFacet P F) hdim_F
  have hp_face : p.val ∈ (ExposedFace.ofFacet P F).carrier := hpF
  rw [hcov_F] at hp_face
  obtain ⟨σ_tup, hσ_tup, hp_hull⟩ := Set.mem_iUnion₂.mp hp_face
  let c : PullingCellType P := ⟨(F, σ_tup), hσ_tup⟩
  have hrange_eq :
      (Set.range fun k : Fin ((d - 1) + 1) ↦ (σ_tup k).1) =
        modelToFacetAffine P hd2 F '' Set.range (pullingCellSimplex P hd c).vertex := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      let i : Fin d := (finSubAddEquiv hd1).symm k
      refine ⟨(pullingCellSimplex P hd c).vertex i, ⟨i, rfl⟩, ?_⟩
      rw [modelToFacetAffine_apply, modelToFacet_pullingCellSimplex_vertex P hd c i]
      dsimp only [pullingCellVertex, c, i]
      rw [Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [modelToFacetAffine_apply, modelToFacet_pullingCellSimplex_vertex P hd c i]
      exact ⟨finSubAddEquiv hd1 i, rfl⟩
  rw [hrange_eq, ← AffineMap.image_convexHull] at hp_hull
  obtain ⟨y, hy_car, hy_eq⟩ := hp_hull
  rw [modelToFacetAffine_apply] at hy_eq
  obtain ⟨hval_y, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
    (modelToFacet_mem_facet_of_mem_carrier P hd c hy_car)
  refine Set.mem_iUnion.mpr ⟨c, y, hy_car, ?_⟩
  exact BoundaryPoint.val_injective (hval_y.trans hy_eq)

theorem pullingBaryWeight_consistent (hd : 3 ≤ d)
    {c₁ c₂ : PullingCellType P} {x₁ x₂ : Euc (d - 1)}
    (hx₁ : x₁ ∈ (pullingCellSimplex P hd c₁).carrier)
    (hx₂ : x₂ ∈ (pullingCellSimplex P hd c₂).carrier)
    (hchart : pullingCellChart P hd c₁ x₁ = pullingCellChart P hd c₂ x₂)
    (v : P.Vertex) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ pullingCellVertex P (by omega) c₁ i = v),
      baryCoord (pullingCellSimplex P hd c₁) i x₁) =
    (∑ j ∈ Finset.univ.filter (fun j ↦ pullingCellVertex P (by omega) c₂ j = v),
      baryCoord (pullingCellSimplex P hd c₂) j x₂) := by
  have hd1 : 1 ≤ d := by omega
  set e := finSubAddEquiv hd1
  set σ₁ := pullingCellSimplex P hd c₁
  set σ₂ := pullingCellSimplex P hd c₂
  obtain ⟨hval₁, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₁
    (modelToFacet_mem_facet_of_mem_carrier P hd c₁ hx₁)
  obtain ⟨hval₂, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₂
    (modelToFacet_mem_facet_of_mem_carrier P hd c₂ hx₂)
  have hval_eq : modelToFacet P (by omega) c₁.1.1 x₁ = modelToFacet P (by omega) c₂.1.1 x₂ :=
    hval₁.symm.trans ((congrArg BoundaryPoint.val hchart).trans hval₂)
  rw [modelToFacet_eq_baryComb P hd c₁ x₁, modelToFacet_eq_baryComb P hd c₂ x₂] at hval_eq
  let w₁ : Fin ((d - 1) + 1) → ℝ := fun k ↦ baryCoord σ₁ (e.symm k) x₁
  let w₂ : Fin ((d - 1) + 1) → ℝ := fun k ↦ baryCoord σ₂ (e.symm k) x₂
  have hw₁0 : ∀ k, 0 ≤ w₁ k := fun k ↦ (mem_carrier_iff_baryCoord_nonneg σ₁ x₁).mp hx₁ (e.symm k)
  have hw₂0 : ∀ k, 0 ≤ w₂ k := fun k ↦ (mem_carrier_iff_baryCoord_nonneg σ₂ x₂).mp hx₂ (e.symm k)
  have hw₁1 : ∑ k, w₁ k = 1 := by
    refine (Equiv.sum_comp e.symm fun i ↦ baryCoord σ₁ i x₁).trans (sum_baryCoord_eq_one σ₁ x₁)
  have hw₂1 : ∑ k, w₂ k = 1 := by
    refine (Equiv.sum_comp e.symm fun j ↦ baryCoord σ₂ j x₂).trans (sum_baryCoord_eq_one σ₂ x₂)
  have hcomb : (∑ k, w₁ k • (c₁.1.2 k).1) = ∑ k, w₂ k • (c₂.1.2 k).1 := by
    have hs₁ : (∑ k, w₁ k • (c₁.1.2 k).1) =
        ∑ i : Fin d, baryCoord σ₁ i x₁ • (pullingCellVertex P hd1 c₁ i).1 := by
      dsimp only [w₁, pullingCellVertex]
      exact Equiv.sum_comp e.symm fun i ↦ baryCoord σ₁ i x₁ • (c₁.1.2 (e i)).1
    have hs₂ : (∑ k, w₂ k • (c₂.1.2 k).1) =
        ∑ j : Fin d, baryCoord σ₂ j x₂ • (pullingCellVertex P hd1 c₂ j).1 := by
      dsimp only [w₂, pullingCellVertex]
      exact Equiv.sum_comp e.symm fun j ↦ baryCoord σ₂ j x₂ • (c₂.1.2 (e j)).1
    exact hs₁.trans (hval_eq.trans hs₂.symm)
  have hcon := pullSimplices_barycentric_consistent P (canonicalVertOrder P)
    ((d - 1) + (d - 1)) rfl
    (ExposedFace.ofFacet_dim P hd1 c₁.1.1)
    (ExposedFace.ofFacet_dim P hd1 c₂.1.1)
    c₁.2 c₂.2 hw₁0 hw₁1 hw₂0 hw₂1 hcomb v
  have hf₁ :
      (∑ i ∈ Finset.univ.filter (fun i ↦ pullingCellVertex P hd1 c₁ i = v), baryCoord σ₁ i x₁) =
        ∑ k ∈ Finset.univ.filter (fun k ↦ c₁.1.2 k = v), w₁ k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    exact Equiv.sum_comp e.symm fun i ↦ if c₁.1.2 (e i) = v then baryCoord σ₁ i x₁ else 0
  have hf₂ :
      (∑ j ∈ Finset.univ.filter (fun j ↦ pullingCellVertex P hd1 c₂ j = v), baryCoord σ₂ j x₂) =
        ∑ k ∈ Finset.univ.filter (fun k ↦ c₂.1.2 k = v), w₂ k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    exact Equiv.sum_comp e.symm fun j ↦ if c₂.1.2 (e j) = v then baryCoord σ₂ j x₂ else 0
  exact hf₁.trans (hcon.trans hf₂.symm)

theorem pullingOpenCell_pairwiseDisjoint (hd : 3 ≤ d) :
    Pairwise fun c₁ c₂ : PullingCellType P ↦
      Disjoint
        (pullingCellChart P hd c₁ '' (pullingCellSimplex P hd c₁).openCarrier)
        (pullingCellChart P hd c₂ '' (pullingCellSimplex P hd c₂).openCarrier) := by
  have hd1 : 1 ≤ d := by omega
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hchart⟩
  apply hne
  -- Step 1: Open-cell facet uniqueness forces `c₁.1.1 = c₂.1.1`:
  obtain ⟨_, hm₂⟩ := pullingCellChart_val_of_model_mem_facet P hd c₂
    (modelToFacet_mem_facet_of_mem_carrier P hd c₂
      ((pullingCellSimplex P hd c₂).openCarrier_subset_carrier hx₂))
  have hchart_val : (pullingCellChart P hd c₁ x₁).val ∈ c₂.1.1.carrier := by
    rwa [← hchart]
  have hF_eq : c₂.1.1 = c₁.1.1 := openCell_disjoint_other_facet P hd c₁ hx₁ hchart_val
  -- Step 2: Barycentric consistency forces `Set.range c₁.1.2 = Set.range c₂.1.2`:
  have hrange_v : Set.range c₁.1.2 = Set.range c₂.1.2 := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      set i := (finSubAddEquiv hd1).symm k
      have hi_v : pullingCellVertex P hd1 c₁ i = c₁.1.2 k := by
        dsimp only [pullingCellVertex, i]
        rw [Equiv.apply_symm_apply]
      have hpos₁ : 0 < baryCoord (pullingCellSimplex P hd c₁) i x₁ :=
        (mem_openCarrier_iff_baryCoord_pos (pullingCellSimplex P hd c₁) x₁).mp hx₁ i
      have hsum_pos :
          0 < ∑ j ∈ Finset.univ.filter (fun j ↦ pullingCellVertex P hd1 c₂ j = c₁.1.2 k),
            baryCoord (pullingCellSimplex P hd c₂) j x₂ := by
        rw [← pullingBaryWeight_consistent P hd
          ((pullingCellSimplex P hd c₁).openCarrier_subset_carrier hx₁)
          ((pullingCellSimplex P hd c₂).openCarrier_subset_carrier hx₂)
          hchart.symm (c₁.1.2 k)]
        refine lt_of_lt_of_le hpos₁ ?_
        exact Finset.single_le_sum
          (fun m _ ↦ (mem_carrier_iff_baryCoord_nonneg _ x₁).mp
            ((pullingCellSimplex P hd c₁).openCarrier_subset_carrier hx₁) m)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_v⟩)
      have hne_f : (Finset.univ.filter
          (fun j ↦ pullingCellVertex P hd1 c₂ j = c₁.1.2 k)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      obtain ⟨j, hj⟩ := hne_f
      exact ⟨finSubAddEquiv hd1 j, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨k, rfl⟩
      set j := (finSubAddEquiv hd1).symm k
      have hj_v : pullingCellVertex P hd1 c₂ j = c₂.1.2 k := by
        dsimp only [pullingCellVertex, j]
        rw [Equiv.apply_symm_apply]
      have hpos₂ : 0 < baryCoord (pullingCellSimplex P hd c₂) j x₂ :=
        (mem_openCarrier_iff_baryCoord_pos (pullingCellSimplex P hd c₂) x₂).mp hx₂ j
      have hsum_pos :
          0 < ∑ i ∈ Finset.univ.filter (fun i ↦ pullingCellVertex P hd1 c₁ i = c₂.1.2 k),
            baryCoord (pullingCellSimplex P hd c₁) i x₁ := by
        rw [pullingBaryWeight_consistent P hd
          ((pullingCellSimplex P hd c₁).openCarrier_subset_carrier hx₁)
          ((pullingCellSimplex P hd c₂).openCarrier_subset_carrier hx₂)
          hchart.symm (c₂.1.2 k)]
        refine lt_of_lt_of_le hpos₂ ?_
        exact Finset.single_le_sum
          (fun m _ ↦ (mem_carrier_iff_baryCoord_nonneg _ x₂).mp
            ((pullingCellSimplex P hd c₂).openCarrier_subset_carrier hx₂) m)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_v⟩)
      have hne_f : (Finset.univ.filter
          (fun i ↦ pullingCellVertex P hd1 c₁ i = c₂.1.2 k)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      obtain ⟨i, hi⟩ := hne_f
      exact ⟨finSubAddEquiv hd1 i, (Finset.mem_filter.mp hi).2⟩
  have hrange_ord :
      Set.range (canonicalVertOrder P ∘ c₁.1.2) = Set.range (canonicalVertOrder P ∘ c₂.1.2) := by
    rw [Set.range_comp, Set.range_comp, hrange_v]
  have hord_eq : canonicalVertOrder P ∘ c₁.1.2 = canonicalVertOrder P ∘ c₂.1.2 :=
    strictMono_eq_of_range_eq
      (pullingCell_basic P hd1 c₁).2.1
      (pullingCell_basic P hd1 c₂).2.1
      hrange_ord
  have htup_eq : c₁.1.2 = c₂.1.2 :=
    funext fun k ↦ (canonicalVertOrder P).injective (congrFun hord_eq k)
  exact Subtype.ext (Prod.ext hF_eq.symm htup_eq)

theorem pullingEdge_covered_ordered (hd : 3 ≤ d) {u v : P.Vertex}
    (hadj : P.oneSkeleton.Adj u v) (hlt : canonicalVertOrder P u < canonicalVertOrder P v) :
    ∃ (c : PullingCellType P) (i j : Fin d),
      i ≠ j ∧ pullingCellVertex P (by omega) c i = u ∧
        pullingCellVertex P (by omega) c j = v := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set vOrd := canonicalVertOrder P
  -- Build the `1`-dimensional exposed edge face `E`:
  let E : ExposedFace P := ⟨segment ℝ u.1 v.1, ⟨u.1, left_mem_segment ℝ u.1 v.1⟩, hadj.2⟩
  have hE_dim : E.dim = 1 := by
    apply le_antisymm
    · have hsub : vectorSpan ℝ (segment ℝ u.1 v.1) ≤ ℝ ∙ (v.1 - u.1) := by
        rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
          direction_affineSpan, vectorSpan_eq_span_vsub_set_left_ne ℝ (mem_insert u.1 {v.1}),
          Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        have hw_v : w = v.1 := Set.mem_singleton_iff.mp ((mem_insert_iff.mp hw.1).resolve_left hw.2)
        change u.1 -ᵥ w ∈ _
        have hneg : u.1 -ᵥ w = -(v.1 - u.1) := by rw [hw_v, vsub_eq_sub, neg_sub]
        rw [hneg]
        exact (ℝ ∙ (v.1 - u.1)).neg_mem (Submodule.mem_span_singleton_self _)
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_span_le_card {v.1 - u.1}).trans (by simp))
    · rw [ExposedFace.dim, Submodule.one_le_finrank_iff]
      intro hbot
      have hv_mem : v.1 -ᵥ u.1 ∈ vectorSpan ℝ E.carrier :=
        vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u.1 v.1) (left_mem_segment ℝ u.1 v.1)
      rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv_mem
      exact hadj.ne.symm (Subtype.ext hv_mem)
  obtain ⟨⟨τ, hτ⟩, _, _⟩ := pullSimplices_cover_and_vertices P vOrd 1 E hE_dim
  obtain ⟨hτ_mem, hτ_mono, _⟩ := pullSimplices_basic_props P vOrd 1 E hE_dim τ hτ
  have hτ_uv : ∀ k : Fin 2, τ k = u ∨ τ k = v := by
    intro k
    have hk_inter : (τ k).1 ∈ P.vertices ∩ segment ℝ u.1 v.1 := ⟨(τ k).2, hτ_mem k⟩
    rw [P.vertices_inter_edge hadj] at hk_inter
    rcases hk_inter with h_u | h_v
    · exact Or.inl (Subtype.ext h_u)
    · exact Or.inr (Subtype.ext h_v)
  have h01 : vOrd (τ 0) < vOrd (τ 1) := hτ_mono (by decide : (0 : Fin 2) < 1)
  have hτ0 : τ 0 = u := by
    rcases hτ_uv 0 with h0_u | h0_v
    · exact h0_u
    · rcases hτ_uv 1 with h1_u | h1_v
      · rw [h0_v, h1_u] at h01
        exact absurd (hlt.trans h01) (lt_irrefl _)
      · rw [h0_v, h1_v] at h01
        exact absurd h01 (lt_irrefl _)
  have hτ1 : τ 1 = v := by
    rcases hτ_uv 1 with h1_u | h1_v
    · rw [hτ0, h1_u] at h01
      exact absurd h01 (lt_irrefl _)
    · exact h1_v
  -- Compare at the edge midpoint `m = (1/2) • u.1 + (1/2) • v.1`:
  let m_euc : Euc d := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hm_seg : m_euc ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, rfl⟩
  let m_bp : BoundaryPoint P := ⟨m_euc, P.edge_subset_frontier hd2 hadj hm_seg⟩
  have hm_cov : m_bp ∈ ⋃ c : PullingCellType P,
      pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier := by
    rw [pullingClosedCell_cover P hd]
    exact Set.mem_univ m_bp
  obtain ⟨c, y, hy_car, hy_eq⟩ := Set.mem_iUnion.mp hm_cov
  obtain ⟨hval_y, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
    (modelToFacet_mem_facet_of_mem_carrier P hd c hy_car)
  have hm_comb_c :
      ∑ i : Fin d, baryCoord (pullingCellSimplex P hd c) i y •
        (pullingCellVertex P hd1 c i).1 = m_euc := by
    rw [← modelToFacet_eq_baryComb P hd c y, ← hval_y, hy_eq]
  set e := finSubAddEquiv hd1
  let w_E : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let w_c : Fin ((d - 1) + 1) → ℝ :=
    fun k ↦ baryCoord (pullingCellSimplex P hd c) (e.symm k) y
  have hw_c0 : ∀ k, 0 ≤ w_c k :=
    fun k ↦ (mem_carrier_iff_baryCoord_nonneg _ y).mp hy_car (e.symm k)
  have hw_c1 : ∑ k, w_c k = 1 :=
    (Equiv.sum_comp e.symm fun i ↦ baryCoord (pullingCellSimplex P hd c) i y).trans
      (sum_baryCoord_eq_one _ y)
  have hcomb_eq : (∑ k : Fin 2, w_E k • (τ k).1) = ∑ k, w_c k • (c.1.2 k).1 := by
    have hlhs : (∑ k : Fin 2, w_E k • (τ k).1) = m_euc := by
      rw [Fin.sum_univ_two, hτ0, hτ1]
    have hrhs : (∑ k, w_c k • (c.1.2 k).1) = m_euc := by
      have hs : (∑ k, w_c k • (c.1.2 k).1) =
          ∑ i : Fin d, baryCoord (pullingCellSimplex P hd c) i y •
            (pullingCellVertex P hd1 c i).1 := by
        dsimp only [w_c, pullingCellVertex]
        exact Equiv.sum_comp e.symm fun i ↦ baryCoord _ i y • (c.1.2 (e i)).1
      exact hs.trans hm_comb_c
    exact hlhs.trans hrhs.symm
  have hw_E1 : ∑ k : Fin 2, w_E k = 1 := by simp [w_E]
  have hcon_u := pullSimplices_barycentric_consistent P vOrd (1 + (d - 1)) rfl
    hE_dim (ExposedFace.ofFacet_dim P hd1 c.1.1) hτ c.2
    (fun _ ↦ by positivity) hw_E1 hw_c0 hw_c1 hcomb_eq u
  have hcon_v := pullSimplices_barycentric_consistent P vOrd (1 + (d - 1)) rfl
    hE_dim (ExposedFace.ofFacet_dim P hd1 c.1.1) hτ c.2
    (fun _ ↦ by positivity) hw_E1 hw_c0 hw_c1 hcomb_eq v
  have hu_pos : 0 < ∑ k ∈ Finset.univ.filter (fun k ↦ c.1.2 k = u), w_c k := by
    rw [← hcon_u, Finset.sum_filter, Fin.sum_univ_two, hτ0, hτ1]
    simp [hadj.ne.symm, w_E]
  have hv_pos : 0 < ∑ k ∈ Finset.univ.filter (fun k ↦ c.1.2 k = v), w_c k := by
    rw [← hcon_v, Finset.sum_filter, Fin.sum_univ_two, hτ0, hτ1]
    simp [hadj.ne, w_E]
  have hu_ne : (Finset.univ.filter (fun k ↦ c.1.2 k = u)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hu_pos
    exact lt_irrefl 0 hu_pos
  have hv_ne : (Finset.univ.filter (fun k ↦ c.1.2 k = v)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hv_pos
    exact lt_irrefl 0 hv_pos
  obtain ⟨k_u, hk_u⟩ := hu_ne
  obtain ⟨k_v, hk_v⟩ := hv_ne
  let i : Fin d := e.symm k_u
  let j : Fin d := e.symm k_v
  have hi_eq : pullingCellVertex P hd1 c i = u := by
    dsimp only [pullingCellVertex, i]
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hk_u).2
  have hj_eq : pullingCellVertex P hd1 c j = v := by
    dsimp only [pullingCellVertex, j]
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hk_v).2
  have hij : i ≠ j := fun h ↦ hadj.ne (hi_eq.symm.trans ((congrArg _ h).trans hj_eq))
  exact ⟨c, i, j, hij, hi_eq, hj_eq⟩

/-- Underlying `IntrinsicDeltaComplex P` of `canonicalPullingTriangulation P hd`. -/
def canonicalPullingIntrinsicDeltaComplex (hd : 3 ≤ d) : IntrinsicDeltaComplex P where
  three_le_dim := hd
  Cell := PullingCellType P
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell_nonempty := pullingCellType_nonempty P hd
  simplex := pullingCellSimplex P hd
  cellVertex := pullingCellVertex P (one_le_of_three_le hd)
  vertex_surjective v := by
    have hd1 : 1 ≤ d := one_le_of_three_le hd
    have hv_fr : v.1 ∈ frontier P.carrier := P.vertex_mem_frontier hd1 v
    rw [P.frontier_eq_biUnion_facets] at hv_fr
    obtain ⟨F, _, hvF⟩ := Set.mem_iUnion₂.mp hv_fr
    have hdim_F : (ExposedFace.ofFacet P F).dim = d - 1 := ExposedFace.ofFacet_dim P hd1 F
    obtain ⟨_, _, hverts_F⟩ :=
      pullSimplices_cover_and_vertices P (canonicalVertOrder P) (d - 1)
        (ExposedFace.ofFacet P F) hdim_F
    obtain ⟨σ, hσ, k, rfl⟩ := hverts_F v hvF
    refine ⟨⟨(F, σ), hσ⟩, (finSubAddEquiv hd1).symm k, ?_⟩
    dsimp only [pullingCellVertex]
    rw [Equiv.apply_symm_apply]
  chart := pullingCellChart P hd
  continuousOn_chart c := (lipschitzOnWith_pullingCellChart P hd c).continuousOn
  chart_vertex c i := by
    obtain ⟨hval, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
      (modelToFacet_mem_facet_of_mem_carrier P hd c
        ((pullingCellSimplex P hd c).vertex_mem_carrier i))
    exact BoundaryPoint.val_injective
      (hval.trans (modelToFacet_pullingCellSimplex_vertex P hd c i))
  isOpen_openCell c := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨r, hr, hball_sub, _, hsurj⟩ := pullingCellChart_localIsometry_open P hd c hx₀
    exact ⟨r, hr, hsurj.trans (Set.image_mono hball_sub)⟩
  injOn_openCell c x₁ hx₁ x₂ hx₂ heq := by
    have hd_zero : dist x₁ x₂ = 0 := by
      rw [dist_eq_norm,
        ← dist_pullingCellChart_eq_norm_of_model_mem_facet P hd c
          (modelToFacet_mem_facet_of_mem_carrier P hd c
            ((pullingCellSimplex P hd c).openCarrier_subset_carrier hx₁))
          (modelToFacet_mem_facet_of_mem_carrier P hd c
            ((pullingCellSimplex P hd c).openCarrier_subset_carrier hx₂)),
        heq, dist_self]
    exact eq_of_dist_eq_zero hd_zero
  openCell_pairwiseDisjoint := pullingOpenCell_pairwiseDisjoint P hd
  closedCell_cover := pullingClosedCell_cover P hd
  skeleton_null := by
    have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
      rwa [finrank_euclideanSpace_fin] at h
    have hsub :
        (Set.univ \ ⋃ c : PullingCellType P,
          pullingCellChart P hd c '' (pullingCellSimplex P hd c).openCarrier) ⊆
          ⋃ c : PullingCellType P,
            pullingCellChart P hd c ''
              ((pullingCellSimplex P hd c).carrier \ (pullingCellSimplex P hd c).openCarrier) := by
      rintro p ⟨_, hp_not⟩
      have hp_cov : p ∈ ⋃ c : PullingCellType P,
          pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier := by
        rw [pullingClosedCell_cover P hd]
        exact Set.mem_univ p
      obtain ⟨c, y, hy_car, rfl⟩ := Set.mem_iUnion.mp hp_cov
      have hy_not : y ∉ (pullingCellSimplex P hd c).openCarrier := fun hy_op ↦
        hp_not (Set.mem_iUnion.mpr ⟨c, y, hy_op, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨c, y, ⟨hy_car, hy_not⟩, rfl⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
    refine (measure_iUnion_le _).trans ?_
    have h0 : ∀ c : PullingCellType P,
        boundaryHausdorffMeasure P
          (pullingCellChart P hd c ''
            ((pullingCellSimplex P hd c).carrier \
              (pullingCellSimplex P hd c).openCarrier)) = 0 := by
      intro c
      set B := (pullingCellSimplex P hd c).carrier \ (pullingCellSimplex P hd c).openCarrier
      have hlip_B : LipschitzOnWith 1 (pullingCellChart P hd c) B :=
        (lipschitzOnWith_pullingCellChart P hd c).mono Set.sdiff_subset
      have hle := hlip_B.euclideanHausdorffMeasure_image_le (d - 1)
      have hle' : boundaryHausdorffMeasure P (pullingCellChart P hd c '' B) ≤
          (volume : Measure (Euc (d - 1))) B := by
        simpa [boundaryHausdorffMeasure, hvol_euc] using hle
      exact nonpos_iff_eq_zero.mp
        (hle'.trans_eq (pullingCellSimplex P hd c).volume_carrier_sdiff_openCarrier)
    simp [h0]
  baryWeight_consistent hx₁ hx₂ hchart v :=
    pullingBaryWeight_consistent P hd hx₁ hx₂ hchart v
  chart_localIsometry_open c x₀ hx₀ := pullingCellChart_localIsometry_open P hd c hx₀
  local_radial_subisometry p := by
    let C : PullingCellType P → Set (BoundaryPoint P) := fun c ↦
      pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier
    have hC_closed : ∀ c : PullingCellType P, IsClosed (C c) := fun c ↦
      ((pullingCellSimplex P hd c).isCompact_carrier.image_of_continuousOn
        (lipschitzOnWith_pullingCellChart P hd c).continuousOn).isClosed
    let bad : Finset (PullingCellType P) := Finset.univ.filter fun c ↦ p ∉ C c
    let K_bad : Set (BoundaryPoint P) := ⋃ c ∈ bad, C c
    have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun c _ ↦ hC_closed c
    have hp_compl : p ∈ K_badᶜ := by
      simp only [K_bad, mem_compl_iff, mem_iUnion, not_exists]
      intro c hc hpC
      exact (Finset.mem_filter.mp hc).2 hpC
    obtain ⟨r_p, hr_p, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl p hp_compl
    refine ⟨r_p, hr_p, fun z hz ↦ ?_⟩
    have hz_cov : z ∈ ⋃ c : PullingCellType P, C c := by
      dsimp only [C]
      rw [pullingClosedCell_cover P hd]
      exact Set.mem_univ z
    obtain ⟨c, x_z, hx_z, hchart_z⟩ := Set.mem_iUnion.mp hz_cov
    have hp_C : p ∈ C c := by
      by_contra hp_not
      have hc_bad : c ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp_not⟩
      exact hball hz (Set.mem_iUnion₂.mpr ⟨c, hc_bad, x_z, hx_z, hchart_z⟩)
    obtain ⟨x_p, hx_p, hchart_p⟩ := hp_C
    refine ⟨c, x_p, x_z, hx_p, hx_z, hchart_p, hchart_z, ?_⟩
    rw [norm_sub_rev,
      ← dist_pullingCellChart_eq_norm_of_model_mem_facet P hd c
        (modelToFacet_mem_facet_of_mem_carrier P hd c hx_p)
        (modelToFacet_mem_facet_of_mem_carrier P hd c hx_z),
      hchart_p, hchart_z]

/-- Canonical vertex-preserving pulling triangulation of `P` (`3 ≤ d`) induced by
`canonicalVertOrder P`. -/
def canonicalPullingTriangulation (hd : 3 ≤ d) : PullingTriangulation P :=
  PullingTriangulation.mk
    (canonicalPullingIntrinsicDeltaComplex P hd)
    (fun c ↦ c.1.1)
    (fun c i ↦ by
      have hd1 : 1 ≤ d := one_le_of_three_le hd
      exact (c.1.1.mem_vertices_iff _).mpr ((pullingCell_basic P hd1 c).1 i))
    (fun c F' hF' ↦ by
      have hd1 : 1 ≤ d := one_le_of_three_le hd
      exact pullingCellFacet_unique P hd1 c F'
        (fun i ↦ (F'.mem_vertices_iff _).mp (hF' i)))
    (fun c ↦ by
      rintro _ ⟨y, hy, rfl⟩
      exact (pullingCellChart_val_of_model_mem_facet P hd c
        (modelToFacet_mem_facet_of_mem_carrier P hd c hy)).2)
    (fun c i j hij ↦ by
      have hd1 : 1 ≤ d := one_le_of_three_le hd
      exact (pullingCell_basic P hd1 c).2.2.1.injective (congrArg (canonicalVertOrder P) hij))
    (fun {u v} hadj ↦ by
      rcases lt_trichotomy (canonicalVertOrder P u) (canonicalVertOrder P v) with hlt | heq | hgt
      · exact pullingEdge_covered_ordered P hd hadj hlt
      · exact absurd ((canonicalVertOrder P).injective heq) hadj.ne
      · obtain ⟨c, j, i, hji, hcj, hci⟩ := pullingEdge_covered_ordered P hd hadj.symm hgt
        exact ⟨c, i, j, hji.symm, hci, hcj⟩)
    (fun hSimp F ↦ by
      have hd1 : 1 ≤ d := one_le_of_three_le hd
      set vOrd := canonicalVertOrder P
      have hdim_F : (ExposedFace.ofFacet P F).dim = d - 1 := ExposedFace.ofFacet_dim P hd1 F
      obtain ⟨⟨σ₀, hσ₀⟩, _, _⟩ :=
        pullSimplices_cover_and_vertices P vOrd (d - 1) (ExposedFace.ofFacet P F) hdim_F
      let c₀ : PullingCellType P := ⟨(F, σ₀), hσ₀⟩
      have hc₀_mem : c₀ ∈ Finset.univ.filter (fun c : PullingCellType P ↦ c.1.1 = F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, rfl⟩
      have hsub_sing : Finset.univ.filter (fun c : PullingCellType P ↦ c.1.1 = F) ⊆ {c₀} := by
        intro c hc
        have hcF : c.1.1 = F := (Finset.mem_filter.mp hc).2
        have hcard_F : F.vertices.card = (d - 1) + 1 := by
          rw [Nat.sub_add_cancel hd1]
          exact hSimp.facet_card_eq F
        have himg_eq : ∀ (c' : PullingCellType P), c'.1.1 = F →
            Finset.univ.image c'.1.2 = F.vertices := by
          intro c' hc'F
          obtain ⟨hmem_c', hmono_c', _, _⟩ := pullingCell_basic P hd1 c'
          have hinj : Function.Injective c'.1.2 := fun a b hab ↦
            hmono_c'.injective (congrArg vOrd hab)
          have hsub_F : Finset.univ.image c'.1.2 ⊆ F.vertices := by
            rintro _ himg
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
            rw [F.mem_vertices_iff, ← hc'F]
            have hmem_k := hmem_c' ((finSubAddEquiv hd1).symm k)
            dsimp only [pullingCellVertex] at hmem_k
            rwa [Equiv.apply_symm_apply] at hmem_k
          refine Finset.eq_of_subset_of_card_le hsub_F ?_
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard_F]
        have hr_v : Set.range c.1.2 = Set.range c₀.1.2 := by
          have h1 : (Set.range c.1.2 : Set P.Vertex) =
              ((Finset.univ.image c.1.2 : Finset _) : Set _) := by simp
          have h2 : (Set.range c₀.1.2 : Set P.Vertex) =
              ((Finset.univ.image c₀.1.2 : Finset _) : Set _) := by simp
          rw [h1, h2, himg_eq c hcF, himg_eq c₀ rfl]
        have hord_eq : vOrd ∘ c.1.2 = vOrd ∘ c₀.1.2 :=
          strictMono_eq_of_range_eq
            (pullingCell_basic P hd1 c).2.1
            (pullingCell_basic P hd1 c₀).2.1
            (by rw [Set.range_comp, Set.range_comp, hr_v])
        have htup_eq : c.1.2 = c₀.1.2 := funext fun k ↦ vOrd.injective (congrFun hord_eq k)
        exact Finset.mem_singleton.mpr (Subtype.ext (Prod.ext hcF htup_eq))
      have heq_sing : Finset.univ.filter (fun c : PullingCellType P ↦ c.1.1 = F) = {c₀} :=
        Finset.Subset.antisymm hsub_sing (Finset.singleton_subset_iff.mpr hc₀_mem)
      change (Finset.univ.filter (fun c : PullingCellType P ↦ c.1.1 = F)).card = 1
      rw [heq_sing, Finset.card_singleton])

end Construction3Le

/-- **Unconditional Existence of Vertex-Preserving Pulling Triangulations
(`exists_pullingTriangulation`)**: every full-dimensional convex $d$-polytope `P` (`3 ≤ d`) admits
a vertex-preserving geodesic pulling triangulation `T : PullingTriangulation P` whose underlying
`T.toIntrinsicDeltaComplex` is a valid `IntrinsicDeltaComplex P`, with each $(d - 1)$-simplex
contained in a unique facet, injective simplex vertex maps, full $1$-skeleton edge coverage, and
one simplex per facet whenever `IsSimplicialPolytope P`. -/
theorem exists_pullingTriangulation {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    Nonempty (PullingTriangulation P) :=
  ⟨canonicalPullingTriangulation P hd⟩

end RoughRicciPolytopes

end
