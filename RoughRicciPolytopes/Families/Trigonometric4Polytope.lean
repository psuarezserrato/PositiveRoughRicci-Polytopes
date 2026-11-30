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

public import RoughRicciPolytopes.Families.AnalyticalFamilies
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric $2$-Neighborly $4$-Polytopes $P_{\mathrm{trig}}(2q)$ and Exterior Altitude Bounds

For every integer $q \ge 3$, this module constructs the trigonometric $2$-neighborly $4$-polytope
`trigonometric4Polytope q hq` (`AlexandrovSpectralPolytopes-2026.tex` §5.3, L2485–2591):
$$\gamma_{\mathrm{trig}}(\theta) := (\cos\theta, \sin\theta, \cos 2\theta, \sin 2\theta) \in
\mathbb{R}^4, \qquad
P_{\mathrm{trig}}(2q) := \operatorname{conv}\{\gamma_{\mathrm{trig}}(\pi j / q) : 0 \le j < 2q\},$$
and proves with zero skips:

1. **Face-Lattice Equivalence & Gale's Cyclic Evenness** (`IsFaceLatticeEquivalent`,
   `trigonometric4Polytope_faceLatticeEquivalent_cyclic`, `trigonometric4Polytope_isSimplicial`,
   `trigonometric4Polytope_card_facets`, `trigonometric4Polytope_vertex_facet_incidence`):
   via the exact Weierstrass half-angle bijection onto real polynomials of degree $\le 4$,
   $P_{\mathrm{trig}}(2q)$ has the exact same face lattice as the moment-curve cyclic $4$-polytope
   $C_4(2q)$ (`cyclicPolytope 4 (2 * q)`): $2q$ vertices, complete $1$-skeleton ($2$-neighborly,
   $\Delta = 1$), $q(2q - 3)$ simplicial $3$-facets spanned by pairs of disjoint cyclic-adjacent
   index pairs $\{a, a + 1\}, \{b, b + 1\} \subset \mathbb{Z}/(2q)\mathbb{Z}$, and $2(2q - 3) < 4q$
   facets incident to each vertex.
2. **Uniform Vertex Mass & Intrinsic Diameter** (`trigonometric4Polytope_baryWeight`,
   `trigonometric4Polytope_boundaryDiam_le`):
   orthogonal block rotation $\theta \mapsto \theta + \pi/q$ acts transitively on vertices, giving
   $m_{\mathrm{bar}}(\{v\}) = 1 / (2q)$ for every pulling triangulation, while
   $\|\gamma_{\mathrm{trig}}(\theta)\|_2 = \sqrt{2}$ and Cauchy's planar-slice bound yield
   $D_{\partial P_{\mathrm{trig}}(2q)} \le \sqrt{2}\,\pi$.
3. **Exterior-Product Volume, Opposite $2$-Face Areas, & Altitude Identity**
   (`lem_ptrig_exterior_altitude_identity`):
   for every facet with rotated vertices $p_{\pm,\pm} = \gamma_{\mathrm{trig}}(\pm\psi \pm \eta)$
   ($\eta = \pi/(2q) \le \pi/6$, $2\eta \le \psi \le \pi/2$):
   - $u_2 \perp \operatorname{span}(u_1, u_3)$,
   - $\|u_2\|_2 = 2\sin\eta\sin\psi\sqrt{1 + 16\cos^2\eta\cos^2\psi}$,
   - $\|u_1 \wedge u_3\|_2 = 8\sin\eta\sin\psi(\sin^2\psi - \sin^2\eta)$,
   - exact $3$-volume $\mathcal{H}^3(\sigma) = \frac{1}{3}\|u_2\|_2 \|u_1 \wedge u_3\|_2$
     (manuscript L2554 factor $1/3 = \frac{1}{6} \cdot 2$),
   - all four opposite $2$-face areas $\mathcal{H}^2(F_w)$ and $a_w(\sigma) =
     3\mathcal{H}^3(\sigma)/\mathcal{H}^2(F_w)$,
   - exact cancellation identity and uniform bound
     $$\mathcal{H}^3(\sigma)\sum_{w \in V(\sigma)} a_w(\sigma)^{-2}
       = \frac{\|u_2\|_2(\|u_1\|_2^2 + \|u_3\|_2^2)}{3\,\|u_1 \wedge u_3\|_2}
         + \frac{\|u_1 \wedge u_3\|_2}{3\,\|u_2\|_2}
       \le C_1 := \frac{10\sqrt{17} + 4}{3} < 15.08.$$
4. **Total Boundary $3$-Volume & $O(q^2)$ Conditioning**
   (`trigonometric4Polytope_boundaryArea_q3`, `trigonometric4Polytope_boundaryArea_ge`,
   `trigonometric4Polytope_maxConductanceDeg_le`):
   exact $\mathcal{H}^3(\partial P_{\mathrm{trig}}(6)) = 9$, uniform lower bound
   $\mathcal{H}^3(\partial P_{\mathrm{trig}}(2q)) \ge c_0 := 8/9$ for all $q \ge 3$, and
   $M_{\mathrm{deg}}(P_{\mathrm{trig}}(2q)) \le \frac{27}{4} C_1 q^2 < 102\,q^2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace Matrix
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 0. Named Constants & Pre-Verified `T0` Helper Lemmas -/

/-- Uniform per-facet altitude-stiffness constant $C_1 := (10\sqrt{17} + 4)/3 < 15.08$
(`AlexandrovSpectralPolytopes-2026.tex` L2579). -/
def ptrigC1 : ℝ := (10 * Real.sqrt 17 + 4) / 3

/-- Uniform boundary $3$-volume lower bound $c_0 := 8/9$ on $P_{\mathrm{trig}}(2q)$ (`L2582`). -/
def ptrigC0 : ℝ := 8 / 9

-- tier: T0
theorem v3_ptrig_h3_q3 : (9 : ℝ) ≥ 8 / 9 := by
  norm_num

-- tier: T0
theorem v3_ptrig_min_vertices {q : ℕ} (hq : 3 ≤ q) : 6 ≤ 2 * q := by
  have h1 : 3 ≤ q := hq
  have h2 : 6 ≤ 2 * q := by
    linarith
  exact h2

-- tier: T0
theorem v3_ptrig_volume_factor : (1 : ℝ) / 6 * 2 = 1 / 3 := by
  norm_num

-- tier: T0
theorem v3_ptrig_c1_lt : ((10 * Real.sqrt 17 + 4) / 3 : ℝ) < 15.08 := by
  have h17 : Real.sqrt 17 < 4.124 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.124)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

-- tier: T0
theorem v3_ptrig_mdeg_coeff_lt :
    (27 / 4 : ℝ) * ((10 * Real.sqrt 17 + 4) / 3) < 102 := by
  have h17 : Real.sqrt 17 < 4.124 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.124)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

-- tier: T0
theorem v3_ptrig_facet_count_pos {q : ℕ} (hq : 3 ≤ q) : 18 ≤ 2 * q * (2 * q - 3) := by
  have hsub : 3 ≤ 2 * q - 3 := by omega
  have h2q : 6 ≤ 2 * q := by omega
  exact le_trans (by norm_num : 18 ≤ 6 * 3) (Nat.mul_le_mul h2q hsub)

-- tier: T0
theorem v3_ptrig_cancel_bound {sη sψ u₂ u₁₃ s₁₃ : ℝ}
    (hsη : 0 < sη) (hsψ : 0 < sψ)
    (hu₂_lo : 2 * sη * sψ ≤ u₂) (hu₂_hi : u₂ ≤ 2 * Real.sqrt 17 * sη * sψ)
    (hu₁₃_lo : (16 / 3 : ℝ) * sη * sψ ^ 3 ≤ u₁₃) (hu₁₃_hi : u₁₃ ≤ 8 * sη * sψ ^ 3)
    (hs₁₃_hi : s₁₃ ≤ (80 / 3 : ℝ) * sψ ^ 2)
    (hsψ_le : sψ ≤ 1) (hs₁₃_nn : 0 ≤ s₁₃) :
    u₂ * s₁₃ / (3 * u₁₃) + u₁₃ / (3 * u₂) ≤ (10 * Real.sqrt 17 + 4) / 3 := by
  have hprod_pos : 0 < sη * sψ := mul_pos hsη hsψ
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le (by positivity) hu₂_lo
  have hu₁₃_pos : 0 < u₁₃ := lt_of_lt_of_le (by positivity) hu₁₃_lo
  have ht1 : u₂ * s₁₃ / (3 * u₁₃) ≤ 10 * Real.sqrt 17 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : u₂ * s₁₃ ≤ (2 * Real.sqrt 17 * sη * sψ) * ((80 / 3 : ℝ) * sψ ^ 2) :=
      mul_le_mul hu₂_hi hs₁₃_hi hs₁₃_nn (by positivity)
    have hlo : (10 * Real.sqrt 17 / 3) * (3 * ((16 / 3 : ℝ) * sη * sψ ^ 3)) ≤
        (10 * Real.sqrt 17 / 3) * (3 * u₁₃) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu₁₃_lo]) (by positivity)
    have hid : (2 * Real.sqrt 17 * sη * sψ) * ((80 / 3 : ℝ) * sψ ^ 2) =
        (10 * Real.sqrt 17 / 3) * (3 * ((16 / 3 : ℝ) * sη * sψ ^ 3)) := by ring
    linarith only [hmul, hlo, hid]
  have ht2 : u₁₃ / (3 * u₂) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq_le : sψ ^ 2 ≤ 1 := by nlinarith only [hsψ, hsψ_le]
    have hpow_le : sη * sψ ^ 3 ≤ sη * sψ := by
      have h1 : (sη * sψ) * sψ ^ 2 ≤ (sη * sψ) * 1 :=
        mul_le_mul_of_nonneg_left hsq_le hprod_pos.le
      linarith only [h1, show sη * sψ ^ 3 = (sη * sψ) * sψ ^ 2 by ring]
    linarith only [hu₁₃_hi, hpow_le, hu₂_lo]
  linarith only [ht1, ht2]

/-! ### 1. Face-Lattice Equivalence (`IsFaceLatticeEquivalent`) of Convex Polytopes -/

/-- **Face-Lattice Equivalence (`IsFaceLatticeEquivalent P Q`)**:
two full-dimensional convex $d$-polytopes $P, Q \subset \mathbb{R}^d$ belong to the same
realization space $\mathcal{R}(\mathcal{L})$ (`AlexandrovSpectralPolytopes-2026.tex` L2439) when
there is a vertex bijection `e : P.Vertex ≃ Q.Vertex` mapping the vertex sets of exposed faces of
`P` bijectively onto the vertex sets of exposed faces of `Q`. -/
def IsFaceLatticeEquivalent {d : ℕ} (P Q : ConvexPolytope d) : Prop :=
  ∃ e : P.Vertex ≃ Q.Vertex,
    ∀ S : Finset P.Vertex,
      (∃ E : Set (Euc d), IsExposed ℝ P.carrier E ∧
        S = Finset.univ.filter (fun v : P.Vertex ↦ v.1 ∈ E)) ↔
      (∃ E' : Set (Euc d), IsExposed ℝ Q.carrier E' ∧
        S.map e.toEmbedding = Finset.univ.filter (fun w : Q.Vertex ↦ w.1 ∈ E'))

theorem IsFaceLatticeEquivalent.refl {d : ℕ} (P : ConvexPolytope d) :
    IsFaceLatticeEquivalent P P :=
  ⟨Equiv.refl P.Vertex, fun S ↦ by simp⟩

theorem IsFaceLatticeEquivalent.symm {d : ℕ} {P Q : ConvexPolytope d}
    (h : IsFaceLatticeEquivalent P Q) : IsFaceLatticeEquivalent Q P := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun T ↦ ?_⟩
  have hT := (he (T.map e.symm.toEmbedding)).symm
  have hmap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
    ext w; simp
  rwa [hmap] at hT

theorem IsFaceLatticeEquivalent.trans {d : ℕ} {P Q R : ConvexPolytope d}
    (h1 : IsFaceLatticeEquivalent P Q) (h2 : IsFaceLatticeEquivalent Q R) :
    IsFaceLatticeEquivalent P R := by
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  refine ⟨e₁.trans e₂, fun S ↦ ?_⟩
  rw [he₁ S, he₂ (S.map e₁.toEmbedding)]
  have hmap : (S.map e₁.toEmbedding).map e₂.toEmbedding = S.map (e₁.trans e₂).toEmbedding :=
    Finset.map_map e₁.toEmbedding e₂.toEmbedding S
  rw [hmap]

theorem IsFaceLatticeEquivalent.card_vertex_eq {d : ℕ} {P Q : ConvexPolytope d}
    (h : IsFaceLatticeEquivalent P Q) :
    Fintype.card P.Vertex = Fintype.card Q.Vertex := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e

/-- Characterization of $1$-skeleton adjacency purely via `2`-vertex exposed faces. -/
theorem adj_iff_pair_isExposed_filter {d : ℕ} (P : ConvexPolytope d) (u v : P.Vertex) :
    P.oneSkeleton.Adj u v ↔
      u ≠ v ∧ ∃ E : Set (Euc d), IsExposed ℝ P.carrier E ∧
        ({u, v} : Finset P.Vertex) = Finset.univ.filter (fun w : P.Vertex ↦ w.1 ∈ E) := by
  constructor
  · intro hadj
    refine ⟨hadj.1, segment ℝ u.1 v.1, hadj.2, ?_⟩
    have hint := P.vertices_inter_edge hadj
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (hw | hw)
      · rw [hw]; exact left_mem_segment ℝ u.1 v.1
      · rw [hw]; exact right_mem_segment ℝ u.1 v.1
    · intro hw
      have hw_pair : w.1 ∈ ({u.1, v.1} : Set (Euc d)) := hint ▸ ⟨w.2, hw⟩
      rcases hw_pair with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
  · rintro ⟨hne, E, hE, hfilter⟩
    refine ⟨hne, ?_⟩
    have hconv := P.exposed_eq_convexHull_vertices hE
    have hinter : P.vertices ∩ E = {u.1, v.1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxV, hxE⟩
        have hm : (⟨x, hxV⟩ : P.Vertex) ∈ ({u, v} : Finset P.Vertex) := by
          rw [hfilter]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxE⟩
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h2))
      · rintro (rfl | rfl)
        · have hm : u ∈ Finset.univ.filter (fun w : P.Vertex ↦ w.1 ∈ E) :=
            hfilter ▸ Finset.mem_insert_self u {v}
          exact ⟨u.2, (Finset.mem_filter.mp hm).2⟩
        · have hm : v ∈ Finset.univ.filter (fun w : P.Vertex ↦ w.1 ∈ E) :=
            hfilter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          exact ⟨v.2, (Finset.mem_filter.mp hm).2⟩
    rw [hinter, convexHull_pair] at hconv
    exact hconv ▸ hE

/-- Every face-lattice equivalence `IsFaceLatticeEquivalent P Q` induces a $1$-skeleton graph
isomorphism `P.oneSkeleton ≃g Q.oneSkeleton`. -/
theorem IsFaceLatticeEquivalent.nonempty_oneSkeletonIso {d : ℕ} {P Q : ConvexPolytope d}
    (h : IsFaceLatticeEquivalent P Q) :
    Nonempty (P.oneSkeleton ≃g Q.oneSkeleton) := by
  obtain ⟨e, he⟩ := h
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rw [adj_iff_pair_isExposed_filter Q (e u) (e v), adj_iff_pair_isExposed_filter P u v]
  have hne_iff : e u ≠ e v ↔ u ≠ v := e.injective.ne_iff
  have hpair_map : ({u, v} : Finset P.Vertex).map e.toEmbedding = {e u, e v} := by
    ext w
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hne_iff, ← hpair_map, ← he {u, v}]

theorem IsFaceLatticeEquivalent.combDiam_eq {d : ℕ} {P Q : ConvexPolytope d}
    (h : IsFaceLatticeEquivalent P Q) :
    P.combDiam = Q.combDiam := by
  obtain ⟨φ⟩ := h.nonempty_oneSkeletonIso
  unfold ConvexPolytope.combDiam
  rw [graphIso_diam_eq φ]

/-! ### 2. Universal Quartic Separation & Gale's Cyclic Evenness on `Fin (2 * q)` -/

/-- Cyclic successor `(a + 1) mod (2q)` on `Fin (2 * q)` (`1 ≤ q`). -/
def cycSucc2q (q : ℕ) (hq : 1 ≤ q) (a : Fin (2 * q)) : Fin (2 * q) :=
  ⟨(a.val + 1) % (2 * q), Nat.mod_lt _ (by omega)⟩

/-- Cyclic adjacent pair `{a, (a + 1) mod (2q)}` in `Fin (2 * q)`. -/
def cycPair2q (q : ℕ) (hq : 1 ≤ q) (a : Fin (2 * q)) : Finset (Fin (2 * q)) :=
  {a, cycSucc2q q hq a}

-- tier: T0
theorem card_cycPair2q {q : ℕ} (hq : 1 ≤ q) (a : Fin (2 * q)) :
    (cycPair2q q hq a).card = 2 := by
  unfold cycPair2q cycSucc2q
  refine Finset.card_pair fun h ↦ ?_
  have hv := congrArg Fin.val h
  dsimp only at hv
  by_cases hlast : a.val + 1 = 2 * q
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < 2 * q)] at hv; omega

/-- Complete classification of exposed vertex subsets `S ⊆ Fin (2 * q)` (`3 ≤ q`) cut out by real
polynomials of degree $\le 4$ on any strictly increasing node sequence:
- $|S| \le 2$ (empty, vertices, and all $\binom{2q}{2}$ edges — $2$-neighborliness),
- $|S| = 3$ containing a cyclic-adjacent pair (`2`-faces / ridges),
- $|S| = 4$ union of two disjoint cyclic-adjacent pairs (Gale-even $3$-facets),
- $S = \mathrm{Finset.univ}$ (improper face). -/
def IsCyclicQuarticFace (q : ℕ) (hq : 3 ≤ q) (S : Finset (Fin (2 * q))) : Prop :=
  S.card ≤ 2 ∨
  (∃ a m : Fin (2 * q), m ∉ cycPair2q q (by omega) a ∧
    S = insert m (cycPair2q q (by omega) a)) ∨
  (∃ a b : Fin (2 * q), Disjoint (cycPair2q q (by omega) a) (cycPair2q q (by omega) b) ∧
    S = cycPair2q q (by omega) a ∪ cycPair2q q (by omega) b) ∨
  S = Finset.univ

/-- Evaluation of a real degree-$\le 4$ polynomial $c_0 + c_1 t + c_2 t^2 + c_3 t^3 + c_4 t^4$. -/
def evalQuartic (c : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  c 0 + c 1 * t + c 2 * t ^ 2 + c 3 * t ^ 3 + c 4 * t ^ 4

-- tier: T1
@[simp]
theorem evalQuartic_vec5 (a₀ a₁ a₂ a₃ a₄ t : ℝ) :
    evalQuartic ![a₀, a₁, a₂, a₃, a₄] t =
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 := rfl

/-- Elementary synthetic division for `evalQuartic` at any three distinct roots `r₀, r₁, r₂`. -/
theorem evalQuartic_factor_three {c : Fin 5 → ℝ} {r₀ r₁ r₂ : ℝ}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (hz0 : evalQuartic c r₀ = 0) (hz1 : evalQuartic c r₁ = 0) (hz2 : evalQuartic c r₂ = 0) :
    ∃ A B : ℝ, ∀ t : ℝ,
      evalQuartic c t = (t - r₀) * (t - r₁) * (t - r₂) * (A * t + B) := by
  -- Divide out `(t - r₀)`, then `(t - r₁)`, then `(t - r₂)`:
  let b₃ : ℝ := c 4
  let b₂ : ℝ := c 3 + c 4 * r₀
  let b₁ : ℝ := c 2 + b₂ * r₀
  let b₀ : ℝ := c 1 + b₁ * r₀
  have hdiv0 : ∀ t : ℝ, evalQuartic c t =
      (t - r₀) * (b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3) := fun t ↦ by
    have hid : evalQuartic c t - evalQuartic c r₀ =
        (t - r₀) * (b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3) := by
      unfold evalQuartic; dsimp only [b₀, b₁, b₂, b₃]; ring
    linarith only [hid, hz0]
  have hP3_r1 : b₀ + b₁ * r₁ + b₂ * r₁ ^ 2 + b₃ * r₁ ^ 3 = 0 := by
    have h := (hdiv0 r₁).symm.trans hz1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h01.symm)
  let d₂ : ℝ := b₃
  let d₁ : ℝ := b₂ + b₃ * r₁
  let d₀ : ℝ := b₁ + d₁ * r₁
  have hdiv1 : ∀ t : ℝ, b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3 =
      (t - r₁) * (d₀ + d₁ * t + d₂ * t ^ 2) := fun t ↦ by
    have hid : (b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3) -
        (b₀ + b₁ * r₁ + b₂ * r₁ ^ 2 + b₃ * r₁ ^ 3) =
        (t - r₁) * (d₀ + d₁ * t + d₂ * t ^ 2) := by
      dsimp only [d₀, d₁, d₂]; ring
    linarith only [hid, hP3_r1]
  have hP2_r2 : d₀ + d₁ * r₂ + d₂ * r₂ ^ 2 = 0 := by
    have h := (hdiv0 r₂).symm.trans hz2
    rw [hdiv1 r₂] at h
    have h1 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h02.symm)
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h12.symm)
  refine ⟨d₂, d₁ + d₂ * r₂, fun t ↦ ?_⟩
  have hdiv2 : d₀ + d₁ * t + d₂ * t ^ 2 = (t - r₂) * (d₂ * t + (d₁ + d₂ * r₂)) := by
    have hid : (d₀ + d₁ * t + d₂ * t ^ 2) - (d₀ + d₁ * r₂ + d₂ * r₂ ^ 2) =
        (t - r₂) * (d₂ * t + (d₁ + d₂ * r₂)) := by ring
    linarith only [hid, hP2_r2]
  rw [hdiv0 t, hdiv1 t, hdiv2]
  ring

/-- Sign of the adjacent quadratic factor on a strictly increasing sequence `x : Fin (2 * q) → ℝ`:
for any `a : Fin (2 * q)`, there exists a quadratic factor `(α + β t + γ t²)` vanishing on
`cycPair2q q hq1 a` and strictly positive outside `cycPair2q q hq1 a`. -/
private theorem exists_cycPair_quadratic {q : ℕ} (hq : 3 ≤ q) {x : Fin (2 * q) → ℝ}
    (hx : StrictMono x) (a : Fin (2 * q)) :
    ∃ q₀ q₁ q₂ : ℝ,
      (∀ k ∈ cycPair2q q (by omega) a, q₀ + q₁ * x k + q₂ * (x k) ^ 2 = 0) ∧
      (∀ k, k ∉ cycPair2q q (by omega) a → 0 < q₀ + q₁ * x k + q₂ * (x k) ^ 2) := by
  by_cases hlast : a.val + 1 = 2 * q
  · -- Wrap-around pair `{2q - 1, 0}`: `-(t - x_0)(t - x_{2q-1})`:
    let k₀ : Fin (2 * q) := ⟨0, by omega⟩
    let k_last : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
    have ha_eq : a = k_last := Fin.ext (by dsimp [k_last]; omega)
    have hsucc_eq : cycSucc2q q (by omega) a = k₀ := by
      ext; dsimp [cycSucc2q, k₀]; rw [hlast, Nat.mod_self]
    refine ⟨-(x k₀ * x k_last), x k₀ + x k_last, -1, ?_, ?_⟩
    · intro k hk
      rw [cycPair2q, hsucc_eq, ha_eq] at hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · ring
      · rw [Finset.mem_singleton.mp hk2]; ring
    · intro k hk
      rw [cycPair2q, hsucc_eq, ha_eq, Finset.mem_insert, Finset.mem_singleton] at hk
      push Not at hk
      have hk0_lt : k₀ < k :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hk.2 (Fin.ext hv))
      have hk_lt_last : k < k_last := by
        refine Fin.lt_def.mpr ?_
        have hne : k.val ≠ 2 * q - 1 := fun hv ↦ hk.1 (Fin.ext hv)
        omega
      have hx1 : 0 < x k - x k₀ := sub_pos.mpr (hx hk0_lt)
      have hx2 : 0 < x k_last - x k := sub_pos.mpr (hx hk_lt_last)
      have hid : -(x k₀ * x k_last) + (x k₀ + x k_last) * x k + (-1) * (x k) ^ 2 =
          (x k - x k₀) * (x k_last - x k) := by ring
      rw [hid]
      exact mul_pos hx1 hx2
  · -- Interior adjacent pair `{a, a + 1}`: `(t - x_a)(t - x_{a+1})`:
    let a' : Fin (2 * q) := cycSucc2q q (by omega) a
    have ha'_val : a'.val = a.val + 1 := by
      dsimp [a', cycSucc2q]
      exact Nat.mod_eq_of_lt (by omega : a.val + 1 < 2 * q)
    refine ⟨x a * x a', -(x a + x a'), 1, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · ring
      · rw [Finset.mem_singleton.mp hk2]; ring
    · intro k hk
      rw [cycPair2q, Finset.mem_insert, Finset.mem_singleton] at hk
      push Not at hk
      have hid : x a * x a' + -(x a + x a') * x k + 1 * (x k) ^ 2 =
          (x k - x a) * (x k - x a') := by ring
      rw [hid]
      have hne1 : k.val ≠ a.val := fun hv ↦ hk.1 (Fin.ext hv)
      have hne2 : k.val ≠ a.val + 1 := fun hv ↦ hk.2 (Fin.ext (hv.trans ha'_val.symm))
      by_cases hlt : k.val < a.val
      · have h1 : x k < x a := hx (Fin.lt_def.mpr hlt)
        have h2 : x k < x a' := hx (Fin.lt_def.mpr (by omega))
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
      · have hgt : a'.val < k.val := by omega
        have h1 : x a < x k := hx (Fin.lt_def.mpr (by omega))
        have h2 : x a' < x k := hx (Fin.lt_def.mpr hgt)
        exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

/-- **Universal Quartic Exposed-Set Theorem (`quartic_exposed_iff_isCyclicQuarticFace`)**:
for any strictly increasing `x : Fin (2 * q) → ℝ` (`3 ≤ q`) and `S : Finset (Fin (2 * q))`,
there exists `c : Fin 5 → ℝ` vanishing on `S` and strictly positive outside `S` if and only if
`IsCyclicQuarticFace q hq S`. -/
theorem quartic_exposed_iff_isCyclicQuarticFace {q : ℕ} (hq : 3 ≤ q) {x : Fin (2 * q) → ℝ}
    (hx : StrictMono x) (S : Finset (Fin (2 * q))) :
    (∃ c : Fin 5 → ℝ, (∀ k ∈ S, evalQuartic c (x k) = 0) ∧
      (∀ k, k ∉ S → 0 < evalQuartic c (x k))) ↔
      IsCyclicQuarticFace q hq S := by
  constructor
  · -- Forward direction: classify by `S.card`:
    rintro ⟨c, hzS, hpos_out⟩
    by_cases hle2 : S.card ≤ 2
    · exact Or.inl hle2
    · by_cases hcard3 : S.card = 3
      · -- `S.card = 3`: order elements `j₀ < j₁ < j₂`:
        right; left
        let emb := S.orderEmbOfFin hcard3
        let j₀ := emb 0; let j₁ := emb 1; let j₂ := emb 2
        have hj01 : j₀ < j₁ := emb.strictMono (by decide)
        have hj12 : j₁ < j₂ := emb.strictMono (by decide)
        have hj02 : j₀ < j₂ := hj01.trans hj12
        have hmemS : ∀ k : Fin (2 * q), k ∈ S ↔ k = j₀ ∨ k = j₁ ∨ k = j₂ := by
          intro k
          constructor
          · intro hk
            obtain ⟨r, hr⟩ := Set.mem_range.mp
              (S.range_orderEmbOfFin hcard3 ▸ Finset.mem_coe.mpr hk)
            fin_cases r
            · exact Or.inl hr.symm
            · exact Or.inr (Or.inl hr.symm)
            · exact Or.inr (Or.inr hr.symm)
          · rintro (rfl | rfl | rfl) <;> exact S.orderEmbOfFin_mem hcard3 _
        obtain ⟨A, B, hfac⟩ := evalQuartic_factor_three (hx.injective.ne hj01.ne)
          (hx.injective.ne hj02.ne) (hx.injective.ne hj12.ne)
          (hzS j₀ ((hmemS j₀).mpr (Or.inl rfl)))
          (hzS j₁ ((hmemS j₁).mpr (Or.inr (Or.inl rfl))))
          (hzS j₂ ((hmemS j₂).mpr (Or.inr (Or.inr rfl))))
        -- At least one cyclic adjacency must hold among `j₀ < j₁ < j₂`:
        have hadj_or : j₁.val = j₀.val + 1 ∨ j₂.val = j₁.val + 1 ∨
            (j₀.val = 0 ∧ j₂.val = 2 * q - 1) := by
          by_contra hno
          push Not at hno
          obtain ⟨hn01, hn12, hn_wrap⟩ := hno
          have hlt01 : j₀.val + 1 < j₁.val := by have := Fin.lt_def.mp hj01; omega
          have hlt12 : j₁.val + 1 < j₂.val := by have := Fin.lt_def.mp hj12; omega
          let k₁ : Fin (2 * q) := ⟨j₀.val + 1, by omega⟩
          let k₂ : Fin (2 * q) := ⟨j₁.val + 1, by omega⟩
          have hk₁_not : k₁ ∉ S := by
            rw [hmemS]; rintro (h | h | h) <;>
              (have hv := congrArg Fin.val h; dsimp [k₁] at hv; have := Fin.lt_def.mp hj01;
               have := Fin.lt_def.mp hj12; omega)
          have hk₂_not : k₂ ∉ S := by
            rw [hmemS]; rintro (h | h | h) <;>
              (have hv := congrArg Fin.val h; dsimp [k₂] at hv; have := Fin.lt_def.mp hj01;
               have := Fin.lt_def.mp hj12; omega)
          have hp1 := hpos_out k₁ hk₁_not; rw [hfac] at hp1
          have hp2 := hpos_out k₂ hk₂_not; rw [hfac] at hp2
          have hx_j0_k1 : x j₀ < x k₁ := hx (Fin.lt_def.mpr (by dsimp [k₁]; omega))
          have hx_k1_j1 : x k₁ < x j₁ := hx (Fin.lt_def.mpr hlt01)
          have hx_j1_k2 : x j₁ < x k₂ := hx (Fin.lt_def.mpr (by dsimp [k₂]; omega))
          have hx_k2_j2 : x k₂ < x j₂ := hx (Fin.lt_def.mpr hlt12)
          have hg1_pos : 0 < (x k₁ - x j₀) * (x k₁ - x j₁) * (x k₁ - x j₂) := by
            have hneg2 : 0 < (x k₁ - x j₁) * (x k₁ - x j₂) :=
              mul_pos_of_neg_of_neg (sub_neg.mpr hx_k1_j1)
                (sub_neg.mpr (hx_k1_j1.trans (hx hj12)))
            have hrw : (x k₁ - x j₀) * (x k₁ - x j₁) * (x k₁ - x j₂) =
                (x k₁ - x j₀) * ((x k₁ - x j₁) * (x k₁ - x j₂)) := mul_assoc _ _ _
            rw [hrw]; exact mul_pos (sub_pos.mpr hx_j0_k1) hneg2
          have hL1_pos : 0 < A * x k₁ + B := by nlinarith only [hp1, hg1_pos]
          have hg2_neg : (x k₂ - x j₀) * (x k₂ - x j₁) * (x k₂ - x j₂) < 0 := by
            have hpos2 : 0 < (x k₂ - x j₀) * (x k₂ - x j₁) :=
              mul_pos (sub_pos.mpr ((hx hj01).trans hx_j1_k2)) (sub_pos.mpr hx_j1_k2)
            exact mul_neg_of_pos_of_neg hpos2 (sub_neg.mpr hx_k2_j2)
          have hL2_neg : A * x k₂ + B < 0 := by nlinarith only [hp2, hg2_neg]
          have hx_k1_k2 : x k₁ < x k₂ := hx_k1_j1.trans hx_j1_k2
          have hA_neg : A < 0 := by nlinarith only [hL1_pos, hL2_neg, hx_k1_k2]
          by_cases hj0_zero : j₀.val = 0
          · have hj2_lt : j₂.val < 2 * q - 1 := by
              have hne := hn_wrap hj0_zero; omega
            let k₃ : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
            have hk₃_not : k₃ ∉ S := by
              rw [hmemS]; rintro (h | h | h) <;>
                (have hv := congrArg Fin.val h; dsimp [k₃] at hv;
                 have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12; omega)
            have hp3 := hpos_out k₃ hk₃_not; rw [hfac] at hp3
            have hx_j2_k3 : x j₂ < x k₃ := hx (Fin.lt_def.mpr hj2_lt)
            have hx_k2_k3 : x k₂ < x k₃ := hx_k2_j2.trans hx_j2_k3
            have hL3_neg : A * x k₃ + B < 0 := by nlinarith only [hL2_neg, hA_neg, hx_k2_k3]
            have hg3_pos : 0 < (x k₃ - x j₀) * (x k₃ - x j₁) * (x k₃ - x j₂) :=
              mul_pos (mul_pos (sub_pos.mpr ((hx hj02).trans hx_j2_k3))
                (sub_pos.mpr ((hx hj12).trans hx_j2_k3))) (sub_pos.mpr hx_j2_k3)
            nlinarith only [hp3, hL3_neg, hg3_pos]
          · have hj0_pos : 0 < j₀.val := Nat.pos_of_ne_zero hj0_zero
            let k₀ : Fin (2 * q) := ⟨0, by omega⟩
            have hk₀_not : k₀ ∉ S := by
              rw [hmemS]; rintro (h | h | h) <;>
                (have hv := congrArg Fin.val h; dsimp [k₀] at hv;
                 have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12; omega)
            have hp0 := hpos_out k₀ hk₀_not; rw [hfac] at hp0
            have hx_k0_j0 : x k₀ < x j₀ := hx (Fin.lt_def.mpr hj0_pos)
            have hx_k0_k1 : x k₀ < x k₁ := hx_k0_j0.trans hx_j0_k1
            have hL0_pos : 0 < A * x k₀ + B := by nlinarith only [hL1_pos, hA_neg, hx_k0_k1]
            have hg0_neg : (x k₀ - x j₀) * (x k₀ - x j₁) * (x k₀ - x j₂) < 0 := by
              have hp01 : 0 < (x k₀ - x j₀) * (x k₀ - x j₁) :=
                mul_pos_of_neg_of_neg (sub_neg.mpr hx_k0_j0)
                  (sub_neg.mpr (hx_k0_j0.trans (hx hj01)))
              exact mul_neg_of_pos_of_neg hp01 (sub_neg.mpr (hx_k0_j0.trans (hx hj02)))
            nlinarith only [hp0, hL0_pos, hg0_neg]
        rcases hadj_or with h01 | h12 | ⟨h0_z, h2_last⟩
        · have hsucc : cycSucc2q q (by omega) j₀ = j₁ := by
            ext; dsimp [cycSucc2q]
            rw [Nat.mod_eq_of_lt (by have := Fin.lt_def.mp hj12; omega), h01]
          refine ⟨j₀, j₂, ?_, ?_⟩
          · rw [cycPair2q, hsucc, Finset.mem_insert, Finset.mem_singleton]
            exact not_or.mpr ⟨hj02.ne', hj12.ne'⟩
          · ext k; rw [hmemS, cycPair2q, hsucc]
            simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · have hsucc : cycSucc2q q (by omega) j₁ = j₂ := by
            ext; dsimp [cycSucc2q]
            rw [Nat.mod_eq_of_lt (by omega), h12]
          refine ⟨j₁, j₀, ?_, ?_⟩
          · rw [cycPair2q, hsucc, Finset.mem_insert, Finset.mem_singleton]
            exact not_or.mpr ⟨hj01.ne, hj02.ne⟩
          · ext k; rw [hmemS, cycPair2q, hsucc]
            simp only [Finset.mem_insert, Finset.mem_singleton]
        · have hsucc : cycSucc2q q (by omega) j₂ = j₀ := by
            ext; dsimp [cycSucc2q]
            rw [h2_last, Nat.sub_add_cancel (by omega), Nat.mod_self, h0_z]
          refine ⟨j₂, j₁, ?_, ?_⟩
          · rw [cycPair2q, hsucc, Finset.mem_insert, Finset.mem_singleton]
            exact not_or.mpr ⟨hj12.ne, hj01.ne'⟩
          · ext k; rw [hmemS, cycPair2q, hsucc]
            simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · by_cases hcard4 : S.card = 4
        · -- `S.card = 4`: order `j₀ < j₁ < j₂ < j₃`, factor `C * ∏ (t - x j_r)`:
          right; right; left
          let emb := S.orderEmbOfFin hcard4
          let j₀ := emb 0; let j₁ := emb 1; let j₂ := emb 2; let j₃ := emb 3
          have hj01 : j₀ < j₁ := emb.strictMono (by decide)
          have hj12 : j₁ < j₂ := emb.strictMono (by decide)
          have hj23 : j₂ < j₃ := emb.strictMono (by decide)
          have hj02 : j₀ < j₂ := hj01.trans hj12
          have hj03 : j₀ < j₃ := hj02.trans hj23
          have hj13 : j₁ < j₃ := hj12.trans hj23
          have hmemS : ∀ k : Fin (2 * q), k ∈ S ↔ k = j₀ ∨ k = j₁ ∨ k = j₂ ∨ k = j₃ := by
            intro k
            constructor
            · intro hk
              obtain ⟨r, hr⟩ := Set.mem_range.mp
                (S.range_orderEmbOfFin hcard4 ▸ Finset.mem_coe.mpr hk)
              fin_cases r
              · exact Or.inl hr.symm
              · exact Or.inr (Or.inl hr.symm)
              · exact Or.inr (Or.inr (Or.inl hr.symm))
              · exact Or.inr (Or.inr (Or.inr hr.symm))
            · rintro (rfl | rfl | rfl | rfl) <;> exact S.orderEmbOfFin_mem hcard4 _
          obtain ⟨A, B, hfac3⟩ := evalQuartic_factor_three (hx.injective.ne hj01.ne)
            (hx.injective.ne hj02.ne) (hx.injective.ne hj12.ne)
            (hzS j₀ ((hmemS j₀).mpr (Or.inl rfl)))
            (hzS j₁ ((hmemS j₁).mpr (Or.inr (Or.inl rfl))))
            (hzS j₂ ((hmemS j₂).mpr (Or.inr (Or.inr (Or.inl rfl)))))
          have hz3 := (hfac3 (x j₃)).symm.trans
            (hzS j₃ ((hmemS j₃).mpr (Or.inr (Or.inr (Or.inr rfl)))))
          have hprod3_ne : (x j₃ - x j₀) * (x j₃ - x j₁) * (x j₃ - x j₂) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx hj03).ne')
              (sub_ne_zero.mpr (hx hj13).ne')) (sub_ne_zero.mpr (hx hj23).ne')
          have hAB3 : A * x j₃ + B = 0 := (mul_eq_zero.mp hz3).resolve_left hprod3_ne
          have hfac4 : ∀ t : ℝ, evalQuartic c t =
              A * ((t - x j₀) * (t - x j₁) * (t - x j₂) * (t - x j₃)) := fun t ↦ by
            rw [hfac3 t]
            have hlin : A * t + B = A * (t - x j₃) := by linarith only [hAB3]
            rw [hlin]; ring
          -- Since `S.card = 4 < 6 ≤ 2 * q`, `Finset.univ \ S` is nonempty, forcing `A ≠ 0`:
          have hdiff_ne : (Finset.univ \ S).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hle := Finset.card_le_card hemp
            rw [Finset.card_univ, Fintype.card_fin, hcard4] at hle
            omega
          obtain ⟨k_out, hk_out⟩ := hdiff_ne
          have hp_out := hpos_out k_out (Finset.mem_sdiff.mp hk_out).2
          rw [hfac4] at hp_out
          have hA_ne : A ≠ 0 := fun hA0 ↦ by rw [hA0, zero_mul] at hp_out; linarith
          rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
          · -- `A < 0`: forces `j₀ = 0`, `j₂ = j₁ + 1`, `j₃ = 2q - 1`:
            have hj0_z : j₀.val = 0 := by
              by_contra hnz
              let k₀ : Fin (2 * q) := ⟨0, by omega⟩
              have hk₀_lt : k₀ < j₀ := Fin.lt_def.mpr (Nat.pos_of_ne_zero hnz)
              have hk₀_not : k₀ ∉ S := by
                rw [hmemS]; rintro (h | h | h | h) <;>
                  (have hv := congrArg Fin.val h; dsimp [k₀] at hv;
                   have := Fin.lt_def.mp hk₀_lt; have := Fin.lt_def.mp hj01;
                   have := Fin.lt_def.mp hj12; have := Fin.lt_def.mp hj23
                   dsimp [k₀] at *; omega)
              have hp := hpos_out k₀ hk₀_not; rw [hfac4] at hp
              have h12_pos : 0 < (x k₀ - x j₀) * (x k₀ - x j₁) :=
                mul_pos_of_neg_of_neg (sub_neg.mpr (hx hk₀_lt))
                  (sub_neg.mpr (hx (hk₀_lt.trans hj01)))
              have h34_pos : 0 < (x k₀ - x j₂) * (x k₀ - x j₃) :=
                mul_pos_of_neg_of_neg (sub_neg.mpr (hx (hk₀_lt.trans hj02)))
                  (sub_neg.mpr (hx (hk₀_lt.trans hj03)))
              have h4_pos : 0 < (x k₀ - x j₀) * (x k₀ - x j₁) * (x k₀ - x j₂) * (x k₀ - x j₃) := by
                rw [show (x k₀ - x j₀) * (x k₀ - x j₁) * (x k₀ - x j₂) * (x k₀ - x j₃) =
                  ((x k₀ - x j₀) * (x k₀ - x j₁)) * ((x k₀ - x j₂) * (x k₀ - x j₃)) by ring]
                exact mul_pos h12_pos h34_pos
              nlinarith only [hp, hA_neg, h4_pos]
            have hj3_last : j₃.val = 2 * q - 1 := by
              by_contra hnl
              let k₃ : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
              have hk₃_gt : j₃ < k₃ := Fin.lt_def.mpr (by dsimp [k₃]; omega)
              have hk₃_not : k₃ ∉ S := by
                rw [hmemS]; rintro (h | h | h | h) <;>
                  (have hv := congrArg Fin.val h; dsimp [k₃] at hv;
                   have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12
                   have := Fin.lt_def.mp hj23; omega)
              have hp := hpos_out k₃ hk₃_not; rw [hfac4] at hp
              have h4_pos : 0 < (x k₃ - x j₀) * (x k₃ - x j₁) * (x k₃ - x j₂) * (x k₃ - x j₃) :=
                mul_pos (mul_pos (mul_pos (sub_pos.mpr (hx (hj03.trans hk₃_gt)))
                  (sub_pos.mpr (hx (hj13.trans hk₃_gt))))
                  (sub_pos.mpr (hx (hj23.trans hk₃_gt)))) (sub_pos.mpr (hx hk₃_gt))
              nlinarith only [hp, hA_neg, h4_pos]
            have hj12_eq : j₂.val = j₁.val + 1 := by
              by_contra hne12
              have hlt : j₁.val + 1 < j₂.val := by have := Fin.lt_def.mp hj12; omega
              let km : Fin (2 * q) := ⟨j₁.val + 1, by omega⟩
              have hkm_not : km ∉ S := by
                rw [hmemS]; rintro (h | h | h | h) <;>
                  (have hv := congrArg Fin.val h; dsimp [km] at hv;
                   have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12
                   have := Fin.lt_def.mp hj23; omega)
              have hp := hpos_out km hkm_not; rw [hfac4] at hp
              have h12_pos : 0 < (x km - x j₀) * (x km - x j₁) :=
                mul_pos (sub_pos.mpr (hx (Fin.lt_def.mpr
                  (by dsimp [km]; have := Fin.lt_def.mp hj01; omega))))
                  (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp [km]; omega))))
              have h34_pos : 0 < (x km - x j₂) * (x km - x j₃) :=
                mul_pos_of_neg_of_neg (sub_neg.mpr (hx (Fin.lt_def.mpr hlt)))
                  (sub_neg.mpr (hx (Fin.lt_def.mpr
                    (by dsimp [km]; have := Fin.lt_def.mp hj23; omega))))
              have h4_pos : 0 < (x km - x j₀) * (x km - x j₁) * (x km - x j₂) * (x km - x j₃) := by
                rw [show (x km - x j₀) * (x km - x j₁) * (x km - x j₂) * (x km - x j₃) =
                  ((x km - x j₀) * (x km - x j₁)) * ((x km - x j₂) * (x km - x j₃)) by ring]
                exact mul_pos h12_pos h34_pos
              nlinarith only [hp, hA_neg, h4_pos]
            have hsucc3 : cycSucc2q q (by omega) j₃ = j₀ := by
              ext; dsimp [cycSucc2q]
              rw [hj3_last, Nat.sub_add_cancel (by omega), Nat.mod_self, hj0_z]
            have hsucc1 : cycSucc2q q (by omega) j₁ = j₂ := by
              ext; dsimp [cycSucc2q]
              rw [Nat.mod_eq_of_lt (by have := Fin.lt_def.mp hj23; omega), hj12_eq]
            refine ⟨j₃, j₁, ?_, ?_⟩
            · rw [cycPair2q, cycPair2q, hsucc3, hsucc1, Finset.disjoint_left]
              intro k hk1 hk2
              rcases Finset.mem_insert.mp hk1 with rfl | h0 <;>
                rcases Finset.mem_insert.mp hk2 with h1 | h2
              · exact hj13.ne' h1
              · exact hj23.ne' (Finset.mem_singleton.mp h2)
              · exact hj01.ne (Finset.mem_singleton.mp h0 ▸ h1)
              · exact hj02.ne ((Finset.mem_singleton.mp h0).symm.trans (Finset.mem_singleton.mp h2))
            · ext k; rw [hmemS, cycPair2q, cycPair2q, hsucc3, hsucc1]
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          · -- `A > 0`: forces `j₁ = j₀ + 1` and `j₃ = j₂ + 1`:
            have hj01_eq : j₁.val = j₀.val + 1 := by
              by_contra hne01
              have hlt : j₀.val + 1 < j₁.val := by have := Fin.lt_def.mp hj01; omega
              let km : Fin (2 * q) := ⟨j₀.val + 1, by omega⟩
              have hkm_not : km ∉ S := by
                rw [hmemS]; rintro (h | h | h | h) <;>
                  (have hv := congrArg Fin.val h; dsimp [km] at hv;
                   have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12
                   have := Fin.lt_def.mp hj23; omega)
              have hp := hpos_out km hkm_not; rw [hfac4] at hp
              have h0_pos : 0 < x km - x j₀ :=
                sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp [km]; omega)))
              have h12_pos : 0 < (x km - x j₁) * (x km - x j₂) :=
                mul_pos_of_neg_of_neg (sub_neg.mpr (hx (Fin.lt_def.mpr hlt)))
                  (sub_neg.mpr (hx (Fin.lt_def.mpr
                    (by dsimp [km]; have := Fin.lt_def.mp hj12; omega))))
              have h3_neg : x km - x j₃ < 0 :=
                sub_neg.mpr (hx (Fin.lt_def.mpr (by
                  dsimp [km]; have := Fin.lt_def.mp hj12; have := Fin.lt_def.mp hj23; omega)))
              have h4_neg : (x km - x j₀) * (x km - x j₁) * (x km - x j₂) * (x km - x j₃) < 0 := by
                rw [show (x km - x j₀) * (x km - x j₁) * (x km - x j₂) * (x km - x j₃) =
                  ((x km - x j₀) * ((x km - x j₁) * (x km - x j₂))) * (x km - x j₃) by ring]
                exact mul_neg_of_pos_of_neg (mul_pos h0_pos h12_pos) h3_neg
              nlinarith only [hp, hA_pos, h4_neg]
            have hj23_eq : j₃.val = j₂.val + 1 := by
              by_contra hne23
              have hlt : j₂.val + 1 < j₃.val := by have := Fin.lt_def.mp hj23; omega
              let km : Fin (2 * q) := ⟨j₂.val + 1, by omega⟩
              have hkm_not : km ∉ S := by
                rw [hmemS]; rintro (h | h | h | h) <;>
                  (have hv := congrArg Fin.val h; dsimp [km] at hv;
                   have := Fin.lt_def.mp hj01; have := Fin.lt_def.mp hj12
                   have := Fin.lt_def.mp hj23; omega)
              have hp := hpos_out km hkm_not; rw [hfac4] at hp
              have h012_pos : 0 < (x km - x j₀) * (x km - x j₁) * (x km - x j₂) :=
                mul_pos (mul_pos
                  (sub_pos.mpr (hx (Fin.lt_def.mpr
                    (by dsimp [km]; have := Fin.lt_def.mp hj02; omega))))
                  (sub_pos.mpr (hx (Fin.lt_def.mpr
                    (by dsimp [km]; have := Fin.lt_def.mp hj12; omega)))))
                  (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp [km]; omega))))
              have h3_neg : x km - x j₃ < 0 := sub_neg.mpr (hx (Fin.lt_def.mpr hlt))
              have h4_neg : (x km - x j₀) * (x km - x j₁) * (x km - x j₂) * (x km - x j₃) < 0 :=
                mul_neg_of_pos_of_neg h012_pos h3_neg
              nlinarith only [hp, hA_pos, h4_neg]
            have hsucc0 : cycSucc2q q (by omega) j₀ = j₁ := by
              ext; dsimp [cycSucc2q]
              rw [Nat.mod_eq_of_lt (by have := Fin.lt_def.mp hj13; omega), hj01_eq]
            have hsucc2 : cycSucc2q q (by omega) j₂ = j₃ := by
              ext; dsimp [cycSucc2q]
              rw [Nat.mod_eq_of_lt (by omega), hj23_eq]
            refine ⟨j₀, j₂, ?_, ?_⟩
            · rw [cycPair2q, cycPair2q, hsucc0, hsucc2, Finset.disjoint_left]
              intro k hk1 hk2
              rcases Finset.mem_insert.mp hk1 with rfl | h1 <;>
                rcases Finset.mem_insert.mp hk2 with h2 | h3
              · exact hj02.ne h2
              · exact hj03.ne (Finset.mem_singleton.mp h3)
              · exact hj12.ne (Finset.mem_singleton.mp h1 ▸ h2)
              · exact hj13.ne ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h3))
            · ext k; rw [hmemS, cycPair2q, cycPair2q, hsucc0, hsucc2]
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        · -- `S.card ≥ 5`: `evalQuartic c` vanishes at 5 distinct points, so `evalQuartic c ≡ 0`,
          -- forcing `S = Finset.univ`:
          right; right; right
          have hge5 : 5 ≤ S.card := by omega
          obtain ⟨T, hTS, hcardT⟩ := Finset.exists_subset_card_eq hge5
          let emb := T.orderEmbOfFin hcardT
          have hmemT : ∀ r : Fin 5, emb r ∈ S := fun r ↦ hTS (T.orderEmbOfFin_mem hcardT r)
          have hinj : Function.Injective (fun r : Fin 5 ↦ x (emb r)) :=
            hx.injective.comp emb.injective
          obtain ⟨A, B, hfac⟩ := evalQuartic_factor_three
            (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
            (hzS _ (hmemT 0)) (hzS _ (hmemT 1)) (hzS _ (hmemT 2))
          have hz3 := (hfac (x (emb 3))).symm.trans (hzS _ (hmemT 3))
          have hz4 := (hfac (x (emb 4))).symm.trans (hzS _ (hmemT 4))
          have hp3 : (x (emb 3) - x (emb 0)) * (x (emb 3) - x (emb 1)) *
              (x (emb 3) - x (emb 2)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hinj.ne (by decide)))
              (sub_ne_zero.mpr (hinj.ne (by decide))))
              (sub_ne_zero.mpr (hinj.ne (by decide)))
          have hp4 : (x (emb 4) - x (emb 0)) * (x (emb 4) - x (emb 1)) *
              (x (emb 4) - x (emb 2)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hinj.ne (by decide)))
              (sub_ne_zero.mpr (hinj.ne (by decide))))
              (sub_ne_zero.mpr (hinj.ne (by decide)))
          have hlin3 : A * x (emb 3) + B = 0 := (mul_eq_zero.mp hz3).resolve_left hp3
          have hlin4 : A * x (emb 4) + B = 0 := (mul_eq_zero.mp hz4).resolve_left hp4
          have h34_ne : x (emb 3) ≠ x (emb 4) := hinj.ne (by decide)
          have hA0 : A = 0 := by
            by_contra hAne
            have : x (emb 3) = x (emb 4) := by
              have hd : A * (x (emb 3) - x (emb 4)) = 0 := by linarith only [hlin3, hlin4]
              exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hAne)
            exact h34_ne this
          have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hlin3; exact hlin3
          ext k
          simp only [Finset.mem_univ, iff_true]
          by_contra hk_not
          have hp := hpos_out k hk_not
          rw [hfac, hA0, hB0, zero_mul, add_zero, mul_zero] at hp
          exact lt_irrefl 0 hp
  · -- Backward direction: construct explicit quartics for each case of `IsCyclicQuarticFace`:
    rintro (hle2 | ⟨a, m, hm_not, rfl⟩ | ⟨a, b, hdisj, rfl⟩ | rfl)
    · -- `S.card ≤ 2`: `0`, `1`, or `2` roots:
      by_cases hc0 : S.card = 0
      · rw [Finset.card_eq_zero.mp hc0]
        exact ⟨![1, 0, 0, 0, 0], fun _ hk ↦ absurd hk (Finset.notMem_empty _),
          fun k _ ↦ by simp⟩
      · by_cases hc1 : S.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
          refine ⟨![(x a) ^ 2, -2 * x a, 1, 0, 0], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hk]; rw [evalQuartic_vec5]; ring
          · have hne : x k ≠ x a := hx.injective.ne (Finset.notMem_singleton.mp hk)
            have hid : evalQuartic ![(x a) ^ 2, -2 * x a, 1, 0, 0] (x k) = (x k - x a) ^ 2 := by
              rw [evalQuartic_vec5]; ring
            rw [hid]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        · have hc2 : S.card = 2 := by omega
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
          let s := x a + x b; let p := x a * x b
          refine ⟨![p ^ 2, -2 * p * s, s ^ 2 + 2 * p, -2 * s, 1], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · have hid : ∀ t, evalQuartic ![p ^ 2, -2 * p * s, s ^ 2 + 2 * p, -2 * s, 1] t =
                (t - x a) ^ 2 * (t - x b) ^ 2 := fun t ↦ by
              dsimp [s, p]; ring
            rw [hid]
            rcases Finset.mem_insert.mp hk with rfl | hkb
            · ring
            · rw [Finset.mem_singleton.mp hkb]; ring
          · have hid : evalQuartic ![p ^ 2, -2 * p * s, s ^ 2 + 2 * p, -2 * s, 1] (x k) =
                (x k - x a) ^ 2 * (x k - x b) ^ 2 := by
              dsimp [s, p]; ring
            rw [hid]
            rw [Finset.mem_insert, Finset.mem_singleton] at hk; push Not at hk
            exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.injective.ne hk.1)))
              (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.injective.ne hk.2)))
    · -- `S = insert m (cycPair2q q _ a)`: multiply `exists_cycPair_quadratic` by `(t - x m)^2`:
      obtain ⟨q₀, q₁, q₂, hq_zero, hq_pos⟩ := exists_cycPair_quadratic hq hx a
      let r := x m
      let c : Fin 5 → ℝ :=
        ![q₀ * r ^ 2, q₁ * r ^ 2 - 2 * q₀ * r, q₀ - 2 * q₁ * r + q₂ * r ^ 2, q₁ - 2 * q₂ * r, q₂]
      have hid : ∀ t, evalQuartic c t = (q₀ + q₁ * t + q₂ * t ^ 2) * (t - r) ^ 2 := fun t ↦ by
        dsimp [c]; ring
      refine ⟨c, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hid]
        rcases Finset.mem_insert.mp hk with rfl | hk_pair
        · dsimp [r]; ring
        · rw [hq_zero k hk_pair, zero_mul]
      · rw [hid]
        rw [Finset.mem_insert] at hk; push Not at hk
        exact mul_pos (hq_pos k hk.2) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.injective.ne hk.1)))
    · -- `S = cycPair2q a ∪ cycPair2q b`: multiply the two quadratic factors:
      obtain ⟨a₀, a₁, a₂, ha_zero, ha_pos⟩ := exists_cycPair_quadratic hq hx a
      obtain ⟨b₀, b₁, b₂, hb_zero, hb_pos⟩ := exists_cycPair_quadratic hq hx b
      let c : Fin 5 → ℝ :=
        ![a₀ * b₀, a₀ * b₁ + a₁ * b₀, a₀ * b₂ + a₁ * b₁ + a₂ * b₀, a₁ * b₂ + a₂ * b₁, a₂ * b₂]
      have hid : ∀ t, evalQuartic c t =
          (a₀ + a₁ * t + a₂ * t ^ 2) * (b₀ + b₁ * t + b₂ * t ^ 2) := fun t ↦ by
        dsimp [c]; ring
      refine ⟨c, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hid]
        rcases Finset.mem_union.mp hk with hka | hkb
        · rw [ha_zero k hka, zero_mul]
        · rw [hb_zero k hkb, mul_zero]
      · rw [hid]
        rw [Finset.mem_union] at hk; push Not at hk
        exact mul_pos (ha_pos k hk.1) (hb_pos k hk.2)
    · -- `S = Finset.univ`: zero polynomial:
      exact ⟨![0, 0, 0, 0, 0], fun k _ ↦ by simp,
        fun k hk ↦ absurd (Finset.mem_univ k) hk⟩

/-! ### 3. Curve $\gamma_{\mathrm{trig}}$, Block Rotations, & $P_{\mathrm{trig}}(2q)$ -/

/-- Trigonometric curve $\gamma_{\mathrm{trig}}(\theta) := (\cos\theta, \sin\theta, \cos 2\theta,
\sin 2\theta) \in \mathbb{R}^4$ (`AlexandrovSpectralPolytopes-2026.tex` L2488). -/
def trigCurve (θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, Real.cos (2 * θ), Real.sin (2 * θ)]

-- tier: T1
@[simp]
theorem trigCurve_apply_zero (θ : ℝ) : trigCurve θ 0 = Real.cos θ := rfl

-- tier: T1
@[simp]
theorem trigCurve_apply_one (θ : ℝ) : trigCurve θ 1 = Real.sin θ := rfl

-- tier: T1
@[simp]
theorem trigCurve_apply_two (θ : ℝ) : trigCurve θ 2 = Real.cos (2 * θ) := rfl

-- tier: T1
@[simp]
theorem trigCurve_apply_three (θ : ℝ) : trigCurve θ 3 = Real.sin (2 * θ) := rfl

/-- Constant Euclidean norm $\|\gamma_{\mathrm{trig}}(\theta)\|_2 = \sqrt{2}$ (`L2527`). -/
theorem norm_trigCurve (θ : ℝ) : ‖trigCurve θ‖ = Real.sqrt 2 := by
  have hsq : ‖trigCurve θ‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, trigCurve_apply_zero, trigCurve_apply_one,
      trigCurve_apply_two, trigCurve_apply_three]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq (2 * θ)
    nlinarith only [h1, h2]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp (hsq.trans h2.symm)

/-- Periodicity $\gamma_{\mathrm{trig}}(\theta + 2\pi m) = \gamma_{\mathrm{trig}}(\theta)$ for every
$m \in \mathbb{Z}$. -/
theorem trigCurve_add_int_two_pi (θ : ℝ) (m : ℤ) :
    trigCurve (θ + (m : ℝ) * (2 * Real.pi)) = trigCurve θ := by
  ext i
  fin_cases i
  · change Real.cos (θ + (m : ℝ) * (2 * Real.pi)) = Real.cos θ
    exact Real.cos_add_int_mul_two_pi θ m
  · change Real.sin (θ + (m : ℝ) * (2 * Real.pi)) = Real.sin θ
    exact Real.sin_add_int_mul_two_pi θ m
  · change Real.cos (2 * (θ + (m : ℝ) * (2 * Real.pi))) = Real.cos (2 * θ)
    rw [show 2 * (θ + (m : ℝ) * (2 * Real.pi)) = 2 * θ + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_add_int_mul_two_pi (2 * θ) (2 * m)
  · change Real.sin (2 * (θ + (m : ℝ) * (2 * Real.pi))) = Real.sin (2 * θ)
    rw [show 2 * (θ + (m : ℝ) * (2 * Real.pi)) = 2 * θ + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi (2 * θ) (2 * m)

/-- Orthogonal block-rotation linear map $R_\varphi : \mathbb{R}^4 \to \mathbb{R}^4$ rotating the
first $2$-plane by $\varphi$ and the second $2$-plane by $2\varphi$. -/
def trigRotMap (φ : ℝ) : Euc 4 →ₗ[ℝ] Euc 4 where
  toFun x := WithLp.toLp 2
    ![Real.cos φ * x 0 - Real.sin φ * x 1,
      Real.sin φ * x 0 + Real.cos φ * x 1,
      Real.cos (2 * φ) * x 2 - Real.sin (2 * φ) * x 3,
      Real.sin (2 * φ) * x 2 + Real.cos (2 * φ) * x 3]
  map_add' x y := by
    ext i; fin_cases i <;> (simp [PiLp.add_apply]; ring)
  map_smul' r x := by
    ext i; fin_cases i <;> (simp [PiLp.smul_apply]; ring)

theorem trigRotMap_comp (φ ψ : ℝ) (x : Euc 4) :
    trigRotMap φ (trigRotMap ψ x) = trigRotMap (φ + ψ) x := by
  ext i
  fin_cases i
  · change Real.cos φ * (Real.cos ψ * x 0 - Real.sin ψ * x 1) -
        Real.sin φ * (Real.sin ψ * x 0 + Real.cos ψ * x 1) =
      Real.cos (φ + ψ) * x 0 - Real.sin (φ + ψ) * x 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin φ * (Real.cos ψ * x 0 - Real.sin ψ * x 1) +
        Real.cos φ * (Real.sin ψ * x 0 + Real.cos ψ * x 1) =
      Real.sin (φ + ψ) * x 0 + Real.cos (φ + ψ) * x 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.cos (2 * φ) * (Real.cos (2 * ψ) * x 2 - Real.sin (2 * ψ) * x 3) -
        Real.sin (2 * φ) * (Real.sin (2 * ψ) * x 2 + Real.cos (2 * ψ) * x 3) =
      Real.cos (2 * (φ + ψ)) * x 2 - Real.sin (2 * (φ + ψ)) * x 3
    rw [show 2 * (φ + ψ) = 2 * φ + 2 * ψ by ring, Real.cos_add, Real.sin_add]; ring
  · change Real.sin (2 * φ) * (Real.cos (2 * ψ) * x 2 - Real.sin (2 * ψ) * x 3) +
        Real.cos (2 * φ) * (Real.sin (2 * ψ) * x 2 + Real.cos (2 * ψ) * x 3) =
      Real.sin (2 * (φ + ψ)) * x 2 + Real.cos (2 * (φ + ψ)) * x 3
    rw [show 2 * (φ + ψ) = 2 * φ + 2 * ψ by ring, Real.cos_add, Real.sin_add]; ring

theorem trigRotMap_zero (x : Euc 4) : trigRotMap 0 x = x := by
  ext i; fin_cases i <;> simp [trigRotMap]

theorem norm_trigRotMap (φ : ℝ) (x : Euc 4) : ‖trigRotMap φ x‖ = ‖x‖ := by
  suffices hsq : ‖trigRotMap φ x‖ ^ 2 = ‖x‖ ^ 2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  change (Real.cos φ * x 0 - Real.sin φ * x 1) * (Real.cos φ * x 0 - Real.sin φ * x 1) +
      (Real.sin φ * x 0 + Real.cos φ * x 1) * (Real.sin φ * x 0 + Real.cos φ * x 1) +
      (Real.cos (2 * φ) * x 2 - Real.sin (2 * φ) * x 3) *
        (Real.cos (2 * φ) * x 2 - Real.sin (2 * φ) * x 3) +
      (Real.sin (2 * φ) * x 2 + Real.cos (2 * φ) * x 3) *
        (Real.sin (2 * φ) * x 2 + Real.cos (2 * φ) * x 3) =
    x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq (2 * φ)
  calc (Real.cos φ * x 0 - Real.sin φ * x 1) * (Real.cos φ * x 0 - Real.sin φ * x 1) +
      (Real.sin φ * x 0 + Real.cos φ * x 1) * (Real.sin φ * x 0 + Real.cos φ * x 1) +
      (Real.cos (2 * φ) * x 2 - Real.sin (2 * φ) * x 3) *
        (Real.cos (2 * φ) * x 2 - Real.sin (2 * φ) * x 3) +
      (Real.sin (2 * φ) * x 2 + Real.cos (2 * φ) * x 3) *
        (Real.sin (2 * φ) * x 2 + Real.cos (2 * φ) * x 3)
      = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (x 0 * x 0 + x 1 * x 1) +
        (Real.sin (2 * φ) ^ 2 + Real.cos (2 * φ) ^ 2) * (x 2 * x 2 + x 3 * x 3) := by ring
    _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by rw [h1, h2]; ring

/-- Orthogonal block-rotation linear isometry equivalence `trigRotLinear φ : Euc 4 ≃ₗᵢ[ℝ] Euc 4`. -/
def trigRotLinear (φ : ℝ) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 where
  toFun := trigRotMap φ
  map_add' := (trigRotMap φ).map_add'
  map_smul' := (trigRotMap φ).map_smul'
  invFun := trigRotMap (-φ)
  left_inv x := by rw [trigRotMap_comp, neg_add_cancel, trigRotMap_zero]
  right_inv x := by rw [trigRotMap_comp, add_neg_cancel, trigRotMap_zero]
  norm_map' := norm_trigRotMap φ

theorem trigRotLinear_trigCurve (φ θ : ℝ) :
    trigRotLinear φ (trigCurve θ) = trigCurve (θ + φ) := by
  ext i
  fin_cases i
  · change Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ = Real.cos (θ + φ)
    rw [Real.cos_add]; ring
  · change Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ = Real.sin (θ + φ)
    rw [Real.sin_add]; ring
  · change Real.cos (2 * φ) * Real.cos (2 * θ) - Real.sin (2 * φ) * Real.sin (2 * θ) =
      Real.cos (2 * (θ + φ))
    rw [show 2 * (θ + φ) = 2 * θ + 2 * φ by ring, Real.cos_add]; ring
  · change Real.sin (2 * φ) * Real.cos (2 * θ) + Real.cos (2 * φ) * Real.sin (2 * θ) =
      Real.sin (2 * (θ + φ))
    rw [show 2 * (θ + φ) = 2 * θ + 2 * φ by ring, Real.sin_add]; ring

theorem trigRotLinear_neg_apply (φ : ℝ) (x : Euc 4) :
    trigRotLinear φ (trigRotLinear (-φ) x) = x := by
  change trigRotMap φ (trigRotMap (-φ) x) = x
  rw [trigRotMap_comp, add_neg_cancel, trigRotMap_zero]

/-- Angle $\theta_j := \pi j / q$ (`0 ≤ j < 2q`) of vertex $j$ of $P_{\mathrm{trig}}(2q)$. -/
def ptrigAngle (q : ℕ) (j : Fin (2 * q)) : ℝ :=
  Real.pi * (j.val : ℝ) / (q : ℝ)

/-- Shifted half-angle $\phi_j := \frac{\pi(2j + 1)}{4q} \in (0, \pi)$ for the Weierstrass
bijection. -/
def ptrigHalfShifted (q : ℕ) (j : Fin (2 * q)) : ℝ :=
  (ptrigAngle q j + Real.pi / (2 * (q : ℝ))) / 2

theorem ptrigHalfShifted_bounds {q : ℕ} (hq : 1 ≤ q) (j : Fin (2 * q)) :
    0 < ptrigHalfShifted q j ∧ ptrigHalfShifted q j < Real.pi := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hval : ptrigHalfShifted q j = Real.pi * (2 * (j.val : ℝ) + 1) / (4 * (q : ℝ)) := by
    unfold ptrigHalfShifted ptrigAngle
    field_simp [hq_pos.ne']
    ring
  rw [hval]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hj_lt : (j.val : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have h1 : (j.val : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast j.isLt
    linarith only [h1]
  nlinarith only [hpi_pos, hj_lt]

/-- Strictly increasing Weierstrass node $t_j := -\cot(\phi_j) = -\cos\phi_j / \sin\phi_j$. -/
def ptrigWeierstrassNode (q : ℕ) (j : Fin (2 * q)) : ℝ :=
  -Real.cos (ptrigHalfShifted q j) / Real.sin (ptrigHalfShifted q j)

theorem strictMono_ptrigWeierstrassNode {q : ℕ} (hq : 1 ≤ q) :
    StrictMono (ptrigWeierstrassNode q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  intro a b hab
  unfold ptrigWeierstrassNode
  set φa := ptrigHalfShifted q a
  set φb := ptrigHalfShifted q b
  have ha_b := ptrigHalfShifted_bounds hq a
  have hb_b := ptrigHalfShifted_bounds hq b
  have hsa : 0 < Real.sin φa := Real.sin_pos_of_pos_of_lt_pi ha_b.1 ha_b.2
  have hsb : 0 < Real.sin φb := Real.sin_pos_of_pos_of_lt_pi hb_b.1 hb_b.2
  have hφ_lt : φa < φb := by
    dsimp [φa, φb, ptrigHalfShifted, ptrigAngle]
    have hj_lt : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
    have hp : 0 < Real.pi / (2 * (q : ℝ)) := by positivity
    have hd : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi * (b.val : ℝ) / (q : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hq_pos]
      exact mul_lt_mul_of_pos_left hj_lt Real.pi_pos
    linarith only [hd, hp]
  have hdiff_sin : 0 < Real.sin (φb - φa) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ_lt) (by linarith only [ha_b.1, hb_b.2])
  suffices hpos : 0 < -Real.cos φb / Real.sin φb - (-Real.cos φa / Real.sin φa) by
    linarith only [hpos]
  have hid : -Real.cos φb / Real.sin φb - (-Real.cos φa / Real.sin φa) =
      Real.sin (φb - φa) / (Real.sin φa * Real.sin φb) := by
    rw [Real.sin_sub]
    field_simp [hsa.ne', hsb.ne']
    ring
  rw [hid]
  exact div_pos hdiff_sin (mul_pos hsa hsb)

/-- Exact Weierstrass identity relating any affine functional $s_0 - \langle \tilde{w},
\gamma_{\mathrm{trig}}(2\phi)\rangle$ (`0 < sin φ`, `t = -cos φ / sin φ`) to `evalQuartic`:
$$s_0 - \langle \tilde{w}, \gamma_{\mathrm{trig}}(2\phi)\rangle
  = (\sin\phi)^4 \cdot \mathrm{evalQuartic}\,c\,t,$$
together with the explicit inverse mapping from `c : Fin 5 → ℝ` back to `(s₀, \tilde{w})`. -/
theorem weierstrass_trigCurve_quartic_bijection {φ : ℝ} (hs : Real.sin φ ≠ 0) :
    let t := -Real.cos φ / Real.sin φ
    let s := Real.sin φ
    (∀ (s₀ : ℝ) (w : Euc 4),
      s₀ - ⟪w, trigCurve (2 * φ)⟫ =
        s ^ 4 * evalQuartic
          ![s₀ + w 0 - w 2, 2 * w 1 - 4 * w 3, 2 * s₀ + 6 * w 2,
            2 * w 1 + 4 * w 3, s₀ - w 0 - w 2] t) ∧
    (∀ c : Fin 5 → ℝ,
      let s₀ := (3 * c 0 + c 2 + 3 * c 4) / 8
      let w : Euc 4 := WithLp.toLp 2
        ![(c 0 - c 4) / 2, (c 1 + c 3) / 4, (c 2 - c 0 - c 4) / 8, (c 3 - c 1) / 8]
      s₀ - ⟪w, trigCurve (2 * φ)⟫ = s ^ 4 * evalQuartic c t) := by
  intro t s
  have hcs : Real.cos φ = -t * s := by
    dsimp [t, s]; field_simp [hs]
  have hs2_t : s ^ 2 * (1 + t ^ 2) = 1 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    change s ^ 2 + Real.cos φ ^ 2 = 1 at h1
    rw [hcs] at h1
    linarith only [h1, show s ^ 2 + (-t * s) ^ 2 = s ^ 2 * (1 + t ^ 2) by ring]
  have hs4_t : s ^ 4 * (1 + t ^ 2) ^ 2 = 1 := by
    calc s ^ 4 * (1 + t ^ 2) ^ 2 = (s ^ 2 * (1 + t ^ 2)) ^ 2 := by ring
      _ = 1 := by rw [hs2_t]; ring
  have hcos2 : Real.cos (2 * φ) = s ^ 4 * (t ^ 4 - 1) := by
    rw [Real.cos_two_mul', hcs]
    calc (-t * s) ^ 2 - s ^ 2 = (s ^ 2 * (t ^ 2 - 1)) * 1 := by ring
      _ = (s ^ 2 * (t ^ 2 - 1)) * (s ^ 2 * (1 + t ^ 2)) := by rw [hs2_t]
      _ = s ^ 4 * (t ^ 4 - 1) := by ring
  have hsin2 : Real.sin (2 * φ) = -2 * s ^ 4 * t * (1 + t ^ 2) := by
    rw [Real.sin_two_mul, hcs]
    calc 2 * s * (-t * s) = (-2 * s ^ 2 * t) * 1 := by ring
      _ = (-2 * s ^ 2 * t) * (s ^ 2 * (1 + t ^ 2)) := by rw [hs2_t]
      _ = -2 * s ^ 4 * t * (1 + t ^ 2) := by ring
  have hcos4 : Real.cos (2 * (2 * φ)) = s ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) := by
    rw [Real.cos_two_mul', hcos2, hsin2]
    calc (s ^ 4 * (t ^ 4 - 1)) ^ 2 - (-2 * s ^ 4 * t * (1 + t ^ 2)) ^ 2
        = s ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) * (s ^ 4 * (1 + t ^ 2) ^ 2) := by ring
      _ = s ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) := by rw [hs4_t]; ring
  have hsin4 : Real.sin (2 * (2 * φ)) = -4 * s ^ 4 * t * (t ^ 2 - 1) := by
    rw [Real.sin_two_mul, hsin2, hcos2]
    calc 2 * (-2 * s ^ 4 * t * (1 + t ^ 2)) * (s ^ 4 * (t ^ 4 - 1))
        = (-4 * s ^ 4 * t * (t ^ 2 - 1)) * (s ^ 4 * (1 + t ^ 2) ^ 2) := by
          have : (1 + t ^ 2) * (t ^ 4 - 1) = (t ^ 2 - 1) * (1 + t ^ 2) ^ 2 := by ring
          linear_combination -4 * s ^ 8 * t * this
      _ = -4 * s ^ 4 * t * (t ^ 2 - 1) := by rw [hs4_t]; ring
  have hexpand : ∀ (s₀ : ℝ) (w : Euc 4),
      s₀ - ⟪w, trigCurve (2 * φ)⟫ =
        s ^ 4 * evalQuartic
          ![s₀ + w 0 - w 2, 2 * w 1 - 4 * w 3, 2 * s₀ + 6 * w 2,
            2 * w 1 + 4 * w 3, s₀ - w 0 - w 2] t := by
    intro s₀ w
    rw [PiLp.inner_apply, Fin.sum_univ_four, evalQuartic_vec5]
    simp only [RCLike.inner_apply, conj_trivial, trigCurve_apply_zero, trigCurve_apply_one,
      trigCurve_apply_two, trigCurve_apply_three, hcos2, hsin2, hcos4, hsin4]
    calc s₀ - (s ^ 4 * (t ^ 4 - 1) * w 0 + -2 * s ^ 4 * t * (1 + t ^ 2) * w 1 +
            s ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) * w 2 + -4 * s ^ 4 * t * (t ^ 2 - 1) * w 3)
        = s₀ * (s ^ 4 * (1 + t ^ 2) ^ 2) -
          (s ^ 4 * (t ^ 4 - 1) * w 0 + -2 * s ^ 4 * t * (1 + t ^ 2) * w 1 +
            s ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) * w 2 + -4 * s ^ 4 * t * (t ^ 2 - 1) * w 3) := by
          rw [hs4_t]; ring
      _ = _ := by ring
  refine ⟨hexpand, fun c ↦ ?_⟩
  dsimp only
  rw [hexpand]
  congr 1
  rw [evalQuartic_vec5]; unfold evalQuartic
  change (((3 * c 0 + c 2 + 3 * c 4) / 8 + (c 0 - c 4) / 2 - (c 2 - c 0 - c 4) / 8) +
      (2 * ((c 1 + c 3) / 4) - 4 * ((c 3 - c 1) / 8)) * t +
      (2 * ((3 * c 0 + c 2 + 3 * c 4) / 8) + 6 * ((c 2 - c 0 - c 4) / 8)) * t ^ 2 +
      (2 * ((c 1 + c 3) / 4) + 4 * ((c 3 - c 1) / 8)) * t ^ 3 +
      ((3 * c 0 + c 2 + 3 * c 4) / 8 - (c 0 - c 4) / 2 - (c 2 - c 0 - c 4) / 8) * t ^ 4) = _
  ring

/-- Any $5$ distinct vertices `(fun r : Fin 5 ↦ trigCurve (ptrigAngle q (emb r)))` (`3 ≤ q`) are
affinely independent in `Euc 4`. -/
theorem affineIndependent_ptrig_five {q : ℕ} (hq : 3 ≤ q) {emb : Fin 5 → Fin (2 * q)}
    (hemb : Function.Injective emb) :
    AffineIndependent ℝ (fun r : Fin 5 ↦ trigCurve (ptrigAngle q (emb r))) := by
  rw [affineIndependent_iff]
  intro s w hw0 hcomb r₀ hr₀
  -- If `w r₀ ≠ 0`, build a quartic vanishing on `{emb r : r ≠ r₀}` and `> 0` at `emb r₀`:
  by_contra hwr_ne
  let others : Finset (Fin 5) := Finset.univ.erase r₀
  have hcard_oth : others.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
  let e4 := others.orderEmbOfFin hcard_oth
  let tnode := ptrigWeierstrassNode q
  have hmono := strictMono_ptrigWeierstrassNode (by omega : 1 ≤ q)
  let r_val : Fin 4 → ℝ := fun m ↦ tnode (emb (e4 m))
  have hne_r0 : ∀ m : Fin 4, tnode (emb r₀) ≠ r_val m := fun m ↦
    hmono.injective.ne (hemb.ne fun h ↦
      (Finset.mem_erase.mp (others.orderEmbOfFin_mem hcard_oth m)).1 h.symm)
  let prod0 : ℝ := (tnode (emb r₀) - r_val 0) * (tnode (emb r₀) - r_val 1) *
    (tnode (emb r₀) - r_val 2) * (tnode (emb r₀) - r_val 3)
  have hprod0_ne : prod0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hne_r0 0))
      (sub_ne_zero.mpr (hne_r0 1))) (sub_ne_zero.mpr (hne_r0 2))) (sub_ne_zero.mpr (hne_r0 3))
  -- Expand `(t - r_0)(t - r_1)(t - r_2)(t - r_3)` into `evalQuartic c_poly`:
  let s01 := r_val 0 + r_val 1; let p01 := r_val 0 * r_val 1
  let s23 := r_val 2 + r_val 3; let p23 := r_val 2 * r_val 3
  let c_poly : Fin 5 → ℝ :=
    ![p01 * p23, -(p01 * s23 + s01 * p23), p01 + s01 * s23 + p23, -(s01 + s23), 1]
  have hc_eval : ∀ t, evalQuartic c_poly t =
      (t - r_val 0) * (t - r_val 1) * (t - r_val 2) * (t - r_val 3) := fun t ↦ by
    unfold evalQuartic; dsimp [c_poly, s01, p01, s23, p23]; simp; ring
  let η : ℝ := Real.pi / (2 * (q : ℝ))
  let s₀ : ℝ := (3 * c_poly 0 + c_poly 2 + 3 * c_poly 4) / 8
  let w_tilde : Euc 4 := WithLp.toLp 2
    ![(c_poly 0 - c_poly 4) / 2, (c_poly 1 + c_poly 3) / 4,
      (c_poly 2 - c_poly 0 - c_poly 4) / 8, (c_poly 3 - c_poly 1) / 8]
  let w_rot : Euc 4 := (trigRotLinear (-η)) w_tilde
  have hval_j : ∀ j : Fin (2 * q),
      s₀ - ⟪w_rot, trigCurve (ptrigAngle q j)⟫ =
        (Real.sin (ptrigHalfShifted q j)) ^ 4 * evalQuartic c_poly (tnode j) := by
    intro j
    have h2φ : 2 * ptrigHalfShifted q j = ptrigAngle q j + η := by
      unfold ptrigHalfShifted; ring
    have hrot : ⟪w_rot, trigCurve (ptrigAngle q j)⟫ =
        ⟪w_tilde, trigCurve (2 * ptrigHalfShifted q j)⟫ := by
      dsimp [w_rot]
      rw [← (trigRotLinear η).inner_map_map ((trigRotLinear (-η)) w_tilde)
        (trigCurve (ptrigAngle q j)),
        trigRotLinear_neg_apply, trigRotLinear_trigCurve, h2φ]
    rw [hrot]
    have hs_pos := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
      (ptrigHalfShifted_bounds (by omega) j).2
    exact (weierstrass_trigCurve_quartic_bijection hs_pos.ne').2 c_poly
  -- Evaluate `∑ r ∈ s, w r * (s₀ - ⟪w_rot, trigCurve (ptrigAngle q (emb r))⟫) = 0`:
  have hsum_zero :
      ∑ r ∈ s, w r * (s₀ - ⟪w_rot, trigCurve (ptrigAngle q (emb r))⟫) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul, zero_sub,
      ← real_inner_smul_right, ← inner_sum, hcomb, inner_zero_right, neg_zero]
  have hterm : ∀ r ∈ s,
      w r * (s₀ - ⟪w_rot, trigCurve (ptrigAngle q (emb r))⟫) =
        if r = r₀ then w r₀ * ((Real.sin (ptrigHalfShifted q (emb r₀))) ^ 4 * prod0) else 0 := by
    intro r _
    rw [hval_j (emb r), hc_eval]
    by_cases hrr : r = r₀
    · subst hrr; rw [ite_eq_left rfl]
    · rw [ite_eq_right hrr]
      have hmem_oth : r ∈ others := Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ r⟩
      obtain ⟨m, hm⟩ := Set.mem_range.mp
        (others.range_orderEmbOfFin hcard_oth ▸ Finset.mem_coe.mpr hmem_oth)
      have heq_m : tnode (emb r) = r_val m := by dsimp [r_val]; rw [hm]
      have hm_z : (r_val m - r_val 0) * (r_val m - r_val 1) * (r_val m - r_val 2) *
          (r_val m - r_val 3) = 0 := by
        fin_cases m
        · change (r_val 0 - r_val 0) * _ * _ * _ = 0; ring
        · change _ * (r_val 1 - r_val 1) * _ * _ = 0; ring
        · change _ * _ * (r_val 2 - r_val 2) * _ = 0; ring
        · change _ * _ * _ * (r_val 3 - r_val 3) = 0; ring
      rw [heq_m, hm_z, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hr₀] at hsum_zero
  have hsin_pos : 0 < Real.sin (ptrigHalfShifted q (emb r₀)) :=
    Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) _).1
      (ptrigHalfShifted_bounds (by omega) _).2
  have hne_all : w r₀ * ((Real.sin (ptrigHalfShifted q (emb r₀))) ^ 4 * prod0) ≠ 0 :=
    mul_ne_zero hwr_ne (mul_ne_zero (pow_ne_zero 4 hsin_pos.ne') hprod0_ne)
  exact hne_all hsum_zero

/-- **Trigonometric $2$-Neighborly $4$-Polytope (`trigonometric4Polytope q hq`,
$P_{\mathrm{trig}}(2q) \subset \mathbb{R}^4$)** for `3 ≤ q` (`AlexandrovSpectralPolytopes-2026.tex`
L2488–2493). -/
def trigonometric4Polytope (q : ℕ) (hq : 3 ≤ q) : ConvexPolytope 4 where
  carrier := convexHull ℝ (Set.range fun j : Fin (2 * q) ↦ trigCurve (ptrigAngle q j))
  pts := Finset.univ.image (fun j : Fin (2 * q) ↦ trigCurve (ptrigAngle q j))
  carrier_eq_convexHull := by simp
  interior_nonempty := by
    let emb : Fin 5 → Fin (2 * q) := fun r ↦ ⟨r.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
      Fin.ext (congrArg (fun z : Fin (2 * q) ↦ z.val) h)
    have haff := affineIndependent_ptrig_five hq hemb_inj
    obtain ⟨c₀, hc₀⟩ := interior_convexHull_nonempty_of_affineIndependent (by decide) _ haff
    refine ⟨c₀, interior_mono (convexHull_mono ?_) hc₀⟩
    rintro _ ⟨r, rfl⟩
    exact ⟨emb r, rfl⟩

/-- Exact exposed-face characterization on `convexHull ℝ (Set.range p)` via strict affine
minimization (`s₀ - ℓ`). -/
private theorem isExposed_filter_eq_iff_strict_pos {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Euc d) (_hp_inj : Function.Injective p)
    (_hp_vert : ∀ i : ι, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (S : Finset ι) (hS : S.Nonempty) :
    (∃ E : Set (Euc d), IsExposed ℝ (convexHull ℝ (Set.range p)) E ∧
      S = Finset.univ.filter (fun i : ι ↦ p i ∈ E)) ↔
    (∃ (s₀ : ℝ) (w : Euc d),
      (∀ i ∈ S, s₀ - ⟪w, p i⟫ = 0) ∧ (∀ i, i ∉ S → 0 < s₀ - ⟪w, p i⟫)) := by
  constructor
  · rintro ⟨E, hE, hS_eq⟩
    obtain ⟨i₀, hi₀⟩ := hS
    have hi₀_E : p i₀ ∈ E := by
      have hm : i₀ ∈ Finset.univ.filter (fun i : ι ↦ p i ∈ E) := hS_eq ▸ hi₀
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨ℓ, hℓ⟩ := hE ⟨p i₀, hi₀_E⟩
    let w : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm ℓ
    have hw_apply : ∀ z : Euc d, ⟪w, z⟫ = ℓ z := fun _ ↦
      InnerProductSpace.toDual_symm_apply.trans rfl
    let s₀ : ℝ := ℓ (p i₀)
    have hi₀_max : ∀ z ∈ convexHull ℝ (Set.range p), ℓ z ≤ s₀ := by
      have hm : p i₀ ∈ {x ∈ convexHull ℝ (Set.range p) |
          ∀ z ∈ convexHull ℝ (Set.range p), ℓ z ≤ ℓ x} := hℓ ▸ hi₀_E
      exact hm.2
    refine ⟨s₀, w, fun i hi ↦ ?_, fun i hi_not ↦ ?_⟩
    · rw [hw_apply]
      have hiE : p i ∈ E := (Finset.mem_filter.mp ((Finset.ext_iff.mp hS_eq i).mp hi)).2
      have hm : p i ∈ {x ∈ convexHull ℝ (Set.range p) |
          ∀ z ∈ convexHull ℝ (Set.range p), ℓ z ≤ ℓ x} := hℓ ▸ hiE
      have h1 : ℓ (p i) ≤ s₀ := hi₀_max (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
      have h2 : s₀ ≤ ℓ (p i) := hm.2 (p i₀) (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
      linarith only [h1, h2]
    · rw [hw_apply]
      have hle : ℓ (p i) ≤ s₀ := hi₀_max (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
      refine sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦ hi_not ?_)
      have hiE : p i ∈ E := by
        rw [hℓ]
        exact ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun z hz ↦ (hi₀_max z hz).trans_eq heq.symm⟩
      rw [hS_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiE⟩
  · rintro ⟨s₀, w, hz, hpos⟩
    let ℓ : Euc d →L[ℝ] ℝ := innerSL ℝ w
    have hexp := isExposed_convexHull_of_strict_max p S hS ℓ s₀
      (fun i hi ↦ by change ⟪w, p i⟫ = s₀; linarith only [hz i hi])
      (fun i hi ↦ by change ⟪w, p i⟫ < s₀; linarith only [hpos i hi])
    refine ⟨convexHull ℝ (p '' (S : Set ι)), hexp, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    · intro hi_conv
      by_contra hi_not
      -- `s₀ - ⟪w, ·⟫` vanishes on `convexHull (p '' S)` yet is `> 0` at `p i`:
      rw [convexHull_eq] at hi_conv
      obtain ⟨κ, t, α, z, _, hα1, hz_mem, hi_cm⟩ := hi_conv
      have hsum : ∑ m ∈ t, α m • z m = p i := by
        rwa [Finset.centerMass_eq_of_sum_1 _ _ hα1] at hi_cm
      have hval : ⟪w, p i⟫ = s₀ := by
        rw [← hsum, inner_sum]
        have hcongr : ∀ m ∈ t, ⟪w, α m • z m⟫ = α m * s₀ := fun m hm ↦ by
          obtain ⟨j, hjS, hj_eq⟩ := hz_mem m hm
          rw [← hj_eq]
          rw [real_inner_smul_right]
          have hzj := hz j (Finset.mem_coe.mp hjS)
          have hzj' : ⟪w, p j⟫ = s₀ := by linarith only [hzj]
          rw [hzj']
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hα1, one_mul]
      have hp := hpos i hi_not
      linarith only [hval, hp]

/-- Canonical bijection `Fin (2 * q) ≃ (trigonometric4Polytope q hq).Vertex` (`N_V = 2q`). -/
def ptrigVertexEquiv (q : ℕ) (hq : 3 ≤ q) :
    Fin (2 * q) ≃ (trigonometric4Polytope q hq).Vertex := by
  let p_trig : Fin (2 * q) → Euc 4 := fun j ↦ trigCurve (ptrigAngle q j)
  have hmem : ∀ j : Fin (2 * q), p_trig j ∈ (trigonometric4Polytope q hq).vertices := by
    intro j
    have hcyc : IsCyclicQuarticFace q hq {j} := Or.inl (by simp)
    obtain ⟨c, hz, hpos⟩ := (quartic_exposed_iff_isCyclicQuarticFace hq
      (strictMono_ptrigWeierstrassNode (by omega)) {j}).mpr hcyc
    let η : ℝ := Real.pi / (2 * (q : ℝ))
    let s₀ : ℝ := (3 * c 0 + c 2 + 3 * c 4) / 8
    let w_tilde : Euc 4 := WithLp.toLp 2
      ![(c 0 - c 4) / 2, (c 1 + c 3) / 4, (c 2 - c 0 - c 4) / 8, (c 3 - c 1) / 8]
    let w_rot : Euc 4 := (trigRotLinear (-η)) w_tilde
    have hval : ∀ k : Fin (2 * q),
        s₀ - ⟪w_rot, p_trig k⟫ =
          (Real.sin (ptrigHalfShifted q k)) ^ 4 * evalQuartic c (ptrigWeierstrassNode q k) := by
      intro k
      have h2φ : 2 * ptrigHalfShifted q k = ptrigAngle q k + η := by
        unfold ptrigHalfShifted; ring
      have hrot : ⟪w_rot, p_trig k⟫ = ⟪w_tilde, trigCurve (2 * ptrigHalfShifted q k)⟫ := by
        dsimp [w_rot, p_trig]
        rw [← (trigRotLinear η).inner_map_map ((trigRotLinear (-η)) w_tilde)
          (trigCurve (ptrigAngle q k)),
          trigRotLinear_neg_apply, trigRotLinear_trigCurve, h2φ]
      rw [hrot]
      have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) k).1
        (ptrigHalfShifted_bounds (by omega) k).2
      exact (weierstrass_trigCurve_quartic_bijection hs.ne').2 c
    have hexp := isExposed_convexHull_of_strict_max p_trig {j} (Finset.singleton_nonempty j)
      (innerSL ℝ w_rot) s₀
      (fun k hk ↦ by
        have h0 := hval k
        rw [hz k hk, mul_zero] at h0
        change ⟪w_rot, p_trig k⟫ = s₀; linarith only [h0])
      (fun k hk ↦ by
        have h0 := hval k
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) k).1
          (ptrigHalfShifted_bounds (by omega) k).2
        have hp : 0 < (Real.sin (ptrigHalfShifted q k)) ^ 4 *
            evalQuartic c (ptrigWeierstrassNode q k) :=
          mul_pos (pow_pos hs 4) (hpos k hk)
        change ⟪w_rot, p_trig k⟫ < s₀; linarith only [h0, hp])
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hexp
    exact hexp.isExtreme.mem_extremePoints
  have hp_inj : Function.Injective p_trig := by
    intro j₁ j₂ h
    by_contra hne
    -- Direct injectivity from `ptrigWeierstrassNode`:
    have hs1 := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j₁).1
      (ptrigHalfShifted_bounds (by omega) j₁).2
    have hs2 := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j₂).1
      (ptrigHalfShifted_bounds (by omega) j₂).2
    let η : ℝ := Real.pi / (2 * (q : ℝ))
    have hrot : trigCurve (2 * ptrigHalfShifted q j₁) =
        trigCurve (2 * ptrigHalfShifted q j₂) := by
      have h1 : 2 * ptrigHalfShifted q j₁ = ptrigAngle q j₁ + η := by
        unfold ptrigHalfShifted; ring
      have h2 : 2 * ptrigHalfShifted q j₂ = ptrigAngle q j₂ + η := by
        unfold ptrigHalfShifted; ring
      rw [h1, h2, ← trigRotLinear_trigCurve η (ptrigAngle q j₁),
        ← trigRotLinear_trigCurve η (ptrigAngle q j₂)]
      exact congrArg (trigRotLinear η) h
    -- Apply Weierstrass to `c = ![0, 1, 0, 0, 0]` (`evalQuartic c t = t`) and `![1, 0, 0, 0, 0]`:
    let c0 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
    let c1 : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
    have hw0_1 := (weierstrass_trigCurve_quartic_bijection hs1.ne').2 c0
    have hw0_2 := (weierstrass_trigCurve_quartic_bijection hs2.ne').2 c0
    have hw1_1 := (weierstrass_trigCurve_quartic_bijection hs1.ne').2 c1
    have hw1_2 := (weierstrass_trigCurve_quartic_bijection hs2.ne').2 c1
    dsimp only at hw0_1 hw0_2 hw1_1 hw1_2
    rw [hrot] at hw0_1 hw1_1
    have heq_s4 : (Real.sin (ptrigHalfShifted q j₁)) ^ 4 =
        (Real.sin (ptrigHalfShifted q j₂)) ^ 4 := by
      have h1 : evalQuartic c0 (ptrigWeierstrassNode q j₁) = 1 := by unfold evalQuartic; simp [c0]
      have h2 : evalQuartic c0 (ptrigWeierstrassNode q j₂) = 1 := by unfold evalQuartic; simp [c0]
      change _ = (Real.sin (ptrigHalfShifted q j₁)) ^ 4 *
        evalQuartic c0 (ptrigWeierstrassNode q j₁) at hw0_1
      change _ = (Real.sin (ptrigHalfShifted q j₂)) ^ 4 *
        evalQuartic c0 (ptrigWeierstrassNode q j₂) at hw0_2
      rw [h1, mul_one] at hw0_1
      rw [h2, mul_one] at hw0_2
      exact hw0_1.symm.trans hw0_2
    have heq_st : (Real.sin (ptrigHalfShifted q j₁)) ^ 4 * ptrigWeierstrassNode q j₁ =
        (Real.sin (ptrigHalfShifted q j₂)) ^ 4 * ptrigWeierstrassNode q j₂ := by
      have h1 : evalQuartic c1 (ptrigWeierstrassNode q j₁) = ptrigWeierstrassNode q j₁ := by
        unfold evalQuartic; simp [c1]
      have h2 : evalQuartic c1 (ptrigWeierstrassNode q j₂) = ptrigWeierstrassNode q j₂ := by
        unfold evalQuartic; simp [c1]
      change _ = (Real.sin (ptrigHalfShifted q j₁)) ^ 4 *
        evalQuartic c1 (ptrigWeierstrassNode q j₁) at hw1_1
      change _ = (Real.sin (ptrigHalfShifted q j₂)) ^ 4 *
        evalQuartic c1 (ptrigWeierstrassNode q j₂) at hw1_2
      rw [h1] at hw1_1; rw [h2] at hw1_2
      exact hw1_1.symm.trans hw1_2
    rw [heq_s4] at heq_st
    have ht_eq := mul_left_cancel₀ (pow_ne_zero 4 hs2.ne') heq_st
    exact hne ((strictMono_ptrigWeierstrassNode (by omega)).injective ht_eq)
  refine Equiv.ofBijective (fun j ↦ ⟨p_trig j, hmem j⟩)
    ⟨fun j₁ j₂ h ↦ hp_inj (congrArg Subtype.val h), fun v ↦ ?_⟩
  obtain ⟨j, hj⟩ := extremePoints_convexHull_subset v.2
  exact ⟨j, Subtype.ext hj⟩

@[simp]
theorem coe_ptrigVertexEquiv {q : ℕ} (hq : 3 ≤ q) (j : Fin (2 * q)) :
    (ptrigVertexEquiv q hq j).1 = trigCurve (ptrigAngle q j) := rfl

theorem trigonometric4Polytope_card_vertex (q : ℕ) (hq : 3 ≤ q) :
    Fintype.card (trigonometric4Polytope q hq).Vertex = 2 * q := by
  rw [← Fintype.card_congr (ptrigVertexEquiv q hq), Fintype.card_fin]

/-- Exact characterization of all exposed vertex subsets of `trigonometric4Polytope q hq`:
`S_idx : Finset (Fin (2 * q))` is the vertex set of an exposed face iff
`IsCyclicQuarticFace q hq S_idx`. -/
theorem ptrig_exposed_iff_isCyclicQuarticFace {q : ℕ} (hq : 3 ≤ q)
    (S_idx : Finset (Fin (2 * q))) :
    (∃ E : Set (Euc 4), IsExposed ℝ (trigonometric4Polytope q hq).carrier E ∧
      S_idx.map (ptrigVertexEquiv q hq).toEmbedding =
        Finset.univ.filter (fun v : (trigonometric4Polytope q hq).Vertex ↦ v.1 ∈ E)) ↔
      IsCyclicQuarticFace q hq S_idx := by
  by_cases hS_empty : S_idx = ∅
  · subst hS_empty
    refine ⟨fun _ ↦ Or.inl (by simp),
      fun _ ↦ ⟨∅, fun hne ↦ absurd hne (Set.not_nonempty_empty), by simp⟩⟩
  · have hS_ne : S_idx.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let p_trig : Fin (2 * q) → Euc 4 := fun j ↦ trigCurve (ptrigAngle q j)
    have hp_inj : Function.Injective p_trig := fun j₁ j₂ h ↦
      (ptrigVertexEquiv q hq).injective (Subtype.ext h)
    have hp_vert : ∀ j : Fin (2 * q), p_trig j ∈ (trigonometric4Polytope q hq).vertices :=
      fun j ↦ (ptrigVertexEquiv q hq j).2
    have hmap_iff : ∀ E : Set (Euc 4),
        (S_idx.map (ptrigVertexEquiv q hq).toEmbedding =
          Finset.univ.filter (fun v : (trigonometric4Polytope q hq).Vertex ↦ v.1 ∈ E)) ↔
        (S_idx = Finset.univ.filter (fun j : Fin (2 * q) ↦ p_trig j ∈ E)) := by
      intro E
      constructor
      · intro h
        ext j
        have hm := Finset.ext_iff.mp h (ptrigVertexEquiv q hq j)
        simpa [p_trig] using hm
      · intro h
        ext v
        obtain ⟨j, rfl⟩ := (ptrigVertexEquiv q hq).surjective v
        have hm := Finset.ext_iff.mp h j
        simpa [p_trig] using hm
    simp_rw [hmap_iff]
    change (∃ E : Set (Euc 4), IsExposed ℝ (convexHull ℝ (Set.range p_trig)) E ∧
        S_idx = Finset.univ.filter (fun j : Fin (2 * q) ↦ p_trig j ∈ E)) ↔ _
    rw [isExposed_filter_eq_iff_strict_pos p_trig hp_inj hp_vert S_idx hS_ne,
      ← quartic_exposed_iff_isCyclicQuarticFace hq
        (strictMono_ptrigWeierstrassNode (by omega)) S_idx]
    let η : ℝ := Real.pi / (2 * (q : ℝ))
    constructor
    · rintro ⟨s₀, w, hz, hpos⟩
      let w_tilde : Euc 4 := trigRotLinear η w
      let c : Fin 5 → ℝ :=
        ![s₀ + w_tilde 0 - w_tilde 2, 2 * w_tilde 1 - 4 * w_tilde 3, 2 * s₀ + 6 * w_tilde 2,
          2 * w_tilde 1 + 4 * w_tilde 3, s₀ - w_tilde 0 - w_tilde 2]
      have hrel : ∀ j : Fin (2 * q),
          s₀ - ⟪w, p_trig j⟫ =
            (Real.sin (ptrigHalfShifted q j)) ^ 4 *
              evalQuartic c (ptrigWeierstrassNode q j) := by
        intro j
        have h2φ : 2 * ptrigHalfShifted q j = ptrigAngle q j + η := by
          unfold ptrigHalfShifted; ring
        have hrot : ⟪w, p_trig j⟫ = ⟪w_tilde, trigCurve (2 * ptrigHalfShifted q j)⟫ := by
          dsimp [w_tilde, p_trig]
          rw [← (trigRotLinear η).inner_map_map w (trigCurve (ptrigAngle q j)),
            trigRotLinear_trigCurve, h2φ]
        rw [hrot]
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
          (ptrigHalfShifted_bounds (by omega) j).2
        exact (weierstrass_trigCurve_quartic_bijection hs.ne').1 s₀ w_tilde
      refine ⟨c, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h0 := (hrel j).symm.trans (hz j hj)
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
          (ptrigHalfShifted_bounds (by omega) j).2
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hs.ne')
      · have hp := hpos j hj
        rw [hrel j] at hp
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
          (ptrigHalfShifted_bounds (by omega) j).2
        have hs4 : 0 < (Real.sin (ptrigHalfShifted q j)) ^ 4 := pow_pos hs 4
        nlinarith only [hp, hs4]
    · rintro ⟨c, hz, hpos⟩
      let s₀ : ℝ := (3 * c 0 + c 2 + 3 * c 4) / 8
      let w_tilde : Euc 4 := WithLp.toLp 2
        ![(c 0 - c 4) / 2, (c 1 + c 3) / 4, (c 2 - c 0 - c 4) / 8, (c 3 - c 1) / 8]
      let w : Euc 4 := trigRotLinear (-η) w_tilde
      have hrel : ∀ j : Fin (2 * q),
          s₀ - ⟪w, p_trig j⟫ =
            (Real.sin (ptrigHalfShifted q j)) ^ 4 *
              evalQuartic c (ptrigWeierstrassNode q j) := by
        intro j
        have h2φ : 2 * ptrigHalfShifted q j = ptrigAngle q j + η := by
          unfold ptrigHalfShifted; ring
        have hrot : ⟪w, p_trig j⟫ = ⟪w_tilde, trigCurve (2 * ptrigHalfShifted q j)⟫ := by
          dsimp [w, p_trig]
          rw [← (trigRotLinear η).inner_map_map ((trigRotLinear (-η)) w_tilde)
            (trigCurve (ptrigAngle q j)),
            trigRotLinear_neg_apply, trigRotLinear_trigCurve, h2φ]
        rw [hrot]
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
          (ptrigHalfShifted_bounds (by omega) j).2
        exact (weierstrass_trigCurve_quartic_bijection hs.ne').2 c
      refine ⟨s₀, w, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hrel j, hz j hj, mul_zero]
      · rw [hrel j]
        have hs := Real.sin_pos_of_pos_of_lt_pi (ptrigHalfShifted_bounds (by omega) j).1
          (ptrigHalfShifted_bounds (by omega) j).2
        exact mul_pos (pow_pos hs 4) (hpos j hj)

/-- Exact characterization of all exposed vertex subsets of `cyclicPolytope 4 (2 * q)` via the same
predicate `IsCyclicQuarticFace q hq S_idx`. -/
theorem cyclic4_exposed_iff_isCyclicQuarticFace {q : ℕ} (hq : 3 ≤ q)
    (S_idx : Finset (Fin (2 * q))) :
    (∃ E' : Set (Euc 4),
      IsExposed ℝ (cyclicPolytope 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))).carrier E' ∧
      S_idx.map (cyclicVertexEquiv 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))).toEmbedding =
        Finset.univ.filter
          (fun w : (cyclicPolytope 4 (2 * q) (by decide)
            (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))).Vertex ↦
            w.1 ∈ E')) ↔
      IsCyclicQuarticFace q hq S_idx := by
  let hn : 4 + 1 ≤ 2 * q := Nat.le_of_succ_le (v3_ptrig_min_vertices hq)
  have hmono_cyc : StrictMono (cyclicNode (2 * q)) := by
    intro a b hab
    unfold cyclicNode
    have hden : (0 : ℝ) < ((2 * q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_lt_div_iff_of_pos_right hden).mpr (Nat.cast_lt.mpr hab)
  by_cases hS_empty : S_idx = ∅
  · subst hS_empty
    refine ⟨fun _ ↦ Or.inl (by simp),
      fun _ ↦ ⟨∅, fun hne ↦ absurd hne (Set.not_nonempty_empty), by simp⟩⟩
  · have hS_ne : S_idx.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let p_cyc : Fin (2 * q) → Euc 4 := fun j ↦ momentCurve 4 (cyclicNode (2 * q) j)
    have hp_inj : Function.Injective p_cyc :=
      (injective_momentCurve (by decide)).comp hmono_cyc.injective
    have hp_vert : ∀ j : Fin (2 * q),
        p_cyc j ∈ (cyclicPolytope 4 (2 * q) (by decide) hn).vertices :=
      fun j ↦ (cyclicVertexEquiv 4 (2 * q) (by decide) hn j).2
    have hmap_iff : ∀ E' : Set (Euc 4),
        (S_idx.map (cyclicVertexEquiv 4 (2 * q) (by decide) hn).toEmbedding =
          Finset.univ.filter
            (fun w : (cyclicPolytope 4 (2 * q) (by decide) hn).Vertex ↦ w.1 ∈ E')) ↔
        (S_idx = Finset.univ.filter (fun j : Fin (2 * q) ↦ p_cyc j ∈ E')) := by
      intro E'
      constructor
      · intro h
        ext j
        have hm := Finset.ext_iff.mp h (cyclicVertexEquiv 4 (2 * q) (by decide) hn j)
        simpa [p_cyc] using hm
      · intro h
        ext w
        obtain ⟨j, rfl⟩ := (cyclicVertexEquiv 4 (2 * q) (by decide) hn).surjective w
        have hm := Finset.ext_iff.mp h j
        simpa [p_cyc] using hm
    simp_rw [hmap_iff]
    change (∃ E' : Set (Euc 4), IsExposed ℝ (convexHull ℝ (Set.range p_cyc)) E' ∧
        S_idx = Finset.univ.filter (fun j : Fin (2 * q) ↦ p_cyc j ∈ E')) ↔ _
    rw [isExposed_filter_eq_iff_strict_pos p_cyc hp_inj hp_vert S_idx hS_ne,
      ← quartic_exposed_iff_isCyclicQuarticFace hq hmono_cyc S_idx]
    constructor
    · rintro ⟨s₀, w, hz, hpos⟩
      let c : Fin 5 → ℝ := ![s₀, -w 0, -w 1, -w 2, -w 3]
      have hrel : ∀ j : Fin (2 * q), s₀ - ⟪w, p_cyc j⟫ = evalQuartic c (cyclicNode (2 * q) j) := by
        intro j
        dsimp [c]; rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [p_cyc, RCLike.inner_apply, conj_trivial, momentCurve_apply]
        change s₀ - (cyclicNode (2 * q) j ^ 1 * w 0 + cyclicNode (2 * q) j ^ 2 * w 1 +
          cyclicNode (2 * q) j ^ 3 * w 2 + cyclicNode (2 * q) j ^ 4 * w 3) = _
        ring
      exact ⟨c, fun j hj ↦ (hrel j) ▸ hz j hj, fun j hj ↦ (hrel j) ▸ hpos j hj⟩
    · rintro ⟨c, hz, hpos⟩
      let w : Euc 4 := WithLp.toLp 2 ![-c 1, -c 2, -c 3, -c 4]
      have hrel : ∀ j : Fin (2 * q), c 0 - ⟪w, p_cyc j⟫ = evalQuartic c (cyclicNode (2 * q) j) := by
        intro j
        unfold evalQuartic; rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [p_cyc, RCLike.inner_apply, conj_trivial, momentCurve_apply]
        change c 0 - (cyclicNode (2 * q) j ^ 1 * (-c 1) + cyclicNode (2 * q) j ^ 2 * (-c 2) +
          cyclicNode (2 * q) j ^ 3 * (-c 3) + cyclicNode (2 * q) j ^ 4 * (-c 4)) = _
        ring
      exact ⟨c 0, w, fun j hj ↦ (hrel j).trans (hz j hj), fun j hj ↦ (hrel j).symm ▸ hpos j hj⟩

/-- **Face-Lattice Equivalence $P_{\mathrm{trig}}(2q) \in \mathcal{R}(\mathcal{L}(C_4(2q)))$
(`L2491`, `L2525`)**. -/
theorem trigonometric4Polytope_faceLatticeEquivalent_cyclic (q : ℕ) (hq : 3 ≤ q) :
    IsFaceLatticeEquivalent (trigonometric4Polytope q hq)
      (cyclicPolytope 4 (2 * q) (by decide) (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))) := by
  let e_trig := ptrigVertexEquiv q hq
  let e_cyc := cyclicVertexEquiv 4 (2 * q) (by decide)
    (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))
  refine ⟨e_trig.symm.trans e_cyc, fun S ↦ ?_⟩
  let S_idx : Finset (Fin (2 * q)) := S.map e_trig.symm.toEmbedding
  have hS_trig : S_idx.map e_trig.toEmbedding = S := by
    ext v; simp [S_idx, e_trig]
  have hS_cyc : S_idx.map e_cyc.toEmbedding = S.map (e_trig.symm.trans e_cyc).toEmbedding :=
    Finset.map_map e_trig.symm.toEmbedding e_cyc.toEmbedding S
  rw [← hS_cyc, ← hS_trig, ptrig_exposed_iff_isCyclicQuarticFace hq S_idx,
    cyclic4_exposed_iff_isCyclicQuarticFace hq S_idx]

/-- **$2$-Neighborliness of `trigonometric4Polytope q hq`** (`Adj u v ↔ u ≠ v`, `combDiam = 1`). -/
theorem trigonometric4Polytope_adj_iff (q : ℕ) (hq : 3 ≤ q)
    (u v : (trigonometric4Polytope q hq).Vertex) :
    (trigonometric4Polytope q hq).oneSkeleton.Adj u v ↔ u ≠ v := by
  refine ⟨fun h ↦ h.1, fun hne ↦ ?_⟩
  rw [adj_iff_pair_isExposed_filter]
  refine ⟨hne, ?_⟩
  let e_trig := ptrigVertexEquiv q hq
  let S_idx : Finset (Fin (2 * q)) := {e_trig.symm u, e_trig.symm v}
  have hmap : S_idx.map e_trig.toEmbedding = {u, v} := by
    ext w; simp [S_idx, Finset.mem_insert, Finset.mem_singleton]
  rw [← hmap]
  exact (ptrig_exposed_iff_isCyclicQuarticFace hq S_idx).mpr
    (Or.inl (Finset.card_insert_le _ _))

-- tier: T1
theorem trigonometric4Polytope_combDiam (q : ℕ) (hq : 3 ≤ q) :
    (trigonometric4Polytope q hq).combDiam = 1 := by
  rw [(trigonometric4Polytope_faceLatticeEquivalent_cyclic q hq).combDiam_eq]
  exact cyclicPolytope_combDiam 4 (2 * q) (by decide) (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))

/-- **`IsSimplicialPolytope (trigonometric4Polytope q hq)` (`L2525`)**:
every facet of $P_{\mathrm{trig}}(2q)$ is a $3$-simplex (`F.vertices.card = 4`) whose vertices are
pairwise adjacent. -/
theorem trigonometric4Polytope_isSimplicial (q : ℕ) (hq : 3 ≤ q) :
    IsSimplicialPolytope (trigonometric4Polytope q hq) := by
  let P := trigonometric4Polytope q hq
  intro F
  refine ⟨?_, fun u _ v _ hne ↦ (trigonometric4Polytope_adj_iff q hq u v).mpr hne⟩
  -- `F.vertices.card ≥ 4` because `finrank (vectorSpan ℝ F.carrier) = 3`:
  obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
  let D : Finset (Euc 4) := (F.vertices.erase v₀).image (fun v : P.Vertex ↦ v.1 - v₀.1)
  have hspan_sub : vectorSpan ℝ F.carrier ≤ Submodule.span ℝ (D : Set (Euc 4)) := by
    have hv0_mem : v₀.1 ∈ ((F.vertices : Set P.Vertex).image Subtype.val) :=
      ⟨v₀, Finset.mem_coe.mpr hv₀, rfl⟩
    rw [F.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ hv0_mem,
      Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv_mem, rfl⟩, rfl⟩
    by_cases hv : v = v₀
    · subst hv; simp
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_coe.mp hv_mem⟩, rfl⟩))
  have hge3 : 3 ≤ D.card := by
    have hfr : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 3 := by
      have := F.finrank_add_one; omega
    calc 3 = Module.finrank ℝ (vectorSpan ℝ F.carrier) := hfr.symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (D : Set (Euc 4))) := Submodule.finrank_mono hspan_sub
      _ ≤ D.card := (finrank_span_le_card (D : Set (Euc 4))).trans (by simp)
  have hcard_ge4 : 4 ≤ F.vertices.card := by
    have hle : D.card ≤ (F.vertices.erase v₀).card := Finset.card_image_le
    have her := Finset.card_erase_add_one hv₀
    omega
  -- `F.vertices ≠ Finset.univ` because `F` is disjoint from `interior P.carrier`:
  let e_trig := ptrigVertexEquiv q hq
  let S_idx : Finset (Fin (2 * q)) := F.vertices.map e_trig.symm.toEmbedding
  have hmap : S_idx.map e_trig.toEmbedding = F.vertices := by ext v; simp [S_idx, e_trig]
  have hexp_F : ∃ E : Set (Euc 4), IsExposed ℝ P.carrier E ∧
      S_idx.map e_trig.toEmbedding = Finset.univ.filter (fun v : P.Vertex ↦ v.1 ∈ E) :=
    ⟨F.carrier, F.isExposed, hmap⟩
  have hcyc := (ptrig_exposed_iff_isCyclicQuarticFace hq S_idx).mp hexp_F
  have hcard_S : S_idx.card = F.vertices.card := Finset.card_map _
  rcases hcyc with hle2 | ⟨a, m, hm_not, hS3⟩ | ⟨a, b, hdisj, hS4⟩ | hUniv
  · omega
  · have hc3 : S_idx.card = 3 := by
      rw [hS3, Finset.card_insert_of_notMem hm_not, card_cycPair2q]
    omega
  · have hc4 : S_idx.card = 4 := by
      rw [hS4, Finset.card_union_of_disjoint hdisj, card_cycPair2q, card_cycPair2q]
    omega
  · exfalso
    have hFv_univ : F.vertices = Finset.univ := by rw [← hmap, hUniv]; ext v; simp [e_trig]
    have hcar_eq : F.carrier = P.carrier := by
      rw [F.carrier_eq_convexHull_vertices, hFv_univ, P.carrier_eq_convexHull_range_vertex]
      simp [Set.image_univ]; rfl
    obtain ⟨c_int, hc_int⟩ := P.interior_nonempty
    exact F.notMem_of_mem_interior hc_int (hcar_eq ▸ interior_subset hc_int)

/-- Exact classification of the facets of `trigonometric4Polytope q hq`: `S_idx ⊆ Fin (2 * q)` is
`(F.vertices).map (ptrigVertexEquiv q hq).symm` for a facet `F` if and only if `S_idx` is the
disjoint union of two cyclic-adjacent pairs `cycPair2q q _ a` and `cycPair2q q _ b`. -/
theorem ptrig_facet_vertices_iff {q : ℕ} (hq : 3 ≤ q) (S_idx : Finset (Fin (2 * q))) :
    (∃ F : (trigonometric4Polytope q hq).Facet,
      F.vertices = S_idx.map (ptrigVertexEquiv q hq).toEmbedding) ↔
      (∃ a b : Fin (2 * q),
        Disjoint (cycPair2q q (by omega) a) (cycPair2q q (by omega) b) ∧
        S_idx = cycPair2q q (by omega) a ∪ cycPair2q q (by omega) b) := by
  let P := trigonometric4Polytope q hq
  let e_trig := ptrigVertexEquiv q hq
  constructor
  · rintro ⟨F, hF_eq⟩
    have hcard4 : S_idx.card = 4 := by
      have hc := (trigonometric4Polytope_isSimplicial q hq F).1
      rw [hF_eq, Finset.card_map] at hc
      exact hc
    have hexp : ∃ E : Set (Euc 4), IsExposed ℝ P.carrier E ∧
        S_idx.map e_trig.toEmbedding = Finset.univ.filter (fun v : P.Vertex ↦ v.1 ∈ E) :=
      ⟨F.carrier, F.isExposed, hF_eq.symm⟩
    rcases (ptrig_exposed_iff_isCyclicQuarticFace hq S_idx).mp hexp with
      hle2 | ⟨a, m, hm_not, hS3⟩ | h4 | hUniv
    · omega
    · have : S_idx.card = 3 := by
        rw [hS3, Finset.card_insert_of_notMem hm_not, card_cycPair2q]
      omega
    · exact h4
    · have : S_idx.card = 2 * q := by rw [hUniv, Finset.card_univ, Fintype.card_fin]
      omega
  · rintro ⟨a, b, hdisj, rfl⟩
    let S_ab := cycPair2q q (by omega) a ∪ cycPair2q q (by omega) b
    have hcard4 : S_ab.card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, card_cycPair2q, card_cycPair2q]
    obtain ⟨E, hE_exp, hE_filt⟩ := (ptrig_exposed_iff_isCyclicQuarticFace hq S_ab).mpr
      (Or.inr (Or.inr (Or.inl ⟨a, b, hdisj, rfl⟩)))
    -- `E` is the convex hull of 4 affinely independent vertices (`finrank (vectorSpan E) = 3`):
    let emb4 := S_ab.orderEmbOfFin hcard4
    have hdiff_ne : (Finset.univ \ S_ab).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hle := Finset.card_le_card hemp
      rw [Finset.card_univ, Fintype.card_fin, hcard4] at hle
      omega
    let k_out : Fin (2 * q) := (Finset.univ \ S_ab).min' hdiff_ne
    have hk_out_not : k_out ∉ S_ab :=
      (Finset.mem_sdiff.mp (Finset.min'_mem (Finset.univ \ S_ab) hdiff_ne)).2
    let emb5 : Fin 5 → Fin (2 * q) := Fin.cases k_out emb4
    have hemb5_inj : Function.Injective emb5 := by
      intro r₁ r₂ h
      revert h
      refine Fin.cases ?_ (fun i₁ ↦ ?_) r₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) r₂
      · intro _; rfl
      · intro h
        dsimp [emb5] at h
        exact absurd (h ▸ S_ab.orderEmbOfFin_mem hcard4 i₂) hk_out_not
      · intro h
        dsimp [emb5] at h
        exact absurd (h.symm ▸ S_ab.orderEmbOfFin_mem hcard4 i₁) hk_out_not
      · intro h
        dsimp [emb5] at h
        exact congrArg Fin.succ (emb4.injective h)
    have haff5 := affineIndependent_ptrig_five hq hemb5_inj
    have haff4 : AffineIndependent ℝ (fun i : Fin 4 ↦ trigCurve (ptrigAngle q (emb4 i))) :=
      haff5.comp_embedding ⟨Fin.succ, Fin.succ_injective 4⟩
    have hinter_eq : P.vertices ∩ E =
        Set.range (fun i : Fin 4 ↦ trigCurve (ptrigAngle q (emb4 i))) := by
      ext z
      constructor
      · rintro ⟨hzV, hzE⟩
        have hm : (⟨z, hzV⟩ : P.Vertex) ∈ S_ab.map e_trig.toEmbedding :=
          hE_filt.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzE⟩
        obtain ⟨j, hjS, hj_eq⟩ := Finset.mem_map.mp hm
        obtain ⟨i, hi_eq⟩ := Set.mem_range.mp
          (S_ab.range_orderEmbOfFin hcard4 ▸ Finset.mem_coe.mpr hjS)
        refine ⟨i, ?_⟩
        dsimp [emb4]
        rw [hi_eq]
        exact congrArg Subtype.val hj_eq
      · rintro ⟨i, rfl⟩
        have hjS : emb4 i ∈ S_ab := S_ab.orderEmbOfFin_mem hcard4 i
        have hm : e_trig (emb4 i) ∈ Finset.univ.filter (fun v : P.Vertex ↦ v.1 ∈ E) :=
          hE_filt ▸ Finset.mem_map.mpr ⟨emb4 i, hjS, rfl⟩
        exact ⟨(e_trig (emb4 i)).2, (Finset.mem_filter.mp hm).2⟩
    have hE_conv : E = convexHull ℝ
        (Set.range (fun i : Fin 4 ↦ trigCurve (ptrigAngle q (emb4 i)))) := by
      rw [P.exposed_eq_convexHull_vertices hE_exp, hinter_eq]
    have hfr3 : Module.finrank ℝ (vectorSpan ℝ E) + 1 = 4 := by
      rw [hE_conv, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      have hdim := haff4.finrank_vectorSpan_add_one
      rwa [Fintype.card_fin] at hdim
    have hE_ne : E.Nonempty := by
      rw [hE_conv]
      exact ⟨trigCurve (ptrigAngle q (emb4 0)), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    let F : P.Facet := ⟨E, hE_ne, hE_exp, hfr3⟩
    refine ⟨F, ?_⟩
    ext v
    rw [ConvexPolytope.Facet.mem_vertices_iff, hE_filt, Finset.mem_filter]
    simp [F]

/-- Exact facet count $|F(P_{\mathrm{trig}}(2q))| = q(2q - 3)$ (`9` facets at `q = 3`). -/
theorem trigonometric4Polytope_card_facets (q : ℕ) (hq : 3 ≤ q) :
    (trigonometric4Polytope q hq).facets.card = q * (2 * q - 3) := by
  let P := trigonometric4Polytope q hq
  let e_trig := ptrigVertexEquiv q hq
  -- Classify Gale-even `4`-subsets by their sorted tuple `(j₀ < j₁ < j₂ < j₃)`:
  -- Case A: `(j₀, j₀ + 1, j₂, j₂ + 1)` with `j₀ + 2 ≤ j₂ ≤ 2q - 2`
  -- Case B: `(0, j₁, j₁ + 1, 2q - 1)` with `1 ≤ j₁ ≤ 2q - 3`.
  let galeSets : Finset (Finset (Fin (2 * q))) :=
    Finset.univ.filter fun S : Finset (Fin (2 * q)) ↦
      ∃ a b : Fin (2 * q),
        Disjoint (cycPair2q q (by omega) a) (cycPair2q q (by omega) b) ∧
        S = cycPair2q q (by omega) a ∪ cycPair2q q (by omega) b
  have hbij_F : P.facets.card = galeSets.card := by
    refine Finset.card_bij
      (fun (F : P.Facet) _ ↦ F.vertices.map e_trig.symm.toEmbedding)
      (fun F _ ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (ptrig_facet_vertices_iff hq _).mp ⟨F, ?_⟩⟩
        ext v; simp [e_trig])
      (fun F₁ _ F₂ _ h ↦ by
        have hv : F₁.vertices = F₂.vertices := by
          ext v
          have hm := Finset.ext_iff.mp h (e_trig.symm v)
          simpa [e_trig] using hm
        exact ConvexPolytope.Facet.ext
          (F₁.carrier_eq_convexHull_vertices.trans
            (hv ▸ F₂.carrier_eq_convexHull_vertices.symm)))
      (fun S hS ↦ by
        obtain ⟨F, hF⟩ := (ptrig_facet_vertices_iff hq S).mpr (Finset.mem_filter.mp hS).2
        refine ⟨F, Finset.mem_univ F, ?_⟩
        rw [hF]; ext j; simp [e_trig])
  rw [hbij_F]
  -- Decompose `galeSets` into `setsA` (`⟨2q - 1,_⟩ ∉ S ∨ ⟨0,_⟩ ∉ S`) and `setsB` (wrapping):
  let pairsA : Finset (Fin (2 * q) × Fin (2 * q)) :=
    Finset.univ.filter fun p ↦ p.1.val + 2 ≤ p.2.val ∧ p.2.val + 1 < 2 * q
  let mkA : Fin (2 * q) × Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun p ↦ cycPair2q q (by omega) p.1 ∪ cycPair2q q (by omega) p.2
  let idxB : Finset (Fin (2 * q)) :=
    Finset.univ.filter fun a ↦ 1 ≤ a.val ∧ a.val ≤ 2 * q - 3
  let k_last : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  let k_zero : Fin (2 * q) := ⟨0, by omega⟩
  let mkB : Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun a ↦ cycPair2q q (by omega) k_last ∪ cycPair2q q (by omega) a
  have hsucc_last : cycSucc2q q (by omega) k_last = k_zero := by
    ext; dsimp [cycSucc2q, k_last, k_zero]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hA_inj : Set.InjOn mkA (pairsA : Set (Fin (2 * q) × Fin (2 * q))) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    obtain ⟨hab₁, hb₁_lt⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    obtain ⟨hab₂, hb₂_lt⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    dsimp only at hab₁ hb₁_lt hab₂ hb₂_lt
    have hsa₁ : (cycSucc2q q (by omega) a₁).val = a₁.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hsb₁ : (cycSucc2q q (by omega) b₁).val = b₁.val + 1 :=
      Nat.mod_eq_of_lt hb₁_lt
    have hsa₂ : (cycSucc2q q (by omega) a₂).val = a₂.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hsb₂ : (cycSucc2q q (by omega) b₂).val = b₂.val + 1 :=
      Nat.mod_eq_of_lt hb₂_lt
    have hmem_iff₁ : ∀ k : Fin (2 * q), k ∈ mkA (a₁, b₁) ↔
        k.val = a₁.val ∨ k.val = a₁.val + 1 ∨ k.val = b₁.val ∨ k.val = b₁.val + 1 := by
      intro k; dsimp [mkA, cycPair2q]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hsa₁,
        hsb₁]
      tauto
    have hmem_iff₂ : ∀ k : Fin (2 * q), k ∈ mkA (a₂, b₂) ↔
        k.val = a₂.val ∨ k.val = a₂.val + 1 ∨ k.val = b₂.val ∨ k.val = b₂.val + 1 := by
      intro k; dsimp [mkA, cycPair2q]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hsa₂,
        hsb₂]
      tauto
    have ha₁_in := (hmem_iff₂ a₁).mp (heq ▸ (hmem_iff₁ a₁).mpr (Or.inl rfl))
    have ha₂_in := (hmem_iff₁ a₂).mp (heq.symm ▸ (hmem_iff₂ a₂).mpr (Or.inl rfl))
    have ha_eq : a₁.val = a₂.val := by omega
    have hb₁_in := (hmem_iff₂ b₁).mp (heq ▸ (hmem_iff₁ b₁).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hb₂_in := (hmem_iff₁ b₂).mp
      (heq.symm ▸ (hmem_iff₂ b₂).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hb_eq : b₁.val = b₂.val := by omega
    exact Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq)
  have hB_inj : Set.InjOn mkB (idxB : Set (Fin (2 * q))) := by
    intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨h1_lo, h1_hi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
    obtain ⟨h2_lo, h2_hi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
    have hsa₁ : (cycSucc2q q (by omega) a₁).val = a₁.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsa₂ : (cycSucc2q q (by omega) a₂).val = a₂.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hm₁ : a₁ ∈ mkB a₂ := heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self a₁ _)
    have hm₂ : a₂ ∈ mkB a₁ := heq.symm ▸ Finset.mem_union_right _ (Finset.mem_insert_self a₂ _)
    dsimp [mkB, cycPair2q] at hm₁ hm₂
    rw [hsucc_last] at hm₁ hm₂
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      k_last, k_zero, hsa₁, hsa₂] at hm₁ hm₂
    exact Fin.ext (by omega)
  have hdisj_AB : Disjoint (pairsA.image mkA) (idxB.image mkB) := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨⟨a, b⟩, hpA, rfl⟩ := Finset.mem_image.mp hSA
    obtain ⟨c, hcB, heq⟩ := Finset.mem_image.mp hSB
    obtain ⟨hab, hb_lt⟩ := (Finset.mem_filter.mp hpA).2
    dsimp only at hab hb_lt
    have hsa : (cycSucc2q q (by omega) a).val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsb : (cycSucc2q q (by omega) b).val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
    -- `k_zero` and `k_last` both belong to `mkB c`:
    have hz_in : k_zero ∈ mkA (a, b) := heq ▸ Finset.mem_union_left _
      (by rw [cycPair2q, hsucc_last]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hl_in : k_last ∈ mkA (a, b) := heq ▸ Finset.mem_union_left _
      (Finset.mem_insert_self k_last _)
    dsimp [mkA, cycPair2q] at hz_in hl_in
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      k_zero, k_last, hsa, hsb] at hz_in hl_in
    obtain ⟨hc_lo, hc_hi⟩ := (Finset.mem_filter.mp hcB).2
    have hsc : (cycSucc2q q (by omega) c).val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hc_in : c ∈ mkA (a, b) := heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self c _)
    have hsc_in : cycSucc2q q (by omega) c ∈ mkA (a, b) := heq ▸ Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    dsimp [mkA, cycPair2q] at hc_in hsc_in
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      hsa, hsb, hsc] at hc_in hsc_in
    omega
  have hunion_eq : galeSets = pairsA.image mkA ∪ idxB.image mkB := by
    ext S
    simp only [galeSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨a, b, hdisj, rfl⟩
      by_cases ha_last : a = k_last
      · subst ha_last
        right
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
        have hb_ne_last : b ≠ k_last := fun h ↦ by
          subst h; exact Finset.disjoint_left.mp hdisj
            (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have hb_ne_zero : b ≠ k_zero := fun h ↦ by
          subst h; exact Finset.disjoint_left.mp hdisj
            (by rw [cycPair2q, hsucc_last]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (Finset.mem_insert_self _ _)
        have hb_ne_m2 : b.val ≠ 2 * q - 2 := fun hv ↦ by
          have hs_eq : cycSucc2q q (by omega) b = k_last := by
            ext; dsimp [cycSucc2q, k_last]; rw [hv, Nat.mod_eq_of_lt (by omega)]; omega
          exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
            (by rw [cycPair2q, hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have h1 : b.val ≠ 0 := fun hv ↦ hb_ne_zero (Fin.ext hv)
        have h2 : b.val ≠ 2 * q - 1 := fun hv ↦ hb_ne_last (Fin.ext hv)
        have := b.isLt; omega
      · by_cases hb_last : b = k_last
        · subst hb_last
          right
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, Finset.union_comm _ _⟩
          have ha_ne_zero : a ≠ k_zero := fun h ↦ by
            subst h; exact Finset.disjoint_right.mp hdisj
              (by rw [cycPair2q, hsucc_last]
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_insert_self _ _)
          have ha_ne_m2 : a.val ≠ 2 * q - 2 := fun hv ↦ by
            have hs_eq : cycSucc2q q (by omega) a = k_last := by
              ext; dsimp [cycSucc2q, k_last]; rw [hv, Nat.mod_eq_of_lt (by omega)]; omega
            exact Finset.disjoint_right.mp hdisj (Finset.mem_insert_self _ _)
              (by rw [cycPair2q, hs_eq]
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have h1 : a.val ≠ 0 := fun hv ↦ ha_ne_zero (Fin.ext hv)
          have h2 : a.val ≠ 2 * q - 1 := fun hv ↦ ha_last (Fin.ext hv)
          have := a.isLt; omega
        · left
          have ha_lt : a.val + 1 < 2 * q := by
            have : a.val ≠ 2 * q - 1 := fun hv ↦ ha_last (Fin.ext hv)
            have := a.isLt; omega
          have hb_lt : b.val + 1 < 2 * q := by
            have : b.val ≠ 2 * q - 1 := fun hv ↦ hb_last (Fin.ext hv)
            have := b.isLt; omega
          have hsa : (cycSucc2q q (by omega) a).val = a.val + 1 := Nat.mod_eq_of_lt ha_lt
          have hsb : (cycSucc2q q (by omega) b).val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
          have hne_ab : a.val ≠ b.val := fun hv ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
              (Fin.ext hv ▸ Finset.mem_insert_self _ _)
          have hne_a1b : a.val + 1 ≠ b.val := fun hv ↦
            Finset.disjoint_left.mp hdisj
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Fin.ext (hsa.trans hv) ▸ Finset.mem_insert_self _ _)
          have hne_b1a : b.val + 1 ≠ a.val := fun hv ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
              (Fin.ext (hsb.trans hv).symm ▸
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          by_cases hab_lt : a.val < b.val
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, hb_lt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, ha_lt⟩, Finset.union_comm _ _⟩
    · rintro (⟨⟨a, b⟩, hpA, rfl⟩ | ⟨c, hcB, rfl⟩)
      · obtain ⟨hab, hb_lt⟩ := (Finset.mem_filter.mp hpA).2
        dsimp only at hab hb_lt
        have hsa : (cycSucc2q q (by omega) a).val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hsb : (cycSucc2q q (by omega) b).val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
        refine ⟨a, b, ?_, rfl⟩
        rw [cycPair2q, cycPair2q, Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hsa, hsb] at hk1 hk2
        omega
      · obtain ⟨hc_lo, hc_hi⟩ := (Finset.mem_filter.mp hcB).2
        have hsc : (cycSucc2q q (by omega) c).val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨k_last, c, ?_, rfl⟩
        rw [cycPair2q, cycPair2q, hsucc_last, Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          k_last, k_zero, hsc] at hk1 hk2
        omega
  rw [hunion_eq, Finset.card_union_of_disjoint hdisj_AB,
    Finset.card_image_of_injOn hA_inj, Finset.card_image_of_injOn hB_inj]
  -- Count `idxB.card = 2 * q - 3` and `pairsA.card = (2 * q - 3) * (q - 1)`:
  have hcardB : idxB.card = 2 * q - 3 := by
    have heqB : idxB.image Fin.val = Finset.Icc 1 (2 * q - 3) := by
      ext m
      simp only [idxB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      exact ⟨fun ⟨a, ha, hm⟩ ↦ hm ▸ ha, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective idxB Fin.val_injective, heqB, Nat.card_Icc]
    omega
  have hcardA : pairsA.card = (2 * q - 3) * (q - 1) := by
    -- Biject `pairsA` onto `{p : Fin (2q - 2) × Fin (2q - 2) // p.1 < p.2}` via `(a, b - 1)`:
    let upperTri : Finset (Fin (2 * q - 2) × Fin (2 * q - 2)) :=
      Finset.univ.filter fun p ↦ p.1 < p.2
    have hbij_tri : pairsA.card = upperTri.card := by
      refine Finset.card_bij
        (fun p hp ↦
          have h := (Finset.mem_filter.mp hp).2
          (⟨p.1.val, by omega⟩, ⟨p.2.val - 1, by omega⟩))
        (fun p hp ↦ by
          have h := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have ha : p₁.1.val = p₂.1.val := congrArg (fun z ↦ z.1.val) heq
          have hb : p₁.2.val - 1 = p₂.2.val - 1 := congrArg (fun z ↦ z.2.val) heq
          exact Prod.ext (Fin.ext ha) (Fin.ext (by omega)))
        (fun r hr ↦ by
          have hlt : r.1.val < r.2.val := (Finset.mem_filter.mp hr).2
          refine ⟨(⟨r.1.val, by omega⟩, ⟨r.2.val + 1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          ext
          · rfl
          · dsimp)
    rw [hbij_tri]
    -- `2 * upperTri.card + (2q - 2) = (2q - 2)^2`:
    let lowerTri : Finset (Fin (2 * q - 2) × Fin (2 * q - 2)) :=
      Finset.univ.filter fun p ↦ p.2 < p.1
    let diagSet : Finset (Fin (2 * q - 2) × Fin (2 * q - 2)) :=
      Finset.univ.filter fun p ↦ p.1 = p.2
    have hswap : lowerTri.card = upperTri.card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hdiag : diagSet.card = 2 * q - 2 := by
      refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
          (((Finset.mem_filter.mp hp₁).2).symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have hpart : upperTri ∪ lowerTri ∪ diagSet = Finset.univ := by
      ext ⟨i, j⟩
      simp only [upperTri, lowerTri, diagSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint upperTri lowerTri := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (upperTri ∪ lowerTri) diagSet := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hl | hr
      · exact (Finset.mem_filter.mp hl).2.ne heq
      · exact (Finset.mem_filter.mp hr).2.ne heq.symm
    have htot : (upperTri ∪ lowerTri ∪ diagSet).card = (2 * q - 2) * (2 * q - 2) := by
      rw [hpart, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hswap, hdiag] at htot
    -- `2 * upperTri.card + (2q - 2) = (2q - 2) * (2q - 2) = 2 * ((2q - 3) * (q - 1)) + (2q - 2)`:
    have hrhs : (2 * q - 2) * (2 * q - 2) = 2 * ((2 * q - 3) * (q - 1)) + (2 * q - 2) := by
      zify [show 1 ≤ q by omega, show 2 ≤ 2 * q by omega, show 3 ≤ 2 * q by omega]
      ring
    omega
  rw [hcardA, hcardB]
  zify [show 1 ≤ q by omega, show 3 ≤ 2 * q by omega]
  ring

/-! ### 4. Orthogonal Symmetry, Vertex-Facet Incidence $2(2q - 3)$, `baryWeight`, & $D_\partial$ -/

/-- Orthogonal rotation $R_{\pi k / q}$ (`k : ℤ`) as a `PolytopeSymmetry` of
`trigonometric4Polytope q hq`. -/
def ptrigRotSymmetry (q : ℕ) (hq : 3 ≤ q) (k : ℤ) :
    PolytopeSymmetry (trigonometric4Polytope q hq) where
  iso := (trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))).toAffineIsometryEquiv
  map_carrier := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    let U := trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))
    change U '' (trigonometric4Polytope q hq).carrier = (trigonometric4Polytope q hq).carrier
    change U.toLinearEquiv.toLinearMap.toAffineMap ''
        convexHull ℝ (Set.range fun j : Fin (2 * q) ↦ trigCurve (ptrigAngle q j)) =
      convexHull ℝ (Set.range fun j : Fin (2 * q) ↦ trigCurve (ptrigAngle q j))
    rw [AffineMap.image_convexHull]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      change U (trigCurve (ptrigAngle q j)) ∈ _
      rw [trigRotLinear_trigCurve]
      let m_int : ℤ := (j.val : ℤ) + k
      let r_nat : ℕ := (m_int % (2 * (q : ℤ))).toNat
      have h2q_pos : (0 : ℤ) < 2 * (q : ℤ) := by omega
      have hr_nn : 0 ≤ m_int % (2 * (q : ℤ)) := Int.emod_nonneg _ h2q_pos.ne'
      have hr_lt_int : m_int % (2 * (q : ℤ)) < 2 * (q : ℤ) := Int.emod_lt_of_pos _ h2q_pos
      have hr_lt : r_nat < 2 * q := by
        have : (r_nat : ℤ) = m_int % (2 * (q : ℤ)) := Int.toNat_of_nonneg hr_nn
        omega
      let j' : Fin (2 * q) := ⟨r_nat, hr_lt⟩
      refine ⟨j', ?_⟩
      have hmod : m_int = (r_nat : ℤ) + (2 * (q : ℤ)) * (m_int / (2 * (q : ℤ))) := by
        have h1 : m_int % (2 * (q : ℤ)) = m_int - (2 * (q : ℤ)) * (m_int / (2 * (q : ℤ))) :=
          Int.emod_def m_int (2 * (q : ℤ))
        have h2 : (r_nat : ℤ) = m_int % (2 * (q : ℤ)) := Int.toNat_of_nonneg hr_nn
        linarith
      have hang : ptrigAngle q j + Real.pi * (k : ℝ) / (q : ℝ) =
          ptrigAngle q j' + ((m_int / (2 * (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
        unfold ptrigAngle
        have hm_cast : (j.val : ℝ) + (k : ℝ) =
            (r_nat : ℝ) + 2 * (q : ℝ) * ((m_int / (2 * (q : ℤ)) : ℤ) : ℝ) := by
          exact_mod_cast hmod
        calc Real.pi * (j.val : ℝ) / (q : ℝ) + Real.pi * (k : ℝ) / (q : ℝ)
            = Real.pi * ((j.val : ℝ) + (k : ℝ)) / (q : ℝ) := by ring
          _ = Real.pi *
                ((r_nat : ℝ) + 2 * (q : ℝ) * ((m_int / (2 * (q : ℤ)) : ℤ) : ℝ)) / (q : ℝ) :=
              by rw [hm_cast]
          _ = Real.pi * (j'.val : ℝ) / (q : ℝ) +
                ((m_int / (2 * (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) :=
              by dsimp [j']; field_simp [hq_pos.ne']
      rw [hang, trigCurve_add_int_two_pi]
    · rintro ⟨j', rfl⟩
      let m_int : ℤ := (j'.val : ℤ) - k
      let r_nat : ℕ := (m_int % (2 * (q : ℤ))).toNat
      have h2q_pos : (0 : ℤ) < 2 * (q : ℤ) := by omega
      have hr_nn : 0 ≤ m_int % (2 * (q : ℤ)) := Int.emod_nonneg _ h2q_pos.ne'
      have hr_lt_int : m_int % (2 * (q : ℤ)) < 2 * (q : ℤ) := Int.emod_lt_of_pos _ h2q_pos
      let j : Fin (2 * q) := ⟨r_nat, by
        have : (r_nat : ℤ) = m_int % (2 * (q : ℤ)) := Int.toNat_of_nonneg hr_nn
        omega⟩
      refine ⟨trigCurve (ptrigAngle q j), ⟨j, rfl⟩, ?_⟩
      change U (trigCurve (ptrigAngle q j)) = trigCurve (ptrigAngle q j')
      rw [trigRotLinear_trigCurve]
      have hmod : (r_nat : ℤ) + k =
          (j'.val : ℤ) + (-(m_int / (2 * (q : ℤ)))) * (2 * (q : ℤ)) := by
        have h1 : m_int % (2 * (q : ℤ)) = m_int - (2 * (q : ℤ)) * (m_int / (2 * (q : ℤ))) :=
          Int.emod_def m_int (2 * (q : ℤ))
        have h2 : (r_nat : ℤ) = m_int % (2 * (q : ℤ)) := Int.toNat_of_nonneg hr_nn
        dsimp [m_int] at h1 h2 ⊢
        linarith
      have hang : ptrigAngle q j + Real.pi * (k : ℝ) / (q : ℝ) =
          ptrigAngle q j' + ((-(m_int / (2 * (q : ℤ))) : ℤ) : ℝ) * (2 * Real.pi) := by
        unfold ptrigAngle
        have hm_cast : (r_nat : ℝ) + (k : ℝ) =
            (j'.val : ℝ) + ((-(m_int / (2 * (q : ℤ))) : ℤ) : ℝ) * (2 * (q : ℝ)) := by
          exact_mod_cast hmod
        calc Real.pi * (j.val : ℝ) / (q : ℝ) + Real.pi * (k : ℝ) / (q : ℝ)
            = Real.pi * ((r_nat : ℝ) + (k : ℝ)) / (q : ℝ) := by dsimp [j]; ring
          _ = Real.pi * ((j'.val : ℝ) +
                ((-(m_int / (2 * (q : ℤ))) : ℤ) : ℝ) * (2 * (q : ℝ))) / (q : ℝ) :=
              by rw [hm_cast]
          _ = Real.pi * (j'.val : ℝ) / (q : ℝ) +
                ((-(m_int / (2 * (q : ℤ))) : ℤ) : ℝ) * (2 * Real.pi) :=
              by field_simp [hq_pos.ne']
      rw [hang, trigCurve_add_int_two_pi]

/-- `trigonometric4Polytope q hq` is vertex-transitive under orthogonal symmetries (`L2526`). -/
theorem trigonometric4Polytope_isVertexTransitive (q : ℕ) (hq : 3 ≤ q) :
    IsVertexTransitivePolytope (trigonometric4Polytope q hq) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  intro u v
  let e_trig := ptrigVertexEquiv q hq
  let ju := e_trig.symm u
  let jv := e_trig.symm v
  let k : ℤ := (jv.val : ℤ) - (ju.val : ℤ)
  refine ⟨ptrigRotSymmetry q hq k, Subtype.ext ?_⟩
  rw [PolytopeSymmetry.toPerm_val]
  change trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ)) u.1 = v.1
  have hu : u.1 = trigCurve (ptrigAngle q ju) :=
    congrArg Subtype.val (e_trig.apply_symm_apply u).symm
  have hv : v.1 = trigCurve (ptrigAngle q jv) :=
    congrArg Subtype.val (e_trig.apply_symm_apply v).symm
  rw [hu, hv, trigRotLinear_trigCurve]
  congr 1
  unfold ptrigAngle
  dsimp [k]
  push_cast
  field_simp [hq_pos.ne']
  ring

/-- `vectorSpan` of a nonempty set mapped by a `LinearIsometryEquiv`. -/
private theorem vectorSpan_linearIsometryEquiv_image {d : ℕ}
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) {s : Set (Euc d)} (hs : s.Nonempty) :
    vectorSpan ℝ (U '' s) = Submodule.map U.toLinearEquiv.toLinearMap (vectorSpan ℝ s) := by
  obtain ⟨p₀, hp₀⟩ := hs
  have hp₀' : U p₀ ∈ U '' s := ⟨p₀, hp₀, rfl⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, vectorSpan_eq_span_vsub_set_right ℝ hp₀',
    LinearMap.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x - p₀, ⟨x, hx, rfl⟩, map_sub U.toLinearEquiv x p₀⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨U x, ⟨x, hx, rfl⟩, (map_sub U.toLinearEquiv x p₀).symm⟩

/-- Action of `ptrigRotSymmetry q hq k` on facets of `trigonometric4Polytope q hq`. -/
private def ptrigMapFacet {q : ℕ} (hq : 3 ≤ q) (k : ℤ)
    (F : (trigonometric4Polytope q hq).Facet) : (trigonometric4Polytope q hq).Facet :=
  let P := trigonometric4Polytope q hq
  let U := trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))
  have hU_car : U '' P.carrier = P.carrier := (ptrigRotSymmetry q hq k).map_carrier
  { carrier := U '' F.carrier
    nonempty := F.nonempty.image U
    isExposed := by
      intro _
      obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
      let ℓ' : Euc 4 →L[ℝ] ℝ := ℓ.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine ⟨ℓ', ?_⟩
      ext z
      constructor
      · rintro ⟨x, hxF, rfl⟩
        have hx_mem : x ∈ {y ∈ P.carrier | ∀ y' ∈ P.carrier, ℓ y' ≤ ℓ y} := hℓ ▸ hxF
        refine ⟨hU_car ▸ ⟨x, hx_mem.1, rfl⟩, fun y' hy' ↦ ?_⟩
        obtain ⟨x', hx'P, rfl⟩ := hU_car.symm ▸ hy'
        change ℓ (U.symm (U x')) ≤ ℓ (U.symm (U x))
        rw [U.symm_apply_apply, U.symm_apply_apply]
        exact hx_mem.2 x' hx'P
      · rintro ⟨hzP, hzmax⟩
        obtain ⟨x, hxP, rfl⟩ := hU_car.symm ▸ hzP
        refine ⟨x, ?_, rfl⟩
        rw [hℓ]
        refine ⟨hxP, fun x' hx'P ↦ ?_⟩
        have hm := hzmax (U x') (hU_car ▸ ⟨x', hx'P, rfl⟩)
        change ℓ (U.symm (U x')) ≤ ℓ (U.symm (U x)) at hm
        rwa [U.symm_apply_apply, U.symm_apply_apply] at hm
    finrank_add_one := by
      rw [vectorSpan_linearIsometryEquiv_image U F.nonempty, LinearEquiv.finrank_map_eq]
      exact F.finrank_add_one }

private def ptrigFacetPerm {q : ℕ} (hq : 3 ≤ q) (k : ℤ) :
    Equiv.Perm (trigonometric4Polytope q hq).Facet where
  toFun := ptrigMapFacet hq k
  invFun := ptrigMapFacet hq (-k)
  left_inv F := by
    apply ConvexPolytope.Facet.ext
    dsimp [ptrigMapFacet]
    rw [← Set.image_comp]
    have hcomp : (trigRotLinear (Real.pi * ((-k : ℤ) : ℝ) / (q : ℝ))) ∘
        (trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))) = id := by
      ext x m
      have hneg : Real.pi * (k : ℝ) / (q : ℝ) = -(Real.pi * ((-k : ℤ) : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [Function.comp_apply, hneg, trigRotLinear_neg_apply, id_eq]
    rw [hcomp, Set.image_id]
  right_inv F := by
    apply ConvexPolytope.Facet.ext
    dsimp [ptrigMapFacet]
    rw [← Set.image_comp]
    have hcomp : (trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))) ∘
        (trigRotLinear (Real.pi * ((-k : ℤ) : ℝ) / (q : ℝ))) = id := by
      ext x m
      have hneg : Real.pi * ((-k : ℤ) : ℝ) / (q : ℝ) = -(Real.pi * (k : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [Function.comp_apply, hneg, trigRotLinear_neg_apply, id_eq]
    rw [hcomp, Set.image_id]

/-- Every vertex of `trigonometric4Polytope q hq` belongs to exactly $2(2q - 3) < 4q$ facets
(`L2584`). -/
theorem trigonometric4Polytope_vertex_facet_incidence (q : ℕ) (hq : 3 ≤ q)
    (v : (trigonometric4Polytope q hq).Vertex) :
    ((trigonometric4Polytope q hq).facets.filter (fun F ↦ v ∈ F.vertices)).card =
      2 * (2 * q - 3) := by
  let P := trigonometric4Polytope q hq
  have hinc_const : ∀ u w : P.Vertex,
      (P.facets.filter (fun F ↦ u ∈ F.vertices)).card =
        (P.facets.filter (fun F ↦ w ∈ F.vertices)).card := by
    intro u w
    let e_trig := ptrigVertexEquiv q hq
    let k : ℤ := ((e_trig.symm w).val : ℤ) - ((e_trig.symm u).val : ℤ)
    let U := trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))
    have hU_u : U u.1 = w.1 := by
      have hu : u.1 = trigCurve (ptrigAngle q (e_trig.symm u)) :=
        congrArg Subtype.val (e_trig.apply_symm_apply u).symm
      have hw : w.1 = trigCurve (ptrigAngle q (e_trig.symm w)) :=
        congrArg Subtype.val (e_trig.apply_symm_apply w).symm
      rw [hu, hw, trigRotLinear_trigCurve]
      congr 1; unfold ptrigAngle; dsimp [k]; push_cast
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne]; ring
    refine Finset.card_bij (fun F _ ↦ ptrigFacetPerm hq k F)
      (fun F hF ↦ by
        have huF := (ConvexPolytope.Facet.mem_vertices_iff F u).mp (Finset.mem_filter.mp hF).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ConvexPolytope.Facet.mem_vertices_iff _ _).mpr ⟨u.1, huF, hU_u⟩⟩)
      (fun F₁ _ F₂ _ h ↦ (ptrigFacetPerm hq k).injective h)
      (fun F' hF' ↦ by
        let F₀ := (ptrigFacetPerm hq k).symm F'
        refine ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (ptrigFacetPerm hq k).apply_symm_apply F'⟩
        have hwF' := (ConvexPolytope.Facet.mem_vertices_iff F' w).mp (Finset.mem_filter.mp hF').2
        have hcar : F'.carrier = U '' F₀.carrier := by
          have := congrArg ConvexPolytope.Facet.carrier ((ptrigFacetPerm hq k).apply_symm_apply F')
          exact this.symm
        rw [hcar, ← hU_u] at hwF'
        obtain ⟨x, hxF₀, hx_eq⟩ := hwF'
        exact (ConvexPolytope.Facet.mem_vertices_iff F₀ u).mpr (U.injective hx_eq ▸ hxF₀))
  have hsum_v : ∑ w : P.Vertex, (P.facets.filter (fun F ↦ w ∈ F.vertices)).card =
      2 * q * (P.facets.filter (fun F ↦ v ∈ F.vertices)).card := by
    have hcongr : ∀ w : P.Vertex,
        (P.facets.filter (fun F ↦ w ∈ F.vertices)).card =
          (P.facets.filter (fun F ↦ v ∈ F.vertices)).card := fun w ↦ hinc_const w v
    simp_rw [hcongr]
    rw [Finset.sum_const, Finset.card_univ, trigonometric4Polytope_card_vertex q hq, smul_eq_mul]
  have hsum_F : ∑ w : P.Vertex, (P.facets.filter (fun F ↦ w ∈ F.vertices)).card =
      4 * (q * (2 * q - 3)) := by
    have hswap : (∑ w : P.Vertex, (P.facets.filter (fun F ↦ w ∈ F.vertices)).card) =
        ∑ F ∈ P.facets, F.vertices.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    rw [hswap]
    have h4 : ∀ F ∈ P.facets, F.vertices.card = 4 :=
      fun F _ ↦ (trigonometric4Polytope_isSimplicial q hq F).1
    rw [Finset.sum_congr rfl h4, Finset.sum_const, trigonometric4Polytope_card_facets q hq,
      smul_eq_mul, mul_comm]
  have heq_mul : 2 * q * (P.facets.filter (fun F ↦ v ∈ F.vertices)).card =
      2 * q * (2 * (2 * q - 3)) := by
    rw [hsum_v.symm.trans hsum_F]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * q) heq_mul

/-- Simplicial invariance of `T.baryWeight` and exact uniform evaluation
$m_{\mathrm{bar}}^{\mathcal{T}}(\{v\}) = 1 / (2q)$ for **every** pulling triangulation `T` of
`trigonometric4Polytope q hq` (`L2491`, `L2526`). -/
theorem trigonometric4Polytope_baryWeight (q : ℕ) (hq : 3 ≤ q)
    (T : PullingTriangulation (trigonometric4Polytope q hq))
    (v : (trigonometric4Polytope q hq).Vertex) :
    T.baryWeight v = 1 / (2 * (q : ℝ)) := by
  let P := trigonometric4Polytope q hq
  have hSimp := trigonometric4Polytope_isSimplicial q hq
  have hbij_facet : Function.Bijective (fun c : T.Cell ↦
      (⟨T.cellFacet c, Finset.mem_univ _⟩ : ↥P.facets)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨F, _⟩ ↦ ?_⟩
    · have hF : T.cellFacet c₁ = T.cellFacet c₂ := congrArg Subtype.val h
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
        (T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₁))
      have hm₁ : c₁ ∈ ({c₀} : Finset T.Cell) := hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : c₂ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.symm⟩
      rw [Finset.mem_singleton.mp hm₁, Finset.mem_singleton.mp hm₂]
    · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (T.simplicial_card_cell_per_facet hSimp F)
      have hm : c₀ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        hc₀ ▸ Finset.mem_singleton_self c₀
      exact ⟨c₀, Subtype.ext (Finset.mem_filter.mp hm).2⟩
  let cellEquivFacet : T.Cell ≃ ↥P.facets := Equiv.ofBijective _ hbij_facet
  have hcell_verts_eq : ∀ c : T.Cell,
      Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := fun c ↦
    Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact T.cellVertex_mem_facet c i)
      (by rw [Finset.card_image_of_injective _ (T.cellVertex_injective c), Finset.card_univ,
            Fintype.card_fin, (hSimp _).1])
  -- Under the orthogonal rotation `U = trigRotLinear (π * k / q)` taking `u` to `w`,
  -- `ptrigFacetPerm hq k` induces a cell permutation preserving `simplexVolume`:
  have hbary_const : ∀ u w : P.Vertex, T.baryWeight u = T.baryWeight w := by
    intro u w
    let e_trig := ptrigVertexEquiv q hq
    let k : ℤ := ((e_trig.symm w).val : ℤ) - ((e_trig.symm u).val : ℤ)
    let U := trigRotLinear (Real.pi * (k : ℝ) / (q : ℝ))
    let g_sym := ptrigRotSymmetry q hq k
    have hg_val : ∀ z : P.Vertex, (g_sym.toPerm z).1 = U z.1 := fun _ ↦ rfl
    have hg_u : g_sym.toPerm u = w := Subtype.ext (by
      rw [hg_val]
      have hu : u.1 = trigCurve (ptrigAngle q (e_trig.symm u)) :=
        congrArg Subtype.val (e_trig.apply_symm_apply u).symm
      have hw : w.1 = trigCurve (ptrigAngle q (e_trig.symm w)) :=
        congrArg Subtype.val (e_trig.apply_symm_apply w).symm
      rw [hu, hw, trigRotLinear_trigCurve]
      congr 1; unfold ptrigAngle; dsimp [k]; push_cast
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne]; ring)
    let fPerm : ↥P.facets ≃ ↥P.facets :=
      { toFun := fun F ↦ ⟨ptrigFacetPerm hq k F.1, Finset.mem_univ _⟩
        invFun := fun F ↦ ⟨(ptrigFacetPerm hq k).symm F.1, Finset.mem_univ _⟩
        left_inv := fun F ↦ Subtype.ext ((ptrigFacetPerm hq k).symm_apply_apply F.1)
        right_inv := fun F ↦ Subtype.ext ((ptrigFacetPerm hq k).apply_symm_apply F.1) }
    let eC : T.Cell ≃ T.Cell := cellEquivFacet.trans (fPerm.trans cellEquivFacet.symm)
    have heC_facet : ∀ c : T.Cell, T.cellFacet (eC c) = ptrigFacetPerm hq k (T.cellFacet c) :=
      fun c ↦ congrArg Subtype.val (cellEquivFacet.apply_symm_apply (fPerm (cellEquivFacet c)))
    have hmem_map : ∀ (F : P.Facet) (z : P.Vertex),
        z ∈ F.vertices ↔ g_sym.toPerm z ∈ (ptrigFacetPerm hq k F).vertices := by
      intro F z
      rw [ConvexPolytope.Facet.mem_vertices_iff, ConvexPolytope.Facet.mem_vertices_iff, hg_val]
      change z.1 ∈ F.carrier ↔ U z.1 ∈ U '' F.carrier
      exact ⟨fun hz ↦ ⟨z.1, hz, rfl⟩, fun ⟨y, hy, hyz⟩ ↦ U.injective hyz ▸ hy⟩
    have hvol_eq : ∀ c : T.Cell,
        simplexVolume (T.simplex c) = simplexVolume (T.simplex (eC c)) := by
      intro c
      have himg₂ := hcell_verts_eq (eC c)
      have himg_g : ∀ i : Fin 4, g_sym.toPerm (T.cellVertex c i) ∈
          Finset.univ.image (T.cellVertex (eC c)) := fun i ↦ by
        rw [himg₂, heC_facet c]
        exact (hmem_map (T.cellFacet c) (T.cellVertex c i)).mp (T.cellVertex_mem_facet c i)
      let perm : Fin 4 → Fin 4 := fun i ↦ (Finset.mem_image.mp (himg_g i)).choose
      have hperm_spec : ∀ i : Fin 4,
          T.cellVertex (eC c) (perm i) = g_sym.toPerm (T.cellVertex c i) :=
        fun i ↦ (Finset.mem_image.mp (himg_g i)).choose_spec.2
      have hperm_inj : Function.Injective perm := fun i j hij ↦
        T.cellVertex_injective c (g_sym.toPerm.injective
          ((hperm_spec i).symm.trans (hij ▸ hperm_spec j)))
      let e_perm : Fin 4 ≃ Fin 4 := Equiv.ofBijective perm
        ((Fintype.bijective_iff_injective_and_card perm).mpr ⟨hperm_inj, rfl⟩)
      let σ₂_re : EuclideanSimplex 4 :=
        { one_le_dim := by decide
          vertex := (T.simplex (eC c)).vertex ∘ e_perm
          affineIndependent :=
            (T.simplex (eC c)).affineIndependent.comp_embedding e_perm.toEmbedding }
      have hcar_re : σ₂_re.carrier = (T.simplex (eC c)).carrier := by
        unfold EuclideanSimplex.carrier σ₂_re
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      have hvol_re : simplexVolume σ₂_re = simplexVolume (T.simplex (eC c)) := by
        unfold simplexVolume; rw [hcar_re]
      rw [← hvol_re]
      refine simplexVolume_eq_of_dist_eq (by decide) (T.simplex c) σ₂_re fun i j ↦ ?_
      change ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ =
        ‖(T.simplex (eC c)).vertex (perm i) - (T.simplex (eC c)).vertex (perm j)‖
      rw [pullingCell_vertex_dist_eq P T c i j,
        pullingCell_vertex_dist_eq P T (eC c) (perm i) (perm j),
        hperm_spec i, hperm_spec j, hg_val, hg_val, ← map_sub U, U.norm_map]
    rw [T.baryWeight_eq_sum_cells u, T.baryWeight_eq_sum_cells w]
    congr 1
    conv_rhs => rw [← eC.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases huF : u ∈ (T.cellFacet c).vertices
    · have hwF : w ∈ (T.cellFacet (eC c)).vertices := by
        rw [heC_facet c, ← hg_u]; exact (hmem_map _ u).mp huF
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp ((hcell_verts_eq c).symm ▸ huF)
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp ((hcell_verts_eq (eC c)).symm ▸ hwF)
      have hs₁ : Finset.univ.filter (fun i : Fin 4 ↦ T.cellVertex c i = u) = {i₁} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ T.cellVertex_injective c (h.trans hi₁.symm), fun h ↦ h ▸ hi₁⟩
      have hs₂ : Finset.univ.filter (fun i : Fin 4 ↦ T.cellVertex (eC c) i = w) = {i₂} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ T.cellVertex_injective (eC c) (h.trans hi₂.symm), fun h ↦ h ▸ hi₂⟩
      rw [hs₁, hs₂, Finset.sum_singleton, Finset.sum_singleton, hvol_eq c]
    · have hwF : w ∉ (T.cellFacet (eC c)).vertices := by
        rw [heC_facet c, ← hg_u]; exact fun hm ↦ huF ((hmem_map _ u).mpr hm)
      have hs₁ : Finset.univ.filter (fun i : Fin 4 ↦ T.cellVertex c i = u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ h ↦ huF (h ▸ T.cellVertex_mem_facet c i)
      have hs₂ : Finset.univ.filter (fun i : Fin 4 ↦ T.cellVertex (eC c) i = w) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hwF (h ▸ T.cellVertex_mem_facet (eC c) i)
      rw [hs₁, hs₂, Finset.sum_empty, Finset.sum_empty]
  have hsum1 : ∑ w : P.Vertex, T.baryWeight w = 1 := T.sum_baryWeight_eq_one
  have hcongr : ∀ w : P.Vertex, T.baryWeight w = T.baryWeight v := fun w ↦ hbary_const w v
  simp_rw [hcongr] at hsum1
  rw [Finset.sum_const, Finset.card_univ, trigonometric4Polytope_card_vertex q hq,
    nsmul_eq_mul] at hsum1
  have hcast : ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) := by push_cast; ring
  rw [hcast] at hsum1
  exact eq_one_div_of_mul_eq_one_right hsum1

/-- **Intrinsic Boundary Diameter Bound $D_{\partial P_{\mathrm{trig}}(2q)} \le \sqrt{2}\,\pi$
(`L2491`, `L2527`)**. -/
theorem trigonometric4Polytope_boundaryDiam_le (q : ℕ) (hq : 3 ≤ q) :
    boundaryDiam (trigonometric4Polytope q hq) ≤ Real.sqrt 2 * Real.pi := by
  have hsub : (trigonometric4Polytope q hq).carrier ⊆
      Metric.closedBall (0 : Euc 4) (Real.sqrt 2) := by
    refine convexHull_min ?_ (convex_closedBall 0 (Real.sqrt 2))
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_trigCurve]
  calc boundaryDiam (trigonometric4Polytope q hq)
      ≤ Real.pi * Real.sqrt 2 :=
        lem_cauchy_planar_slice_diam (by decide : 3 ≤ 4) _ 0 (Real.sqrt_pos.mpr two_pos) hsub
    _ = Real.sqrt 2 * Real.pi := mul_comm _ _

/-! ### 5. Exterior-Product Volume, Opposite $2$-Face Areas, & Altitude Identity (`L2529–2580`) -/

/-- Isometric altitude invariance: any two `EuclideanSimplex d`s (`2 ≤ d`) with identical pairwise
vertex distances have equal altitudes at every vertex `i : Fin d`. -/
theorem simplexAltitude_eq_of_dist_eq {d : ℕ} (hd : 2 ≤ d)
    (σ₁ σ₂ : EuclideanSimplex d)
    (hdist : ∀ i j : Fin d, ‖σ₁.vertex i - σ₁.vertex j‖ = ‖σ₂.vertex i - σ₂.vertex j‖)
    (i : Fin d) :
    simplexAltitude σ₁ i = simplexAltitude σ₂ i := by
  rw [simplexAltitude_eq_inv_norm_baryGrad σ₁ hd i,
    simplexAltitude_eq_inv_norm_baryGrad σ₂ hd i]
  congr 1
  let b₁ := σ₁.affineBasis.basisOf i
  let b₂ := σ₂.affineBasis.basisOf i
  have hb₁ : ∀ j : {j : Fin d // j ≠ i}, b₁ j = σ₁.vertex j.1 - σ₁.vertex i := fun j ↦ by
    rw [AffineBasis.basisOf_apply, σ₁.affineBasis_apply, σ₁.affineBasis_apply, vsub_eq_sub]
  have hb₂ : ∀ j : {j : Fin d // j ≠ i}, b₂ j = σ₂.vertex j.1 - σ₂.vertex i := fun j ↦ by
    rw [AffineBasis.basisOf_apply, σ₂.affineBasis_apply, σ₂.affineBasis_apply, vsub_eq_sub]
  have hgram : ∀ j m : {j : Fin d // j ≠ i}, ⟪b₁ j, b₁ m⟫ = ⟪b₂ j, b₂ m⟫ := by
    intro j m
    have hd1 : b₁ j - b₁ m = σ₁.vertex j.1 - σ₁.vertex m.1 := by rw [hb₁, hb₁]; abel
    have hd2 : b₂ j - b₂ m = σ₂.vertex j.1 - σ₂.vertex m.1 := by rw [hb₂, hb₂]; abel
    have hn1 : ‖b₁ j‖ ^ 2 = ‖b₂ j‖ ^ 2 := by rw [hb₁, hb₂, hdist]
    have hn2 : ‖b₁ m‖ ^ 2 = ‖b₂ m‖ ^ 2 := by rw [hb₁, hb₂, hdist]
    have hn12 : ‖b₁ j - b₁ m‖ ^ 2 = ‖b₂ j - b₂ m‖ ^ 2 := by rw [hd1, hd2, hdist]
    linarith only [norm_sub_sq_real (b₁ j) (b₁ m), norm_sub_sq_real (b₂ j) (b₂ m), hn1, hn2, hn12]
  let L : Euc (d - 1) ≃ₗ[ℝ] Euc (d - 1) := b₁.equiv b₂ (Equiv.refl _)
  have hL_b : ∀ j : {j : Fin d // j ≠ i}, L (b₁ j) = b₂ j := fun j ↦ by simp [L]
  have hL_inner : ∀ x y : Euc (d - 1), ⟪L x, L y⟫ = ⟪x, y⟫ := by
    intro x y
    conv_lhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y, map_sum, map_sum, sum_inner]
    conv_rhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, inner_smul_right, real_inner_smul_left,
      inner_smul_right, hL_b, hL_b, hgram]
  have hL_grad : L (baryGrad σ₁ i) = baryGrad σ₂ i := by
    apply ext_inner_right ℝ
    intro z
    rw [← b₂.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    rw [← hL_b j, hL_inner, hb₁ j,
      ← baryCoord_sub_eq_inner σ₁ i (σ₁.vertex j.1) (σ₁.vertex i),
      baryCoord_vertex_ne σ₁ j.2.symm, baryCoord_vertex_eq,
      ← hb₁ j, hL_b j, hb₂ j,
      ← baryCoord_sub_eq_inner σ₂ i (σ₂.vertex j.1) (σ₂.vertex i),
      baryCoord_vertex_ne σ₂ j.2.symm, baryCoord_vertex_eq]
  have hsq : ‖baryGrad σ₁ i‖ ^ 2 = ‖baryGrad σ₂ i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hL_grad, hL_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Centered canonical facet vertices $p_{\pm,\pm} = \gamma_{\mathrm{trig}}(\pm\psi \pm \eta) \in
\mathbb{R}^4$ (`0 ↦ p_{-,-}`, `1 ↦ p_{+,-}`, `2 ↦ p_{-,+}`, `3 ↦ p_{+,+}`). -/
def ptrigCanonicalVert (η ψ : ℝ) : Fin 4 → Euc 4
  | 0 => trigCurve (-ψ - η)
  | 1 => trigCurve (ψ - η)
  | 2 => trigCurve (-ψ + η)
  | 3 => trigCurve (ψ + η)

/-- Coordinate vector $u_1 := \frac{1}{2}(p_{+,+} - p_{+,-} + p_{-,+} - p_{-,-})$ (`L2532`). -/
def ptrigU1 (η ψ : ℝ) : Euc 4 :=
  (1 / 2 : ℝ) • (ptrigCanonicalVert η ψ 3 - ptrigCanonicalVert η ψ 1 +
    ptrigCanonicalVert η ψ 2 - ptrigCanonicalVert η ψ 0)

/-- Coordinate vector $u_2 := \frac{1}{2}(p_{+,+} - p_{+,-} - p_{-,+} + p_{-,-})$ (`L2533`). -/
def ptrigU2 (η ψ : ℝ) : Euc 4 :=
  (1 / 2 : ℝ) • (ptrigCanonicalVert η ψ 3 - ptrigCanonicalVert η ψ 1 -
    ptrigCanonicalVert η ψ 2 + ptrigCanonicalVert η ψ 0)

/-- Coordinate vector $u_3 := \frac{1}{2}(p_{+,+} + p_{+,-} - p_{-,+} - p_{-,-})$ (`L2534`). -/
def ptrigU3 (η ψ : ℝ) : Euc 4 :=
  (1 / 2 : ℝ) • (ptrigCanonicalVert η ψ 3 + ptrigCanonicalVert η ψ 1 -
    ptrigCanonicalVert η ψ 2 - ptrigCanonicalVert η ψ 0)

/-- Exterior bivector norm $\|u_1 \wedge u_3\|_2 := \sqrt{\|u_1\|_2^2 \|u_3\|_2^2 - \langle u_1,
u_3\rangle^2}$. -/
def ptrigWedgeNorm13 (η ψ : ℝ) : ℝ :=
  Real.sqrt (‖ptrigU1 η ψ‖ ^ 2 * ‖ptrigU3 η ψ‖ ^ 2 - ⟪ptrigU1 η ψ, ptrigU3 η ψ⟫ ^ 2)

/-- Exact sum-to-product coordinate formulas for $u_1, u_2, u_3$ (`L2538–2540`). -/
theorem ptrigU_coords (η ψ : ℝ) :
    ptrigU1 η ψ = WithLp.toLp 2
      ![0, 2 * Real.cos ψ * Real.sin η, 0, 2 * Real.cos (2 * ψ) * Real.sin (2 * η)] ∧
    ptrigU2 η ψ = WithLp.toLp 2
      ![-2 * Real.sin ψ * Real.sin η, 0, -2 * Real.sin (2 * ψ) * Real.sin (2 * η), 0] ∧
    ptrigU3 η ψ = WithLp.toLp 2
      ![0, 2 * Real.sin ψ * Real.cos η, 0, 2 * Real.sin (2 * ψ) * Real.cos (2 * η)] := by
  have hc1 := Real.cos_add ψ η
  have hc2 := Real.cos_sub ψ η
  have hs1 := Real.sin_add ψ η
  have hs2 := Real.sin_sub ψ η
  have hc2_1 := Real.cos_add (2 * ψ) (2 * η)
  have hc2_2 := Real.cos_sub (2 * ψ) (2 * η)
  have hs2_1 := Real.sin_add (2 * ψ) (2 * η)
  have hs2_2 := Real.sin_sub (2 * ψ) (2 * η)
  have hneg_pp : -ψ - η = -(ψ + η) := by ring
  have hneg_mp : -ψ + η = -(ψ - η) := by ring
  have h2_pp : 2 * (ψ + η) = 2 * ψ + 2 * η := by ring
  have h2_pm : 2 * (ψ - η) = 2 * ψ - 2 * η := by ring
  have h2_mm : 2 * (-ψ - η) = -(2 * ψ + 2 * η) := by ring
  have h2_mp : 2 * (-ψ + η) = -(2 * ψ - 2 * η) := by ring
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · change (1 / 2 : ℝ) * (Real.cos (ψ + η) - Real.cos (ψ - η) +
          Real.cos (-ψ + η) - Real.cos (-ψ - η)) = 0
      rw [hneg_mp, hneg_pp, Real.cos_neg, Real.cos_neg]; ring
    · change (1 / 2 : ℝ) * (Real.sin (ψ + η) - Real.sin (ψ - η) +
          Real.sin (-ψ + η) - Real.sin (-ψ - η)) = 2 * Real.cos ψ * Real.sin η
      rw [hneg_mp, hneg_pp, Real.sin_neg, Real.sin_neg, hs1, hs2]; ring
    · change (1 / 2 : ℝ) * (Real.cos (2 * (ψ + η)) - Real.cos (2 * (ψ - η)) +
          Real.cos (2 * (-ψ + η)) - Real.cos (2 * (-ψ - η))) = 0
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.cos_neg, Real.cos_neg]; ring
    · change (1 / 2 : ℝ) * (Real.sin (2 * (ψ + η)) - Real.sin (2 * (ψ - η)) +
          Real.sin (2 * (-ψ + η)) - Real.sin (2 * (-ψ - η))) =
        2 * Real.cos (2 * ψ) * Real.sin (2 * η)
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.sin_neg, Real.sin_neg, hs2_1, hs2_2]; ring
  · ext i; fin_cases i
    · change (1 / 2 : ℝ) * (Real.cos (ψ + η) - Real.cos (ψ - η) -
          Real.cos (-ψ + η) + Real.cos (-ψ - η)) = -2 * Real.sin ψ * Real.sin η
      rw [hneg_mp, hneg_pp, Real.cos_neg, Real.cos_neg, hc1, hc2]; ring
    · change (1 / 2 : ℝ) * (Real.sin (ψ + η) - Real.sin (ψ - η) -
          Real.sin (-ψ + η) + Real.sin (-ψ - η)) = 0
      rw [hneg_mp, hneg_pp, Real.sin_neg, Real.sin_neg]; ring
    · change (1 / 2 : ℝ) * (Real.cos (2 * (ψ + η)) - Real.cos (2 * (ψ - η)) -
          Real.cos (2 * (-ψ + η)) + Real.cos (2 * (-ψ - η))) =
        -2 * Real.sin (2 * ψ) * Real.sin (2 * η)
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.cos_neg, Real.cos_neg, hc2_1, hc2_2]; ring
    · change (1 / 2 : ℝ) * (Real.sin (2 * (ψ + η)) - Real.sin (2 * (ψ - η)) -
          Real.sin (2 * (-ψ + η)) + Real.sin (2 * (-ψ - η))) = 0
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.sin_neg, Real.sin_neg]; ring
  · ext i; fin_cases i
    · change (1 / 2 : ℝ) * (Real.cos (ψ + η) + Real.cos (ψ - η) -
          Real.cos (-ψ + η) - Real.cos (-ψ - η)) = 0
      rw [hneg_mp, hneg_pp, Real.cos_neg, Real.cos_neg]; ring
    · change (1 / 2 : ℝ) * (Real.sin (ψ + η) + Real.sin (ψ - η) -
          Real.sin (-ψ + η) - Real.sin (-ψ - η)) = 2 * Real.sin ψ * Real.cos η
      rw [hneg_mp, hneg_pp, Real.sin_neg, Real.sin_neg, hs1, hs2]; ring
    · change (1 / 2 : ℝ) * (Real.cos (2 * (ψ + η)) + Real.cos (2 * (ψ - η)) -
          Real.cos (2 * (-ψ + η)) - Real.cos (2 * (-ψ - η))) = 0
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.cos_neg, Real.cos_neg]; ring
    · change (1 / 2 : ℝ) * (Real.sin (2 * (ψ + η)) + Real.sin (2 * (ψ - η)) -
          Real.sin (2 * (-ψ + η)) - Real.sin (2 * (-ψ - η))) =
        2 * Real.sin (2 * ψ) * Real.cos (2 * η)
      rw [h2_pp, h2_pm, h2_mp, h2_mm, Real.sin_neg, Real.sin_neg, hs2_1, hs2_2]; ring

/-- Orthogonality $u_2 \perp \operatorname{span}(u_1, u_3)$ (`L2542`) and closed-form norms
`‖u₂‖₂ = 2 sin η sin ψ √(1 + 16 cos²η cos²ψ)` and
`‖u₁ ∧ u₃‖₂ = 8 sin η sin ψ (sin²ψ - sin²η)` (`L2544–2546`). -/
theorem ptrigU_ortho_and_norms {η ψ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ Real.pi / 6)
    (hψ_lo : 2 * η ≤ ψ) (hψ_hi : ψ ≤ Real.pi / 2) :
    (∀ z ∈ Submodule.span ℝ ({ptrigU1 η ψ, ptrigU3 η ψ} : Set (Euc 4)),
      ⟪ptrigU2 η ψ, z⟫ = 0) ∧
    ‖ptrigU2 η ψ‖ =
      2 * Real.sin η * Real.sin ψ * Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2) ∧
    ptrigWedgeNorm13 η ψ =
      8 * Real.sin η * Real.sin ψ * (Real.sin ψ ^ 2 - Real.sin η ^ 2) ∧
    0 < ‖ptrigU2 η ψ‖ ∧ 0 < ptrigWedgeNorm13 η ψ := by
  obtain ⟨hu1, hu2, hu3⟩ := ptrigU_coords η ψ
  have h21 : ⟪ptrigU2 η ψ, ptrigU1 η ψ⟫ = 0 := by
    rw [hu2, hu1, PiLp.inner_apply, Fin.sum_univ_four]
    simp [RCLike.inner_apply]
  have h23 : ⟪ptrigU2 η ψ, ptrigU3 η ψ⟫ = 0 := by
    rw [hu2, hu3, PiLp.inner_apply, Fin.sum_univ_four]
    simp [RCLike.inner_apply]
  have horth : ∀ z ∈ Submodule.span ℝ ({ptrigU1 η ψ, ptrigU3 η ψ} : Set (Euc 4)),
      ⟪ptrigU2 η ψ, z⟫ = 0 := by
    intro z hz
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h21, h23]
    ring
  have hsη : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith only [hη_le, Real.pi_pos])
  have hsψ : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hη_pos, hψ_lo])
      (by linarith only [hψ_hi, Real.pi_pos])
  have hsη_lt_sψ : Real.sin η < Real.sin ψ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [hη_pos, Real.pi_pos]) hψ_hi (by linarith only [hη_pos, hψ_lo])
  have hdiff_sq_pos : 0 < Real.sin ψ ^ 2 - Real.sin η ^ 2 := by
    nlinarith only [hsη, hsψ, hsη_lt_sψ]
  -- `‖ptrigU2 η ψ‖`:
  have hu2_sq : ‖ptrigU2 η ψ‖ ^ 2 =
      (2 * Real.sin η * Real.sin ψ *
        Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hu2, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sin_two_mul, Real.sin_two_mul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2)]
    ring
  have hu2_norm : ‖ptrigU2 η ψ‖ =
      2 * Real.sin η * Real.sin ψ * Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hu2_sq
  -- `ptrigWedgeNorm13 η ψ`:
  have hwedge_sq : ‖ptrigU1 η ψ‖ ^ 2 * ‖ptrigU3 η ψ‖ ^ 2 - ⟪ptrigU1 η ψ, ptrigU3 η ψ⟫ ^ 2 =
      (8 * Real.sin η * Real.sin ψ * (Real.sin ψ ^ 2 - Real.sin η ^ 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hu1, hu3, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    -- Lagrange 2D determinant:
    have hlag :
        ((0 * 0 + (2 * Real.cos ψ * Real.sin η) * (2 * Real.cos ψ * Real.sin η) + 0 * 0 +
          (2 * Real.cos (2 * ψ) * Real.sin (2 * η)) * (2 * Real.cos (2 * ψ) * Real.sin (2 * η))) *
         (0 * 0 + (2 * Real.sin ψ * Real.cos η) * (2 * Real.sin ψ * Real.cos η) + 0 * 0 +
          (2 * Real.sin (2 * ψ) * Real.cos (2 * η)) * (2 * Real.sin (2 * ψ) * Real.cos (2 * η))) -
         (0 * 0 + (2 * Real.sin ψ * Real.cos η) * (2 * Real.cos ψ * Real.sin η) + 0 * 0 +
          (2 * Real.sin (2 * ψ) * Real.cos (2 * η)) *
            (2 * Real.cos (2 * ψ) * Real.sin (2 * η))) ^ 2) =
        (4 * (Real.cos ψ * Real.sin η * Real.sin (2 * ψ) * Real.cos (2 * η) -
          Real.sin ψ * Real.cos η * Real.cos (2 * ψ) * Real.sin (2 * η))) ^ 2 := by ring
    rw [hlag, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.cos_two_mul']
    have hcη : Real.cos η ^ 2 = 1 - Real.sin η ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq η]
    have hcψ : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq ψ]
    have hdet_id : 4 * (Real.cos ψ * Real.sin η * (2 * Real.sin ψ * Real.cos ψ) *
          (Real.cos η ^ 2 - Real.sin η ^ 2) -
        Real.sin ψ * Real.cos η * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) *
          (2 * Real.sin η * Real.cos η)) =
        8 * Real.sin η * Real.sin ψ *
          (Real.cos ψ ^ 2 * (Real.cos η ^ 2 - Real.sin η ^ 2) -
            (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) * Real.cos η ^ 2) := by ring
    rw [hdet_id, hcη, hcψ]
    ring
  have hwedge_eq : ptrigWedgeNorm13 η ψ =
      8 * Real.sin η * Real.sin ψ * (Real.sin ψ ^ 2 - Real.sin η ^ 2) := by
    unfold ptrigWedgeNorm13
    rw [hwedge_sq, Real.sqrt_sq (by positivity)]
  have hu2_pos : 0 < ‖ptrigU2 η ψ‖ := by rw [hu2_norm]; positivity
  have hw_pos : 0 < ptrigWedgeNorm13 η ψ := by rw [hwedge_eq]; positivity
  exact ⟨horth, hu2_norm, hwedge_eq, hu2_pos, hw_pos⟩

/-- Isometric 3D model vertices in `Euc 3` realizing `ptrigCanonicalVert η ψ` (`0 ↦ 0`,
`1 ↦ u3_3 - u2_3`, `2 ↦ u1_3 - u2_3`, `3 ↦ u1_3 + u3_3`). -/
def ptrigModelVert3 (η ψ : ℝ) : Fin 4 → Euc 3 :=
  let u1_3 : Euc 3 := WithLp.toLp 2
    ![2 * Real.cos ψ * Real.sin η, 2 * Real.cos (2 * ψ) * Real.sin (2 * η), 0]
  let u3_3 : Euc 3 := WithLp.toLp 2
    ![2 * Real.sin ψ * Real.cos η, 2 * Real.sin (2 * ψ) * Real.cos (2 * η), 0]
  let u2_3 : Euc 3 := WithLp.toLp 2 ![0, 0, ‖ptrigU2 η ψ‖]
  ![0, u3_3 - u2_3, u1_3 - u2_3, u1_3 + u3_3]

/-- Exact pairwise distance preservation between `ptrigModelVert3 η ψ` in `Euc 3` and
`ptrigCanonicalVert η ψ` in `Euc 4`. -/
theorem ptrigModelVert3_dist_eq (η ψ : ℝ) (i j : Fin 4) :
    ‖ptrigModelVert3 η ψ i - ptrigModelVert3 η ψ j‖ =
      ‖ptrigCanonicalVert η ψ i - ptrigCanonicalVert η ψ j‖ := by
  -- Map `Euc 3 →ₗᵢ[ℝ] Euc 4` via `(x₀, x₁, x₂) ↦ x₀ e₁ + x₁ e₃ + (x₂ / ‖u₂‖) u₂` (or compare
  -- squared norms directly from `ptrigU_coords`!):
  suffices hsq : ‖ptrigModelVert3 η ψ i - ptrigModelVert3 η ψ j‖ ^ 2 =
      ‖ptrigCanonicalVert η ψ i - ptrigCanonicalVert η ψ j‖ ^ 2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Express `ptrigCanonicalVert η ψ r - ptrigCanonicalVert η ψ 0` via `ptrigU1, ptrigU2, ptrigU3`:
  have hp_diff :
      ptrigCanonicalVert η ψ 1 - ptrigCanonicalVert η ψ 0 = ptrigU3 η ψ - ptrigU2 η ψ ∧
      ptrigCanonicalVert η ψ 2 - ptrigCanonicalVert η ψ 0 = ptrigU1 η ψ - ptrigU2 η ψ ∧
      ptrigCanonicalVert η ψ 3 - ptrigCanonicalVert η ψ 0 = ptrigU1 η ψ + ptrigU3 η ψ := by
    unfold ptrigU1 ptrigU2 ptrigU3
    refine ⟨?_, ?_, ?_⟩
    · ext m; simp; ring
    · ext m; simp; ring
    · ext m; simp; ring
  obtain ⟨hd1, hd2, hd3⟩ := hp_diff
  obtain ⟨hu1, _, hu3⟩ := ptrigU_coords η ψ
  -- All inner products among `(u1_3, u3_3, u2_3)` match `(ptrigU1, ptrigU3, ptrigU2)`:
  let u1_3 : Euc 3 := WithLp.toLp 2
    ![2 * Real.cos ψ * Real.sin η, 2 * Real.cos (2 * ψ) * Real.sin (2 * η), 0]
  let u3_3 : Euc 3 := WithLp.toLp 2
    ![2 * Real.sin ψ * Real.cos η, 2 * Real.sin (2 * ψ) * Real.cos (2 * η), 0]
  let u2_3 : Euc 3 := WithLp.toLp 2 ![0, 0, ‖ptrigU2 η ψ‖]
  have hn1 : ⟪u1_3, u1_3⟫ = ⟪ptrigU1 η ψ, ptrigU1 η ψ⟫ := by
    rw [hu1, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u1_3]
  have hn3 : ⟪u3_3, u3_3⟫ = ⟪ptrigU3 η ψ, ptrigU3 η ψ⟫ := by
    rw [hu3, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u3_3]
  have hn13 : ⟪u1_3, u3_3⟫ = ⟪ptrigU1 η ψ, ptrigU3 η ψ⟫ := by
    rw [hu1, hu3, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u1_3, u3_3]
  have hn2 : ⟪u2_3, u2_3⟫ = ⟪ptrigU2 η ψ, ptrigU2 η ψ⟫ := by
    conv_rhs => rw [real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [u2_3]
  have ho12 : ⟪u1_3, u2_3⟫ = 0 ∧ ⟪ptrigU1 η ψ, ptrigU2 η ψ⟫ = 0 := by
    obtain ⟨_, hu2, _⟩ := ptrigU_coords η ψ
    refine ⟨?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u1_3, u2_3, RCLike.inner_apply]
    · rw [hu1, hu2, PiLp.inner_apply, Fin.sum_univ_four]; simp [RCLike.inner_apply]
  have ho32 : ⟪u3_3, u2_3⟫ = 0 ∧ ⟪ptrigU3 η ψ, ptrigU2 η ψ⟫ = 0 := by
    obtain ⟨_, hu2, _⟩ := ptrigU_coords η ψ
    refine ⟨?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u3_3, u2_3, RCLike.inner_apply]
    · rw [hu3, hu2, PiLp.inner_apply, Fin.sum_univ_four]; simp [RCLike.inner_apply]
  -- For any `(c₁, c₃, c₂)`, `‖c₁ u1_3 + c₃ u3_3 + c₂ u2_3‖² = ‖c₁ u₁ + c₃ u₃ + c₂ u₂‖²`:
  have hlin_sq : ∀ c₁ c₃ c₂ : ℝ,
      ‖c₁ • u1_3 + c₃ • u3_3 + c₂ • u2_3‖ ^ 2 =
        ‖c₁ • ptrigU1 η ψ + c₃ • ptrigU3 η ψ + c₂ • ptrigU2 η ψ‖ ^ 2 := by
    intro c₁ c₃ c₂
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u1_3 u3_3, real_inner_comm (ptrigU1 η ψ) (ptrigU3 η ψ),
      real_inner_comm u1_3 u2_3, real_inner_comm (ptrigU1 η ψ) (ptrigU2 η ψ),
      real_inner_comm u3_3 u2_3, real_inner_comm (ptrigU3 η ψ) (ptrigU2 η ψ),
      hn1, hn3, hn2, hn13, ho12.1, ho12.2, ho32.1, ho32.2]
  have hm_eq : ∀ r : Fin 4,
      ∃ c₁ c₃ c₂ : ℝ,
        ptrigModelVert3 η ψ r - ptrigModelVert3 η ψ 0 = c₁ • u1_3 + c₃ • u3_3 + c₂ • u2_3 ∧
        ptrigCanonicalVert η ψ r - ptrigCanonicalVert η ψ 0 =
          c₁ • ptrigU1 η ψ + c₃ • ptrigU3 η ψ + c₂ • ptrigU2 η ψ := by
    intro r
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> decide
    rcases hr_cases with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, by simp [ptrigModelVert3], by simp⟩
    · refine ⟨0, 1, -1, ?_, ?_⟩
      · change (u3_3 - u2_3) - 0 = 0 • u1_3 + 1 • u3_3 + (-1 : ℝ) • u2_3; module
      · rw [hd1]; module
    · refine ⟨1, 0, -1, ?_, ?_⟩
      · change (u1_3 - u2_3) - 0 = 1 • u1_3 + 0 • u3_3 + (-1 : ℝ) • u2_3; module
      · rw [hd2]; module
    · refine ⟨1, 1, 0, ?_, ?_⟩
      · change (u1_3 + u3_3) - 0 = 1 • u1_3 + 1 • u3_3 + 0 • u2_3; module
      · rw [hd3]; module
  obtain ⟨a₁, a₃, a₂, hma, hpa⟩ := hm_eq i
  obtain ⟨b₁, b₃, b₂, hmb, hpb⟩ := hm_eq j
  have hsub_m : ptrigModelVert3 η ψ i - ptrigModelVert3 η ψ j =
      (a₁ - b₁) • u1_3 + (a₃ - b₃) • u3_3 + (a₂ - b₂) • u2_3 := by
    calc ptrigModelVert3 η ψ i - ptrigModelVert3 η ψ j
        = (ptrigModelVert3 η ψ i - ptrigModelVert3 η ψ 0) -
            (ptrigModelVert3 η ψ j - ptrigModelVert3 η ψ 0) := by abel
      _ = _ := by rw [hma, hmb]; module
  have hsub_p : ptrigCanonicalVert η ψ i - ptrigCanonicalVert η ψ j =
      (a₁ - b₁) • ptrigU1 η ψ + (a₃ - b₃) • ptrigU3 η ψ + (a₂ - b₂) • ptrigU2 η ψ := by
    calc ptrigCanonicalVert η ψ i - ptrigCanonicalVert η ψ j
        = (ptrigCanonicalVert η ψ i - ptrigCanonicalVert η ψ 0) -
            (ptrigCanonicalVert η ψ j - ptrigCanonicalVert η ψ 0) := by abel
      _ = _ := by rw [hpa, hpb]; module
  rw [hsub_m, hsub_p, hlin_sq]

/-- Explicit `EuclideanSimplex 4` in `Euc 3` realizing the canonical rotated facet of
`trigonometric4Polytope q hq` (`0 < η ≤ π / 6`, `2 η ≤ ψ ≤ π / 2`). -/
def ptrigModelSimplex {η ψ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ Real.pi / 6)
    (hψ_lo : 2 * η ≤ ψ) (hψ_hi : ψ ≤ Real.pi / 2) : EuclideanSimplex 4 where
  one_le_dim := by decide
  vertex := ptrigModelVert3 η ψ
  affineIndependent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
    obtain ⟨_, _, hwedge_eq, hu2_pos, hw_pos⟩ :=
      ptrigU_ortho_and_norms hη_pos hη_le hψ_lo hψ_hi
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_sum : c ⟨1, by decide⟩ • (ptrigModelVert3 η ψ 1 - ptrigModelVert3 η ψ 0) +
        c ⟨2, by decide⟩ • (ptrigModelVert3 η ψ 2 - ptrigModelVert3 η ψ 0) +
        c ⟨3, by decide⟩ • (ptrigModelVert3 η ψ 3 - ptrigModelVert3 η ψ 0) = 0 := by
      rw [← hc]
      have huniv : (Finset.univ : Finset {j : Fin 4 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
      rw [huniv]
      simp [add_assoc]
    -- Coordinate `2` gives `(c 1 + c 2) * (-‖u₂‖) = 0`, so `c 1 + c 2 = 0`:
    have hc2_coord := congrArg (fun z : Euc 3 ↦ z 2) hc_sum
    have h12_z : c ⟨1, by decide⟩ + c ⟨2, by decide⟩ = 0 := by
      simp only [ptrigModelVert3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc2_coord
      have : (c ⟨1, by decide⟩ + c ⟨2, by decide⟩) * ‖ptrigU2 η ψ‖ = 0 := by
        linarith only [hc2_coord]
      exact (mul_eq_zero.mp this).resolve_right hu2_pos.ne'
    -- Coordinates `0` and `1` give `(c 2 + c 3) u1_3 + (c 1 + c 3) u3_3 = 0`:
    let α := c ⟨2, by decide⟩ + c ⟨3, by decide⟩
    let γ := c ⟨1, by decide⟩ + c ⟨3, by decide⟩
    let a₀ := 2 * Real.cos ψ * Real.sin η
    let a₁ := 2 * Real.cos (2 * ψ) * Real.sin (2 * η)
    let b₀ := 2 * Real.sin ψ * Real.cos η
    let b₁ := 2 * Real.sin (2 * ψ) * Real.cos (2 * η)
    have hc0_coord := congrArg (fun z : Euc 3 ↦ z 0) hc_sum
    have hc1_coord := congrArg (fun z : Euc 3 ↦ z 1) hc_sum
    have heq0 : α * a₀ + γ * b₀ = 0 := by
      simp only [ptrigModelVert3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc0_coord
      dsimp [α, γ, a₀, b₀]; linarith only [hc0_coord]
    have heq1 : α * a₁ + γ * b₁ = 0 := by
      simp only [ptrigModelVert3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc1_coord
      dsimp [α, γ, a₁, b₁]; linarith only [hc1_coord]
    -- Determinant `a₀ * b₁ - a₁ * b ≠ 0` because `(a₀ * b₁ - a₁ * b₀)^2 = ptrigWedgeNorm13^2 > 0`:
    obtain ⟨hu1, _, hu3⟩ := ptrigU_coords η ψ
    have hdet_sq : (a₀ * b₁ - a₁ * b₀) ^ 2 = (ptrigWedgeNorm13 η ψ) ^ 2 := by
      unfold ptrigWedgeNorm13
      rw [Real.sq_sqrt (by
        have := hw_pos
        unfold ptrigWedgeNorm13 at this
        by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at this; linarith),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hu1, hu3, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      dsimp [a₀, a₁, b₀, b₁]; ring
    have hdet_ne : a₀ * b₁ - a₁ * b₀ ≠ 0 := by
      intro hz; rw [hz, zero_pow two_ne_zero] at hdet_sq
      exact (sq_pos_of_pos hw_pos).ne' hdet_sq.symm
    have hα0 : α = 0 := by
      have : α * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination b₁ * heq0 - b₀ * heq1
      exact (mul_eq_zero.mp this).resolve_right hdet_ne
    have hγ0 : γ = 0 := by
      have : γ * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination a₀ * heq1 - a₁ * heq0
      exact (mul_eq_zero.mp this).resolve_right hdet_ne
    have hc1 : c ⟨1, by decide⟩ = 0 := by dsimp [α, γ] at hα0 hγ0; linarith only [h12_z, hα0, hγ0]
    have hc2 : c ⟨2, by decide⟩ = 0 := by linarith only [h12_z, hc1]
    have hc3 : c ⟨3, by decide⟩ = 0 := by dsimp [α] at hα0; linarith only [hα0, hc2]
    rintro ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hc1
    · exact hc2
    · exact hc3

/-- General $3$-simplex volume formula in `Euc 3`: for any `σ : EuclideanSimplex 4`,
$\mathcal{H}^3(\sigma) = \frac{1}{6} |\det(v_1 - v_0, v_2 - v_0, v_3 - v_0)|$. -/
theorem tetrahedron_simplexVolume_eq_sixth_abs_det (σ : EuclideanSimplex 4) :
    let u₁ : Euc 3 := σ.vertex 1 - σ.vertex 0
    let u₂ : Euc 3 := σ.vertex 2 - σ.vertex 0
    let u₃ : Euc 3 := σ.vertex 3 - σ.vertex 0
    let M_mat : Matrix (Fin 3) (Fin 3) ℝ := fun r c ↦
      match c with
      | 0 => u₁ r
      | 1 => u₂ r
      | 2 => u₃ r
    simplexVolume σ = (1 / 6 : ℝ) * |M_mat.det| := by
  classical
  intro u₁ u₂ u₃ M_mat
  let k : Fin 4 := 0
  let a : Fin 4 → ℝ := fun _ ↦ 1
  have ha : ∀ m : Fin 4, 0 < a m := fun _ ↦ one_pos
  -- Bijection `e_idx : Fin 3 ≃ {m : Fin 4 // m ≠ 0}` sending `r ↦ r.succ`:
  let e_idx : Fin 3 ≃ {m : Fin 4 // m ≠ k} :=
    { toFun := fun r ↦ ⟨r.succ, Fin.succ_ne_zero r⟩
      invFun := fun m ↦ m.1.pred m.2
      left_inv := fun r ↦ Fin.pred_succ r
      right_inv := fun m ↦ Subtype.ext (Fin.succ_pred m.1 m.2) }
  let M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y ↦ y 0 • u₁.ofLp + y 1 • u₂.ofLp + y 2 • u₃.ofLp
      map_add' := fun x y ↦ by ext r; simp [add_smul]; ring
      map_smul' := fun c x ↦ by ext r; simp [mul_smul]; ring }
  have hM_apply : ∀ y : Fin 3 → ℝ, M y = y 0 • u₁.ofLp + y 1 • u₂.ofLp + y 2 • u₃.ofLp :=
    fun _ ↦ rfl
  have htoMat : LinearMap.toMatrix' M = M_mat := by
    ext r c
    fin_cases c
    · simpa [LinearMap.toMatrix'_apply, Pi.single_apply, M_mat] using
        congrFun (hM_apply (Pi.single 0 1)) r
    · simpa [LinearMap.toMatrix'_apply, Pi.single_apply, M_mat] using
        congrFun (hM_apply (Pi.single 1 1)) r
    · simpa [LinearMap.toMatrix'_apply, Pi.single_apply, M_mat] using
        congrFun (hM_apply (Pi.single 2 1)) r
  have hM_det : LinearMap.det M = M_mat.det := by
    rw [← LinearMap.det_toMatrix' M, htoMat]
  -- `M` is injective because `σ.vertex` is affinely independent:
  have hli_sub := (affineIndependent_iff_linearIndependent_vsub ℝ σ.vertex k).mp σ.affineIndependent
  have hM_inj : Function.Injective M := by
    intro x y hxy
    have h0 : M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let d_fn : {m : Fin 4 // m ≠ k} → ℝ := fun m ↦ (x - y) (e_idx.symm m)
    have hcomb : ∑ m : {m : Fin 4 // m ≠ k}, d_fn m • (σ.vertex m.1 -ᵥ σ.vertex k) = 0 := by
      rw [← e_idx.sum_comp]
      simp only [Fin.sum_univ_three, d_fn, Equiv.symm_apply_apply, e_idx, vsub_eq_sub]
      change (x - y) 0 • u₁ + (x - y) 1 • u₂ + (x - y) 2 • u₃ = 0
      ext r; exact congrFun h0 r
    have hd0 := Fintype.linearIndependent_iff.mp hli_sub d_fn hcomb
    ext r
    have hr := hd0 (e_idx r)
    dsimp [d_fn] at hr; rw [Equiv.symm_apply_apply] at hr
    exact sub_eq_zero.mp hr
  have hdet_ne : LinearMap.det M ≠ 0 := by
    rw [hM_det]
    intro hz
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hv_ne
    apply hM_inj
    rw [map_zero, ← LinearMap.toMatrix'_mulVec M v, htoMat]
    exact hv0
  -- Volume of `dirichletChartRegion k` in `ℝ³` equals `1 / 3! = 1 / 6`:
  have hreg_vol : (volume : Measure ({m : Fin 4 // m ≠ k} → ℝ))
      (TauCeti.Probability.dirichletChartRegion k) = ENNReal.ofReal (1 / 6 : ℝ) := by
    have h1 := TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha k
    have hpdf : TauCeti.Probability.dirichletChartPDF a k =
        (TauCeti.Probability.dirichletChartRegion k).indicator
          (fun _ ↦ ENNReal.ofReal 6) := by
      ext x
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion k
      · rw [TauCeti.Probability.dirichletChartPDF_of_mem a hx, Set.indicator_of_mem hx]
        have hsum4 : (∑ r : Fin 4, a r) = ((3 : ℕ) + 1 : ℝ) := by norm_num [a]
        rw [hsum4, Real.Gamma_nat_eq_factorial 3]
        simp [a, Real.Gamma_one, Nat.factorial]
      · rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hx, Set.indicator_of_notMem hx]
    rw [hpdf, lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion k),
      setLIntegral_const] at h1
    have h2 : ENNReal.ofReal 6 *
        (volume : Measure ({m : Fin 4 // m ≠ k} → ℝ))
          (TauCeti.Probability.dirichletChartRegion k) =
        ENNReal.ofReal 6 * ENNReal.ofReal (1 / 6 : ℝ) := by
      rw [h1, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact (ENNReal.mul_right_inj (by norm_num) ENNReal.ofReal_ne_top).mp h2
  -- Push `dirichletChartRegion k` onto `σ.openCarrier`:
  let φ_all : ({m : Fin 4 // m ≠ k} → ℝ) → Euc 3 :=
    (fun z : Euc 3 ↦ σ.vertex k + z) ∘
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ M ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm)
  have hφ_eq : ∀ x : {m : Fin 4 // m ≠ k} → ℝ,
      φ_all x = simplexDirichletMap σ (TauCeti.Probability.dirichletChart k x) := by
    intro x
    have hy : M (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm x) =
        x (e_idx 0) • u₁.ofLp + x (e_idx 1) • u₂.ofLp + x (e_idx 2) • u₃.ofLp := by
      rw [hM_apply]
      have h0 : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm x 0 = x (e_idx 0) := by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ)
          e_idx.symm x (e_idx 0)
      have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm x 1 = x (e_idx 1) := by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ)
          e_idx.symm x (e_idx 1)
      have h2 : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm x 2 = x (e_idx 2) := by
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ)
          e_idx.symm x (e_idx 2)
      rw [h0, h1, h2]
    have hlhs : φ_all x =
        σ.vertex k + (x (e_idx 0) • u₁ + x (e_idx 1) • u₂ + x (e_idx 2) • u₃) := by
      dsimp only [φ_all, Function.comp_apply]
      rw [hy]
      ext r; rfl
    have hrhs : simplexDirichletMap σ (TauCeti.Probability.dirichletChart k x) =
        σ.vertex k + (x (e_idx 0) • u₁ + x (e_idx 1) • u₂ + x (e_idx 2) • u₃) := by
      unfold simplexDirichletMap
      rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
        TauCeti.Probability.dirichletChart_apply_self,
        ← e_idx.sum_comp (fun m ↦ x m),
        ← e_idx.sum_comp (fun m ↦ TauCeti.Probability.dirichletChart k x m.1 • σ.vertex m.1)]
      simp only [Fin.sum_univ_three, TauCeti.Probability.dirichletChart_apply_coe]
      have he0 : (e_idx 0).1 = 1 := rfl
      have he1 : (e_idx 1).1 = 2 := rfl
      have he2 : (e_idx 2).1 = 3 := rfl
      rw [he0, he1, he2]
      dsimp only [u₁, u₂, u₃, k]
      module
    rw [hlhs, hrhs]
  have hφ_img : φ_all '' TauCeti.Probability.dirichletChartRegion k = σ.openCarrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hφ_eq x, mem_openCarrier_iff_baryCoord_pos]
      intro m
      rw [simplexDirichletMap, baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x)]
      exact TauCeti.Probability.dirichletChart_pos hx m
    · intro hy
      have hy_pos := (mem_openCarrier_iff_baryCoord_pos σ y).mp hy
      let x : {m : Fin 4 // m ≠ k} → ℝ := fun m ↦ baryCoord σ m.1 y
      have hchart_y : TauCeti.Probability.dirichletChart k x =
          WithLp.toLp 2 (fun m : Fin 4 ↦ baryCoord σ m y) := by
        ext m
        by_cases hmk : m = k
        · subst hmk
          rw [TauCeti.Probability.dirichletChart_apply_self]
          have htot := sum_baryCoord_eq_one σ y
          rw [Fintype.sum_eq_add_sum_subtype_ne _ k] at htot
          change 1 - ∑ j : {j : Fin 4 // j ≠ k}, baryCoord σ j.1 y = baryCoord σ k y
          linarith only [htot]
        · rw [TauCeti.Probability.dirichletChart_apply_of_ne k x hmk]
      have hx_reg : x ∈ TauCeti.Probability.dirichletChartRegion k := by
        rw [TauCeti.Probability.mem_dirichletChartRegion_iff]
        refine ⟨fun m ↦ hy_pos m.1, ?_⟩
        have htot := sum_baryCoord_eq_one σ y
        rw [Fintype.sum_eq_add_sum_subtype_ne _ k] at htot
        have hk_pos : 0 < baryCoord σ k y := hy_pos k
        dsimp only [x]
        linarith only [htot, hk_pos]
      refine ⟨x, hx_reg, ?_⟩
      rw [hφ_eq x, hchart_y]
      exact sum_baryCoord_smul_vertex σ y
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_idx.symm
  have hmap_M : (volume : Measure (Fin 3 → ℝ)).map M =
      ENNReal.ofReal |(LinearMap.det M)⁻¹| • (volume : Measure (Fin 3 → ℝ)) :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
  have hmp3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hmp4 := measurePreserving_add_left (volume : Measure (Euc 3)) (σ.vertex k)
  have hmap_φ : (volume : Measure ({m : Fin 4 // m ≠ k} → ℝ)).map φ_all =
      ENNReal.ofReal |(LinearMap.det M)⁻¹| • (volume : Measure (Euc 3)) := by
    dsimp only [φ_all]
    rw [← Measure.map_map (continuous_const_add _).measurable
        ((MeasurableEquiv.toLp 2 _).measurable.comp
          (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable)),
      ← Measure.map_map (MeasurableEquiv.toLp 2 _).measurable
        (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable),
      ← Measure.map_map M.continuous_of_finiteDimensional.measurable hmp1.measurable,
      hmp1.map_eq, hmap_M, Measure.map_smul _ (MeasurableEquiv.toLp 2 _).measurable.aemeasurable,
      hmp3.map_eq, Measure.map_smul _ (continuous_const_add _).aemeasurable, hmp4.map_eq]
  have hφ_inj : Function.Injective φ_all := by
    intro x₁ x₂ h
    rw [hφ_eq, hφ_eq] at h
    apply TauCeti.Probability.dirichletChart_injective k
    ext m
    have hm1 := baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x₁) m
    have hm2 := baryCoord_combination σ (TauCeti.Probability.sum_dirichletChart k x₂) m
    change baryCoord σ m (simplexDirichletMap σ _) = _ at hm1 hm2
    rw [← hm1, ← hm2, h]
  have hpre_open : φ_all ⁻¹' σ.openCarrier = TauCeti.Probability.dirichletChartRegion k := by
    rw [← hφ_img]; exact Set.preimage_image_eq _ hφ_inj
  have hvol_open : ENNReal.ofReal |(LinearMap.det M)⁻¹| *
      (volume : Measure (Euc 3)) σ.openCarrier = ENNReal.ofReal (1 / 6 : ℝ) := by
    have hm := congrArg (fun μ : Measure (Euc 3) ↦ μ σ.openCarrier) hmap_φ
    rw [Measure.map_apply
      ((continuous_const_add _).measurable.comp ((MeasurableEquiv.toLp 2 _).measurable.comp
        (M.continuous_of_finiteDimensional.measurable.comp hmp1.measurable)))
      σ.isOpen_openCarrier.measurableSet, hpre_open, hreg_vol] at hm
    simpa [smul_apply, smul_eq_mul] using hm.symm
  have hvol_eq :
      (volume : Measure (Euc 3)) σ.carrier = (volume : Measure (Euc 3)) σ.openCarrier := by
    let μ3 : Measure (Euc 3) := volume
    have hdiff : μ3 (σ.carrier \ σ.openCarrier) = 0 := σ.volume_carrier_sdiff_openCarrier
    have hlt_top : μ3 σ.carrier < ∞ := σ.isCompact_carrier.measure_lt_top
    have hsplit := measure_sdiff (μ := μ3) σ.openCarrier_subset_carrier
      σ.isOpen_openCarrier.measurableSet.nullMeasurableSet
      ((measure_mono σ.openCarrier_subset_carrier).trans_lt hlt_top).ne
    have hle : μ3 σ.carrier ≤ μ3 σ.openCarrier := by
      rw [hdiff] at hsplit
      exact tsub_eq_zero_iff_le.mp hsplit.symm
    exact le_antisymm hle (measure_mono σ.openCarrier_subset_carrier)
  have hvol_car : (volume : Measure (Euc 3)) σ.carrier = ENNReal.ofReal (simplexVolume σ) :=
    volume_carrier_eq_ofReal_simplexVolume σ
  rw [← hvol_eq, hvol_car, ← ENNReal.ofReal_mul (abs_nonneg _)] at hvol_open
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (abs_nonneg _) (simplexVolume_pos σ).le) (by norm_num)).mp hvol_open
  rw [abs_inv, hM_det] at hreal
  have hdet_abs_pos : 0 < |M_mat.det| := abs_pos.mpr (hM_det ▸ hdet_ne)
  field_simp [hdet_abs_pos.ne'] at hreal ⊢
  linarith only [hreal]

/-- Isometric `2`-simplex (`EuclideanSimplex 3` in `Euc 2`) representing the face of any
`σ : EuclideanSimplex 4` opposite vertex `r : Fin 4`. -/
def oppositeFaceSimplex3 (σ : EuclideanSimplex 4) (r : Fin 4) : EuclideanSimplex 3 := by
  -- Order `{s : Fin 4 // s ≠ r}` via `Fin.succAbove r : Fin 3 ↪o Fin 4`:
  let v_sub : Fin 3 → Euc 3 := fun i ↦ σ.vertex (r.succAbove i)
  have haff_sub : AffineIndependent ℝ v_sub :=
    σ.affineIndependent.comp_embedding r.succAboveOrderEmb.toEmbedding
  let V₂ : Submodule ℝ (Euc 3) := vectorSpan ℝ (Set.range v_sub)
  have hfr2 : Module.finrank ℝ V₂ = 2 := by
    have hdim := haff_sub.finrank_vectorSpan_add_one
    rw [Fintype.card_fin] at hdim
    change Module.finrank ℝ V₂ + 1 = 3 at hdim
    omega
  let b₂ : OrthonormalBasis (Fin 2) ℝ V₂ :=
    (stdOrthonormalBasis ℝ V₂).reindex (Fintype.equivOfCardEq (by simp [hfr2]))
  let proj : Euc 3 → Euc 2 := fun z ↦
    WithLp.toLp 2 ![⟪(b₂ 0).1, z - v_sub 0⟫, ⟪(b₂ 1).1, z - v_sub 0⟫]
  have hdist_proj : ∀ i j : Fin 3, ‖proj (v_sub i) - proj (v_sub j)‖ = ‖v_sub i - v_sub j‖ := by
    intro i j
    suffices hsq : ‖proj (v_sub i) - proj (v_sub j)‖ ^ 2 = ‖v_sub i - v_sub j‖ ^ 2 by
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hmem_ij : v_sub i - v_sub j ∈ V₂ :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
    have hrepr := b₂.sum_repr ⟨v_sub i - v_sub j, hmem_ij⟩
    rw [Fin.sum_univ_two, b₂.repr_apply_apply, b₂.repr_apply_apply] at hrepr
    have hval := (congrArg Subtype.val hrepr).symm
    change v_sub i - v_sub j =
      ⟪(b₂ 0).1, v_sub i - v_sub j⟫ • (b₂ 0).1 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ • (b₂ 1).1 at hval
    have hn0 : ‖(b₂ 0).1‖ = 1 := b₂.orthonormal.1 0
    have hn1 : ‖(b₂ 1).1‖ = 1 := b₂.orthonormal.1 1
    have ho01 : ⟪(b₂ 0).1, (b₂ 1).1⟫ = 0 := b₂.orthonormal.2 (by decide)
    have hrhs_sq : ‖v_sub i - v_sub j‖ ^ 2 =
        ⟪(b₂ 0).1, v_sub i - v_sub j⟫ ^ 2 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ ^ 2 := by
      conv_lhs => rw [hval]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn0, hn1,
        real_inner_comm (b₂ 0).1 (b₂ 1).1, ho01]
      ring
    have hlhs_sq : ‖proj (v_sub i) - proj (v_sub j)‖ ^ 2 =
        ⟪(b₂ 0).1, v_sub i - v_sub j⟫ ^ 2 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [proj, RCLike.inner_apply, conj_trivial]
      have hs0 : ⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫ =
          ⟪(b₂ 0).1, v_sub i - v_sub j⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      have hs1 : ⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫ =
          ⟪(b₂ 1).1, v_sub i - v_sub j⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      change (⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫) *
          (⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫) +
        (⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫) *
          (⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫) = _
      rw [hs0, hs1]; ring
    rw [hlhs_sq, hrhs_sq]
  refine ⟨by decide, fun i ↦ proj (v_sub i), ?_⟩
  -- Affine independence in `Euc 2` from Gram preservation with `v_sub`:
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro c hc
  have hli_v := (affineIndependent_iff_linearIndependent_vsub ℝ v_sub (0 : Fin 3)).mp haff_sub
  -- `‖∑ c_j (proj v_j - proj v_0)‖² = ‖∑ c_j (v_j - v_0)‖²` by Gram equality:
  let e1_2 : Euc 2 := proj (v_sub 1) - proj (v_sub 0)
  let e2_2 : Euc 2 := proj (v_sub 2) - proj (v_sub 0)
  let e1_3 : Euc 3 := v_sub 1 - v_sub 0
  let e2_3 : Euc 3 := v_sub 2 - v_sub 0
  have hn1 : ‖e1_2‖ ^ 2 = ‖e1_3‖ ^ 2 := by rw [hdist_proj 1 0]
  have hn2 : ‖e2_2‖ ^ 2 = ‖e2_3‖ ^ 2 := by rw [hdist_proj 2 0]
  have hn12 : ‖e1_2 - e2_2‖ ^ 2 = ‖e1_3 - e2_3‖ ^ 2 := by
    have hd_2 : e1_2 - e2_2 = proj (v_sub 1) - proj (v_sub 2) := by dsimp [e1_2, e2_2]; abel
    have hd_3 : e1_3 - e2_3 = v_sub 1 - v_sub 2 := by dsimp [e1_3, e2_3]; abel
    rw [hd_2, hd_3, hdist_proj 1 2]
  have hinner_eq : ⟪e1_2, e2_2⟫ = ⟪e1_3, e2_3⟫ := by
    linarith only [norm_sub_sq_real e1_2 e2_2, norm_sub_sq_real e1_3 e2_3, hn1, hn2, hn12]
  have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
  have hc2 : c ⟨1, by decide⟩ • e1_2 + c ⟨2, by decide⟩ • e2_2 = 0 := by
    rw [huniv] at hc; simpa [e1_2, e2_2] using hc
  have hnorm3_sq : ‖c ⟨1, by decide⟩ • e1_3 + c ⟨2, by decide⟩ • e2_3‖ ^ 2 = 0 := by
    have hnorm2_sq : ‖c ⟨1, by decide⟩ • e1_2 + c ⟨2, by decide⟩ • e2_2‖ ^ 2 = 0 := by
      rw [hc2, norm_zero]; ring
    rw [← hnorm2_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hn1, hn2, real_inner_comm e1_2 e2_2, real_inner_comm e1_3 e2_3, hinner_eq]
  have hc3_zero : ∑ j : {j : Fin 3 // j ≠ 0}, c j • (v_sub j.1 -ᵥ v_sub 0) = 0 := by
    rw [huniv]
    simpa [e1_3, e2_3] using norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm3_sq)
  exact Fintype.linearIndependent_iff.mp hli_v c hc3_zero

/-- Exact Gram-determinant formula for the area $\mathcal{H}^2(F_r)$ of `oppositeFaceSimplex3 σ r`:
$$\mathcal{H}^2(F_r) = \frac{1}{2}\sqrt{\|a\|_2^2 \|b\|_2^2 - \langle a, b \rangle^2}$$
where $a = v_{r.\mathrm{succAbove}\,1} - v_{r.\mathrm{succAbove}\,0}$ and
$b = v_{r.\mathrm{succAbove}\,2} - v_{r.\mathrm{succAbove}\,0}$. -/
theorem oppositeFaceSimplex3_volume_eq (σ : EuclideanSimplex 4) (r : Fin 4) :
    let a : Euc 3 := σ.vertex (r.succAbove 1) - σ.vertex (r.succAbove 0)
    let b : Euc 3 := σ.vertex (r.succAbove 2) - σ.vertex (r.succAbove 0)
    simplexVolume (oppositeFaceSimplex3 σ r) =
      (1 / 2 : ℝ) * Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
  intro a b
  set τ := oppositeFaceSimplex3 σ r
  rw [triangle_simplexVolume_eq_half_sin τ (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)]
  let u : Euc 2 := τ.vertex 1 - τ.vertex 0
  let w : Euc 2 := τ.vertex 2 - τ.vertex 0
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm u w
  change Real.sin (triangleOppositeAngle τ 1 2 0) * (‖u‖ * ‖w‖) =
    Real.sqrt (⟪u, u⟫ * ⟪w, w⟫ - ⟪u, w⟫ * ⟪u, w⟫) at hsin
  -- Pairwise distances of `τ` match `r.succAbove` on `σ`:
  have hdist_τ : ∀ i j : Fin 3,
      ‖τ.vertex i - τ.vertex j‖ = ‖σ.vertex (r.succAbove i) - σ.vertex (r.succAbove j)‖ := by
    intro i j
    suffices hsq : ‖τ.vertex i - τ.vertex j‖ ^ 2 =
        ‖σ.vertex (r.succAbove i) - σ.vertex (r.succAbove j)‖ ^ 2 by
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let v_sub : Fin 3 → Euc 3 := fun m ↦ σ.vertex (r.succAbove m)
    have haff_sub : AffineIndependent ℝ v_sub :=
      σ.affineIndependent.comp_embedding r.succAboveOrderEmb.toEmbedding
    let V₂ : Submodule ℝ (Euc 3) := vectorSpan ℝ (Set.range v_sub)
    have hfr2 : Module.finrank ℝ V₂ = 2 := by
      have hdim := haff_sub.finrank_vectorSpan_add_one
      rw [Fintype.card_fin] at hdim
      change Module.finrank ℝ V₂ + 1 = 3 at hdim
      omega
    let b₂ : OrthonormalBasis (Fin 2) ℝ V₂ :=
      (stdOrthonormalBasis ℝ V₂).reindex (Fintype.equivOfCardEq (by simp [hfr2]))
    have hmem_ij : v_sub i - v_sub j ∈ V₂ :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
    have hrepr := b₂.sum_repr ⟨v_sub i - v_sub j, hmem_ij⟩
    rw [Fin.sum_univ_two, b₂.repr_apply_apply, b₂.repr_apply_apply] at hrepr
    have hval := (congrArg Subtype.val hrepr).symm
    change v_sub i - v_sub j =
      ⟪(b₂ 0).1, v_sub i - v_sub j⟫ • (b₂ 0).1 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ • (b₂ 1).1 at hval
    have hn0 : ‖(b₂ 0).1‖ = 1 := b₂.orthonormal.1 0
    have hn1 : ‖(b₂ 1).1‖ = 1 := b₂.orthonormal.1 1
    have ho01 : ⟪(b₂ 0).1, (b₂ 1).1⟫ = 0 := b₂.orthonormal.2 (by decide)
    have hrhs_sq : ‖v_sub i - v_sub j‖ ^ 2 =
        ⟪(b₂ 0).1, v_sub i - v_sub j⟫ ^ 2 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ ^ 2 := by
      conv_lhs => rw [hval]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn0, hn1,
        real_inner_comm (b₂ 0).1 (b₂ 1).1, ho01]
      ring
    have hlhs_sq : ‖τ.vertex i - τ.vertex j‖ ^ 2 =
        ⟪(b₂ 0).1, v_sub i - v_sub j⟫ ^ 2 + ⟪(b₂ 1).1, v_sub i - v_sub j⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [τ, oppositeFaceSimplex3]
      simp only [RCLike.inner_apply, conj_trivial]
      have hs0 : ⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫ =
          ⟪(b₂ 0).1, v_sub i - v_sub j⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      have hs1 : ⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫ =
          ⟪(b₂ 1).1, v_sub i - v_sub j⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      change (⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫) *
          (⟪(b₂ 0).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 0).1, v_sub j - v_sub 0⟫) +
        (⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫) *
          (⟪(b₂ 1).1, v_sub i - v_sub 0⟫ - ⟪(b₂ 1).1, v_sub j - v_sub 0⟫) = _
      rw [hs0, hs1]; ring
    rw [hlhs_sq, hrhs_sq]
  have hnu : ‖u‖ ^ 2 = ‖a‖ ^ 2 := by rw [show ‖u‖ = ‖a‖ from hdist_τ 1 0]
  have hnw : ‖w‖ ^ 2 = ‖b‖ ^ 2 := by rw [show ‖w‖ = ‖b‖ from hdist_τ 2 0]
  have hnuw : ‖u - w‖ ^ 2 = ‖a - b‖ ^ 2 := by
    have hd1 : u - w = τ.vertex 1 - τ.vertex 2 := by dsimp [u, w]; abel
    have hd2 : a - b = σ.vertex (r.succAbove 1) - σ.vertex (r.succAbove 2) := by
      dsimp [a, b]; abel
    rw [hd1, hd2, hdist_τ 1 2]
  have hinner_eq : ⟪u, w⟫ = ⟪a, b⟫ := by
    linarith only [norm_sub_sq_real u w, norm_sub_sq_real a b, hnu, hnw, hnuw]
  have hgram_eq : ⟪u, u⟫ * ⟪w, w⟫ - ⟪u, w⟫ * ⟪u, w⟫ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu, hnw, hinner_eq]
    ring
  calc (1 / 2 : ℝ) * ‖τ.vertex 1 - τ.vertex 0‖ * ‖τ.vertex 2 - τ.vertex 0‖ *
        Real.sin (triangleOppositeAngle τ 1 2 0)
      = (1 / 2 : ℝ) * (Real.sin (triangleOppositeAngle τ 1 2 0) * (‖u‖ * ‖w‖)) := by
          dsimp [u, w]; ring
    _ = (1 / 2 : ℝ) * Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
          rw [hsin, hgram_eq]

/-- **Exterior-Product Volume, Opposite $2$-Face Areas, & Altitude Cancellation Lemma
(`lem_ptrig_exterior_altitude_identity`, `AlexandrovSpectralPolytopes-2026.tex` L2529–2580)**:
for every $\eta, \psi \in \mathbb{R}$ with $0 < \eta \le \pi / 6$ and $2\eta \le \psi \le \pi / 2$,
letting $\sigma := \mathrm{ptrigModelSimplex}\,h\eta_{\mathrm{pos}}\,h\eta_{\mathrm{le}}\,
h\psi_{\mathrm{lo}}\,h\psi_{\mathrm{hi}}$ (isometric in $\mathbb{R}^4$ to
$\operatorname{conv}\{\gamma_{\mathrm{trig}}(\pm\psi \pm \eta)\}$):
1. $u_2 \perp \operatorname{span}(u_1, u_3)$,
   $\|u_2\|_2 = 2\sin\eta\sin\psi\sqrt{1 + 16\cos^2\eta\cos^2\psi}$, and
   $\|u_1 \wedge u_3\|_2 = 8\sin\eta\sin\psi(\sin^2\psi - \sin^2\eta)$.
2. Exact $3$-volume (**factor $1/3$, manuscript L2554**):
   $$\mathcal{H}^3(\sigma) = \frac{1}{3}\,\|u_2\|_2\,\|u_1 \wedge u_3\|_2.$$
3. All four opposite $2$-face areas $\mathcal{H}^2(F_r)$ (`r = 0, 1, 2, 3`):
   - $\mathcal{H}^2(F_0) = \mathcal{H}^2(F_3) =
     \frac{1}{2}\sqrt{\|u_2\|_2^2 \|u_3 - u_1\|_2^2 + \|u_1 \wedge u_3\|_2^2}$,
   - $\mathcal{H}^2(F_1) = \mathcal{H}^2(F_2) =
     \frac{1}{2}\sqrt{\|u_2\|_2^2 \|u_1 + u_3\|_2^2 + \|u_1 \wedge u_3\|_2^2}$,
   and $a_r(\sigma) = 3\mathcal{H}^3(\sigma) / \mathcal{H}^2(F_r)$ for all $r \in \mathrm{Fin}\,4$.
4. Exact altitude stiffness identity and uniform cancellation bound:
   $$\mathcal{H}^3(\sigma)\sum_{r=0}^3 a_r(\sigma)^{-2}
     = \frac{\|u_2\|_2(\|u_1\|_2^2 + \|u_3\|_2^2)}{3\,\|u_1 \wedge u_3\|_2}
       + \frac{\|u_1 \wedge u_3\|_2}{3\,\|u_2\|_2}
     \le C_1 := \frac{10\sqrt{17} + 4}{3} < 15.08.$$ -/
theorem lem_ptrig_exterior_altitude_identity {η ψ : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ Real.pi / 6)
    (hψ_lo : 2 * η ≤ ψ) (hψ_hi : ψ ≤ Real.pi / 2) :
    let σ := ptrigModelSimplex hη_pos hη_le hψ_lo hψ_hi
    let u₁ := ptrigU1 η ψ
    let u₂ := ptrigU2 η ψ
    let u₃ := ptrigU3 η ψ
    let W₁₃ := ptrigWedgeNorm13 η ψ
    (∀ z ∈ Submodule.span ℝ ({u₁, u₃} : Set (Euc 4)), ⟪u₂, z⟫ = 0) ∧
    ‖u₂‖ = 2 * Real.sin η * Real.sin ψ * Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2) ∧
    W₁₃ = 8 * Real.sin η * Real.sin ψ * (Real.sin ψ ^ 2 - Real.sin η ^ 2) ∧
    simplexVolume σ = (1 / 3 : ℝ) * ‖u₂‖ * W₁₃ ∧
    simplexVolume (oppositeFaceSimplex3 σ 0) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) ∧
    simplexVolume (oppositeFaceSimplex3 σ 3) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) ∧
    simplexVolume (oppositeFaceSimplex3 σ 1) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) ∧
    simplexVolume (oppositeFaceSimplex3 σ 2) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) ∧
    (∀ r : Fin 4,
      simplexAltitude σ r = 3 * simplexVolume σ / simplexVolume (oppositeFaceSimplex3 σ r)) ∧
    simplexVolume σ * (∑ r : Fin 4, (simplexAltitude σ r)⁻¹ ^ 2) =
      ‖u₂‖ * (‖u₁‖ ^ 2 + ‖u₃‖ ^ 2) / (3 * W₁₃) + W₁₃ / (3 * ‖u₂‖) ∧
    simplexVolume σ * (∑ r : Fin 4, (simplexAltitude σ r)⁻¹ ^ 2) ≤ ptrigC1 ∧
    ptrigC1 < 15.08 := by
  intro σ u₁ u₂ u₃ W₁₃
  obtain ⟨horth, hu₂_eq, hW_eq, hu₂_pos, hW_pos⟩ :=
    ptrigU_ortho_and_norms hη_pos hη_le hψ_lo hψ_hi
  obtain ⟨hu₁_c, _, hu₃_c⟩ := ptrigU_coords η ψ
  have hW_sq : W₁₃ ^ 2 = ‖u₁‖ ^ 2 * ‖u₃‖ ^ 2 - ⟪u₁, u₃⟫ ^ 2 := by
    dsimp [W₁₃, ptrigWedgeNorm13, u₁, u₃]
    exact Real.sq_sqrt (by
      have := hW_pos; unfold ptrigWedgeNorm13 at this
      by_contra hneg; push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at this; linarith)
  -- Coordinates of `u1_3, u3_3` in `ℝ²`:
  let a₀ := 2 * Real.cos ψ * Real.sin η
  let a₁ := 2 * Real.cos (2 * ψ) * Real.sin (2 * η)
  let b₀ := 2 * Real.sin ψ * Real.cos η
  let b₁ := 2 * Real.sin (2 * ψ) * Real.cos (2 * η)
  let Δ₁₃ : ℝ := a₀ * b₁ - a₁ * b₀
  have hΔ_sq : Δ₁₃ ^ 2 = W₁₃ ^ 2 := by
    rw [hW_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp [u₁, u₃, Δ₁₃, a₀, a₁, b₀, b₁]
    rw [hu₁_c, hu₃_c, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hΔ_abs : |Δ₁₃| = W₁₃ := by
    rw [← Real.sqrt_sq_eq_abs, hΔ_sq, Real.sqrt_sq hW_pos.le]
  have hΔ_ne : Δ₁₃ ≠ 0 := abs_pos.mp (hΔ_abs.symm ▸ hW_pos)
  -- 1. `3`-volume `simplexVolume σ = (1 / 3) * ‖u₂‖ * W₁₃`:
  have hvol_σ : simplexVolume σ = (1 / 3 : ℝ) * ‖u₂‖ * W₁₃ := by
    rw [tetrahedron_simplexVolume_eq_sixth_abs_det σ]
    let M_mat : Matrix (Fin 3) (Fin 3) ℝ := fun r c ↦
      match c with
      | 0 => (σ.vertex 1 - σ.vertex 0) r
      | 1 => (σ.vertex 2 - σ.vertex 0) r
      | 2 => (σ.vertex 3 - σ.vertex 0) r
    have hdet_M : M_mat.det = -2 * ‖u₂‖ * Δ₁₃ := by
      rw [Matrix.det_fin_three]
      simp only [M_mat, σ, ptrigModelSimplex, ptrigModelVert3, PiLp.sub_apply,
        PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      dsimp [u₂, Δ₁₃, a₀, a₁, b₀, b₁]
      ring
    change (1 / 6 : ℝ) * |M_mat.det| = (1 / 3 : ℝ) * ‖u₂‖ * W₁₃
    rw [hdet_M, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hu₂_pos, hΔ_abs]
    linear_combination ‖u₂‖ * W₁₃ * v3_ptrig_volume_factor
  -- 2. All four opposite `2`-face areas (`oppositeFaceSimplex3 σ r`):
  -- Helper matching inner products of `σ.vertex` edges with `(u₁, u₃, u₂)`:
  let u1_3 : Euc 3 := WithLp.toLp 2 ![a₀, a₁, 0]
  let u3_3 : Euc 3 := WithLp.toLp 2 ![b₀, b₁, 0]
  let u2_3 : Euc 3 := WithLp.toLp 2 ![0, 0, ‖u₂‖]
  have hn1 : ‖u1_3‖ ^ 2 = ‖u₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp [u₁]
    rw [hu₁_c, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u1_3, a₀, a₁]
  have hn3 : ‖u3_3‖ ^ 2 = ‖u₃‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp [u₃]
    rw [hu₃_c, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u3_3, b₀, b₁]
  have hn2 : ‖u2_3‖ ^ 2 = ‖u₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [u2_3]
  have hin13 : ⟪u1_3, u3_3⟫ = ⟪u₁, u₃⟫ := by
    dsimp [u₁, u₃]; rw [hu₁_c, hu₃_c, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp [u1_3, u3_3, a₀, a₁, b₀, b₁]
  have ho12 : ⟪u1_3, u2_3⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u1_3, u2_3, RCLike.inner_apply]
  have ho32 : ⟪u3_3, u2_3⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u3_3, u2_3, RCLike.inner_apply]
  have hdiff_norm : ‖u₃ - u₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₃‖ ^ 2 - 2 * ⟪u₁, u₃⟫ := by
    rw [norm_sub_sq_real, real_inner_comm u₁ u₃]; ring
  have hsum_norm : ‖u₁ + u₃‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₃‖ ^ 2 + 2 * ⟪u₁, u₃⟫ := by
    rw [norm_add_sq_real]; ring
  -- Evaluate `oppositeFaceSimplex3_volume_eq σ r` for `r = 0, 3, 1, 2`:
  have harea0 : simplexVolume (oppositeFaceSimplex3 σ 0) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) := by
    rw [oppositeFaceSimplex3_volume_eq σ 0]
    congr 2
    have ha_eq : σ.vertex ((0 : Fin 4).succAbove 1) - σ.vertex ((0 : Fin 4).succAbove 0) =
        u1_3 - u3_3 := by
      change (u1_3 - u2_3) - (u3_3 - u2_3) = u1_3 - u3_3; abel
    have hb_eq : σ.vertex ((0 : Fin 4).succAbove 2) - σ.vertex ((0 : Fin 4).succAbove 0) =
        u1_3 + u2_3 := by
      change (u1_3 + u3_3) - (u3_3 - u2_3) = u1_3 + u2_3; abel
    rw [ha_eq, hb_eq, norm_sub_sq_real, norm_add_sq_real, hn1, hn3, hn2, hin13, ho12,
      inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, hn1,
      ho12, ho32, real_inner_comm u1_3 u3_3, hin13, hdiff_norm, hW_sq]
    ring
  have harea3 : simplexVolume (oppositeFaceSimplex3 σ 3) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) := by
    rw [oppositeFaceSimplex3_volume_eq σ 3]
    congr 2
    have ha_eq : σ.vertex ((3 : Fin 4).succAbove 1) - σ.vertex ((3 : Fin 4).succAbove 0) =
        u3_3 - u2_3 := by
      change (u3_3 - u2_3) - 0 = u3_3 - u2_3; abel
    have hb_eq : σ.vertex ((3 : Fin 4).succAbove 2) - σ.vertex ((3 : Fin 4).succAbove 0) =
        u1_3 - u2_3 := by
      change (u1_3 - u2_3) - 0 = u1_3 - u2_3; abel
    rw [ha_eq, hb_eq, norm_sub_sq_real, norm_sub_sq_real, hn3, hn1, hn2, ho32, ho12,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hn2,
      ho32, real_inner_comm u1_3 u3_3, real_inner_comm u1_3 u2_3, hin13, ho12, hdiff_norm, hW_sq]
    ring
  have harea1 : simplexVolume (oppositeFaceSimplex3 σ 1) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) := by
    rw [oppositeFaceSimplex3_volume_eq σ 1]
    congr 2
    have ha_eq : σ.vertex ((1 : Fin 4).succAbove 1) - σ.vertex ((1 : Fin 4).succAbove 0) =
        u1_3 - u2_3 := by
      change (u1_3 - u2_3) - 0 = u1_3 - u2_3; abel
    have hb_eq : σ.vertex ((1 : Fin 4).succAbove 2) - σ.vertex ((1 : Fin 4).succAbove 0) =
        u1_3 + u3_3 := by
      change (u1_3 + u3_3) - 0 = u1_3 + u3_3; abel
    rw [ha_eq, hb_eq, norm_sub_sq_real, norm_add_sq_real, hn1, hn2, hn3, ho12, hin13,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hn1,
      hin13, real_inner_comm u1_3 u2_3, real_inner_comm u3_3 u2_3, ho12, ho32, hsum_norm, hW_sq]
    ring
  have harea2 : simplexVolume (oppositeFaceSimplex3 σ 2) =
      (1 / 2 : ℝ) * Real.sqrt (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) := by
    rw [oppositeFaceSimplex3_volume_eq σ 2]
    congr 2
    have ha_eq : σ.vertex ((2 : Fin 4).succAbove 1) - σ.vertex ((2 : Fin 4).succAbove 0) =
        u3_3 - u2_3 := by
      change (u3_3 - u2_3) - 0 = u3_3 - u2_3; abel
    have hb_eq : σ.vertex ((2 : Fin 4).succAbove 2) - σ.vertex ((2 : Fin 4).succAbove 0) =
        u1_3 + u3_3 := by
      change (u1_3 + u3_3) - 0 = u1_3 + u3_3; abel
    rw [ha_eq, hb_eq, norm_sub_sq_real, norm_add_sq_real, hn3, hn2, hn1, ho32, hin13,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hn3,
      real_inner_comm u1_3 u3_3, real_inner_comm u1_3 u2_3, real_inner_comm u3_3 u2_3,
      hin13, ho12, ho32, hsum_norm, hW_sq]
    ring
  -- 3. Closed-form barycentric gradients `baryGrad σ r` and `a_r(σ) = 3 H³(σ) / H²(F_r)`:
  let w₁p : Euc 3 := WithLp.toLp 2 ![b₁ / Δ₁₃, -b₀ / Δ₁₃, 0]
  let w₃p : Euc 3 := WithLp.toLp 2 ![-a₁ / Δ₁₃, a₀ / Δ₁₃, 0]
  let ez : Euc 3 := WithLp.toLp 2 ![0, 0, 1 / ‖u₂‖]
  have hu₂_ne : ‖u₂‖ ≠ 0 := hu₂_pos.ne'
  have hw_dual :
      ⟪w₁p, u1_3⟫ = 1 ∧ ⟪w₁p, u3_3⟫ = 0 ∧ ⟪w₁p, u2_3⟫ = 0 ∧
      ⟪w₃p, u1_3⟫ = 0 ∧ ⟪w₃p, u3_3⟫ = 1 ∧ ⟪w₃p, u2_3⟫ = 0 ∧
      ⟪ez, u1_3⟫ = 0 ∧ ⟪ez, u3_3⟫ = 0 ∧ ⟪ez, u2_3⟫ = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [w₁p, u1_3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hnum : a₀ * (b₁ / Δ₁₃) + a₁ * (-b₀ / Δ₁₃) + 0 * 0 = Δ₁₃ / Δ₁₃ := by
        dsimp [Δ₁₃]; ring
      rw [hnum, div_self hΔ_ne]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [w₁p, u3_3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [w₁p, u2_3]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [w₃p, u1_3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [w₃p, u3_3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hnum : b₀ * (-a₁ / Δ₁₃) + b₁ * (a₀ / Δ₁₃) + 0 * 0 = Δ₁₃ / Δ₁₃ := by
        dsimp [Δ₁₃]; ring
      rw [hnum, div_self hΔ_ne]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [w₃p, u2_3]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [ez, u1_3]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [ez, u3_3]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [ez, u2_3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_add]
      exact mul_one_div_cancel hu₂_ne
  obtain ⟨hw11, hw13, hw12, hw31, hw33, hw32, hez1, hez3, hez2⟩ := hw_dual
  let g_cand : Fin 4 → Euc 3
    | 0 => (1 / 2 : ℝ) • (-w₁p - w₃p + ez)
    | 1 => (1 / 2 : ℝ) • (-w₁p + w₃p - ez)
    | 2 => (1 / 2 : ℝ) • (w₁p - w₃p - ez)
    | 3 => (1 / 2 : ℝ) • (w₁p + w₃p + ez)
  have hbaryGrad_eq : ∀ r : Fin 4, baryGrad σ r = g_cand r := by
    intro r
    let b_r := σ.affineBasis.basisOf r
    apply ext_inner_right ℝ
    intro z
    rw [← b_r.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have hbj : b_r j = σ.vertex j.1 - σ.vertex r := by
      rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
    rw [hbj, ← baryCoord_sub_eq_inner σ r (σ.vertex j.1) (σ.vertex r),
      baryCoord_vertex_ne σ j.2.symm, baryCoord_vertex_eq, zero_sub]
    symm
    rcases j with ⟨s, hsr⟩
    fin_cases r <;> fin_cases s
    · exact absurd rfl hsr
    · change ⟪(1 / 2 : ℝ) • (-w₁p - w₃p + ez), (u3_3 - u2_3) - 0⟫ = -1
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_sub_right,
        inner_neg_left, sub_zero, hw13, hw12, hw33, hw32, hez3, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (-w₁p - w₃p + ez), (u1_3 - u2_3) - 0⟫ = -1
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_sub_right,
        inner_neg_left, sub_zero, hw11, hw12, hw31, hw32, hez1, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (-w₁p - w₃p + ez), (u1_3 + u3_3) - 0⟫ = -1
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_add_right,
        inner_neg_left, sub_zero, hw11, hw13, hw31, hw33, hez1, hez3]; ring
    · change ⟪(1 / 2 : ℝ) • (-w₁p + w₃p - ez), 0 - (u3_3 - u2_3)⟫ = -1
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_sub_right,
        inner_neg_left, zero_sub, inner_neg_right, hw13, hw12, hw33, hw32, hez3, hez2]; ring
    · exact absurd rfl hsr
    · change ⟪(1 / 2 : ℝ) • (-w₁p + w₃p - ez), (u1_3 - u2_3) - (u3_3 - u2_3)⟫ = -1
      have : (u1_3 - u2_3) - (u3_3 - u2_3) = u1_3 - u3_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_sub_right,
        inner_neg_left, hw11, hw13, hw31, hw33, hez1, hez3]; ring
    · change ⟪(1 / 2 : ℝ) • (-w₁p + w₃p - ez), (u1_3 + u3_3) - (u3_3 - u2_3)⟫ = -1
      have : (u1_3 + u3_3) - (u3_3 - u2_3) = u1_3 + u2_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left, inner_add_right,
        inner_neg_left, hw11, hw12, hw31, hw32, hez1, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (w₁p - w₃p - ez), 0 - (u1_3 - u2_3)⟫ = -1
      simp only [real_inner_smul_left, inner_sub_left, inner_sub_right, zero_sub,
        inner_neg_right, hw11, hw12, hw31, hw32, hez1, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (w₁p - w₃p - ez), (u3_3 - u2_3) - (u1_3 - u2_3)⟫ = -1
      have : (u3_3 - u2_3) - (u1_3 - u2_3) = u3_3 - u1_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_sub_left, inner_sub_right,
        hw13, hw11, hw33, hw31, hez3, hez1]; ring
    · exact absurd rfl hsr
    · change ⟪(1 / 2 : ℝ) • (w₁p - w₃p - ez), (u1_3 + u3_3) - (u1_3 - u2_3)⟫ = -1
      have : (u1_3 + u3_3) - (u1_3 - u2_3) = u3_3 + u2_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_sub_left, inner_add_right,
        hw13, hw12, hw33, hw32, hez3, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (w₁p + w₃p + ez), 0 - (u1_3 + u3_3)⟫ = -1
      simp only [real_inner_smul_left, inner_add_left, inner_add_right, zero_sub,
        inner_neg_right, hw11, hw13, hw31, hw33, hez1, hez3]; ring
    · change ⟪(1 / 2 : ℝ) • (w₁p + w₃p + ez), (u3_3 - u2_3) - (u1_3 + u3_3)⟫ = -1
      have : (u3_3 - u2_3) - (u1_3 + u3_3) = -u1_3 - u2_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_add_left, inner_sub_right, inner_neg_right,
        hw11, hw12, hw31, hw32, hez1, hez2]; ring
    · change ⟪(1 / 2 : ℝ) • (w₁p + w₃p + ez), (u1_3 - u2_3) - (u1_3 + u3_3)⟫ = -1
      have : (u1_3 - u2_3) - (u1_3 + u3_3) = -u3_3 - u2_3 := by abel
      rw [this]
      simp only [real_inner_smul_left, inner_add_left, inner_sub_right, inner_neg_right,
        hw13, hw12, hw33, hw32, hez3, hez2]; ring
    · exact absurd rfl hsr
  -- Squared norms of `g_cand r` (`r = 0, 1, 2, 3`):
  have hgrad_sq_03 : ‖g_cand 0‖ ^ 2 =
      (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) / (4 * ‖u₂‖ ^ 2 * W₁₃ ^ 2) ∧
      ‖g_cand 3‖ ^ 2 =
      (‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2) / (4 * ‖u₂‖ ^ 2 * W₁₃ ^ 2) := by
    have hdiff31 : ‖u₃ - u₁‖ ^ 2 = (b₀ - a₀) ^ 2 + (b₁ - a₁) ^ 2 := by
      rw [hdiff_norm, ← hn1, ← hn3, ← hin13,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [u1_3, u3_3]; ring
    refine ⟨?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [g_cand, w₁p, w₃p, ez, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hdiff31, ← hΔ_sq]
      field_simp [hΔ_ne, hu₂_ne]; ring
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [g_cand, w₁p, w₃p, ez, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hdiff31, ← hΔ_sq]
      field_simp [hΔ_ne, hu₂_ne]; ring
  have hgrad_sq_12 : ‖g_cand 1‖ ^ 2 =
      (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) / (4 * ‖u₂‖ ^ 2 * W₁₃ ^ 2) ∧
      ‖g_cand 2‖ ^ 2 =
      (‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2) / (4 * ‖u₂‖ ^ 2 * W₁₃ ^ 2) := by
    have hsum13 : ‖u₁ + u₃‖ ^ 2 = (a₀ + b₀) ^ 2 + (a₁ + b₁) ^ 2 := by
      rw [hsum_norm, ← hn1, ← hn3, ← hin13,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [u1_3, u3_3]; ring
    refine ⟨?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [g_cand, w₁p, w₃p, ez, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hsum13, ← hΔ_sq]
      field_simp [hΔ_ne, hu₂_ne]; ring
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [g_cand, w₁p, w₃p, ez, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hsum13, ← hΔ_sq]
      field_simp [hΔ_ne, hu₂_ne]; ring
  -- `a_r(σ) = 3 H³(σ) / H²(F_r)` for every `r : Fin 4`:
  have halt_rel : ∀ r : Fin 4,
      simplexAltitude σ r = 3 * simplexVolume σ / simplexVolume (oppositeFaceSimplex3 σ r) := by
    intro r
    have ha_pos := simplexAltitude_pos σ (by decide) r
    have hF_pos := simplexVolume_pos (oppositeFaceSimplex3 σ r)
    have hvol_pos := simplexVolume_pos σ
    suffices hsq : (simplexAltitude σ r) ^ 2 =
        (3 * simplexVolume σ / simplexVolume (oppositeFaceSimplex3 σ r)) ^ 2 by
      exact (sq_eq_sq₀ ha_pos.le (by positivity)).mp hsq
    rw [simplexAltitude_eq_inv_norm_baryGrad σ (by decide) r, inv_pow, hbaryGrad_eq r, hvol_σ]
    have h3v : 3 * ((1 / 3 : ℝ) * ‖u₂‖ * W₁₃) = ‖u₂‖ * W₁₃ := by ring
    rw [h3v]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> decide
    rcases hr_cases with rfl | rfl | rfl | rfl
    · rw [hgrad_sq_03.1, harea0, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ ‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2)]
      have hnum_pos : 0 < ‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2 := by positivity
      field_simp [hu₂_pos.ne', hW_pos.ne', hnum_pos.ne']; ring
    · rw [hgrad_sq_12.1, harea1, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ ‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2)]
      have hnum_pos : 0 < ‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2 := by positivity
      field_simp [hu₂_pos.ne', hW_pos.ne', hnum_pos.ne']; ring
    · rw [hgrad_sq_12.2, harea2, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ ‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2)]
      have hnum_pos : 0 < ‖u₂‖ ^ 2 * ‖u₁ + u₃‖ ^ 2 + W₁₃ ^ 2 := by positivity
      field_simp [hu₂_pos.ne', hW_pos.ne', hnum_pos.ne']; ring
    · rw [hgrad_sq_03.2, harea3, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ ‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2)]
      have hnum_pos : 0 < ‖u₂‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 + W₁₃ ^ 2 := by positivity
      field_simp [hu₂_pos.ne', hW_pos.ne', hnum_pos.ne']; ring
  -- 4. Exact altitude stiffness identity (`L2563–2565`):
  have hstiff_id : simplexVolume σ * (∑ r : Fin 4, (simplexAltitude σ r)⁻¹ ^ 2) =
      ‖u₂‖ * (‖u₁‖ ^ 2 + ‖u₃‖ ^ 2) / (3 * W₁₃) + W₁₃ / (3 * ‖u₂‖) := by
    have hinv_g : ∀ r : Fin 4, (simplexAltitude σ r)⁻¹ ^ 2 = ‖g_cand r‖ ^ 2 := fun r ↦ by
      rw [simplexAltitude_eq_inv_norm_baryGrad σ (by decide) r, inv_inv, hbaryGrad_eq r]
    simp_rw [hinv_g]
    rw [Fin.sum_univ_four, hgrad_sq_03.1, hgrad_sq_12.1, hgrad_sq_12.2, hgrad_sq_03.2, hvol_σ,
      hdiff_norm, hsum_norm]
    field_simp [hu₂_pos.ne', hW_pos.ne']
    ring
  -- 5. Trigonometric bounds & exact cancellation `≤ ptrigC1` (`L2568–2579`):
  have hsη : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith only [hη_le, Real.pi_pos])
  have hsψ : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hη_pos, hψ_lo])
      (by linarith only [hψ_hi, Real.pi_pos])
  -- `cos η ≥ cos(π/6) = √3 / 2`, so `cos²η ≥ 3 / 4`:
  have hcosη_ge : Real.sqrt 3 / 2 ≤ Real.cos η := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hη_pos.le
      (by linarith only [Real.pi_pos]) hη_le
  have hcosη_sq_ge : (3 / 4 : ℝ) ≤ Real.cos η ^ 2 := by
    have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h3]
    exact sq_le_sq' (by linarith only [hcosη_ge, Real.sqrt_nonneg 3]) hcosη_ge
  -- `sin 2η ≤ sin ψ` since `2η ≤ ψ ≤ π / 2`:
  have hsin2η_le_ψ : Real.sin (2 * η) ≤ Real.sin ψ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hη_pos, Real.pi_pos]) hψ_hi hψ_lo
  -- `3 * sin²η ≤ sin²ψ` since `(2 cos η * sin η)² = sin²(2η) ≤ sin²ψ` and `4 cos²η ≥ 3`:
  have h3_sη_sq : 3 * Real.sin η ^ 2 ≤ Real.sin ψ ^ 2 := by
    have h1 : 3 * Real.sin η ^ 2 ≤ 4 * Real.cos η ^ 2 * Real.sin η ^ 2 := by
      nlinarith only [hcosη_sq_ge, sq_nonneg (Real.sin η)]
    have h2 : 4 * Real.cos η ^ 2 * Real.sin η ^ 2 = Real.sin (2 * η) ^ 2 := by
      rw [Real.sin_two_mul]; ring
    have h3 : Real.sin (2 * η) ^ 2 ≤ Real.sin ψ ^ 2 :=
      sq_le_sq' (by
        have h2η_nn : 0 ≤ Real.sin (2 * η) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [hη_pos]) (by linarith only [hη_le, Real.pi_pos])
        linarith only [h2η_nn, hsψ]) hsin2η_le_ψ
    linarith only [h1, h2, h3]
  have hdiff_s_lo : (2 / 3 : ℝ) * Real.sin ψ ^ 2 ≤ Real.sin ψ ^ 2 - Real.sin η ^ 2 := by
    linarith only [h3_sη_sq]
  have hu₂_lo : 2 * Real.sin η * Real.sin ψ ≤ ‖u₂‖ := by
    dsimp [u₂]; rw [hu₂_eq]
    have hnn : (0 : ℝ) ≤ 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith only [hnn])
    exact le_mul_of_one_le_right (by positivity) h1
  have hu₂_hi : ‖u₂‖ ≤ 2 * Real.sqrt 17 * Real.sin η * Real.sin ψ := by
    rw [hu₂_eq]
    have hc1 : Real.cos η ^ 2 ≤ 1 := Real.cos_sq_le_one η
    have hc2 : Real.cos ψ ^ 2 ≤ 1 := Real.cos_sq_le_one ψ
    have h17 : Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ψ ^ 2) ≤ Real.sqrt 17 :=
      Real.sqrt_le_sqrt (by nlinarith only [hc1, hc2, sq_nonneg (Real.cos η)])
    have hrw : 2 * Real.sqrt 17 * Real.sin η * Real.sin ψ =
        (2 * Real.sin η * Real.sin ψ) * Real.sqrt 17 := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left h17 (by positivity)
  have hW_lo : (16 / 3 : ℝ) * Real.sin η * Real.sin ψ ^ 3 ≤ W₁₃ := by
    dsimp [W₁₃]; rw [hW_eq]
    have hm : 8 * Real.sin η * Real.sin ψ * ((2 / 3 : ℝ) * Real.sin ψ ^ 2) ≤
        8 * Real.sin η * Real.sin ψ * (Real.sin ψ ^ 2 - Real.sin η ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_s_lo (by positivity)
    linarith only [hm, show 8 * Real.sin η * Real.sin ψ * ((2 / 3 : ℝ) * Real.sin ψ ^ 2) =
      (16 / 3 : ℝ) * Real.sin η * Real.sin ψ ^ 3 by ring]
  have hW_hi : W₁₃ ≤ 8 * Real.sin η * Real.sin ψ ^ 3 := by
    dsimp [W₁₃]; rw [hW_eq]
    have hm : Real.sin ψ ^ 2 - Real.sin η ^ 2 ≤ Real.sin ψ ^ 2 := by
      linarith only [sq_nonneg (Real.sin η)]
    have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * Real.sin η * Real.sin ψ)
    linarith only [hm2, show 8 * Real.sin η * Real.sin ψ * Real.sin ψ ^ 2 =
      8 * Real.sin η * Real.sin ψ ^ 3 by ring]
  have hu₁_sq_hi : ‖u₁‖ ^ 2 ≤ (20 / 3 : ℝ) * Real.sin ψ ^ 2 := by
    have h1 : ‖u₁‖ ^ 2 =
        4 * Real.sin η ^ 2 * (Real.cos ψ ^ 2 + 4 * Real.cos (2 * ψ) ^ 2 * Real.cos η ^ 2) := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [u₁]; rw [hu₁_c, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [Real.sin_two_mul]; ring
    have hle5 : Real.cos ψ ^ 2 + 4 * Real.cos (2 * ψ) ^ 2 * Real.cos η ^ 2 ≤ 5 := by
      have hc_ψ := Real.cos_sq_le_one ψ
      have hc_2ψ := Real.cos_sq_le_one (2 * ψ)
      have hc_η := Real.cos_sq_le_one η
      nlinarith only [hc_ψ, hc_2ψ, hc_η, sq_nonneg (Real.cos (2 * ψ))]
    have hle20 : ‖u₁‖ ^ 2 ≤ 20 * Real.sin η ^ 2 := by
      rw [h1]
      have hm := mul_le_mul_of_nonneg_left hle5 (by positivity : 0 ≤ 4 * Real.sin η ^ 2)
      linarith only [hm]
    linarith only [hle20, h3_sη_sq]
  have hu₃_sq_hi : ‖u₃‖ ^ 2 ≤ 20 * Real.sin ψ ^ 2 := by
    have h1 : ‖u₃‖ ^ 2 =
        4 * Real.sin ψ ^ 2 * (Real.cos η ^ 2 + 4 * Real.cos ψ ^ 2 * Real.cos (2 * η) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [u₃]; rw [hu₃_c, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [Real.sin_two_mul]; ring
    have hle5 : Real.cos η ^ 2 + 4 * Real.cos ψ ^ 2 * Real.cos (2 * η) ^ 2 ≤ 5 := by
      have hc_η := Real.cos_sq_le_one η
      have hc_ψ := Real.cos_sq_le_one ψ
      have hc_2η := Real.cos_sq_le_one (2 * η)
      nlinarith only [hc_η, hc_ψ, hc_2η, sq_nonneg (Real.cos ψ)]
    rw [h1]
    have hm := mul_le_mul_of_nonneg_left hle5 (by positivity : 0 ≤ 4 * Real.sin ψ ^ 2)
    linarith only [hm]
  have hs₁₃_hi : ‖u₁‖ ^ 2 + ‖u₃‖ ^ 2 ≤ (80 / 3 : ℝ) * Real.sin ψ ^ 2 := by
    linarith only [hu₁_sq_hi, hu₃_sq_hi]
  have hstiff_ub : simplexVolume σ * (∑ r : Fin 4, (simplexAltitude σ r)⁻¹ ^ 2) ≤ ptrigC1 := by
    rw [hstiff_id]
    exact v3_ptrig_cancel_bound hsη hsψ hu₂_lo hu₂_hi hW_lo hW_hi hs₁₃_hi
      (Real.sin_le_one ψ) (by positivity)
  exact ⟨horth, hu₂_eq, hW_eq, hvol_σ, harea0, harea3, harea1, harea2, halt_rel, hstiff_id,
    hstiff_ub, v3_ptrig_c1_lt⟩

/-! ### 6. Facet-to-Model Isometric Matching, Total Boundary $3$-Volume, & $O(q^2)$ Conditioning -/

/-- Every facet `F` of `trigonometric4Polytope q hq` admits a separation index `m ∈ {2, ..., q}`
and a midpoint angle `θ₀ : ℝ` such that its four vertices are a permutation of
`trigRotLinear θ₀ ∘ ptrigCanonicalVert (π / (2q)) (m * π / (2q))`. -/
theorem ptrig_facet_canonical_param {q : ℕ} (hq : 3 ≤ q)
    (F : (trigonometric4Polytope q hq).Facet) :
    let η : ℝ := Real.pi / (2 * (q : ℝ))
    ∃ (m : ℕ) (θ₀ : ℝ) (eF : Fin 4 ≃ ↥F.vertices),
      2 ≤ m ∧ m ≤ q ∧
      ∀ i : Fin 4, ((eF i).1 : Euc 4) =
        trigRotLinear θ₀ (ptrigCanonicalVert η ((m : ℝ) * η) i) := by
  intro η
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let e_trig := ptrigVertexEquiv q hq
  let S_idx : Finset (Fin (2 * q)) := F.vertices.map e_trig.symm.toEmbedding
  have hS_map : F.vertices = S_idx.map e_trig.toEmbedding := by ext v; simp [S_idx]
  obtain ⟨a, b, hdisj, hS_eq⟩ := (ptrig_facet_vertices_iff hq S_idx).mp ⟨F, hS_map⟩
  -- Helper building `(m, θ₀, eF)` from two integers `A, B : ℤ` representing the two pairs
  -- `{A, A+1}` and `{B, B+1}` with `2 ≤ B - A ≤ q` (`m := (B - A).toNat`, `θ₀ := (A + B + 1) * η`):
  have hmk_from_int : ∀ (A B : ℤ) (idx : Fin 4 → Fin (2 * q)),
      2 ≤ B - A → B - A ≤ q →
      Function.Injective idx →
      (∀ i : Fin 4, idx i ∈ S_idx) →
      trigCurve (Real.pi * (A : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 0)) →
      trigCurve (Real.pi * (B : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 1)) →
      trigCurve (Real.pi * ((A + 1 : ℤ) : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 2)) →
      trigCurve (Real.pi * ((B + 1 : ℤ) : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 3)) →
      ∃ (m : ℕ) (θ₀ : ℝ) (eF : Fin 4 ≃ ↥F.vertices),
        2 ≤ m ∧ m ≤ q ∧
        ∀ i : Fin 4, ((eF i).1 : Euc 4) =
          trigRotLinear θ₀ (ptrigCanonicalVert η ((m : ℝ) * η) i) := by
    intro A B idx hBA_lo hBA_hi hidx_inj hidx_mem h0 h1 h2 h3
    let m : ℕ := (B - A).toNat
    have hm_int : (m : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
    have hm_lo : 2 ≤ m := by omega
    have hm_hi : m ≤ q := by omega
    let θ₀ : ℝ := ((A : ℝ) + (B : ℝ) + 1) * η
    have hm_real : (m : ℝ) = (B : ℝ) - (A : ℝ) := by exact_mod_cast hm_int
    -- Build `eF : Fin 4 ≃ ↥F.vertices` from `idx`:
    let toF : Fin 4 → ↥F.vertices := fun i ↦
      ⟨e_trig (idx i), hS_map ▸ Finset.mem_map.mpr ⟨idx i, hidx_mem i, rfl⟩⟩
    have htoF_inj : Function.Injective toF := fun i j h ↦
      hidx_inj (e_trig.injective (congrArg Subtype.val h))
    have hcard_F : Fintype.card (Fin 4) = Fintype.card ↥F.vertices := by
      rw [Fintype.card_fin, Fintype.card_coe, (trigonometric4Polytope_isSimplicial q hq F).1]
    let eF : Fin 4 ≃ ↥F.vertices := Equiv.ofBijective toF
      ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_F⟩)
    refine ⟨m, θ₀, eF, hm_lo, hm_hi, fun i ↦ ?_⟩
    have heF_coe : ((eF i).1 : Euc 4) = trigCurve (ptrigAngle q (idx i)) := rfl
    rw [heF_coe]
    fin_cases i
    · change trigCurve (ptrigAngle q (idx 0)) =
        trigRotLinear θ₀ (trigCurve (-((m : ℝ) * η) - η))
      rw [← h0, trigRotLinear_trigCurve]
      congr 1; dsimp [θ₀, η]; rw [hm_real]; field_simp [hq_pos.ne']; ring
    · change trigCurve (ptrigAngle q (idx 1)) =
        trigRotLinear θ₀ (trigCurve ((m : ℝ) * η - η))
      rw [← h1, trigRotLinear_trigCurve]
      congr 1; dsimp [θ₀, η]; rw [hm_real]; field_simp [hq_pos.ne']; ring
    · change trigCurve (ptrigAngle q (idx 2)) =
        trigRotLinear θ₀ (trigCurve (-((m : ℝ) * η) + η))
      rw [← h2, trigRotLinear_trigCurve]
      congr 1; dsimp [θ₀, η]; rw [hm_real]; push_cast; field_simp [hq_pos.ne']; ring
    · change trigCurve (ptrigAngle q (idx 3)) =
        trigRotLinear θ₀ (trigCurve ((m : ℝ) * η + η))
      rw [← h3, trigRotLinear_trigCurve]
      congr 1; dsimp [θ₀, η]; rw [hm_real]; push_cast; field_simp [hq_pos.ne']; ring
  -- Show `trigCurve (π * ((j.val + 2 * q * s : ℤ) : ℝ) / q) = trigCurve (ptrigAngle q j)`:
  have hshift_2q : ∀ (j : Fin (2 * q)) (s : ℤ),
      trigCurve (Real.pi * (((j.val : ℤ) + 2 * (q : ℤ) * s : ℤ) : ℝ) / (q : ℝ)) =
        trigCurve (ptrigAngle q j) := by
    intro j s
    have hang : Real.pi * (((j.val : ℤ) + 2 * (q : ℤ) * s : ℤ) : ℝ) / (q : ℝ) =
        ptrigAngle q j + (s : ℝ) * (2 * Real.pi) := by
      unfold ptrigAngle; push_cast; field_simp [hq_pos.ne']
    rw [hang, trigCurve_add_int_two_pi]
  -- Reduce `(a, b)` to integer representatives `(A, B)` with `2 ≤ B - A ≤ q`:
  let a' := cycSucc2q q (by omega) a
  let b' := cycSucc2q q (by omega) b
  have ha_mem : a ∈ S_idx := hS_eq ▸ Finset.mem_union_left _ (Finset.mem_insert_self a _)
  have ha'_mem : a' ∈ S_idx := hS_eq ▸ Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self a'))
  have hb_mem : b ∈ S_idx := hS_eq ▸ Finset.mem_union_right _ (Finset.mem_insert_self b _)
  have hb'_mem : b' ∈ S_idx := hS_eq ▸ Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
  have ha_ne_a' : a ≠ a' := by
    intro h
    have hc := card_cycPair2q (q := q) (by omega) a
    dsimp [a'] at h
    rw [cycPair2q, ← h] at hc
    simp at hc
  have hb_ne_b' : b ≠ b' := by
    intro h
    have hc := card_cycPair2q (q := q) (by omega) b
    dsimp [b'] at h
    rw [cycPair2q, ← h] at hc
    simp at hc
  have h4_distinct : ∀ x : Fin (2 * q), x ∈ cycPair2q q (by omega) a →
      ∀ y : Fin (2 * q), y ∈ cycPair2q q (by omega) b → x ≠ y :=
    fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
  have hidx_inj_ab : Function.Injective ![a, b, a', b'] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (h4_distinct a (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _))
    · exact absurd hij ha_ne_a'
    · exact absurd hij (h4_distinct a (Finset.mem_insert_self _ _) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact absurd hij.symm
        (h4_distinct a (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _))
    · rfl
    · exact absurd hij.symm (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b (Finset.mem_insert_self _ _))
    · exact absurd hij hb_ne_b'
    · exact absurd hij.symm ha_ne_a'
    · exact absurd hij (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b (Finset.mem_insert_self _ _))
    · rfl
    · exact absurd hij (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact absurd hij.symm (h4_distinct a (Finset.mem_insert_self _ _) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact absurd hij.symm hb_ne_b'
    · exact absurd hij.symm (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · rfl
  have hidx_inj_ba : Function.Injective ![b, a, b', a'] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm
        (h4_distinct a (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _))
    · exact absurd hij hb_ne_b'
    · exact absurd hij.symm (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b (Finset.mem_insert_self _ _))
    · exact absurd hij
        (h4_distinct a (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _))
    · rfl
    · exact absurd hij (h4_distinct a (Finset.mem_insert_self _ _) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact absurd hij ha_ne_a'
    · exact absurd hij.symm hb_ne_b'
    · exact absurd hij.symm (h4_distinct a (Finset.mem_insert_self _ _) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · rfl
    · exact absurd hij.symm (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact absurd hij (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b (Finset.mem_insert_self _ _))
    · exact absurd hij.symm ha_ne_a'
    · exact absurd hij (h4_distinct a'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · rfl
  -- Show `trigCurve (π * ((x.val + 1 + 2 * q * s : ℤ) : ℝ) / q)` matches `cycSucc2q x`:
  have hsucc_curve : ∀ (x : Fin (2 * q)) (s : ℤ),
      trigCurve (Real.pi * (((x.val : ℤ) + 2 * (q : ℤ) * s + 1 : ℤ) : ℝ) / (q : ℝ)) =
        trigCurve (ptrigAngle q (cycSucc2q q (by omega) x)) := by
    intro x s
    by_cases hx_last : x.val + 1 = 2 * q
    · have hs_zero : cycSucc2q q (by omega) x = ⟨0, by omega⟩ := by
        ext; dsimp [cycSucc2q]; rw [hx_last, Nat.mod_self]
      rw [hs_zero]
      have heq_z : ((x.val : ℤ) + 2 * (q : ℤ) * s + 1 : ℤ) =
          ((0 : ℕ) : ℤ) + 2 * (q : ℤ) * (s + 1) := by
        have hx_z : (x.val : ℤ) + 1 = 2 * (q : ℤ) := by exact_mod_cast hx_last
        push_cast; linear_combination hx_z
      rw [heq_z]
      exact hshift_2q ⟨0, by omega⟩ (s + 1)
    · have hs_val : (cycSucc2q q (by omega) x).val = x.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have heq_z : ((x.val : ℤ) + 2 * (q : ℤ) * s + 1 : ℤ) =
          ((cycSucc2q q (by omega) x).val : ℤ) + 2 * (q : ℤ) * s := by omega
      rw [heq_z]
      exact hshift_2q (cycSucc2q q (by omega) x) s
  -- Cyclic separation between `a.val` and `b.val`:
  have hmod_ne : (b.val : ℤ) - (a.val : ℤ) ≠ 0 ∧
      (b.val : ℤ) - (a.val : ℤ) ≠ 1 ∧
      (b.val : ℤ) - (a.val : ℤ) ≠ -1 ∧
      (b.val : ℤ) - (a.val : ℤ) ≠ 2 * (q : ℤ) - 1 ∧
      (b.val : ℤ) - (a.val : ℤ) ≠ -(2 * (q : ℤ) - 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact h4_distinct a (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _)
        (Fin.ext (by omega))
    · intro h
      have hsa : a'.val = b.val := by
        dsimp [a', cycSucc2q]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact h4_distinct a' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        b (Finset.mem_insert_self _ _) (Fin.ext hsa)
    · intro h
      have hsb : b'.val = a.val := by
        dsimp [b', cycSucc2q]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact h4_distinct a (Finset.mem_insert_self _ _)
        b' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Fin.ext hsb.symm)
    · intro h
      have hsb : b'.val = a.val := by
        dsimp [b', cycSucc2q]
        have hb_last : b.val + 1 = 2 * q := by omega
        rw [hb_last, Nat.mod_self]; omega
      exact h4_distinct a (Finset.mem_insert_self _ _)
        b' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Fin.ext hsb.symm)
    · intro h
      have hsa : a'.val = b.val := by
        dsimp [a', cycSucc2q]
        have ha_last : a.val + 1 = 2 * q := by omega
        rw [ha_last, Nat.mod_self]; omega
      exact h4_distinct a' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        b (Finset.mem_insert_self _ _) (Fin.ext hsa)
  obtain ⟨hd0, hd1, hdm1, hd_wrap, hdm_wrap⟩ := hmod_ne
  by_cases hab : a.val < b.val
  · by_cases hle_q : b.val - a.val ≤ q
    · -- `2 ≤ b - a ≤ q`: `(A, B) = (a, b)`:
      exact hmk_from_int (a.val : ℤ) (b.val : ℤ) ![a, b, a', b']
        (by omega) (by omega) hidx_inj_ab
        (fun i ↦ by fin_cases i <;> assumption)
        (by simpa using hshift_2q a 0) (by simpa using hshift_2q b 0)
        (by simpa using hsucc_curve a 0) (by simpa using hsucc_curve b 0)
    · -- `q + 1 ≤ b - a ≤ 2q - 2`: `(A, B) = (b, a + 2q)`:
      exact hmk_from_int (b.val : ℤ) ((a.val : ℤ) + 2 * (q : ℤ)) ![b, a, b', a']
        (by omega) (by omega) hidx_inj_ba
        (fun i ↦ by fin_cases i <;> assumption)
        (by simpa using hshift_2q b 0) (by simpa using hshift_2q a 1)
        (by simpa using hsucc_curve b 0) (by simpa using hsucc_curve a 1)
  · have hba : b.val < a.val := by omega
    by_cases hle_q : a.val - b.val ≤ q
    · -- `2 ≤ a - b ≤ q`: `(A, B) = (b, a)`:
      exact hmk_from_int (b.val : ℤ) (a.val : ℤ) ![b, a, b', a']
        (by omega) (by omega) hidx_inj_ba
        (fun i ↦ by fin_cases i <;> assumption)
        (by simpa using hshift_2q b 0) (by simpa using hshift_2q a 0)
        (by simpa using hsucc_curve b 0) (by simpa using hsucc_curve a 0)
    · -- `q + 1 ≤ a - b ≤ 2q - 2`: `(A, B) = (a, b + 2q)`:
      exact hmk_from_int (a.val : ℤ) ((b.val : ℤ) + 2 * (q : ℤ)) ![a, b, a', b']
        (by omega) (by omega) hidx_inj_ab
        (fun i ↦ by fin_cases i <;> assumption)
        (by simpa using hshift_2q a 0) (by simpa using hshift_2q b 1)
        (by simpa using hsucc_curve a 0) (by simpa using hsucc_curve b 1)

/-- For every pulling cell `c` of `trigonometric4Polytope q hq`, there exists an integer
`m ∈ {2, ..., q}` (`η = π / (2q)`, `ψ = m η`) such that `T.simplex c` has the exact same `3`-volume
and inverse-squared altitude sum as `ptrigModelSimplex` at `(η, ψ)`. -/
def ptrigEta (q : ℕ) : ℝ := Real.pi / (2 * (q : ℝ))

-- tier: T0
theorem ptrigEta_pos {q : ℕ} (hq : 3 ≤ q) : 0 < ptrigEta q := by
  unfold ptrigEta
  have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  positivity

-- tier: T0
theorem ptrigEta_le {q : ℕ} (hq : 3 ≤ q) : ptrigEta q ≤ Real.pi / 6 := by
  unfold ptrigEta
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
  have : (3 : ℝ) ≤ q := Nat.cast_le.mpr hq
  linarith

theorem ptrigPsi_lo {q m : ℕ} (hq : 3 ≤ q) (hm_lo : 2 ≤ m) :
    2 * ptrigEta q ≤ (m : ℝ) * ptrigEta q :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hm_lo) (ptrigEta_pos hq).le

-- tier: T0
theorem ptrigPsi_hi {q m : ℕ} (hq : 3 ≤ q) (hm_hi : m ≤ q) :
    (m : ℝ) * ptrigEta q ≤ Real.pi / 2 := by
  unfold ptrigEta
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hm_r : (m : ℝ) ≤ q := Nat.cast_le.mpr hm_hi
  calc (m : ℝ) * (Real.pi / (2 * (q : ℝ)))
      ≤ (q : ℝ) * (Real.pi / (2 * (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_r (by positivity)
    _ = Real.pi / 2 := by field_simp [hq_pos.ne']

theorem ptrig_cell_matches_model {q : ℕ} (hq : 3 ≤ q)
    (T : PullingTriangulation (trigonometric4Polytope q hq)) (c : T.Cell) :
    ∃ (m : ℕ) (hm_lo : 2 ≤ m) (hm_hi : m ≤ q),
      let σ_mod := ptrigModelSimplex (ptrigEta_pos hq) (ptrigEta_le hq)
        (ptrigPsi_lo hq hm_lo) (ptrigPsi_hi hq hm_hi)
      simplexVolume (T.simplex c) = simplexVolume σ_mod ∧
      (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) =
        ∑ r : Fin 4, (simplexAltitude σ_mod r)⁻¹ ^ 2 := by
  let P := trigonometric4Polytope q hq
  let η : ℝ := ptrigEta q
  have hSimp := trigonometric4Polytope_isSimplicial q hq
  obtain ⟨m, θ₀, eF, hm_lo, hm_hi, heF⟩ := ptrig_facet_canonical_param hq (T.cellFacet c)
  let σ_mod := ptrigModelSimplex (ptrigEta_pos hq) (ptrigEta_le hq)
    (ptrigPsi_lo hq hm_lo) (ptrigPsi_hi hq hm_hi)
  refine ⟨m, hm_lo, hm_hi, ?_⟩
  -- Permutation `π_c : Fin 4 ≃ Fin 4` matching `T.cellVertex c` with `eF`:
  let toF_c : Fin 4 → ↥(T.cellFacet c).vertices := fun i ↦
    ⟨T.cellVertex c i, T.cellVertex_mem_facet c i⟩
  have htoF_inj : Function.Injective toF_c := fun i j h ↦
    T.cellVertex_injective c (congrArg Subtype.val h)
  let e_c : Fin 4 ≃ ↥(T.cellFacet c).vertices := Equiv.ofBijective toF_c
    ((Fintype.bijective_iff_injective_and_card toF_c).mpr
      ⟨htoF_inj, by rw [Fintype.card_fin, Fintype.card_coe, (hSimp _).1]⟩)
  let perm : Fin 4 ≃ Fin 4 := e_c.trans eF.symm
  have hperm_vert : ∀ i : Fin 4,
      ((T.cellVertex c i).1 : Euc 4) =
        trigRotLinear θ₀ (ptrigCanonicalVert η ((m : ℝ) * η) (perm i)) := fun i ↦ by
    have h1 : eF (perm i) = e_c i := eF.apply_symm_apply (e_c i)
    have h2 : ((e_c i).1 : P.Vertex).1 = ((eF (perm i)).1 : P.Vertex).1 :=
      congrArg (fun z : ↥(T.cellFacet c).vertices ↦ z.1.1) h1.symm
    exact h2.trans (heF (perm i))
  -- Reindex `σ_mod` along `perm`:
  let σ_re : EuclideanSimplex 4 :=
    { one_le_dim := by decide
      vertex := σ_mod.vertex ∘ perm
      affineIndependent := σ_mod.affineIndependent.comp_embedding perm.toEmbedding }
  have hdist_re : ∀ i j : Fin 4,
      ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ =
        ‖σ_re.vertex i - σ_re.vertex j‖ := by
    intro i j
    rw [pullingCell_vertex_dist_eq P T c i j, hperm_vert i, hperm_vert j,
      ← map_sub (trigRotLinear θ₀), (trigRotLinear θ₀).norm_map]
    exact (ptrigModelVert3_dist_eq η ((m : ℝ) * η) (perm i) (perm j)).symm
  have hcar_re : σ_re.carrier = σ_mod.carrier := by
    unfold EuclideanSimplex.carrier σ_re
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hvol_re : simplexVolume σ_re = simplexVolume σ_mod := by
    unfold simplexVolume; rw [hcar_re]
  -- Also `simplexAltitude σ_re i = simplexAltitude σ_mod (perm i)`:
  have halt_re : ∀ i : Fin 4, simplexAltitude σ_re i = simplexAltitude σ_mod (perm i) := by
    intro i
    unfold simplexAltitude oppositeFaceAff
    have himg : (σ_re.vertex '' {j : Fin 4 | j ≠ i}) =
        (σ_mod.vertex '' {k : Fin 4 | k ≠ perm i}) := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨perm j, perm.injective.ne hj, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨perm.symm k, fun h ↦ hk ((perm.apply_symm_apply k).symm.trans (congrArg perm h)),
          by simp [σ_re]⟩
    change Metric.infDist (σ_mod.vertex (perm i))
        (affineSpan ℝ (σ_re.vertex '' {j : Fin 4 | j ≠ i}) : Set (Euc 3)) = _
    rw [himg]
  refine ⟨(simplexVolume_eq_of_dist_eq (by decide) (T.simplex c) σ_re hdist_re).trans hvol_re, ?_⟩
  have heach : ∀ r : Fin 4,
      (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 = (simplexAltitude σ_mod (perm r))⁻¹ ^ 2 := fun r ↦ by
    rw [simplexAltitude_eq_of_dist_eq (by decide) (T.simplex c) σ_re hdist_re r, halt_re r]
  simp_rw [heach]
  exact perm.sum_comp (fun k : Fin 4 ↦ (simplexAltitude σ_mod k)⁻¹ ^ 2)

/-- **Exact Boundary $3$-Volume $\mathcal{H}^3(\partial P_{\mathrm{trig}}(6)) = 9$ (`q = 3`,
`L2583`, `benchmarks_v3.json`)**. -/
theorem trigonometric4Polytope_boundaryArea_q3 :
    (boundaryArea (trigonometric4Polytope 3 (by decide))).toReal = 9 := by
  let P := trigonometric4Polytope 3 (by decide)
  have hSimp := trigonometric4Polytope_isSimplicial 3 (by decide)
  let T := canonicalPullingTriangulation P (by decide)
  rw [T.boundaryArea_toReal_eq_sum_simplexVolume]
  have hvol_one : ∀ c : T.Cell, simplexVolume (T.simplex c) = 1 := by
    intro c
    obtain ⟨m, hm_lo, hm_hi, hvol_c, _⟩ := ptrig_cell_matches_model (q := 3) (by decide) T c
    rw [hvol_c]
    have hη_eq : ptrigEta 3 = Real.pi / 6 := by unfold ptrigEta; ring
    obtain ⟨_, hu₂_eq, hW_eq, hvol_mod, _⟩ :=
      lem_ptrig_exterior_altitude_identity (ptrigEta_pos (q := 3) (by decide))
        (ptrigEta_le (q := 3) (by decide)) (ptrigPsi_lo (q := 3) (by decide) hm_lo)
        (ptrigPsi_hi (q := 3) (by decide) hm_hi)
    change simplexVolume (ptrigModelSimplex (ptrigEta_pos (q := 3) (by decide))
      (ptrigEta_le (q := 3) (by decide)) (ptrigPsi_lo (q := 3) (by decide) hm_lo)
      (ptrigPsi_hi (q := 3) (by decide) hm_hi)) = 1
    rw [hvol_mod, hu₂_eq, hW_eq, hη_eq, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hm_cases : m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl
    · have hψ2 : ((2 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi / 3 := by push_cast; ring
      rw [hψ2, Real.sin_pi_div_three, Real.cos_pi_div_three]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hrad : 1 + 16 * (Real.sqrt 3 / 2) ^ 2 * (1 / 2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 := by
        rw [div_pow, hsq3]; norm_num
      rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), div_pow, hsq3]
      calc (1 / 3 : ℝ) * (2 * (1 / 2) * (Real.sqrt 3 / 2) * 2) *
            (8 * (1 / 2) * (Real.sqrt 3 / 2) * (3 / 2 ^ 2 - (1 / 2) ^ 2))
          = (1 / 3 : ℝ) * Real.sqrt 3 ^ 2 := by ring
        _ = 1 := by rw [hsq3]; norm_num
    · have hψ3 : ((3 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
      rw [hψ3, Real.sin_pi_div_two, Real.cos_pi_div_two]
      have hrad : 1 + 16 * (Real.sqrt 3 / 2) ^ 2 * 0 ^ 2 = (1 : ℝ) ^ 2 := by norm_num
      rw [hrad, Real.sqrt_sq zero_le_one]
      norm_num
  -- `Fintype.card T.Cell = P.facets.card = 3 * (6 - 3) = 9`:
  have hbij_facet : Function.Bijective (fun c : T.Cell ↦
      (⟨T.cellFacet c, Finset.mem_univ _⟩ : ↥P.facets)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨F, _⟩ ↦ ?_⟩
    · have hF : T.cellFacet c₁ = T.cellFacet c₂ := congrArg Subtype.val h
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
        (T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₁))
      have hm₁ : c₁ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : c₂ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.symm⟩
      rw [Finset.mem_singleton.mp hm₁, Finset.mem_singleton.mp hm₂]
    · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (T.simplicial_card_cell_per_facet hSimp F)
      have hm : c₀ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        hc₀ ▸ Finset.mem_singleton_self c₀
      exact ⟨c₀, Subtype.ext (Finset.mem_filter.mp hm).2⟩
  have hcard_cell : Fintype.card T.Cell = 9 := by
    rw [Fintype.card_congr (Equiv.ofBijective _ hbij_facet), Fintype.card_coe,
      trigonometric4Polytope_card_facets 3 (by decide)]
  simp_rw [hvol_one, Finset.sum_const, Finset.card_univ, hcard_cell]
  norm_num

/-- Helper: four pairwise-distinct `Fin n` elements form an injective `Fin 4 → Fin n` vector. -/
private theorem injective_vec4_of_val_ne {n : ℕ} {x₀ x₁ x₂ x₃ : Fin n}
    (h01 : x₀.val ≠ x₁.val) (h02 : x₀.val ≠ x₂.val) (h03 : x₀.val ≠ x₃.val)
    (h12 : x₁.val ≠ x₂.val) (h13 : x₁.val ≠ x₃.val) (h23 : x₂.val ≠ x₃.val) :
    Function.Injective ![x₀, x₁, x₂, x₃] := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hv h01
  · exact absurd hv h02
  · exact absurd hv h03
  · exact absurd hv.symm h01
  · rfl
  · exact absurd hv h12
  · exact absurd hv h13
  · exact absurd hv.symm h02
  · exact absurd hv.symm h12
  · rfl
  · exact absurd hv h23
  · exact absurd hv.symm h03
  · exact absurd hv.symm h13
  · exact absurd hv.symm h23
  · rfl

private def ptrigPairsAGood (q : ℕ) : Finset (Fin (2 * q) × Fin (2 * q)) :=
  let r_half : ℕ := (q + 1) / 2
  Finset.univ.filter fun p ↦
    r_half ≤ p.2.val - p.1.val ∧ p.2.val - p.1.val ≤ 2 * q - r_half ∧
      p.1.val < p.2.val ∧ p.2.val + 1 < 2 * q

private def ptrigIdxBGood (q : ℕ) : Finset (Fin (2 * q)) :=
  let r_half : ℕ := (q + 1) / 2
  Finset.univ.filter fun c ↦ r_half ≤ c.val + 1 ∧ c.val + 1 ≤ 2 * q - r_half

private def ptrigGoodSets {q : ℕ} (hq : 3 ≤ q) : Finset (Finset (Fin (2 * q))) :=
  let mkA : Fin (2 * q) × Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun p ↦ cycPair2q q (by omega) p.1 ∪ cycPair2q q (by omega) p.2
  let k_last : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  let mkB : Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun c ↦ cycPair2q q (by omega) k_last ∪ cycPair2q q (by omega) c
  (ptrigPairsAGood q).image mkA ∪ (ptrigIdxBGood q).image mkB

private theorem ptrigGoodSets_card_ge {q : ℕ} (hq : 3 ≤ q) (hq4 : 4 ≤ q) :
    q ^ 2 ≤ (ptrigGoodSets hq).card := by
  let r_half : ℕ := (q + 1) / 2
  have hr_lo : 2 ≤ r_half := by dsimp [r_half]; omega
  let mkA : Fin (2 * q) × Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun p ↦ cycPair2q q (by omega) p.1 ∪ cycPair2q q (by omega) p.2
  let k_last : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
  let k_zero : Fin (2 * q) := ⟨0, by omega⟩
  let mkB : Fin (2 * q) → Finset (Fin (2 * q)) :=
    fun c ↦ cycPair2q q (by omega) k_last ∪ cycPair2q q (by omega) c
  have hsucc_last : cycSucc2q q (by omega) k_last = k_zero := by
    ext; dsimp [cycSucc2q, k_last, k_zero]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hAg_inj : Set.InjOn mkA (ptrigPairsAGood q : Set (Fin (2 * q) × Fin (2 * q))) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    obtain ⟨hd₁_lo, _, hab₁, hb₁_lt⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    obtain ⟨hd₂_lo, _, hab₂, hb₂_lt⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    have hd₁_lo' : (q + 1) / 2 ≤ b₁.val - a₁.val := hd₁_lo
    have hab₁' : a₁.val < b₁.val := hab₁
    have hb₁_lt' : b₁.val + 1 < 2 * q := hb₁_lt
    have hd₂_lo' : (q + 1) / 2 ≤ b₂.val - a₂.val := hd₂_lo
    have hab₂' : a₂.val < b₂.val := hab₂
    have hb₂_lt' : b₂.val + 1 < 2 * q := hb₂_lt
    have hsep₁ : a₁.val + 2 ≤ b₁.val := by omega
    have hsep₂ : a₂.val + 2 ≤ b₂.val := by omega
    have hsa₁ : (cycSucc2q q (by omega) a₁).val = a₁.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsb₁ : (cycSucc2q q (by omega) b₁).val = b₁.val + 1 := Nat.mod_eq_of_lt hb₁_lt'
    have hsa₂ : (cycSucc2q q (by omega) a₂).val = a₂.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsb₂ : (cycSucc2q q (by omega) b₂).val = b₂.val + 1 := Nat.mod_eq_of_lt hb₂_lt'
    have hm₁ : ∀ k : Fin (2 * q), k ∈ mkA (a₁, b₁) ↔
        k.val = a₁.val ∨ k.val = a₁.val + 1 ∨ k.val = b₁.val ∨ k.val = b₁.val + 1 := by
      intro k; dsimp [mkA, cycPair2q]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        hsa₁, hsb₁]; tauto
    have hm₂ : ∀ k : Fin (2 * q), k ∈ mkA (a₂, b₂) ↔
        k.val = a₂.val ∨ k.val = a₂.val + 1 ∨ k.val = b₂.val ∨ k.val = b₂.val + 1 := by
      intro k; dsimp [mkA, cycPair2q]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        hsa₂, hsb₂]; tauto
    have ha₁_in := (hm₂ a₁).mp (heq ▸ (hm₁ a₁).mpr (Or.inl rfl))
    have ha₂_in := (hm₁ a₂).mp (heq.symm ▸ (hm₂ a₂).mpr (Or.inl rfl))
    have hb₁_in := (hm₂ b₁).mp (heq ▸ (hm₁ b₁).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hb₂_in := (hm₁ b₂).mp (heq.symm ▸ (hm₂ b₂).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have ha_eq : a₁.val = a₂.val := by omega
    have hb_eq : b₁.val = b₂.val := by omega
    exact Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq)
  have hBg_inj : Set.InjOn mkB (ptrigIdxBGood q : Set (Fin (2 * q))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨h1_lo, h1_hi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    obtain ⟨h2_lo, h2_hi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
    have h1_ge : 1 ≤ c₁.val := by omega
    have h2_ge : 1 ≤ c₂.val := by omega
    have h1_lt : c₁.val + 1 < 2 * q - 1 := by omega
    have h2_lt : c₂.val + 1 < 2 * q - 1 := by omega
    have hsc₁ : (cycSucc2q q (by omega) c₁).val = c₁.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsc₂ : (cycSucc2q q (by omega) c₂).val = c₂.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hm₁ : c₁ ∈ mkB c₂ := heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self c₁ _)
    have hm₂ : c₂ ∈ mkB c₁ := heq.symm ▸ Finset.mem_union_right _ (Finset.mem_insert_self c₂ _)
    dsimp [mkB, cycPair2q] at hm₁ hm₂
    rw [hsucc_last] at hm₁ hm₂
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      k_last, k_zero, hsc₁, hsc₂] at hm₁ hm₂
    exact Fin.ext (by omega)
  have hdisj_ABg : Disjoint ((ptrigPairsAGood q).image mkA) ((ptrigIdxBGood q).image mkB) := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨⟨a, b⟩, hpA, rfl⟩ := Finset.mem_image.mp hSA
    obtain ⟨c, hcB, heq⟩ := Finset.mem_image.mp hSB
    obtain ⟨hab_lo, _, hab_lt, hb_lt⟩ := (Finset.mem_filter.mp hpA).2
    obtain ⟨hc_lo, hc_hi⟩ := (Finset.mem_filter.mp hcB).2
    dsimp only at hab_lo hab_lt hb_lt hc_lo hc_hi
    have hsep_ab : a.val + 2 ≤ b.val := by omega
    have hc_ge1 : 1 ≤ c.val := by omega
    have hc_hi' : c.val + 2 ≤ 2 * q - 1 := by omega
    have hsa : (cycSucc2q q (by omega) a).val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hsb : (cycSucc2q q (by omega) b).val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
    have hsc : (cycSucc2q q (by omega) c).val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hz_in : k_zero ∈ mkA (a, b) := heq ▸ Finset.mem_union_left _
      (by rw [cycPair2q, hsucc_last]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hl_in : k_last ∈ mkA (a, b) := heq ▸ Finset.mem_union_left _
      (Finset.mem_insert_self k_last _)
    have hc_in : c ∈ mkA (a, b) := heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self c _)
    have hsc_in : cycSucc2q q (by omega) c ∈ mkA (a, b) := heq ▸ Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    dsimp [mkA, cycPair2q] at hz_in hl_in hc_in hsc_in
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      k_zero, k_last, hsa, hsb, hsc] at hz_in hl_in hc_in hsc_in
    -- Also `b - a ≤ 2q - r_half ≤ 2q - 2` prevents `(a, b) = (0, 2q - 2)`:
    have hab_hi : b.val - a.val ≤ 2 * q - 2 := by
      have h2 : b.val - a.val ≤ 2 * q - r_half := (Finset.mem_filter.mp hpA).2.2.1
      omega
    omega
  unfold ptrigGoodSets
  dsimp only
  rw [Finset.card_union_of_disjoint hdisj_ABg,
    Finset.card_image_of_injOn hAg_inj, Finset.card_image_of_injOn hBg_inj]
  let goodAD : Finset (Fin (2 * q) × Fin (2 * q)) :=
    Finset.univ.filter fun ad ↦
      r_half ≤ ad.2.val ∧ ad.2.val ≤ 2 * q - r_half ∧ ad.1.val + ad.2.val ≤ 2 * q - 1
  let goodAD_lo : Finset (Fin (2 * q) × Fin (2 * q)) :=
    goodAD.filter fun ad ↦ ad.1.val + ad.2.val < 2 * q - 1
  let goodAD_hi : Finset (Fin (2 * q) × Fin (2 * q)) :=
    goodAD.filter fun ad ↦ ¬(ad.1.val + ad.2.val < 2 * q - 1)
  have hsplit_AD : goodAD.card = goodAD_lo.card + goodAD_hi.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hlo_eq : (ptrigPairsAGood q).card = goodAD_lo.card := by
    refine Finset.card_bij
      (fun p hp ↦
        have h := (Finset.mem_filter.mp hp).2
        (p.1, ⟨p.2.val - p.1.val, by omega⟩))
      (fun p hp ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1, h2, by dsimp; omega⟩, by dsimp; omega⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2.2.2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.2.2.1
        have ha : p₁.1.val = p₂.1.val := congrArg (fun z ↦ z.1.val) heq
        have hd : p₁.2.val - p₁.1.val = p₂.2.val - p₂.1.val := congrArg (fun z ↦ z.2.val) heq
        exact Prod.ext (Fin.ext ha) (Fin.ext (by omega)))
      (fun ad had ↦ by
        obtain ⟨had_m, hlt⟩ := Finset.mem_filter.mp had
        obtain ⟨hd_lo, hd_hi, _⟩ := (Finset.mem_filter.mp had_m).2
        refine ⟨(ad.1, ⟨ad.1.val + ad.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
        ext
        · rfl
        · dsimp; omega)
  have hhi_eq : (ptrigIdxBGood q).card = goodAD_hi.card := by
    refine Finset.card_bij
      (fun c hc ↦
        have h := (Finset.mem_filter.mp hc).2
        (⟨2 * q - 1 - (c.val + 1), by omega⟩, ⟨c.val + 1, by omega⟩))
      (fun c hc ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1, h2, by dsimp; omega⟩, by dsimp; omega⟩)
      (fun c₁ _ c₂ _ heq ↦ by
        have hd : c₁.val + 1 = c₂.val + 1 := congrArg (fun z ↦ z.2.val) heq
        exact Fin.ext (by omega))
      (fun ad had ↦ by
        obtain ⟨had_m, hnlt⟩ := Finset.mem_filter.mp had
        obtain ⟨hd_lo, hd_hi, hle⟩ := (Finset.mem_filter.mp had_m).2
        have heq_sum : ad.1.val + ad.2.val = 2 * q - 1 := by omega
        refine ⟨⟨ad.2.val - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
        ext
        · dsimp; omega
        · dsimp; omega)
  rw [hlo_eq, hhi_eq, ← hsplit_AD]
  let dRange : Finset ℕ := Finset.Icc r_half (2 * q - r_half)
  have hcard_AD_sum : goodAD.card = ∑ d ∈ dRange, (2 * q - d) := by
    let sigSet := dRange.sigma (fun d ↦ Finset.Icc 0 (2 * q - 1 - d))
    have hbij_sig : goodAD.card = sigSet.card := by
      refine Finset.card_bij
        (fun ad _ ↦ ⟨ad.2.val, ad.1.val⟩)
        (fun ad had ↦ by
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp had).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp; omega⟩⟩)
        (fun ad₁ _ ad₂ _ heq ↦ by
          have hd : ad₁.2.val = ad₂.2.val := congrArg Sigma.fst heq
          have ha : ad₁.1.val = ad₂.1.val := eq_of_heq (Sigma.mk.inj heq).2
          exact Prod.ext (Fin.ext ha) (Fin.ext hd))
        (fun s hs ↦ by
          obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
          obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hs1
          obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp hs2
          exact ⟨(⟨s.2, by omega⟩, ⟨s.1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2, by dsimp; omega⟩, rfl⟩)
    rw [hbij_sig, Finset.card_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    rw [Nat.card_Icc]; omega
  rw [hcard_AD_sum]
  have hrev : ∑ d ∈ dRange, (2 * q - d) = ∑ d ∈ dRange, d := by
    refine Finset.sum_bij (fun d _ ↦ 2 * q - d)
      (fun d hd ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by
        have := (Finset.mem_Icc.mp hd₁).2
        have := (Finset.mem_Icc.mp hd₂).2
        omega)
      (fun d hd ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        exact ⟨2 * q - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have h2sum : 2 * ∑ d ∈ dRange, (2 * q - d) = dRange.card * (2 * q) := by
    calc 2 * ∑ d ∈ dRange, (2 * q - d)
        = (∑ d ∈ dRange, (2 * q - d)) + (∑ d ∈ dRange, d) := by rw [← hrev]; ring
      _ = ∑ d ∈ dRange, ((2 * q - d) + d) := Finset.sum_add_distrib.symm
      _ = ∑ _ ∈ dRange, (2 * q) := Finset.sum_congr rfl fun d hd ↦ by
            have := (Finset.mem_Icc.mp hd).2; omega
      _ = dRange.card * (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
  have hd_card : q ≤ dRange.card := by
    dsimp [dRange, r_half]; rw [Nat.card_Icc]; omega
  have hge_2q2 : 2 * q ^ 2 ≤ 2 * ∑ d ∈ dRange, (2 * q - d) := by
    rw [h2sum]
    calc 2 * q ^ 2 = q * (2 * q) := by ring
      _ ≤ dRange.card * (2 * q) := Nat.mul_le_mul_right (2 * q) hd_card
  omega

private theorem ptrigModelSimplex_vol_ge_of_r_half {q m : ℕ} (hq : 3 ≤ q) (hq4 : 4 ≤ q)
    (hm_lo : (q + 1) / 2 ≤ m) (hm_hi : m ≤ q) :
    8 / (9 * (q : ℝ) ^ 2) ≤
      simplexVolume (ptrigModelSimplex (ptrigEta_pos hq) (ptrigEta_le hq)
        (ptrigPsi_lo hq (by omega : 2 ≤ m)) (ptrigPsi_hi hq hm_hi)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let η : ℝ := ptrigEta q
  have hη_pos : 0 < η := ptrigEta_pos hq
  have hη_le : η ≤ Real.pi / 6 := ptrigEta_le hq
  have hψ_lo : 2 * η ≤ (m : ℝ) * η := ptrigPsi_lo hq (by omega)
  have hψ_hi : (m : ℝ) * η ≤ Real.pi / 2 := ptrigPsi_hi hq hm_hi
  obtain ⟨_, hu₂_eq, hW_eq, hvol_mod, _⟩ :=
    lem_ptrig_exterior_altitude_identity hη_pos hη_le hψ_lo hψ_hi
  rw [hvol_mod]
  have hψ_ge_pi4 : Real.pi / 4 ≤ (m : ℝ) * η := by
    dsimp [η, ptrigEta]
    have h2m : (q : ℝ) ≤ 2 * (m : ℝ) := by
      have : q ≤ 2 * m := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc Real.pi = (q : ℝ) * (Real.pi / (q : ℝ)) := by field_simp [hq_pos.ne']
      _ ≤ (2 * (m : ℝ)) * (Real.pi / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right h2m (by positivity)
      _ = (m : ℝ) * (Real.pi / (2 * (q : ℝ))) * 4 := by ring
  have hsψ_ge : Real.sqrt 2 / 2 ≤ Real.sin ((m : ℝ) * η) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos]) hψ_hi hψ_ge_pi4
  have hsψ_pos : 0 < Real.sin ((m : ℝ) * η) :=
    lt_of_lt_of_le (by positivity) hsψ_ge
  have hsψ_sq_ge : (1 / 2 : ℝ) ≤ Real.sin ((m : ℝ) * η) ^ 2 := by
    have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
    rw [← h1]
    exact sq_le_sq' (by linarith only [hsψ_ge, Real.sqrt_nonneg 2]) hsψ_ge
  have hη_le_pi8 : η ≤ Real.pi / 8 := by
    dsimp [η, ptrigEta]
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ q := Nat.cast_le.mpr hq4
    linarith
  have hη_lt_04 : η < 0.4 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    linarith only [hη_le_pi8, hpi_lt]
  have hsη_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith only [hη_lt_04, Real.pi_gt_three])
  have hsη_lt_04 : Real.sin η < 0.4 := (Real.sin_le hη_pos.le).trans_lt hη_lt_04
  have hsη_sq_lt : Real.sin η ^ 2 < 0.16 := by nlinarith only [hsη_pos, hsη_lt_04]
  have hdiff_ge : (1 / 3 : ℝ) ≤ Real.sin ((m : ℝ) * η) ^ 2 - Real.sin η ^ 2 := by
    linarith only [hsψ_sq_ge, hsη_sq_lt]
  have hsη_ge_inv_q : 1 / (q : ℝ) ≤ Real.sin η := by
    have hcube : η - η ^ 3 / 6 < Real.sin η := Real.sin_gt_sub_cube hη_pos
    have hη_sq_le : η ^ 2 ≤ 0.16 := by nlinarith only [hη_pos, hη_lt_04]
    have hη_gt : (1.5 : ℝ) / (q : ℝ) < η := by
      dsimp [η, ptrigEta]
      rw [show (1.5 : ℝ) / (q : ℝ) = 3 / (2 * (q : ℝ)) by ring]
      exact div_lt_div_of_pos_right Real.pi_gt_three (by positivity)
    have hsub_ge : (1.3 : ℝ) * (1 / (q : ℝ)) ≤ η - η ^ 3 / 6 := by
      have h1 : η * (1 - 0.16 / 6) ≤ η - η ^ 3 / 6 := by
        have : η * (η ^ 2) ≤ η * 0.16 := mul_le_mul_of_nonneg_left hη_sq_le hη_pos.le
        linarith only [this, show η ^ 3 = η * η ^ 2 by ring]
      have h2 : ((1.5 : ℝ) / (q : ℝ)) * (1 - 0.16 / 6) ≤ η * (1 - 0.16 / 6) :=
        mul_le_mul_of_nonneg_right hη_gt.le (by norm_num)
      have h3 : (1.3 : ℝ) * (1 / (q : ℝ)) ≤ ((1.5 : ℝ) / (q : ℝ)) * (1 - 0.16 / 6) := by
        have hinv_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
        linarith only [mul_le_mul_of_nonneg_right
          (by norm_num : (1.3 : ℝ) ≤ 1.5 * (1 - 0.16 / 6)) hinv_nn,
          show ((1.5 : ℝ) / (q : ℝ)) * (1 - 0.16 / 6) =
            (1.5 * (1 - 0.16 / 6)) * (1 / (q : ℝ)) by ring]
      linarith only [h1, h2, h3]
    have h1_le_13 : 1 / (q : ℝ) ≤ (1.3 : ℝ) * (1 / (q : ℝ)) := by
      have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      linarith only [this]
    linarith only [h1_le_13, hsub_ge, hcube]
  have hsη_sq_ge : 1 / (q : ℝ) ^ 2 ≤ Real.sin η ^ 2 := by
    have hinv_eq : (1 / (q : ℝ)) ^ 2 = 1 / (q : ℝ) ^ 2 := by rw [div_pow, one_pow]
    rw [← hinv_eq]
    exact sq_le_sq' (by linarith only [hsη_ge_inv_q, show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity])
      hsη_ge_inv_q
  have hu₂_lo : 2 * Real.sin η * Real.sin ((m : ℝ) * η) ≤ ‖ptrigU2 η ((m : ℝ) * η)‖ := by
    rw [hu₂_eq]
    have hnn : (0 : ℝ) ≤ 16 * Real.cos η ^ 2 * Real.cos ((m : ℝ) * η) ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 16 * Real.cos η ^ 2 * Real.cos ((m : ℝ) * η) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith only [hnn])
    exact le_mul_of_one_le_right (by positivity) h1
  have hW_lo : (8 / 3 : ℝ) * Real.sin η * Real.sin ((m : ℝ) * η) ≤
      ptrigWedgeNorm13 η ((m : ℝ) * η) := by
    rw [hW_eq]
    have hm := mul_le_mul_of_nonneg_left hdiff_ge
      (by positivity : 0 ≤ 8 * Real.sin η * Real.sin ((m : ℝ) * η))
    linarith only [hm]
  have hprod_lo : (16 / 9 : ℝ) * Real.sin η ^ 2 * Real.sin ((m : ℝ) * η) ^ 2 ≤
      (1 / 3 : ℝ) * ‖ptrigU2 η ((m : ℝ) * η)‖ * ptrigWedgeNorm13 η ((m : ℝ) * η) := by
    have hm := mul_le_mul hu₂_lo hW_lo (by positivity) (by positivity)
    linarith only [hm, show (2 * Real.sin η * Real.sin ((m : ℝ) * η)) *
      ((8 / 3 : ℝ) * Real.sin η * Real.sin ((m : ℝ) * η)) =
      (16 / 3 : ℝ) * Real.sin η ^ 2 * Real.sin ((m : ℝ) * η) ^ 2 by ring]
  have hsin_prod : 1 / (2 * (q : ℝ) ^ 2) ≤
      Real.sin η ^ 2 * Real.sin ((m : ℝ) * η) ^ 2 := by
    have hm := mul_le_mul hsη_sq_ge hsψ_sq_ge (by positivity) (by positivity)
    linarith only [hm, show (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) = 1 / (2 * (q : ℝ) ^ 2) by ring]
  have hfin := mul_le_mul_of_nonneg_left hsin_prod (by norm_num : (0 : ℝ) ≤ 16 / 9)
  linarith only [hprod_lo, hfin,
    show (16 / 9 : ℝ) * (1 / (2 * (q : ℝ) ^ 2)) = 8 / (9 * (q : ℝ) ^ 2) by ring]

/-- **Uniform Boundary $3$-Volume Lower Bound $\mathcal{H}^3(\partial P_{\mathrm{trig}}(2q)) \ge
c_0 := 8/9$ (`L2581–2583`)** for all $q \ge 3$. -/
theorem trigonometric4Polytope_boundaryArea_ge (q : ℕ) (hq : 3 ≤ q) :
    ptrigC0 ≤ (boundaryArea (trigonometric4Polytope q hq)).toReal := by
  by_cases hq3 : q = 3
  · subst hq3
    rw [trigonometric4Polytope_boundaryArea_q3]
    exact v3_ptrig_h3_q3
  · have hq4 : 4 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    let P := trigonometric4Polytope q hq
    have hSimp := trigonometric4Polytope_isSimplicial q hq
    let T := canonicalPullingTriangulation P (by decide)
    rw [T.boundaryArea_toReal_eq_sum_simplexVolume]
    have hbij_facet : Function.Bijective (fun c : T.Cell ↦
        (⟨T.cellFacet c, Finset.mem_univ _⟩ : ↥P.facets)) := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨F, _⟩ ↦ ?_⟩
      · have hF : T.cellFacet c₁ = T.cellFacet c₂ := congrArg Subtype.val h
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
          (T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₁))
        have hm₁ : c₁ ∈ ({c₀} : Finset T.Cell) :=
          hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hm₂ : c₂ ∈ ({c₀} : Finset T.Cell) :=
          hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.symm⟩
        rw [Finset.mem_singleton.mp hm₁, Finset.mem_singleton.mp hm₂]
      · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (T.simplicial_card_cell_per_facet hSimp F)
        have hm : c₀ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
          hc₀ ▸ Finset.mem_singleton_self c₀
        exact ⟨c₀, Subtype.ext (Finset.mem_filter.mp hm).2⟩
    let cellEquivFacet : T.Cell ≃ ↥P.facets := Equiv.ofBijective _ hbij_facet
    let r_half : ℕ := (q + 1) / 2
    have hr_lo : 2 ≤ r_half := by dsimp [r_half]; omega
    let e_trig := ptrigVertexEquiv q hq
    let k_last : Fin (2 * q) := ⟨2 * q - 1, by omega⟩
    let k_zero : Fin (2 * q) := ⟨0, by omega⟩
    have hsucc_last : cycSucc2q q (by omega) k_last = k_zero := by
      ext; dsimp [cycSucc2q, k_last, k_zero]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hgood_is_gale : ∀ S ∈ ptrigGoodSets hq,
        ∃ a b : Fin (2 * q),
          Disjoint (cycPair2q q (by omega) a) (cycPair2q q (by omega) b) ∧
          S = cycPair2q q (by omega) a ∪ cycPair2q q (by omega) b := by
      intro S hS
      unfold ptrigGoodSets at hS
      rcases Finset.mem_union.mp hS with hSA | hSB
      · obtain ⟨⟨a, b⟩, hpA, rfl⟩ := Finset.mem_image.mp hSA
        obtain ⟨hab_lo, _, hab_lt, hb_lt⟩ := (Finset.mem_filter.mp hpA).2
        dsimp only at hab_lo hab_lt hb_lt
        have hsep : a.val + 2 ≤ b.val := by omega
        have hsa : (cycSucc2q q (by omega) a).val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hsb : (cycSucc2q q (by omega) b).val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
        refine ⟨a, b, ?_, rfl⟩
        rw [cycPair2q, cycPair2q, Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hsa, hsb] at hk1 hk2
        omega
      · obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hSB
        obtain ⟨hc_lo, hc_hi⟩ := (Finset.mem_filter.mp hcB).2
        have hc1 : 1 ≤ c.val := by omega
        have hc2 : c.val + 2 ≤ 2 * q - 1 := by omega
        have hsc : (cycSucc2q q (by omega) c).val = c.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨k_last, c, ?_, rfl⟩
        rw [cycPair2q, cycPair2q, hsucc_last, Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          k_last, k_zero, hsc] at hk1 hk2
        omega
    let cellSet : T.Cell → Finset (Fin (2 * q)) :=
      fun c ↦ (T.cellFacet c).vertices.map e_trig.symm.toEmbedding
    have hcellSet_inj : Function.Injective cellSet := by
      intro c₁ c₂ h
      have hv : (T.cellFacet c₁).vertices = (T.cellFacet c₂).vertices := by
        ext v; simpa [cellSet, e_trig] using Finset.ext_iff.mp h (e_trig.symm v)
      have hF : T.cellFacet c₁ = T.cellFacet c₂ :=
        ConvexPolytope.Facet.ext ((T.cellFacet c₁).carrier_eq_convexHull_vertices.trans
          (hv ▸ (T.cellFacet c₂).carrier_eq_convexHull_vertices.symm))
      exact cellEquivFacet.injective (Subtype.ext hF)
    let goodCells : Finset T.Cell := Finset.univ.filter (fun c ↦ cellSet c ∈ ptrigGoodSets hq)
    have hgoodCells_card : (ptrigGoodSets hq).card ≤ goodCells.card := by
      have hsub : ptrigGoodSets hq ⊆ goodCells.image cellSet := by
        intro S hS
        obtain ⟨F, hF_eq⟩ := (ptrig_facet_vertices_iff hq S).mpr (hgood_is_gale S hS)
        let c : T.Cell := cellEquivFacet.symm ⟨F, Finset.mem_univ F⟩
        have hcF : T.cellFacet c = F :=
          congrArg Subtype.val (cellEquivFacet.apply_symm_apply ⟨F, Finset.mem_univ F⟩)
        have hcS : cellSet c = S := by
          dsimp [cellSet]; rw [hcF, hF_eq]; ext j; simp [e_trig]
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcS ▸ hS⟩, hcS⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_of_injective _ hcellSet_inj).le
    have hgoodCell_vol : ∀ c ∈ goodCells,
        8 / (9 * (q : ℝ) ^ 2) ≤ simplexVolume (T.simplex c) := by
      intro c hc
      have hc_in : cellSet c ∈ ptrigGoodSets hq := (Finset.mem_filter.mp hc).2
      let η : ℝ := ptrigEta q
      have hfrom_AB : ∀ (A B : ℤ) (idx : Fin 4 → Fin (2 * q)),
          (r_half : ℤ) ≤ B - A → B - A ≤ (q : ℤ) →
          Function.Injective idx →
          (∀ i : Fin 4, idx i ∈ cellSet c) →
          trigCurve (Real.pi * (A : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 0)) →
          trigCurve (Real.pi * (B : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 1)) →
          trigCurve (Real.pi * ((A + 1 : ℤ) : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 2)) →
          trigCurve (Real.pi * ((B + 1 : ℤ) : ℝ) / (q : ℝ)) = trigCurve (ptrigAngle q (idx 3)) →
          8 / (9 * (q : ℝ) ^ 2) ≤ simplexVolume (T.simplex c) := by
        intro A B idx hBA_lo hBA_hi hidx_inj hidx_mem h0 h1 h2 h3
        let m_ex : ℕ := (B - A).toNat
        have hm_int : (m_ex : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
        have hm_ex_lo : r_half ≤ m_ex := by omega
        have hm_ex_hi : m_ex ≤ q := by omega
        let σ_ex := ptrigModelSimplex (ptrigEta_pos hq) (ptrigEta_le hq)
          (ptrigPsi_lo hq (hr_lo.trans hm_ex_lo)) (ptrigPsi_hi hq hm_ex_hi)
        suffices hvol_eq : simplexVolume (T.simplex c) = simplexVolume σ_ex by
          rw [hvol_eq]
          exact ptrigModelSimplex_vol_ge_of_r_half hq hq4 hm_ex_lo hm_ex_hi
        let θ_ex : ℝ := ((A : ℝ) + (B : ℝ) + 1) * η
        have hm_real : (m_ex : ℝ) = (B : ℝ) - (A : ℝ) := by exact_mod_cast hm_int
        have hidx_F : ∀ i : Fin 4, e_trig (idx i) ∈ (T.cellFacet c).vertices := fun i ↦ by
          have hm := hidx_mem i
          dsimp [cellSet] at hm
          obtain ⟨v, hvF, hv_eq⟩ := Finset.mem_map.mp hm
          have : e_trig (idx i) = v := by rw [← hv_eq]; exact e_trig.apply_symm_apply v
          exact this ▸ hvF
        let toF_ex : Fin 4 → ↥(T.cellFacet c).vertices := fun i ↦ ⟨e_trig (idx i), hidx_F i⟩
        have htoF_inj : Function.Injective toF_ex := fun i j h ↦
          hidx_inj (e_trig.injective (congrArg Subtype.val h))
        let eF_ex : Fin 4 ≃ ↥(T.cellFacet c).vertices := Equiv.ofBijective toF_ex
          ((Fintype.bijective_iff_injective_and_card toF_ex).mpr
            ⟨htoF_inj, by rw [Fintype.card_fin, Fintype.card_coe, (hSimp _).1]⟩)
        let toF_c : Fin 4 → ↥(T.cellFacet c).vertices := fun i ↦
          ⟨T.cellVertex c i, T.cellVertex_mem_facet c i⟩
        let e_c : Fin 4 ≃ ↥(T.cellFacet c).vertices := Equiv.ofBijective toF_c
          ((Fintype.bijective_iff_injective_and_card toF_c).mpr
            ⟨fun i j h ↦ T.cellVertex_injective c (congrArg Subtype.val h),
              by rw [Fintype.card_fin, Fintype.card_coe, (hSimp _).1]⟩)
        let perm : Fin 4 ≃ Fin 4 := e_c.trans eF_ex.symm
        have heF_rot : ∀ i : Fin 4, ((eF_ex i).1 : Euc 4) =
            trigRotLinear θ_ex (ptrigCanonicalVert η ((m_ex : ℝ) * η) i) := by
          intro i
          have hcoe : ((eF_ex i).1 : Euc 4) = trigCurve (ptrigAngle q (idx i)) := rfl
          rw [hcoe]
          fin_cases i
          · change trigCurve (ptrigAngle q (idx 0)) =
              trigRotLinear θ_ex (trigCurve (-((m_ex : ℝ) * η) - η))
            rw [← h0, trigRotLinear_trigCurve]
            congr 1; dsimp [θ_ex, η, ptrigEta]; rw [hm_real]; field_simp [hq_pos.ne']; ring
          · change trigCurve (ptrigAngle q (idx 1)) =
              trigRotLinear θ_ex (trigCurve ((m_ex : ℝ) * η - η))
            rw [← h1, trigRotLinear_trigCurve]
            congr 1; dsimp [θ_ex, η, ptrigEta]; rw [hm_real]; field_simp [hq_pos.ne']; ring
          · change trigCurve (ptrigAngle q (idx 2)) =
              trigRotLinear θ_ex (trigCurve (-((m_ex : ℝ) * η) + η))
            rw [← h2, trigRotLinear_trigCurve]
            congr 1; dsimp [θ_ex, η, ptrigEta]; rw [hm_real]
            push_cast; field_simp [hq_pos.ne']; ring
          · change trigCurve (ptrigAngle q (idx 3)) =
              trigRotLinear θ_ex (trigCurve ((m_ex : ℝ) * η + η))
            rw [← h3, trigRotLinear_trigCurve]
            congr 1; dsimp [θ_ex, η, ptrigEta]; rw [hm_real]
            push_cast; field_simp [hq_pos.ne']; ring
        let σ_re : EuclideanSimplex 4 :=
          { one_le_dim := by decide
            vertex := σ_ex.vertex ∘ perm
            affineIndependent := σ_ex.affineIndependent.comp_embedding perm.toEmbedding }
        have hcar_re : σ_re.carrier = σ_ex.carrier := by
          unfold EuclideanSimplex.carrier σ_re
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
        have hvol_re : simplexVolume σ_re = simplexVolume σ_ex := by
          unfold simplexVolume; rw [hcar_re]
        rw [← hvol_re]
        refine simplexVolume_eq_of_dist_eq (by decide) (T.simplex c) σ_re fun i j ↦ ?_
        have hp_i : ((T.cellVertex c i).1 : Euc 4) =
            trigRotLinear θ_ex (ptrigCanonicalVert η ((m_ex : ℝ) * η) (perm i)) := by
          have h1 := eF_ex.apply_symm_apply (e_c i)
          have h2 : ((e_c i).1 : P.Vertex).1 = ((eF_ex (perm i)).1 : P.Vertex).1 :=
            congrArg (fun z : ↥(T.cellFacet c).vertices ↦ z.1.1) h1.symm
          exact h2.trans (heF_rot (perm i))
        have hp_j : ((T.cellVertex c j).1 : Euc 4) =
            trigRotLinear θ_ex (ptrigCanonicalVert η ((m_ex : ℝ) * η) (perm j)) := by
          have h1 := eF_ex.apply_symm_apply (e_c j)
          have h2 : ((e_c j).1 : P.Vertex).1 = ((eF_ex (perm j)).1 : P.Vertex).1 :=
            congrArg (fun z : ↥(T.cellFacet c).vertices ↦ z.1.1) h1.symm
          exact h2.trans (heF_rot (perm j))
        rw [pullingCell_vertex_dist_eq P T c i j, hp_i, hp_j,
          ← map_sub (trigRotLinear θ_ex), (trigRotLinear θ_ex).norm_map]
        exact (ptrigModelVert3_dist_eq η ((m_ex : ℝ) * η) (perm i) (perm j)).symm
      have hshift_2q : ∀ (j : Fin (2 * q)) (s : ℤ),
          trigCurve (Real.pi * (((j.val : ℤ) + 2 * (q : ℤ) * s : ℤ) : ℝ) / (q : ℝ)) =
            trigCurve (ptrigAngle q j) := by
        intro j s
        have hang : Real.pi * (((j.val : ℤ) + 2 * (q : ℤ) * s : ℤ) : ℝ) / (q : ℝ) =
            ptrigAngle q j + (s : ℝ) * (2 * Real.pi) := by
          unfold ptrigAngle; push_cast; field_simp [hq_pos.ne']
        rw [hang, trigCurve_add_int_two_pi]
      unfold ptrigGoodSets at hc_in
      rcases Finset.mem_union.mp hc_in with hSA | hSB
      · obtain ⟨⟨a, b⟩, hpA, hS_eq⟩ := Finset.mem_image.mp hSA
        obtain ⟨hd_lo, hd_hi, hab_lt, hb_lt⟩ := (Finset.mem_filter.mp hpA).2
        dsimp only at hd_lo hd_hi hab_lt hb_lt
        have hsep : a.val + 2 ≤ b.val := by omega
        let a' := cycSucc2q q (by omega) a
        let b' := cycSucc2q q (by omega) b
        have hsa : a'.val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hsb : b'.val = b.val + 1 := Nat.mod_eq_of_lt hb_lt
        have ha_m : a ∈ cellSet c := hS_eq ▸ Finset.mem_union_left _ (Finset.mem_insert_self a _)
        have ha'_m : a' ∈ cellSet c := hS_eq ▸ Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self a'))
        have hb_m : b ∈ cellSet c := hS_eq ▸ Finset.mem_union_right _ (Finset.mem_insert_self b _)
        have hb'_m : b' ∈ cellSet c := hS_eq ▸ Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
        have hinj_ab : Function.Injective ![a, b, a', b'] :=
          injective_vec4_of_val_ne (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        have hinj_ba : Function.Injective ![b, a, b', a'] :=
          injective_vec4_of_val_ne (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        have hmem_ab : ∀ i : Fin 4, (![a, b, a', b'] : Fin 4 → Fin (2 * q)) i ∈ cellSet c := by
          intro i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
          rcases hi with rfl | rfl | rfl | rfl
          · exact ha_m
          · exact hb_m
          · exact ha'_m
          · exact hb'_m
        have hmem_ba : ∀ i : Fin 4, (![b, a, b', a'] : Fin 4 → Fin (2 * q)) i ∈ cellSet c := by
          intro i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
          rcases hi with rfl | rfl | rfl | rfl
          · exact hb_m
          · exact ha_m
          · exact hb'_m
          · exact ha'_m
        by_cases hd_le_q : b.val - a.val ≤ q
        · exact hfrom_AB (a.val : ℤ) (b.val : ℤ) ![a, b, a', b']
            (by omega) (by omega) hinj_ab hmem_ab
            (by simpa using hshift_2q a 0) (by simpa using hshift_2q b 0)
            (by have := hshift_2q a' 0; rw [hsa] at this; simpa using this)
            (by have := hshift_2q b' 0; rw [hsb] at this; simpa using this)
        · exact hfrom_AB (b.val : ℤ) ((a.val : ℤ) + 2 * (q : ℤ)) ![b, a, b', a']
            (by omega) (by omega) hinj_ba hmem_ba
            (by simpa using hshift_2q b 0) (by simpa using hshift_2q a 1)
            (by have := hshift_2q b' 0; rw [hsb] at this; simpa using this)
            (by have := hshift_2q a' 1; rw [hsa] at this; push_cast at this ⊢
                convert this using 2; ring)
      · obtain ⟨b₀, hbB, hS_eq⟩ := Finset.mem_image.mp hSB
        obtain ⟨hd_lo, hd_hi⟩ := (Finset.mem_filter.mp hbB).2
        have hb₀_ge1 : 1 ≤ b₀.val := by omega
        have hb₀_hi' : b₀.val + 2 ≤ 2 * q - 1 := by omega
        let b₀' := cycSucc2q q (by omega) b₀
        have hsb₀ : b₀'.val = b₀.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hl_m : k_last ∈ cellSet c :=
          hS_eq ▸ Finset.mem_union_left _ (Finset.mem_insert_self k_last _)
        have hz_m : k_zero ∈ cellSet c := hS_eq ▸ Finset.mem_union_left _
          (by rw [cycPair2q, hsucc_last]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hb_m : b₀ ∈ cellSet c :=
          hS_eq ▸ Finset.mem_union_right _ (Finset.mem_insert_self b₀ _)
        have hb'_m : b₀' ∈ cellSet c := hS_eq ▸ Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀'))
        have hinj_lb : Function.Injective ![k_last, b₀, k_zero, b₀'] :=
          injective_vec4_of_val_ne (by dsimp [k_last]; omega) (by dsimp [k_last, k_zero]; omega)
            (by dsimp [k_last]; omega) (by dsimp [k_zero]; omega) (by omega)
            (by dsimp [k_zero]; omega)
        have hinj_bl : Function.Injective ![b₀, k_last, b₀', k_zero] :=
          injective_vec4_of_val_ne (by dsimp [k_last]; omega) (by omega)
            (by dsimp [k_zero]; omega) (by dsimp [k_last]; omega)
            (by dsimp [k_last, k_zero]; omega) (by dsimp [k_zero]; omega)
        have hmem_lb :
            ∀ i : Fin 4, (![k_last, b₀, k_zero, b₀'] : Fin 4 → Fin (2 * q)) i ∈ cellSet c := by
          intro i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
          rcases hi with rfl | rfl | rfl | rfl
          · exact hl_m
          · exact hb_m
          · exact hz_m
          · exact hb'_m
        have hmem_bl :
            ∀ i : Fin 4, (![b₀, k_last, b₀', k_zero] : Fin 4 → Fin (2 * q)) i ∈ cellSet c := by
          intro i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
          rcases hi with rfl | rfl | rfl | rfl
          · exact hb_m
          · exact hl_m
          · exact hb'_m
          · exact hz_m
        by_cases hd_le_q : b₀.val + 1 ≤ q
        · exact hfrom_AB (-1 : ℤ) (b₀.val : ℤ) ![k_last, b₀, k_zero, b₀']
            (by omega) (by omega) hinj_lb hmem_lb
            (by
              have := hshift_2q k_last (-1)
              have heq_z : ((k_last.val : ℤ) + 2 * (q : ℤ) * (-1) : ℤ) = -1 := by
                dsimp [k_last]; omega
              rw [heq_z] at this; exact this)
            (by simpa using hshift_2q b₀ 0)
            (by simpa [k_zero] using hshift_2q k_zero 0)
            (by have := hshift_2q b₀' 0; rw [hsb₀] at this; simpa using this)
        · exact hfrom_AB (b₀.val : ℤ) (2 * (q : ℤ) - 1) ![b₀, k_last, b₀', k_zero]
            (by omega) (by omega) hinj_bl hmem_bl
            (by simpa using hshift_2q b₀ 0)
            (by have := hshift_2q k_last 0; dsimp [k_last] at this
                rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)] at this; simpa using this)
            (by have := hshift_2q b₀' 0; rw [hsb₀] at this; simpa using this)
            (by
              have := hshift_2q k_zero 1
              have heq_z : ((k_zero.val : ℤ) + 2 * (q : ℤ) * 1 : ℤ) = (2 * (q : ℤ) - 1) + 1 := by
                dsimp [k_zero]; omega
              rw [heq_z] at this; exact this)
    have hsum_ge :
        (goodCells.card : ℝ) * (8 / (9 * (q : ℝ) ^ 2)) ≤
          ∑ c : T.Cell, simplexVolume (T.simplex c) := by
      calc (goodCells.card : ℝ) * (8 / (9 * (q : ℝ) ^ 2))
          = ∑ _ ∈ goodCells, (8 / (9 * (q : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ goodCells, simplexVolume (T.simplex c) :=
            Finset.sum_le_sum fun c hc ↦ hgoodCell_vol c hc
        _ ≤ ∑ c : T.Cell, simplexVolume (T.simplex c) :=
            Finset.sum_le_univ_sum_of_nonneg fun c ↦ (simplexVolume_pos (T.simplex c)).le
    have hcard_r : (q : ℝ) ^ 2 ≤ (goodCells.card : ℝ) := by
      exact_mod_cast (ptrigGoodSets_card_ge hq hq4).trans hgoodCells_card
    calc ptrigC0 = (q : ℝ) ^ 2 * (8 / (9 * (q : ℝ) ^ 2)) := by
          unfold ptrigC0; field_simp [hq_pos.ne']
      _ ≤ (goodCells.card : ℝ) * (8 / (9 * (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ ≤ ∑ c : T.Cell, simplexVolume (T.simplex c) := hsum_ge

/-- **$O(q^2)$ Conductance-Degree Bound on `trigonometric4Polytope q hq` (`L2492`, `L2586–2589`)**:
for every pulling triangulation `T`,
$$M_{\mathrm{deg}}\bigl(P_{\mathrm{trig}}(2q), \mathcal{T}\bigr)
  \le \frac{27}{4}\,C_1\,q^2 < 102\,q^2.$$ -/
theorem trigonometric4Polytope_maxConductanceDeg_le (q : ℕ) (hq : 3 ≤ q)
    (T : PullingTriangulation (trigonometric4Polytope q hq)) :
    maxConductanceDeg (trigonometric4Polytope q hq) T ≤
      (27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2 ∧
    maxConductanceDeg (trigonometric4Polytope q hq) T <
      102 * (q : ℝ) ^ 2 := by
  let P := trigonometric4Polytope q hq
  have hSimp := trigonometric4Polytope_isSimplicial q hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have harea_pos : 0 < (boundaryArea P).toReal := by
    have hge := trigonometric4Polytope_boundaryArea_ge q hq
    unfold ptrigC0 at hge; linarith
  have harea_ge : (8 / 9 : ℝ) ≤ (boundaryArea P).toReal :=
    trigonometric4Polytope_boundaryArea_ge q hq
  -- Per-cell stiffness bound `simplexVolume * ∑ a_r⁻² ≤ ptrigC1`:
  have hcell_stiff_le : ∀ c : T.Cell,
      simplexVolume (T.simplex c) * (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        ptrigC1 := by
    intro c
    obtain ⟨m, hm_lo, hm_hi, hvol_c, halt_c⟩ := ptrig_cell_matches_model hq T c
    rw [hvol_c, halt_c]
    exact (lem_ptrig_exterior_altitude_identity (ptrigEta_pos hq) (ptrigEta_le hq)
      (ptrigPsi_lo hq hm_lo) (ptrigPsi_hi hq hm_hi)).2.2.2.2.2.2.2.2.2.2.1
  -- Bijection `cellEquivFacet : T.Cell ≃ ↥P.facets`:
  have hbij_facet : Function.Bijective (fun c : T.Cell ↦
      (⟨T.cellFacet c, Finset.mem_univ _⟩ : ↥P.facets)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨F, _⟩ ↦ ?_⟩
    · have hF : T.cellFacet c₁ = T.cellFacet c₂ := congrArg Subtype.val h
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
        (T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₁))
      have hm₁ : c₁ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : c₂ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.symm⟩
      rw [Finset.mem_singleton.mp hm₁, Finset.mem_singleton.mp hm₂]
    · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (T.simplicial_card_cell_per_facet hSimp F)
      have hm : c₀ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        hc₀ ▸ Finset.mem_singleton_self c₀
      exact ⟨c₀, Subtype.ext (Finset.mem_filter.mp hm).2⟩
  let cellEquivFacet : T.Cell ≃ ↥P.facets := Equiv.ofBijective _ hbij_facet
  have hcell_verts_eq : ∀ c : T.Cell,
      Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := fun c ↦
    Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact T.cellVertex_mem_facet c i)
      (by rw [Finset.card_image_of_injective _ (T.cellVertex_injective c), Finset.card_univ,
            Fintype.card_fin, (hSimp _).1])
  -- Bound `routedConductance P T u v` for any adjacent `u, v`:
  have hcond_le : ∀ (u v : P.Vertex), P.oneSkeleton.Adj u v →
      routedConductance P T u v ≤
        ∑ c : T.Cell,
          if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
            ptrigC1 / (4 * (boundaryArea P).toReal)
          else 0 := by
    intro u v hadj
    unfold routedConductance
    rw [ite_eq_left hadj]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hpair_eval : ∀ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2),
        (if s(u, v) ∈ (cellPairShortestWalk P T c p.1 p.2).edges then
          ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
        else 0) =
        if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
           (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then 1 else 0 := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hadj_p : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
        hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1)
          (T.cellVertex_mem_facet c p.2) ((T.cellVertex_injective c).ne hlt.ne)
      obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
        (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
        (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
      have hmem_walk : s(u, v) ∈ (cellPairShortestWalk P T c p.1 p.2).edges ↔
          (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
          (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) := by
        change s(u, v) ∈ (liftedFacetWalk P (T.cellFacet c) _ _).edges ↔ _
        rw [hed1, List.mem_singleton, Sym2.eq_iff]
        exact ⟨fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
          fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)⟩
      have hlen_eq : (cellPairShortestWalk P T c p.1 p.2).length = 1 := hlen1
      by_cases hcond : (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
          (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u)
      · rw [ite_eq_left (hmem_walk.mpr hcond), ite_eq_left hcond, hlen_eq, Nat.cast_one]
      · rw [ite_eq_right (fun hm ↦ hcond (hmem_walk.mp hm)), ite_eq_right hcond]
    rw [Finset.sum_congr rfl hpair_eval]
    by_cases hboth : u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices
    · rw [ite_eq_left hboth]
      obtain ⟨i_u, _, hi_u⟩ := Finset.mem_image.mp ((hcell_verts_eq c).symm ▸ hboth.1)
      obtain ⟨i_v, _, hi_v⟩ := Finset.mem_image.mp ((hcell_verts_eq c).symm ▸ hboth.2)
      have hne_iv : i_u ≠ i_v := fun h ↦ hadj.ne (hi_u ▸ hi_v ▸ congrArg (T.cellVertex c) h)
      let p₀ : Fin 4 × Fin 4 := if i_u < i_v then (i_u, i_v) else (i_v, i_u)
      have hsum_le1 :
          (∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2),
            if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
               (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const]
        suffices hsub :
            ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2)).filter
              (fun p ↦ (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u)) ⊆ {p₀} by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hc
          have hr : (((((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2)).filter
              (fun p ↦ (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u))).card : ℕ) : ℝ) ≤ 1 := by
            exact_mod_cast hc
          simpa [nsmul_eq_mul] using hr
        intro ⟨a, b⟩ hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hm ⊢
        rcases lt_trichotomy i_u i_v with hlt_uv | heq | hgt_uv
        · dsimp [p₀]; rw [ite_eq_left hlt_uv]
          rcases hm.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext (T.cellVertex_injective c (ha.trans hi_u.symm))
              (T.cellVertex_injective c (hb.trans hi_v.symm))
          · have ha' := T.cellVertex_injective c (ha.trans hi_v.symm)
            have hb' := T.cellVertex_injective c (hb.trans hi_u.symm)
            have := hm.1; omega
        · exact absurd heq hne_iv
        · dsimp [p₀]; rw [ite_eq_right (not_lt.mpr hgt_uv.le)]
          rcases hm.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ha' := T.cellVertex_injective c (ha.trans hi_u.symm)
            have hb' := T.cellVertex_injective c (hb.trans hi_v.symm)
            have := hm.1; omega
          · exact Prod.ext (T.cellVertex_injective c (ha.trans hi_v.symm))
              (T.cellVertex_injective c (hb.trans hi_u.symm))
      have hcoef_nn : 0 ≤ (simplexVolume (T.simplex c) / ((4 : ℝ) * (boundaryArea P).toReal)) *
          (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) :=
        mul_nonneg (div_nonneg (simplexVolume_pos _).le (by positivity))
          (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
      calc (simplexVolume (T.simplex c) / ((4 : ℝ) * (boundaryArea P).toReal)) *
            (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) *
            (∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2),
              if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                 (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then (1 : ℝ) else 0)
          ≤ (simplexVolume (T.simplex c) / ((4 : ℝ) * (boundaryArea P).toReal)) *
              (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hsum_le1 hcoef_nn
        _ = (simplexVolume (T.simplex c) *
              (∑ r : Fin 4, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)) /
              (4 * (boundaryArea P).toReal) := by ring
        _ ≤ ptrigC1 / (4 * (boundaryArea P).toReal) :=
            div_le_div_of_nonneg_right (hcell_stiff_le c) (by positivity)
    · rw [ite_eq_right hboth]
      have hz : (∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2),
          if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
             (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right ?_
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact hboth ⟨ha ▸ T.cellVertex_mem_facet c p.1, hb ▸ T.cellVertex_mem_facet c p.2⟩
        · exact hboth ⟨hb ▸ T.cellVertex_mem_facet c p.2, ha ▸ T.cellVertex_mem_facet c p.1⟩
      rw [hz, mul_zero]
  -- Bound each vertex conductance-degree ratio by `(27 / 4) * ptrigC1 * q²`:
  have hC1_pos : 0 < ptrigC1 := by unfold ptrigC1; positivity
  have hdeg_vertex : ∀ u : P.Vertex,
      (∑ v ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u v) / T.baryWeight u ≤
        (27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2 := by
    intro u
    rw [trigonometric4Polytope_baryWeight q hq T u]
    have hsum_nb : ∑ v ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u v ≤
        (2 * (2 * q - 3) : ℕ) * (3 * (ptrigC1 / (4 * (boundaryArea P).toReal))) := by
      calc ∑ v ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u v
          ≤ ∑ v ∈ P.oneSkeleton.neighborFinset u, ∑ c : T.Cell,
              if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                ptrigC1 / (4 * (boundaryArea P).toReal)
              else 0 :=
            Finset.sum_le_sum fun v hv ↦
              hcond_le u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)
        _ = ∑ c : T.Cell, ∑ v ∈ P.oneSkeleton.neighborFinset u,
              if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                ptrigC1 / (4 * (boundaryArea P).toReal)
              else 0 := Finset.sum_comm
        _ = ∑ c : T.Cell,
              if u ∈ (T.cellFacet c).vertices then
                3 * (ptrigC1 / (4 * (boundaryArea P).toReal))
              else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases huF : u ∈ (T.cellFacet c).vertices
            · rw [ite_eq_left huF]
              have hfilt_eq : (P.oneSkeleton.neighborFinset u).filter
                  (fun v ↦ u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices) =
                  (T.cellFacet c).vertices.erase u := by
                ext v
                rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
                  trigonometric4Polytope_adj_iff q hq u v]
                exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, huF, h2⟩⟩
              rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const,
                Finset.card_erase_of_mem huF, (hSimp (T.cellFacet c)).1, nsmul_eq_mul]
              norm_num
            · rw [ite_eq_right huF]
              exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ huF h.1
        _ = ((2 * (2 * q - 3) : ℕ) : ℝ) * (3 * (ptrigC1 / (4 * (boundaryArea P).toReal))) := by
            have hcf : ∀ c : T.Cell, T.cellFacet c = (cellEquivFacet c).1 := fun _ ↦ rfl
            simp_rw [hcf]
            rw [cellEquivFacet.sum_comp
              (fun F : ↥P.facets ↦
                if u ∈ F.1.vertices then 3 * (ptrigC1 / (4 * (boundaryArea P).toReal)) else 0),
              Finset.sum_coe_sort P.facets
                (fun F ↦
                  if u ∈ F.vertices then 3 * (ptrigC1 / (4 * (boundaryArea P).toReal)) else 0),
              ← Finset.sum_filter, Finset.sum_const,
              trigonometric4Polytope_vertex_facet_incidence q hq u, nsmul_eq_mul]
    have hkV_le : ((2 * (2 * q - 3) : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by
      have : 2 * (2 * q - 3) ≤ 4 * q := by omega
      exact_mod_cast this
    have hdiv_area : ptrigC1 / (4 * (boundaryArea P).toReal) ≤ ptrigC1 / (4 * (8 / 9 : ℝ)) :=
      div_le_div_of_nonneg_left hC1_pos.le (by norm_num) (by linarith only [harea_ge])
    have hsum_le2 : ∑ v ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u v ≤
        (4 * (q : ℝ)) * (3 * (ptrigC1 / (4 * (8 / 9 : ℝ)))) := by
      have hm := mul_le_mul hkV_le
        (mul_le_mul_of_nonneg_left hdiv_area (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity) (by positivity)
      linarith only [hsum_nb, hm]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 / (2 * (q : ℝ)))]
    have hrhs : ((27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2) * (1 / (2 * (q : ℝ))) =
        (4 * (q : ℝ)) * (3 * (ptrigC1 / (4 * (8 / 9 : ℝ)))) := by
      field_simp [hq_pos.ne']; ring
    linarith only [hsum_le2, hrhs]
  have hMdeg_le : maxConductanceDeg P T ≤ (27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2 := by
    unfold maxConductanceDeg maxConductanceDegOf
    exact Finset.sup'_le _ _ fun u _ ↦ hdeg_vertex u
  refine ⟨hMdeg_le, hMdeg_le.trans_lt ?_⟩
  have hlt_c := v3_ptrig_mdeg_coeff_lt
  unfold ptrigC1
  exact mul_lt_mul_of_pos_right hlt_c (sq_pos_of_pos hq_pos)

end RoughRicciPolytopes
