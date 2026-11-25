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

public import RoughRicciPolytopes.Polytopes.RadialAndSchlegel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Unconditional Geometric Direction of Steinitz's Theorem (`M4`)

This module defines abstract finite $3$-connected graphs (`SimpleGraph.IsThreeConnected`) and
proves the geometric direction of Steinitz's theorem (`thm_Steinitz_geometric`) unconditionally for
every full-dimensional convex $3$-polytope `P : ConvexPolytope 3`:

1. `SimpleGraph.IsThreeConnected G`: $|V(G)| \ge 4$ and deleting any vertex subset $S \subseteq V$
   with $|S| \le 2$ leaves a connected induced subgraph `G.induce {v : V | v ∉ S}` (together with
   isomorphism invariance `SimpleGraph.Iso.isThreeConnected`).
2. **Balinski's Theorem in $\mathbb{R}^3$** (`ConvexPolytope.oneSkeleton_isThreeConnected`): for
   every `P : ConvexPolytope 3`, `P.oneSkeleton.IsThreeConnected`, proved via extreme-point
   non-collinearity, orthogonal projection modulo the line spanning the deleted vertices, and
   strict open-half-space simplex walks (`ConvexPolytope.exists_adj_gt_of_lt`).
3. **Geometric Direction of Steinitz's Theorem** (`thm_Steinitz_geometric`): for every
   `P : ConvexPolytope 3`, `P.oneSkeleton` simultaneously admits a non-crossing planar embedding
   into `Euc 2` (`lem_G_hyperplane_embedding` at `N = 3`) and satisfies
   `P.oneSkeleton.IsThreeConnected`.
-/

@[expose] public section

noncomputable section

open Set Metric AffineSubspace
open scoped BigOperators RealInnerProductSpace Topology

/-- A finite simple graph `G` on `V` is $3$-connected if $|V| \ge 4$ and removing any subset
`S : Finset V` of at most $2$ vertices leaves a connected induced subgraph
`G.induce {v : V | v ∉ S}`. -/
def SimpleGraph.IsThreeConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce {v : V | v ∉ S}).Connected

/-- Graph isomorphisms preserve $3$-connectivity (`SimpleGraph.IsThreeConnected`). -/
theorem SimpleGraph.Iso.isThreeConnected {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.IsThreeConnected) :
    H.IsThreeConnected := by
  classical
  refine ⟨by simpa [Fintype.card_congr e.toEquiv] using hG.1, fun T hT ↦ ?_⟩
  let S : Finset V := T.map e.symm.toEquiv.toEmbedding
  have hScard : S.card ≤ 2 := by simpa [S] using hT
  have hmem (v : V) : v ∈ S ↔ e v ∈ T := by
    simp only [S, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨w, hwT, hwv⟩ ↦ by simpa [hwv.symm] using hwT,
      fun heT ↦ ⟨e v, heT, e.symm_apply_apply v⟩⟩
  let f : G.induce {v : V | v ∉ S} →g H.induce {w : W | w ∉ T} :=
    { toFun := fun x ↦ ⟨e x.1, (hmem x.1).not.mp x.2⟩
      map_rel' := fun hadj ↦ e.map_rel_iff.mpr hadj }
  have hsurj : Function.Surjective f := fun y ↦ by
    refine ⟨⟨e.symm y.1, ?_⟩, Subtype.ext (e.apply_symm_apply y.1)⟩
    change e.symm y.1 ∉ S
    rw [hmem, e.apply_symm_apply]
    exact y.2
  exact (hG.2 S hScard).map f hsurj

/-- Isomorphic finite simple graphs have equivalent $3$-connectivity. -/
theorem SimpleGraph.Iso.isThreeConnected_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsThreeConnected ↔ H.IsThreeConnected :=
  ⟨e.isThreeConnected, e.symm.isThreeConnected⟩

namespace RoughRicciPolytopes

/-! ### 1. Discrete `SimpleGraph` $3$-Connectivity & Algebraic `T0` Helpers -/

-- tier: T0
theorem vertex_card_ge_four_of_three_le {N c : ℕ} (hN : 3 ≤ N) (hc : N + 1 ≤ c) :
    4 ≤ c :=
  by
  have h_plus : 4 ≤ N + 1 := by
    linarith
  have h_trans : 4 ≤ c := by
    linarith
  exact h_trans

-- tier: T0
theorem compl_card_ge_two_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} (hV : 4 ≤ Fintype.card V) (hS : S.card ≤ 2) :
    2 ≤ (Finset.univ \ S).card := by
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have hle : Fintype.card V ≤ (Finset.univ \ S).card + S.card := by
    calc Fintype.card V = ((Finset.univ \ S) ∪ S).card := by rw [hunion, Finset.card_univ]
      _ ≤ (Finset.univ \ S).card + S.card := Finset.card_union_le _ _
  omega

-- tier: T0
theorem induce_compl_nonempty_of_card_le_two {V : Type*} [Fintype V]
    {S : Finset V} (hV : 4 ≤ Fintype.card V) (hS : S.card ≤ 2) :
    Nonempty {v : V | v ∉ S} := by
  classical
  have h2 : 2 ≤ (Finset.univ \ S).card := compl_card_ge_two_of_card_le_two hV hS
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
  exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩⟩

-- tier: T0
theorem induce_reachable_of_adj_notMem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : {x : V | x ∉ S}} (hadj : G.Adj u.1 v.1) :
    (G.induce {x : V | x ∉ S}).Reachable u v :=
  SimpleGraph.Adj.reachable hadj

-- tier: T0
theorem induce_connected_of_empty {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (G.induce {x : V | x ∉ (∅ : Finset V)}).Connected := by
  let f : G →g G.induce {x : V | x ∉ (∅ : Finset V)} :=
    { toFun := fun v ↦ ⟨v, by simp⟩
      map_rel' := fun h ↦ h }
  exact hG.map f fun y ↦ ⟨y.1, Subtype.ext rfl⟩

-- tier: T0
theorem inv_open_weights_of_one_lt {t : ℝ} (ht : 1 < t) :
    0 < 1 - t⁻¹ ∧ 0 < t⁻¹ ∧ (1 - t⁻¹) + t⁻¹ = 1 := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hinv_lt : t⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one ht_pos).mpr ht
  exact ⟨sub_pos.mpr hinv_lt, inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹⟩

-- tier: T0
theorem neg_open_weights_of_lt_zero {t : ℝ} (ht : t < 0) :
    0 < (1 - t)⁻¹ ∧ 0 < -t * (1 - t)⁻¹ ∧ (1 - t)⁻¹ + (-t * (1 - t)⁻¹) = 1 := by
  have hden : 0 < 1 - t := by linarith
  refine ⟨inv_pos.mpr hden, mul_pos (neg_pos.mpr ht) (inv_pos.mpr hden), ?_⟩
  have hne : 1 - t ≠ 0 := hden.ne'
  field_simp [hne]
  ring

/-! ### 2. Extreme-Point Non-Collinearity & Open-Half-Space Simplex Walks -/

namespace ConvexPolytope

/-- No three pairwise-distinct vertices of a convex polytope are collinear: for `s₁ ≠ s₂`,
`q ≠ s₁`, and `q ≠ s₂`, `q.1 - s₁.1` does not lie in `ℝ ∙ (s₂.1 - s₁.1)`. -/
theorem sub_notMem_span_sub_of_ne {N : ℕ} (P : ConvexPolytope N)
    {s₁ s₂ q : P.Vertex} (hs : s₁ ≠ s₂) (hqs₁ : q ≠ s₁) (hqs₂ : q ≠ s₂) :
    q.1 - s₁.1 ∉ (ℝ ∙ (s₂.1 - s₁.1)) := by
  intro hmem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have hq_eq : q.1 = (1 - t) • s₁.1 + t • s₂.1 := by
    calc q.1 = s₁.1 + (q.1 - s₁.1) := (add_sub_cancel s₁.1 q.1).symm
      _ = s₁.1 + t • (s₂.1 - s₁.1) := by rw [← ht]
      _ = (1 - t) • s₁.1 + t • s₂.1 := by module
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨ha, hb, hab⟩ := neg_open_weights_of_lt_zero ht_neg
    have hden : 1 - t ≠ 0 := by linarith
    have hs₁_open : s₁.1 ∈ openSegment ℝ q.1 s₂.1 := by
      refine ⟨(1 - t)⁻¹, -t * (1 - t)⁻¹, ha, hb, hab, ?_⟩
      rw [hq_eq]
      match_scalars
      · field_simp [hden]
      · field_simp [hden]; ring
    exact hqs₁ (Subtype.ext (s₁.2.2 q.2.1 s₂.2.1 hs₁_open))
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at hq_eq
    exact hqs₁ (Subtype.ext hq_eq)
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have hq_open : q.1 ∈ openSegment ℝ s₁.1 s₂.1 :=
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, hq_eq.symm⟩
      exact hqs₁ (Subtype.ext (q.2.2 s₁.2.1 s₂.2.1 hq_open).symm)
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hq_eq
      exact hqs₂ (Subtype.ext hq_eq)
    · obtain ⟨ha, hb, hab⟩ := inv_open_weights_of_one_lt ht_gt1
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hs₂_open : s₂.1 ∈ openSegment ℝ s₁.1 q.1 := by
        refine ⟨1 - t⁻¹, t⁻¹, ha, hb, hab, ?_⟩
        rw [hq_eq]
        match_scalars
        · field_simp [ht_ne]; ring
        · field_simp [ht_ne]
      exact hs (Subtype.ext (s₂.2.2 s₁.2.1 q.2.1 hs₂_open))

/-- **Strict Open Half-Space Reachability Lemma**: if a continuous linear functional `ℓ` satisfies
`ℓ s.1 ≤ c₀` for all `s ∈ S` while `c₀ < ℓ u.1.1` and `c₀ < ℓ v.1.1`, then `u` and `v` are
reachable from one another in `P.oneSkeleton.induce {x : P.Vertex | x ∉ S}`. -/
theorem induce_reachable_of_strict_functional {N : ℕ} (P : ConvexPolytope N)
    {S : Finset P.Vertex} (ℓ : Euc N →L[ℝ] ℝ) (c₀ : ℝ)
    (hS : ∀ s ∈ S, ℓ s.1 ≤ c₀)
    {u v : {x : P.Vertex | x ∉ S}} (hu : c₀ < ℓ u.1.1) (hv : c₀ < ℓ v.1.1) :
    (P.oneSkeleton.induce {x : P.Vertex | x ∉ S}).Reachable u v := by
  classical
  -- Step 1: Strictly `ℓ`-increasing walk from any vertex above `c₀` to a global `ℓ`-maximizer.
  let countAbove (z : P.Vertex) : ℕ :=
    (Finset.univ.filter fun q : P.Vertex ↦ ℓ z.1 < ℓ q.1).card
  have climb : ∀ (k : ℕ) (x : {q : P.Vertex | q ∉ S}), countAbove x.1 = k → c₀ < ℓ x.1.1 →
      ∃ w : {q : P.Vertex | q ∉ S}, (∀ q : P.Vertex, ℓ q.1 ≤ ℓ w.1.1) ∧
        (P.oneSkeleton.induce {q : P.Vertex | q ∉ S}).Reachable x w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx_gt
      by_cases hmax : ∀ q : P.Vertex, ℓ q.1 ≤ ℓ x.1.1
      · exact ⟨x, hmax, SimpleGraph.Reachable.refl x⟩
      · push Not at hmax
        obtain ⟨q₀, hq₀⟩ := hmax
        obtain ⟨y, _, hadj, hxy⟩ :=
          P.exists_adj_gt_of_lt (IsExposed.refl P.carrier) x.1.2.1 ℓ ⟨q₀, q₀.2.1, hq₀⟩
        have hy_gt : c₀ < ℓ y.1 := hx_gt.trans hxy
        have hy_notS : y ∉ S := fun hyS ↦ (not_le_of_gt hy_gt) (hS y hyS)
        let y' : {q : P.Vertex | q ∉ S} := ⟨y, hy_notS⟩
        have hssub : (Finset.univ.filter fun z : P.Vertex ↦ ℓ y.1 < ℓ z.1) ⊂
            (Finset.univ.filter fun z : P.Vertex ↦ ℓ x.1.1 < ℓ z.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, hxy.trans (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ?_⟩
          have hy_in : y ∈ Finset.univ.filter fun z : P.Vertex ↦ ℓ x.1.1 < ℓ z.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
          rw [← heq] at hy_in
          exact lt_irrefl _ (Finset.mem_filter.mp hy_in).2
        have hlt_card : countAbove y < k := hk ▸ Finset.card_lt_card hssub
        obtain ⟨w, hw_max, hr_yw⟩ := ih _ hlt_card y' rfl hy_gt
        exact ⟨w, hw_max, (induce_reachable_of_adj_notMem hadj).trans hr_yw⟩
  obtain ⟨u_max, hu_max, hr_u⟩ := climb (countAbove u.1) u rfl hu
  obtain ⟨v_max, hv_max, hr_v⟩ := climb (countAbove v.1) v rfl hv
  have hmax_gt : c₀ < ℓ u_max.1.1 := hu.trans_le (hu_max u.1)
  have huv_eq : ℓ u_max.1.1 = ℓ v_max.1.1 := le_antisymm (hv_max u_max.1) (hu_max v_max.1)
  -- Step 2: Walk from `u_max` to `v_max` inside the exposed maximum face `F_max` (disjoint from S).
  let F_max : Set (Euc N) := {z ∈ P.carrier | ∀ y ∈ P.carrier, ℓ y ≤ ℓ z}
  have hF_exp : IsExposed ℝ P.carrier F_max := fun _ ↦ ⟨ℓ, rfl⟩
  have h_all_le (y : Euc N) (hy : y ∈ P.carrier) : ℓ y ≤ ℓ u_max.1.1 := by
    rw [P.carrier_eq_convexHull_vertices] at hy
    exact TauCeti.le_of_forall_le_of_mem_convexHull
      (a := ℓ.toLinearMap.toAffineMap) (b := AffineMap.const ℝ (Euc N) (ℓ u_max.1.1))
      (fun p hp ↦ hu_max ⟨p, hp⟩) hy
  have hu_F : u_max.1.1 ∈ F_max := ⟨u_max.1.2.1, h_all_le⟩
  have hv_F : v_max.1.1 ∈ F_max :=
    ⟨v_max.1.2.1, fun y hy ↦ (h_all_le y hy).trans_eq huv_eq⟩
  have hF_notS (q : P.Vertex) (hqF : q.1 ∈ F_max) : q ∉ S := fun hqS ↦ by
    have hge : ℓ u_max.1.1 ≤ ℓ q.1 := hqF.2 u_max.1.1 u_max.1.2.1
    exact (not_le_of_gt (hmax_gt.trans_le hge)) (hS q hqS)
  obtain ⟨g, hg_set⟩ := P.isExposed_singleton_vertex v_max.1 ⟨v_max.1.1, rfl⟩
  let countFace (z : P.Vertex) : ℕ :=
    (Finset.univ.filter fun q : P.Vertex ↦ q.1 ∈ F_max ∧ g z.1 < g q.1).card
  have face_walk : ∀ (k : ℕ) (x : {q : P.Vertex | q ∉ S}),
      countFace x.1 = k → x.1.1 ∈ F_max →
      (P.oneSkeleton.induce {q : P.Vertex | q ∉ S}).Reachable x v_max := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hxF
      by_cases hmax_g : ∀ q : P.Vertex, q.1 ∈ F_max → g q.1 ≤ g x.1.1
      · have hx_eq_v : x = v_max := by
          apply Subtype.ext; apply Subtype.ext
          have hv_mem : v_max.1.1 ∈ {z ∈ P.carrier | ∀ y ∈ P.carrier, g y ≤ g z} :=
            hg_set ▸ rfl
          have hgx_eq : g v_max.1.1 = g x.1.1 :=
            le_antisymm (hmax_g v_max.1 hv_F) (hv_mem.2 x.1.1 x.1.2.1)
          have hx_in : x.1.1 ∈ ({v_max.1.1} : Set (Euc N)) := by
            rw [hg_set]
            exact ⟨x.1.2.1, fun y hy ↦ (hv_mem.2 y hy).trans_eq hgx_eq⟩
          exact mem_singleton_iff.mp hx_in
        exact hx_eq_v ▸ SimpleGraph.Reachable.refl x
      · push Not at hmax_g
        obtain ⟨q₁, hq₁F, hq₁g⟩ := hmax_g
        obtain ⟨y, hyF, hadj, hxy_g⟩ := P.exists_adj_gt_of_lt hF_exp hxF g ⟨q₁, hq₁F, hq₁g⟩
        let y' : {q : P.Vertex | q ∉ S} := ⟨y, hF_notS y hyF⟩
        have hssub : (Finset.univ.filter fun z : P.Vertex ↦ z.1 ∈ F_max ∧ g y.1 < g z.1) ⊂
            (Finset.univ.filter fun z : P.Vertex ↦ z.1 ∈ F_max ∧ g x.1.1 < g z.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨_, hzF, hgz⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzF, hxy_g.trans hgz⟩
          · have hy_in : y ∈ Finset.univ.filter fun z : P.Vertex ↦
                z.1 ∈ F_max ∧ g x.1.1 < g z.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyF, hxy_g⟩
            rw [← heq] at hy_in
            exact lt_irrefl _ (Finset.mem_filter.mp hy_in).2.2
        have hlt_card : countFace y < k := hk ▸ Finset.card_lt_card hssub
        exact (induce_reachable_of_adj_notMem hadj).trans (ih _ hlt_card y' rfl hyF)
  exact (hr_u.trans (face_walk (countFace u_max.1) u_max rfl hu_F)).trans hr_v.symm

/-! ### 3. Balinski's Theorem in $\mathbb{R}^3$ & Geometric Steinitz (`thm_Steinitz_geometric`) -/

/-- Orthogonal-plane separation in `Euc 3`: if every `s ∈ S` lies on the line `p₀ + ℝ ∙ d`
(`‖d‖ = 1`) while `u, v ∉ S` lie off `p₀ + ℝ ∙ d`, then `u` and `v` are reachable in
`P.oneSkeleton.induce {x : P.Vertex | x ∉ S}`. -/
private theorem induce_reachable_of_line_sep_three (P : ConvexPolytope 3)
    {S : Finset P.Vertex} (p₀ d : Euc 3) (hd : ‖d‖ = 1)
    (hS : ∀ s ∈ S, s.1 - p₀ ∈ (ℝ ∙ d))
    {u v : {x : P.Vertex | x ∉ S}}
    (hu : u.1.1 - p₀ ∉ (ℝ ∙ d)) (hv : v.1.1 - p₀ ∉ (ℝ ∙ d)) :
    (P.oneSkeleton.induce {x : P.Vertex | x ∉ S}).Reachable u v := by
  let proj (z : Euc 3) : Euc 3 := (z - p₀) - ⟪d, z - p₀⟫ • d
  have hproj_orth (z : Euc 3) : ⟪d, proj z⟫ = 0 := by
    simp only [proj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hd]
    ring
  have hinner_proj {n : Euc 3} (hnd : ⟪n, d⟫ = 0) (z : Euc 3) :
      ⟪n, z - p₀⟫ = ⟪n, proj z⟫ := by
    simp only [proj, inner_sub_right, inner_smul_right, hnd]
    ring
  have hproj_S (s : P.Vertex) (hs : s ∈ S) : proj s.1 = 0 := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hS s hs)
    simp only [proj, ← ht, inner_smul_right, real_inner_self_eq_norm_sq, hd, one_pow, mul_one,
      sub_self]
  have hproj_ne {z : Euc 3} (hz : z - p₀ ∉ (ℝ ∙ d)) : proj z ≠ 0 := fun h0 ↦
    hz (Submodule.mem_span_singleton.mpr ⟨⟪d, z - p₀⟫, (sub_eq_zero.mp h0).symm⟩)
  -- Non-antipodal helper: if unit projections satisfy `ea + eb ≠ 0`, `n = ea + eb` separates both.
  have reach_nonantipodal (a b : {x : P.Vertex | x ∉ S})
      (ha : a.1.1 - p₀ ∉ (ℝ ∙ d)) (hb : b.1.1 - p₀ ∉ (ℝ ∙ d))
      (hsum_ne : ‖proj a.1.1‖⁻¹ • proj a.1.1 + ‖proj b.1.1‖⁻¹ • proj b.1.1 ≠ 0) :
      (P.oneSkeleton.induce {x : P.Vertex | x ∉ S}).Reachable a b := by
    have ha_pos : 0 < ‖proj a.1.1‖ := norm_pos_iff.mpr (hproj_ne ha)
    have hb_pos : 0 < ‖proj b.1.1‖ := norm_pos_iff.mpr (hproj_ne hb)
    let ea : Euc 3 := ‖proj a.1.1‖⁻¹ • proj a.1.1
    let eb : Euc 3 := ‖proj b.1.1‖⁻¹ • proj b.1.1
    have hea_norm : ‖ea‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ha_pos.ne']
    have heb_norm : ‖eb‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hb_pos.ne']
    let n : Euc 3 := ea + eb
    have hnd : ⟪n, d⟫ = 0 := by
      dsimp only [n, ea, eb]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm d (proj a.1.1), real_inner_comm d (proj b.1.1),
        hproj_orth, hproj_orth]
      ring
    have hn_sq : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
    rw [norm_add_sq_real, hea_norm, heb_norm] at hn_sq
    have h1_add : 0 < 1 + ⟪ea, eb⟫ := by linarith
    let ℓ : Euc 3 →L[ℝ] ℝ := innerSL ℝ n
    have hℓ_sub (z : Euc 3) : ℓ z - ⟪n, p₀⟫ = ⟪n, proj z⟫ := by
      calc ℓ z - ⟪n, p₀⟫ = ⟪n, z - p₀⟫ := by simp [ℓ, inner_sub_right]
        _ = ⟪n, proj z⟫ := hinner_proj hnd z
    refine P.induce_reachable_of_strict_functional ℓ ⟪n, p₀⟫ (fun s hs ↦ ?_) ?_ ?_
    · have h0 := hℓ_sub s.1
      rw [hproj_S s hs, inner_zero_right] at h0
      linarith
    · have ha_eq : proj a.1.1 = ‖proj a.1.1‖ • ea := (smul_inv_smul₀ ha_pos.ne' _).symm
      have ha_val : ⟪n, proj a.1.1⟫ = ‖proj a.1.1‖ * (1 + ⟪ea, eb⟫) := by
        conv_lhs => rw [ha_eq]
        rw [inner_smul_right]
        simp only [n, inner_add_left, real_inner_self_eq_norm_sq, hea_norm,
          real_inner_comm eb ea]
        ring
      have hpos : 0 < ⟪n, proj a.1.1⟫ := ha_val ▸ mul_pos ha_pos h1_add
      linarith [hℓ_sub a.1.1]
    · have hb_eq : proj b.1.1 = ‖proj b.1.1‖ • eb := (smul_inv_smul₀ hb_pos.ne' _).symm
      have hb_val : ⟪n, proj b.1.1⟫ = ‖proj b.1.1‖ * (1 + ⟪ea, eb⟫) := by
        conv_lhs => rw [hb_eq]
        rw [inner_smul_right]
        simp only [n, inner_add_left, real_inner_self_eq_norm_sq, heb_norm]
        ring
      have hpos : 0 < ⟪n, proj b.1.1⟫ := hb_val ▸ mul_pos hb_pos h1_add
      linarith [hℓ_sub b.1.1]
  let eu : Euc 3 := ‖proj u.1.1‖⁻¹ • proj u.1.1
  let ev : Euc 3 := ‖proj v.1.1‖⁻¹ • proj v.1.1
  by_cases hsum : eu + ev ≠ 0
  · exact reach_nonantipodal u v hu hv hsum
  · push Not at hsum
    have hev_neg : ev = -eu := eq_neg_of_add_eq_zero_right hsum
    -- Antipodal projections: full-dimensionality of `P` yields a 3rd vertex off `span {d, eu}`.
    let K : Submodule ℝ (Euc 3) := Submodule.span ℝ ({d, eu} : Set (Euc 3))
    have hK_le : Module.finrank ℝ K ≤ 2 := by
      let pair : Finset (Euc 3) := {d, eu}
      have hsub : K ≤ Submodule.span ℝ (pair : Set (Euc 3)) :=
        Submodule.span_mono (by simp [pair])
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_span_le_card (pair : Set (Euc 3))).trans (by
          rw [Finset.toFinset_coe]
          exact (Finset.card_insert_le _ _).trans (by simp)))
    have hK_orth_pos : 0 < Module.finrank ℝ Kᗮ := by
      have hsum_rk := K.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hsum_rk
      omega
    have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hK_orth_pos
    obtain ⟨m₀, hm₀_norm⟩ := exists_norm_eq Kᗮ zero_le_one
    let m : Euc 3 := m₀.1
    have hm_norm : ‖m‖ = 1 := hm₀_norm
    have hmd : ⟪m, d⟫ = 0 := by
      rw [real_inner_comm]
      exact m₀.2 d (Submodule.subset_span (Or.inl rfl))
    have hmeu : ⟪m, eu⟫ = 0 := by
      rw [real_inner_comm]
      exact m₀.2 eu (Submodule.subset_span (Or.inr (Set.mem_singleton _)))
    -- Some vertex `w₀ : P.Vertex` satisfies `⟪m, w₀.1 - p₀⟫ ≠ 0` since `interior P.carrier ≠ ∅`.
    have hex_w : ∃ w₀ : P.Vertex, ⟪m, w₀.1 - p₀⟫ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hconst (z : Euc 3) (hz : z ∈ P.carrier) : ⟪m, z⟫ = ⟪m, p₀⟫ := by
        rw [P.carrier_eq_convexHull_vertices] at hz
        have hle1 : (innerSL ℝ m) z ≤ ⟪m, p₀⟫ :=
          TauCeti.le_of_forall_le_of_mem_convexHull
            (a := (innerSL ℝ m).toLinearMap.toAffineMap)
            (b := AffineMap.const ℝ (Euc 3) ⟪m, p₀⟫)
            (fun p hp ↦ by
              have h0 := hall0 ⟨p, hp⟩
              simp only [inner_sub_right] at h0
              change ⟪m, p⟫ ≤ ⟪m, p₀⟫
              linarith) hz
        have hle2 : (innerSL ℝ (-m)) z ≤ ⟪-m, p₀⟫ :=
          TauCeti.le_of_forall_le_of_mem_convexHull
            (a := (innerSL ℝ (-m)).toLinearMap.toAffineMap)
            (b := AffineMap.const ℝ (Euc 3) ⟪-m, p₀⟫)
            (fun p hp ↦ by
              have h0 := hall0 ⟨p, hp⟩
              simp only [inner_sub_right] at h0
              change ⟪-m, p⟫ ≤ ⟪-m, p₀⟫
              rw [inner_neg_left, inner_neg_left]
              linarith) hz
        have h1' : ⟪m, z⟫ ≤ ⟪m, p₀⟫ := hle1
        have h2' : ⟪-m, z⟫ ≤ ⟪-m, p₀⟫ := hle2
        rw [inner_neg_left, inner_neg_left] at h2'
        exact le_antisymm h1' (neg_le_neg_iff.mp h2')
      obtain ⟨c, hc⟩ := P.interior_nonempty
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
      have hc_P : c ∈ P.carrier := interior_subset hc
      have hshift_P : c + (r / 2) • m ∈ P.carrier := by
        apply hball
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hr), hm_norm, mul_one]
        linarith
      have h1 := hconst c hc_P
      have h2 := hconst (c + (r / 2) • m) hshift_P
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hm_norm] at h2
      nlinarith
    obtain ⟨w₀, hw₀_ne⟩ := hex_w
    have hw₀_not_line : w₀.1 - p₀ ∉ (ℝ ∙ d) := by
      intro hmem
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      apply hw₀_ne
      rw [← ht, inner_smul_right, hmd, mul_zero]
    have hw₀_notS : w₀ ∉ S := fun hwS ↦ hw₀_not_line (hS w₀ hwS)
    let w : {x : P.Vertex | x ∉ S} := ⟨w₀, hw₀_notS⟩
    have hw_pos : 0 < ‖proj w₀.1‖ := norm_pos_iff.mpr (hproj_ne hw₀_not_line)
    let ew : Euc 3 := ‖proj w₀.1‖⁻¹ • proj w₀.1
    have hmew : ⟪m, ew⟫ ≠ 0 := by
      have hm_proj : ⟪m, proj w₀.1⟫ = ⟪m, w₀.1 - p₀⟫ := (hinner_proj hmd w₀.1).symm
      rw [inner_smul_right, hm_proj]
      exact mul_ne_zero (inv_pos.mpr hw_pos).ne' hw₀_ne
    have h_uw : eu + ew ≠ 0 := fun h0 ↦ by
      have hm0 : ⟪m, eu + ew⟫ = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right, hmeu, zero_add] at hm0
      exact hmew hm0
    have h_wv : ew + ev ≠ 0 := fun h0 ↦ by
      have hm0 : ⟪m, ew + ev⟫ = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right, hev_neg, inner_neg_right, hmeu, neg_zero, add_zero] at hm0
      exact hmew hm0
    exact (reach_nonantipodal u w hu hw₀_not_line h_uw).trans
      (reach_nonantipodal w v hw₀_not_line hv h_wv)

/-- **Balinski's Theorem in $\mathbb{R}^3$**: the $1$-skeleton of every full-dimensional convex
$3$-polytope `P : ConvexPolytope 3` is $3$-connected (`P.oneSkeleton.IsThreeConnected`). -/
theorem oneSkeleton_isThreeConnected (P : ConvexPolytope 3) :
    P.oneSkeleton.IsThreeConnected := by
  have hcard4 : 4 ≤ Fintype.card P.Vertex :=
    vertex_card_ge_four_of_three_le (le_refl 3) P.card_vertex_ge_succ
  refine ⟨hcard4, fun S hS ↦ ?_⟩
  have : Nonempty {v : P.Vertex | v ∉ S} := induce_compl_nonempty_of_card_le_two hcard4 hS
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
    exact induce_connected_of_empty P.oneSkeleton_connected
  · obtain ⟨s₁, rfl⟩ := Finset.card_eq_one.mp h1
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hus₁ : u.1 ≠ s₁ := fun h ↦ u.2 (Finset.mem_singleton.mpr h)
    have hvs₁ : v.1 ≠ s₁ := fun h ↦ v.2 (Finset.mem_singleton.mpr h)
    let a : Euc 3 := u.1.1 - s₁.1
    let b : Euc 3 := v.1.1 - s₁.1
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hus₁)
    have hb_ne : b ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hvs₁)
    -- Pick a unit direction `d` orthogonal to `span {a, b}` in `Euc 3`.
    let K : Submodule ℝ (Euc 3) := Submodule.span ℝ ({a, b} : Set (Euc 3))
    have hK_le : Module.finrank ℝ K ≤ 2 := by
      let pair : Finset (Euc 3) := {a, b}
      have hsub : K ≤ Submodule.span ℝ (pair : Set (Euc 3)) :=
        Submodule.span_mono (by simp [pair])
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_span_le_card (pair : Set (Euc 3))).trans (by
          rw [Finset.toFinset_coe]
          exact (Finset.card_insert_le _ _).trans (by simp)))
    have hK_orth_pos : 0 < Module.finrank ℝ Kᗮ := by
      have hsum_rk := K.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hsum_rk
      omega
    have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hK_orth_pos
    obtain ⟨d₀, hd₀_norm⟩ := exists_norm_eq Kᗮ zero_le_one
    let d : Euc 3 := d₀.1
    have hd_norm : ‖d‖ = 1 := hd₀_norm
    have hda : ⟪a, d⟫ = 0 := d₀.2 a (Submodule.subset_span (Or.inl rfl))
    have hdb : ⟪b, d⟫ = 0 := d₀.2 b (Submodule.subset_span (Or.inr (Set.mem_singleton _)))
    have ha_not : a ∉ (ℝ ∙ d) := fun hm ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
      have ht0 : t = 0 := by
        have h0 : ⟪a, d⟫ = t * ⟪d, d⟫ := by rw [← ht, real_inner_smul_left]
        have hd1 : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd_norm, one_pow]
        rw [hda, hd1, mul_one] at h0
        exact h0.symm
      rw [ht0, zero_smul] at ht
      exact ha_ne ht.symm
    have hb_not : b ∉ (ℝ ∙ d) := fun hm ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
      have ht0 : t = 0 := by
        have h0 : ⟪b, d⟫ = t * ⟪d, d⟫ := by rw [← ht, real_inner_smul_left]
        have hd1 : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd_norm, one_pow]
        rw [hdb, hd1, mul_one] at h0
        exact h0.symm
      rw [ht0, zero_smul] at ht
      exact hb_ne ht.symm
    refine P.induce_reachable_of_line_sep_three s₁.1 d hd_norm (fun s hs ↦ ?_) ha_not hb_not
    rw [Finset.mem_singleton.mp hs, sub_self]
    exact (ℝ ∙ d).zero_mem
  · obtain ⟨s₁, s₂, hs₁₂, rfl⟩ := Finset.card_eq_two.mp h2
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hs_pos : 0 < ‖s₂.1 - s₁.1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hs₁₂.symm))
    let d : Euc 3 := ‖s₂.1 - s₁.1‖⁻¹ • (s₂.1 - s₁.1)
    have hd_norm : ‖d‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs_pos.ne']
    have hspan_eq : (ℝ ∙ d) = (ℝ ∙ (s₂.1 - s₁.1)) := by
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_singleton_le_iff_mem]
        have heq : s₂.1 - s₁.1 = ‖s₂.1 - s₁.1‖ • d := (smul_inv_smul₀ hs_pos.ne' _).symm
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hS_line (s : P.Vertex) (hs : s ∈ ({s₁, s₂} : Finset P.Vertex)) :
        s.1 - s₁.1 ∈ (ℝ ∙ d) := by
      rw [hspan_eq]
      rcases Finset.mem_insert.mp hs with rfl | hs₂
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [Finset.mem_singleton.mp hs₂]; exact Submodule.mem_span_singleton_self _
    have hu_not : u.1.1 - s₁.1 ∉ (ℝ ∙ d) := by
      rw [hspan_eq]
      exact P.sub_notMem_span_sub_of_ne hs₁₂
        (fun h ↦ u.2 (Finset.mem_insert.mpr (Or.inl h)))
        (fun h ↦ u.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    have hv_not : v.1.1 - s₁.1 ∉ (ℝ ∙ d) := by
      rw [hspan_eq]
      exact P.sub_notMem_span_sub_of_ne hs₁₂
        (fun h ↦ v.2 (Finset.mem_insert.mpr (Or.inl h)))
        (fun h ↦ v.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    exact P.induce_reachable_of_line_sep_three s₁.1 d hd_norm hS_line hu_not hv_not

end ConvexPolytope

/-- **Theorem (`thm_Steinitz_geometric`, Geometric Direction of Steinitz's Theorem)**:
for every full-dimensional convex $3$-polytope `P : ConvexPolytope 3`, its $1$-skeleton
`P.oneSkeleton` simultaneously admits a closed non-crossing planar Schlegel embedding into
`Euc 2` (distinct edges meeting at most at shared vertex images) and is $3$-connected
(`P.oneSkeleton.IsThreeConnected`). -/
theorem thm_Steinitz_geometric (P : ConvexPolytope 3) :
    (Topology.IsClosedEmbedding (schlegelEmbedding P (le_refl 3) : P.skeletonSet → Euc 2) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : P.Vertex⦄
        (hadj₁ : P.oneSkeleton.Adj u₁ v₁) (hadj₂ : P.oneSkeleton.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
        schlegelEdgeSet P (le_refl 3) hadj₁ ∩ schlegelEdgeSet P (le_refl 3) hadj₂ ⊆
          (schlegelVertexEmbedding P (le_refl 3) '' ({u₁, v₁} : Set P.Vertex)) ∩
            (schlegelVertexEmbedding P (le_refl 3) '' ({u₂, v₂} : Set P.Vertex))) ∧
    P.oneSkeleton.IsThreeConnected :=
  ⟨lem_G_hyperplane_embedding P (le_refl 3), P.oneSkeleton_isThreeConnected⟩

end RoughRicciPolytopes

end
