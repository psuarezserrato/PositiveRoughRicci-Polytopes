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

public import RoughRicciPolytopes.Midsphere3.DualCapsAndSandwich
public import RoughRicciPolytopes.SphereCD.CircleCD

/-!
# Canonical Bipyramids $B_q$, Stacked Antiprisms $A_L$, and Universal $K_{\mathrm{RW}}$ Bounds

This module formalizes Example `ex:canonical-bipyramid-and-antiprism`
(`AlexandrovSpectralPolytopes-2026.tex` L1182–1225), establishing sharpness of both hypotheses
(bounded vertex degree $\delta_{\max} \le \delta_0$ and bounded canonical circumradius
$R_{\mathrm{can}} \le R_0$ with quasi-uniformity) in Part (3) of
`thm_3d_canonical_spectral_sandwich`:

1. **Universal Resistance Lower Bound for $K_{\mathrm{RW}}$
   (`spectralGapRW_ge_inv_edges_mul_combDiam`, L1214–1221)**:
   for every full-dimensional convex $d$-polytope `P : ConvexPolytope d` (`1 ≤ d`), shortest-path
   Cauchy–Schwarz telescoping yields
   $$\gamma\bigl(K_{\mathrm{RW}}(P)\bigr) \ge \frac{1}{|E(P)|\,\Delta(P)}
     \ge \frac{2}{\delta_{\max}(P)\,|V(P)|^2}.$$
2. **Unbounded-Degree Canonical Bipyramids $B_q$ (`canonicalBipyramid`, $q \ge 4$, L1185–1207)**:
   $N_V = q + 2$, $|E| = 3q$, $|F| = 2q$, $\delta_{\max} = q$, $r_{\mathrm{eq}} = \sec(\pi / q)$,
   $z_q = \csc(\pi / q) = R_{\mathrm{can}}$, unit-midsphere canonical realization
   `canonicalBipyramid_midsphere` (`HasEdgeSegmentTangency`), exact $K_{\mathrm{RW}}(B_q)$ spectrum
   $\{1, 0, -1/2, \frac{1}{2}\cos(2\pi r / q)\}_{r=1}^{q-1}$ and spectral gap
   $\gamma(K_{\mathrm{RW}}(B_q)) = 1 - \frac{1}{2}\cos(2\pi / q) > 1 / 2$
   (`canonicalBipyramid_spectrum`), contrasted with the conforming $P_1$ sandwich
   $\sin^2(\pi / q) \le \lambda_1^{P_1, \mathrm{can}}(B_q) \le
   \frac{6\sin^2(\pi / q)}{1 + \sin^2(\pi / q)}$
   (`canonicalBipyramid_p1_gap_theta`).
3. **Bounded-Degree Stacked Triangular Antiprisms $A_L$
   (`stackedAntiprism`, $L \ge 3$, L1209–1223)**:
   $N_V = 3L$, $|E| = 9L - 6$, $|F| = 6L - 4$, $\Delta = L - 1$, $\delta_{\max} = 6$, and two-sided
   scaling $\frac{1}{3 N_V^2} \le \gamma(K_{\mathrm{RW}}(A_L)) \le \frac{4}{L^2 - L + 2}$
   (`stackedAntiprism_rw_gap_theta`), establishing
   $\gamma(K_{\mathrm{RW}}(A_L)) = \Theta(N_V^{-2})$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace Matrix
open scoped Classical BigOperators RealInnerProductSpace Topology Sym2

namespace RoughRicciPolytopes

@[simp]
private lemma vec3_val_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl

@[simp]
private lemma vec3_val_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

-- tier: T0
private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-! ### 0. Tracked Arithmetic & Algebraic Helper Lemmas (`tier: T0`) -/

-- tier: T0
theorem v3_bipyramid_edges_pos {q : ℕ} (hq : 3 ≤ q) : 9 ≤ 3 * q :=
  by
  have h1 : 3 ≤ q := hq
  linarith

-- tier: T0
theorem v3_bipyramid_euler (q : ℤ) : (q + 2) - 3 * q + 2 * q = 2 :=
  by
      ring

-- tier: T0
theorem v3_bipyramid_rw_gap_gt_half {c : ℝ} (hc : c < 1) :
    (1 : ℝ) / 2 < 1 - (1 / 2) * c :=
  by
  linarith

-- tier: T0
theorem v3_bipyramid_rw_gap_pos {c : ℝ} (hc : c ≤ 1) : (1 : ℝ) / 2 ≤ 1 - c / 2 :=
  by
  linarith

-- tier: T0
theorem v3_bipyramid_rayleigh_trig_alg {s c : ℝ}
    (hs : s ≠ 0) (hc : c ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) :
    (s / c + c / s) ^ 2 - (s / c) ^ 2 = 2 + (c / s) ^ 2 ∧
      6 / (2 + (c / s) ^ 2) = 6 * s ^ 2 / (1 + s ^ 2) := by
  refine ⟨?_, ?_⟩
  · field_simp [hs, hc]
    ring
  · have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    have hs1 : 1 + s ^ 2 ≠ 0 := by positivity
    have hden : 2 + (c / s) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden hs1, div_pow, hc2]
    field_simp [hs]
    ring

-- tier: T0
theorem v3_antiprism_edges_pos {L : ℝ} (hL : 3 ≤ L) : 0 < 9 * L - 6 :=
  by
  linarith

-- tier: T0
theorem v3_antiprism_euler (L : ℤ) : (3 * L) - (9 * L - 6) + (6 * L - 4) = 2 :=
  by
  omega

-- tier: T0
theorem v3_antiprism_quad_denom_pos (L : ℝ) (hL : 3 ≤ L) :
    0 < L ^ 2 - L + 2 :=
  by
  nlinarith

-- tier: T0
theorem v3_antiprism_f_count_pos {L : ℕ} (hL : 3 ≤ L) : 14 ≤ 6 * L - 4 := by
  omega

/-! ### 1. Universal Resistance Lower Bound on $\gamma(K_{\mathrm{RW}}(P))$ (`L1214–1221`) -/

section UniversalResistanceLowerBound

private def walkStepSqSum {V : Type*} {G : SimpleGraph V} (f : V → ℝ) :
    ∀ {x y : V}, G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, @SimpleGraph.Walk.cons _ _ _ z _ _ q => (f x - f z) ^ 2 + walkStepSqSum f q

private lemma walk_diff_sq_le_length_mul {V : Type*} {G : SimpleGraph V} (f : V → ℝ) :
    ∀ {x y : V} (w : G.Walk x y),
      (f x - f y) ^ 2 ≤ (w.length : ℝ) * walkStepSqSum f w := by
  intro x y w
  induction w with
  | nil => simp [walkStepSqSum]
  | @cons u z v _ q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkStepSqSum]
    cases q with
    | nil => simp [walkStepSqSum]
    | @cons _ w₂ _ hadj₂ q₂ =>
      set k : ℕ := (SimpleGraph.Walk.cons hadj₂ q₂).length
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by simp [k])
      set a : ℝ := f u - f z
      set b : ℝ := f z - f v
      set S : ℝ := walkStepSqSum f (SimpleGraph.Walk.cons hadj₂ q₂)
      have hab : f u - f v = a + b := by dsimp [a, b]; ring
      rw [hab]
      have hmul : 0 ≤ (k : ℝ) * (((k : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2) := by
        have hid : (k : ℝ) * (((k : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2) =
            ((k : ℝ) + 1) * ((k : ℝ) * S - b ^ 2) + ((k : ℝ) * a - b) ^ 2 := by ring
        rw [hid]
        have h1 : 0 ≤ (k : ℝ) * S - b ^ 2 := sub_nonneg.mpr ih
        nlinarith [sq_nonneg ((k : ℝ) * a - b)]
      have hsub_nn : 0 ≤ ((k : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2 :=
        nonneg_of_mul_nonneg_right hmul hk_pos
      linarith

private lemma mem_support_of_mem_walk_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) {e : Sym2 V}, e ∈ w.edges → ∀ v ∈ e, v ∈ w.support := by
  intro x y w
  induction w with
  | nil => simp
  | @cons u z v _ q ih =>
    intro e he w₀ hw₀
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he_q
    · rcases Sym2.mem_iff.mp hw₀ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (q.start_mem_support)
    · exact Or.inr (ih he_q w₀ hw₀)

private def edgeDiffSq {V : Type*} (f : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (f a - f b) ^ 2, fun a b ↦ by ring⟩ e

private lemma edgeDiffSq_nonneg {V : Type*} (f : V → ℝ) (e : Sym2 V) :
    0 ≤ edgeDiffSq f e := by
  induction e using Sym2.ind with
  | _ a b => exact sq_nonneg (f a - f b)

private lemma isPath_walkStepSqSum_eq_sum_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (f : V → ℝ) :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath →
      walkStepSqSum f p =
        ∑ e ∈ G.edgeFinset, if e ∈ p.edges then edgeDiffSq f e else 0 := by
  intro x y p hp
  induction p with
  | nil => simp [walkStepSqSum]
  | @cons u z v hadj q ih =>
    have hnodup := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have hu_not : u ∉ q.support := hnodup.1
    have hq_path : q.IsPath := hp.of_cons
    have he_not_q : s(u, z) ∉ q.edges := fun hm ↦
      hu_not (mem_support_of_mem_walk_edges q hm u (Sym2.mem_mk_left u z))
    have he_in_G : s(u, z) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    simp only [walkStepSqSum, ih hq_path, SimpleGraph.Walk.edges_cons, List.mem_cons]
    have hsplit : ∀ e ∈ G.edgeFinset,
        (if e = s(u, z) ∨ e ∈ q.edges then edgeDiffSq f e else 0) =
          (if e = s(u, z) then edgeDiffSq f e else 0) +
            (if e ∈ q.edges then edgeDiffSq f e else 0) := by
      intro e _
      by_cases h1 : e = s(u, z)
      · subst h1; simp [he_not_q]
      · simp [h1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [he_in_G, ↓reduceIte]
    rfl

private lemma two_mul_sum_edgeFinset_edgeDiffSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    2 * (∑ e ∈ G.edgeFinset, edgeDiffSq f e) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (f u - f v) ^ 2 := by
  let vOrd : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F_ord : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ := fun i j ↦
    if G.Adj (vOrd.symm i) (vOrd.symm j) then (f (vOrd.symm i) - f (vOrd.symm j)) ^ 2 else 0
  have hsym : ∀ i j, F_ord i j = F_ord j i := fun i j ↦ by
    dsimp only [F_ord]
    by_cases h : G.Adj (vOrd.symm i) (vOrd.symm j)
    · have h' : G.Adj (vOrd.symm j) (vOrd.symm i) := h.symm
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬ G.Adj (vOrd.symm j) (vOrd.symm i) := fun hji ↦ h hji.symm
      simp [h, h']
  have hdiag : ∀ i, F_ord i i = 0 := fun i ↦ by
    simp [F_ord]
  have hdouble : (∑ i, ∑ j, F_ord i j) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (f u - f v) ^ 2 := by
    rw [← vOrd.sum_comp (fun i ↦ ∑ j, F_ord i j)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← vOrd.sum_comp (fun j ↦ F_ord (vOrd u) j)]
    dsimp only [F_ord]
    simp_rw [vOrd.symm_apply_apply]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [SimpleGraph.mem_neighborFinset]
  have hhalf := sum_lt_eq_half_double_sum F_ord hsym hdiag
  let S_lt : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ G.Adj (vOrd.symm p.1) (vOrd.symm p.2)
  have hlt_eq_S : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), F_ord i j) =
      ∑ p ∈ S_lt, (f (vOrd.symm p.1) - f (vOrd.symm p.2)) ^ 2 := by
    have h1 : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), F_ord i j) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ p.1 < p.2),
          F_ord p.1 p.2 := by
      simp_rw [Finset.sum_filter]
      exact (Fintype.sum_prod_type fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦
        if p.1 < p.2 then F_ord p.1 p.2 else 0).symm
    rw [h1]
    dsimp only [F_ord, S_lt]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp
  have hbij_edge : (∑ p ∈ S_lt, (f (vOrd.symm p.1) - f (vOrd.symm p.2)) ^ 2) =
      ∑ e ∈ G.edgeFinset, edgeDiffSq f e := by
    refine Finset.sum_bij (fun p _ ↦ s(vOrd.symm p.1, vOrd.symm p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2.1
      have hlt₂ := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (vOrd.symm.injective h1) (vOrd.symm.injective h2)
      · exfalso
        have he1 := vOrd.symm.injective h1
        have he2 := vOrd.symm.injective h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        have hne_i : vOrd a ≠ vOrd b := fun h ↦ hadj.ne (vOrd.injective h)
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · refine ⟨(vOrd a, vOrd b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, ?_⟩
          · simpa using hadj
          · simp
        · refine ⟨(vOrd b, vOrd a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, ?_⟩, ?_⟩
          · simpa using hadj.symm
          · simp [Sym2.eq_swap]
    · intro _ _; rfl
  rw [← hbij_edge, ← hlt_eq_S, hhalf, ← hdouble]
  ring

private lemma discreteVar_eq_half_double_sum {d : ℕ} (P : ConvexPolytope d)
    {π : P.Vertex → ℝ} (hπ_sum : ∑ x : P.Vertex, π x = 1) (f : P.Vertex → ℝ) :
    discreteVar P π f =
      (1 / 2 : ℝ) * ∑ x : P.Vertex, ∑ y : P.Vertex, π x * π y * (f x - f y) ^ 2 := by
  set μ := discreteMean P π f
  have hmean_sub : ∑ x : P.Vertex, π x * (f x - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    dsimp [μ, discreteMean]
    have h1 : (∑ x : P.Vertex, π x * f x) = ∑ x : P.Vertex, f x * π x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hexp : ∀ x y : P.Vertex,
      π x * π y * (f x - f y) ^ 2 =
        π y * ((f x - μ) ^ 2 * π x) -
          2 * (π x * (f x - μ)) * (π y * (f y - μ)) +
          π x * ((f y - μ) ^ 2 * π y) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ x : P.Vertex, ∑ y : P.Vertex, π y * ((f x - μ) ^ 2 * π x)) =
      discreteVar P π f := by
    unfold discreteVar
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, hπ_sum, one_mul]
  have ht3 : (∑ x : P.Vertex, ∑ y : P.Vertex, π x * ((f y - μ) ^ 2 * π y)) =
      discreteVar P π f := by
    rw [Finset.sum_comm]
    unfold discreteVar
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, hπ_sum, one_mul]
  have ht2 : (∑ x : P.Vertex, ∑ y : P.Vertex,
      2 * (π x * (f x - μ)) * (π y * (f y - μ))) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← Finset.mul_sum, hmean_sub, mul_zero]
  rw [ht1, ht2, ht3]
  ring

/-- **Universal Resistance Lower Bound for $K_{\mathrm{RW}}$
(`spectralGapRW_ge_inv_edges_mul_combDiam`, `AlexandrovSpectralPolytopes-2026.tex` L1214–1221)**:
for every full-dimensional convex $d$-polytope `P : ConvexPolytope d` (`1 ≤ d`),
$$\gamma\bigl(K_{\mathrm{RW}}(P)\bigr)
  \ge \frac{1}{|E(P)|\,\Delta(P)}
  \ge \frac{2}{\delta_{\max}(P)\,|V(P)|^2}.$$ -/
theorem spectralGapRW_ge_inv_edges_mul_combDiam {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    0 < P.combDiam ∧
    P.combDiam + 1 ≤ Fintype.card P.Vertex ∧
    2 * P.oneSkeleton.edgeFinset.card ≤ P.oneSkeleton.maxDegree * Fintype.card P.Vertex ∧
    1 / ((P.oneSkeleton.edgeFinset.card : ℝ) * (P.combDiam : ℝ)) ≤ spectralGapRW P ∧
    2 / ((P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) ^ 2) ≤ spectralGapRW P := by
  have hconn : P.oneSkeleton.Connected := P.oneSkeleton_connected
  have hcard2 : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hediam_ne_top : P.oneSkeleton.ediam ≠ ⊤ :=
    P.oneSkeleton.connected_iff_ediam_ne_top.mp hconn
  have hE_pos_nat : 0 < P.oneSkeleton.edgeFinset.card := oneSkeleton_edgeFinset_card_pos P hd
  have hE_pos : 0 < (P.oneSkeleton.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE_pos_nat
  -- 1. `0 < P.combDiam` and `P.combDiam + 1 ≤ |V(P)|`:
  have hdiam_pos_nat : 0 < P.combDiam := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    have hw_pos : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    have hd_pos : 0 < P.oneSkeleton.dist u v := hw ▸ hw_pos
    exact lt_of_lt_of_le hd_pos (SimpleGraph.dist_le_diam hediam_ne_top)
  have hdiam_lt_V : P.combDiam + 1 ≤ Fintype.card P.Vertex := by
    obtain ⟨u, v, huv⟩ := P.oneSkeleton.exists_dist_eq_diam
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    set p := w.bypass
    have hp_path : p.IsPath := w.bypass_isPath
    have hp_le : p.length ≤ w.length := w.length_bypass_le_length
    have hge : P.combDiam ≤ p.length := by
      rw [ConvexPolytope.combDiam, ← huv]
      exact SimpleGraph.dist_le p
    have heq_len : p.length = P.combDiam := le_antisymm (hp_le.trans_eq (hw.trans huv)) hge
    have hsup_card : p.support.toFinset.card = p.support.length :=
      List.toFinset_card_of_nodup hp_path.support_nodup
    have hle_univ : p.support.toFinset.card ≤ Fintype.card P.Vertex :=
      p.support.toFinset.card_le_univ
    rw [SimpleGraph.Walk.length_support] at hsup_card
    omega
  -- 2. `2 * |E| ≤ maxDegree * |V|`:
  have h2E_le_deg :
      2 * P.oneSkeleton.edgeFinset.card ≤ P.oneSkeleton.maxDegree * Fintype.card P.Vertex := by
    rw [← P.oneSkeleton.sum_degrees_eq_twice_card_edges]
    calc ∑ v : P.Vertex, P.oneSkeleton.degree v
        ≤ ∑ _v : P.Vertex, P.oneSkeleton.maxDegree :=
          Finset.sum_le_sum fun v _ ↦ P.oneSkeleton.degree_le_maxDegree v
      _ = P.oneSkeleton.maxDegree * Fintype.card P.Vertex := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- 3. Shortest-path Rayleigh bound `1 / (|E| * Δ) ≤ spectralGapRW P`:
  have hdiam_pos : 0 < (P.combDiam : ℝ) := Nat.cast_pos.mpr hdiam_pos_nat
  obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ := simpleRandomWalk_reversible_spec P hd
  let p_xy (x y : P.Vertex) : P.oneSkeleton.Walk x y :=
    (Classical.choose (hconn.exists_walk_length_eq_dist x y)).bypass
  have hp_path : ∀ x y : P.Vertex, (p_xy x y).IsPath :=
    fun x y ↦ SimpleGraph.Walk.bypass_isPath _
  have hp_len : ∀ x y : P.Vertex, ((p_xy x y).length : ℝ) ≤ (P.combDiam : ℝ) := fun x y ↦ by
    have h1 : (p_xy x y).length ≤
        (Classical.choose (hconn.exists_walk_length_eq_dist x y)).length :=
      SimpleGraph.Walk.length_bypass_le_length _
    have h2 : (Classical.choose (hconn.exists_walk_length_eq_dist x y)).length =
        P.oneSkeleton.dist x y :=
      Classical.choose_spec (hconn.exists_walk_length_eq_dist x y)
    have h3 : P.oneSkeleton.dist x y ≤ P.combDiam :=
      SimpleGraph.dist_le_diam hediam_ne_top
    exact_mod_cast (h1.trans_eq h2).trans h3
  have hgap_lb1 : 1 / ((P.oneSkeleton.edgeFinset.card : ℝ) * (P.combDiam : ℝ)) ≤
      spectralGapRW P := by
    refine le_csInf (graphRayleighSet_nonempty P hd (conductanceRW P) hstat_pos hstat_sum) ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    rw [div_le_div_iff₀ (mul_pos hE_pos hdiam_pos) hvar_pos, one_mul]
    have hpair : ∀ x y : P.Vertex,
        (f x - f y) ^ 2 ≤
          (P.combDiam : ℝ) *
            ∑ e ∈ P.oneSkeleton.edgeFinset,
              if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0 := fun x y ↦ by
      calc (f x - f y) ^ 2
          ≤ ((p_xy x y).length : ℝ) * walkStepSqSum f (p_xy x y) :=
            walk_diff_sq_le_length_mul f (p_xy x y)
        _ ≤ (P.combDiam : ℝ) * walkStepSqSum f (p_xy x y) := by
            refine mul_le_mul_of_nonneg_right (hp_len x y) ?_
            rw [isPath_walkStepSqSum_eq_sum_edgeFinset f (p_xy x y) (hp_path x y)]
            exact Finset.sum_nonneg fun e _ ↦ by
              split_ifs
              · exact edgeDiffSq_nonneg f e
              · norm_num
        _ = (P.combDiam : ℝ) *
              ∑ e ∈ P.oneSkeleton.edgeFinset,
                if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0 := by
            rw [isPath_walkStepSqSum_eq_sum_edgeFinset f (p_xy x y) (hp_path x y)]
    have hvar_le : discreteVar P (stationaryRW P) f ≤
        (1 / 2 : ℝ) * (P.combDiam : ℝ) * ∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e := by
      rw [discreteVar_eq_half_double_sum P hstat_sum f]
      have hsum1 : (∑ x : P.Vertex, ∑ y : P.Vertex,
            stationaryRW P x * stationaryRW P y * (f x - f y) ^ 2) ≤
          ∑ x : P.Vertex, ∑ y : P.Vertex,
            stationaryRW P x * stationaryRW P y *
              ((P.combDiam : ℝ) *
                ∑ e ∈ P.oneSkeleton.edgeFinset,
                  if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hpair x y)
            (mul_nonneg (hstat_pos x).le (hstat_pos y).le)
      have hswap : (∑ x : P.Vertex, ∑ y : P.Vertex,
            stationaryRW P x * stationaryRW P y *
              ((P.combDiam : ℝ) *
                ∑ e ∈ P.oneSkeleton.edgeFinset,
                  if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0)) =
          (P.combDiam : ℝ) *
            ∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e *
              (∑ x : P.Vertex, ∑ y : P.Vertex,
                if e ∈ (p_xy x y).edges then stationaryRW P x * stationaryRW P y else 0) := by
        simp_rw [← mul_assoc, mul_comm _ (P.combDiam : ℝ), mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hstep2 : (∑ y : P.Vertex, ∑ x : P.Vertex, ∑ e ∈ P.oneSkeleton.edgeFinset,
              stationaryRW P x * stationaryRW P y *
                (if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0)) =
            ∑ e ∈ P.oneSkeleton.edgeFinset, ∑ y : P.Vertex, ∑ x : P.Vertex,
              stationaryRW P x * stationaryRW P y *
                (if e ∈ (p_xy x y).edges then edgeDiffSq f e else 0) := by
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := P.oneSkeleton.edgeFinset)]
        rw [hstep2]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      have hedge_prob_le1 : ∀ e ∈ P.oneSkeleton.edgeFinset,
          (∑ x : P.Vertex, ∑ y : P.Vertex,
            if e ∈ (p_xy x y).edges then stationaryRW P x * stationaryRW P y else 0) ≤ 1 := by
        intro e _
        calc (∑ x : P.Vertex, ∑ y : P.Vertex,
              if e ∈ (p_xy x y).edges then stationaryRW P x * stationaryRW P y else 0)
            ≤ ∑ x : P.Vertex, ∑ y : P.Vertex, stationaryRW P x * stationaryRW P y :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (hstat_pos x).le (hstat_pos y).le
          _ = (∑ x : P.Vertex, stationaryRW P x) * (∑ y : P.Vertex, stationaryRW P y) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 1 := by rw [hstat_sum, mul_one]
      have hsum2 : (∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e *
            (∑ x : P.Vertex, ∑ y : P.Vertex,
              if e ∈ (p_xy x y).edges then stationaryRW P x * stationaryRW P y else 0)) ≤
          ∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e :=
        Finset.sum_le_sum fun e he ↦
          mul_le_of_le_one_right (edgeDiffSq_nonneg f e) (hedge_prob_le1 e he)
      have htot := hsum1.trans (hswap.trans_le (mul_le_mul_of_nonneg_left hsum2 hdiam_pos.le))
      linarith
    -- Express `graphDirichletForm P (conductanceRW P) f`:
    have hdir_eq : graphDirichletForm P (conductanceRW P) f =
        (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) *
          ∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e := by
      unfold graphDirichletForm
      have hu_eq : ∀ u : P.Vertex,
          (∑ v ∈ P.oneSkeleton.neighborFinset u, conductanceRW P u v * (f u - f v) ^ 2) =
          (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) *
            ∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := fun u ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
        simp [conductanceRW, hadj]
      simp_rw [hu_eq, ← Finset.mul_sum,
        ← two_mul_sum_edgeFinset_edgeDiffSq P.oneSkeleton f]
      ring
    rw [hdir_eq]
    have hprod_eq : (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) *
        (∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e) *
        ((P.oneSkeleton.edgeFinset.card : ℝ) * (P.combDiam : ℝ)) =
        (1 / 2 : ℝ) * (P.combDiam : ℝ) * ∑ e ∈ P.oneSkeleton.edgeFinset, edgeDiffSq f e := by
      field_simp [hE_pos.ne']
    linarith
  -- 4. Deduce `2 / (maxDegree * |V|^2) ≤ 1 / (|E| * Δ) ≤ spectralGapRW P`:
  have hmaxDeg_pos : 0 < (P.oneSkeleton.maxDegree : ℝ) := by
    obtain ⟨u₀⟩ := P.vertex_nonempty hd
    exact Nat.cast_pos.mpr
      (lt_of_lt_of_le (oneSkeleton_degree_pos P hd u₀) (P.oneSkeleton.degree_le_maxDegree u₀))
  have hV_pos : 0 < (Fintype.card P.Vertex : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_denom : 2 * ((P.oneSkeleton.edgeFinset.card : ℝ) * (P.combDiam : ℝ)) ≤
      (P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) ^ 2 := by
    have h1 : 2 * (P.oneSkeleton.edgeFinset.card : ℝ) ≤
        (P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) := by
      exact_mod_cast h2E_le_deg
    have h2 : (P.combDiam : ℝ) ≤ (Fintype.card P.Vertex : ℝ) := by
      exact_mod_cast (by omega : P.combDiam ≤ Fintype.card P.Vertex)
    calc 2 * ((P.oneSkeleton.edgeFinset.card : ℝ) * (P.combDiam : ℝ))
        = (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) * (P.combDiam : ℝ) := by ring
      _ ≤ ((P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ)) *
            (Fintype.card P.Vertex : ℝ) :=
          mul_le_mul h1 h2 hdiam_pos.le (mul_nonneg hmaxDeg_pos.le hV_pos.le)
      _ = (P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) ^ 2 := by ring
  have hgap_lb2 :
      2 / ((P.oneSkeleton.maxDegree : ℝ) * (Fintype.card P.Vertex : ℝ) ^ 2) ≤ spectralGapRW P := by
    refine le_trans ?_ hgap_lb1
    rw [div_le_div_iff₀ (mul_pos hmaxDeg_pos (sq_pos_of_pos hV_pos)) (mul_pos hE_pos hdiam_pos)]
    linarith
  exact ⟨hdiam_pos_nat, hdiam_lt_V, h2E_le_deg, hgap_lb1, hgap_lb2⟩

end UniversalResistanceLowerBound

/-! ### 2. Reusable Star-Triangulated $3$-Polytope Face-Lattice Engine -/

section SupportTriangulatedPolytope3

def eucCross3 (a b : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Supporting-hyperplane specification for constructing an explicit simplicial $3$-polytope whose
vertices, edges, and triangular facets match a prescribed combinatorial triangulation `(Vert, Tri)`
around `0 ∈ interior`. -/
structure SupportTriData3 (Vert Tri : Type) [Fintype Vert] [DecidableEq Vert]
    [Fintype Tri] [DecidableEq Tri] where
  vert_nonempty : Nonempty Vert
  tri_nonempty : Nonempty Tri
  pos : Vert → Euc 3
  pos_inj : Function.Injective pos
  tri : Tri → Fin 3 → Vert
  tri_inj : ∀ t : Tri, Function.Injective (tri t)
  tri_set_inj : ∀ {t₁ t₂ : Tri},
    (∀ i : Fin 3, ∃ j : Fin 3, tri t₂ j = tri t₁ i) → t₁ = t₂
  vert_surj : ∀ v : Vert, ∃ (t : Tri) (i : Fin 3), tri t i = v
  exists_tri_avoid : ∀ {u v : Vert}, u ≠ v →
    ∃ (t : Tri) (i : Fin 3), tri t i = v ∧ ∀ j : Fin 3, tri t j ≠ u
  normal : Tri → Euc 3
  zero_mem_conv : (0 : Euc 3) ∈ convexHull ℝ (Set.range pos)
  inner_on_tri : ∀ (t : Tri) (i : Fin 3), ⟪normal t, pos (tri t i)⟫ = 1
  inner_lt_off_tri : ∀ (t : Tri) (v : Vert), (∀ i : Fin 3, tri t i ≠ v) → ⟪normal t, pos v⟫ < 1
  cross_ne_zero : ∀ t : Tri,
    eucCross3 (pos (tri t 1) - pos (tri t 0)) (pos (tri t 2) - pos (tri t 0)) ≠ 0
  halfspace_subset_conv :
    ∀ x : Euc 3, (∀ t : Tri, ⟪normal t, x⟫ ≤ 1) → x ∈ convexHull ℝ (Set.range pos)
  edge_twin :
    ∀ {u v : Vert}, u ≠ v →
      (∃ (t : Tri) (i j : Fin 3), i ≠ j ∧ tri t i = u ∧ tri t j = v) →
      ∃ t₁ t₂ : Tri,
        (∃ i₁ j₁ : Fin 3, tri t₁ i₁ = u ∧ tri t₁ j₁ = v) ∧
        (∃ i₂ j₂ : Fin 3, tri t₂ i₂ = u ∧ tri t₂ j₂ = v) ∧
        ∀ w : Vert, (∃ a : Fin 3, tri t₁ a = w) → (∃ b : Fin 3, tri t₂ b = w) → w = u ∨ w = v

def SupportTriData3.gauge {Vert Tri : Type} [Fintype Vert] [DecidableEq Vert]
    [Fintype Tri] [DecidableEq Tri] (D : SupportTriData3 Vert Tri) (x : Euc 3) : ℝ :=
  @Finset.sup' _ _ _ (Finset.univ : Finset Tri) (@Finset.univ_nonempty _ _ D.tri_nonempty)
    (fun t ↦ ⟪D.normal t, x⟫)

private lemma SupportTriData3.carrier_and_interior {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri) :
    let S : Set (Euc 3) := convexHull ℝ ((Finset.univ.image D.pos : Finset (Euc 3)) : Set (Euc 3))
    S = convexHull ℝ (Set.range D.pos) ∧
    S = {x : Euc 3 | D.gauge x ≤ 1} ∧
    Continuous D.gauge ∧
    D.gauge 0 = 0 ∧
    (0 : Euc 3) ∈ interior S := by
  have := D.vert_nonempty
  have := D.tri_nonempty
  intro S
  have himg : ((Finset.univ.image D.pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range D.pos := by
    simp
  have hS_range : S = convexHull ℝ (Set.range D.pos) := congrArg (convexHull ℝ) himg
  have hin_le1 : ∀ (t : Tri) (v : Vert), ⟪D.normal t, D.pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, D.tri t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (D.inner_on_tri t i).le
    · push Not at hex; exact (D.inner_lt_off_tri t v hex).le
  have hcont : Continuous D.gauge := by
    unfold SupportTriData3.gauge
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ ↦
      continuous_const.inner continuous_id'
  have hg0 : D.gauge 0 = 0 := by
    unfold SupportTriData3.gauge
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro t _; simp
    · obtain ⟨t₀⟩ := D.tri_nonempty
      have hle := Finset.le_sup' (fun t : Tri ↦ ⟪D.normal t, (0 : Euc 3)⟫) (Finset.mem_univ t₀)
      rwa [inner_zero_right] at hle
  have hsublin : ∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      D.gauge (a • x + b • y) ≤ a * D.gauge x + b * D.gauge y := by
    intro x y a b ha hb
    unfold SupportTriData3.gauge
    rw [Finset.sup'_le_iff]
    intro t _
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun u : Tri ↦ ⟪D.normal u, x⟫) (Finset.mem_univ t)) ha)
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun u : Tri ↦ ⟪D.normal u, y⟫) (Finset.mem_univ t)) hb)
  have hS_gauge : S = {x : Euc 3 | D.gauge x ≤ 1} := by
    rw [hS_range]
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩
        unfold SupportTriData3.gauge
        rw [Set.mem_ofPred, Finset.sup'_le_iff]
        exact fun t _ ↦ hin_le1 t v
      · intro x hx y hy a b ha hb hab
        calc D.gauge (a • x + b • y)
            ≤ a * D.gauge x + b * D.gauge y := hsublin x y ha hb
          _ ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = 1 := by linarith
    · intro x hx
      refine D.halfspace_subset_conv x fun t ↦ ?_
      have hle : ⟪D.normal t, x⟫ ≤ D.gauge x :=
        Finset.le_sup' (fun u : Tri ↦ ⟪D.normal u, x⟫) (Finset.mem_univ t)
      exact hle.trans hx
  have h0_int : (0 : Euc 3) ∈ interior S := by
    rw [mem_interior]
    refine ⟨{x : Euc 3 | D.gauge x < 1}, ?_, isOpen_lt hcont continuous_const, ?_⟩
    · intro x hx; rw [hS_gauge]; exact le_of_lt (show D.gauge x < 1 from hx)
    · show D.gauge 0 < 1; rw [hg0]; exact zero_lt_one
  exact ⟨hS_range, hS_gauge, hcont, hg0, h0_int⟩

def SupportTriData3.toPolytope {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri) : ConvexPolytope 3 where
  carrier := convexHull ℝ ((Finset.univ.image D.pos : Finset (Euc 3)) : Set (Euc 3))
  pts := Finset.univ.image D.pos
  carrier_eq_convexHull := rfl
  interior_nonempty := by exact ⟨0, D.carrier_and_interior.2.2.2.2⟩

private lemma SupportTriData3.vertices_and_equiv {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri) :
    let P := D.toPolytope
    P.vertices = Set.range D.pos ∧
    ∃ eV : Vert ≃ P.Vertex, ∀ v : Vert, (eV v).1 = D.pos v := by
  have := D.vert_nonempty
  have := D.tri_nonempty
  set P := D.toPolytope
  obtain ⟨hS_range, _, _, _, _⟩ := D.carrier_and_interior
  have hP_conv : P.carrier = convexHull ℝ (Set.range D.pos) := by
    rw [P.carrier_eq_convexHull]; exact hS_range
  have hin_le1 : ∀ (t : Tri) (v : Vert), ⟪D.normal t, D.pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, D.tri t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (D.inner_on_tri t i).le
    · push Not at hex; exact (D.inner_lt_off_tri t v hex).le
  have hverts_eq : P.vertices = Set.range D.pos := by
    apply Subset.antisymm
    · rw [ConvexPolytope.vertices, hP_conv]
      exact extremePoints_convexHull_subset
    · rintro _ ⟨v, rfl⟩
      change D.pos v ∈ P.carrier.extremePoints ℝ
      refine ⟨by rw [hP_conv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩, ?_⟩
      intro x hx y hy ⟨a, b, ha, hb, hab, heq⟩
      rw [hP_conv, convexHull_eq] at hx hy
      obtain ⟨ι₁, s₁, w₁, q₁, hw₁0, hw₁1, hq₁, rfl⟩ := hx
      obtain ⟨ι₂, s₂, w₂, q₂, hw₂0, hw₂1, hq₂, rfl⟩ := hy
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1,
        Finset.centerMass_eq_of_sum_1 _ _ hw₂1] at heq
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1]
      have hq₁_eq : ∀ m ∈ s₁, 0 < w₁ m → q₁ m = D.pos v := by
        intro m hm hwm
        obtain ⟨u, hu_eq⟩ := hq₁ m hm
        by_contra hne_q
        have huv : u ≠ v := fun h ↦ hne_q (hu_eq.symm.trans (congrArg D.pos h))
        obtain ⟨t, i, hti, hno_u⟩ := D.exists_tri_avoid huv
        have hlt_u : ⟪D.normal t, q₁ m⟫ < 1 := hu_eq ▸ D.inner_lt_off_tri t u hno_u
        have hlt_s1 : ⟪D.normal t, ∑ r ∈ s₁, w₁ r • q₁ r⟫ < 1 := by
          rw [inner_sum]
          have hlt := Finset.sum_lt_sum
            (f := fun r ↦ ⟪D.normal t, w₁ r • q₁ r⟫) (g := fun r ↦ w₁ r * 1)
            (fun r hr ↦ by
              obtain ⟨ur, hur⟩ := hq₁ r hr
              rw [inner_smul_right, ← hur]
              exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₁0 r hr))
            ⟨m, hm, by rw [inner_smul_right]; exact mul_lt_mul_of_pos_left hlt_u hwm⟩
          refine hlt.trans_eq ?_
          rw [← Finset.sum_mul, hw₁1, mul_one]
        have hle_s2 : ⟪D.normal t, ∑ r ∈ s₂, w₂ r • q₂ r⟫ ≤ 1 := by
          rw [inner_sum]
          calc ∑ r ∈ s₂, ⟪D.normal t, w₂ r • q₂ r⟫
              ≤ ∑ r ∈ s₂, w₂ r * 1 := Finset.sum_le_sum fun r hr ↦ by
                obtain ⟨ur, hur⟩ := hq₂ r hr
                rw [inner_smul_right, ← hur]
                exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₂0 r hr)
            _ = 1 := by rw [← Finset.sum_mul, hw₂1, mul_one]
        have hin_heq := congrArg (fun z ↦ ⟪D.normal t, z⟫) heq
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          ← hti, D.inner_on_tri t i] at hin_heq
        nlinarith
      calc ∑ m ∈ s₁, w₁ m • q₁ m
          = ∑ m ∈ s₁, w₁ m • D.pos v := Finset.sum_congr rfl fun m hm ↦ by
              rcases (hw₁0 m hm).eq_or_lt with h0 | hp
              · simp [← h0]
              · rw [hq₁_eq m hm hp]
        _ = D.pos v := by rw [← Finset.sum_smul, hw₁1, one_smul]
  have hv_mem_range : ∀ u : P.Vertex, ∃ v : Vert, D.pos v = u.1 := fun u ↦
    Set.mem_range.mp (Eq.subset hverts_eq u.2)
  have hpos_mem : ∀ v : Vert, D.pos v ∈ P.vertices := fun v ↦ by
    rw [hverts_eq]; exact ⟨v, rfl⟩
  let eV : Vert ≃ P.Vertex :=
    { toFun := fun v ↦ ⟨D.pos v, hpos_mem v⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun v ↦ D.pos_inj
        (Classical.choose_spec (hv_mem_range ⟨D.pos v, hpos_mem v⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  exact ⟨hverts_eq, eV, fun _ ↦ rfl⟩

lemma SupportTriData3.facets_and_skeleton {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri) :
    let P := D.toPolytope
    (0 : Euc 3) ∈ interior P.carrier ∧
    Fintype.card P.Vertex = Fintype.card Vert ∧
    Fintype.card P.Facet = Fintype.card Tri ∧
    IsSimplicialPolytope P ∧
    ∃ (eV : Vert ≃ P.Vertex) (eF : Tri ≃ P.Facet),
      (∀ v : Vert, (eV v).1 = D.pos v) ∧
      (∀ t : Tri, (eF t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (D.tri t i))) ∧
      (∀ u v : Vert, P.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : Tri) (i j : Fin 3), i ≠ j ∧ D.tri t i = u ∧ D.tri t j = v) := by
  have := D.vert_nonempty
  have := D.tri_nonempty
  set P := D.toPolytope
  obtain ⟨hS_range, hS_gauge, hcont_g, _, h0_int_S⟩ := D.carrier_and_interior
  have hP_conv : P.carrier = convexHull ℝ (Set.range D.pos) := by
    rw [P.carrier_eq_convexHull]; exact hS_range
  have hP_gauge : P.carrier = {x : Euc 3 | D.gauge x ≤ 1} := by
    rw [P.carrier_eq_convexHull]; exact hS_gauge
  have h0_int : (0 : Euc 3) ∈ interior P.carrier := by
    rw [P.carrier_eq_convexHull]; exact h0_int_S
  obtain ⟨_, eV, heV_val⟩ := D.vertices_and_equiv
  have hin_le1 : ∀ (t : Tri) (v : Vert), ⟪D.normal t, D.pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, D.tri t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (D.inner_on_tri t i).le
    · push Not at hex; exact (D.inner_lt_off_tri t v hex).le
  have hg_ge_norm : ∀ (t : Tri) (x : Euc 3), ⟪D.normal t, x⟫ ≤ D.gauge x :=
    fun t x ↦ Finset.le_sup' (fun u : Tri ↦ ⟪D.normal u, x⟫) (Finset.mem_univ t)
  have hfrontier_gauge : ∀ x ∈ frontier P.carrier, D.gauge x = 1 := fun x hx ↦ by
    have hle : D.gauge x ≤ 1 := by
      have hxP := P.isClosed.frontier_subset hx
      rwa [hP_gauge] at hxP
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hx_int : x ∈ interior P.carrier := by
      rw [mem_interior]
      exact ⟨{z : Euc 3 | D.gauge z < 1},
        fun z hz ↦ by rw [hP_gauge]; exact le_of_lt (show D.gauge z < 1 from hz),
        isOpen_lt hcont_g continuous_const, hlt⟩
    exact hx.2 hx_int
  have hexposed_tri : ∀ t : Tri,
      IsExposed ℝ P.carrier (convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i))) ∧
      Module.finrank ℝ
        (vectorSpan ℝ (convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i)))) + 1 = 3 := by
    intro t
    set S_t := Set.range fun i : Fin 3 ↦ D.pos (D.tri t i)
    let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (D.normal t)
    have hℓ_apply : ∀ z : Euc 3, ℓ z = ⟪D.normal t, z⟫ := fun _ ↦ rfl
    have hℓ_le1 : ∀ z ∈ P.carrier, ℓ z ≤ 1 := fun z hz ↦ by
      rw [hℓ_apply]; rw [hP_gauge] at hz; exact (hg_ge_norm t z).trans hz
    have hconv_eq : convexHull ℝ S_t = {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := by
      apply Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          refine ⟨?_, fun z hz ↦ ?_⟩
          · rw [hP_conv]; exact subset_convexHull ℝ _ ⟨D.tri t i, rfl⟩
          · change ℓ z ≤ ℓ (D.pos (D.tri t i))
            rw [hℓ_apply (D.pos (D.tri t i)), D.inner_on_tri t i]
            exact hℓ_le1 z hz
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          refine ⟨P.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
          have h1 := hx₁.2 z hz; have h2 := hx₂.2 z hz
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
            _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
            _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
                add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      · rintro x ⟨hxP, hx_max⟩
        have hp0_mem : D.pos (D.tri t 0) ∈ P.carrier := by
          rw [hP_conv]; exact subset_convexHull ℝ _ ⟨D.tri t 0, rfl⟩
        have hge1 : 1 ≤ ⟪D.normal t, x⟫ := by
          have := hx_max _ hp0_mem
          rwa [hℓ_apply, hℓ_apply, D.inner_on_tri t 0] at this
        have hx_eq1 : ⟪D.normal t, x⟫ = 1 := le_antisymm (hℓ_le1 x hxP) hge1
        rw [hP_conv, convexHull_eq] at hxP
        obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
        subst hx_cm
        have hmem_St : ∀ j ∈ s_f, 0 < w j → q_f j ∈ S_t := by
          intro j hj hwj_pos
          obtain ⟨v, hv_qf⟩ := hq_mem j hj
          by_contra hv_not
          have hv_ne : ∀ i : Fin 3, D.tri t i ≠ v := fun i h ↦
            hv_not ⟨i, (congrArg D.pos h).trans hv_qf⟩
          have hlt_v : ⟪D.normal t, q_f j⟫ < 1 := hv_qf ▸ D.inner_lt_off_tri t v hv_ne
          have hlt_sum :
              (∑ m ∈ s_f, w m * ⟪D.normal t, q_f m⟫) < ∑ m ∈ s_f, w m * 1 := by
            refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, ?_⟩
            · obtain ⟨vm, hvm⟩ := hq_mem m hm
              exact mul_le_mul_of_nonneg_left (hvm ▸ hin_le1 t vm) (hw₀ m hm)
            · exact mul_lt_mul_of_pos_left hlt_v hwj_pos
          rw [inner_sum] at hx_eq1
          simp only [inner_smul_right] at hx_eq1
          rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
          linarith
        let q' : ι → Euc 3 := fun j ↦ if 0 < w j then q_f j else D.pos (D.tri t 0)
        have hsum_q' : (∑ j ∈ s_f, w j • q_f j) = ∑ j ∈ s_f, w j • q' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [q']
          split_ifs with hp
          · rfl
          · have hw0 : w j = 0 := le_antisymm (not_lt.mp hp) (hw₀ j hj)
            simp [hw0]
        rw [hsum_q']
        exact (convex_convexHull ℝ S_t).sum_mem hw₀ hw₁ fun j hj ↦ by
          dsimp only [q']
          split_ifs with hp
          · exact subset_convexHull ℝ S_t (hmem_St j hj hp)
          · exact subset_convexHull ℝ S_t ⟨0, rfl⟩
    refine ⟨fun _ ↦ ⟨ℓ, hconv_eq⟩, ?_⟩
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    set p0 := D.pos (D.tri t 0)
    set u1 := D.pos (D.tri t 1) - p0
    set u2 := D.pos (D.tri t 2) - p0
    have hvspan_eq : vectorSpan ℝ S_t = Submodule.span ℝ ({u1, u2} : Set (Euc 3)) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨0, rfl⟩ : p0 ∈ S_t)]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
        · simp [p0]
        · exact Submodule.subset_span (by simp [u1])
        · exact Submodule.subset_span (by simp [u2])
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨D.pos (D.tri t 1), ⟨1, rfl⟩, rfl⟩
        · exact Submodule.subset_span ⟨D.pos (D.tri t 2), ⟨2, rfl⟩, rfl⟩
    rw [hvspan_eq]
    have hli : LinearIndependent ℝ ![u1, u2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      dsimp at hg
      have hc12 := D.cross_ne_zero t
      by_contra hgi
      fin_cases i
      · have hcross := congrArg (fun w ↦ eucCross3 w u2) hg
        have hc_add : eucCross3 (g 0 • u1 + g 1 • u2) u2 = g 0 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 (0 : Euc 3) u2 = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
      · have hcross := congrArg (fun w ↦ eucCross3 u1 w) hg
        have hc_add : eucCross3 u1 (g 0 • u1 + g 1 • u2) = g 1 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 u1 (0 : Euc 3) = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
    have hrange2 : Set.range ![u1, u2] = ({u1, u2} : Set (Euc 3)) := by
      ext w
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hrange2, finrank_span_eq_card hli, Fintype.card_fin]
  let facetOfTri : Tri → P.Facet := fun t ↦
    { carrier := convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i))
      nonempty := ⟨D.pos (D.tri t 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      isExposed := (hexposed_tri t).1
      finrank_add_one := (hexposed_tri t).2 }
  have hfacet_verts : ∀ t : Tri,
      (facetOfTri t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (D.tri t i)) := by
    intro t
    ext u
    simp only [ConvexPolytope.Facet.mem_vertices_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu_car
      set v := eV.symm u
      have hv_eq : D.pos v = u.1 := by rw [← heV_val v, eV.apply_symm_apply]
      have hin1 : ⟪D.normal t, u.1⟫ = 1 := by
        have hconv_1 : convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i)) ⊆
            {z : Euc 3 | ⟪D.normal t, z⟫ = 1} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩; exact D.inner_on_tri t i
          · intro x₁ hx₁ x₂ hx₂ a b _ _ hab
            show ⟪D.normal t, a • x₁ + b • x₂⟫ = 1
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            change a * ⟪D.normal t, x₁⟫ + b * ⟪D.normal t, x₂⟫ = 1
            rw [hx₁, hx₂]; linarith
        exact hconv_1 hu_car
      by_contra hnot
      push Not at hnot
      have hv_ne : ∀ i : Fin 3, D.tri t i ≠ v := fun i h ↦
        hnot i (by rw [h, eV.apply_symm_apply])
      have hlt := D.inner_lt_off_tri t v hv_ne
      rw [hv_eq] at hlt
      linarith
    · rintro ⟨i, rfl⟩
      rw [heV_val]
      exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hfacet_inj : Function.Injective facetOfTri := fun t₁ t₂ h ↦ by
    have hv_eq := congrArg ConvexPolytope.Facet.vertices h
    rw [hfacet_verts t₁, hfacet_verts t₂] at hv_eq
    refine D.tri_set_inj fun i ↦ ?_
    have hmem : eV (D.tri t₁ i) ∈ Finset.univ.image (fun j : Fin 3 ↦ eV (D.tri t₂ j)) := by
      rw [← hv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, eV.injective hj⟩
  have hfacet_surj : Function.Surjective facetOfTri := fun F ↦ by
    have hcard_ge3 : 3 ≤ F.vertices.card := by
      by_contra hlt3
      obtain ⟨u₀, hu₀⟩ := F.vertices_nonempty
      have hfin2 : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
        have := F.finrank_add_one; omega
      rw [F.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan] at hfin2
      let S_erase : Finset (Euc 3) := (F.vertices.erase u₀).image (fun u : P.Vertex ↦ u.1 - u₀.1)
      have hvspan_le :
          vectorSpan ℝ ((Subtype.val : P.Vertex → Euc 3) '' (F.vertices : Set P.Vertex)) ≤
            Submodule.span ℝ (S_erase : Set (Euc 3)) := by
        have hu₀_img : u₀.1 ∈ (Subtype.val : P.Vertex → Euc 3) '' (F.vertices : Set P.Vertex) :=
          ⟨u₀, hu₀, rfl⟩
        rw [vectorSpan_eq_span_vsub_set_right ℝ hu₀_img, Submodule.span_le]
        rintro _ ⟨_, ⟨u, huF, rfl⟩, rfl⟩
        by_cases hu : u = u₀
        · subst hu; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨u, Finset.mem_erase.mpr ⟨hu, huF⟩, rfl⟩))
      have hle_card : Module.finrank ℝ (Submodule.span ℝ (S_erase : Set (Euc 3))) ≤ 1 := by
        have hc1 : S_erase.card ≤ (F.vertices.erase u₀).card := Finset.card_image_le
        have hc2 : (F.vertices.erase u₀).card + 1 = F.vertices.card :=
          Finset.card_erase_add_one hu₀
        exact (finrank_span_le_card (S_erase : Set (Euc 3))).trans (by simp; omega)
      have := Submodule.finrank_mono hvspan_le
      omega
    set m := F.vertices.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let y₀ : Euc 3 := ∑ u ∈ F.vertices, (m : ℝ)⁻¹ • u.1
    have hy₀_F : y₀ ∈ F.carrier := by
      rw [F.carrier_eq_convexHull_vertices]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_
        (fun u hu ↦ subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    have hy₀_g1 : D.gauge y₀ = 1 := hfrontier_gauge y₀ (F.subset_frontier hy₀_F)
    obtain ⟨t, _, h_sup_t⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t : Tri ↦ ⟪D.normal t, y₀⟫)
    have hin_y₀ : ⟪D.normal t, y₀⟫ = 1 := h_sup_t.symm.trans hy₀_g1
    have hsub_F : F.vertices ⊆ Finset.univ.image (fun i : Fin 3 ↦ eV (D.tri t i)) := by
      intro u huF
      by_contra hnot
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnot
      set v := eV.symm u
      have hv_eq : D.pos v = u.1 := by rw [← heV_val v, eV.apply_symm_apply]
      have hv_ne : ∀ i : Fin 3, D.tri t i ≠ v := fun i h ↦
        hnot i (by rw [h, eV.apply_symm_apply])
      have hlt_u : ⟪D.normal t, u.1⟫ < 1 := hv_eq ▸ D.inner_lt_off_tri t v hv_ne
      have hsum_lt : ⟪D.normal t, y₀⟫ < 1 := by
        dsimp only [y₀]
        rw [inner_sum]
        have hlt_s : (∑ w ∈ F.vertices, (m : ℝ)⁻¹ * ⟪D.normal t, w.1⟫) <
            ∑ _ ∈ F.vertices, (m : ℝ)⁻¹ * 1 := by
          refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨u, huF, ?_⟩
          · have hvw : D.pos (eV.symm w) = w.1 := by rw [← heV_val, eV.apply_symm_apply]
            exact mul_le_mul_of_nonneg_left (hvw ▸ hin_le1 t (eV.symm w)) (inv_nonneg.mpr hm_pos.le)
          · exact mul_lt_mul_of_pos_left hlt_u (inv_pos.mpr hm_pos)
        simp only [inner_smul_right]
        refine hlt_s.trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hm_pos.ne']
      linarith
    have hcard_img : (Finset.univ.image (fun i : Fin 3 ↦ eV (D.tri t i))).card = 3 := by
      rw [Finset.card_image_of_injective Finset.univ
        (fun i j h ↦ D.tri_inj t (eV.injective h)), Finset.card_univ, Fintype.card_fin]
    have hverts_eq_F : F.vertices = (facetOfTri t).vertices := by
      rw [hfacet_verts t]
      exact Finset.eq_of_subset_of_card_le hsub_F (by omega)
    refine ⟨t, ConvexPolytope.Facet.ext ?_⟩
    rw [(facetOfTri t).carrier_eq_convexHull_vertices, F.carrier_eq_convexHull_vertices,
      hverts_eq_F]
  let eF : Tri ≃ P.Facet := Equiv.ofBijective facetOfTri ⟨hfacet_inj, hfacet_surj⟩
  have hadj_iff : ∀ u v : Vert, P.oneSkeleton.Adj (eV u) (eV v) ↔
      ∃ (t : Tri) (i j : Fin 3), i ≠ j ∧ D.tri t i = u ∧ D.tri t j = v := by
    intro u v
    constructor
    · intro hadj
      let mid : Euc 3 := (1 / 2 : ℝ) • (eV u).1 + (1 / 2 : ℝ) • (eV v).1
      have hmid_seg : mid ∈ segment ℝ (eV u).1 (eV v).1 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmid_fr : mid ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj hmid_seg
      have hmid_g1 : D.gauge mid = 1 := hfrontier_gauge mid hmid_fr
      obtain ⟨t, _, h_sup_t⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t : Tri ↦ ⟪D.normal t, mid⟫)
      have hin_mid : ⟪D.normal t, mid⟫ = 1 := h_sup_t.symm.trans hmid_g1
      have hle_u : ⟪D.normal t, (eV u).1⟫ ≤ 1 := heV_val u ▸ hin_le1 t u
      have hle_v : ⟪D.normal t, (eV v).1⟫ ≤ 1 := heV_val v ▸ hin_le1 t v
      dsimp only [mid] at hin_mid
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hin_mid
      have hu_eq1 : ⟪D.normal t, D.pos u⟫ = 1 := heV_val u ▸ (by linarith)
      have hv_eq1 : ⟪D.normal t, D.pos v⟫ = 1 := heV_val v ▸ (by linarith)
      have hmem_u : ∃ i : Fin 3, D.tri t i = u := by
        by_contra hno; push Not at hno
        linarith [D.inner_lt_off_tri t u hno]
      have hmem_v : ∃ j : Fin 3, D.tri t j = v := by
        by_contra hno; push Not at hno
        linarith [D.inner_lt_off_tri t v hno]
      obtain ⟨i, hi⟩ := hmem_u
      obtain ⟨j, hj⟩ := hmem_v
      have hij : i ≠ j := fun h ↦ hadj.1 (by rw [← hi, h, hj])
      exact ⟨t, i, j, hij, hi, hj⟩
    · intro hex_edge
      obtain ⟨t₀, i₀, j₀, hij₀, rfl, rfl⟩ := hex_edge
      have huv_ne : D.tri t₀ i₀ ≠ D.tri t₀ j₀ := (D.tri_inj t₀).ne hij₀
      refine ⟨eV.injective.ne huv_ne, fun _ ↦ ?_⟩
      obtain ⟨t₁, t₂, ⟨i₁, j₁, hi₁, hj₁⟩, ⟨i₂, j₂, hi₂, hj₂⟩, honly_uv⟩ :=
        D.edge_twin huv_ne ⟨t₀, i₀, j₀, hij₀, rfl, rfl⟩
      let w_e : Euc 3 := (1 / 2 : ℝ) • (D.normal t₁ + D.normal t₂)
      let ℓ_e : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) w_e
      have hℓ_e : ∀ z : Euc 3,
          ℓ_e z = (1 / 2 : ℝ) * (⟪D.normal t₁, z⟫ + ⟪D.normal t₂, z⟫) := fun z ↦ by
        change ⟪w_e, z⟫ = _
        dsimp only [w_e]; rw [real_inner_smul_left, inner_add_left]
      have hℓ_le1 : ∀ z ∈ P.carrier, ℓ_e z ≤ 1 := fun z hz ↦ by
        rw [hℓ_e]; rw [hP_gauge] at hz
        linarith [(hg_ge_norm t₁ z).trans hz, (hg_ge_norm t₂ z).trans hz]
      have hu_l1 : ℓ_e (eV (D.tri t₀ i₀)).1 = 1 := by
        rw [hℓ_e, heV_val, ← hi₁, D.inner_on_tri t₁ i₁, hi₁, ← hi₂, D.inner_on_tri t₂ i₂]
        norm_num
      have hv_l1 : ℓ_e (eV (D.tri t₀ j₀)).1 = 1 := by
        rw [hℓ_e, heV_val, ← hj₁, D.inner_on_tri t₁ j₁, hj₁, ← hj₂, D.inner_on_tri t₂ j₂]
        norm_num
      refine ⟨ℓ_e, Subset.antisymm ?_ ?_⟩
      · rw [← convexHull_pair]
        refine convexHull_min ?_ ?_
        · rintro _ (rfl | rfl)
          · exact ⟨(eV _).2.1, fun z hz ↦ by rw [hu_l1]; exact hℓ_le1 z hz⟩
          · exact ⟨(eV _).2.1, fun z hz ↦ by rw [hv_l1]; exact hℓ_le1 z hz⟩
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          refine ⟨P.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
          have h1 := hx₁.2 z hz; have h2 := hx₂.2 z hz
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc ℓ_e z = (a + b) * ℓ_e z := by rw [hab, one_mul]
            _ = a * ℓ_e z + b * ℓ_e z := add_mul a b (ℓ_e z)
            _ ≤ a * ℓ_e x₁ + b * ℓ_e x₂ :=
                add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      · rintro x ⟨hxP, hx_max⟩
        have hge1 : 1 ≤ ℓ_e x := by
          have := hx_max _ (eV (D.tri t₀ i₀)).2.1
          rwa [hu_l1] at this
        have heq_e : ℓ_e x = 1 := le_antisymm (hℓ_le1 x hxP) hge1
        rw [hP_conv, convexHull_eq] at hxP
        obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
        subst hx_cm
        have hmem_uv : ∀ m ∈ s_f, 0 < w m →
            q_f m ∈ ({(eV (D.tri t₀ i₀)).1, (eV (D.tri t₀ j₀)).1} : Set (Euc 3)) := by
          intro m hm hwm
          obtain ⟨vm, hvm_qf⟩ := hq_mem m hm
          by_contra hnot_uv
          rw [heV_val, heV_val, ← hvm_qf] at hnot_uv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_uv
          have hlt_l : ℓ_e (q_f m) < 1 := by
            rw [← hvm_qf, hℓ_e]
            by_cases hm1 : ∃ a : Fin 3, D.tri t₁ a = vm
            · have hno2 : ∀ b : Fin 3, D.tri t₂ b ≠ vm := fun b hb ↦ by
                rcases honly_uv vm hm1 ⟨b, hb⟩ with h_eq | h_eq
                · exact hnot_uv.1 (congrArg D.pos h_eq)
                · exact hnot_uv.2 (congrArg D.pos h_eq)
              linarith [hin_le1 t₁ vm, D.inner_lt_off_tri t₂ vm hno2]
            · push Not at hm1
              linarith [D.inner_lt_off_tri t₁ vm hm1, hin_le1 t₂ vm]
          have hlt_sum : (∑ r ∈ s_f, w r * ℓ_e (q_f r)) < ∑ r ∈ s_f, w r * 1 := by
            refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨m, hm, ?_⟩
            · obtain ⟨vr, hvr⟩ := hq_mem r hr
              have hvrP : q_f r ∈ P.carrier := by
                rw [hP_conv, ← hvr]; exact subset_convexHull ℝ _ ⟨vr, rfl⟩
              exact mul_le_mul_of_nonneg_left (hℓ_le1 _ hvrP) (hw₀ r hr)
            · exact mul_lt_mul_of_pos_left hlt_l hwm
          rw [map_sum] at heq_e
          simp only [map_smul, smul_eq_mul] at heq_e
          rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
          linarith
        rw [← convexHull_pair]
        let q' : ι → Euc 3 := fun r ↦ if 0 < w r then q_f r else (eV (D.tri t₀ i₀)).1
        have hsum_q' : (∑ r ∈ s_f, w r • q_f r) = ∑ r ∈ s_f, w r • q' r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          dsimp only [q']
          split_ifs with hp
          · rfl
          · have hw0 : w r = 0 := le_antisymm (not_lt.mp hp) (hw₀ r hr)
            simp [hw0]
        rw [hsum_q']
        exact (convex_convexHull ℝ _).sum_mem hw₀ hw₁ fun r hr ↦ by
          dsimp only [q']
          split_ifs with hp
          · exact subset_convexHull ℝ _ (hmem_uv r hr hp)
          · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hSimp : IsSimplicialPolytope P := fun F ↦ by
    obtain ⟨t, rfl⟩ := eF.surjective F
    refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
    · change (facetOfTri t).vertices.card = 3
      rw [hfacet_verts t, Finset.card_image_of_injective Finset.univ
        (fun i j h ↦ D.tri_inj t (eV.injective h)), Finset.card_univ, Fintype.card_fin]
    · change u ∈ (facetOfTri t).vertices at hu
      change v ∈ (facetOfTri t).vertices at hv
      rw [hfacet_verts t] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hadj_iff _ _).mpr ⟨t, i, j, fun hij ↦ huv (congrArg (fun k ↦ eV (D.tri t k)) hij),
        rfl, rfl⟩
  exact ⟨h0_int, (Fintype.card_congr eV).symm, (Fintype.card_congr eF).symm, hSimp,
    eV, eF, heV_val, fun t ↦ hfacet_verts t, hadj_iff⟩

end SupportTriangulatedPolytope3


/-! ### 3. Unbounded-Degree Canonical Bipyramids $B_q$ ($q \ge 4$, `L1185–1207`) -/

section CanonicalBipyramid

/-- Cyclic successor `j + 1 mod q` on `Fin q`. -/
def cycNext (q : ℕ) (hq : 1 ≤ q) (j : Fin q) : Fin q :=
  ⟨(j.1 + 1) % q, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `j - 1 mod q` on `Fin q`. -/
def cycPrev (q : ℕ) (hq : 1 ≤ q) (j : Fin q) : Fin q :=
  ⟨(j.1 + q - 1) % q, Nat.mod_lt _ (by omega)⟩

private lemma cycNext_cycPrev {q : ℕ} (hq : 2 ≤ q) (j : Fin q) :
    cycNext q (by omega) (cycPrev q (by omega) j) = j ∧
    cycPrev q (by omega) (cycNext q (by omega) j) = j := by
  have hj := j.2
  constructor
  · apply Fin.ext
    dsimp [cycNext, cycPrev]
    by_cases h0 : j.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q),
        show q - 1 + 1 = q by omega, Nat.mod_self]
    · rw [show j.1 + q - 1 = (j.1 - 1) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < q),
        show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
  · apply Fin.ext
    dsimp [cycNext, cycPrev]
    by_cases hlast : j.1 + 1 = q
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < q),
        show j.1 + 1 + q - 1 = j.1 + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

def cycEquiv (q : ℕ) (hq : 2 ≤ q) : Fin q ≃ Fin q where
  toFun := cycNext q (by omega)
  invFun := cycPrev q (by omega)
  left_inv j := by exact (cycNext_cycPrev hq j).2
  right_inv j := by exact (cycNext_cycPrev hq j).1

private lemma cycNext_four_props {q : ℕ} (hq : 4 ≤ q) :
    (∀ j : Fin q, cycNext q (by omega) j ≠ j) ∧
    (∀ j : Fin q, cycNext q (by omega) (cycNext q (by omega) j) ≠ j) ∧
    (∀ j : Fin q, cycNext q (by omega) j ≠ cycPrev q (by omega) j) ∧
    (∀ j k : Fin q, (k.1 + q - j.1) % q = 0 → k = j) ∧
    (∀ j k : Fin q, (k.1 + q - j.1) % q = 1 → k = cycNext q (by omega) j) := by
  have hne1 : ∀ j : Fin q, cycNext q (by omega) j ≠ j := fun j heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp [cycNext] at hv
    have hj := j.2
    by_cases h1 : j.1 + 1 < q
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show j.1 + 1 = q by omega, Nat.mod_self] at hv; omega
  have hne2 : ∀ j : Fin q, cycNext q (by omega) (cycNext q (by omega) j) ≠ j := fun j heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp [cycNext] at hv
    have hj := j.2
    by_cases h1 : j.1 + 1 < q
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : j.1 + 1 + 1 < q
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show j.1 + 1 + 1 = q by omega, Nat.mod_self] at hv; omega
    · rw [show j.1 + 1 = q by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
      omega
  have hne_np : ∀ j : Fin q, cycNext q (by omega) j ≠ cycPrev q (by omega) j := fun j heq ↦
    hne2 j ((congrArg (cycNext q (by omega)) heq).trans (cycNext_cycPrev (by omega) j).1)
  have hm0 : ∀ j k : Fin q, (k.1 + q - j.1) % q = 0 → k = j := fun j k hm ↦ by
    have hj := j.2; have hk := k.2
    apply Fin.ext
    by_cases hle : j.1 ≤ k.1
    · rw [show k.1 + q - j.1 = (k.1 - j.1) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.1 - j.1 < q)] at hm
      omega
    · rw [Nat.mod_eq_of_lt (by omega : k.1 + q - j.1 < q)] at hm
      omega
  have hm1 : ∀ j k : Fin q, (k.1 + q - j.1) % q = 1 → k = cycNext q (by omega) j :=
    fun j k hm ↦ by
      have hj := j.2; have hk := k.2
      apply Fin.ext
      dsimp [cycNext]
      by_cases hle : j.1 ≤ k.1
      · rw [show k.1 + q - j.1 = (k.1 - j.1) + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.1 - j.1 < q)] at hm
        rw [show j.1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]
      · rw [Nat.mod_eq_of_lt (by omega : k.1 + q - j.1 < q)] at hm
        rw [show j.1 + 1 = q by omega, Nat.mod_self]
        omega
  exact ⟨hne1, hne2, hne_np, hm0, hm1⟩

private lemma cos_sin_cycNext {q : ℕ} (hq : 2 ≤ q) (r : ℤ) (j : Fin q) :
    Real.cos (2 * Real.pi * (r : ℝ) * ((cycNext q (by omega) j).1 : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) + 1) / (q : ℝ)) ∧
    Real.sin (2 * Real.pi * (r : ℝ) * ((cycNext q (by omega) j).1 : ℝ) / (q : ℝ)) =
      Real.sin (2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) + 1) / (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [cycNext]
  by_cases hlt : j.1 + 1 < q
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    exact ⟨rfl, rfl⟩
  · have heq : j.1 + 1 = q := by have := j.2; omega
    have hcast : ((j.1 : ℝ) + 1) = (q : ℝ) := by exact_mod_cast heq
    rw [heq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, hcast]
    have hang : 2 * Real.pi * (r : ℝ) * (q : ℝ) / (q : ℝ) = 0 + (r : ℝ) * (2 * Real.pi) := by
      field_simp [hq_ne]; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩

private lemma cos_sin_cycPrev {q : ℕ} (hq : 2 ≤ q) (r : ℤ) (j : Fin q) :
    Real.cos (2 * Real.pi * (r : ℝ) * ((cycPrev q (by omega) j).1 : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) - 1) / (q : ℝ)) ∧
    Real.sin (2 * Real.pi * (r : ℝ) * ((cycPrev q (by omega) j).1 : ℝ) / (q : ℝ)) =
      Real.sin (2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) - 1) / (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj := j.2
  dsimp [cycPrev]
  by_cases hj0 : j.1 = 0
  · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.cast_zero, zero_sub,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hang : 2 * Real.pi * (r : ℝ) * ((q : ℝ) - 1) / (q : ℝ) =
        2 * Real.pi * (r : ℝ) * (-1 : ℝ) / (q : ℝ) + (r : ℝ) * (2 * Real.pi) := by
      field_simp [hq_ne]; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · have hmod : (j.1 + q - 1) % q = j.1 - 1 := by
      rw [show j.1 + q - 1 = (j.1 - 1) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < q)]
    rw [hmod, Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
    exact ⟨rfl, rfl⟩

/-- Exact vanishing of non-trivial discrete Fourier modes on `Fin q` (`2 ≤ q`, `1 ≤ r ≤ q - 1`). -/
private lemma sum_cos_sin_two_pi_mul_div_eq_zero {q r : ℕ} (hq : 2 ≤ q)
    (hr1 : 1 ≤ r) (hrq : r ≤ q - 1) :
    (∑ j : Fin q, Real.cos (2 * Real.pi * (r : ℝ) * (j.1 : ℝ) / (q : ℝ))) = 0 ∧
    (∑ j : Fin q, Real.sin (2 * Real.pi * (r : ℝ) * (j.1 : ℝ) / (q : ℝ))) = 0 := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.pi * (r : ℝ) / (q : ℝ)
  have hα_pos : 0 < α := div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hq_pos
  have hα_lt_pi : α < Real.pi := by
    dsimp [α]
    rw [div_lt_iff₀ hq_pos]
    have hr_lt : (r : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : r < q)
    nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin α ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi).ne'
  have hang_eq : ∀ k : ℕ, 2 * Real.pi * (r : ℝ) * (k : ℝ) / (q : ℝ) = 2 * (k : ℝ) * α :=
    fun k ↦ by dsimp [α]; ring
  have hwrap_ang : (2 * (q : ℝ) - 1) * α = -α + (r : ℤ) * (2 * Real.pi) := by
    dsimp [α]; push_cast; field_simp [hq_pos.ne']; ring
  constructor
  · apply mul_left_cancel₀ hsin_ne
    rw [mul_zero, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ 2 * Real.sin α * Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (q : ℝ))) q]
    have htel : ∀ k : ℕ,
        2 * Real.sin α * Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (q : ℝ)) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * α) -
            Real.sin ((2 * (k : ℝ) - 1) * α) := fun k ↦ by
      rw [hang_eq k, Nat.cast_add, Nat.cast_one]
      have h1 : (2 * ((k : ℝ) + 1) - 1) * α = 2 * (k : ℝ) * α + α := by ring
      have h2 : (2 * (k : ℝ) - 1) * α = 2 * (k : ℝ) * α - α := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [htel]
    rw [Finset.sum_range_sub (fun k ↦ Real.sin ((2 * (k : ℝ) - 1) * α)) q]
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, hwrap_ang,
      Real.sin_add_int_mul_two_pi, sub_self]
  · apply mul_left_cancel₀ hsin_ne
    rw [mul_zero, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ 2 * Real.sin α * Real.sin (2 * Real.pi * (r : ℝ) * (k : ℝ) / (q : ℝ))) q]
    have htel : ∀ k : ℕ,
        2 * Real.sin α * Real.sin (2 * Real.pi * (r : ℝ) * (k : ℝ) / (q : ℝ)) =
          Real.cos ((2 * (k : ℝ) - 1) * α) -
            Real.cos ((2 * ((k + 1 : ℕ) : ℝ) - 1) * α) := fun k ↦ by
      rw [hang_eq k, Nat.cast_add, Nat.cast_one]
      have h1 : (2 * ((k : ℝ) + 1) - 1) * α = 2 * (k : ℝ) * α + α := by ring
      have h2 : (2 * (k : ℝ) - 1) * α = 2 * (k : ℝ) * α - α := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [htel]
    rw [Finset.sum_range_sub' (fun k ↦ Real.cos ((2 * (k : ℝ) - 1) * α)) q]
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, hwrap_ang,
      Real.cos_add_int_mul_two_pi, sub_self]

/-- Discrete Parseval identity and sharp Wirtinger inequality on the $q$-cycle (`4 ≤ q`). -/
private lemma cycle_wirtinger_and_mode1 {q : ℕ} (hq : 4 ≤ q) :
    (∀ h : Fin q → ℝ, ∑ j : Fin q, h j = 0 →
      2 * (1 - Real.cos (2 * Real.pi / (q : ℝ))) * (∑ j : Fin q, (h j) ^ 2) ≤
        ∑ j : Fin q, (h (cycNext q (by omega) j) - h j) ^ 2) ∧
    (∑ j : Fin q, Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) = 0) ∧
    (∑ j : Fin q, Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2 = (q : ℝ) / 2) ∧
    (∑ j : Fin q,
        (Real.cos (2 * Real.pi * ((cycNext q (by omega) j).1 : ℝ) / (q : ℝ)) -
          Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - Real.cos (2 * Real.pi / (q : ℝ)))) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ (r j : Fin q) : ℝ := 2 * Real.pi * (r.1 : ℝ) * (j.1 : ℝ) / (q : ℝ)
  -- 1. Real Parseval identity `∑ r, (a_r^2 + b_r^2) = q * ∑ j, (g j)^2`:
  have hparseval : ∀ g : Fin q → ℝ,
      (∑ r : Fin q,
        ((∑ j : Fin q, g j * Real.cos (θ r j)) ^ 2 +
          (∑ j : Fin q, g j * Real.sin (θ r j)) ^ 2)) =
      (q : ℝ) * ∑ j : Fin q, (g j) ^ 2 := by
    intro g
    have horth : ∀ j k : Fin q,
        (∑ r : Fin q, (Real.cos (θ r j) * Real.cos (θ r k) +
          Real.sin (θ r j) * Real.sin (θ r k))) =
        if j = k then (q : ℝ) else 0 := by
      intro j k
      have hcos_diff : ∀ r : Fin q,
          Real.cos (θ r j) * Real.cos (θ r k) + Real.sin (θ r j) * Real.sin (θ r k) =
            Real.cos (2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) * (r.1 : ℝ) / (q : ℝ)) := fun r ↦ by
        have hsub : θ r j - θ r k =
            2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) * (r.1 : ℝ) / (q : ℝ) := by
          dsimp [θ]; ring
        rw [← hsub, Real.cos_sub]
      simp_rw [hcos_diff]
      by_cases hjk : j = k
      · subst hjk
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · simp only [hjk, ↓reduceIte]
        have hne_val : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · set d : ℕ := k.1 - j.1
          have hd1 : 1 ≤ d := by omega
          have hdq : d ≤ q - 1 := by have := k.2; omega
          have hrew : ∀ r : Fin q,
              Real.cos (2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) * (r.1 : ℝ) / (q : ℝ)) =
                Real.cos (2 * Real.pi * (d : ℝ) * (r.1 : ℝ) / (q : ℝ)) := fun r ↦ by
            have hd_cast : (d : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) := Nat.cast_sub hlt.le
            have hneg : 2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) * (r.1 : ℝ) / (q : ℝ) =
                -(2 * Real.pi * (d : ℝ) * (r.1 : ℝ) / (q : ℝ)) := by rw [hd_cast]; ring
            rw [hneg, Real.cos_neg]
          simp_rw [hrew]
          exact (sum_cos_sin_two_pi_mul_div_eq_zero (by omega) hd1 hdq).1
        · set d : ℕ := j.1 - k.1
          have hd1 : 1 ≤ d := by omega
          have hdq : d ≤ q - 1 := by have := j.2; omega
          have hd_cast : (d : ℝ) = (j.1 : ℝ) - (k.1 : ℝ) := Nat.cast_sub hgt.le
          simp_rw [← hd_cast]
          exact (sum_cos_sin_two_pi_mul_div_eq_zero (by omega) hd1 hdq).1
    have hexp_r : ∀ r : Fin q,
        (∑ j : Fin q, g j * Real.cos (θ r j)) ^ 2 +
          (∑ j : Fin q, g j * Real.sin (θ r j)) ^ 2 =
        ∑ j : Fin q, ∑ k : Fin q,
          g j * g k * (Real.cos (θ r j) * Real.cos (θ r k) +
            Real.sin (θ r j) * Real.sin (θ r k)) := fun r ↦ by
      rw [sq, Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp_r]
    rw [Finset.sum_comm]
    have hswap2 : (∑ j : Fin q, ∑ r : Fin q, ∑ k : Fin q,
          g j * g k * (Real.cos (θ r j) * Real.cos (θ r k) +
            Real.sin (θ r j) * Real.sin (θ r k))) =
        ∑ j : Fin q, ∑ k : Fin q, g j * g k *
          (∑ r : Fin q, (Real.cos (θ r j) * Real.cos (θ r k) +
            Real.sin (θ r j) * Real.sin (θ r k))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    simp_rw [horth]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  -- 2. Shift Fourier relation for `dh j = h (cycNext j) - h j`:
  have hshift_norm : ∀ (h : Fin q → ℝ) (r : Fin q),
      let dh : Fin q → ℝ := fun j ↦ h (cycNext q (by omega) j) - h j
      (∑ j : Fin q, dh j * Real.cos (θ r j)) ^ 2 +
        (∑ j : Fin q, dh j * Real.sin (θ r j)) ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * (r.1 : ℝ) / (q : ℝ))) *
        ((∑ j : Fin q, h j * Real.cos (θ r j)) ^ 2 +
          (∑ j : Fin q, h j * Real.sin (θ r j)) ^ 2) := by
    intro h r dh
    set α_r : ℝ := 2 * Real.pi * (r.1 : ℝ) / (q : ℝ)
    set a_r : ℝ := ∑ j : Fin q, h j * Real.cos (θ r j)
    set b_r : ℝ := ∑ j : Fin q, h j * Real.sin (θ r j)
    let eC := cycEquiv q (by omega)
    have hθ_prev : ∀ m : Fin q,
        Real.cos (θ r (eC.symm m)) =
          Real.cos (θ r m) * Real.cos α_r + Real.sin (θ r m) * Real.sin α_r ∧
        Real.sin (θ r (eC.symm m)) =
          Real.sin (θ r m) * Real.cos α_r - Real.cos (θ r m) * Real.sin α_r := by
      intro m
      obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (r.1 : ℤ) (eC.symm m)
      have hm_eq : cycNext q (by omega) (eC.symm m) = m := eC.apply_symm_apply m
      rw [hm_eq, Int.cast_natCast] at hc_nx hs_nx
      have hadd_c : 2 * Real.pi * (r.1 : ℝ) * (((eC.symm m).1 : ℝ) + 1) / (q : ℝ) =
          θ r (eC.symm m) + α_r := by dsimp [θ, α_r]; ring
      rw [hadd_c] at hc_nx hs_nx
      have hsc := Real.sin_sq_add_cos_sq α_r
      have h1 : Real.cos (θ r m) =
          Real.cos (θ r (eC.symm m)) * Real.cos α_r -
            Real.sin (θ r (eC.symm m)) * Real.sin α_r := hc_nx.trans (Real.cos_add _ _)
      have h2 : Real.sin (θ r m) =
          Real.sin (θ r (eC.symm m)) * Real.cos α_r +
            Real.cos (θ r (eC.symm m)) * Real.sin α_r := hs_nx.trans (Real.sin_add _ _)
      constructor
      · linear_combination -h1 * Real.cos α_r - h2 * Real.sin α_r -
          Real.cos (θ r (eC.symm m)) * hsc
      · linear_combination h1 * Real.sin α_r - h2 * Real.cos α_r -
          Real.sin (θ r (eC.symm m)) * hsc
    have hsum_c : (∑ j : Fin q, h (eC j) * Real.cos (θ r j)) =
        a_r * Real.cos α_r + b_r * Real.sin α_r := by
      have hbij := eC.symm.sum_comp (fun j ↦ h (eC j) * Real.cos (θ r j))
      rw [← hbij]
      simp_rw [eC.apply_symm_apply, (hθ_prev _).1, mul_add, ← mul_assoc, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      rfl
    have hsum_s : (∑ j : Fin q, h (eC j) * Real.sin (θ r j)) =
        b_r * Real.cos α_r - a_r * Real.sin α_r := by
      have hbij := eC.symm.sum_comp (fun j ↦ h (eC j) * Real.sin (θ r j))
      rw [← hbij]
      have hrew : ∀ m : Fin q,
          h m * (Real.sin (θ r m) * Real.cos α_r - Real.cos (θ r m) * Real.sin α_r) =
            (h m * Real.sin (θ r m)) * Real.cos α_r -
              (h m * Real.cos (θ r m)) * Real.sin α_r := fun _ ↦ by ring
      simp_rw [eC.apply_symm_apply, (hθ_prev _).2, hrew, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    have hdc : (∑ j : Fin q, dh j * Real.cos (θ r j)) =
        (a_r * Real.cos α_r + b_r * Real.sin α_r) - a_r := by
      dsimp [dh]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      change (∑ j : Fin q, h (eC j) * Real.cos (θ r j)) - a_r = _
      rw [hsum_c]
    have hds : (∑ j : Fin q, dh j * Real.sin (θ r j)) =
        (b_r * Real.cos α_r - a_r * Real.sin α_r) - b_r := by
      dsimp [dh]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      change (∑ j : Fin q, h (eC j) * Real.sin (θ r j)) - b_r = _
      rw [hsum_s]
    rw [hdc, hds]
    linear_combination (a_r ^ 2 + b_r ^ 2) * Real.sin_sq_add_cos_sq α_r
  -- 3. Mode comparison `cos(2π r / q) ≤ cos(2π / q)` for `1 ≤ r ≤ q - 1`:
  have hcos_mode_le : ∀ r : Fin q, r.1 ≠ 0 →
      Real.cos (2 * Real.pi * (r.1 : ℝ) / (q : ℝ)) ≤ Real.cos (2 * Real.pi / (q : ℝ)) := by
    intro r hr0
    have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
    set t₁ : ℝ := 2 * Real.pi / (q : ℝ)
    set t_r : ℝ := 2 * Real.pi * (r.1 : ℝ) / (q : ℝ)
    have ht₁_nn : 0 ≤ t₁ := by positivity
    rcases le_or_gt t_r Real.pi with hle_pi | hgt_pi
    · have h1r : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hr1
      have ht₁_le : t₁ ≤ t_r := by
        dsimp [t₁, t_r]
        refine div_le_div_of_nonneg_right ?_ hq_pos.le
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1r (by positivity : 0 ≤ 2 * Real.pi)
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨ht₁_nn, ht₁_le.trans hle_pi⟩ ⟨ht₁_nn.trans ht₁_le, hle_pi⟩ ht₁_le
    · set t' : ℝ := 2 * Real.pi - t_r
      have ht'_eq : t' = 2 * Real.pi * (((q - r.1 : ℕ) : ℝ)) / (q : ℝ) := by
        have hsub : ((q - r.1 : ℕ) : ℝ) = (q : ℝ) - (r.1 : ℝ) := Nat.cast_sub r.2.le
        dsimp [t', t_r]; rw [hsub]; field_simp [hq_pos.ne']
      have hqr1 : 1 ≤ q - r.1 := by have := r.2; omega
      have h1qr : (1 : ℝ) ≤ ((q - r.1 : ℕ) : ℝ) := by exact_mod_cast hqr1
      have ht₁_le' : t₁ ≤ t' := by
        rw [ht'_eq]; dsimp [t₁]
        refine div_le_div_of_nonneg_right ?_ hq_pos.le
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1qr (by positivity : 0 ≤ 2 * Real.pi)
      have ht'_le_pi : t' ≤ Real.pi := by dsimp [t']; linarith
      have hcos_eq : Real.cos t_r = Real.cos t' := by
        have h1 : t_r = -t' + (1 : ℤ) * (2 * Real.pi) := by dsimp [t']; push_cast; ring
        rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [hcos_eq]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨ht₁_nn, ht₁_le'.trans ht'_le_pi⟩ ⟨ht₁_nn.trans ht₁_le', ht'_le_pi⟩ ht₁_le'
  -- Assemble Wirtinger + explicit mode-1 values:
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hsum0
    let dh : Fin q → ℝ := fun j ↦ h (cycNext q (by omega) j) - h j
    have hp_h := hparseval h
    have hp_dh := hparseval dh
    have hr0_zero : ((∑ j : Fin q, h j * Real.cos (θ ⟨0, by omega⟩ j)) ^ 2 +
        (∑ j : Fin q, h j * Real.sin (θ ⟨0, by omega⟩ j)) ^ 2) = 0 := by
      have hc0 : ∀ j : Fin q, Real.cos (θ ⟨0, by omega⟩ j) = 1 := fun j ↦ by simp [θ]
      have hs0 : ∀ j : Fin q, Real.sin (θ ⟨0, by omega⟩ j) = 0 := fun j ↦ by simp [θ]
      simp_rw [hc0, hs0, mul_one, mul_zero, Finset.sum_const_zero, hsum0, zero_pow two_ne_zero,
        add_zero]
    have hle_modes :
        2 * (1 - Real.cos (2 * Real.pi / (q : ℝ))) *
          (∑ r : Fin q, ((∑ j : Fin q, h j * Real.cos (θ r j)) ^ 2 +
            (∑ j : Fin q, h j * Real.sin (θ r j)) ^ 2)) ≤
        ∑ r : Fin q, ((∑ j : Fin q, dh j * Real.cos (θ r j)) ^ 2 +
          (∑ j : Fin q, dh j * Real.sin (θ r j)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [hshift_norm h r]
      by_cases hr0 : r = ⟨0, by omega⟩
      · subst hr0; rw [hr0_zero, mul_zero, mul_zero]
      · have hne : r.1 ≠ 0 := fun hv ↦ hr0 (Fin.ext hv)
        have h1 : 1 - Real.cos (2 * Real.pi / (q : ℝ)) ≤
            1 - Real.cos (2 * Real.pi * (r.1 : ℝ) / (q : ℝ)) := by
          linarith [hcos_mode_le r hne]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (by positivity)
    rw [hp_h, hp_dh] at hle_modes
    have hmul : (q : ℝ) * (2 * (1 - Real.cos (2 * Real.pi / (q : ℝ))) * ∑ j : Fin q, (h j) ^ 2) ≤
        (q : ℝ) * ∑ j : Fin q, (dh j) ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul hq_pos
  · simpa [one_mul] using (sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := 1)
      (by omega) le_rfl (by omega)).1
  · have hdouble : ∀ j : Fin q,
        Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2 =
          (1 + Real.cos (2 * Real.pi * (2 : ℝ) * (j.1 : ℝ) / (q : ℝ))) / 2 := fun j ↦ by
      have h1 := Real.cos_two_mul (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
      rw [show 2 * (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) =
        2 * Real.pi * (2 : ℝ) * (j.1 : ℝ) / (q : ℝ) by ring] at h1
      linarith
    simp_rw [hdouble, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum2 : (∑ j : Fin q, Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (j.1 : ℝ) / (q : ℝ))) = 0 :=
      (sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := 2) (by omega) (by decide) (by omega)).1
    push_cast at hsum2
    rw [hsum2, zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · set g1 : Fin q → ℝ := fun j ↦ Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
    let eC := cycEquiv q (by omega)
    have hsq_sum : (∑ j : Fin q, g1 j ^ 2) = (q : ℝ) / 2 := by
      have hdouble : ∀ j : Fin q,
          g1 j ^ 2 = (1 + Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (j.1 : ℝ) / (q : ℝ))) / 2 :=
        fun j ↦ by
          have h1 := Real.cos_two_mul (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
          push_cast; rw [show 2 * (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) =
            2 * Real.pi * 2 * (j.1 : ℝ) / (q : ℝ) by ring] at h1
          dsimp [g1]; linarith
      simp_rw [hdouble, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [(sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := 2) (by omega)
          (by decide) (by omega)).1,
        zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsin_sq_sum : (∑ j : Fin q, Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2) =
        (q : ℝ) / 2 := by
      have htot : (∑ j : Fin q, (Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2 + g1 j ^ 2)) =
          (q : ℝ) := by
        dsimp [g1]
        simp_rw [Real.sin_sq_add_cos_sq]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_add_distrib, hsq_sum] at htot
      linarith
    have hcross_cs : (∑ j : Fin q,
        Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
          Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) = 0 := by
      have h2 : ∀ j : Fin q,
          Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
            Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) =
          (1 / 2 : ℝ) * Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) * (j.1 : ℝ) / (q : ℝ)) := fun j ↦ by
        have h1 := Real.sin_two_mul (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
        push_cast
        rw [show 2 * (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) =
          2 * Real.pi * 2 * (j.1 : ℝ) / (q : ℝ) by ring] at h1
        linarith
      simp_rw [h2, ← Finset.mul_sum,
        (sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := 2) (by omega) (by decide) (by omega)).2,
        mul_zero]
    have hterm_eq : ∀ j : Fin q,
        (g1 (cycNext q (by omega) j) - g1 j) ^ 2 =
          (Real.cos (2 * Real.pi / (q : ℝ)) - 1) ^ 2 * g1 j ^ 2 -
            2 * (Real.cos (2 * Real.pi / (q : ℝ)) - 1) * Real.sin (2 * Real.pi / (q : ℝ)) *
              (Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
                Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) +
            Real.sin (2 * Real.pi / (q : ℝ)) ^ 2 *
              Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2 := fun j ↦ by
      have hc := (cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j).1
      simp only [Int.cast_one, mul_one] at hc
      have hadd : 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) =
          2 * Real.pi * (j.1 : ℝ) / (q : ℝ) + 2 * Real.pi / (q : ℝ) := by ring
      dsimp [g1]
      rw [hc, hadd, Real.cos_add]
      ring
    change (∑ j : Fin q, (g1 (cycNext q (by omega) j) - g1 j) ^ 2) = _
    simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsq_sum, hcross_cs, hsin_sq_sum]
    linear_combination ((q : ℝ) / 2) * Real.sin_sq_add_cos_sq (2 * Real.pi / (q : ℝ))

/-- Vertex index type `Fin q ⊕ Bool` of `canonicalBipyramid q` (`Sum.inl j` = equatorial vertex
$v_j$, `Sum.inr true` = north pole $v_+$, `Sum.inr false` = south pole $v_-$). -/
abbrev BipyramidVert (q : ℕ) := Fin q ⊕ Bool

/-- Facet index type `Fin q × Bool` of `canonicalBipyramid q`. -/
abbrev BipyramidTri (q : ℕ) := Fin q × Bool

/-- Equatorial radius $r_{\mathrm{eq}}(q) := \sec(\pi / q)$ (`L1187`). -/
def bipyramidReq (q : ℕ) : ℝ :=
  (Real.cos (Real.pi / (q : ℝ)))⁻¹

/-- Polar height $z_q := \csc(\pi / q)$ (`L1187`). -/
def bipyramidZq (q : ℕ) : ℝ :=
  (Real.sin (Real.pi / (q : ℝ)))⁻¹

/-- Explicit vertex coordinates of `canonicalBipyramid q` in `Euc 3` (`L1188`). -/
def bipyramidPos (q : ℕ) : BipyramidVert q → Euc 3
  | Sum.inl j =>
      WithLp.toLp 2
        ![bipyramidReq q * Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)),
          bipyramidReq q * Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)),
          0]
  | Sum.inr b =>
      WithLp.toLp 2 ![0, 0, if b then bipyramidZq q else -bipyramidZq q]

def bipyramidTri (q : ℕ) (hq : 4 ≤ q) (t : BipyramidTri q) : Fin 3 → BipyramidVert q :=
  ![Sum.inl t.1, Sum.inl (cycNext q (by omega) t.1), Sum.inr t.2]

def bipyramidNormal (q : ℕ) (t : BipyramidTri q) : Euc 3 :=
  WithLp.toLp 2
    ![Real.cos ((2 * (t.1.1 : ℝ) + 1) * Real.pi / (q : ℝ)),
      Real.sin ((2 * (t.1.1 : ℝ) + 1) * Real.pi / (q : ℝ)),
      if t.2 then Real.sin (Real.pi / (q : ℝ)) else -Real.sin (Real.pi / (q : ℝ))]

private lemma bipyramid_trig_bounds {q : ℕ} (hq : 4 ≤ q) :
    0 < Real.pi / (q : ℝ) ∧
    Real.pi / (q : ℝ) ≤ Real.pi / 4 ∧
    0 < Real.sin (Real.pi / (q : ℝ)) ∧
    Real.sin (Real.pi / (q : ℝ)) < 1 ∧
    0 < Real.cos (Real.pi / (q : ℝ)) ∧
    Real.cos (Real.pi / (q : ℝ)) < 1 ∧
    Real.sin (Real.pi / (q : ℝ)) ≤ Real.cos (Real.pi / (q : ℝ)) ∧
    1 < bipyramidReq q ∧
    1 < bipyramidZq q ∧
    bipyramidReq q ≤ bipyramidZq q ∧
    0 ≤ Real.cos (2 * Real.pi / (q : ℝ)) ∧
    Real.cos (2 * Real.pi / (q : ℝ)) < 1 := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha_pos : 0 < Real.pi / (q : ℝ) := div_pos Real.pi_pos hq_pos
  have ha_le : Real.pi / (q : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq4
  have ha_lt_pi2 : Real.pi / (q : ℝ) < Real.pi / 2 :=
    ha_le.trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi / (q : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (ha_lt_pi2.trans (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos (Real.pi / (q : ℝ)) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith, ha_lt_pi2⟩
  have hsin_lt1 : Real.sin (Real.pi / (q : ℝ)) < 1 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
    have hc2 : 0 < Real.cos (Real.pi / (q : ℝ)) ^ 2 := sq_pos_of_pos hcos_pos
    nlinarith
  have hcos_lt1 : Real.cos (Real.pi / (q : ℝ)) < 1 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
    have hs2 : 0 < Real.sin (Real.pi / (q : ℝ)) ^ 2 := sq_pos_of_pos hsin_pos
    nlinarith
  have h2a_le : 2 * Real.pi / (q : ℝ) ≤ Real.pi / 2 := by
    rw [show 2 * Real.pi / (q : ℝ) = 2 * (Real.pi / (q : ℝ)) by ring]
    linarith
  have hcos2_nn : 0 ≤ Real.cos (2 * Real.pi / (q : ℝ)) := by
    have hnn : 0 ≤ 2 * Real.pi / (q : ℝ) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2a_le⟩
  have hcos2_lt1 : Real.cos (2 * Real.pi / (q : ℝ)) < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by positivity, h2a_le.trans (by linarith [Real.pi_pos])⟩
      (by positivity : 0 < 2 * Real.pi / (q : ℝ))
    rwa [Real.cos_zero] at h1
  have hsin_le_cos : Real.sin (Real.pi / (q : ℝ)) ≤ Real.cos (Real.pi / (q : ℝ)) := by
    have h2 := Real.cos_two_mul (Real.pi / (q : ℝ))
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
    rw [show 2 * (Real.pi / (q : ℝ)) = 2 * Real.pi / (q : ℝ) by ring] at h2
    have hsq_le : Real.sin (Real.pi / (q : ℝ)) ^ 2 ≤ Real.cos (Real.pi / (q : ℝ)) ^ 2 := by
      linarith
    exact le_of_sq_le_sq hsq_le hcos_pos.le
  have hreq_gt1 : 1 < bipyramidReq q := (one_lt_inv₀ hcos_pos).mpr hcos_lt1
  have hzq_gt1 : 1 < bipyramidZq q := (one_lt_inv₀ hsin_pos).mpr hsin_lt1
  have hreq_le_zq : bipyramidReq q ≤ bipyramidZq q := inv_anti₀ hsin_pos hsin_le_cos
  exact ⟨ha_pos, ha_le, hsin_pos, hsin_lt1, hcos_pos, hcos_lt1, hsin_le_cos,
    hreq_gt1, hzq_gt1, hreq_le_zq, hcos2_nn, hcos2_lt1⟩

private lemma bipyramid_inner_and_halfspace {q : ℕ} (hq : 4 ≤ q) :
    (∀ (t : BipyramidTri q) (i : Fin 3),
      ⟪bipyramidNormal q t, bipyramidPos q (bipyramidTri q hq t i)⟫ = 1) ∧
    (∀ (t : BipyramidTri q) (v : BipyramidVert q),
      (∀ i : Fin 3, bipyramidTri q hq t i ≠ v) →
      ⟪bipyramidNormal q t, bipyramidPos q v⟫ < 1) ∧
    (∀ x : Euc 3, (∀ t : BipyramidTri q, ⟪bipyramidNormal q t, x⟫ ≤ 1) →
      x ∈ convexHull ℝ (Set.range (bipyramidPos q))) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ha_pos, ha_le, hsin_pos, _, hcos_pos, _, _, hreq_gt1, hzq_gt1, _, _, _⟩ :=
    bipyramid_trig_bounds hq
  obtain ⟨_, _, _, hmod0, hmod1⟩ := cycNext_four_props hq
  have h0_conv : (0 : Euc 3) ∈ convexHull ℝ (Set.range (bipyramidPos q)) := by
    have hmid : (1 / 2 : ℝ) • bipyramidPos q (Sum.inr true) +
        (1 / 2 : ℝ) • bipyramidPos q (Sum.inr false) = 0 := by
      ext m; fin_cases m <;> simp [bipyramidPos]
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range (bipyramidPos q))
      (subset_convexHull ℝ (Set.range (bipyramidPos q)) ⟨Sum.inr true, rfl⟩)
      (subset_convexHull ℝ (Set.range (bipyramidPos q)) ⟨Sum.inr false, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have heuc3_inner : ∀ x y : Euc 3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hon_tri : ∀ (t : BipyramidTri q) (i : Fin 3),
      ⟪bipyramidNormal q t, bipyramidPos q (bipyramidTri q hq t i)⟫ = 1 := by
    intro ⟨j, b⟩ i
    rcases fin3_cases i with rfl | rfl | rfl
    · dsimp [bipyramidTri, bipyramidNormal, bipyramidPos]
      rw [heuc3_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, mul_zero, add_zero]
      have hsub : (2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ) -
          2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = Real.pi / (q : ℝ) := by ring
      have hc : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) +
          Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) =
          bipyramidReq q * Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ) -
            2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) := by
        rw [Real.cos_sub]; ring
      rw [hc, hsub]; dsimp [bipyramidReq]; exact inv_mul_cancel₀ hcos_pos.ne'
    · dsimp [bipyramidTri, bipyramidNormal, bipyramidPos]
      rw [heuc3_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, mul_zero, add_zero]
      obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j
      simp only [Int.cast_one, mul_one] at hc_nx hs_nx
      rw [hc_nx, hs_nx]
      have hsub : 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) -
          (2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ) = Real.pi / (q : ℝ) := by ring
      have hc : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ))) +
          Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.sin (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ))) =
          bipyramidReq q * Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) -
            (2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) := by
        rw [Real.cos_sub]; ring
      rw [hc, hsub]; dsimp [bipyramidReq]; exact inv_mul_cancel₀ hcos_pos.ne'
    · dsimp [bipyramidTri, bipyramidNormal, bipyramidPos]
      rw [heuc3_inner]
      cases b <;> simp [bipyramidZq, mul_inv_cancel₀ hsin_pos.ne']
  have hoff_tri : ∀ (t : BipyramidTri q) (v : BipyramidVert q),
      (∀ i : Fin 3, bipyramidTri q hq t i ≠ v) →
      ⟪bipyramidNormal q t, bipyramidPos q v⟫ < 1 := by
    rintro ⟨j, b⟩ (k | b') hne_all
    · have hkj : k ≠ j := fun h ↦ hne_all 0 (by simp [bipyramidTri, h])
      have hkn : k ≠ cycNext q (by omega) j := fun h ↦ hne_all 1 (by simp [bipyramidTri, h])
      dsimp [bipyramidNormal, bipyramidPos]
      rw [heuc3_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, mul_zero, add_zero]
      have hc : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.cos (2 * Real.pi * (k.1 : ℝ) / (q : ℝ))) +
          Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ)) *
            (bipyramidReq q * Real.sin (2 * Real.pi * (k.1 : ℝ) / (q : ℝ))) =
          bipyramidReq q * Real.cos ((2 * (k.1 : ℝ) - 2 * (j.1 : ℝ) - 1) * Real.pi / (q : ℝ)) := by
        have hsub : 2 * Real.pi * (k.1 : ℝ) / (q : ℝ) -
            (2 * (j.1 : ℝ) + 1) * Real.pi / (q : ℝ) =
            (2 * (k.1 : ℝ) - 2 * (j.1 : ℝ) - 1) * Real.pi / (q : ℝ) := by ring
        rw [← hsub, Real.cos_sub]; ring
      rw [hc]
      set m : ℕ := (k.1 + q - j.1) % q
      have hm_lt : m < q := Nat.mod_lt _ (by omega)
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ hkj (hmod0 j k hm0)
      have hm_ne1 : m ≠ 1 := fun hm1 ↦ hkn (hmod1 j k hm1)
      have hm_ge2 : 2 ≤ m := by omega
      have hcos_m_eq :
          Real.cos ((2 * (k.1 : ℝ) - 2 * (j.1 : ℝ) - 1) * Real.pi / (q : ℝ)) =
            Real.cos ((2 * (m : ℝ) - 1) * Real.pi / (q : ℝ)) := by
        have hk_lt := k.2; have hj_lt := j.2
        by_cases hge : j.1 ≤ k.1
        · have hm_eq : m = k.1 - j.1 := by
            dsimp [m]
            rw [show k.1 + q - j.1 = (k.1 - j.1) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hcast : (m : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) := by rw [hm_eq, Nat.cast_sub hge]
          rw [hcast]; congr 1; ring
        · have hm_eq : m = k.1 + q - j.1 := by
            dsimp [m]; exact Nat.mod_eq_of_lt (by omega)
          have hcast : (m : ℝ) = (k.1 : ℝ) + (q : ℝ) - (j.1 : ℝ) := by
            have h1 : j.1 ≤ k.1 + q := by omega
            rw [hm_eq, Nat.cast_sub h1, Nat.cast_add]
          have hshift : (2 * (k.1 : ℝ) - 2 * (j.1 : ℝ) - 1) * Real.pi / (q : ℝ) =
              (2 * (m : ℝ) - 1) * Real.pi / (q : ℝ) + (-1 : ℤ) * (2 * Real.pi) := by
            rw [hcast]; push_cast; field_simp [hq_pos.ne']; ring
          rw [hshift, Real.cos_add_int_mul_two_pi]
      rw [hcos_m_eq]
      set β : ℝ := (2 * (m : ℝ) - 1) * Real.pi / (q : ℝ)
      have hcos_lt : Real.cos β < Real.cos (Real.pi / (q : ℝ)) := by
        rcases le_or_gt β Real.pi with hle_pi | hgt_pi
        · have hgt_a : Real.pi / (q : ℝ) < β := by
            dsimp [β]
            refine div_lt_div_of_pos_right ?_ hq_pos
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            nlinarith [Real.pi_pos]
          exact Real.strictAntiOn_cos ⟨ha_pos.le, hgt_a.le.trans hle_pi⟩
            ⟨ha_pos.le.trans hgt_a.le, hle_pi⟩ hgt_a
        · set β' : ℝ := 2 * Real.pi - β
          have hβ'_eq : β' = (2 * ((q : ℝ) - (m : ℝ)) + 1) * Real.pi / (q : ℝ) := by
            dsimp [β', β]; field_simp [hq_pos.ne']; ring
          have hqm_ge1 : (1 : ℝ) ≤ (q : ℝ) - (m : ℝ) := by
            have : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hm_lt
            linarith
          have hgt_a' : Real.pi / (q : ℝ) < β' := by
            rw [hβ'_eq]
            exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hq_pos
          have hβ'_le_pi : β' ≤ Real.pi := by dsimp [β']; linarith
          have hc_eq : Real.cos β = Real.cos β' := by
            have h1 : β = -β' + (1 : ℤ) * (2 * Real.pi) := by dsimp [β']; push_cast; ring
            rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_neg]
          rw [hc_eq]
          exact Real.strictAntiOn_cos ⟨ha_pos.le, hgt_a'.le.trans hβ'_le_pi⟩
            ⟨ha_pos.le.trans hgt_a'.le, hβ'_le_pi⟩ hgt_a'
      have hreq_pos : 0 < bipyramidReq q := zero_lt_one.trans hreq_gt1
      calc bipyramidReq q * Real.cos β
          < bipyramidReq q * Real.cos (Real.pi / (q : ℝ)) :=
            mul_lt_mul_of_pos_left hcos_lt hreq_pos
        _ = 1 := inv_mul_cancel₀ hcos_pos.ne'
    · have hb_ne : b ≠ b' := fun h ↦ hne_all 2 (by simp [bipyramidTri, h])
      dsimp [bipyramidNormal, bipyramidPos]
      rw [heuc3_inner]
      cases b <;> cases b'
      · exact (hb_ne rfl).elim
      · simp [bipyramidZq, mul_inv_cancel₀ hsin_pos.ne']
      · simp [bipyramidZq, mul_inv_cancel₀ hsin_pos.ne']
      · exact (hb_ne rfl).elim
  -- Half-space inclusion via polar sector decomposition:
  refine ⟨hon_tri, hoff_tri, ?_⟩
  intro x hx_all
  let b : Bool := decide (0 ≤ x 2)
  set r_xy : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  have hr_nn : 0 ≤ r_xy := Real.sqrt_nonneg _
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have h1 := congrArg (· ^ 2) hr0.symm
      rwa [zero_pow two_ne_zero, Real.sq_sqrt (by positivity)] at h1
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have htest := hx_all (⟨0, by omega⟩, b)
    dsimp [bipyramidNormal] at htest
    rw [heuc3_inner] at htest
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, hx0, hx1,
      mul_zero, zero_add] at htest
    have htest' : Real.sin (Real.pi / (q : ℝ)) * |x 2| ≤ 1 := by
      by_cases h2 : 0 ≤ x 2
      · simp [b, h2, abs_of_nonneg h2] at htest ⊢; linarith
      · simp [b, h2, abs_of_neg (not_le.mp h2)] at htest ⊢; linarith
    set α₂ : ℝ := |x 2| / bipyramidZq q
    have hα₂_nn : 0 ≤ α₂ := div_nonneg (abs_nonneg _) (zero_lt_one.trans hzq_gt1).le
    have hα₂_le1 : α₂ ≤ 1 := by
      dsimp [α₂, bipyramidZq]; rwa [div_inv_eq_mul, mul_comm]
    have hx_eq : x = (1 - α₂) • (0 : Euc 3) + α₂ • bipyramidPos q (Sum.inr b) := by
      ext m
      rcases fin3_cases m with rfl | rfl | rfl
      · simp [hx0, bipyramidPos]
      · simp [hx1, bipyramidPos]
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
          zero_add, bipyramidPos, vec3_val_two]
        dsimp [α₂, b]
        have hzq_ne : bipyramidZq q ≠ 0 := (zero_lt_one.trans hzq_gt1).ne'
        by_cases h2 : 0 ≤ x 2
        · simp [h2, abs_of_nonneg h2, div_mul_cancel₀ _ hzq_ne]
        · simp [h2, abs_of_neg (not_le.mp h2)]; field_simp [hzq_ne]
    rw [hx_eq]
    exact convex_convexHull ℝ (Set.range (bipyramidPos q)) h0_conv
      (subset_convexHull ℝ (Set.range (bipyramidPos q)) ⟨Sum.inr b, rfl⟩)
      (sub_nonneg.mpr hα₂_le1) hα₂_nn (by ring)
  · let u2 : Euc 2 := WithLp.toLp 2 ![x 0 / r_xy, x 1 / r_xy]
    have hu2_sph : u2 ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖u2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have hr2 : r_xy ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']; linarith
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u2])
    let pt_s1 : RoundSphere 1 0 1 := RoundSphere.ofSphere ⟨u2, hu2_sph⟩
    set θ : ℝ := circleUnwrap 0 pt_s1
    have hθ_Ico : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      simpa using circleUnwrap_mem_Ico 0 pt_s1
    have hθ_nn : 0 ≤ θ := hθ_Ico.1
    have hparam : (circleParam θ).coeEuc = u2 := by
      rw [circleParam_circleUnwrap]
      rfl
    have hx0_θ : x 0 = r_xy * Real.cos θ := by
      have h0 := congrArg (fun w : Euc 2 ↦ ⟪w, circleE0⟫) hparam
      simp [coeEuc_circleParam, circleVec, circleE0, circleE1, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_right, u2] at h0
      exact ((eq_div_iff hr_pos.ne').mp h0).symm.trans (mul_comm _ _)
    have hx1_θ : x 1 = r_xy * Real.sin θ := by
      have h1 := congrArg (fun w : Euc 2 ↦ ⟪w, circleE1⟫) hparam
      simp [coeEuc_circleParam, circleVec, circleE0, circleE1, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_right, u2] at h1
      exact ((eq_div_iff hr_pos.ne').mp h1).symm.trans (mul_comm _ _)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hfl_nn : 0 ≤ (q : ℝ) * θ / (2 * Real.pi) :=
      div_nonneg (mul_nonneg hq_pos.le hθ_nn) h2pi_pos.le
    set k_fl : ℕ := min (q - 1) ⌊(q : ℝ) * θ / (2 * Real.pi)⌋₊
    let j : Fin q := ⟨k_fl, by omega⟩
    have hk_lt_q : ⌊(q : ℝ) * θ / (2 * Real.pi)⌋₊ ≤ q - 1 := by
      have hlt : (q : ℝ) * θ / (2 * Real.pi) < (q : ℝ) := by
        rw [div_lt_iff₀ h2pi_pos]; nlinarith [hθ_Ico.2]
      by_contra hgt; push Not at hgt
      have hq_le : q ≤ ⌊(q : ℝ) * θ / (2 * Real.pi)⌋₊ := by omega
      have h1 : (q : ℝ) ≤ (q : ℝ) * θ / (2 * Real.pi) :=
        (Nat.cast_le.mpr hq_le).trans (Nat.floor_le hfl_nn)
      linarith
    have hj_eq : j.1 = ⌊(q : ℝ) * θ / (2 * Real.pi)⌋₊ := min_eq_right hk_lt_q
    set A : ℝ := 2 * Real.pi * (j.1 : ℝ) / (q : ℝ)
    set B : ℝ := 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)
    have hA_le : A ≤ θ := by
      dsimp [A]; rw [hj_eq, div_le_iff₀ hq_pos]
      have h1 := Nat.floor_le hfl_nn
      have h2 := (le_div_iff₀ h2pi_pos).mp h1
      linarith
    have hθ_le_B : θ ≤ B := by
      dsimp [B]; rw [hj_eq, le_div_iff₀ hq_pos]
      have h1 := (Nat.lt_floor_add_one ((q : ℝ) * θ / (2 * Real.pi))).le
      have h2 := (div_le_iff₀ h2pi_pos).mp h1
      linarith
    have hBA : B - A = 2 * Real.pi / (q : ℝ) := by dsimp [A, B]; ring
    have hBA_le_pi : B - A ≤ Real.pi := by
      rw [hBA, div_le_iff₀ hq_pos]
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith [Real.pi_pos]
    have hsin_BA_pos : 0 < Real.sin (B - A) := by
      rw [hBA]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [div_lt_iff₀ hq_pos]; nlinarith [Real.pi_pos])
    have hreq_pos : 0 < bipyramidReq q := zero_lt_one.trans hreq_gt1
    have hzq_pos : 0 < bipyramidZq q := zero_lt_one.trans hzq_gt1
    let α : Fin 3 → ℝ :=
      ![r_xy * Real.sin (B - θ) / (bipyramidReq q * Real.sin (B - A)),
        r_xy * Real.sin (θ - A) / (bipyramidReq q * Real.sin (B - A)),
        |x 2| / bipyramidZq q]
    have hα_nn : ∀ i : Fin 3, 0 ≤ α i := by
      intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · exact div_nonneg (mul_nonneg hr_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
          (sub_nonneg.mpr hθ_le_B) (by linarith [hA_le, hBA_le_pi]))) (by positivity)
      · exact div_nonneg (mul_nonneg hr_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
          (sub_nonneg.mpr hA_le) (by linarith [hθ_le_B, hBA_le_pi]))) (by positivity)
      · exact div_nonneg (abs_nonneg _) hzq_pos.le
    have hx_comb : x = ∑ i : Fin 3, α i • bipyramidPos q (bipyramidTri q hq (j, b) i) := by
      obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j
      simp only [Int.cast_one, mul_one] at hc_nx hs_nx
      ext m
      rw [Fin.sum_univ_three]
      rcases fin3_cases m with rfl | rfl | rfl
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bipyramidTri, bipyramidPos,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two, mul_zero, add_zero, hc_nx, α]
        change x 0 =
          r_xy * Real.sin (B - θ) / (bipyramidReq q * Real.sin (B - A)) *
            (bipyramidReq q * Real.cos A) +
          r_xy * Real.sin (θ - A) / (bipyramidReq q * Real.sin (B - A)) *
            (bipyramidReq q * Real.cos B)
        rw [hx0_θ]
        have htrig : Real.sin (B - θ) * Real.cos A + Real.sin (θ - A) * Real.cos B =
            Real.sin (B - A) * Real.cos θ := by
          rw [Real.sin_sub B θ, Real.sin_sub θ A, Real.sin_sub B A]; ring
        have hterm : r_xy * Real.sin (B - θ) / (bipyramidReq q * Real.sin (B - A)) *
              (bipyramidReq q * Real.cos A) +
            r_xy * Real.sin (θ - A) / (bipyramidReq q * Real.sin (B - A)) *
              (bipyramidReq q * Real.cos B) =
            r_xy * (Real.sin (B - θ) * Real.cos A + Real.sin (θ - A) * Real.cos B) /
              Real.sin (B - A) := by
          generalize Real.sin (B - θ) = s1
          generalize Real.sin (θ - A) = s2
          generalize Real.sin (B - A) = s3 at hsin_BA_pos ⊢
          generalize Real.cos A = c1
          generalize Real.cos B = c2
          field_simp [hreq_pos.ne', hsin_BA_pos.ne']
        rw [hterm, htrig, mul_comm (Real.sin (B - A)) (Real.cos θ), ← mul_assoc,
          mul_div_cancel_right₀ _ hsin_BA_pos.ne']
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bipyramidTri, bipyramidPos,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two, mul_zero, add_zero, hs_nx, α]
        change x 1 =
          r_xy * Real.sin (B - θ) / (bipyramidReq q * Real.sin (B - A)) *
            (bipyramidReq q * Real.sin A) +
          r_xy * Real.sin (θ - A) / (bipyramidReq q * Real.sin (B - A)) *
            (bipyramidReq q * Real.sin B)
        rw [hx1_θ]
        have htrig : Real.sin (B - θ) * Real.sin A + Real.sin (θ - A) * Real.sin B =
            Real.sin (B - A) * Real.sin θ := by
          rw [Real.sin_sub B θ, Real.sin_sub θ A, Real.sin_sub B A]; ring
        have hterm : r_xy * Real.sin (B - θ) / (bipyramidReq q * Real.sin (B - A)) *
              (bipyramidReq q * Real.sin A) +
            r_xy * Real.sin (θ - A) / (bipyramidReq q * Real.sin (B - A)) *
              (bipyramidReq q * Real.sin B) =
            r_xy * (Real.sin (B - θ) * Real.sin A + Real.sin (θ - A) * Real.sin B) /
              Real.sin (B - A) := by
          generalize Real.sin (B - θ) = s1
          generalize Real.sin (θ - A) = s2
          generalize Real.sin (B - A) = s3 at hsin_BA_pos ⊢
          generalize Real.sin A = c1
          generalize Real.sin B = c2
          field_simp [hreq_pos.ne', hsin_BA_pos.ne']
        rw [hterm, htrig, mul_comm (Real.sin (B - A)) (Real.sin θ), ← mul_assoc,
          mul_div_cancel_right₀ _ hsin_BA_pos.ne']
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bipyramidTri, bipyramidPos,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, mul_zero, zero_add, α]
        dsimp [b]
        by_cases h2 : 0 ≤ x 2
        · simp [h2, abs_of_nonneg h2, div_mul_cancel₀ _ hzq_pos.ne']
        · simp [h2, abs_of_neg (not_le.mp h2)]; field_simp [hzq_pos.ne']
    have hsum_le1 : ∑ i : Fin 3, α i ≤ 1 := by
      have h1 := hx_all (j, b)
      rw [hx_comb, inner_sum] at h1
      have hcongr : (∑ i : Fin 3,
          ⟪bipyramidNormal q (j, b), α i • bipyramidPos q (bipyramidTri q hq (j, b) i)⟫) =
          ∑ i : Fin 3, α i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, hon_tri (j, b) i, mul_one]
      rwa [hcongr] at h1
    set s := ∑ i : Fin 3, α i
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hα_nn i
    rcases hs_nn.eq_or_lt with hs0 | hs_pos
    · have hα0 : ∀ i : Fin 3, α i = 0 := fun i ↦
        le_antisymm
          ((Finset.single_le_sum (fun k _ ↦ hα_nn k) (Finset.mem_univ i)).trans_eq hs0.symm)
          (hα_nn i)
      rw [hx_comb]; simpa [hα0] using h0_conv
    · have hp_c : ∑ i : Fin 3, (α i / s) • bipyramidPos q (bipyramidTri q hq (j, b) i) ∈
          convexHull ℝ (Set.range (bipyramidPos q)) := by
        refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ div_nonneg (hα_nn i) hs_pos.le) ?_
          (fun i _ ↦ subset_convexHull ℝ _ ⟨bipyramidTri q hq (j, b) i, rfl⟩)
        rw [← Finset.sum_div, div_self hs_pos.ne']
      have hrew : (∑ i : Fin 3, α i • bipyramidPos q (bipyramidTri q hq (j, b) i)) =
          (1 - s) • (0 : Euc 3) +
            s • ∑ i : Fin 3, (α i / s) • bipyramidPos q (bipyramidTri q hq (j, b) i) := by
        rw [smul_zero, zero_add, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [hx_comb, hrew]
      exact convex_convexHull ℝ _ h0_conv hp_c (sub_nonneg.mpr hsum_le1) hs_pos.le (by ring)

def bipyramidSupportData (q : ℕ) (hq : 4 ≤ q) :
    SupportTriData3 (BipyramidVert q) (BipyramidTri q) where
  vert_nonempty := ⟨Sum.inr true⟩
  tri_nonempty := ⟨(⟨0, by omega⟩, true)⟩
  pos := bipyramidPos q
  pos_inj := by
    obtain ⟨_, _, hsin_pos, _, hcos_pos, _, _, hreq_gt1, hzq_gt1, _, _, _⟩ :=
      bipyramid_trig_bounds hq
    have hreq_pos : 0 < bipyramidReq q := zero_lt_one.trans hreq_gt1
    have hzq_pos : 0 < bipyramidZq q := zero_lt_one.trans hzq_gt1
    rintro (j₁ | b₁) (j₂ | b₂) heq
    · congr 1
      have h0 := congrArg (fun w : Euc 3 ↦ w 0) heq
      have h1 := congrArg (fun w : Euc 3 ↦ w 1) heq
      simp only [bipyramidPos, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hc_eq := mul_left_cancel₀ hreq_pos.ne' h0
      have hs_eq := mul_left_cancel₀ hreq_pos.ne' h1
      have hp_eq : circleParam (2 * Real.pi * (j₁.1 : ℝ) / (q : ℝ)) =
          circleParam (2 * Real.pi * (j₂.1 : ℝ) / (q : ℝ)) := by
        apply RoundSphere.ext; apply Subtype.ext
        change circleVec _ = circleVec _
        simp [circleVec, hc_eq, hs_eq]
      have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hIco : ∀ j : Fin q,
          2 * Real.pi * (j.1 : ℝ) / (q : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := fun j ↦ by
        refine ⟨by positivity, ?_⟩
        rw [zero_add, div_lt_iff₀ hq_pos]
        have : (j.1 : ℝ) < (q : ℝ) := by exact_mod_cast j.2
        nlinarith [Real.pi_pos]
      have hang := injOn_circleParam_Ico 0 (hIco j₁) (hIco j₂) hp_eq
      have hval : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
        have hm := congrArg (· * (q : ℝ)) hang
        field_simp [hq_pos.ne'] at hm
        nlinarith [Real.pi_pos]
      exact Fin.ext (Nat.cast_injective hval)
    · exfalso
      have h2 := congrArg (fun w : Euc 3 ↦ w 2) heq
      simp only [bipyramidPos, vec3_val_two] at h2
      cases b₂ <;> simp at h2 <;> linarith
    · exfalso
      have h2 := congrArg (fun w : Euc 3 ↦ w 2) heq
      simp only [bipyramidPos, vec3_val_two] at h2
      cases b₁ <;> simp at h2 <;> linarith
    · congr 1
      have h2 := congrArg (fun w : Euc 3 ↦ w 2) heq
      simp only [bipyramidPos, vec3_val_two] at h2
      cases b₁ <;> cases b₂ <;> first | rfl | (simp at h2; linarith)
  tri := bipyramidTri q hq
  tri_inj := by
    intro ⟨j, b⟩ i₁ i₂ heq
    have hne_jn : j ≠ cycNext q (by omega) j := (cycNext_four_props hq).1 j |>.symm
    rcases fin3_cases i₁ with rfl | rfl | rfl <;>
      rcases fin3_cases i₂ with rfl | rfl | rfl <;>
      first | rfl | (simp [bipyramidTri] at heq; exact (hne_jn heq).elim) |
        (simp [bipyramidTri] at heq; exact (hne_jn heq.symm).elim) | (simp [bipyramidTri] at heq)
  tri_set_inj := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hsub
    obtain ⟨_, hnn_ne, _, _, _⟩ := cycNext_four_props hq
    obtain ⟨k₂, hk₂⟩ := hsub 2
    have hb_eq : b₂ = b₁ := by
      rcases fin3_cases k₂ with rfl | rfl | rfl <;> simp [bipyramidTri] at hk₂
      exact hk₂
    subst hb_eq
    obtain ⟨k₀, hk₀⟩ := hsub 0
    obtain ⟨k₁, hk₁⟩ := hsub 1
    have h0_or : j₂ = j₁ ∨ cycNext q (by omega) j₂ = j₁ := by
      rcases fin3_cases k₀ with rfl | rfl | rfl <;> simp [bipyramidTri] at hk₀
      · exact Or.inl hk₀
      · exact Or.inr hk₀
    have h1_or : j₂ = cycNext q (by omega) j₁ ∨
        cycNext q (by omega) j₂ = cycNext q (by omega) j₁ := by
      rcases fin3_cases k₁ with rfl | rfl | rfl <;> simp [bipyramidTri] at hk₁
      · exact Or.inl hk₁
      · exact Or.inr hk₁
    rcases h0_or with rfl | hnx2
    · rfl
    · rcases h1_or with rfl | hnx_eq
      · exact (hnn_ne j₁ hnx2).elim
      · have hj_eq := (cycEquiv q (by omega)).injective hnx_eq
        subst hj_eq; rfl
  vert_surj := by
    rintro (j | b)
    · exact ⟨(j, true), 0, rfl⟩
    · exact ⟨(⟨0, by omega⟩, b), 2, rfl⟩
  exists_tri_avoid := by
    obtain ⟨hne1, _, hnp_ne, _, _⟩ := cycNext_four_props hq
    rintro (u_j | u_b) (v_j | v_b) huv
    · have hne : u_j ≠ v_j := fun h ↦ huv (congrArg Sum.inl h)
      by_cases hnx : cycNext q (by omega) v_j = u_j
      · refine ⟨(cycPrev q (by omega) v_j, true), 1, ?_, ?_⟩
        · simp [bipyramidTri, (cycNext_cycPrev (by omega) v_j).1]
        · intro m
          rcases fin3_cases m with rfl | rfl | rfl
          · simp only [bipyramidTri, Matrix.cons_val_zero, ne_eq, Sum.inl.injEq]
            intro hp_eq
            exact hnp_ne v_j (hnx.trans hp_eq.symm)
          · simp [bipyramidTri, (cycNext_cycPrev (by omega) v_j).1, hne.symm]
          · simp [bipyramidTri]
      · refine ⟨(v_j, true), 0, rfl, fun m ↦ ?_⟩
        rcases fin3_cases m with rfl | rfl | rfl <;> simp [bipyramidTri, hne.symm, hnx]
    · let k : Fin q := cycNext q (by omega) u_j
      obtain ⟨_, hnn_ne, _, _, _⟩ := cycNext_four_props hq
      refine ⟨(k, v_b), 2, rfl, fun m ↦ ?_⟩
      rcases fin3_cases m with rfl | rfl | rfl
      · simp [bipyramidTri, k, hne1 u_j]
      · simp [bipyramidTri, k, hnn_ne u_j]
      · simp [bipyramidTri]
    · refine ⟨(v_j, !u_b), 0, rfl, fun m ↦ ?_⟩
      rcases fin3_cases m with rfl | rfl | rfl <;> simp [bipyramidTri]
    · have hb_ne : u_b ≠ v_b := fun h ↦ huv (congrArg Sum.inr h)
      refine ⟨(⟨0, by omega⟩, v_b), 2, rfl, fun m ↦ ?_⟩
      rcases fin3_cases m with rfl | rfl | rfl <;> simp [bipyramidTri, hb_ne.symm]
  normal := bipyramidNormal q
  zero_mem_conv := by
    have hmid : (1 / 2 : ℝ) • bipyramidPos q (Sum.inr true) +
        (1 / 2 : ℝ) • bipyramidPos q (Sum.inr false) = 0 := by
      ext m; fin_cases m <;> simp [bipyramidPos]
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range (bipyramidPos q))
      (subset_convexHull ℝ (Set.range (bipyramidPos q)) ⟨Sum.inr true, rfl⟩)
      (subset_convexHull ℝ (Set.range (bipyramidPos q)) ⟨Sum.inr false, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  inner_on_tri := by exact (bipyramid_inner_and_halfspace hq).1
  inner_lt_off_tri := by exact (bipyramid_inner_and_halfspace hq).2.1
  cross_ne_zero := by
    intro ⟨j, b⟩ hc0
    obtain ⟨_, _, _, _, _, _, _, hreq_gt1, hzq_gt1, _, _, _⟩ := bipyramid_trig_bounds hq
    have hreq_pos : 0 < bipyramidReq q := zero_lt_one.trans hreq_gt1
    obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j
    simp only [Int.cast_one, mul_one] at hc_nx hs_nx
    have h2 := congrArg (fun w : Euc 3 ↦ w 2) hc0
    simp only [eucCross3, bipyramidTri, bipyramidPos, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, hc_nx, hs_nx] at h2
    have htrig : Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) *
          Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) -
        Real.sin (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) *
          Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) =
        -Real.sin (2 * Real.pi / (q : ℝ)) := by
      have hsub : 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) -
          2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = 2 * Real.pi / (q : ℝ) := by ring
      rw [← hsub, Real.sin_sub]; ring
    have hsin2_pos : 0 < Real.sin (2 * Real.pi / (q : ℝ)) := by
      have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ hq_pos]; nlinarith [Real.pi_pos])
    have hprod : bipyramidReq q ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) = 0 := by
      linear_combination h2 + bipyramidReq q ^ 2 * htrig
    nlinarith [sq_pos_of_pos hreq_pos]
  halfspace_subset_conv := by exact (bipyramid_inner_and_halfspace hq).2.2
  edge_twin := by
    obtain ⟨_, hnn_ne, hnp_ne, _, _⟩ := cycNext_four_props hq
    intro u v huv ⟨⟨j, b⟩, i₀, j₀, hij₀, hi₀, hj₀⟩
    rcases fin3_cases i₀ with rfl | rfl | rfl <;>
      rcases fin3_cases j₀ with rfl | rfl | rfl
    · exact (hij₀ rfl).elim
    · subst hi₀ hj₀
      refine ⟨(j, true), (j, false), ⟨0, 1, rfl, rfl⟩, ⟨0, 1, rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;> simp [bipyramidTri] at hc
    · subst hi₀ hj₀
      refine ⟨(j, b), (cycPrev q (by omega) j, b), ⟨0, 2, rfl, rfl⟩,
        ⟨1, 2, by simp [bipyramidTri, (cycNext_cycPrev (by omega) j).1], rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;>
          simp [bipyramidTri, (cycNext_cycPrev (by omega) j).1] at hc
        · exact absurd hc.symm (hnp_ne j)
        · exact Or.inl (congrArg Sum.inl hc.symm)
      · exact Or.inr rfl
    · subst hi₀ hj₀
      refine ⟨(j, true), (j, false), ⟨1, 0, rfl, rfl⟩, ⟨1, 0, rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;> simp [bipyramidTri] at hc
    · exact (hij₀ rfl).elim
    · subst hi₀ hj₀
      set j' := cycNext q (by omega) j
      refine ⟨(j, b), (j', b), ⟨1, 2, rfl, rfl⟩, ⟨0, 2, rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;> simp [bipyramidTri, j'] at hc
        · exact Or.inl (congrArg Sum.inl hc.symm)
        · exact absurd hc (hnn_ne j)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · subst hi₀ hj₀
      refine ⟨(j, b), (cycPrev q (by omega) j, b), ⟨2, 0, rfl, rfl⟩,
        ⟨2, 1, rfl, by simp [bipyramidTri, (cycNext_cycPrev (by omega) j).1]⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · exact Or.inr rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;>
          simp [bipyramidTri, (cycNext_cycPrev (by omega) j).1] at hc
        · exact absurd hc.symm (hnp_ne j)
        · exact Or.inr (congrArg Sum.inl hc.symm)
      · exact Or.inl rfl
    · subst hi₀ hj₀
      set j' := cycNext q (by omega) j
      refine ⟨(j, b), (j', b), ⟨2, 1, rfl, rfl⟩, ⟨2, 0, rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
      rcases fin3_cases a with rfl | rfl | rfl
      · rcases fin3_cases c with rfl | rfl | rfl <;> simp [bipyramidTri, j'] at hc
        · exact Or.inr (congrArg Sum.inl hc.symm)
        · exact absurd hc (hnn_ne j)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact (hij₀ rfl).elim

/-- **Canonical $q$-Gonal Bipyramid $B_q$ (`canonicalBipyramid`, $q \ge 4$, `L1185–1191`)**:
the convex hull of $q$ equatorial vertices $v_j = (\sec(\pi / q)\cos(2\pi j / q),\,
\sec(\pi / q)\sin(2\pi j / q),\, 0)$ and $2$ polar vertices $v_\pm = (0, 0, \pm \csc(\pi / q))$ in
`Euc 3`. -/
def canonicalBipyramid (q : ℕ) (hq : 4 ≤ q) : ConvexPolytope 3 :=
  (bipyramidSupportData q hq).toPolytope

/-- Vertex equivalence `(Fin q ⊕ Bool) ≃ (canonicalBipyramid q hq).Vertex`. -/
def canonicalBipyramidVertEquiv (q : ℕ) (hq : 4 ≤ q) :
    BipyramidVert q ≃ (canonicalBipyramid q hq).Vertex :=
  Classical.choose (bipyramidSupportData q hq).facets_and_skeleton.2.2.2.2

/-- Exact combinatorial and degree invariants of `canonicalBipyramid q hq`:
$|V| = q + 2$, $|E| = 3q$, $|F| = 2q$, $\deg(v_j) = 4$, $\deg(v_\pm) = q$, and
$\delta_{\max} = q$. -/
theorem canonicalBipyramid_combinatorics (q : ℕ) (hq : 4 ≤ q) :
    let P := canonicalBipyramid q hq
    let eV := canonicalBipyramidVertEquiv q hq
    (0 : Euc 3) ∈ interior P.carrier ∧
    IsSimplicialPolytope P ∧
    (∀ v : BipyramidVert q, (eV v).1 = bipyramidPos q v) ∧
    (∀ u v : BipyramidVert q, P.oneSkeleton.Adj (eV u) (eV v) ↔
      (∃ j : Fin q,
        (u = Sum.inl j ∧ v = Sum.inl (cycNext q (by omega) j)) ∨
        (u = Sum.inl (cycNext q (by omega) j) ∧ v = Sum.inl j)) ∨
      (∃ (j : Fin q) (b : Bool),
        (u = Sum.inl j ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl j))) ∧
    (∀ j : Fin q, P.oneSkeleton.degree (eV (Sum.inl j)) = 4) ∧
    (∀ b : Bool, P.oneSkeleton.degree (eV (Sum.inr b)) = q) ∧
    Fintype.card P.Vertex = q + 2 ∧
    P.oneSkeleton.edgeFinset.card = 3 * q ∧
    Fintype.card P.Facet = 2 * q ∧
    P.oneSkeleton.maxDegree = q := by
  intro P eV
  have hspec := (bipyramidSupportData q hq).facets_and_skeleton
  obtain ⟨h0_int, hcard_V_raw, hcard_F_raw, hSimp, hex⟩ := hspec
  obtain ⟨eF, heV_val, _, hadj_raw⟩ := Classical.choose_spec hex
  have heV_def : Classical.choose hex = eV := rfl
  rw [heV_def] at heV_val hadj_raw
  have hadj_clean : ∀ u v : BipyramidVert q, P.oneSkeleton.Adj (eV u) (eV v) ↔
      (∃ j : Fin q,
        (u = Sum.inl j ∧ v = Sum.inl (cycNext q (by omega) j)) ∨
        (u = Sum.inl (cycNext q (by omega) j) ∧ v = Sum.inl j)) ∨
      (∃ (j : Fin q) (b : Bool),
        (u = Sum.inl j ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl j)) := by
    intro u v
    refine (hadj_raw u v).trans ⟨?_, ?_⟩
    · rintro ⟨⟨j, b⟩, i, k, hik, rfl, rfl⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases k with rfl | rfl | rfl
      · exact (hik rfl).elim
      · exact Or.inl ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨j, b, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨j, Or.inr ⟨rfl, rfl⟩⟩
      · exact (hik rfl).elim
      · exact Or.inr ⟨cycNext q (by omega) j, b, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨j, b, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨cycNext q (by omega) j, b, Or.inr ⟨rfl, rfl⟩⟩
      · exact (hik rfl).elim
    · rintro (⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨(j, true), 0, 1, by decide, rfl, rfl⟩
      · exact ⟨(j, true), 1, 0, by decide, rfl, rfl⟩
      · exact ⟨(j, b), 0, 2, by decide, rfl, rfl⟩
      · exact ⟨(j, b), 2, 0, by decide, rfl, rfl⟩
  have hnb_eq : ∀ j : Fin q,
      P.oneSkeleton.neighborFinset (eV (Sum.inl j)) =
        ({eV (Sum.inl (cycNext q (by omega) j)),
          eV (Sum.inl (cycPrev q (by omega) j)),
          eV (Sum.inr true),
          eV (Sum.inr false)} : Finset P.Vertex) := by
    intro j
    ext w
    rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨k, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · cases h1; exact Or.inl h2
      · injection h1 with hk
        have hk_eq : k = cycPrev q (by omega) j := by
          rw [hk, (cycNext_cycPrev (by omega) k).2]
        exact Or.inr (Or.inl (h2.trans (congrArg Sum.inl hk_eq)))
      · cases h1
        cases b
        · exact Or.inr (Or.inr (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl h2))
      · cases h1
    · rintro (h | h | h | h)
      · exact Or.inl ⟨j, Or.inl ⟨rfl, h⟩⟩
      · exact Or.inl ⟨cycPrev q (by omega) j,
          Or.inr ⟨by simp [(cycNext_cycPrev (by omega) j).1], h⟩⟩
      · exact Or.inr ⟨j, true, Or.inl ⟨rfl, h⟩⟩
      · exact Or.inr ⟨j, false, Or.inl ⟨rfl, h⟩⟩
  have hdeg_eq : ∀ j : Fin q, P.oneSkeleton.degree (eV (Sum.inl j)) = 4 := by
    intro j
    rw [← P.oneSkeleton.card_neighborFinset_eq_degree, hnb_eq j]
    have hnp_ne : cycNext q (by omega) j ≠ cycPrev q (by omega) j :=
      (cycNext_four_props hq).2.2.1 j
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [eV.injective.eq_iff]
    · simp [eV.injective.eq_iff]
    · simp [eV.injective.eq_iff, hnp_ne]
  have hnb_pol : ∀ b : Bool,
      P.oneSkeleton.neighborFinset (eV (Sum.inr b)) =
        Finset.univ.image (fun j : Fin q ↦ eV (Sum.inl j)) := by
    intro b
    ext w
    rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨k, b', ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
      · cases h1
      · cases h1
      · cases h1
      · refine ⟨k, ?_⟩
        rw [← h2, eV.apply_symm_apply]
    · rintro ⟨k, hk⟩
      have hsym : eV.symm w = Sum.inl k := (eV.injective hk).symm
      exact Or.inr ⟨k, b, Or.inr ⟨rfl, hsym⟩⟩
  have hdeg_pol : ∀ b : Bool, P.oneSkeleton.degree (eV (Sum.inr b)) = q := by
    intro b
    rw [← P.oneSkeleton.card_neighborFinset_eq_degree, hnb_pol b,
      Finset.card_image_of_injective _ (fun i k h ↦ Sum.inl.inj (eV.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard_V : Fintype.card P.Vertex = q + 2 :=
    hcard_V_raw.trans (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool])
  have hcard_F : Fintype.card P.Facet = 2 * q :=
    hcard_F_raw.trans (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
  have hcard_E : P.oneSkeleton.edgeFinset.card = 3 * q := by
    have h2E := P.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [← eV.sum_comp (fun v ↦ P.oneSkeleton.degree v), Fintype.sum_sum_type] at h2E
    simp_rw [hdeg_eq, hdeg_pol] at h2E
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul] at h2E
    omega
  have hmaxDeg : P.oneSkeleton.maxDegree = q := by
    apply le_antisymm
    · have : Nonempty P.Vertex := ⟨eV (Sum.inr true)⟩
      obtain ⟨u, hu⟩ := P.oneSkeleton.exists_maximal_degree_vertex
      rw [hu]
      rcases hv : eV.symm u with j | b
      · have hu' : u = eV (Sum.inl j) := by rw [← hv, eV.apply_symm_apply]
        rw [hu', hdeg_eq j]; exact hq
      · have hu' : u = eV (Sum.inr b) := by rw [← hv, eV.apply_symm_apply]
        rw [hu', hdeg_pol b]
    · have hle := P.oneSkeleton.degree_le_maxDegree (eV (Sum.inr true))
      rwa [hdeg_pol true] at hle
  exact ⟨h0_int, hSimp, heV_val, hadj_clean, hdeg_eq, hdeg_pol, hcard_V, hcard_E, hcard_F,
    hmaxDeg⟩

def bipyramidTangencyRaw (q : ℕ) (_hq : 4 ≤ q) :
    BipyramidVert q → BipyramidVert q → Euc 3
  | Sum.inl i, Sum.inl k => (1 / 2 : ℝ) • (bipyramidPos q (Sum.inl i) + bipyramidPos q (Sum.inl k))
  | Sum.inl j, Sum.inr b =>
      Real.cos (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inl j) +
        Real.sin (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inr b)
  | Sum.inr b, Sum.inl j =>
      Real.cos (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inl j) +
        Real.sin (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inr b)
  | Sum.inr b₁, Sum.inr b₂ =>
      (1 / 2 : ℝ) • (bipyramidPos q (Sum.inr b₁) + bipyramidPos q (Sum.inr b₂))

def bipyramidTangencyPoint (q : ℕ) (hq : 4 ≤ q) :
    Sym2 (canonicalBipyramid q hq).Vertex → Euc 3 :=
  let eV := canonicalBipyramidVertEquiv q hq
  Sym2.lift ⟨fun u v ↦ bipyramidTangencyRaw q hq (eV.symm u) (eV.symm v), by
    have hcomm : ∀ a b : BipyramidVert q,
        bipyramidTangencyRaw q hq a b = bipyramidTangencyRaw q hq b a := by
      rintro (i | b₁) (k | b₂) <;> simp [bipyramidTangencyRaw, add_comm]
    exact fun u v ↦ hcomm (eV.symm u) (eV.symm v)⟩

/-- **Unit-Midsphere Canonical Realization `canonicalBipyramid_midsphere`** (`L1189–1191`):
every edge of `canonicalBipyramid q hq` (`4 ≤ q`) is tangent to $S^2(0, 1)$ at a segment interior
point (`HasEdgeSegmentTangency`) with centroid `0`. -/
def canonicalBipyramid_midsphere (q : ℕ) (hq : 4 ≤ q) :
    CanonicalMidsphere3 (canonicalBipyramid q hq) where
  P_can := canonicalBipyramid q hq
  iso := SimpleGraph.Iso.refl
  c := 0
  c_mem_interior := (canonicalBipyramid_combinatorics q hq).1
  r_mid := 1
  r_mid_pos := one_pos
  tangencyPoint := bipyramidTangencyPoint q hq
  tangency_mem_sphere := by
    set P := canonicalBipyramid q hq
    set eV := canonicalBipyramidVertEquiv q hq
    obtain ⟨_, _, _, hadj_clean, _, _, _, _, _, _⟩ := canonicalBipyramid_combinatorics q hq
    obtain ⟨_, _, hsin_pos, _, hcos_pos, _, _, _, _, _, _, _⟩ := bipyramid_trig_bounds hq
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : P.oneSkeleton.Adj u v := P.oneSkeleton.mem_edgeSet.mp he
      have hadj' : P.oneSkeleton.Adj (eV (eV.symm u)) (eV (eV.symm v)) := by
        simpa [eV.apply_symm_apply] using hadj
      rw [hadj_clean] at hadj'
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖bipyramidTangencyPoint q hq s(u, v)‖ ^ 2 = 1 := by
        change ‖bipyramidTangencyRaw q hq (eV.symm u) (eV.symm v)‖ ^ 2 = 1
        rcases hadj' with (⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;>
          rw [h1, h2]
        · obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j
          simp only [Int.cast_one, mul_one] at hc_nx hs_nx
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two,
            smul_eq_mul, add_zero, mul_zero, norm_zero, zero_pow two_ne_zero, Real.norm_eq_abs,
            sq_abs, hc_nx, hs_nx]
          have hcos_d : Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
                Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) +
              Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
                Real.sin (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) =
              Real.cos (2 * Real.pi / (q : ℝ)) := by
            have hsub : 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) -
                2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = 2 * Real.pi / (q : ℝ) := by ring
            rw [← hsub, Real.cos_sub]; ring
          have hc1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
          have hc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ))
          have hdouble : 1 + Real.cos (2 * Real.pi / (q : ℝ)) =
              2 * Real.cos (Real.pi / (q : ℝ)) ^ 2 := by
            have hd := Real.cos_two_mul (Real.pi / (q : ℝ))
            rw [show 2 * (Real.pi / (q : ℝ)) = 2 * Real.pi / (q : ℝ) by ring] at hd
            linarith
          dsimp [bipyramidReq]
          field_simp [hcos_pos.ne']
          linear_combination hc1 + hc2 + 2 * hcos_d + 2 * hdouble
        · obtain ⟨hc_nx, hs_nx⟩ := cos_sin_cycNext (q := q) (by omega) (1 : ℤ) j
          simp only [Int.cast_one, mul_one] at hc_nx hs_nx
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two,
            smul_eq_mul, add_zero, mul_zero, norm_zero, zero_pow two_ne_zero, Real.norm_eq_abs,
            sq_abs, hc_nx, hs_nx]
          have hcos_d : Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
                Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) +
              Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) *
                Real.sin (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ)) =
              Real.cos (2 * Real.pi / (q : ℝ)) := by
            have hsub : 2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ) -
                2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = 2 * Real.pi / (q : ℝ) := by ring
            rw [← hsub, Real.cos_sub]; ring
          have hc1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
          have hc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * ((j.1 : ℝ) + 1) / (q : ℝ))
          have hdouble : 1 + Real.cos (2 * Real.pi / (q : ℝ)) =
              2 * Real.cos (Real.pi / (q : ℝ)) ^ 2 := by
            have hd := Real.cos_two_mul (Real.pi / (q : ℝ))
            rw [show 2 * (Real.pi / (q : ℝ)) = 2 * Real.pi / (q : ℝ) by ring] at hd
            linarith
          dsimp [bipyramidReq]
          field_simp [hcos_pos.ne']
          linear_combination hc1 + hc2 + 2 * hcos_d + 2 * hdouble
        · have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
          have hc_a := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          cases b <;>
            simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.add_apply, PiLp.smul_apply,
              Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
              smul_eq_mul, mul_zero, add_zero, zero_add, ↓reduceIte, Bool.false_eq_true,
              Real.norm_eq_abs, sq_abs, bipyramidReq, bipyramidZq] <;>
            (generalize 2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = α_j at hc_j ⊢;
             field_simp [hcos_pos.ne', hsin_pos.ne'];
             linear_combination Real.cos (Real.pi / (q : ℝ)) ^ 2 * hc_j + hc_a)
        · have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
          have hc_a := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          cases b <;>
            simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.add_apply, PiLp.smul_apply,
              Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
              smul_eq_mul, mul_zero, add_zero, zero_add, ↓reduceIte, Bool.false_eq_true,
              Real.norm_eq_abs, sq_abs, bipyramidReq, bipyramidZq] <;>
            (generalize 2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = α_j at hc_j ⊢;
             field_simp [hcos_pos.ne', hsin_pos.ne'];
             linear_combination Real.cos (Real.pi / (q : ℝ)) ^ 2 * hc_j + hc_a)
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  tangency_on_edge_line_orth := by
    set P := canonicalBipyramid q hq
    set eV := canonicalBipyramidVertEquiv q hq
    obtain ⟨_, _, heV_val, hadj_clean, _, _, _, _, _, _⟩ := canonicalBipyramid_combinatorics q hq
    obtain ⟨_, _, hsin_pos, _, hcos_pos, _, _, _, _, _, _, _⟩ := bipyramid_trig_bounds hq
    have heuc3_inner : ∀ x y : Euc 3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    intro u v hadj
    have hadj' : P.oneSkeleton.Adj (eV (eV.symm u)) (eV (eV.symm v)) := by
      simpa [eV.apply_symm_apply] using hadj
    rw [hadj_clean] at hadj'
    have hu_pos : u.1 = bipyramidPos q (eV.symm u) := by
      rw [← heV_val (eV.symm u), eV.apply_symm_apply]
    have hv_pos : v.1 = bipyramidPos q (eV.symm v) := by
      rw [← heV_val (eV.symm v), eV.apply_symm_apply]
    have hseg_mem : bipyramidTangencyPoint q hq s(u, v) ∈ segment ℝ u.1 v.1 := by
      change bipyramidTangencyRaw q hq (eV.symm u) (eV.symm v) ∈ segment ℝ u.1 v.1
      rw [hu_pos, hv_pos]
      rcases h1 : eV.symm u with i | b₁ <;> rcases h2 : eV.symm v with k | b₂
      · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by simp [bipyramidTangencyRaw, smul_add]⟩
      · exact ⟨Real.cos (Real.pi / (q : ℝ)) ^ 2, Real.sin (Real.pi / (q : ℝ)) ^ 2,
          sq_nonneg _, sq_nonneg _, Real.cos_sq_add_sin_sq _, rfl⟩
      · exact ⟨Real.sin (Real.pi / (q : ℝ)) ^ 2, Real.cos (Real.pi / (q : ℝ)) ^ 2,
          sq_nonneg _, sq_nonneg _, Real.sin_sq_add_cos_sq _,
          by simp [bipyramidTangencyRaw, add_comm]⟩
      · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by simp [bipyramidTangencyRaw, smul_add]⟩
    refine ⟨convexHull_subset_affineSpan ({u.1, v.1} : Set (Euc 3))
      (by rw [convexHull_pair]; exact hseg_mem), ?_⟩
    rw [sub_zero, hu_pos, hv_pos, heuc3_inner]
    dsimp only [bipyramidTangencyPoint, Sym2.lift_mk]
    have heV_def : canonicalBipyramidVertEquiv q hq = eV := rfl
    rw [heV_def]
    rcases hadj' with (⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;>
      rw [h1, h2]
    · have hc_nx :=
        Real.sin_sq_add_cos_sq (2 * Real.pi * ((cycNext q (by omega) j).1 : ℝ) / (q : ℝ))
      have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
      simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two, smul_eq_mul]
      linear_combination (1 / 2) * bipyramidReq q ^ 2 * (hc_nx - hc_j)
    · have hc_nx :=
        Real.sin_sq_add_cos_sq (2 * Real.pi * ((cycNext q (by omega) j).1 : ℝ) / (q : ℝ))
      have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
      simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two, smul_eq_mul]
      linear_combination (1 / 2) * bipyramidReq q ^ 2 * (hc_j - hc_nx)
    · have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
      cases b <;>
        simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
          PiLp.sub_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
          smul_eq_mul, ↓reduceIte, Bool.false_eq_true, bipyramidReq, bipyramidZq] <;>
        (generalize 2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = α_j at hc_j ⊢;
         field_simp [hcos_pos.ne', hsin_pos.ne'];
         linear_combination -Real.cos (Real.pi / (q : ℝ)) * Real.sin (Real.pi / (q : ℝ)) * hc_j)
    · have hc_j := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
      cases b <;>
        simp only [bipyramidTangencyRaw, bipyramidPos, PiLp.smul_apply, PiLp.add_apply,
          PiLp.sub_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
          smul_eq_mul, ↓reduceIte, Bool.false_eq_true, bipyramidReq, bipyramidZq] <;>
        (generalize 2 * Real.pi * (j.1 : ℝ) / (q : ℝ) = α_j at hc_j ⊢;
         field_simp [hcos_pos.ne', hsin_pos.ne'];
         linear_combination Real.cos (Real.pi / (q : ℝ)) * Real.sin (Real.pi / (q : ℝ)) * hc_j)
  centroid_balanced := by
    -- Partition `edgeFinset` into equatorial (`Fin q`) + polar (`Fin q × Bool`):
    set P := canonicalBipyramid q hq
    set eV := canonicalBipyramidVertEquiv q hq
    obtain ⟨_, _, _, hadj_clean, _, _, _, _, _, _⟩ := canonicalBipyramid_combinatorics q hq
    simp_rw [sub_zero]
    let eqEdge (j : Fin q) : Sym2 P.Vertex :=
      s(eV (Sum.inl j), eV (Sum.inl (cycNext q (by omega) j)))
    let polEdge (p : Fin q × Bool) : Sym2 P.Vertex :=
      s(eV (Sum.inl p.1), eV (Sum.inr p.2))
    let S_eq : Finset (Sym2 P.Vertex) := Finset.univ.image eqEdge
    let S_pol : Finset (Sym2 P.Vertex) := Finset.univ.image polEdge
    have heq_inj : Function.Injective eqEdge := by
      intro j₁ j₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Sum.inl.inj (eV.injective h1)
      · exfalso
        have ha : j₁ = cycNext q (by omega) j₂ := Sum.inl.inj (eV.injective h1)
        have hb : cycNext q (by omega) j₁ = j₂ := Sum.inl.inj (eV.injective h2)
        exact (cycNext_four_props hq).2.1 j₂ ((congrArg (cycNext q (by omega)) ha).symm.trans hb)
    have hpol_inj : Function.Injective polEdge := by
      rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj (eV.injective h1)) (Sum.inr.inj (eV.injective h2))
      · exact absurd (eV.injective h1) (by simp)
    have hdisj : Disjoint S_eq S_pol := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨j₂, b₂⟩, _, heq⟩ := Finset.mem_image.mp he2
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd (eV.injective h2) (by simp)
      · exact absurd (eV.injective h2) (by simp)
    have hunion : P.oneSkeleton.edgeFinset = S_eq ∪ S_pol := by
      ext e
      rw [Finset.mem_union]
      induction e using Sym2.ind with
      | _ u v =>
        rw [P.oneSkeleton.mem_edgeFinset, P.oneSkeleton.mem_edgeSet]
        have hiff : P.oneSkeleton.Adj u v ↔
            P.oneSkeleton.Adj (eV (eV.symm u)) (eV (eV.symm v)) := by
          simp [eV.apply_symm_apply]
        rw [hiff, hadj_clean]
        constructor
        · rintro (⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
          · left; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
            dsimp [eqEdge]; rw [← h1, ← h2, eV.apply_symm_apply, eV.apply_symm_apply]
          · left; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
            dsimp [eqEdge]; rw [← h1, ← h2, eV.apply_symm_apply, eV.apply_symm_apply, Sym2.eq_swap]
          · right; refine Finset.mem_image.mpr ⟨(j, b), Finset.mem_univ _, ?_⟩
            dsimp [polEdge]; rw [← h1, ← h2, eV.apply_symm_apply, eV.apply_symm_apply]
          · right; refine Finset.mem_image.mpr ⟨(j, b), Finset.mem_univ _, ?_⟩
            dsimp [polEdge]; rw [← h1, ← h2, eV.apply_symm_apply, eV.apply_symm_apply, Sym2.eq_swap]
        · rintro (he1 | he2)
          · obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp he1
            rcases Sym2.eq_iff.mp hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1 h2; left; exact ⟨j, Or.inl ⟨by simp, by simp⟩⟩
            · subst h1 h2; left; exact ⟨j, Or.inr ⟨by simp, by simp⟩⟩
          · obtain ⟨⟨j, b⟩, _, hp_eq⟩ := Finset.mem_image.mp he2
            rcases Sym2.eq_iff.mp hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1 h2; right; exact ⟨j, b, Or.inl ⟨by simp, by simp⟩⟩
            · subst h1 h2; right; exact ⟨j, b, Or.inr ⟨by simp, by simp⟩⟩
    have hsum_pos_eq : (∑ j : Fin q, bipyramidPos q (Sum.inl j)) = 0 := by
      obtain ⟨hc_sum, hs_sum⟩ := sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := 1)
        (by omega) le_rfl (by omega)
      simp only [Nat.cast_one, mul_one] at hc_sum hs_sum
      ext m
      have hcoord : (∑ j : Fin q, bipyramidPos q (Sum.inl j)) m =
          ∑ j : Fin q, bipyramidPos q (Sum.inl j) m := by
        have hrec : ∀ s : Finset (Fin q),
            (∑ j ∈ s, bipyramidPos q (Sum.inl j)) m =
              ∑ j ∈ s, bipyramidPos q (Sum.inl j) m := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        exact hrec Finset.univ
      rw [hcoord, PiLp.zero_apply]
      rcases fin3_cases m with rfl | rfl | rfl
      · simp only [bipyramidPos, Matrix.cons_val_zero, ← Finset.mul_sum, hc_sum, mul_zero]
      · simp only [bipyramidPos, vec3_val_one, ← Finset.mul_sum, hs_sum, mul_zero]
      · simp [bipyramidPos]
    have hsum_nx : (∑ j : Fin q, bipyramidPos q (Sum.inl (cycNext q (by omega) j))) = 0 := by
      have hbij := (cycEquiv q (by omega)).sum_comp (fun j ↦ bipyramidPos q (Sum.inl j))
      simpa [cycEquiv, hsum_pos_eq] using hbij
    have hsum_eq : (∑ j : Fin q, bipyramidTangencyPoint q hq (eqEdge j)) = 0 := by
      have hterm : ∀ j : Fin q, bipyramidTangencyPoint q hq (eqEdge j) =
          (1 / 2 : ℝ) • (bipyramidPos q (Sum.inl j) +
            bipyramidPos q (Sum.inl (cycNext q (by omega) j))) := fun j ↦ by
        dsimp only [eqEdge, eV, bipyramidTangencyPoint, Sym2.lift_mk]
        simp [bipyramidTangencyRaw]
      simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, hsum_pos_eq, hsum_nx, add_zero,
        smul_zero]
    have hsum_pol : (∑ p : Fin q × Bool, bipyramidTangencyPoint q hq (polEdge p)) = 0 := by
      have hterm : ∀ (j : Fin q) (b : Bool),
          bipyramidTangencyPoint q hq (polEdge (j, b)) =
            Real.cos (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inl j) +
              Real.sin (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inr b) := fun j b ↦ by
        dsimp only [polEdge, eV, bipyramidTangencyPoint, Sym2.lift_mk]
        simp [bipyramidTangencyRaw]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin q,
          (∑ b : Bool, bipyramidTangencyPoint q hq (polEdge (j, b))) =
            (2 * Real.cos (Real.pi / (q : ℝ)) ^ 2) • bipyramidPos q (Sum.inl j) := fun j ↦ by
        rw [Fintype.sum_bool, hterm j true, hterm j false]
        have hp_zero : bipyramidPos q (Sum.inr true) + bipyramidPos q (Sum.inr false) = 0 := by
          ext m; fin_cases m <;> simp [bipyramidPos]
        calc (Real.cos (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inl j) +
                Real.sin (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inr true)) +
              (Real.cos (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inl j) +
                Real.sin (Real.pi / (q : ℝ)) ^ 2 • bipyramidPos q (Sum.inr false))
            = (2 * Real.cos (Real.pi / (q : ℝ)) ^ 2) • bipyramidPos q (Sum.inl j) +
                Real.sin (Real.pi / (q : ℝ)) ^ 2 •
                  (bipyramidPos q (Sum.inr true) + bipyramidPos q (Sum.inr false)) := by module
          _ = (2 * Real.cos (Real.pi / (q : ℝ)) ^ 2) • bipyramidPos q (Sum.inl j) := by
              rw [hp_zero, smul_zero, add_zero]
      simp_rw [hinner, ← Finset.smul_sum, hsum_pos_eq, smul_zero]
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ heq_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hpol_inj h),
      hsum_eq, hsum_pol, add_zero]

/-- Exact canonical circumradius $R_{\mathrm{can}}(B_q) = \csc(\pi / q)$, tangent lengths
$t_{v_j} = \tan(\pi / q)$ and $t_{v_\pm} = \cot(\pi / q)$, and segment tangency of
`canonicalBipyramid_midsphere` (`L1189–1191`). -/
theorem canonicalBipyramid_midsphere_props (q : ℕ) (hq : 4 ≤ q) :
    let C := canonicalBipyramid_midsphere q hq
    let eV := canonicalBipyramidVertEquiv q hq
    C.HasEdgeSegmentTangency ∧
    (∀ j : Fin q, C.canVertexNormRatio (eV (Sum.inl j)) = bipyramidReq q) ∧
    (∀ b : Bool, C.canVertexNormRatio (eV (Sum.inr b)) = bipyramidZq q) ∧
    (∀ j : Fin q, C.canTangentLen (eV (Sum.inl j)) = Real.tan (Real.pi / (q : ℝ))) ∧
    (∀ b : Bool, C.canTangentLen (eV (Sum.inr b)) = (Real.tan (Real.pi / (q : ℝ)))⁻¹) ∧
    C.canCircumradius = bipyramidZq q := by
  intro C eV
  obtain ⟨_, _, heV_val, _, _, _, _, _, _, _⟩ := canonicalBipyramid_combinatorics q hq
  have heV_def : canonicalBipyramidVertEquiv q hq = eV := rfl
  rw [heV_def] at heV_val
  obtain ⟨_, _, hsin_pos, _, hcos_pos, _, _, hreq_gt1, hzq_gt1, hreq_le_zq, _, _⟩ :=
    bipyramid_trig_bounds hq
  have hreq_pos : 0 < bipyramidReq q := zero_lt_one.trans hreq_gt1
  have hzq_pos : 0 < bipyramidZq q := zero_lt_one.trans hzq_gt1
  have hseg : C.HasEdgeSegmentTangency := by
    intro (u : (canonicalBipyramid q hq).Vertex) (v : (canonicalBipyramid q hq).Vertex) _
    have hu_pos : u.1 = bipyramidPos q (eV.symm u) := by
      rw [← heV_val (eV.symm u), eV.apply_symm_apply]
    have hv_pos : v.1 = bipyramidPos q (eV.symm v) := by
      rw [← heV_val (eV.symm v), eV.apply_symm_apply]
    change bipyramidTangencyRaw q hq (eV.symm u) (eV.symm v) ∈ segment ℝ u.1 v.1
    rw [hu_pos, hv_pos]
    rcases h1 : eV.symm u with i | b₁ <;> rcases h2 : eV.symm v with k | b₂
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by simp [bipyramidTangencyRaw, smul_add]⟩
    · exact ⟨Real.cos (Real.pi / (q : ℝ)) ^ 2, Real.sin (Real.pi / (q : ℝ)) ^ 2,
        sq_nonneg _, sq_nonneg _, Real.cos_sq_add_sin_sq _, rfl⟩
    · exact ⟨Real.sin (Real.pi / (q : ℝ)) ^ 2, Real.cos (Real.pi / (q : ℝ)) ^ 2,
        sq_nonneg _, sq_nonneg _, Real.sin_sq_add_cos_sq _,
        by simp [bipyramidTangencyRaw, add_comm]⟩
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by simp [bipyramidTangencyRaw, smul_add]⟩
  have hratio_eq : ∀ j : Fin q, C.canVertexNormRatio (eV (Sum.inl j)) = bipyramidReq q := fun j ↦ by
    change dist (eV (Sum.inl j)).1 0 / 1 = bipyramidReq q
    rw [div_one, dist_zero_right, heV_val (Sum.inl j)]
    have hsq : ‖bipyramidPos q (Sum.inl j)‖ ^ 2 = bipyramidReq q ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [bipyramidPos, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec3_val_two, Real.norm_eq_abs, sq_abs]
      linear_combination bipyramidReq q ^ 2 *
        Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
    exact (sq_eq_sq₀ (norm_nonneg _) hreq_pos.le).mp hsq
  have hratio_pol : ∀ b : Bool, C.canVertexNormRatio (eV (Sum.inr b)) = bipyramidZq q := fun b ↦ by
    change dist (eV (Sum.inr b)).1 0 / 1 = bipyramidZq q
    rw [div_one, dist_zero_right, heV_val (Sum.inr b)]
    have hsq : ‖bipyramidPos q (Sum.inr b)‖ ^ 2 = bipyramidZq q ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      cases b <;> simp [bipyramidPos, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) hzq_pos.le).mp hsq
  have htan_pos : 0 < Real.tan (Real.pi / (q : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have htan_eq : ∀ j : Fin q, C.canTangentLen (eV (Sum.inl j)) = Real.tan (Real.pi / (q : ℝ)) :=
    fun j ↦ by
      unfold CanonicalMidsphere3.canTangentLen
      rw [hratio_eq j]
      have hsq : bipyramidReq q ^ 2 - 1 = Real.tan (Real.pi / (q : ℝ)) ^ 2 := by
        rw [bipyramidReq, Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne']
        linear_combination -Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
      rw [hsq, Real.sqrt_sq htan_pos.le]
  have htan_pol : ∀ b : Bool,
      C.canTangentLen (eV (Sum.inr b)) = (Real.tan (Real.pi / (q : ℝ)))⁻¹ := fun b ↦ by
    unfold CanonicalMidsphere3.canTangentLen
    rw [hratio_pol b]
    have hsq : bipyramidZq q ^ 2 - 1 = ((Real.tan (Real.pi / (q : ℝ)))⁻¹) ^ 2 := by
      rw [bipyramidZq, Real.tan_eq_sin_div_cos, inv_div]
      field_simp [hsin_pos.ne']
      linear_combination -Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
    rw [hsq, Real.sqrt_sq (inv_pos.mpr htan_pos).le]
  have hR_can : C.canCircumradius = bipyramidZq q := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun (u : (canonicalBipyramid q hq).Vertex) _ ↦ ?_
      rcases hv : eV.symm u with j | b
      · have hu : u = eV (Sum.inl j) := by rw [← hv, eV.apply_symm_apply]
        rw [hu, hratio_eq j]; exact hreq_le_zq
      · have hu : u = eV (Sum.inr b) := by rw [← hv, eV.apply_symm_apply]
        rw [hu, hratio_pol b]
    · have hle := C.canVertexNormRatio_le_canCircumradius (eV (Sum.inr true))
      rwa [hratio_pol true] at hle
  exact ⟨hseg, hratio_eq, hratio_pol, htan_eq, htan_pol, hR_can⟩

private lemma bipyramid_mulVec_formulas (q : ℕ) (hq : 4 ≤ q)
    (f : (canonicalBipyramid q hq).Vertex → ℝ) :
    let P := canonicalBipyramid q hq
    let eV := canonicalBipyramidVertEquiv q hq
    (∀ j : Fin q,
      (simpleRandomWalk P).mulVec f (eV (Sum.inl j)) =
        (1 / 4 : ℝ) *
          (f (eV (Sum.inl (cycNext q (by omega) j))) +
            f (eV (Sum.inl (cycPrev q (by omega) j))) +
            f (eV (Sum.inr true)) + f (eV (Sum.inr false)))) ∧
    (∀ b : Bool,
      (simpleRandomWalk P).mulVec f (eV (Sum.inr b)) =
        (1 / (q : ℝ)) * ∑ j : Fin q, f (eV (Sum.inl j))) := by
  intro P eV
  dsimp only [P] at *
  obtain ⟨_, _, _, hadj_clean, hdeg_eq, hdeg_pol, _, _, _, _⟩ :=
    canonicalBipyramid_combinatorics q hq
  have heV_def : canonicalBipyramidVertEquiv q hq = eV := rfl
  rw [heV_def] at hadj_clean hdeg_eq hdeg_pol
  have hrow_nb : ∀ u : P.Vertex,
      (simpleRandomWalk P).mulVec f u =
        (1 / (P.oneSkeleton.degree u : ℝ)) *
          ∑ v ∈ P.oneSkeleton.neighborFinset u, f v := fun u ↦ by
    change (∑ v : P.Vertex,
      (if P.oneSkeleton.Adj u v then 1 / (P.oneSkeleton.degree u : ℝ) else 0) * f v) = _
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr ?_ fun v _ ↦ rfl)
    ext v; simp [SimpleGraph.mem_neighborFinset]
  have hnb_eq : ∀ j : Fin q,
      P.oneSkeleton.neighborFinset (eV (Sum.inl j)) =
        ({eV (Sum.inl (cycNext q (by omega) j)),
          eV (Sum.inl (cycPrev q (by omega) j)),
          eV (Sum.inr true),
          eV (Sum.inr false)} : Finset P.Vertex) := by
    intro j; ext w
    rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨k, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · cases h1; exact Or.inl h2
      · injection h1 with hk
        have hk_eq : k = cycPrev q (by omega) j := by
          rw [hk, (cycNext_cycPrev (by omega) k).2]
        exact Or.inr (Or.inl (h2.trans (congrArg Sum.inl hk_eq)))
      · cases h1; cases b
        · exact Or.inr (Or.inr (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl h2))
      · cases h1
    · rintro (h | h | h | h)
      · exact Or.inl ⟨j, Or.inl ⟨rfl, h⟩⟩
      · exact Or.inl ⟨cycPrev q (by omega) j,
          Or.inr ⟨by simp [(cycNext_cycPrev (by omega) j).1], h⟩⟩
      · exact Or.inr ⟨j, true, Or.inl ⟨rfl, h⟩⟩
      · exact Or.inr ⟨j, false, Or.inl ⟨rfl, h⟩⟩
  have hnb_pol : ∀ b : Bool,
      P.oneSkeleton.neighborFinset (eV (Sum.inr b)) =
        Finset.univ.image (fun j : Fin q ↦ eV (Sum.inl j)) := by
    intro b; ext w
    rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨k, b', ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
      · cases h1
      · cases h1
      · cases h1
      · exact ⟨k, by rw [← h2, eV.apply_symm_apply]⟩
    · rintro ⟨k, hk⟩
      have hsym : eV.symm w = Sum.inl k := (eV.injective hk).symm
      exact Or.inr ⟨k, b, Or.inr ⟨rfl, hsym⟩⟩
  refine ⟨fun j ↦ ?_, fun b ↦ ?_⟩
  · rw [hrow_nb, hdeg_eq j, Nat.cast_ofNat, hnb_eq j]
    have hnp_ne : cycNext q (by omega) j ≠ cycPrev q (by omega) j :=
      (cycNext_four_props hq).2.2.1 j
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [eV.injective.eq_iff]
    · simp [eV.injective.eq_iff]
    · simp [eV.injective.eq_iff, hnp_ne]
  · rw [hrow_nb, hdeg_pol b, hnb_pol b,
      Finset.sum_image (fun i _ k _ h ↦ Sum.inl.inj (eV.injective h))]

private lemma bipyramid_eigenvectors (q : ℕ) (hq : 4 ≤ q) :
    let P := canonicalBipyramid q hq
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (1 : ℝ) • f) ∧
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (0 : ℝ) • f) ∧
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (-1 / 2 : ℝ) • f) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
      ∃ f : P.Vertex → ℝ, f ≠ 0 ∧
        (simpleRandomWalk P).mulVec f =
          ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ))) • f) := by
  intro P
  dsimp only [P] at *
  set eV := canonicalBipyramidVertEquiv q hq
  have heV_def : canonicalBipyramidVertEquiv q hq = eV := rfl
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcheck_eig : ∀ (f : (canonicalBipyramid q hq).Vertex → ℝ) (lam : ℝ),
      (∀ j : Fin q,
        (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f (eV (Sum.inl j)) =
          lam * f (eV (Sum.inl j))) →
      (∀ b : Bool,
        (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f (eV (Sum.inr b)) =
          lam * f (eV (Sum.inr b))) →
      (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f = lam • f := by
    intro f lam heq hpol
    ext u
    rcases hv : eV.symm u with j | b
    · have hu : u = eV (Sum.inl j) := by rw [← hv, eV.apply_symm_apply]
      rw [hu, Pi.smul_apply, smul_eq_mul, heq j]
    · have hu : u = eV (Sum.inr b) := by rw [← hv, eV.apply_symm_apply]
      rw [hu, Pi.smul_apply, smul_eq_mul, hpol b]
  have heig1 :
      ∃ f : (canonicalBipyramid q hq).Vertex → ℝ,
        f ≠ 0 ∧ (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f = (1 : ℝ) • f := by
    let f1 : (canonicalBipyramid q hq).Vertex → ℝ := fun _ ↦ 1
    obtain ⟨hm_eq, hm_pol⟩ := bipyramid_mulVec_formulas q hq f1
    rw [heV_def] at hm_eq hm_pol
    refine ⟨f1, fun h0 ↦ one_ne_zero (congrFun h0 (eV (Sum.inr true))),
      hcheck_eig f1 1 (fun j ↦ ?_) (fun b ↦ ?_)⟩
    · rw [hm_eq j]; dsimp [f1]; ring
    · rw [hm_pol b]; simp [f1, hq_pos.ne']
  have heig0 :
      ∃ f : (canonicalBipyramid q hq).Vertex → ℝ,
        f ≠ 0 ∧ (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f = (0 : ℝ) • f := by
    let f0 : (canonicalBipyramid q hq).Vertex → ℝ := fun u ↦
      match eV.symm u with
      | Sum.inl _ => 0
      | Sum.inr true => 1
      | Sum.inr false => -1
    obtain ⟨hm_eq, hm_pol⟩ := bipyramid_mulVec_formulas q hq f0
    rw [heV_def] at hm_eq hm_pol
    have hf0_ne : f0 ≠ 0 := by
      intro h0
      have hv := congrFun h0 (eV (Sum.inr true))
      simp [f0, eV.symm_apply_apply] at hv
    refine ⟨f0, hf0_ne, hcheck_eig f0 0 (fun j ↦ ?_) (fun b ↦ ?_)⟩
    · rw [hm_eq j]; simp [f0, eV.symm_apply_apply]
    · rw [hm_pol b]; simp [f0, eV.symm_apply_apply]
  have heig_neg :
      ∃ f : (canonicalBipyramid q hq).Vertex → ℝ,
        f ≠ 0 ∧ (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f = (-1 / 2 : ℝ) • f := by
    let fb : (canonicalBipyramid q hq).Vertex → ℝ := fun u ↦
      match eV.symm u with
      | Sum.inl _ => 1
      | Sum.inr _ => -2
    obtain ⟨hm_eq, hm_pol⟩ := bipyramid_mulVec_formulas q hq fb
    rw [heV_def] at hm_eq hm_pol
    have hfb_ne : fb ≠ 0 := by
      intro h0
      have hv := congrFun h0 (eV (Sum.inl ⟨0, by omega⟩))
      simp [fb, eV.symm_apply_apply] at hv
    refine ⟨fb, hfb_ne, hcheck_eig fb (-1 / 2) (fun j ↦ ?_) (fun b ↦ ?_)⟩
    · rw [hm_eq j]; simp [fb, eV.symm_apply_apply]; ring
    · rw [hm_pol b]; simp [fb, eV.symm_apply_apply]; field_simp [hq_pos.ne']
  have heig_modes : ∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
      ∃ f : (canonicalBipyramid q hq).Vertex → ℝ, f ≠ 0 ∧
        (simpleRandomWalk (canonicalBipyramid q hq)).mulVec f =
          ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ))) • f := by
    intro r hr1 hrq
    let fr : (canonicalBipyramid q hq).Vertex → ℝ := fun u ↦
      match eV.symm u with
      | Sum.inl j => Real.cos (2 * Real.pi * (r : ℝ) * (j.1 : ℝ) / (q : ℝ))
      | Sum.inr _ => 0
    obtain ⟨hm_eq, hm_pol⟩ := bipyramid_mulVec_formulas q hq fr
    rw [heV_def] at hm_eq hm_pol
    have hfr_ne : fr ≠ 0 := by
      intro h0
      have hv := congrFun h0 (eV (Sum.inl ⟨0, by omega⟩))
      simp [fr, eV.symm_apply_apply] at hv
    refine ⟨fr, hfr_ne,
      hcheck_eig fr ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)))
        (fun j ↦ ?_) (fun b ↦ ?_)⟩
    · rw [hm_eq j]
      simp only [fr, eV.symm_apply_apply]
      have hnx := (cos_sin_cycNext (q := q) (by omega) (r : ℤ) j).1
      have hpr := (cos_sin_cycPrev (q := q) (by omega) (r : ℤ) j).1
      simp only [Int.cast_natCast] at hnx hpr
      have ha : 2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) + 1) / (q : ℝ) =
          (2 * Real.pi * (r : ℝ) * (j.1 : ℝ) / (q : ℝ)) +
            (2 * Real.pi * (r : ℝ) / (q : ℝ)) := by ring
      have hb : 2 * Real.pi * (r : ℝ) * ((j.1 : ℝ) - 1) / (q : ℝ) =
          (2 * Real.pi * (r : ℝ) * (j.1 : ℝ) / (q : ℝ)) -
            (2 * Real.pi * (r : ℝ) / (q : ℝ)) := by ring
      rw [hnx, hpr, ha, hb, Real.cos_add, Real.cos_sub]
      ring
    · rw [hm_pol b]
      simp only [fr, eV.symm_apply_apply, mul_zero]
      rw [(sum_cos_sin_two_pi_mul_div_eq_zero (q := q) (r := r) (by omega) hr1 (by omega)).1,
        mul_zero]
  exact ⟨heig1, heig0, heig_neg, heig_modes⟩

/-- **Exact $K_{\mathrm{RW}}(B_q)$ Spectrum and Spectral Gap (`canonicalBipyramid_spectrum`,
`L1192–1199`)**:
for every `q ≥ 4`, `simpleRandomWalk (canonicalBipyramid q hq)` admits explicit non-zero
eigenvectors for eigenvalues `1`, `0`, `-1 / 2`, and `(1 / 2) * cos(2π r / q)` (`1 ≤ r ≤ q - 1`),
and satisfies
$$\gamma\bigl(K_{\mathrm{RW}}(B_q)\bigr) = 1 - \frac{1}{2}\cos\!\left(\frac{2\pi}{q}\right)
  > \frac{1}{2}.$$ -/
theorem canonicalBipyramid_spectrum (q : ℕ) (hq : 4 ≤ q) :
    let P := canonicalBipyramid q hq
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (1 : ℝ) • f) ∧
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (0 : ℝ) • f) ∧
    (∃ f : P.Vertex → ℝ, f ≠ 0 ∧ (simpleRandomWalk P).mulVec f = (-1 / 2 : ℝ) • f) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
      ∃ f : P.Vertex → ℝ, f ≠ 0 ∧
        (simpleRandomWalk P).mulVec f =
          ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ))) • f) ∧
    spectralGapRW P = 1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi / (q : ℝ)) ∧
    (1 : ℝ) / 2 < spectralGapRW P := by
  intro P
  dsimp only [P] at *
  set P₀ := canonicalBipyramid q hq
  set eV := canonicalBipyramidVertEquiv q hq
  have heV_def : canonicalBipyramidVertEquiv q hq = eV := rfl
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨heig1, heig0, heig_neg, heig_modes⟩ := bipyramid_eigenvectors q hq
  obtain ⟨_, _, _, _, hdeg_eq, hdeg_pol, _, hcard_E, _, _⟩ :=
    canonicalBipyramid_combinatorics q hq
  rw [heV_def] at hdeg_eq hdeg_pol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcos2_nn, hcos2_lt1⟩ := bipyramid_trig_bounds hq
  obtain ⟨hstat_pos, hstat_sum, _, hcond_pos, _, _, _⟩ :=
    simpleRandomWalk_reversible_spec P₀ (by decide)
  obtain ⟨hwirt, hg1_sum, hg1_sq, hg1_dir⟩ := cycle_wirtinger_and_mode1 hq
  have hstat_inl : ∀ j : Fin q, stationaryRW P₀ (eV (Sum.inl j)) = 2 / (3 * (q : ℝ)) := fun j ↦ by
    unfold stationaryRW
    rw [hdeg_eq j, hcard_E]; push_cast; field_simp [hq_pos.ne']; ring
  have hstat_inr : ∀ b : Bool, stationaryRW P₀ (eV (Sum.inr b)) = 1 / 6 := fun b ↦ by
    unfold stationaryRW
    rw [hdeg_pol b, hcard_E]; push_cast; field_simp [hq_pos.ne']; ring
  have hdir_6q : ∀ g : P₀.Vertex → ℝ,
      6 * (q : ℝ) * graphDirichletForm P₀ (conductanceRW P₀) g =
        (∑ j : Fin q, (g (eV (Sum.inl (cycNext q (by omega) j))) - g (eV (Sum.inl j))) ^ 2) +
          ∑ j : Fin q, ((g (eV (Sum.inl j)) - g (eV (Sum.inr true))) ^ 2 +
            (g (eV (Sum.inl j)) - g (eV (Sum.inr false))) ^ 2) := by
    intro g
    have hdir_sum : 6 * (q : ℝ) * graphDirichletForm P₀ (conductanceRW P₀) g =
        (1 / 2 : ℝ) * ∑ u : P₀.Vertex, ∑ v ∈ P₀.oneSkeleton.neighborFinset u, (g u - g v) ^ 2 := by
      unfold graphDirichletForm
      have hu : ∀ u : P₀.Vertex,
          (∑ v ∈ P₀.oneSkeleton.neighborFinset u, conductanceRW P₀ u v * (g u - g v) ^ 2) =
            (1 / (6 * (q : ℝ))) * ∑ v ∈ P₀.oneSkeleton.neighborFinset u, (g u - g v) ^ 2 :=
        fun u ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj := (P₀.oneSkeleton.mem_neighborFinset u v).mp hv
          simp only [conductanceRW, hadj, ↓reduceIte]
          rw [hcard_E]
          push_cast; ring
      simp_rw [hu, ← Finset.mul_sum]
      field_simp [hq_pos.ne']
    rw [hdir_sum, ← eV.sum_comp
      (fun u ↦ ∑ v ∈ P₀.oneSkeleton.neighborFinset u, (g u - g v) ^ 2), Fintype.sum_sum_type]
    have hinl_nb : ∀ j : Fin q,
        (∑ v ∈ P₀.oneSkeleton.neighborFinset (eV (Sum.inl j)),
          (g (eV (Sum.inl j)) - g v) ^ 2) =
        (g (eV (Sum.inl j)) - g (eV (Sum.inl (cycNext q (by omega) j)))) ^ 2 +
          (g (eV (Sum.inl j)) - g (eV (Sum.inl (cycPrev q (by omega) j)))) ^ 2 +
          (g (eV (Sum.inl j)) - g (eV (Sum.inr true))) ^ 2 +
          (g (eV (Sum.inl j)) - g (eV (Sum.inr false))) ^ 2 := by
      intro j
      have hmul := (bipyramid_mulVec_formulas q hq
        (fun v ↦ (g (eV (Sum.inl j)) - g v) ^ 2)).1 j
      rw [heV_def] at hmul
      have hraw : (simpleRandomWalk P₀).mulVec
          (fun v ↦ (g (eV (Sum.inl j)) - g v) ^ 2) (eV (Sum.inl j)) =
          (1 / 4 : ℝ) * ∑ v ∈ P₀.oneSkeleton.neighborFinset (eV (Sum.inl j)),
            (g (eV (Sum.inl j)) - g v) ^ 2 := by
        change (∑ v : P₀.Vertex,
          (if P₀.oneSkeleton.Adj (eV (Sum.inl j)) v
           then 1 / (P₀.oneSkeleton.degree (eV (Sum.inl j)) : ℝ) else 0) * _) = _
        rw [hdeg_eq j, Nat.cast_ofNat]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset]
      linarith
    have hinr_nb : ∀ b : Bool,
        (∑ v ∈ P₀.oneSkeleton.neighborFinset (eV (Sum.inr b)),
          (g (eV (Sum.inr b)) - g v) ^ 2) =
        ∑ j : Fin q, (g (eV (Sum.inl j)) - g (eV (Sum.inr b))) ^ 2 := by
      intro b
      have hmul := (bipyramid_mulVec_formulas q hq
        (fun v ↦ (g (eV (Sum.inr b)) - g v) ^ 2)).2 b
      rw [heV_def] at hmul
      have hraw : (simpleRandomWalk P₀).mulVec
          (fun v ↦ (g (eV (Sum.inr b)) - g v) ^ 2) (eV (Sum.inr b)) =
          (1 / (q : ℝ)) * ∑ v ∈ P₀.oneSkeleton.neighborFinset (eV (Sum.inr b)),
            (g (eV (Sum.inr b)) - g v) ^ 2 := by
        change (∑ v : P₀.Vertex,
          (if P₀.oneSkeleton.Adj (eV (Sum.inr b)) v
           then 1 / (P₀.oneSkeleton.degree (eV (Sum.inr b)) : ℝ) else 0) * _) = _
        rw [hdeg_pol b]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset]
      have heq_q := mul_left_cancel₀ (one_div_ne_zero hq_pos.ne') (hraw.symm.trans hmul)
      rw [heq_q]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinl_nb, hinr_nb, Fintype.sum_bool]
    have hprev_sum : (∑ j : Fin q,
          (g (eV (Sum.inl j)) - g (eV (Sum.inl (cycPrev q (by omega) j)))) ^ 2) =
        ∑ j : Fin q,
          (g (eV (Sum.inl (cycNext q (by omega) j))) - g (eV (Sum.inl j))) ^ 2 := by
      have hbij := (cycEquiv q (by omega)).sum_comp
        (fun j ↦ (g (eV (Sum.inl j)) - g (eV (Sum.inl (cycPrev q (by omega) j)))) ^ 2)
      rw [← hbij]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (g (eV (Sum.inl (cycNext q (by omega) j))) -
        g (eV (Sum.inl (cycPrev q (by omega) (cycNext q (by omega) j))))) ^ 2 = _
      rw [(cycNext_cycPrev (by omega) j).2]
    have hnx_rev : (∑ j : Fin q,
          (g (eV (Sum.inl j)) - g (eV (Sum.inl (cycNext q (by omega) j)))) ^ 2) =
        ∑ j : Fin q,
          (g (eV (Sum.inl (cycNext q (by omega) j))) - g (eV (Sum.inl j))) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [Finset.sum_add_distrib]
    linarith
  set γ_q : ℝ := 1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi / (q : ℝ))
  have hγ_le1 : γ_q ≤ 1 := by dsimp [γ_q]; linarith
  have hgap_eq : spectralGapRW P₀ = γ_q := by
    apply le_antisymm
    · -- Upper bound by testing mode `r = 1`:
      let g1 : P₀.Vertex → ℝ := fun u ↦
        match eV.symm u with
        | Sum.inl j => Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
        | Sum.inr _ => 0
      have hg1_mean : discreteMean P₀ (stationaryRW P₀) g1 = 0 := by
        unfold discreteMean
        rw [← eV.sum_comp (fun u ↦ g1 u * stationaryRW P₀ u), Fintype.sum_sum_type,
          Fintype.sum_bool]
        simp only [g1, eV.symm_apply_apply, hstat_inl, zero_mul, add_zero,
          ← Finset.sum_mul, hg1_sum]
      have hg1_var : 6 * (q : ℝ) * discreteVar P₀ (stationaryRW P₀) g1 = 2 * (q : ℝ) := by
        rw [discreteVar_eq_sum_sq_of_mean_zero P₀ hg1_mean,
          ← eV.sum_comp (fun u ↦ (g1 u) ^ 2 * stationaryRW P₀ u), Fintype.sum_sum_type,
          Fintype.sum_bool]
        simp only [g1, eV.symm_apply_apply, hstat_inl, zero_pow two_ne_zero,
          zero_mul, add_zero, ← Finset.sum_mul, hg1_sq]
        field_simp [hq_pos.ne']; norm_num
      have hvar_pos : 0 < discreteVar P₀ (stationaryRW P₀) g1 := by nlinarith
      have hg1_E : 6 * (q : ℝ) * graphDirichletForm P₀ (conductanceRW P₀) g1 =
          2 * (q : ℝ) * γ_q := by
        rw [hdir_6q g1]
        simp only [g1, eV.symm_apply_apply, sub_zero]
        have hpol_s : (∑ j : Fin q,
            (Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2 +
              Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ)) ^ 2)) = 2 * ((q : ℝ) / 2) := by
          rw [Finset.sum_add_distrib, hg1_sq]; ring
        rw [hg1_dir, hpol_s]
        dsimp [γ_q]; ring
      have hle := csInf_le
        (graphRayleighSet_bddBelow P₀ (fun u v hadj ↦ (hcond_pos u v hadj).le) (stationaryRW P₀))
        ⟨g1, hvar_pos, rfl⟩
      have hquot : graphDirichletForm P₀ (conductanceRW P₀) g1 /
          discreteVar P₀ (stationaryRW P₀) g1 = γ_q := by
        rw [div_eq_iff hvar_pos.ne']
        have h6q_ne : 6 * (q : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ h6q_ne
        calc 6 * (q : ℝ) * (graphDirichletForm P₀ (conductanceRW P₀) g1)
            = 2 * (q : ℝ) * γ_q := hg1_E
          _ = γ_q * (6 * (q : ℝ) * discreteVar P₀ (stationaryRW P₀) g1) := by rw [hg1_var]; ring
          _ = 6 * (q : ℝ) * (γ_q * discreteVar P₀ (stationaryRW P₀) g1) := by ring
      exact hle.trans_eq hquot
    · -- Lower bound via 4-part orthogonal decomposition `(μ, m_eq, p_diff, h)`:
      refine le_csInf (graphRayleighSet_nonempty P₀ (by decide) (conductanceRW P₀)
        hstat_pos hstat_sum) ?_
      rintro val ⟨f, hf_var_pos, rfl⟩
      let μ := discreteMean P₀ (stationaryRW P₀) f
      let g : P₀.Vertex → ℝ := fun u ↦ f u - μ
      have hg_mean : discreteMean P₀ (stationaryRW P₀) g = 0 := by
        change (∑ u : P₀.Vertex, (f u - μ) * stationaryRW P₀ u) = 0
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hstat_sum, mul_one]
        exact sub_self _
      have hg_var_eq : discreteVar P₀ (stationaryRW P₀) g = discreteVar P₀ (stationaryRW P₀) f :=
        discreteVar_sub_const P₀ hstat_sum f μ
      have hg_dir_eq : graphDirichletForm P₀ (conductanceRW P₀) g =
          graphDirichletForm P₀ (conductanceRW P₀) f :=
        graphDirichletForm_sub_const P₀ (conductanceRW P₀) f μ
      rw [← hg_var_eq, ← hg_dir_eq, le_div_iff₀ (hg_var_eq.symm ▸ hf_var_pos)]
      set m_eq : ℝ := (1 / (q : ℝ)) * ∑ j : Fin q, g (eV (Sum.inl j))
      set p_avg : ℝ := (1 / 2 : ℝ) * (g (eV (Sum.inr true)) + g (eV (Sum.inr false)))
      set p_diff : ℝ := (1 / 2 : ℝ) * (g (eV (Sum.inr true)) - g (eV (Sum.inr false)))
      let h : Fin q → ℝ := fun j ↦ g (eV (Sum.inl j)) - m_eq
      have hh_sum0 : (∑ j : Fin q, h j) = 0 := by
        dsimp [h, m_eq]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hq_pos.ne']
        ring
      have hp_rel : p_avg = -2 * m_eq := by
        have hm0 := hg_mean
        unfold discreteMean at hm0
        rw [← eV.sum_comp (fun u ↦ g u * stationaryRW P₀ u), Fintype.sum_sum_type,
          Fintype.sum_bool] at hm0
        simp only [hstat_inl, hstat_inr, ← Finset.sum_mul] at hm0
        have hsum_m : (∑ j : Fin q, g (eV (Sum.inl j))) = (q : ℝ) * m_eq := by
          dsimp [m_eq]; field_simp [hq_pos.ne']
        rw [hsum_m] at hm0
        have hm0' : (2 / 3 : ℝ) * m_eq +
            (1 / 6 : ℝ) * (g (eV (Sum.inr true)) + g (eV (Sum.inr false))) = 0 := by
          field_simp [hq_pos.ne'] at hm0 ⊢; linarith
        dsimp [p_avg]; linarith
      have hvar_6q : 6 * (q : ℝ) * discreteVar P₀ (stationaryRW P₀) g =
          4 * (∑ j : Fin q, (h j) ^ 2) + 12 * (q : ℝ) * m_eq ^ 2 + 2 * (q : ℝ) * p_diff ^ 2 := by
        rw [discreteVar_eq_sum_sq_of_mean_zero P₀ hg_mean,
          ← eV.sum_comp (fun u ↦ (g u) ^ 2 * stationaryRW P₀ u), Fintype.sum_sum_type,
          Fintype.sum_bool]
        simp only [hstat_inl, hstat_inr, ← Finset.sum_mul, ← add_mul]
        have heq_sq : (∑ j : Fin q, (g (eV (Sum.inl j))) ^ 2) =
            (∑ j : Fin q, (h j) ^ 2) + (q : ℝ) * m_eq ^ 2 := by
          have h1 : ∀ j : Fin q, (g (eV (Sum.inl j))) ^ 2 =
              (h j) ^ 2 + 2 * m_eq * h j + m_eq ^ 2 := fun j ↦ by dsimp [h]; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hh_sum0, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpol_sq : (g (eV (Sum.inr true))) ^ 2 + (g (eV (Sum.inr false))) ^ 2 =
            8 * m_eq ^ 2 + 2 * p_diff ^ 2 := by
          have ht : g (eV (Sum.inr true)) = p_avg + p_diff := by dsimp [p_avg, p_diff]; ring
          have hf_b : g (eV (Sum.inr false)) = p_avg - p_diff := by dsimp [p_avg, p_diff]; ring
          rw [ht, hf_b, hp_rel]; ring
        generalize m_eq = M at heq_sq hpol_sq ⊢
        generalize p_diff = Dp at hpol_sq ⊢
        rw [heq_sq, hpol_sq]
        field_simp [hq_pos.ne']
        ring
      have hdir_exp : 6 * (q : ℝ) * graphDirichletForm P₀ (conductanceRW P₀) g =
          (∑ j : Fin q, (h (cycNext q (by omega) j) - h j) ^ 2) +
            2 * (∑ j : Fin q, (h j) ^ 2) + 18 * (q : ℝ) * m_eq ^ 2 +
            2 * (q : ℝ) * p_diff ^ 2 := by
        rw [hdir_6q g]
        have hdh : ∀ j : Fin q,
            (g (eV (Sum.inl (cycNext q (by omega) j))) - g (eV (Sum.inl j))) ^ 2 =
              (h (cycNext q (by omega) j) - h j) ^ 2 := fun j ↦ by dsimp [h]; ring
        have hpol_j : ∀ j : Fin q,
            (g (eV (Sum.inl j)) - g (eV (Sum.inr true))) ^ 2 +
              (g (eV (Sum.inl j)) - g (eV (Sum.inr false))) ^ 2 =
              2 * (h j) ^ 2 + 12 * m_eq * h j + 18 * m_eq ^ 2 + 2 * p_diff ^ 2 := fun j ↦ by
          have hj_g : g (eV (Sum.inl j)) = h j + m_eq := by dsimp [h]; ring
          have ht : g (eV (Sum.inr true)) = p_avg + p_diff := by dsimp [p_avg, p_diff]; ring
          have hf_b : g (eV (Sum.inr false)) = p_avg - p_diff := by dsimp [p_avg, p_diff]; ring
          rw [hj_g, ht, hf_b, hp_rel]; ring
        simp_rw [hdh, hpol_j, Finset.sum_add_distrib, ← Finset.mul_sum, hh_sum0, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hw_h := hwirt h hh_sum0
      have h1 : γ_q * (4 * ∑ j : Fin q, (h j) ^ 2) ≤
          (∑ j : Fin q, (h (cycNext q (by omega) j) - h j) ^ 2) +
            2 * (∑ j : Fin q, (h j) ^ 2) := by
        dsimp [γ_q]; linarith
      have h2 : γ_q * (12 * (q : ℝ) * m_eq ^ 2) ≤ 18 * (q : ℝ) * m_eq ^ 2 := by
        calc γ_q * (12 * (q : ℝ) * m_eq ^ 2)
            ≤ 1 * (12 * (q : ℝ) * m_eq ^ 2) :=
              mul_le_mul_of_nonneg_right hγ_le1 (by positivity)
          _ ≤ 18 * (q : ℝ) * m_eq ^ 2 := by
              have : 0 ≤ (q : ℝ) * m_eq ^ 2 := by positivity
              linarith
      have h3 : γ_q * (2 * (q : ℝ) * p_diff ^ 2) ≤ 2 * (q : ℝ) * p_diff ^ 2 := by
        simpa [one_mul] using
          mul_le_mul_of_nonneg_right hγ_le1 (by positivity : 0 ≤ 2 * (q : ℝ) * p_diff ^ 2)
      have h6q_le : 6 * (q : ℝ) * (γ_q * discreteVar P₀ (stationaryRW P₀) g) ≤
          6 * (q : ℝ) * graphDirichletForm P₀ (conductanceRW P₀) g := by
        have hlhs : 6 * (q : ℝ) * (γ_q * discreteVar P₀ (stationaryRW P₀) g) =
            γ_q * (6 * (q : ℝ) * discreteVar P₀ (stationaryRW P₀) g) := by ring
        rw [hlhs, hvar_6q, hdir_exp]
        linarith
      exact le_of_mul_le_mul_left h6q_le (by positivity)
  refine ⟨heig1, heig0, heig_neg, heig_modes, hgap_eq, ?_⟩
  rw [hgap_eq]
  exact v3_bipyramid_rw_gap_gt_half hcos2_lt1

private lemma isosceles_simplex3_vol_and_grad {σ : EuclideanSimplex 3}
    {t L : ℝ} (ht : 0 < t) (htL : t < L)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hbase : ‖σ.vertex i₁ - σ.vertex i₂‖ = 2 * t)
    (hleg1 : ‖σ.vertex i₀ - σ.vertex i₁‖ = L)
    (hleg2 : ‖σ.vertex i₀ - σ.vertex i₂‖ = L) :
    simplexVolume σ = t * Real.sqrt (L ^ 2 - t ^ 2) ∧
    ‖baryGrad σ i₀‖ ^ 2 = (L ^ 2 - t ^ 2)⁻¹ := by
  have hh2_pos : 0 < L ^ 2 - t ^ 2 := by nlinarith
  -- 1. Volume via `triangle_simplexVolume_eq_half_sin`:
  have hvol : simplexVolume σ = t * Real.sqrt (L ^ 2 - t ^ 2) := by
    have hvol_sin := triangle_simplexVolume_eq_half_sin σ h01 h02 h12
    set va := σ.vertex i₀ - σ.vertex i₂
    set vb := σ.vertex i₁ - σ.vertex i₂
    have hna : ‖va‖ = L := hleg2
    have hnb : ‖vb‖ = 2 * t := hbase
    have hnab : ‖va - vb‖ = L := by
      rw [show va - vb = σ.vertex i₀ - σ.vertex i₁ by dsimp [va, vb]; abel, hleg1]
    have h2in : 2 * ⟪va, vb⟫ = ‖va‖ ^ 2 + ‖vb‖ ^ 2 - ‖va - vb‖ ^ 2 := by
      have := norm_sub_sq_real va vb; linarith
    have hin : ⟪va, vb⟫ = 2 * t ^ 2 := by rw [hna, hnb, hnab] at h2in; linarith
    have hsin_prod := InnerProductGeometry.sin_angle_mul_norm_mul_norm va vb
    have hvol_sq : (2 * simplexVolume σ) ^ 2 = 4 * t ^ 2 * (L ^ 2 - t ^ 2) := by
      have hrew : 2 * simplexVolume σ =
          Real.sin (InnerProductGeometry.angle va vb) * (‖va‖ * ‖vb‖) := by
        rw [hvol_sin]; dsimp [triangleOppositeAngle, va, vb]; ring
      rw [hrew, hsin_prod, Real.sq_sqrt]
      · simp only [real_inner_self_eq_norm_sq, sq] at *
        rw [hna, hnb, hin]; ring
      · simp only [real_inner_self_eq_norm_sq, ← sq, hna, hnb, hin]
        nlinarith
    have hrhs_sq : 4 * t ^ 2 * (L ^ 2 - t ^ 2) =
        (2 * (t * Real.sqrt (L ^ 2 - t ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hh2_pos.le]; ring
    rw [hrhs_sq] at hvol_sq
    have h1 := (sq_eq_sq₀ (mul_nonneg zero_le_two (simplexVolume_pos σ).le)
      (by positivity : 0 ≤ 2 * (t * Real.sqrt (L ^ 2 - t ^ 2)))).mp hvol_sq
    linarith
  -- 2. `baryGrad σ i₀` via midpoint `m = (1/2) • (v_{i₁} + v_{i₂})`:
  let h_vec : Euc 2 := σ.vertex i₀ - (1 / 2 : ℝ) • (σ.vertex i₁ + σ.vertex i₂)
  let b_vec : Euc 2 := σ.vertex i₁ - σ.vertex i₂
  have horth : ⟪h_vec, b_vec⟫ = 0 := by
    have hdiff_sq : ∀ x y : Euc 2, ⟪x + y, y - x⟫ = ‖y‖ ^ 2 - ‖x‖ ^ 2 := fun x y ↦ by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
      ring
    have hrew1 : h_vec = (1 / 2 : ℝ) • ((σ.vertex i₀ - σ.vertex i₁) +
        (σ.vertex i₀ - σ.vertex i₂)) := by dsimp [h_vec]; module
    have hrew2 : b_vec = (σ.vertex i₀ - σ.vertex i₂) - (σ.vertex i₀ - σ.vertex i₁) := by
      dsimp [b_vec]; abel
    rw [hrew1, hrew2, real_inner_smul_left, hdiff_sq, hleg1, hleg2]
    ring
  have hh_sq : ‖h_vec‖ ^ 2 = L ^ 2 - t ^ 2 := by
    have hsplit : σ.vertex i₀ - σ.vertex i₁ = h_vec - (1 / 2 : ℝ) • b_vec := by
      dsimp [h_vec, b_vec]; module
    have h1 := congrArg (fun w : Euc 2 ↦ ‖w‖ ^ 2) hsplit
    rw [hleg1, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hbase,
      inner_smul_right, horth] at h1
    linarith
  have hbary_eq : baryGrad σ i₀ = (L ^ 2 - t ^ 2)⁻¹ • h_vec := by
    let b_i := σ.affineBasis.basisOf i₀
    apply ext_inner_right ℝ
    intro z
    rw [← b_i.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have hbj : b_i j = σ.vertex j.1 - σ.vertex i₀ := by
      rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
    rw [hbj]
    have hlhs : ⟪baryGrad σ i₀, σ.vertex j.1 - σ.vertex i₀⟫ = -1 := by
      rw [← baryCoord_sub_eq_inner σ i₀ (σ.vertex j.1) (σ.vertex i₀),
        baryCoord_vertex_ne σ j.2.symm, baryCoord_vertex_eq]
      ring
    have hj_or : j.1 = i₁ ∨ j.1 = i₂ := by
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;>
        first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h12 rfl).elim |
          exact Or.inl rfl | exact Or.inr rfl
    have hrhs : ⟪(L ^ 2 - t ^ 2)⁻¹ • h_vec, σ.vertex j.1 - σ.vertex i₀⟫ = -1 := by
      rcases hj_or with hji | hji <;> rw [hji]
      · have hd1 : σ.vertex i₁ - σ.vertex i₀ = -h_vec + (1 / 2 : ℝ) • b_vec := by
          dsimp [h_vec, b_vec]; module
        rw [hd1, real_inner_smul_left, inner_add_right, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hh_sq, horth, mul_zero, add_zero, mul_neg,
          inv_mul_cancel₀ hh2_pos.ne']
      · have hd2 : σ.vertex i₂ - σ.vertex i₀ = -h_vec - (1 / 2 : ℝ) • b_vec := by
          dsimp [h_vec, b_vec]; module
        rw [hd2, real_inner_smul_left, inner_sub_right, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hh_sq, horth, mul_zero, sub_zero, mul_neg,
          inv_mul_cancel₀ hh2_pos.ne']
    rw [hlhs, hrhs]
  refine ⟨hvol, ?_⟩
  rw [hbary_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hh_sq]
  field_simp [hh2_pos.ne']

/-- **Conforming $P_1$ Spectral Sandwich on $B_q$ (`canonicalBipyramid_p1_gap_theta`,
`L1200–1207`)**:
for every `q ≥ 4`, every intrinsic $\Delta$-complex `Δ : IntrinsicDeltaComplex B_q` satisfies
$\sin^2(\pi / q) \le \lambda_1^{P_1}(\Delta)$, while the canonical face triangulation satisfies
$$\lambda_1^{P_1, \mathrm{can}}(B_q)
  \le \frac{6\sin^2(\pi / q)}{1 + \sin^2(\pi / q)},$$
establishing $\lambda_1^{P_1, \mathrm{can}}(B_q) = \Theta(q^{-2})$ even though
$\gamma(K_{\mathrm{RW}}(B_q)) > 1 / 2$. -/
theorem canonicalBipyramid_p1_gap_theta (q : ℕ) (hq : 4 ≤ q) :
    let P := canonicalBipyramid q hq
    let T := canonicalPullingTriangulation P (by decide)
    (∀ Δ : IntrinsicDeltaComplex P, Real.sin (Real.pi / (q : ℝ)) ^ 2 ≤ p1SpectralGap Δ) ∧
    p1SpectralGap T.toIntrinsicDeltaComplex ≤
      6 * Real.sin (Real.pi / (q : ℝ)) ^ 2 / (1 + Real.sin (Real.pi / (q : ℝ)) ^ 2) := by
  intro P T
  dsimp only [P] at *
  let eV := canonicalBipyramidVertEquiv q hq
  let C := canonicalBipyramid_midsphere q hq
  obtain ⟨hseg, _, _, htan_eq, htan_pol, hR_can⟩ := canonicalBipyramid_midsphere_props q hq
  obtain ⟨_, hSimp, _, _, _, _, _, _, _, _⟩ := canonicalBipyramid_combinatorics q hq
  obtain ⟨_, _, hsin_pos, _, hcos_pos, _, _, _, _, _, _, _⟩ := bipyramid_trig_bounds hq
  -- 1. Lower bound from `thm_3d_canonical_spectral_sandwich`:
  have hlb : ∀ Δ : IntrinsicDeltaComplex P,
      Real.sin (Real.pi / (q : ℝ)) ^ 2 ≤ p1SpectralGap Δ := by
    intro Δ
    have h1 := ((thm_3d_canonical_spectral_sandwich C hseg).2.1.2.1 Δ).2.1
    have hr1 : C.r_mid = 1 := rfl
    rw [hr1, one_mul, hR_can, bipyramidZq] at h1
    have hrew : 1 / ((Real.sin (Real.pi / (q : ℝ)))⁻¹) ^ 2 =
        Real.sin (Real.pi / (q : ℝ)) ^ 2 := by
      field_simp [hsin_pos.ne']
    exact hrew ▸ h1
  -- 2. Upper bound by evaluating the polar antisymmetric Rayleigh mode on `T`:
  set s := Real.sin (Real.pi / (q : ℝ))
  set c_cos := Real.cos (Real.pi / (q : ℝ))
  set t := Real.tan (Real.pi / (q : ℝ))
  have ht_eq : t = s / c_cos := Real.tan_eq_sin_div_cos _
  have ht_inv_eq : t⁻¹ = c_cos / s := by rw [ht_eq, inv_div]
  have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos hsin_pos hcos_pos
  have hL_gt_t : t < t + t⁻¹ := by linarith [inv_pos.mpr ht_pos]
  obtain ⟨halg1, halg2⟩ := v3_bipyramid_rayleigh_trig_alg hsin_pos.ne' hcos_pos.ne'
    (Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ)))
  rw [← ht_eq] at halg1
  rw [← ht_inv_eq] at halg1 halg2
  -- Extract facet bijection `(Fin q × Bool) ≃ P.Facet`:
  obtain ⟨_, _, _, _, hex_F⟩ := (bipyramidSupportData q hq).facets_and_skeleton
  obtain ⟨eF_raw, _, hF_verts_raw, _⟩ := Classical.choose_spec hex_F
  let eF : BipyramidTri q ≃ (canonicalBipyramid q hq).Facet := eF_raw
  have hF_verts : ∀ t : BipyramidTri q,
      (eF t).vertices =
        Finset.univ.image (fun i ↦ eV ((bipyramidSupportData q hq).tri t i)) := hF_verts_raw
  -- Every cell `c : T.Cell` corresponds to `(j, b) := eF.symm (T.cellFacet c)` with one pole and
  -- two adjacent equatorial vertices:
  let V₀ : ℝ := t * Real.sqrt (2 + (t⁻¹) ^ 2)
  let f : (canonicalBipyramid q hq).Vertex → ℝ := fun u ↦
    match eV.symm u with
    | Sum.inl _ => 0
    | Sum.inr true => 1
    | Sum.inr false => -1
  have hcell_dist : ∀ (c : T.Cell) (i k : Fin 3),
      ‖(T.simplex c).vertex i - (T.simplex c).vertex k‖ =
        ‖(T.cellVertex c i).1 - (T.cellVertex c k).1‖ :=
    pullingCell_vertex_dist_eq (canonicalBipyramid q hq) T
  have hcell_geom : ∀ c : T.Cell,
      simplexVolume (T.simplex c) = V₀ ∧
      ((∑ i : Fin 3, (f (T.cellVertex c i)) ^ 2) + (∑ i : Fin 3, f (T.cellVertex c i)) ^ 2) = 2 ∧
      ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2 = (2 + (t⁻¹) ^ 2)⁻¹ := by
    intro c
    set jb := eF.symm (T.cellFacet c)
    have hFc : T.cellFacet c = eF jb := (eF.apply_symm_apply _).symm
    have himg_c : Finset.univ.image (T.cellVertex c) = (eF jb).vertices := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · rintro _ him
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
        exact hFc ▸ T.cellVertex_mem_facet c i
      · rw [Finset.card_image_of_injective _ (T.cellVertex_injective c), Finset.card_univ,
          Fintype.card_fin, hF_verts jb,
          Finset.card_image_of_injective _
            (fun a b h ↦ (bipyramidSupportData q hq).tri_inj jb (eV.injective h)),
          Finset.card_univ, Fintype.card_fin]
    have hmem_v : ∀ v : BipyramidVert q,
        eV v ∈ Finset.univ.image (T.cellVertex c) ↔
          v = Sum.inl jb.1 ∨ v = Sum.inl (cycNext q (by omega) jb.1) ∨ v = Sum.inr jb.2 := by
      intro v
      rw [himg_c, hF_verts jb, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, eV.injective.eq_iff]
      constructor
      · rintro ⟨m, rfl⟩
        rcases fin3_cases m with rfl | rfl | rfl <;> simp [bipyramidSupportData, bipyramidTri]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp ((hmem_v (Sum.inr jb.2)).mpr (Or.inr (Or.inr rfl)))
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp ((hmem_v (Sum.inl jb.1)).mpr (Or.inl rfl))
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp
      ((hmem_v (Sum.inl (cycNext q (by omega) jb.1))).mpr (Or.inr (Or.inl rfl)))
    have h01 : i₀ ≠ i₁ := fun h ↦ by
      have := eV.injective (hi₀.symm.trans ((congrArg (T.cellVertex c) h).trans hi₁))
      simp at this
    have h02 : i₀ ≠ i₂ := fun h ↦ by
      have := eV.injective (hi₀.symm.trans ((congrArg (T.cellVertex c) h).trans hi₂))
      simp at this
    have h12 : i₁ ≠ i₂ := fun h ↦ by
      have hjn := Sum.inl.inj (eV.injective
        (hi₁.symm.trans ((congrArg (T.cellVertex c) h).trans hi₂)))
      exact (cycNext_four_props hq).1 jb.1 hjn.symm
    have hadj12 : P.oneSkeleton.Adj (T.cellVertex c i₁) (T.cellVertex c i₂) :=
      hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i₁) (T.cellVertex_mem_facet c i₂)
        ((T.cellVertex_injective c).ne h12)
    have hadj01 : P.oneSkeleton.Adj (T.cellVertex c i₀) (T.cellVertex c i₁) :=
      hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i₀) (T.cellVertex_mem_facet c i₁)
        ((T.cellVertex_injective c).ne h01)
    have hadj02 : P.oneSkeleton.Adj (T.cellVertex c i₀) (T.cellVertex c i₂) :=
      hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i₀) (T.cellVertex_mem_facet c i₂)
        ((T.cellVertex_injective c).ne h02)
    have hbase : ‖(T.simplex c).vertex i₁ - (T.simplex c).vertex i₂‖ = 2 * t := by
      rw [hcell_dist c i₁ i₂, C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj12]
      change 1 * (C.canTangentLen (T.cellVertex c i₁) + C.canTangentLen (T.cellVertex c i₂)) = _
      rw [hi₁, hi₂, htan_eq, htan_eq]; dsimp [t]; ring
    have hleg1 : ‖(T.simplex c).vertex i₀ - (T.simplex c).vertex i₁‖ = t + t⁻¹ := by
      rw [hcell_dist c i₀ i₁, C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj01]
      change 1 * (C.canTangentLen (T.cellVertex c i₀) + C.canTangentLen (T.cellVertex c i₁)) = _
      rw [hi₀, hi₁, htan_pol, htan_eq]; dsimp [t]; ring
    have hleg2 : ‖(T.simplex c).vertex i₀ - (T.simplex c).vertex i₂‖ = t + t⁻¹ := by
      rw [hcell_dist c i₀ i₂, C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj02]
      change 1 * (C.canTangentLen (T.cellVertex c i₀) + C.canTangentLen (T.cellVertex c i₂)) = _
      rw [hi₀, hi₂, htan_pol, htan_eq]; dsimp [t]; ring
    obtain ⟨hvol_c, hgrad_c⟩ := isosceles_simplex3_vol_and_grad ht_pos hL_gt_t h01 h02 h12
      hbase hleg1 hleg2
    rw [halg1] at hvol_c hgrad_c
    -- Evaluate `f ∘ T.cellVertex c` on `{i₀, i₁, i₂} = Finset.univ`:
    have huniv3 : ({i₀, i₁, i₂} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin]
    have hf1 : f (T.cellVertex c i₁) = 0 := by rw [hi₁]; simp [f, eV.symm_apply_apply]
    have hf2 : f (T.cellVertex c i₂) = 0 := by rw [hi₂]; simp [f, eV.symm_apply_apply]
    have hf0_sq : (f (T.cellVertex c i₀)) ^ 2 = 1 := by
      rw [hi₀]; cases jb.2 <;> simp [f, eV.symm_apply_apply]
    have hmass_2 :
        ((∑ i : Fin 3, (f (T.cellVertex c i)) ^ 2) + (∑ i : Fin 3, f (T.cellVertex c i)) ^ 2) =
          2 := by
      rw [← huniv3,
        Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton,
        Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, hf1, hf2, zero_pow two_ne_zero, add_zero, add_zero, hf0_sq]
      simp only [add_zero, hf0_sq]
      norm_num
    have hgrad_ext : affineExtGrad (T.simplex c) (f ∘ T.cellVertex c) =
        f (T.cellVertex c i₀) • baryGrad (T.simplex c) i₀ := by
      unfold affineExtGrad
      rw [← huniv3, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp [Function.comp_apply, hf1, hf2]
    refine ⟨hvol_c, hmass_2, ?_⟩
    rw [hgrad_ext, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf0_sq, one_mul, hgrad_c]
  -- Check `T.baryMean f = 0`:
  have hpole_bary : ∀ b : Bool,
      (∑ c : T.Cell,
        ∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = eV (Sum.inr b)),
          simplexVolume (T.simplex c)) = (q : ℝ) * V₀ := by
    intro b
    have hterm : ∀ c : T.Cell,
        (∑ _i ∈ Finset.univ.filter (fun i ↦ T.cellVertex c i = eV (Sum.inr b)),
          simplexVolume (T.simplex c)) =
        if (eF.symm (T.cellFacet c)).2 = b then V₀ else 0 := by
      intro c
      rw [(hcell_geom c).1]
      set jb := eF.symm (T.cellFacet c)
      have hFc : T.cellFacet c = eF jb := (eF.apply_symm_apply _).symm
      have himg_c : Finset.univ.image (T.cellVertex c) = (eF jb).vertices := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · rintro _ him; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
          exact hFc ▸ T.cellVertex_mem_facet c i
        · rw [Finset.card_image_of_injective _ (T.cellVertex_injective c), Finset.card_univ,
            Fintype.card_fin, hF_verts jb,
            Finset.card_image_of_injective _
              (fun a₁ a₂ h ↦ (bipyramidSupportData q hq).tri_inj jb (eV.injective h)),
            Finset.card_univ, Fintype.card_fin]
      have hiff_mem : (∃ i : Fin 3, T.cellVertex c i = eV (Sum.inr b)) ↔ jb.2 = b := by
        have himg_iff : (∃ i : Fin 3, T.cellVertex c i = eV (Sum.inr b)) ↔
            eV (Sum.inr b) ∈ Finset.univ.image (T.cellVertex c) := by
          simp [Finset.mem_image]
        rw [himg_iff, himg_c, hF_verts jb, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, eV.injective.eq_iff]
        constructor
        · rintro ⟨m, hm⟩
          rcases fin3_cases m with rfl | rfl | rfl <;>
            simp [bipyramidSupportData, bipyramidTri] at hm
          exact hm
        · intro hb; exact ⟨2, by simp [bipyramidSupportData, bipyramidTri, hb]⟩
      by_cases hjb : jb.2 = b
      · obtain ⟨i₀, hi₀⟩ := hiff_mem.mpr hjb
        have hsing : Finset.univ.filter (fun i ↦ T.cellVertex c i = eV (Sum.inr b)) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hi ↦ T.cellVertex_injective c (hi.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
        simp [hjb, hsing]
      · have hemp : Finset.univ.filter (fun i ↦ T.cellVertex c i = eV (Sum.inr b)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hi; exact hjb (hiff_mem.mp ⟨i, hi⟩)
        simp [hjb, hemp]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Bijection between `{c : T.Cell | (eF.symm (T.cellFacet c)).2 = b}` and `Fin q`:
    have hcard_q : (Finset.univ.filter
        (fun c : T.Cell ↦ (eF.symm (T.cellFacet c)).2 = b)).card = q := by
      have hpart : (Finset.univ.filter (fun c : T.Cell ↦ (eF.symm (T.cellFacet c)).2 = b)) =
          Finset.univ.biUnion (fun j : Fin q ↦
            Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = eF (j, b))) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hb_eq
          refine ⟨(eF.symm (T.cellFacet c)).1, ?_⟩
          have hpair : eF.symm (T.cellFacet c) = ((eF.symm (T.cellFacet c)).1, b) :=
            Prod.ext rfl hb_eq
          rw [← hpair, eF.apply_symm_apply]
        · rintro ⟨j, hcF⟩
          rw [hcF, eF.symm_apply_apply]
      rw [hpart, Finset.card_biUnion]
      · simp_rw [T.simplicial_card_cell_per_facet hSimp, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      · intro j₁ _ j₂ _ hj_ne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have heqF := (Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2
        exact hj_ne (congrArg Prod.fst (eF.injective heqF))
    exact_mod_cast hcard_q
  have hf_mean : T.baryMean f = 0 := by
    unfold IntrinsicDeltaComplex.baryMean
    rw [← eV.sum_comp (fun v ↦ f v * T.baryWeight v), Fintype.sum_sum_type, Fintype.sum_bool]
    have hinl0 : ∀ j : Fin q, f (eV (Sum.inl j)) = 0 := fun j ↦ by simp [f, eV.symm_apply_apply]
    have hinrt : f (eV (Sum.inr true)) = 1 := by simp [f, eV.symm_apply_apply]
    have hinrf : f (eV (Sum.inr false)) = -1 := by simp [f, eV.symm_apply_apply]
    simp only [hinl0, zero_mul, Finset.sum_const_zero, zero_add,
      hinrt, hinrf, one_mul, neg_one_mul]
    rw [T.baryWeight_eq_sum_cells (eV (Sum.inr true)),
      T.baryWeight_eq_sum_cells (eV (Sum.inr false)),
      hpole_bary true, hpole_bary false]
    ring
  have hA_pos : 0 < (boundaryArea P).toReal := T.toIntrinsicDeltaComplex.boundaryArea_toReal_pos
  have hf_mass : T.massForm f = 1 / 6 := by
    rw [T.massForm_eq_sum_cells f]
    have hc_m : ∀ c : T.Cell,
        simplexVolume (T.simplex c) *
          ((∑ i : Fin 3, (f (T.cellVertex c i)) ^ 2) +
            (∑ i : Fin 3, f (T.cellVertex c i)) ^ 2) = 2 * simplexVolume (T.simplex c) :=
      fun c ↦ by rw [(hcell_geom c).2.1]; ring
    simp_rw [hc_m, ← Finset.mul_sum, ← T.boundaryArea_toReal_eq_sum_simplexVolume]
    push_cast; field_simp [hA_pos.ne']; ring
  have hf_dir : T.dirichletEnergyP1 f = (2 + (t⁻¹) ^ 2)⁻¹ := by
    rw [T.dirichletEnergyP1_eq_sum_cells f]
    have hc_d : ∀ c : T.Cell,
        simplexVolume (T.simplex c) *
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2 =
        simplexVolume (T.simplex c) * (2 + (t⁻¹) ^ 2)⁻¹ :=
      fun c ↦ by rw [(hcell_geom c).2.2]
    simp_rw [hc_d, ← Finset.sum_mul, ← T.boundaryArea_toReal_eq_sum_simplexVolume]
    field_simp [hA_pos.ne']
  have hub : p1SpectralGap T.toIntrinsicDeltaComplex ≤
      6 * s ^ 2 / (1 + s ^ 2) := by
    have hmem : T.dirichletEnergyP1 f / T.massForm f ∈ p1RayleighSet T.toIntrinsicDeltaComplex :=
      ⟨f, hf_mean, ⟨eV (Sum.inr true), by simp [f, eV.symm_apply_apply]⟩, rfl⟩
    have hle := csInf_le (p1RayleighSet_bddBelow T.toIntrinsicDeltaComplex) hmem
    rw [hf_dir, hf_mass] at hle
    have hrew : (2 + (t⁻¹) ^ 2)⁻¹ / (1 / 6 : ℝ) = 6 / (2 + (t⁻¹) ^ 2) := by ring
    exact hle.trans_eq (hrew.trans halg2)
  exact ⟨hlb, hub⟩

end CanonicalBipyramid

/-! ### 4. Stacked Triangular Antiprisms $A_L$ ($L \ge 3$, `L1209–1223`) -/

section StackedAntiprism

/-- Vertex index type `Fin L × Fin 3` of `stackedAntiprism L`. -/
abbrev AntiprismVert (L : ℕ) := Fin L × Fin 3

/-- Facet index type `(Fin (L - 1) × Fin 3 × Bool) ⊕ Bool` of `stackedAntiprism L` (`6L - 4`
triangular facets: `6(L - 1)` side triangles + `2` end-cap triangles). -/
abbrev AntiprismTri (L : ℕ) := (Fin (L - 1) × Fin 3 × Bool) ⊕ Bool

def triNext3 (j : Fin 3) : Fin 3 := ⟨(j.1 + 1) % 3, by omega⟩

def triPrev3 (j : Fin 3) : Fin 3 := ⟨(j.1 + 2) % 3, by omega⟩

-- tier: T0
private lemma triNext3_props (j : Fin 3) :
    triNext3 (triPrev3 j) = j ∧
    triPrev3 (triNext3 j) = j ∧
    triNext3 (triNext3 j) = triPrev3 j ∧
    j ≠ triNext3 j ∧ j ≠ triPrev3 j ∧ triNext3 j ≠ triPrev3 j := by
  fin_cases j <;> decide

/-- Pure algebraic sixth-root unit directions in `Euc 2` (`0` transcendental trig functions). -/
def hexVec : Fin 6 → Euc 2
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-1, 0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
  | ⟨5, _⟩ => WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]

private lemma hexVec_props :
    (∀ a : Fin 6, ⟪hexVec a, hexVec a⟫ = 1) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 1) % 6, by omega⟩⟫ = 1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 5) % 6, by omega⟩⟫ = 1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 2) % 6, by omega⟩⟫ = -1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 4) % 6, by omega⟩⟫ = -1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 3) % 6, by omega⟩⟫ = -1) ∧
    (∀ a : Fin 6, hexVec ⟨(a.1 + 3) % 6, by omega⟩ = -hexVec a) ∧
    (∀ a : Fin 6,
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0) ∧
    (∀ a b : Fin 6, ⟪hexVec a, hexVec b⟫ ≤ 1) ∧
    (∀ a : Fin 6,
      ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0) ^ 2 +
        ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1) ^ 2 = 3) ∧
    (∀ a : Fin 6,
      (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 1 -
        (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 0 ≠ 0) ∧
    (∀ (a : Fin 6) (x : Euc 2),
      x = (2 / 3 : ℝ) •
        (⟪hexVec a, x⟫ • hexVec a +
          ⟪hexVec ⟨(a.1 + 2) % 6, by omega⟩, x⟫ • hexVec ⟨(a.1 + 2) % 6, by omega⟩ +
          ⟪hexVec ⟨(a.1 + 4) % 6, by omega⟩, x⟫ • hexVec ⟨(a.1 + 4) % 6, by omega⟩)) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have h1 : ∀ a : Fin 6, ⟪hexVec a, hexVec a⟫ = 1 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h2 : ∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 1) % 6, by omega⟩⟫ = 1 / 2 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h3 : ∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 5) % 6, by omega⟩⟫ = 1 / 2 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h4 : ∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 2) % 6, by omega⟩⟫ = -1 / 2 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h5 : ∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 4) % 6, by omega⟩⟫ = -1 / 2 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h6 : ∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 3) % 6, by omega⟩⟫ = -1 := fun a ↦ by
    rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h7 : ∀ a : Fin 6, hexVec ⟨(a.1 + 3) % 6, by omega⟩ = -hexVec a := fun a ↦ by
    fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  have h8 : ∀ a : Fin 6,
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0 :=
    fun a ↦ by fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  have h9 : ∀ a b : Fin 6, ⟪hexVec a, hexVec b⟫ ≤ 1 := fun a b ↦ by
    have hna : ‖hexVec a‖ = 1 := by
      have hsq : ‖hexVec a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h1 a]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hnb : ‖hexVec b‖ = 1 := by
      have hsq : ‖hexVec b‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h1 b]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    calc ⟪hexVec a, hexVec b⟫ ≤ ‖hexVec a‖ * ‖hexVec b‖ := real_inner_le_norm _ _
      _ = 1 := by rw [hna, hnb, mul_one]
  have h10 : ∀ a : Fin 6,
      ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0) ^ 2 +
        ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1) ^ 2 = 3 := fun a ↦ by
    fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have h11 : ∀ a : Fin 6,
      (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 1 -
        (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 0 ≠ 0 := fun a ↦ by
    have hdet : (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 1 -
        (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 0 =
        (3 / 2 : ℝ) * Real.sqrt 3 := by
      fin_cases a <;> simp [hexVec] <;> ring
    rw [hdet]; positivity
  have h12 : ∀ (a : Fin 6) (x : Euc 2),
      x = (2 / 3 : ℝ) •
        (⟪hexVec a, x⟫ • hexVec a +
          ⟪hexVec ⟨(a.1 + 2) % 6, by omega⟩, x⟫ • hexVec ⟨(a.1 + 2) % 6, by omega⟩ +
          ⟪hexVec ⟨(a.1 + 4) % 6, by omega⟩, x⟫ • hexVec ⟨(a.1 + 4) % 6, by omega⟩) :=
    fun a x ↦ by
      simp_rw [hin2]
      fin_cases a <;>
        (ext r; (fin_cases r <;> simp [hexVec] <;> ring_nf); rw [hs3]; ring)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

def antiprismAng (m : ℕ) (j : Fin 3) : Fin 6 :=
  ⟨(2 * j.1 + 6 - m % 6) % 6, by omega⟩

-- tier: T0
private lemma antiprismAng_shifts (m : ℕ) (j : Fin 3) :
    antiprismAng m (triNext3 j) = ⟨((antiprismAng m j).1 + 2) % 6, by omega⟩ ∧
    antiprismAng m (triPrev3 j) = ⟨((antiprismAng m j).1 + 4) % 6, by omega⟩ ∧
    antiprismAng (m + 1) j = ⟨((antiprismAng m j).1 + 5) % 6, by omega⟩ ∧
    antiprismAng (m + 1) (triNext3 j) = ⟨((antiprismAng m j).1 + 1) % 6, by omega⟩ ∧
    antiprismAng (m + 1) (triPrev3 j) = ⟨((antiprismAng m j).1 + 3) % 6, by omega⟩ := by
  have hj := j.2
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    (dsimp [antiprismAng, triNext3, triPrev3]; omega)

/-- Layer radius $r_m := 4^{-m} > 0$ of `stackedAntiprism L`. -/
def antiprismR (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ m

/-- Paraboloid layer height $z_m := \frac{1}{2} - r_m^2$ of `stackedAntiprism L`
($z_0 = -1/2 < 0 < 7/16 \le z_m$ for $m \ge 1$). -/
def antiprismZ (m : ℕ) : ℝ :=
  1 / 2 - antiprismR m ^ 2

/-- Explicit vertex coordinates of `stackedAntiprism L` in `Euc 3`. -/
def antiprismPos (L : ℕ) (v : AntiprismVert L) : Euc 3 :=
  WithLp.toLp 2
    ![antiprismR v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 0,
      antiprismR v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 1,
      antiprismZ v.1.1]

def antiprismTri (L : ℕ) (_hL : 3 ≤ L) : AntiprismTri L → Fin 3 → AntiprismVert L
  | Sum.inl (ℓ, j, true) =>
      ![(⟨ℓ.1, by omega⟩, j), (⟨ℓ.1, by omega⟩, triNext3 j), (⟨ℓ.1 + 1, by omega⟩, triNext3 j)]
  | Sum.inl (ℓ, j, false) =>
      ![(⟨ℓ.1, by omega⟩, j), (⟨ℓ.1 + 1, by omega⟩, j), (⟨ℓ.1 + 1, by omega⟩, triNext3 j)]
  | Sum.inr false =>
      ![(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), (⟨0, by omega⟩, 2)]
  | Sum.inr true =>
      ![(⟨L - 1, by omega⟩, 0), (⟨L - 1, by omega⟩, 1), (⟨L - 1, by omega⟩, 2)]

def antiprismNormal (L : ℕ) : AntiprismTri L → Euc 3
  | Sum.inl (ℓ, j, true) =>
      let φ := antiprismAng (ℓ.1 + 1) (triNext3 j)
      let s := 4 / (15 * antiprismR ℓ.1)
      let D := antiprismR (ℓ.1 + 1) + s * antiprismZ (ℓ.1 + 1)
      D⁻¹ • WithLp.toLp 2 ![(hexVec φ) 0, (hexVec φ) 1, s]
  | Sum.inl (ℓ, j, false) =>
      let φ := antiprismAng ℓ.1 j
      let s := 14 / (15 * antiprismR ℓ.1)
      let D := antiprismR ℓ.1 + s * antiprismZ ℓ.1
      D⁻¹ • WithLp.toLp 2 ![(hexVec φ) 0, (hexVec φ) 1, s]
  | Sum.inr false => WithLp.toLp 2 ![0, 0, -2]
  | Sum.inr true => WithLp.toLp 2 ![0, 0, (antiprismZ (L - 1))⁻¹]

private lemma antiprismR_and_Z_props :
    (∀ m : ℕ, 0 < antiprismR m) ∧
    (∀ m : ℕ, antiprismR (m + 1) = (1 / 4 : ℝ) * antiprismR m) ∧
    antiprismZ 0 = -1 / 2 ∧
    (∀ m : ℕ, 1 ≤ m → 7 / 16 ≤ antiprismZ m) ∧
    (∀ m : ℕ, antiprismZ (m + 1) - antiprismZ m = (15 / 16 : ℝ) * antiprismR m ^ 2) ∧
    StrictMono antiprismZ ∧
    (∀ ℓ m : ℕ, m ≠ ℓ → m ≠ ℓ + 1 →
      antiprismR m / antiprismR ℓ ≤ 1 / 16 ∨ 4 ≤ antiprismR m / antiprismR ℓ) := by
  have hr_pos : ∀ m : ℕ, 0 < antiprismR m := fun m ↦ by dsimp [antiprismR]; positivity
  have hr_succ : ∀ m : ℕ, antiprismR (m + 1) = (1 / 4 : ℝ) * antiprismR m := fun m ↦ by
    dsimp [antiprismR]; rw [pow_succ]; ring
  have hz0 : antiprismZ 0 = -1 / 2 := by dsimp [antiprismZ, antiprismR]; norm_num
  have hr_le_quarter : ∀ m : ℕ, 1 ≤ m → antiprismR m ≤ 1 / 4 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    dsimp [antiprismR]
    rw [pow_add, pow_one]
    have hk_le : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hz_ge : ∀ m : ℕ, 1 ≤ m → 7 / 16 ≤ antiprismZ m := fun m hm ↦ by
    have hr1 := hr_le_quarter m hm
    have hr0 := (hr_pos m).le
    dsimp [antiprismZ]
    nlinarith
  have hz_diff : ∀ m : ℕ, antiprismZ (m + 1) - antiprismZ m = (15 / 16 : ℝ) * antiprismR m ^ 2 :=
    fun m ↦ by dsimp [antiprismZ]; rw [hr_succ m]; ring
  have hz_mono : StrictMono antiprismZ := strictMono_nat_of_lt_succ fun m ↦ by
    have hd := hz_diff m
    have hp := sq_pos_of_pos (hr_pos m)
    linarith
  have hratio_gap : ∀ ℓ m : ℕ, m ≠ ℓ → m ≠ ℓ + 1 →
      antiprismR m / antiprismR ℓ ≤ 1 / 16 ∨ 4 ≤ antiprismR m / antiprismR ℓ := by
    intro ℓ m hm1 hm2
    rcases lt_or_gt_of_ne hm1 with hlt | hgt
    · right
      have hle : m + 1 ≤ ℓ := hlt
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hr_eq : antiprismR ℓ = antiprismR m * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        dsimp [antiprismR]; rw [hk, pow_add, pow_add, pow_one]
      have hk_le1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [le_div_iff₀ (hr_pos ℓ), hr_eq]
      nlinarith [hr_pos m]
    · left
      have hle : ℓ + 2 ≤ m := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hr_eq : antiprismR m = antiprismR ℓ * (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
        dsimp [antiprismR]; rw [hk, pow_add, pow_add]; norm_num
      have hk_le1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [div_le_iff₀ (hr_pos ℓ), hr_eq]
      nlinarith [hr_pos ℓ]
  exact ⟨hr_pos, hr_succ, hz0, hz_ge, hz_diff, hz_mono, hratio_gap⟩

private lemma antiprism_zero_mem_conv {L : ℕ} (hL : 3 ≤ L) :
    (0 : Euc 3) ∈ convexHull ℝ (Set.range (antiprismPos L)) := by
  obtain ⟨_, _, _, _, _, _, _, hsum3, _, _, _, _⟩ := hexVec_props
  obtain ⟨_, _, hz0, _, _, _, _⟩ := antiprismR_and_Z_props
  have hlayer_c : ∀ m : Fin L,
      WithLp.toLp 2 ![0, 0, antiprismZ m.1] ∈ convexHull ℝ (Set.range (antiprismPos L)) := by
    intro m
    have hsh := antiprismAng_shifts m.1 0
    have hc : (1 / 3 : ℝ) • antiprismPos L (m, 0) + (1 / 3 : ℝ) • antiprismPos L (m, 1) +
        (1 / 3 : ℝ) • antiprismPos L (m, 2) = WithLp.toLp 2 ![0, 0, antiprismZ m.1] := by
      have hs0 := hsum3 (antiprismAng m.1 0)
      have ha1 : antiprismAng m.1 1 = ⟨((antiprismAng m.1 0).1 + 2) % 6, by omega⟩ := hsh.1
      have ha2 : antiprismAng m.1 2 = ⟨((antiprismAng m.1 0).1 + 4) % 6, by omega⟩ := hsh.2.1
      rw [← ha1, ← ha2] at hs0
      have hx0 := congrArg (fun u : Euc 2 ↦ u 0) hs0
      have hx1 := congrArg (fun u : Euc 2 ↦ u 1) hs0
      simp only [PiLp.add_apply, PiLp.zero_apply] at hx0 hx1
      ext r; rcases fin3_cases r with rfl | rfl | rfl
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antiprismPos,
          Matrix.cons_val_zero]
        linear_combination (1 / 3 : ℝ) * antiprismR m.1 * hx0
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antiprismPos,
          vec3_val_one]
        linear_combination (1 / 3 : ℝ) * antiprismR m.1 * hx1
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antiprismPos,
          vec3_val_two]
        ring
    rw [← hc]
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    have hcm := (convex_convexHull ℝ (Set.range (antiprismPos L))).sum_mem (t := Finset.univ)
      (w := w) (z := fun j : Fin 3 ↦ antiprismPos L (m, j))
      (fun _ _ ↦ by dsimp [w]; norm_num) (by simp [w])
      (fun j _ ↦ subset_convexHull ℝ _ ⟨(m, j), rfl⟩)
    simpa [Fin.sum_univ_three, w, add_assoc] using hcm
  have hc0 := hlayer_c ⟨0, by omega⟩
  have hc1 := hlayer_c ⟨1, by omega⟩
  have hz1 : antiprismZ 1 = 7 / 16 := by dsimp [antiprismZ, antiprismR]; norm_num
  have hcomb0 : (7 / 15 : ℝ) • WithLp.toLp 2 ![0, 0, antiprismZ 0] +
      (8 / 15 : ℝ) • WithLp.toLp 2 ![0, 0, antiprismZ 1] = 0 := by
    rw [hz0, hz1]
    ext r; (rcases fin3_cases r with rfl | rfl | rfl <;> simp); norm_num
  rw [← hcomb0]
  exact convex_convexHull ℝ _ hc0 hc1 (by norm_num) (by norm_num) (by norm_num)

private lemma antiprism_inner_tri_and_off {L : ℕ} (hL : 3 ≤ L) :
    (∀ (t : AntiprismTri L) (i : Fin 3),
      ⟪antiprismNormal L t, antiprismPos L (antiprismTri L hL t i)⟫ = 1) ∧
    (∀ (t : AntiprismTri L) (v : AntiprismVert L),
      (∀ i : Fin 3, antiprismTri L hL t i ≠ v) →
      ⟪antiprismNormal L t, antiprismPos L v⟫ < 1) := by
  obtain ⟨hself, hsh1, hsh5, hsh2, hsh4, hsh3, _, _, hle1, _, _, _⟩ := hexVec_props
  obtain ⟨hr_pos, hr_succ, hz0, hz_ge, _, hz_mono, hratio_gap⟩ := antiprismR_and_Z_props
  have hin3 : ∀ x y : Euc 3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hin2 : ∀ x y : Euc 2, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hDup_pos : ∀ ℓ : Fin (L - 1),
      0 < antiprismR (ℓ.1 + 1) + (4 / (15 * antiprismR ℓ.1)) * antiprismZ (ℓ.1 + 1) := fun ℓ ↦ by
    have hr1 := hr_pos (ℓ.1 + 1)
    have hr0 := hr_pos ℓ.1
    have hz1 := hz_ge (ℓ.1 + 1) (by omega)
    positivity
  have hDdn_pos : ∀ ℓ : Fin (L - 1),
      0 < antiprismR ℓ.1 + (14 / (15 * antiprismR ℓ.1)) * antiprismZ ℓ.1 := fun ℓ ↦ by
    rcases Nat.eq_zero_or_pos ℓ.1 with h0 | hpos
    · rw [h0, hz0]; dsimp [antiprismR]; norm_num
    · have hr0 := hr_pos ℓ.1
      have hz1 := hz_ge ℓ.1 hpos
      positivity
  have hzL_pos : 0 < antiprismZ (L - 1) := lt_of_lt_of_le (by norm_num) (hz_ge (L - 1) (by omega))
  -- Evaluate `D * (⟪normal, pos(m, k)⟫ - 1)` for `T_up` and `T_dn`:
  have hup_diff : ∀ (ℓ : Fin (L - 1)) (j : Fin 3) (v : AntiprismVert L),
      let φ := antiprismAng (ℓ.1 + 1) (triNext3 j)
      let s := 4 / (15 * antiprismR ℓ.1)
      let D := antiprismR (ℓ.1 + 1) + s * antiprismZ (ℓ.1 + 1)
      let t_r := antiprismR v.1.1 / antiprismR ℓ.1
      D * (⟪antiprismNormal L (Sum.inl (ℓ, j, true)), antiprismPos L v⟫ - 1) =
        antiprismR ℓ.1 *
          (t_r * ⟪hexVec φ, hexVec (antiprismAng v.1.1 v.2)⟫ - 1 / 4 +
            (4 / 15 : ℝ) * (1 / 16 - t_r ^ 2)) := by
    intro ℓ j v φ s D t_r
    have hD_ne : D ≠ 0 := (hDup_pos ℓ).ne'
    have hr0_ne : antiprismR ℓ.1 ≠ 0 := (hr_pos ℓ.1).ne'
    have hnorm_v : ⟪antiprismNormal L (Sum.inl (ℓ, j, true)), antiprismPos L v⟫ =
        D⁻¹ * (antiprismR v.1.1 * ⟪hexVec φ, hexVec (antiprismAng v.1.1 v.2)⟫ +
          s * antiprismZ v.1.1) := by
      rw [hin3, hin2]
      dsimp only [antiprismNormal, antiprismPos, φ, s, D]
      simp only [PiLp.smul_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two, smul_eq_mul]
      ring
    rw [hnorm_v, mul_sub, mul_one, mul_inv_cancel_left₀ hD_ne]
    dsimp [D, s, t_r, antiprismZ]
    rw [hr_succ ℓ.1]
    field_simp [hr0_ne]
    ring
  have hdn_diff : ∀ (ℓ : Fin (L - 1)) (j : Fin 3) (v : AntiprismVert L),
      let φ := antiprismAng ℓ.1 j
      let s := 14 / (15 * antiprismR ℓ.1)
      let D := antiprismR ℓ.1 + s * antiprismZ ℓ.1
      let t_r := antiprismR v.1.1 / antiprismR ℓ.1
      D * (⟪antiprismNormal L (Sum.inl (ℓ, j, false)), antiprismPos L v⟫ - 1) =
        antiprismR ℓ.1 *
          (t_r * ⟪hexVec φ, hexVec (antiprismAng v.1.1 v.2)⟫ - 1 +
            (14 / 15 : ℝ) * (1 - t_r ^ 2)) := by
    intro ℓ j v φ s D t_r
    have hD_ne : D ≠ 0 := (hDdn_pos ℓ).ne'
    have hr0_ne : antiprismR ℓ.1 ≠ 0 := (hr_pos ℓ.1).ne'
    have hnorm_v : ⟪antiprismNormal L (Sum.inl (ℓ, j, false)), antiprismPos L v⟫ =
        D⁻¹ * (antiprismR v.1.1 * ⟪hexVec φ, hexVec (antiprismAng v.1.1 v.2)⟫ +
          s * antiprismZ v.1.1) := by
      rw [hin3, hin2]
      dsimp only [antiprismNormal, antiprismPos, φ, s, D]
      simp only [PiLp.smul_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two, smul_eq_mul]
      ring
    rw [hnorm_v, mul_sub, mul_one, mul_inv_cancel_left₀ hD_ne]
    dsimp [D, s, t_r, antiprismZ]
    field_simp [hr0_ne]
    ring
  refine ⟨?_, ?_⟩
  · -- Part 1: `⟪normal, pos(tri i)⟫ = 1`
    rintro (⟨ℓ, j, b⟩ | b) i
    · cases b
      · -- `T_dn(ℓ, j)`:
        have hd := hdn_diff ℓ j (antiprismTri L hL (Sum.inl (ℓ, j, false)) i)
        dsimp only at hd
        have h0 : antiprismR ℓ.1 *
            ((antiprismR (antiprismTri L hL (Sum.inl (ℓ, j, false)) i).1.1 / antiprismR ℓ.1) *
              ⟪hexVec (antiprismAng ℓ.1 j),
                hexVec (antiprismAng (antiprismTri L hL (Sum.inl (ℓ, j, false)) i).1.1
                  (antiprismTri L hL (Sum.inl (ℓ, j, false)) i).2)⟫ - 1 +
              (14 / 15 : ℝ) *
                (1 - (antiprismR (antiprismTri L hL (Sum.inl (ℓ, j, false)) i).1.1 /
                  antiprismR ℓ.1) ^ 2)) = 0 := by
          have hsh := antiprismAng_shifts ℓ.1 j
          have hr_ne := (hr_pos ℓ.1).ne'
          rcases fin3_cases i with rfl | rfl | rfl
          · simp only [antiprismTri, Matrix.cons_val_zero, div_self hr_ne, hself]
            ring
          · simp only [antiprismTri, vec3_val_one, hr_succ ℓ.1, hsh.2.2.1, hsh5]
            field_simp [hr_ne]; ring
          · simp only [antiprismTri, vec3_val_two, hr_succ ℓ.1, hsh.2.2.2.1, hsh1]
            field_simp [hr_ne]; ring
        rw [h0] at hd
        have hsub0 := (mul_eq_zero.mp hd).resolve_left (hDdn_pos ℓ).ne'
        linarith
      · -- `T_up(ℓ, j)`:
        have hd := hup_diff ℓ j (antiprismTri L hL (Sum.inl (ℓ, j, true)) i)
        dsimp only at hd
        have h0 : antiprismR ℓ.1 *
            ((antiprismR (antiprismTri L hL (Sum.inl (ℓ, j, true)) i).1.1 / antiprismR ℓ.1) *
              ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)),
                hexVec (antiprismAng (antiprismTri L hL (Sum.inl (ℓ, j, true)) i).1.1
                  (antiprismTri L hL (Sum.inl (ℓ, j, true)) i).2)⟫ - 1 / 4 +
              (4 / 15 : ℝ) *
                (1 / 16 - (antiprismR (antiprismTri L hL (Sum.inl (ℓ, j, true)) i).1.1 /
                  antiprismR ℓ.1) ^ 2)) = 0 := by
          have hsh := antiprismAng_shifts ℓ.1 j
          have hr_ne := (hr_pos ℓ.1).ne'
          have hvφ := congrArg Fin.val hsh.2.2.2.1
          have hv1 := congrArg Fin.val hsh.1
          have ha_0 : antiprismAng ℓ.1 j =
              ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 5) % 6, by omega⟩ := by
            apply Fin.ext; have := (antiprismAng ℓ.1 j).2; dsimp at hvφ ⊢; omega
          have ha_1 : antiprismAng ℓ.1 (triNext3 j) =
              ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 1) % 6, by omega⟩ := by
            apply Fin.ext; dsimp at hvφ hv1 ⊢; omega
          rcases fin3_cases i with rfl | rfl | rfl
          · simp only [antiprismTri, Matrix.cons_val_zero, div_self hr_ne]
            conv_lhs => rw [ha_0]; simp only [hsh5]
            ring
          · simp only [antiprismTri, vec3_val_one, div_self hr_ne]
            conv_lhs => rw [ha_1]; simp only [hsh1]
            ring
          · simp only [antiprismTri, vec3_val_two, hr_succ ℓ.1, hself]
            field_simp [hr_ne]; ring
        rw [h0] at hd
        have hsub0 := (mul_eq_zero.mp hd).resolve_left (hDup_pos ℓ).ne'
        linarith
    · cases b
      · rw [hin3]; rcases fin3_cases i with rfl | rfl | rfl <;>
          (simp [antiprismNormal, antiprismPos, antiprismTri, hz0]; norm_num)
      · rw [hin3]; rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [antiprismNormal, antiprismPos, antiprismTri, inv_mul_cancel₀ hzL_pos.ne']
  · -- Part 2: `⟪normal, pos v⟫ < 1` when `v` is off `tri t`
    rintro (⟨ℓ, j, b⟩ | b) ⟨m, k⟩ hv_off
    · cases b
      · -- `T_dn(ℓ, j)`:
        have hd := hdn_diff ℓ j (m, k)
        dsimp only at hd
        suffices hneg : antiprismR ℓ.1 *
            ((antiprismR m.1 / antiprismR ℓ.1) *
              ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng m.1 k)⟫ - 1 +
              (14 / 15 : ℝ) * (1 - (antiprismR m.1 / antiprismR ℓ.1) ^ 2)) < 0 by
          rw [← hd] at hneg
          have hsub_neg : ⟪antiprismNormal L (Sum.inl (ℓ, j, false)), antiprismPos L (m, k)⟫ - 1 <
              0 := by nlinarith [hDdn_pos ℓ]
          linarith
        refine mul_neg_of_pos_of_neg (hr_pos ℓ.1) ?_
        by_cases hm0 : m.1 = ℓ.1
        · have hk_ne : k ≠ j := fun hkj ↦ hv_off 0 (Prod.ext (Fin.ext hm0.symm) hkj.symm)
          have hk_or : k = triNext3 j ∨ k = triPrev3 j := by
            fin_cases j <;> fin_cases k <;>
              first | exact (hk_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
          have hsh := antiprismAng_shifts ℓ.1 j
          rw [hm0, div_self (hr_pos ℓ.1).ne']
          rcases hk_or with hkn | hkp
          · rw [hkn, hsh.1, hsh2]; norm_num
          · rw [hkp, hsh.2.1, hsh4]; norm_num
        · by_cases hm1 : m.1 = ℓ.1 + 1
          · have hk_ne1 : k ≠ j := fun hkj ↦ hv_off 1 (Prod.ext (Fin.ext hm1.symm) hkj.symm)
            have hk_ne2 : k ≠ triNext3 j :=
              fun hkj ↦ hv_off 2 (Prod.ext (Fin.ext hm1.symm) hkj.symm)
            have hk_prev : k = triPrev3 j := by
              fin_cases j <;> fin_cases k <;>
                first | exact (hk_ne1 rfl).elim | exact (hk_ne2 rfl).elim | rfl
            have hsh := antiprismAng_shifts ℓ.1 j
            rw [hm1, hk_prev, hr_succ ℓ.1, hsh.2.2.2.2, hsh3]
            field_simp [(hr_pos ℓ.1).ne']; norm_num
          · set t_r := antiprismR m.1 / antiprismR ℓ.1
            have ht_pos : 0 < t_r := div_pos (hr_pos m.1) (hr_pos ℓ.1)
            have hin_le : t_r * ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng m.1 k)⟫ ≤ t_r :=
              mul_le_of_le_one_right ht_pos.le (hle1 _ _)
            rcases hratio_gap ℓ.1 m.1 hm0 hm1 with hle16 | hge4 <;> nlinarith
      · -- `T_up(ℓ, j)`:
        have hd := hup_diff ℓ j (m, k)
        dsimp only at hd
        suffices hneg : antiprismR ℓ.1 *
            ((antiprismR m.1 / antiprismR ℓ.1) *
              ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)), hexVec (antiprismAng m.1 k)⟫ -
                1 / 4 +
              (4 / 15 : ℝ) * (1 / 16 - (antiprismR m.1 / antiprismR ℓ.1) ^ 2)) < 0 by
          rw [← hd] at hneg
          have hsub_neg : ⟪antiprismNormal L (Sum.inl (ℓ, j, true)), antiprismPos L (m, k)⟫ - 1 <
              0 := by nlinarith [hDup_pos ℓ]
          linarith
        refine mul_neg_of_pos_of_neg (hr_pos ℓ.1) ?_
        have hsh := antiprismAng_shifts ℓ.1 j
        have hvφ := congrArg Fin.val hsh.2.2.2.1
        by_cases hm0 : m.1 = ℓ.1
        · have hk_ne0 : k ≠ j := fun hkj ↦ hv_off 0 (Prod.ext (Fin.ext hm0.symm) hkj.symm)
          have hk_ne1 : k ≠ triNext3 j :=
            fun hkj ↦ hv_off 1 (Prod.ext (Fin.ext hm0.symm) hkj.symm)
          have hk_prev : k = triPrev3 j := by
            fin_cases j <;> fin_cases k <;>
              first | exact (hk_ne0 rfl).elim | exact (hk_ne1 rfl).elim | rfl
          have hvp := congrArg Fin.val hsh.2.1
          have ha_p : antiprismAng ℓ.1 (triPrev3 j) =
              ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 3) % 6, by omega⟩ := by
            apply Fin.ext; dsimp at hvφ hvp ⊢; omega
          rw [hm0, hk_prev, div_self (hr_pos ℓ.1).ne', ha_p, hsh3]
          norm_num
        · by_cases hm1 : m.1 = ℓ.1 + 1
          · have hk_ne2 : k ≠ triNext3 j :=
              fun hkj ↦ hv_off 2 (Prod.ext (Fin.ext hm1.symm) hkj.symm)
            have hk_or : k = j ∨ k = triPrev3 j := by
              fin_cases j <;> fin_cases k <;>
                first | exact (hk_ne2 rfl).elim | exact Or.inl rfl | exact Or.inr rfl
            rw [hm1, hr_succ ℓ.1]
            rcases hk_or with hkj | hkp
            · have hvj := congrArg Fin.val hsh.2.2.1
              have ha_j : antiprismAng (ℓ.1 + 1) j =
                  ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 4) % 6, by omega⟩ := by
                apply Fin.ext; dsimp at hvφ hvj ⊢; omega
              rw [hkj, ha_j, hsh4]; field_simp [(hr_pos ℓ.1).ne']; norm_num
            · have hvp := congrArg Fin.val hsh.2.2.2.2
              have ha_p : antiprismAng (ℓ.1 + 1) (triPrev3 j) =
                  ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 2) % 6, by omega⟩ := by
                apply Fin.ext; dsimp at hvφ hvp ⊢; omega
              rw [hkp, ha_p, hsh2]; field_simp [(hr_pos ℓ.1).ne']; norm_num
          · set t_r := antiprismR m.1 / antiprismR ℓ.1
            have ht_pos : 0 < t_r := div_pos (hr_pos m.1) (hr_pos ℓ.1)
            have hin_le :
                t_r * ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)),
                  hexVec (antiprismAng m.1 k)⟫ ≤ t_r :=
              mul_le_of_le_one_right ht_pos.le (hle1 _ _)
            rcases hratio_gap ℓ.1 m.1 hm0 hm1 with hle16 | hge4 <;> nlinarith
    · cases b
      · -- Bottom cap `Sum.inr false`:
        have hm_ne0 : m.1 ≠ 0 := by
          intro hm0
          rcases fin3_cases k with rfl | rfl | rfl
          · exact hv_off 0 (Prod.ext (Fin.ext hm0.symm) rfl)
          · exact hv_off 1 (Prod.ext (Fin.ext hm0.symm) rfl)
          · exact hv_off 2 (Prod.ext (Fin.ext hm0.symm) rfl)
        have hz_m := hz_ge m.1 (Nat.pos_of_ne_zero hm_ne0)
        rw [hin3]; simp only [antiprismNormal, antiprismPos,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two, zero_mul, add_zero, zero_add]
        linarith
      · -- Top cap `Sum.inr true`:
        have hm_lt : m.1 < L - 1 := by
          have hm_le : m.1 ≤ L - 1 := by have := m.2; omega
          refine lt_of_le_of_ne hm_le fun hm_eq ↦ ?_
          rcases fin3_cases k with rfl | rfl | rfl
          · exact hv_off 0 (Prod.ext (Fin.ext hm_eq.symm) rfl)
          · exact hv_off 1 (Prod.ext (Fin.ext hm_eq.symm) rfl)
          · exact hv_off 2 (Prod.ext (Fin.ext hm_eq.symm) rfl)
        have hz_lt : antiprismZ m.1 < antiprismZ (L - 1) := hz_mono hm_lt
        rw [hin3]; simp only [antiprismNormal, antiprismPos,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two, zero_mul, add_zero, zero_add]
        exact (inv_mul_lt_iff₀ hzL_pos).mpr (by linarith)

private lemma antiprism_halfspace_subset_conv {L : ℕ} (hL : 3 ≤ L)
    (x : Euc 3) (hx_all : ∀ t : AntiprismTri L, ⟪antiprismNormal L t, x⟫ ≤ 1) :
    x ∈ convexHull ℝ (Set.range (antiprismPos L)) := by
  obtain ⟨_, _, _, _, _, _, hneg3, hsum3, _, _, _, hexp2⟩ := hexVec_props
  obtain ⟨hr_pos, hr_succ, hz0, hz_ge, hz_diff, _, _⟩ := antiprismR_and_Z_props
  have hin3 : ∀ u v : Euc 3, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  -- 1. Extract `antiprismZ 0 ≤ x 2 ≤ antiprismZ (L - 1)` from the two cap inequalities:
  have hx2_lo : antiprismZ 0 ≤ x 2 := by
    have h := hx_all (Sum.inr false)
    rw [hin3] at h
    simp only [antiprismNormal, Matrix.cons_val_zero, vec3_val_one,
      vec3_val_two, zero_mul, add_zero, zero_add] at h
    rw [hz0]; linarith
  have hzL_pos : 0 < antiprismZ (L - 1) := lt_of_lt_of_le (by norm_num) (hz_ge (L - 1) (by omega))
  have hx2_hi : x 2 ≤ antiprismZ (L - 1) := by
    have h := hx_all (Sum.inr true)
    rw [hin3] at h
    simp only [antiprismNormal, Matrix.cons_val_zero, vec3_val_one,
      vec3_val_two, zero_mul, add_zero, zero_add] at h
    exact (inv_mul_le_iff₀ hzL_pos).mp h |>.trans_eq (mul_one _)
  -- 2. Locate a slab `ℓ : Fin (L - 1)` with `antiprismZ ℓ.1 ≤ x 2 ≤ antiprismZ (ℓ.1 + 1)`:
  have hex_slab : ∃ ℓ : Fin (L - 1), antiprismZ ℓ.1 ≤ x 2 ∧ x 2 ≤ antiprismZ (ℓ.1 + 1) := by
    have hrec : ∀ k : ℕ, k ≤ L - 1 → 1 ≤ k → x 2 ≤ antiprismZ k →
        ∃ m : ℕ, m < k ∧ antiprismZ m ≤ x 2 ∧ x 2 ≤ antiprismZ (m + 1) := by
      intro k hk_le hk1 hxk
      induction k with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le (by omega : 0 ≤ n) with hn0 | hn_pos
        · exact ⟨0, by omega, hn0 ▸ hx2_lo, hn0 ▸ hxk⟩
        · by_cases hzn : antiprismZ n ≤ x 2
          · exact ⟨n, Nat.lt_succ_self n, hzn, hxk⟩
          · obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := ih (by omega) hn_pos (le_of_not_ge hzn)
            exact ⟨m, Nat.lt_succ_of_lt hm_lt, hm_lo, hm_hi⟩
    obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := hrec (L - 1) le_rfl (by omega) hx2_hi
    exact ⟨⟨m, hm_lt⟩, hm_lo, hm_hi⟩
  obtain ⟨ℓ, hℓ_lo, hℓ_hi⟩ := hex_slab
  have hdz_pos : 0 < antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1 := by
    rw [hz_diff ℓ.1]; exact mul_pos (by norm_num) (sq_pos_of_pos (hr_pos ℓ.1))
  set lam : ℝ := (x 2 - antiprismZ ℓ.1) / (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hℓ_lo) hdz_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hdz_pos).mpr (by linarith)
  have hx2_eq : x 2 = (1 - lam) * antiprismZ ℓ.1 + lam * antiprismZ (ℓ.1 + 1) := by
    dsimp [lam]; field_simp [hdz_pos.ne']; ring
  -- 3. Unpack the 6 side-triangle inequalities at slab `ℓ`:
  let x2d : Euc 2 := WithLp.toLp 2 ![x 0, x 1]
  let wVec (j : Fin 3) : Euc 2 := hexVec (antiprismAng ℓ.1 j)
  have hw_dn : ∀ j : Fin 3,
      ⟪wVec j, x2d⟫ ≤ (1 - lam) * antiprismR ℓ.1 + lam * (antiprismR (ℓ.1 + 1) / 2) := by
    intro j
    set D_dn := antiprismR ℓ.1 + (14 / (15 * antiprismR ℓ.1)) * antiprismZ ℓ.1
    have hD_pos : 0 < D_dn := by
      dsimp [D_dn]
      rcases Nat.eq_zero_or_pos ℓ.1 with h0 | hpos
      · rw [h0, hz0]; dsimp [antiprismR]; norm_num
      · have := hr_pos ℓ.1; have := hz_ge ℓ.1 hpos; positivity
    have h := hx_all (Sum.inl (ℓ, j, false))
    have hexp_h : ⟪antiprismNormal L (Sum.inl (ℓ, j, false)), x⟫ =
        D_dn⁻¹ * (⟪wVec j, x2d⟫ + (14 / (15 * antiprismR ℓ.1)) * x 2) := by
      rw [hin3, hin2]; dsimp only [antiprismNormal, D_dn, wVec, x2d]
      simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec3_val_two, smul_eq_mul]
      ring
    rw [hexp_h] at h
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    rw [mul_inv_cancel_left₀ hD_pos.ne', mul_one, hx2_eq] at hm
    dsimp only [D_dn] at hm
    have hz_lin : (1 - lam) * antiprismZ ℓ.1 + lam * antiprismZ (ℓ.1 + 1) =
        antiprismZ ℓ.1 + lam * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) := by ring
    have hslope : (14 / (15 * antiprismR ℓ.1)) * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) =
        antiprismR ℓ.1 - antiprismR (ℓ.1 + 1) / 2 := by
      rw [hz_diff ℓ.1, hr_succ ℓ.1]; field_simp [(hr_pos ℓ.1).ne']; ring
    rw [hz_lin, mul_add, ← mul_assoc, mul_comm (14 / (15 * antiprismR ℓ.1)) lam,
      mul_assoc, hslope] at hm
    linarith
  have hw_up : ∀ j : Fin 3,
      -⟪wVec j, x2d⟫ ≤ (1 - lam) * (antiprismR ℓ.1 / 2) + lam * antiprismR (ℓ.1 + 1) := by
    intro j
    let j₁ := triNext3 j
    set D_up := antiprismR (ℓ.1 + 1) + (4 / (15 * antiprismR ℓ.1)) * antiprismZ (ℓ.1 + 1)
    have hD_pos : 0 < D_up := by
      dsimp [D_up]
      have := hr_pos (ℓ.1 + 1); have := hr_pos ℓ.1; have := hz_ge (ℓ.1 + 1) (by omega); positivity
    have h := hx_all (Sum.inl (ℓ, j₁, true))
    have hφ_neg : hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j₁)) = -wVec j := by
      have h1 : triNext3 j₁ = triPrev3 j := (triNext3_props j).2.2.1
      have h2 : antiprismAng (ℓ.1 + 1) (triPrev3 j) =
          ⟨((antiprismAng ℓ.1 j).1 + 3) % 6, by omega⟩ := (antiprismAng_shifts ℓ.1 j).2.2.2.2
      rw [h1, h2, hneg3]
    have hexp_h : ⟪antiprismNormal L (Sum.inl (ℓ, j₁, true)), x⟫ =
        D_up⁻¹ * (-⟪wVec j, x2d⟫ + (4 / (15 * antiprismR ℓ.1)) * x 2) := by
      rw [hin3, hin2]; dsimp only [antiprismNormal, D_up, wVec, x2d]
      simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec3_val_two, smul_eq_mul, hφ_neg, PiLp.neg_apply]
      ring
    rw [hexp_h] at h
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    rw [mul_inv_cancel_left₀ hD_pos.ne', mul_one, hx2_eq] at hm
    dsimp only [D_up] at hm
    have hz_lin : (1 - lam) * antiprismZ ℓ.1 + lam * antiprismZ (ℓ.1 + 1) =
        antiprismZ (ℓ.1 + 1) - (1 - lam) * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) := by ring
    have hslope : (4 / (15 * antiprismR ℓ.1)) * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) =
        antiprismR ℓ.1 / 2 - antiprismR (ℓ.1 + 1) := by
      rw [hz_diff ℓ.1, hr_succ ℓ.1]; field_simp [(hr_pos ℓ.1).ne']; ring
    rw [hz_lin, mul_sub, ← mul_assoc, mul_comm (4 / (15 * antiprismR ℓ.1)) (1 - lam),
      mul_assoc, hslope] at hm
    linarith
  -- 4. Explicit 6-vertex convex weights via `max 0 δ_j + rem / 3`:
  set A : ℝ := (1 - lam) * antiprismR ℓ.1
  set B : ℝ := lam * antiprismR (ℓ.1 + 1)
  have hA_nn : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hlam1) (hr_pos ℓ.1).le
  have hB_nn : 0 ≤ B := mul_nonneg hlam0 (hr_pos (ℓ.1 + 1)).le
  let p_c (j : Fin 3) : ℝ := (2 / 3 : ℝ) * ⟪wVec j, x2d⟫
  have hp_sum0 : p_c 0 + p_c 1 + p_c 2 = 0 := by
    have hsh := antiprismAng_shifts ℓ.1 0
    have hw1 : wVec 1 = hexVec ⟨((antiprismAng ℓ.1 0).1 + 2) % 6, by omega⟩ := by
      dsimp [wVec]; rw [← hsh.1]; rfl
    have hw2 : wVec 2 = hexVec ⟨((antiprismAng ℓ.1 0).1 + 4) % 6, by omega⟩ := by
      dsimp [wVec]; rw [← hsh.2.1]; rfl
    have hs := hsum3 (antiprismAng ℓ.1 0)
    dsimp [p_c]; rw [hw1, hw2]
    have hin_s : ⟪hexVec (antiprismAng ℓ.1 0) +
        hexVec ⟨((antiprismAng ℓ.1 0).1 + 2) % 6, by omega⟩ +
        hexVec ⟨((antiprismAng ℓ.1 0).1 + 4) % 6, by omega⟩, x2d⟫ = 0 := by
      rw [hs, inner_zero_left]
    rw [inner_add_left, inner_add_left] at hin_s
    linarith
  let δ (j : Fin 3) : ℝ := p_c j + (1 / 3 : ℝ) * (A - B)
  have hδ_sum : δ 0 + δ 1 + δ 2 = A - B := by dsimp [δ]; linarith
  have hδ_hi : ∀ j : Fin 3, δ j ≤ A := fun j ↦ by
    have h := hw_dn j; dsimp [δ, p_c, A, B]; linarith
  have hδ_lo : ∀ j : Fin 3, -B ≤ δ j := fun j ↦ by
    have h := hw_up j; dsimp [δ, p_c, A, B]; linarith
  set S_u : ℝ := max 0 (δ 0) + max 0 (δ 1) + max 0 (δ 2)
  have hSu_le : S_u ≤ A := by
    dsimp [S_u]
    have h0_hi := hδ_hi 0
    have h1_hi := hδ_hi 1
    have h2_hi := hδ_hi 2
    have h0_lo := hδ_lo 0
    have h1_lo := hδ_lo 1
    have h2_lo := hδ_lo 2
    rcases max_choice 0 (δ 0) with hm0 | hm0 <;>
      rcases max_choice 0 (δ 1) with hm1 | hm1 <;>
      rcases max_choice 0 (δ 2) with hm2 | hm2 <;>
      rw [hm0, hm1, hm2] <;> linarith
  set rem : ℝ := A - S_u
  have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hSu_le
  let a_w (j : Fin 3) : ℝ := max 0 (δ j) + rem / 3
  let b_w (j : Fin 3) : ℝ := max 0 (-δ j) + rem / 3
  have ha_nn : ∀ j : Fin 3, 0 ≤ a_w j := fun j ↦ add_nonneg (le_max_left 0 _) (by positivity)
  have hb_nn : ∀ j : Fin 3, 0 ≤ b_w j := fun j ↦ add_nonneg (le_max_left 0 _) (by positivity)
  have hab_diff : ∀ j : Fin 3, a_w j - b_w j = δ j := fun j ↦ by
    dsimp [a_w, b_w]
    have hmax : max 0 (δ j) - max 0 (-δ j) = δ j := by
      rcases le_total 0 (δ j) with hj | hj
      · rw [max_eq_right hj, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hj, max_eq_right (by linarith)]; ring
    linarith
  have ha_sum : a_w 0 + a_w 1 + a_w 2 = A := by dsimp [a_w, rem, S_u]; ring
  have hb_sum : b_w 0 + b_w 1 + b_w 2 = B := by
    have h0 := hab_diff 0; have h1 := hab_diff 1; have h2 := hab_diff 2
    linarith
  let α_w (j : Fin 3) : ℝ := a_w j / antiprismR ℓ.1
  let β_w (j : Fin 3) : ℝ := b_w j / antiprismR (ℓ.1 + 1)
  let wt : Fin 3 ⊕ Fin 3 → ℝ
    | Sum.inl j => α_w j
    | Sum.inr j => β_w j
  let vt : Fin 3 ⊕ Fin 3 → AntiprismVert L
    | Sum.inl j => (⟨ℓ.1, by omega⟩, j)
    | Sum.inr j => (⟨ℓ.1 + 1, by omega⟩, triPrev3 j)
  have hwt_nn : ∀ s : Fin 3 ⊕ Fin 3, 0 ≤ wt s := by
    rintro (j | j)
    · exact div_nonneg (ha_nn j) (hr_pos ℓ.1).le
    · exact div_nonneg (hb_nn j) (hr_pos (ℓ.1 + 1)).le
  have hwt_sum1 : ∑ s : Fin 3 ⊕ Fin 3, wt s = 1 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [wt, α_w, β_w]
    rw [← add_div, ← add_div, ← add_div, ← add_div, ha_sum, hb_sum]
    dsimp [A, B]
    field_simp [(hr_pos ℓ.1).ne', (hr_pos (ℓ.1 + 1)).ne']
    ring
  have hx_comb : (∑ s : Fin 3 ⊕ Fin 3, wt s • antiprismPos L (vt s)) = x := by
    have h2d_x : (∑ j : Fin 3, (a_w j - b_w j) • wVec j) = x2d := by
      simp_rw [hab_diff]
      rw [Fin.sum_univ_three]
      have hsh := antiprismAng_shifts ℓ.1 0
      have hw1 : wVec 1 = hexVec ⟨((antiprismAng ℓ.1 0).1 + 2) % 6, by omega⟩ := by
        dsimp [wVec]; rw [← hsh.1]; rfl
      have hw2 : wVec 2 = hexVec ⟨((antiprismAng ℓ.1 0).1 + 4) % 6, by omega⟩ := by
        dsimp [wVec]; rw [← hsh.2.1]; rfl
      have hs0 := hsum3 (antiprismAng ℓ.1 0)
      rw [← hw1, ← hw2] at hs0
      have hex := hexp2 (antiprismAng ℓ.1 0) x2d
      rw [← hw1, ← hw2] at hex
      change δ 0 • wVec 0 + δ 1 • wVec 1 + δ 2 • wVec 2 = x2d
      dsimp [δ, p_c, wVec] at hs0 hex ⊢
      calc ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng ℓ.1 0), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
              hexVec (antiprismAng ℓ.1 0) +
            ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng ℓ.1 1), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
              hexVec (antiprismAng ℓ.1 1) +
            ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng ℓ.1 2), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
              hexVec (antiprismAng ℓ.1 2)
          = (2 / 3 : ℝ) •
              (⟪hexVec (antiprismAng ℓ.1 0), x2d⟫ • hexVec (antiprismAng ℓ.1 0) +
                ⟪hexVec (antiprismAng ℓ.1 1), x2d⟫ • hexVec (antiprismAng ℓ.1 1) +
                ⟪hexVec (antiprismAng ℓ.1 2), x2d⟫ • hexVec (antiprismAng ℓ.1 2)) +
            ((1 / 3 : ℝ) * (A - B)) •
              (hexVec (antiprismAng ℓ.1 0) + hexVec (antiprismAng ℓ.1 1) +
                hexVec (antiprismAng ℓ.1 2)) := by module
        _ = x2d := by rw [← hex, hs0, smul_zero, add_zero]
    have hneg_prev : ∀ j : Fin 3,
        hexVec (antiprismAng (ℓ.1 + 1) (triPrev3 j)) = -wVec j := fun j ↦ by
      rw [(antiprismAng_shifts ℓ.1 j).2.2.2.2, hneg3]
    rw [Fintype.sum_sum_type]
    have hr0_ne := (hr_pos ℓ.1).ne'
    have hr1_ne := (hr_pos (ℓ.1 + 1)).ne'
    ext r; rcases fin3_cases r with rfl | rfl | rfl
    · have h0 := congrArg (fun u : Euc 2 ↦ u 0) h2d_x
      rw [Fin.sum_univ_three] at h0
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, wt, vt, α_w, β_w,
        antiprismPos, Matrix.cons_val_zero, hneg_prev, x2d] at h0 ⊢
      have ha0 : ∀ j : Fin 3,
          a_w j / antiprismR ℓ.1 * (antiprismR ℓ.1 * wVec j 0) = a_w j * wVec j 0 :=
        fun j ↦ by field_simp [hr0_ne]
      have hb0 : ∀ j : Fin 3,
          b_w j / antiprismR (ℓ.1 + 1) * (antiprismR (ℓ.1 + 1) * -(wVec j 0)) =
            -(b_w j * wVec j 0) := fun j ↦ by field_simp [hr1_ne]
      rw [ha0 0, ha0 1, ha0 2, hb0 0, hb0 1, hb0 2]
      linarith
    · have h1 := congrArg (fun u : Euc 2 ↦ u 1) h2d_x
      rw [Fin.sum_univ_three] at h1
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, x2d] at h1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, wt, vt, α_w, β_w,
        antiprismPos, vec3_val_one, hneg_prev]
      have ha1 : ∀ j : Fin 3,
          a_w j / antiprismR ℓ.1 * (antiprismR ℓ.1 * wVec j 1) = a_w j * wVec j 1 :=
        fun j ↦ by field_simp [hr0_ne]
      have hb1 : ∀ j : Fin 3,
          b_w j / antiprismR (ℓ.1 + 1) * (antiprismR (ℓ.1 + 1) * -(wVec j 1)) =
            -(b_w j * wVec j 1) := fun j ↦ by field_simp [hr1_ne]
      rw [ha1 0, ha1 1, ha1 2, hb1 0, hb1 1, hb1 2]
      linarith
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, wt, vt, α_w, β_w, antiprismPos,
        vec3_val_two]
      have hαs : (a_w 0 / antiprismR ℓ.1 * antiprismZ ℓ.1 +
          a_w 1 / antiprismR ℓ.1 * antiprismZ ℓ.1 +
          a_w 2 / antiprismR ℓ.1 * antiprismZ ℓ.1) = (1 - lam) * antiprismZ ℓ.1 := by
        rw [← add_mul, ← add_mul, ← add_div, ← add_div, ha_sum]
        dsimp [A]; field_simp [hr0_ne]
      have hβs : (b_w 0 / antiprismR (ℓ.1 + 1) * antiprismZ (ℓ.1 + 1) +
          b_w 1 / antiprismR (ℓ.1 + 1) * antiprismZ (ℓ.1 + 1) +
          b_w 2 / antiprismR (ℓ.1 + 1) * antiprismZ (ℓ.1 + 1)) =
          lam * antiprismZ (ℓ.1 + 1) := by
        rw [← add_mul, ← add_mul, ← add_div, ← add_div, hb_sum]
        dsimp [B]; field_simp [hr1_ne]
      rw [hαs, hβs, hx2_eq]
  rw [← hx_comb]
  exact (convex_convexHull ℝ _).sum_mem (fun s _ ↦ hwt_nn s) hwt_sum1
    (fun s _ ↦ subset_convexHull ℝ _ ⟨vt s, rfl⟩)

private lemma antiprism_combinatorial_fields {L : ℕ} (hL : 3 ≤ L) :
    Function.Injective (antiprismPos L) ∧
    (∀ t : AntiprismTri L, Function.Injective (antiprismTri L hL t)) ∧
    (∀ t₁ t₂ : AntiprismTri L,
      (∀ i : Fin 3, ∃ j : Fin 3, antiprismTri L hL t₁ i = antiprismTri L hL t₂ j) → t₁ = t₂) ∧
    (∀ v : AntiprismVert L, ∃ (t : AntiprismTri L) (i : Fin 3), antiprismTri L hL t i = v) ∧
    (∀ u v : AntiprismVert L, u ≠ v →
      ∃ (t : AntiprismTri L) (i : Fin 3),
        antiprismTri L hL t i = v ∧ ∀ j : Fin 3, antiprismTri L hL t j ≠ u) ∧
    (∀ t : AntiprismTri L,
      eucCross3
        (antiprismPos L (antiprismTri L hL t 1) - antiprismPos L (antiprismTri L hL t 0))
        (antiprismPos L (antiprismTri L hL t 2) - antiprismPos L (antiprismTri L hL t 0)) ≠ 0) := by
  obtain ⟨hself, _, _, hsh2, hsh4, _, _, _, _, hnorm3, hdet_cap, _⟩ := hexVec_props
  obtain ⟨hr_pos, _, _, _, hz_diff, hz_mono, _⟩ := antiprismR_and_Z_props
  -- 1. `pos_inj`:
  have hpos_inj : Function.Injective (antiprismPos L) := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
    have hz_eq := congrArg (fun w : Euc 3 ↦ w 2) heq
    simp only [antiprismPos, vec3_val_two] at hz_eq
    have hm_eq : m₁ = m₂ := Fin.ext (hz_mono.injective hz_eq)
    subst hm_eq
    have h0 := congrArg (fun w : Euc 3 ↦ w 0) heq
    have h1 := congrArg (fun w : Euc 3 ↦ w 1) heq
    simp only [antiprismPos, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu_eq : hexVec (antiprismAng m₁.1 j₁) = hexVec (antiprismAng m₁.1 j₂) := by
      ext r; fin_cases r
      · exact mul_left_cancel₀ (hr_pos m₁.1).ne' h0
      · exact mul_left_cancel₀ (hr_pos m₁.1).ne' h1
    by_contra hj_ne
    have hin_eq : ⟪hexVec (antiprismAng m₁.1 j₁), hexVec (antiprismAng m₁.1 j₂)⟫ = 1 := by
      rw [hu_eq, hself]
    have hjk : j₂ = triNext3 j₁ ∨ j₂ = triPrev3 j₁ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    have hsh := antiprismAng_shifts m₁.1 j₁
    rcases hjk with rfl | rfl
    · rw [hsh.1, hsh2] at hin_eq; norm_num at hin_eq
    · rw [hsh.2.1, hsh4] at hin_eq; norm_num at hin_eq
  -- 2. `tri_inj`:
  have htri_inj : ∀ t : AntiprismTri L, Function.Injective (antiprismTri L hL t) := by
    rintro (⟨ℓ, j, b⟩ | b) i₁ i₂ heq
    · have hne_j : j ≠ triNext3 j := (triNext3_props j).2.2.2.1
      have hne_m : (⟨ℓ.1, by omega⟩ : Fin L) ≠ ⟨ℓ.1 + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      cases b <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [antiprismTri, hne_j, hne_j.symm, hne_m, hne_m.symm] at heq ⊢
    · cases b <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [antiprismTri] at heq ⊢
  -- 3. `tri_set_inj`: proved directly via `antiprism_inner_tri_and_off`!
  -- Wait: if `Set.range (tri t₁) ⊆ Set.range (tri t₂)` and `t₁ ≠ t₂`, wait: each `t₂` is the UNIQUE
  -- triangle where `⟪normal t₂, pos v⟫ = 1`!
  -- So if `Set.range (tri t₁) ⊆ Set.range (tri t₂)`, let's check directly by layer/vertex counts!
  have htri_set_inj : ∀ t₁ t₂ : AntiprismTri L,
      (∀ i : Fin 3, ∃ j : Fin 3, antiprismTri L hL t₁ i = antiprismTri L hL t₂ j) → t₁ = t₂ := by
    intro t₁ t₂ hsub
    -- Count how many `i : Fin 3` lie in each layer!
    have hlayer_mem : ∀ (t : AntiprismTri L) (i : Fin 3),
        match t with
        | Sum.inl (ℓ, _, true) =>
            (antiprismTri L hL t i).1.1 = ℓ.1 ∨ (antiprismTri L hL t i).1.1 = ℓ.1 + 1
        | Sum.inl (ℓ, _, false) =>
            (antiprismTri L hL t i).1.1 = ℓ.1 ∨ (antiprismTri L hL t i).1.1 = ℓ.1 + 1
        | Sum.inr false => (antiprismTri L hL t i).1.1 = 0
        | Sum.inr true => (antiprismTri L hL t i).1.1 = L - 1 := by
      rintro (⟨ℓ, j, b⟩ | b) i <;> cases b <;> fin_cases i <;> simp [antiprismTri]
    -- Since `tri_inj t₁`, `hsub` is a bijection on the 3-element ranges!
    rcases t₁ with ⟨ℓ₁, j₁, b₁⟩ | b₁ <;> rcases t₂ with ⟨ℓ₂, j₂, b₂⟩ | b₂
    · -- Both side triangles: `(tri t₁ 0).1.1 = ℓ₁.1` and `(tri t₁ 2).1.1 = ℓ₁.1 + 1`:
      obtain ⟨k₀, hk₀⟩ := hsub 0
      obtain ⟨k₂, hk₂⟩ := hsub 2
      have hm0 : (antiprismTri L hL (Sum.inl (ℓ₁, j₁, b₁)) 0).1.1 = ℓ₁.1 := by
        cases b₁ <;> rfl
      have hm2 : (antiprismTri L hL (Sum.inl (ℓ₁, j₁, b₁)) 2).1.1 = ℓ₁.1 + 1 := by
        cases b₁ <;> rfl
      have hl₀ : (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) k₀).1.1 = ℓ₂.1 ∨
          (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) k₀).1.1 = ℓ₂.1 + 1 := by
        cases b₂
        · exact hlayer_mem (Sum.inl (ℓ₂, j₂, false)) k₀
        · exact hlayer_mem (Sum.inl (ℓ₂, j₂, true)) k₀
      have hl₂ : (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) k₂).1.1 = ℓ₂.1 ∨
          (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) k₂).1.1 = ℓ₂.1 + 1 := by
        cases b₂
        · exact hlayer_mem (Sum.inl (ℓ₂, j₂, false)) k₂
        · exact hlayer_mem (Sum.inl (ℓ₂, j₂, true)) k₂
      rw [← hk₀, hm0] at hl₀
      rw [← hk₂, hm2] at hl₂
      have hℓ_eq : ℓ₁ = ℓ₂ := Fin.ext (by omega)
      subst hℓ_eq
      -- Count vertices at layer `ℓ₁.1`: `true` has `2` (`i = 0, 1`), `false` has `1` (`i = 0`)!
      obtain ⟨k₁, hk₁⟩ := hsub 1
      have hk01 : k₀ ≠ k₁ := fun h ↦
        absurd (hk₀.trans (h ▸ hk₁.symm)) ((htri_inj _).ne (by decide))
      have hk02 : k₀ ≠ k₂ := fun h ↦
        absurd (hk₀.trans (h ▸ hk₂.symm)) ((htri_inj _).ne (by decide))
      have hk12 : k₁ ≠ k₂ := fun h ↦
        absurd (hk₁.trans (h ▸ hk₂.symm)) ((htri_inj _).ne (by decide))
      cases b₁ <;> cases b₂
      · -- `false, false`: `i = 0` is the unique vertex in layer `ℓ₁.1`:
        have hk₀_0 : k₀ = 0 := by
          fin_cases k₀
          · rfl
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₀
            simp [antiprismTri] at hv
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₀
            simp [antiprismTri] at hv
        rw [hk₀_0] at hk₀
        have hj_eq : j₁ = j₂ := congrArg Prod.snd hk₀
        subst hj_eq; rfl
      · -- `false, true`: `i = 1, 2` both have layer `ℓ₁.1 + 1`, impossible for `true`:
        exfalso
        have hv1 := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₁
        have hv2 := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₂
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [antiprismTri] at hv1 hv2 hk12
      · -- `true, false`: `i = 0, 1` both have layer `ℓ₁.1`, impossible!
        exfalso
        have hv0 := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₀
        have hv1 := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₁
        fin_cases k₀ <;> fin_cases k₁ <;>
          simp [antiprismTri] at hv0 hv1 hk01
      · -- `true, true`: `i = 2` is the unique vertex in layer `ℓ₁.1 + 1`, so `k₂ = 2`!
        have hk₂_2 : k₂ = 2 := by
          fin_cases k₂
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₂
            simp [antiprismTri] at hv
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₂
            simp [antiprismTri] at hv
          · rfl
        rw [hk₂_2] at hk₂
        have hnx_eq : triNext3 j₁ = triNext3 j₂ := congrArg Prod.snd hk₂
        have hj_eq : j₁ = j₂ := by
          rw [← (triNext3_props j₁).2.1, hnx_eq, (triNext3_props j₂).2.1]
        subst hj_eq; rfl
    · -- Side vs cap: `i = 0` at `ℓ₁.1` and `i = 2` at `ℓ₁.1 + 1` cannot both match cap layer:
      exfalso
      obtain ⟨k₀, hk₀⟩ := hsub 0
      obtain ⟨k₂, hk₂⟩ := hsub 2
      have hm0 : (antiprismTri L hL (Sum.inl (ℓ₁, j₁, b₁)) 0).1.1 = ℓ₁.1 := by cases b₁ <;> rfl
      have hm2 : (antiprismTri L hL (Sum.inl (ℓ₁, j₁, b₁)) 2).1.1 = ℓ₁.1 + 1 := by cases b₁ <;> rfl
      have hl₀ := hlayer_mem (Sum.inr b₂) k₀
      have hl₂ := hlayer_mem (Sum.inr b₂) k₂
      cases b₂ <;> (rw [← hk₀, hm0] at hl₀; rw [← hk₂, hm2] at hl₂; dsimp only at hl₀ hl₂; omega)
    · -- Cap vs side: cap lies in 1 layer, side has `0` at `ℓ₂.1` and `2` at `ℓ₂.1 + 1`:
      exfalso
      let f : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hsub i)
      have hf_spec : ∀ i : Fin 3,
          antiprismTri L hL (Sum.inr b₁) i = antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) (f i) :=
        fun i ↦ Classical.choose_spec (hsub i)
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
        htri_inj (Sum.inr b₁) ((hf_spec i₁).trans ((congrArg _ h).trans (hf_spec i₂).symm))
      have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
      obtain ⟨i₀, hi₀⟩ := hf_surj 0
      obtain ⟨i₂, hi₂⟩ := hf_surj 2
      have hv0 := congrArg (fun p : AntiprismVert L ↦ p.1.1) (hf_spec i₀)
      have hv2 := congrArg (fun p : AntiprismVert L ↦ p.1.1) (hf_spec i₂)
      rw [hi₀] at hv0
      rw [hi₂] at hv2
      have hm0 : (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) 0).1.1 = ℓ₂.1 := by cases b₂ <;> rfl
      have hm2 : (antiprismTri L hL (Sum.inl (ℓ₂, j₂, b₂)) 2).1.1 = ℓ₂.1 + 1 := by cases b₂ <;> rfl
      rw [hm0] at hv0
      rw [hm2] at hv2
      have hc0 := hlayer_mem (Sum.inr b₁) i₀
      have hc2 := hlayer_mem (Sum.inr b₁) i₂
      cases b₁ <;> (dsimp only at hc0 hc2; omega)
    · -- Cap vs cap:
      obtain ⟨k₀, hk₀⟩ := hsub 0
      have hv0 := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk₀
      cases b₁ <;> cases b₂ <;>
        first | rfl | (fin_cases k₀ <;> simp [antiprismTri] at hv0 <;> omega)
  -- 4. `vert_surj`:
  have h0_lt_L : 0 < L := by omega
  have hLm1_lt_L : L - 1 < L := by omega
  have hvert_surj : ∀ v : AntiprismVert L,
      ∃ (t : AntiprismTri L) (i : Fin 3), antiprismTri L hL t i = v := by
    rintro ⟨m, j⟩
    by_cases hm : m.1 < L - 1
    · exact ⟨Sum.inl (⟨m.1, hm⟩, j, false), 0, rfl⟩
    · have hm_eq : m = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; have := m.2; omega)
      rw [hm_eq]
      fin_cases j
      · exact ⟨Sum.inr true, 0, rfl⟩
      · exact ⟨Sum.inr true, 1, rfl⟩
      · exact ⟨Sum.inr true, 2, rfl⟩
  -- 5. `exists_tri_avoid`:
  have hex_avoid : ∀ u v : AntiprismVert L, u ≠ v →
      ∃ (t : AntiprismTri L) (i : Fin 3),
        antiprismTri L hL t i = v ∧ ∀ j : Fin 3, antiprismTri L hL t j ≠ u := by
    rintro ⟨mu, ju⟩ ⟨mv, jv⟩ huv
    by_cases hmv_lt : mv.1 < L - 1
    · by_cases hmu_nx : mu.1 = mv.1 + 1
      · by_cases hmv0 : mv.1 = 0
        · -- `mv = 0, mu = 1`: bottom cap `Sum.inr false` has all vertices at layer `0 ≠ 1`!
          have hmv_eq : mv = ⟨0, h0_lt_L⟩ := Fin.ext hmv0
          rw [hmv_eq]
          fin_cases jv
          · refine ⟨Sum.inr false, 0, rfl, fun k hk ↦ ?_⟩
            have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            fin_cases k <;> simp [antiprismTri] at hv <;> omega
          · refine ⟨Sum.inr false, 1, rfl, fun k hk ↦ ?_⟩
            have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            fin_cases k <;> simp [antiprismTri] at hv <;> omega
          · refine ⟨Sum.inr false, 2, rfl, fun k hk ↦ ?_⟩
            have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            fin_cases k <;> simp [antiprismTri] at hv <;> omega
        · -- `1 ≤ mv < L - 1, mu = mv + 1`: `T_up(mv - 1, triPrev3 jv)` avoids `mv + 1`:
          refine ⟨Sum.inl (⟨mv.1 - 1, by omega⟩, triPrev3 jv, true), 2, ?_, fun k hk ↦ ?_⟩
          · apply Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega))
            simp [antiprismTri, (triNext3_props jv).1]
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            fin_cases k <;> simp [antiprismTri] at hv <;> omega
      · -- `mu.1 ≠ mv.1 + 1`: `T_dn(mv, jv)` has `i = 0` at `v` and `i = 1, 2` at `mv + 1`:
        refine ⟨Sum.inl (⟨mv.1, hmv_lt⟩, jv, false), 0, rfl, fun k hk ↦ ?_⟩
        fin_cases k
        · exact huv hk.symm
        · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
          simp [antiprismTri] at hv; omega
        · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
          simp [antiprismTri] at hv; omega
    · -- `mv.1 = L - 1`:
      have hmv_eq : mv = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; have := mv.2; omega)
      rw [hmv_eq] at huv ⊢
      by_cases hmu_top : mu.1 = L - 1
      · -- `mu` also in top layer (`ju ≠ jv`): `T_up(L - 2, triPrev3 jv)` has unique top vertex `v`!
        have hmu_eq : mu = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; exact hmu_top)
        rw [hmu_eq] at huv ⊢
        refine ⟨Sum.inl (⟨L - 2, by omega⟩, triPrev3 jv, true), 2, ?_, fun k hk ↦ ?_⟩
        · apply Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega))
          simp [antiprismTri, (triNext3_props jv).1]
        · fin_cases k
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            simp [antiprismTri] at hv; omega
          · have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
            simp [antiprismTri] at hv; omega
          · apply huv
            refine Prod.ext rfl ?_
            have hs := congrArg Prod.snd hk
            simpa [antiprismTri, (triNext3_props jv).1] using hs.symm
      · -- `mu.1 ≠ L - 1`: top cap `Sum.inr true` has all vertices at layer `L - 1`!
        fin_cases jv
        · refine ⟨Sum.inr true, 0, rfl, fun k hk ↦ ?_⟩
          have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
          fin_cases k <;> simp [antiprismTri] at hv <;> omega
        · refine ⟨Sum.inr true, 1, rfl, fun k hk ↦ ?_⟩
          have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
          fin_cases k <;> simp [antiprismTri] at hv <;> omega
        · refine ⟨Sum.inr true, 2, rfl, fun k hk ↦ ?_⟩
          have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) hk
          fin_cases k <;> simp [antiprismTri] at hv <;> omega
  -- 6. `cross_ne_zero`:
  have hcross_ne : ∀ t : AntiprismTri L,
      eucCross3
        (antiprismPos L (antiprismTri L hL t 1) - antiprismPos L (antiprismTri L hL t 0))
        (antiprismPos L (antiprismTri L hL t 2) - antiprismPos L (antiprismTri L hL t 0)) ≠ 0 := by
    rintro (⟨ℓ, j, b⟩ | b) hc0
    · have hdz_ne : antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1 ≠ 0 := by
        rw [hz_diff ℓ.1]; exact (mul_pos (by norm_num) (sq_pos_of_pos (hr_pos ℓ.1))).ne'
      cases b
      · -- `T_dn(ℓ, j)`: `v₂ - v₁` has `z = 0` and 2D norm^2 = `3 * r_{ℓ+1}^2`:
        have hc0' := congrArg (fun w : Euc 3 ↦ w 0 ^ 2 + w 1 ^ 2) hc0
        simp only [PiLp.zero_apply, zero_pow two_ne_zero, add_zero] at hc0'
        set d10 := antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 1) -
          antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 0)
        set d21 := antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 2) -
          antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 1)
        have hd20 : antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 2) -
            antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 0) = d10 + d21 := by
          dsimp [d10, d21]; abel
        have hd21_2 : d21 2 = 0 := by simp [d21, antiprismTri, antiprismPos]
        have hd10_2 : d10 2 = antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1 := by
          simp [d10, antiprismTri, antiprismPos]
        have hcross_sq : (eucCross3 d10 (d10 + d21)) 0 ^ 2 + (eucCross3 d10 (d10 + d21)) 1 ^ 2 =
            (d21 0 ^ 2 + d21 1 ^ 2) * (d10 2) ^ 2 := by
          simp only [eucCross3, PiLp.add_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, hd21_2, add_zero]
          ring
        rw [hd20, hcross_sq, hd10_2] at hc0'
        have hd21_pos : d21 0 ^ 2 + d21 1 ^ 2 = 3 * antiprismR (ℓ.1 + 1) ^ 2 := by
          have hn3 := hnorm3 (antiprismAng (ℓ.1 + 1) j)
          have hsh1 := (antiprismAng_shifts (ℓ.1 + 1) j).1
          rw [← hsh1] at hn3
          simp only [d21, antiprismTri, antiprismPos, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two] at hn3 ⊢
          linear_combination antiprismR (ℓ.1 + 1) ^ 2 * hn3
        rw [hd21_pos] at hc0'
        have hpos :
            0 < 3 * antiprismR (ℓ.1 + 1) ^ 2 * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) ^ 2 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hr_pos _))) (sq_pos_of_ne_zero hdz_ne)
        linarith
      · -- `T_up(ℓ, j)`: `v₁ - v₀` has `z = 0` and 2D norm^2 = `3 * r_ℓ^2`, `v₂ - v₀` has `z = dz`!
        have hc0' := congrArg (fun w : Euc 3 ↦ w 0 ^ 2 + w 1 ^ 2) hc0
        simp only [PiLp.zero_apply, zero_pow two_ne_zero, add_zero] at hc0'
        set d10 := antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 1) -
          antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 0)
        set d20 := antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 2) -
          antiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 0)
        have hd10_2 : d10 2 = 0 := by simp [d10, antiprismTri, antiprismPos]
        have hd20_2 : d20 2 = antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1 := by
          simp [d20, antiprismTri, antiprismPos]
        have hcross_sq : (eucCross3 d10 d20) 0 ^ 2 + (eucCross3 d10 d20) 1 ^ 2 =
            (d10 0 ^ 2 + d10 1 ^ 2) * (d20 2) ^ 2 := by
          simp only [eucCross3, Matrix.cons_val_zero, Matrix.cons_val_one,
            hd10_2, zero_mul, sub_zero, zero_sub]
          ring
        rw [hcross_sq, hd20_2] at hc0'
        have hd10_pos : d10 0 ^ 2 + d10 1 ^ 2 = 3 * antiprismR ℓ.1 ^ 2 := by
          have hn3 := hnorm3 (antiprismAng ℓ.1 j)
          have hsh1 := (antiprismAng_shifts ℓ.1 j).1
          rw [← hsh1] at hn3
          simp only [d10, antiprismTri, antiprismPos, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hn3 ⊢
          linear_combination antiprismR ℓ.1 ^ 2 * hn3
        rw [hd10_pos] at hc0'
        have hpos : 0 < 3 * antiprismR ℓ.1 ^ 2 * (antiprismZ (ℓ.1 + 1) - antiprismZ ℓ.1) ^ 2 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hr_pos _))) (sq_pos_of_ne_zero hdz_ne)
        linarith
    · -- End caps: check `z`-component of `eucCross3`:
      have hc2 := congrArg (fun w : Euc 3 ↦ w 2) hc0
      cases b
      · have hsh := antiprismAng_shifts 0 0
        have hd := hdet_cap (antiprismAng 0 0)
        have ha1 : antiprismAng 0 1 = ⟨((antiprismAng 0 0).1 + 2) % 6, by omega⟩ := hsh.1
        have ha2 : antiprismAng 0 2 = ⟨((antiprismAng 0 0).1 + 4) % 6, by omega⟩ := hsh.2.1
        rw [← ha1, ← ha2] at hd
        simp only [eucCross3, antiprismTri, antiprismPos, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two] at hd hc2
        have hfac : antiprismR 0 ^ 2 *
            ((hexVec (antiprismAng 0 1) 0 - hexVec (antiprismAng 0 0) 0) *
                (hexVec (antiprismAng 0 2) 1 - hexVec (antiprismAng 0 0) 1) -
              (hexVec (antiprismAng 0 1) 1 - hexVec (antiprismAng 0 0) 1) *
                (hexVec (antiprismAng 0 2) 0 - hexVec (antiprismAng 0 0) 0)) = 0 := by
          linear_combination hc2
        exact hd ((mul_eq_zero.mp hfac).resolve_left (sq_pos_of_pos (hr_pos 0)).ne')
      · have hsh := antiprismAng_shifts (L - 1) 0
        have hd := hdet_cap (antiprismAng (L - 1) 0)
        have ha1 : antiprismAng (L - 1) 1 =
            ⟨((antiprismAng (L - 1) 0).1 + 2) % 6, by omega⟩ := hsh.1
        have ha2 : antiprismAng (L - 1) 2 =
            ⟨((antiprismAng (L - 1) 0).1 + 4) % 6, by omega⟩ := hsh.2.1
        rw [← ha1, ← ha2] at hd
        simp only [eucCross3, antiprismTri, antiprismPos, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two] at hd hc2
        have hfac : antiprismR (L - 1) ^ 2 *
            ((hexVec (antiprismAng (L - 1) 1) 0 - hexVec (antiprismAng (L - 1) 0) 0) *
                (hexVec (antiprismAng (L - 1) 2) 1 - hexVec (antiprismAng (L - 1) 0) 1) -
              (hexVec (antiprismAng (L - 1) 1) 1 - hexVec (antiprismAng (L - 1) 0) 1) *
                (hexVec (antiprismAng (L - 1) 2) 0 - hexVec (antiprismAng (L - 1) 0) 0)) = 0 := by
          linear_combination hc2
        exact hd ((mul_eq_zero.mp hfac).resolve_left (sq_pos_of_pos (hr_pos (L - 1))).ne')
  exact ⟨hpos_inj, htri_inj, htri_set_inj, hvert_surj, hex_avoid, hcross_ne⟩

private lemma antiprism_edge_twin {L : ℕ} (hL : 3 ≤ L)
    (u v : AntiprismVert L) (huv : u ≠ v)
    (h_edge : ∃ (t₀ : AntiprismTri L) (i₀ j₀ : Fin 3),
      i₀ ≠ j₀ ∧ antiprismTri L hL t₀ i₀ = u ∧ antiprismTri L hL t₀ j₀ = v) :
    ∃ t₁ t₂ : AntiprismTri L,
      (∃ i₁ j₁ : Fin 3, antiprismTri L hL t₁ i₁ = u ∧ antiprismTri L hL t₁ j₁ = v) ∧
      (∃ i₂ j₂ : Fin 3, antiprismTri L hL t₂ i₂ = u ∧ antiprismTri L hL t₂ j₂ = v) ∧
      ∀ w : AntiprismVert L,
        (∃ a : Fin 3, antiprismTri L hL t₁ a = w) →
        (∃ b : Fin 3, antiprismTri L hL t₂ b = w) →
        w = u ∨ w = v := by
  -- Helper for symmetric swap `u ↔ v`:
  have hsymm : ∀ (a b : AntiprismVert L),
      (∃ t₁ t₂ : AntiprismTri L,
        (∃ i₁ j₁ : Fin 3, antiprismTri L hL t₁ i₁ = a ∧ antiprismTri L hL t₁ j₁ = b) ∧
        (∃ i₂ j₂ : Fin 3, antiprismTri L hL t₂ i₂ = a ∧ antiprismTri L hL t₂ j₂ = b) ∧
        ∀ w : AntiprismVert L,
          (∃ x : Fin 3, antiprismTri L hL t₁ x = w) →
          (∃ y : Fin 3, antiprismTri L hL t₂ y = w) →
          w = a ∨ w = b) →
      ∃ t₁ t₂ : AntiprismTri L,
        (∃ i₁ j₁ : Fin 3, antiprismTri L hL t₁ i₁ = b ∧ antiprismTri L hL t₁ j₁ = a) ∧
        (∃ i₂ j₂ : Fin 3, antiprismTri L hL t₂ i₂ = b ∧ antiprismTri L hL t₂ j₂ = a) ∧
        ∀ w : AntiprismVert L,
          (∃ x : Fin 3, antiprismTri L hL t₁ x = w) →
          (∃ y : Fin 3, antiprismTri L hL t₂ y = w) →
          w = b ∨ w = a := by
    rintro a b ⟨t₁, t₂, ⟨i₁, j₁, h1a, h1b⟩, ⟨i₂, j₂, h2a, h2b⟩, hsub⟩
    exact ⟨t₁, t₂, ⟨j₁, i₁, h1b, h1a⟩, ⟨j₂, i₂, h2b, h2a⟩,
      fun w hw1 hw2 ↦ (hsub w hw1 hw2).symm⟩
  -- Prove the 3 canonical edge families:
  -- (A) Intra-layer `(m, j)` and `(m, triNext3 j)`
  have h0_lt_L : 0 < L := by omega
  have hLm1_lt_L : L - 1 < L := by omega
  have h_intra : ∀ (m : Fin L) (j : Fin 3),
      ∃ t₁ t₂ : AntiprismTri L,
        (∃ i₁ j₁ : Fin 3,
          antiprismTri L hL t₁ i₁ = (m, j) ∧ antiprismTri L hL t₁ j₁ = (m, triNext3 j)) ∧
        (∃ i₂ j₂ : Fin 3,
          antiprismTri L hL t₂ i₂ = (m, j) ∧ antiprismTri L hL t₂ j₂ = (m, triNext3 j)) ∧
        ∀ w : AntiprismVert L,
          (∃ a : Fin 3, antiprismTri L hL t₁ a = w) →
          (∃ b : Fin 3, antiprismTri L hL t₂ b = w) →
          w = (m, j) ∨ w = (m, triNext3 j) := by
    intro m j
    by_cases hm0 : m.1 = 0
    · have hm_eq : m = ⟨0, h0_lt_L⟩ := Fin.ext hm0
      rw [hm_eq]
      refine ⟨Sum.inl (⟨0, by omega⟩, j, true), Sum.inr false,
        ⟨0, 1, rfl, rfl⟩,
        ⟨j, triNext3 j,
          by fin_cases j <;> rfl,
          by fin_cases j <;> rfl⟩, ?_⟩
      intro w ⟨a, ha⟩ ⟨c, hc⟩
      fin_cases a
      · exact Or.inl ha.symm
      · exact Or.inr ha.symm
      · exfalso
        have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) (ha.trans hc.symm)
        fin_cases c <;> simp [antiprismTri] at hv
    · by_cases hm_lt : m.1 < L - 1
      · refine ⟨Sum.inl (⟨m.1, hm_lt⟩, j, true), Sum.inl (⟨m.1 - 1, by omega⟩, j, false),
          ⟨0, 1, rfl, rfl⟩,
          ⟨1, 2,
            Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl,
            Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl⟩, ?_⟩
        intro w ⟨a, ha⟩ ⟨c, hc⟩
        fin_cases a
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
        · exfalso
          have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) (ha.trans hc.symm)
          fin_cases c <;> simp [antiprismTri] at hv <;> omega
      · have hm_eq : m = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; have := m.2; omega)
        rw [hm_eq]
        refine ⟨Sum.inl (⟨L - 2, by omega⟩, j, false), Sum.inr true,
          ⟨1, 2,
            Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl,
            Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl⟩,
          ⟨j, triNext3 j,
            by fin_cases j <;> rfl,
            by fin_cases j <;> rfl⟩, ?_⟩
        intro w ⟨a, ha⟩ ⟨c, hc⟩
        fin_cases a
        · exfalso
          have hv := congrArg (fun p : AntiprismVert L ↦ p.1.1) (ha.trans hc.symm)
          fin_cases c <;> simp [antiprismTri] at hv <;> omega
        · exact Or.inl (ha.symm.trans
            (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl))
        · exact Or.inr (ha.symm.trans
            (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl))
  -- (B) Inter-layer diagonal `(ℓ, j)` and `(ℓ + 1, triNext3 j)`:
  have h_diag : ∀ (ℓ : Fin (L - 1)) (j : Fin 3),
      ∃ t₁ t₂ : AntiprismTri L,
        (∃ i₁ j₁ : Fin 3,
          antiprismTri L hL t₁ i₁ = (⟨ℓ.1, by omega⟩, j) ∧
            antiprismTri L hL t₁ j₁ = (⟨ℓ.1 + 1, by omega⟩, triNext3 j)) ∧
        (∃ i₂ j₂ : Fin 3,
          antiprismTri L hL t₂ i₂ = (⟨ℓ.1, by omega⟩, j) ∧
            antiprismTri L hL t₂ j₂ = (⟨ℓ.1 + 1, by omega⟩, triNext3 j)) ∧
        ∀ w : AntiprismVert L,
          (∃ a : Fin 3, antiprismTri L hL t₁ a = w) →
          (∃ b : Fin 3, antiprismTri L hL t₂ b = w) →
          w = (⟨ℓ.1, by omega⟩, j) ∨ w = (⟨ℓ.1 + 1, by omega⟩, triNext3 j) := by
    intro ℓ j
    refine ⟨Sum.inl (ℓ, j, true), Sum.inl (ℓ, j, false),
      ⟨0, 2, rfl, rfl⟩, ⟨0, 2, rfl, rfl⟩, ?_⟩
    intro w ⟨a, ha⟩ ⟨c, hc⟩
    have hne_j : triNext3 j ≠ j := (triNext3_props j).2.2.2.1.symm
    fin_cases a
    · exact Or.inl ha.symm
    · exfalso
      have heq := ha.trans hc.symm
      fin_cases c <;> simp [antiprismTri, hne_j] at heq
    · exact Or.inr ha.symm
  -- (C) Inter-layer vertical `(ℓ, k)` and `(ℓ + 1, k)`:
  have h_vert : ∀ (ℓ : Fin (L - 1)) (k : Fin 3),
      ∃ t₁ t₂ : AntiprismTri L,
        (∃ i₁ j₁ : Fin 3,
          antiprismTri L hL t₁ i₁ = (⟨ℓ.1, by omega⟩, k) ∧
            antiprismTri L hL t₁ j₁ = (⟨ℓ.1 + 1, by omega⟩, k)) ∧
        (∃ i₂ j₂ : Fin 3,
          antiprismTri L hL t₂ i₂ = (⟨ℓ.1, by omega⟩, k) ∧
            antiprismTri L hL t₂ j₂ = (⟨ℓ.1 + 1, by omega⟩, k)) ∧
        ∀ w : AntiprismVert L,
          (∃ a : Fin 3, antiprismTri L hL t₁ a = w) →
          (∃ b : Fin 3, antiprismTri L hL t₂ b = w) →
          w = (⟨ℓ.1, by omega⟩, k) ∨ w = (⟨ℓ.1 + 1, by omega⟩, k) := by
    intro ℓ k
    refine ⟨Sum.inl (ℓ, k, false), Sum.inl (ℓ, triPrev3 k, true),
      ⟨0, 1, rfl, rfl⟩,
      ⟨1, 2,
        by simp [antiprismTri, (triNext3_props k).1],
        by simp [antiprismTri, (triNext3_props k).1]⟩, ?_⟩
    intro w ⟨a, ha⟩ ⟨c, hc⟩
    have hne_kn : triNext3 k ≠ k := (triNext3_props k).2.2.2.1.symm
    fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
    · exfalso
      have heq := ha.trans hc.symm
      fin_cases c <;> simp [antiprismTri, (triNext3_props k).1, hne_kn] at heq
  -- Dispatch every pair `(i₀, j₀)` on `t₀`:
  obtain ⟨t₀, i₀, j₀, hij₀, rfl, rfl⟩ := h_edge
  rcases t₀ with ⟨ℓ, j, b⟩ | b
  · cases b <;> fin_cases i₀ <;> fin_cases j₀
    -- `b = false` (`(ℓ, j), (ℓ+1, j), (ℓ+1, triNext3 j)`):
    · exact (hij₀ rfl).elim
    · exact h_vert ℓ j
    · exact h_diag ℓ j
    · exact hsymm _ _ (h_vert ℓ j)
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨ℓ.1 + 1, by omega⟩ j
    · exact hsymm _ _ (h_diag ℓ j)
    · exact hsymm _ _ (h_intra ⟨ℓ.1 + 1, by omega⟩ j)
    · exact (hij₀ rfl).elim
    -- `b = true` (`(ℓ, j), (ℓ, triNext3 j), (ℓ+1, triNext3 j)`):
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨ℓ.1, by omega⟩ j
    · exact h_diag ℓ j
    · exact hsymm _ _ (h_intra ⟨ℓ.1, by omega⟩ j)
    · exact (hij₀ rfl).elim
    · exact h_vert ℓ (triNext3 j)
    · exact hsymm _ _ (h_diag ℓ j)
    · exact hsymm _ _ (h_vert ℓ (triNext3 j))
    · exact (hij₀ rfl).elim
  · -- End caps `Sum.inr b`: every distinct pair `(i₀, j₀)` in `Fin 3` is `(k, triNext3 k)` or swap!
    cases b <;> fin_cases i₀ <;> fin_cases j₀
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨0, by omega⟩ 0
    · exact hsymm _ _ (h_intra ⟨0, by omega⟩ 2)
    · exact hsymm _ _ (h_intra ⟨0, by omega⟩ 0)
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨0, by omega⟩ 1
    · exact h_intra ⟨0, by omega⟩ 2
    · exact hsymm _ _ (h_intra ⟨0, by omega⟩ 1)
    · exact (hij₀ rfl).elim
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨L - 1, by omega⟩ 0
    · exact hsymm _ _ (h_intra ⟨L - 1, by omega⟩ 2)
    · exact hsymm _ _ (h_intra ⟨L - 1, by omega⟩ 0)
    · exact (hij₀ rfl).elim
    · exact h_intra ⟨L - 1, by omega⟩ 1
    · exact h_intra ⟨L - 1, by omega⟩ 2
    · exact hsymm _ _ (h_intra ⟨L - 1, by omega⟩ 1)
    · exact (hij₀ rfl).elim

def antiprismSupportData (L : ℕ) (hL : 3 ≤ L) :
    SupportTriData3 (AntiprismVert L) (AntiprismTri L) where
  vert_nonempty := ⟨(⟨0, by omega⟩, 0)⟩
  tri_nonempty := ⟨Sum.inr false⟩
  pos := antiprismPos L
  pos_inj := by exact (antiprism_combinatorial_fields hL).1
  tri := antiprismTri L hL
  tri_inj := by exact (antiprism_combinatorial_fields hL).2.1
  tri_set_inj := by
    exact fun h ↦ (antiprism_combinatorial_fields hL).2.2.1 _ _
      (fun i ↦ let ⟨j, hj⟩ := h i; ⟨j, hj.symm⟩)
  vert_surj := by exact (antiprism_combinatorial_fields hL).2.2.2.1
  exists_tri_avoid := by
    exact fun huv ↦ (antiprism_combinatorial_fields hL).2.2.2.2.1 _ _ huv
  normal := antiprismNormal L
  zero_mem_conv := by exact antiprism_zero_mem_conv hL
  inner_on_tri := by exact (antiprism_inner_tri_and_off hL).1
  inner_lt_off_tri := by exact (antiprism_inner_tri_and_off hL).2
  cross_ne_zero := by exact (antiprism_combinatorial_fields hL).2.2.2.2.2
  halfspace_subset_conv := by exact antiprism_halfspace_subset_conv hL
  edge_twin := by exact fun huv hedge ↦ antiprism_edge_twin hL _ _ huv hedge

/-- **Stacked Triangular Antiprism $A_L$ (`stackedAntiprism`, $L \ge 3$, `L1209–1213`)**:
a bounded-degree simplicial $3$-polytope stacking $L - 1$ triangular antiprisms across $L$ layers
$V_0, \dots, V_{L-1}$ (`|V| = 3L`, `|E| = 9L - 6`, `|F| = 6L - 4`, `δ_max = 6`, `Δ = L - 1`). -/
def stackedAntiprism (L : ℕ) (hL : 3 ≤ L) : ConvexPolytope 3 :=
  (antiprismSupportData L hL).toPolytope

/-- Vertex equivalence `(Fin L × Fin 3) ≃ (stackedAntiprism L hL).Vertex`. -/
def stackedAntiprismVertEquiv (L : ℕ) (hL : 3 ≤ L) :
    AntiprismVert L ≃ (stackedAntiprism L hL).Vertex :=
  Classical.choose (antiprismSupportData L hL).facets_and_skeleton.2.2.2.2

private lemma stackedAntiprism_adj_and_degrees (L : ℕ) (hL : 3 ≤ L) :
    let P := stackedAntiprism L hL
    let eV := stackedAntiprismVertEquiv L hL
    (∀ u v : AntiprismVert L, P.oneSkeleton.Adj (eV u) (eV v) ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (v.1.1 = u.1.1 + 1 ∧ (v.2 = u.2 ∨ v.2 = triNext3 u.2)) ∨
      (u.1.1 = v.1.1 + 1 ∧ (u.2 = v.2 ∨ u.2 = triNext3 v.2))) ∧
    (∀ m : Fin L, ∀ j : Fin 3,
      P.oneSkeleton.degree (eV (m, j)) =
        if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6) := by
  intro P eV
  obtain ⟨_, _, _, _, hex⟩ := (antiprismSupportData L hL).facets_and_skeleton
  obtain ⟨_, _, _, hadj_raw⟩ := Classical.choose_spec hex
  have heV_def : Classical.choose hex = eV := rfl
  rw [heV_def] at hadj_raw
  have h0_lt_L : 0 < L := by omega
  have h1_lt_L : 1 < L := by omega
  have hLm1_lt_L : L - 1 < L := by omega
  have hLm2_lt_L : L - 2 < L := by omega
  have hadj_clean : ∀ u v : AntiprismVert L, P.oneSkeleton.Adj (eV u) (eV v) ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (v.1.1 = u.1.1 + 1 ∧ (v.2 = u.2 ∨ v.2 = triNext3 u.2)) ∨
      (u.1.1 = v.1.1 + 1 ∧ (u.2 = v.2 ∨ u.2 = triNext3 v.2)) := by
    intro u v
    refine (hadj_raw u v).trans ⟨?_, ?_⟩
    · rintro ⟨(⟨ℓ, j, b⟩ | b), i, k, hik, rfl, rfl⟩
      · have hne_j := (triNext3_props j).2.2.2.1
        cases b <;> rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases k with rfl | rfl | rfl
        · exact (hik rfl).elim
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
        · exact (hik rfl).elim
        · exact Or.inl ⟨rfl, hne_j⟩
        · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
        · exact Or.inl ⟨rfl, hne_j.symm⟩
        · exact (hik rfl).elim
        · exact (hik rfl).elim
        · exact Or.inl ⟨rfl, hne_j⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact Or.inl ⟨rfl, hne_j.symm⟩
        · exact (hik rfl).elim
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
        · exact (hik rfl).elim
      · cases b <;> fin_cases i <;> fin_cases k <;>
          first | exact (hik rfl).elim | (left; simp [antiprismSupportData, antiprismTri])
    · rintro (⟨hm_eq, hj_ne⟩ | ⟨hm_up, hj_or⟩ | ⟨hm_dn, hj_or⟩)
      · rcases u with ⟨m, j₁⟩; rcases v with ⟨m', j₂⟩
        dsimp at hm_eq hj_ne; subst hm_eq
        by_cases hm_lt : m.1 < L - 1
        · have hjk : j₂ = triNext3 j₁ ∨ j₁ = triNext3 j₂ := by
            fin_cases j₁ <;> fin_cases j₂ <;>
              first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
          rcases hjk with rfl | rfl
          · exact ⟨Sum.inl (⟨m.1, hm_lt⟩, j₁, true), 0, 1, by decide, rfl, rfl⟩
          · exact ⟨Sum.inl (⟨m.1, hm_lt⟩, j₂, true), 1, 0, by decide, rfl, rfl⟩
        · have hm_top : m = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; have := m.2; omega)
          rw [hm_top]
          exact ⟨Sum.inr true, j₁, j₂, hj_ne,
            by fin_cases j₁ <;> rfl,
            by fin_cases j₂ <;> rfl⟩
      · rcases u with ⟨m₁, j₁⟩; rcases v with ⟨m₂, j₂⟩
        dsimp at hm_up hj_or
        have hm1_lt : m₁.1 < L - 1 := by have := m₂.2; omega
        have hm1_succ_lt : m₁.1 + 1 < L := by omega
        have hm2_eq : m₂ = ⟨m₁.1 + 1, hm1_succ_lt⟩ := Fin.ext hm_up
        rw [hm2_eq]
        rcases hj_or with hj2 | hj2 <;> rw [hj2]
        · exact ⟨Sum.inl (⟨m₁.1, hm1_lt⟩, j₁, false), 0, 1, by decide, rfl, rfl⟩
        · exact ⟨Sum.inl (⟨m₁.1, hm1_lt⟩, j₁, false), 0, 2, by decide, rfl, rfl⟩
      · rcases u with ⟨m₁, j₁⟩; rcases v with ⟨m₂, j₂⟩
        dsimp at hm_dn hj_or
        have hm2_lt : m₂.1 < L - 1 := by have := m₁.2; omega
        have hm2_succ_lt : m₂.1 + 1 < L := by omega
        have hm1_eq : m₁ = ⟨m₂.1 + 1, hm2_succ_lt⟩ := Fin.ext hm_dn
        rw [hm1_eq]
        rcases hj_or with hj1 | hj1 <;> rw [hj1]
        · exact ⟨Sum.inl (⟨m₂.1, hm2_lt⟩, j₂, false), 1, 0, by decide, rfl, rfl⟩
        · exact ⟨Sum.inl (⟨m₂.1, hm2_lt⟩, j₂, false), 2, 0, by decide, rfl, rfl⟩
  -- Compute vertex degrees from explicit neighborFinsets:
  have hdeg_all : ∀ m : Fin L, ∀ j : Fin 3,
      P.oneSkeleton.degree (eV (m, j)) = if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6 := by
    intro m j
    have hprops := triNext3_props j
    rw [← P.oneSkeleton.card_neighborFinset_eq_degree]
    by_cases hm0 : m.1 = 0
    · have hm_eq : m = ⟨0, h0_lt_L⟩ := Fin.ext hm0
      rw [hm_eq]
      simp only [true_or, ↓reduceIte]
      let S4 : Finset (AntiprismVert L) :=
        {(⟨0, h0_lt_L⟩, triNext3 j), (⟨0, h0_lt_L⟩, triPrev3 j),
         (⟨1, h1_lt_L⟩, j), (⟨1, h1_lt_L⟩, triNext3 j)}
      have hnb_eq : P.oneSkeleton.neighborFinset (eV (⟨0, h0_lt_L⟩, j)) = S4.image eV := by
        ext w
        rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
        simp only [S4, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨hm_s, hj_s⟩ | ⟨hm_u, hj_u⟩ | ⟨hm_d, _⟩)
          · have hm_w : (eV.symm w).1 = ⟨0, h0_lt_L⟩ := hm_s.symm
            have hj_or : (eV.symm w).2 = triNext3 j ∨ (eV.symm w).2 = triPrev3 j := by
              have hne := hj_s.symm
              generalize (eV.symm w).2 = k at hne ⊢
              fin_cases j <;> fin_cases k <;>
                first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
            rcases hj_or with hk | hk
            · exact ⟨(⟨0, h0_lt_L⟩, triNext3 j), Or.inl rfl,
                congrArg eV (Prod.ext hm_w hk).symm⟩
            · exact ⟨(⟨0, h0_lt_L⟩, triPrev3 j), Or.inr (Or.inl rfl),
                congrArg eV (Prod.ext hm_w hk).symm⟩
          · have hm_w : (eV.symm w).1 = ⟨1, h1_lt_L⟩ := Fin.ext hm_u
            rcases hj_u with hk | hk
            · exact ⟨(⟨1, h1_lt_L⟩, j), Or.inr (Or.inr (Or.inl rfl)),
                congrArg eV (Prod.ext hm_w hk).symm⟩
            · exact ⟨(⟨1, h1_lt_L⟩, triNext3 j), Or.inr (Or.inr (Or.inr rfl)),
                congrArg eV (Prod.ext hm_w hk).symm⟩
          · omega
        · rintro ⟨v', hv', h_ev⟩
          have hvw : eV.symm w = v' := (eV.injective h_ev).symm
          rw [hvw]
          rcases hv' with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, hprops.2.2.2.1⟩
          · exact Or.inl ⟨rfl, hprops.2.2.2.2.1⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      rw [hnb_eq, Finset.card_image_of_injective _ eV.injective]
      dsimp [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hprops.2.2.2.1]
      · simp
      · simp [hprops.2.2.2.2.2]
    · by_cases hm_top : m.1 = L - 1
      · have hm_eq : m = ⟨L - 1, hLm1_lt_L⟩ := Fin.ext (by dsimp; exact hm_top)
        rw [hm_eq]
        simp only [or_true, ↓reduceIte]
        let S4 : Finset (AntiprismVert L) :=
          {(⟨L - 1, hLm1_lt_L⟩, triNext3 j), (⟨L - 1, hLm1_lt_L⟩, triPrev3 j),
           (⟨L - 2, hLm2_lt_L⟩, j), (⟨L - 2, hLm2_lt_L⟩, triPrev3 j)}
        have hnb_eq : P.oneSkeleton.neighborFinset (eV (⟨L - 1, hLm1_lt_L⟩, j)) = S4.image eV := by
          ext w
          rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
          simp only [S4, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hm_s, hj_s⟩ | ⟨hm_u, _⟩ | ⟨hm_d, hj_d⟩)
            · have hm_w : (eV.symm w).1 = ⟨L - 1, hLm1_lt_L⟩ := hm_s.symm
              have hj_or : (eV.symm w).2 = triNext3 j ∨ (eV.symm w).2 = triPrev3 j := by
                have hne := hj_s.symm
                generalize (eV.symm w).2 = k at hne ⊢
                fin_cases j <;> fin_cases k <;>
                  first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
              rcases hj_or with hk | hk
              · exact ⟨(⟨L - 1, hLm1_lt_L⟩, triNext3 j), Or.inl rfl,
                  congrArg eV (Prod.ext hm_w hk).symm⟩
              · exact ⟨(⟨L - 1, hLm1_lt_L⟩, triPrev3 j), Or.inr (Or.inl rfl),
                  congrArg eV (Prod.ext hm_w hk).symm⟩
            · have := (eV.symm w).1.2; omega
            · have hm_w : (eV.symm w).1 = ⟨L - 2, hLm2_lt_L⟩ := Fin.ext (by dsimp at hm_d ⊢; omega)
              rcases hj_d with hk | hk
              · exact ⟨(⟨L - 2, hLm2_lt_L⟩, j), Or.inr (Or.inr (Or.inl rfl)),
                  congrArg eV (Prod.ext hm_w hk.symm).symm⟩
              · have hk' : (eV.symm w).2 = triPrev3 j := by
                  rw [hk, (triNext3_props (eV.symm w).2).2.1]
                exact ⟨(⟨L - 2, hLm2_lt_L⟩, triPrev3 j), Or.inr (Or.inr (Or.inr rfl)),
                  congrArg eV (Prod.ext hm_w hk').symm⟩
          · rintro ⟨v', hv', h_ev⟩
            have hvw : eV.symm w = v' := (eV.injective h_ev).symm
            rw [hvw]
            rcases hv' with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨rfl, hprops.2.2.2.1⟩
            · exact Or.inl ⟨rfl, hprops.2.2.2.2.1⟩
            · exact Or.inr (Or.inr ⟨by dsimp; omega, Or.inl rfl⟩)
            · exact Or.inr (Or.inr ⟨by dsimp; omega, Or.inr hprops.1.symm⟩)
        rw [hnb_eq, Finset.card_image_of_injective _ eV.injective]
        dsimp [S4]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hprops.2.2.2.2.1]
        · simp [Fin.ext_iff]; omega
        · simp [hprops.2.2.2.2.2, Fin.ext_iff]; omega
      · simp only [hm0, hm_top, or_self, ↓reduceIte]
        have hm_lt : m.1 < L - 1 := by have := m.2; omega
        have hm_add_lt : m.1 + 1 < L := by omega
        have hm_sub_lt : m.1 - 1 < L := by omega
        let S6 : Finset (AntiprismVert L) :=
          {(m, triNext3 j), (m, triPrev3 j),
           (⟨m.1 + 1, hm_add_lt⟩, j), (⟨m.1 + 1, hm_add_lt⟩, triNext3 j),
           (⟨m.1 - 1, hm_sub_lt⟩, j), (⟨m.1 - 1, hm_sub_lt⟩, triPrev3 j)}
        have hnb_eq : P.oneSkeleton.neighborFinset (eV (m, j)) = S6.image eV := by
          ext w
          rw [P.oneSkeleton.mem_neighborFinset, ← eV.apply_symm_apply w, hadj_clean]
          simp only [S6, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hm_s, hj_s⟩ | ⟨hm_u, hj_u⟩ | ⟨hm_d, hj_d⟩)
            · have hm_w : (eV.symm w).1 = m := hm_s.symm
              have hj_or : (eV.symm w).2 = triNext3 j ∨ (eV.symm w).2 = triPrev3 j := by
                have hne := hj_s.symm
                generalize (eV.symm w).2 = k at hne ⊢
                fin_cases j <;> fin_cases k <;>
                  first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
              rcases hj_or with hk | hk
              · exact ⟨(m, triNext3 j), Or.inl rfl, congrArg eV (Prod.ext hm_w hk).symm⟩
              · exact ⟨(m, triPrev3 j), Or.inr (Or.inl rfl), congrArg eV (Prod.ext hm_w hk).symm⟩
            · have hm_w : (eV.symm w).1 = ⟨m.1 + 1, hm_add_lt⟩ := Fin.ext hm_u
              rcases hj_u with hk | hk
              · exact ⟨(⟨m.1 + 1, hm_add_lt⟩, j), Or.inr (Or.inr (Or.inl rfl)),
                  congrArg eV (Prod.ext hm_w hk).symm⟩
              · exact ⟨(⟨m.1 + 1, hm_add_lt⟩, triNext3 j), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                  congrArg eV (Prod.ext hm_w hk).symm⟩
            · have hm_w : (eV.symm w).1 = ⟨m.1 - 1, hm_sub_lt⟩ :=
                Fin.ext (by dsimp at hm_d ⊢; omega)
              rcases hj_d with hk | hk
              · exact ⟨(⟨m.1 - 1, hm_sub_lt⟩, j),
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                  congrArg eV (Prod.ext hm_w hk.symm).symm⟩
              · have hk' : (eV.symm w).2 = triPrev3 j := by
                  rw [hk, (triNext3_props (eV.symm w).2).2.1]
                exact ⟨(⟨m.1 - 1, hm_sub_lt⟩, triPrev3 j),
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
                  congrArg eV (Prod.ext hm_w hk').symm⟩
          · rintro ⟨v', hv', h_ev⟩
            have hvw : eV.symm w = v' := (eV.injective h_ev).symm
            rw [hvw]
            rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl ⟨rfl, hprops.2.2.2.1⟩
            · exact Or.inl ⟨rfl, hprops.2.2.2.2.1⟩
            · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
            · exact Or.inr (Or.inr ⟨by dsimp; omega, Or.inl rfl⟩)
            · exact Or.inr (Or.inr ⟨by dsimp; omega, Or.inr hprops.1.symm⟩)
        rw [hnb_eq, Finset.card_image_of_injective _ eV.injective]
        dsimp [S6]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hprops.2.2.2.2.1]
        · simp [Fin.ext_iff]; omega
        · simp [hprops.2.2.2.1, Fin.ext_iff]; omega
        · simp [Fin.ext_iff]; omega
        · simp [hprops.2.2.2.2.2, Fin.ext_iff]; omega
  exact ⟨hadj_clean, hdeg_all⟩

/-- Exact combinatorial and metric invariants of `stackedAntiprism L hL` (`L1210–1213`):
$|V| = 3L$, $|E| = 9L - 6$, $|F| = 6L - 4$, $\delta_{\max} = 6$, and $\Delta(A_L) = L - 1$. -/
theorem stackedAntiprism_combinatorics (L : ℕ) (hL : 3 ≤ L) :
    let P := stackedAntiprism L hL
    let eV := stackedAntiprismVertEquiv L hL
    (0 : Euc 3) ∈ interior P.carrier ∧
    IsSimplicialPolytope P ∧
    Fintype.card P.Vertex = 3 * L ∧
    P.oneSkeleton.edgeFinset.card = 9 * L - 6 ∧
    Fintype.card P.Facet = 6 * L - 4 ∧
    (∀ m : Fin L, ∀ j : Fin 3,
      P.oneSkeleton.degree (eV (m, j)) = if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6) ∧
    P.oneSkeleton.maxDegree = 6 ∧
    P.combDiam = L - 1 := by
  intro P eV
  dsimp only [P] at *
  have heV_def : stackedAntiprismVertEquiv L hL = eV := rfl
  obtain ⟨h0_int, hcard_V_raw, hcard_F_raw, hSimp, _⟩ :=
    (antiprismSupportData L hL).facets_and_skeleton
  obtain ⟨hadj_clean, hdeg_all⟩ := stackedAntiprism_adj_and_degrees L hL
  rw [heV_def] at hadj_clean hdeg_all
  have hcard_V : Fintype.card (stackedAntiprism L hL).Vertex = 3 * L := by
    change Fintype.card (antiprismSupportData L hL).toPolytope.Vertex = 3 * L
    rw [hcard_V_raw, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcard_F : Fintype.card (stackedAntiprism L hL).Facet = 6 * L - 4 := by
    refine hcard_F_raw.trans ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega
  have hcard_E : (stackedAntiprism L hL).oneSkeleton.edgeFinset.card = 9 * L - 6 := by
    have h2E := (stackedAntiprism L hL).oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [← eV.sum_comp (fun v ↦ (stackedAntiprism L hL).oneSkeleton.degree v),
      Fintype.sum_prod_type] at h2E
    simp_rw [hdeg_all] at h2E
    have hlayer_sum : ∀ m : Fin L,
        (∑ _j : Fin 3, if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6) =
          if m.1 = 0 ∨ m.1 = L - 1 then 12 else 18 := fun m ↦ by
      rw [Fin.sum_univ_three]; split_ifs <;> rfl
    simp_rw [hlayer_sum] at h2E
    let m0 : Fin L := ⟨0, by omega⟩
    let mL : Fin L := ⟨L - 1, by omega⟩
    have hm0L : m0 ≠ mL := fun h ↦ by have hv := congrArg Fin.val h; dsimp [m0, mL] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm0L.symm, Finset.mem_univ mL⟩)] at h2E
    have her_const : ∀ m ∈ (Finset.univ.erase m0).erase mL,
        (if m.1 = 0 ∨ m.1 = L - 1 then 12 else 18) = 18 := by
      intro m hm
      have hneL : m ≠ mL := (Finset.mem_erase.mp hm).1
      have hne0 : m ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have h1 : m.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have h2 : m.1 ≠ L - 1 := fun h ↦ hneL (Fin.ext h)
      simp [h1, h2]
    rw [Finset.sum_congr rfl her_const, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm0L.symm, Finset.mem_univ mL⟩),
      Finset.card_erase_of_mem (Finset.mem_univ m0), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2E
    simp only [m0, mL, true_or, or_true, ↓reduceIte] at h2E
    omega
  have : Nonempty P.Vertex := ⟨eV (⟨0, by omega⟩, 0)⟩
  have hmaxDeg : P.oneSkeleton.maxDegree = 6 := by
    apply le_antisymm
    · obtain ⟨u, hu⟩ := P.oneSkeleton.exists_maximal_degree_vertex
      rw [hu, ← eV.apply_symm_apply u, hdeg_all]
      split_ifs <;> omega
    · have hle := P.oneSkeleton.degree_le_maxDegree (eV (⟨1, by omega⟩, 0))
      rw [hdeg_all] at hle
      dsimp only at hle
      have h6 : (if (1 : ℕ) = 0 ∨ 1 = L - 1 then 4 else 6) = 6 := ite_eq_right (by omega)
      rwa [h6] at hle
  -- Compute `P.combDiam = L - 1`:
  have hconn := P.oneSkeleton_connected
  have hwalk_layer : ∀ {x y : P.Vertex} (w : P.oneSkeleton.Walk x y),
      (eV.symm y).1.1 ≤ (eV.symm x).1.1 + w.length := by
    intro x y w
    induction w with
    | nil => omega
    | @cons a b c hadj q ih =>
      have hadj' : P.oneSkeleton.Adj (eV (eV.symm a)) (eV (eV.symm b)) := by
        simpa [eV.apply_symm_apply] using hadj
      rw [hadj_clean] at hadj'
      have hstep : (eV.symm b).1.1 ≤ (eV.symm a).1.1 + 1 := by
        rcases hadj' with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [congrArg Fin.val hm]; omega
        · omega
        · omega
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hdiam_ge : L - 1 ≤ P.combDiam := by
    let u0 := eV (⟨0, by omega⟩, 0)
    let uL := eV (⟨L - 1, by omega⟩, 0)
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u0 uL
    have hlen := hwalk_layer w
    simp only [u0, uL, eV.symm_apply_apply] at hlen
    have hdist_ge : L - 1 ≤ P.oneSkeleton.dist u0 uL := by omega
    exact hdist_ge.trans
      (SimpleGraph.dist_le_diam (P.oneSkeleton.connected_iff_ediam_ne_top.mp hconn))
  have hcol_dist : ∀ (d m : ℕ) (hm : m + d < L) (k : Fin 3),
      P.oneSkeleton.dist (eV (⟨m, by omega⟩, k)) (eV (⟨m + d, hm⟩, k)) ≤ d := by
    intro d
    induction d with
    | zero => intro m hm k; simp
    | succ d ih =>
      intro m hm k
      have hadj_step : P.oneSkeleton.Adj (eV (⟨m + d, by omega⟩, k))
          (eV (⟨m + (d + 1), hm⟩, k)) := by
        rw [hadj_clean]
        exact Or.inr (Or.inl ⟨by dsimp; omega, Or.inl rfl⟩)
      calc P.oneSkeleton.dist (eV (⟨m, by omega⟩, k)) (eV (⟨m + (d + 1), hm⟩, k))
          ≤ P.oneSkeleton.dist (eV (⟨m, by omega⟩, k)) (eV (⟨m + d, by omega⟩, k)) +
              P.oneSkeleton.dist (eV (⟨m + d, by omega⟩, k)) (eV (⟨m + (d + 1), hm⟩, k)) :=
            hconn.dist_triangle
        _ ≤ d + 1 :=
            Nat.add_le_add (ih m (by omega) k)
              (P.oneSkeleton.dist_eq_one_iff_adj.mpr hadj_step).le
  have hstep2_all : ∀ (m : ℕ) (hm : m + 2 < L) (j₁ j₂ : Fin 3),
      P.oneSkeleton.dist (eV (⟨m, by omega⟩, j₁)) (eV (⟨m + 2, hm⟩, j₂)) ≤ 2 := by
    intro m hm j₁ j₂
    have hj_cases : j₂ = j₁ ∨ j₂ = triNext3 j₁ ∨ j₂ = triNext3 (triNext3 j₁) := by
      fin_cases j₁ <;> fin_cases j₂ <;> decide
    rcases hj_cases with hj2 | hj2 | hj2 <;> rw [hj2]
    · simpa using hcol_dist 2 m hm j₁
    · have h1 : P.oneSkeleton.Adj (eV (⟨m, by omega⟩, j₁)) (eV (⟨m + 1, by omega⟩, j₁)) :=
        (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
      have h2 : P.oneSkeleton.Adj (eV (⟨m + 1, by omega⟩, j₁))
          (eV (⟨m + 2, hm⟩, triNext3 j₁)) :=
        (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      exact hconn.dist_triangle.trans
        (Nat.add_le_add (P.oneSkeleton.dist_eq_one_iff_adj.mpr h1).le
          (P.oneSkeleton.dist_eq_one_iff_adj.mpr h2).le)
    · have h1 : P.oneSkeleton.Adj (eV (⟨m, by omega⟩, j₁))
          (eV (⟨m + 1, by omega⟩, triNext3 j₁)) :=
        (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      have h2 : P.oneSkeleton.Adj (eV (⟨m + 1, by omega⟩, triNext3 j₁))
          (eV (⟨m + 2, hm⟩, triNext3 (triNext3 j₁))) :=
        (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      exact hconn.dist_triangle.trans
        (Nat.add_le_add (P.oneSkeleton.dist_eq_one_iff_adj.mpr h1).le
          (P.oneSkeleton.dist_eq_one_iff_adj.mpr h2).le)
  have hdist_ordered : ∀ (u v : AntiprismVert L), u.1.1 ≤ v.1.1 →
      P.oneSkeleton.dist (eV u) (eV v) ≤ L - 1 := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hle
    dsimp at hle
    by_cases hm_eq : m₁.1 = m₂.1
    · have hm : m₁ = m₂ := Fin.ext hm_eq
      subst hm
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hadj : P.oneSkeleton.Adj (eV (m₁, j₁)) (eV (m₁, j₂)) :=
          (hadj_clean _ _).mpr (Or.inl ⟨rfl, hj⟩)
        rw [P.oneSkeleton.dist_eq_one_iff_adj.mpr hadj]; omega
    · by_cases hm1 : m₂.1 = m₁.1 + 1
      · have hm1_lt : m₁.1 + 1 < L := by have := m₂.2; omega
        have hm2_eq : m₂ = ⟨m₁.1 + 1, hm1_lt⟩ := Fin.ext hm1
        rw [hm2_eq]
        by_cases hj_ad : j₂ = j₁ ∨ j₂ = triNext3 j₁
        · have hadj : P.oneSkeleton.Adj (eV (m₁, j₁)) (eV (⟨m₁.1 + 1, hm1_lt⟩, j₂)) :=
            (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, hj_ad⟩))
          rw [P.oneSkeleton.dist_eq_one_iff_adj.mpr hadj]; omega
        · have hj_nn : j₂ = triNext3 (triNext3 j₁) := by
            fin_cases j₁ <;> fin_cases j₂ <;>
              first | exact (hj_ad (Or.inl rfl)).elim | exact (hj_ad (Or.inr rfl)).elim | rfl
          rw [hj_nn]
          have h1 : P.oneSkeleton.Adj (eV (m₁, j₁)) (eV (m₁, triNext3 j₁)) :=
            (hadj_clean _ _).mpr (Or.inl ⟨rfl, (triNext3_props j₁).2.2.2.1⟩)
          have h2 : P.oneSkeleton.Adj (eV (m₁, triNext3 j₁))
              (eV (⟨m₁.1 + 1, hm1_lt⟩, triNext3 (triNext3 j₁))) :=
            (hadj_clean _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
          have hd2 := hconn.dist_triangle.trans
            (Nat.add_le_add (P.oneSkeleton.dist_eq_one_iff_adj.mpr h1).le
              (P.oneSkeleton.dist_eq_one_iff_adj.mpr h2).le)
          omega
      · have hm2_ge : m₁.1 + 2 ≤ m₂.1 := by omega
        set d_rem := m₂.1 - (m₁.1 + 2)
        have hm2_sum : (m₁.1 + 2) + d_rem = m₂.1 := by omega
        have hm_fin : (⟨(m₁.1 + 2) + d_rem, hm2_sum ▸ m₂.2⟩ : Fin L) = m₂ := Fin.ext hm2_sum
        have hd_a := hstep2_all m₁.1 (by omega) j₁ j₂
        rw [Fin.eta] at hd_a
        have hd_b := hcol_dist d_rem (m₁.1 + 2) (hm2_sum ▸ m₂.2) j₂
        rw [hm_fin] at hd_b
        have htot := hconn.dist_triangle.trans (Nat.add_le_add hd_a hd_b)
        have := m₂.2; omega
  have hdiam_le : P.combDiam ≤ L - 1 := by
    obtain ⟨x, y, hxy⟩ := P.oneSkeleton.exists_dist_eq_diam
    rw [ConvexPolytope.combDiam, ← hxy, ← eV.apply_symm_apply x, ← eV.apply_symm_apply y]
    rcases le_total (eV.symm x).1.1 (eV.symm y).1.1 with hle | hge
    · exact hdist_ordered _ _ hle
    · rw [SimpleGraph.dist_comm]
      exact hdist_ordered _ _ hge
  exact ⟨h0_int, hSimp, hcard_V, hcard_E, hcard_F, hdeg_all, hmaxDeg,
    le_antisymm hdiam_le hdiam_ge⟩

private lemma sum_centered_sq_fin (L : ℕ) :
    12 * (∑ m : Fin L, ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2) =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by
  have hs1 : ∀ n : ℕ, 2 * (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hs2 : ∀ n : ℕ,
      6 * (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
        (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) - ((L : ℝ) - 1) / 2) ^ 2) L]
  have hexp : ∀ k : ℕ,
      ((k : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 =
        (k : ℝ) ^ 2 - ((L : ℝ) - 1) * (k : ℝ) + (((L : ℝ) - 1) / 2) ^ 2 := fun k ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination 2 * hs2 L - 6 * ((L : ℝ) - 1) * hs1 L

/-- **Order-Optimal $\Theta(N_V^{-2})$ Random-Walk Spectral Gap on Stacked Antiprisms $A_L$
(`stackedAntiprism_rw_gap_theta`, `L1214–1223`)**:
for every `L ≥ 3`, $A_L$ (`N_V = 3L`, `δ_max = 6`, `Δ = L - 1`) satisfies the two-sided spectral
scaling
$$\frac{1}{3 N_V^2} \le \frac{1}{(9L - 6)(L - 1)}
  \le \gamma\bigl(K_{\mathrm{RW}}(A_L)\bigr)
  \le \frac{4}{L^2 - L + 2}
  \le \frac{54}{N_V^2}.$$ -/
theorem stackedAntiprism_rw_gap_theta (L : ℕ) (hL : 3 ≤ L) :
    let P := stackedAntiprism L hL
    let N_V : ℝ := Fintype.card P.Vertex
    1 / (3 * N_V ^ 2) ≤ 1 / ((9 * (L : ℝ) - 6) * ((L : ℝ) - 1)) ∧
    1 / ((9 * (L : ℝ) - 6) * ((L : ℝ) - 1)) ≤ spectralGapRW P ∧
    spectralGapRW P ≤ 4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) ∧
    4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) ≤ 54 / N_V ^ 2 := by
  intro P N_V
  dsimp only [P] at *
  let eV := stackedAntiprismVertEquiv L hL
  have heV_def : stackedAntiprismVertEquiv L hL = eV := rfl
  have hL_real : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hE_pos_r : 0 < 9 * (L : ℝ) - 6 := v3_antiprism_edges_pos hL_real
  have hquad_pos : 0 < (L : ℝ) ^ 2 - (L : ℝ) + 2 := v3_antiprism_quad_denom_pos (L : ℝ) hL_real
  obtain ⟨_, _, hcard_V, hcard_E, _, hdeg_all, _, hcombDiam⟩ :=
    stackedAntiprism_combinatorics L hL
  obtain ⟨hadj_clean, _⟩ := stackedAntiprism_adj_and_degrees L hL
  rw [heV_def] at hdeg_all hadj_clean
  have hcard_V_P : Fintype.card P.Vertex = 3 * L := hcard_V
  have hdeg_P : ∀ m : Fin L, ∀ j : Fin 3,
      P.oneSkeleton.degree (eV (m, j)) = if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6 := hdeg_all
  obtain ⟨_, _, _, hres_lb1, _⟩ :=
    spectralGapRW_ge_inv_edges_mul_combDiam (stackedAntiprism L hL) (by decide)
  have hNV_eq : N_V = 3 * (L : ℝ) := by dsimp [N_V]; exact_mod_cast hcard_V
  have hE_eq : (P.oneSkeleton.edgeFinset.card : ℝ) = 9 * (L : ℝ) - 6 := by
    rw [hcard_E, Nat.cast_sub (by omega)]; push_cast; ring
  have hΔ_eq : (P.combDiam : ℝ) = (L : ℝ) - 1 := by
    rw [hcombDiam, Nat.cast_sub (by omega), Nat.cast_one]
  -- 1. First inequality `1 / (3 * N_V^2) ≤ 1 / ((9L - 6)(L - 1))`:
  have hNV2_pos : 0 < 3 * N_V ^ 2 := by rw [hNV_eq]; positivity
  have hden_lb_pos : 0 < (9 * (L : ℝ) - 6) * ((L : ℝ) - 1) := mul_pos hE_pos_r (by linarith)
  have hineq1 : 1 / (3 * N_V ^ 2) ≤ 1 / ((9 * (L : ℝ) - 6) * ((L : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hNV2_pos hden_lb_pos, hNV_eq]
    nlinarith
  -- 2. Resistance lower bound `1 / ((9L - 6)(L - 1)) ≤ spectralGapRW P`:
  have hineq2 : 1 / ((9 * (L : ℝ) - 6) * ((L : ℝ) - 1)) ≤ spectralGapRW P := by
    rwa [hE_eq, hΔ_eq] at hres_lb1
  -- 3. Linear layer Rayleigh upper bound `spectralGapRW P ≤ 4 / (L^2 - L + 2)`:
  obtain ⟨_, _, _, hcond_pos, _, _, _⟩ := simpleRandomWalk_reversible_spec P (by decide)
  let f : P.Vertex → ℝ := fun u ↦ ((eV.symm u).1.1 : ℝ) - ((L : ℝ) - 1) / 2
  have hf_mean : discreteMean P (stationaryRW P) f = 0 := by
    unfold discreteMean stationaryRW
    rw [← eV.sum_comp (fun u ↦ f u * ((P.oneSkeleton.degree u : ℝ) /
      (2 * (P.oneSkeleton.edgeFinset.card : ℝ)))), Fintype.sum_prod_type]
    simp only [f, eV.symm_apply_apply]
    simp_rw [hdeg_P]
    let revL : Fin L ≃ Fin L :=
      { toFun := fun m ↦ ⟨L - 1 - m.1, by omega⟩
        invFun := fun m ↦ ⟨L - 1 - m.1, by omega⟩
        left_inv := fun m ↦ Fin.ext (by dsimp; have := m.2; omega)
        right_inv := fun m ↦ Fin.ext (by dsimp; have := m.2; omega) }
    set term : Fin L → ℝ := fun m ↦
      ∑ _j : Fin 3, ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) *
        (((if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6 : ℕ) : ℝ) /
          (2 * (P.oneSkeleton.edgeFinset.card : ℝ)))
    change (∑ m : Fin L, term m) = 0
    have hanti : ∀ m : Fin L, term (revL m) = -term m := fun m ↦ by
      dsimp [term, revL]
      have hsub_m : (((L - 1 - m.1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) =
          -((m.1 : ℝ) - ((L : ℝ) - 1) / 2) := by
        have h1 : ((L - 1 - m.1 : ℕ) : ℝ) = (L : ℝ) - 1 - (m.1 : ℝ) := by
          rw [Nat.cast_sub (by have := m.2; omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [h1]; ring
      have hcond_m : (L - 1 - m.1 = 0 ∨ L - 1 - m.1 = L - 1) ↔ (m.1 = 0 ∨ m.1 = L - 1) := by
        have := m.2; omega
      simp_rw [hsub_m, hcond_m, neg_mul, Finset.sum_neg_distrib]
    have hbij := revL.sum_comp term
    simp_rw [hanti, Finset.sum_neg_distrib] at hbij
    linarith
  have hf_var : 2 * (9 * (L : ℝ) - 6) * discreteVar P (stationaryRW P) f =
      (3 / 2 : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) ^ 2 - (L : ℝ) + 2) := by
    rw [discreteVar_eq_sum_sq_of_mean_zero P hf_mean]
    unfold stationaryRW
    rw [hE_eq, ← eV.sum_comp (fun u ↦ (f u) ^ 2 *
      ((P.oneSkeleton.degree u : ℝ) / (2 * (9 * (L : ℝ) - 6)))), Fintype.sum_prod_type]
    simp only [f, eV.symm_apply_apply]
    simp_rw [hdeg_P]
    have h2E_ne : 2 * (9 * (L : ℝ) - 6) ≠ 0 := by positivity
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ h2E_ne]
    have hrow : ∀ m : Fin L,
        (∑ _j : Fin 3, ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 *
          ((if m.1 = 0 ∨ m.1 = L - 1 then 4 else 6 : ℕ) : ℝ)) =
        18 * ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 -
          if m.1 = 0 ∨ m.1 = L - 1 then 6 * ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 else 0 :=
      fun m ↦ by
        by_cases hm : m.1 = 0 ∨ m.1 = L - 1 <;>
          simp [hm, Finset.sum_const, nsmul_eq_mul] <;> ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
    let m0 : Fin L := ⟨0, by omega⟩
    let mL : Fin L := ⟨L - 1, by omega⟩
    have hm0L : m0 ≠ mL := fun h ↦ by have hv := congrArg Fin.val h; dsimp [m0, mL] at hv; omega
    have hend_sum : (∑ m : Fin L,
          if m.1 = 0 ∨ m.1 = L - 1 then 6 * ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 else 0) =
        3 * ((L : ℝ) - 1) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm0L.symm, Finset.mem_univ mL⟩)]
      have her0 : ∀ m ∈ (Finset.univ.erase m0).erase mL,
          (if m.1 = 0 ∨ m.1 = L - 1 then 6 * ((m.1 : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 else 0) = 0 := by
        intro m hm
        have h1 : m.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Fin.ext h)
        have h2 : m.1 ≠ L - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        simp [h1, h2]
      rw [Finset.sum_eq_zero her0, add_zero]
      have hL1 : (((L - 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) = ((L : ℝ) - 1) / 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      simp only [m0, mL, true_or, or_true, ↓reduceIte, Nat.cast_zero, hL1]
      ring
    rw [hend_sum]
    linear_combination (3 / 2 : ℝ) * sum_centered_sq_fin L
  have hf_var_pos : 0 < discreteVar P (stationaryRW P) f := by
    have hprod_pos : 0 < 2 * (9 * (L : ℝ) - 6) * discreteVar P (stationaryRW P) f := by
      rw [hf_var]; exact mul_pos (mul_pos (by norm_num) (by linarith)) hquad_pos
    exact pos_of_mul_pos_right hprod_pos (by positivity)
  have hf_dir : 2 * (9 * (L : ℝ) - 6) * graphDirichletForm P (conductanceRW P) f =
      6 * ((L : ℝ) - 1) := by
    unfold graphDirichletForm
    have hu_c : ∀ u : P.Vertex,
        (∑ v ∈ P.oneSkeleton.neighborFinset u, conductanceRW P u v * (f u - f v) ^ 2) =
        (1 / (2 * (9 * (L : ℝ) - 6))) *
          ∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := fun u ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
      simp only [conductanceRW, hadj, ↓reduceIte]
      rw [hE_eq]
    simp_rw [hu_c, ← Finset.mul_sum]
    have h2E_ne : 2 * (9 * (L : ℝ) - 6) ≠ 0 := by positivity
    have hcancel : 2 * (9 * (L : ℝ) - 6) *
        (1 / 2 * ((1 / (2 * (9 * (L : ℝ) - 6))) *
          ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2)) =
        (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
      field_simp [h2E_ne]
    rw [hcancel]
    -- On every neighbor `v ∈ neighborFinset u`, `(f u - f v)^2 = 0` if intra-layer (`2` neighbors),
    -- and `(f u - f v)^2 = 1` on inter-layer neighbors (`deg u - 2` neighbors!):
    have hu_inter : ∀ u : P.Vertex,
        (∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) =
          (P.oneSkeleton.degree u : ℝ) - 2 := by
      intro u
      rcases hv_u : eV.symm u with ⟨m, j⟩
      have hu_eq : u = eV (m, j) := by rw [← hv_u, eV.apply_symm_apply]
      subst hu_eq
      set S_same : Finset P.Vertex := {eV (m, triNext3 j), eV (m, triPrev3 j)}
      have hprops := triNext3_props j
      have hsame_sub : S_same ⊆ P.oneSkeleton.neighborFinset (eV (m, j)) := by
        intro w hw
        rw [P.oneSkeleton.mem_neighborFinset]
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact (hadj_clean _ _).mpr (Or.inl ⟨rfl, hprops.2.2.2.1⟩)
        · rw [Finset.mem_singleton.mp hw2]
          exact (hadj_clean _ _).mpr (Or.inl ⟨rfl, hprops.2.2.2.2.1⟩)
      have hsame_card : S_same.card = 2 := by
        dsimp [S_same]
        rw [Finset.card_pair (fun h ↦ hprops.2.2.2.2.2 (Prod.mk.inj (eV.injective h)).2)]
      have hval_nb : ∀ w ∈ P.oneSkeleton.neighborFinset (eV (m, j)),
          (f (eV (m, j)) - f w) ^ 2 = if w ∈ S_same then 0 else 1 := by
        intro w hw
        have hadj_w : P.oneSkeleton.Adj (eV (m, j)) (eV (eV.symm w)) := by
          simpa [eV.apply_symm_apply] using (P.oneSkeleton.mem_neighborFinset _ _).mp hw
        rw [hadj_clean] at hadj_w
        rcases hadj_w with ⟨hm_s, hj_s⟩ | ⟨hm_u, _⟩ | ⟨hm_d, _⟩
        · have hw_in : w ∈ S_same := by
            have hm_w : (eV.symm w).1 = m := hm_s.symm
            have hj_or : (eV.symm w).2 = triNext3 j ∨ (eV.symm w).2 = triPrev3 j := by
              have hne := hj_s.symm
              generalize (eV.symm w).2 = k at hne ⊢
              fin_cases j <;> fin_cases k <;>
                first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
            dsimp [S_same]
            rcases hj_or with hk | hk
            · exact Finset.mem_insert.mpr
                (Or.inl ((eV.apply_symm_apply w).symm.trans (congrArg eV (Prod.ext hm_w hk))))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                ((eV.apply_symm_apply w).symm.trans (congrArg eV (Prod.ext hm_w hk)))))
          simp only [hw_in, ↓reduceIte, f, eV.symm_apply_apply, ← hm_s, sub_self,
            zero_pow two_ne_zero]
        · have hw_not : w ∉ S_same := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | h2
            · simp [eV.symm_apply_apply] at hm_u
            · rw [Finset.mem_singleton.mp h2] at hm_u; simp [eV.symm_apply_apply] at hm_u
          dsimp only at hm_u
          simp only [hw_not, ↓reduceIte, f, eV.symm_apply_apply]
          rw [hm_u]; push_cast; ring
        · have hw_not : w ∉ S_same := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | h2
            · simp [eV.symm_apply_apply] at hm_d
            · rw [Finset.mem_singleton.mp h2] at hm_d; simp [eV.symm_apply_apply] at hm_d
          dsimp only at hm_d
          simp only [hw_not, ↓reduceIte, f, eV.symm_apply_apply]
          rw [hm_d]; push_cast; ring
      rw [Finset.sum_congr rfl hval_nb, ← Finset.sum_sdiff hsame_sub]
      have hs0 : (∑ x ∈ S_same, if x ∈ S_same then (0 : ℝ) else 1) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp only [hx, ↓reduceIte]
      have hs1 : (∑ x ∈ P.oneSkeleton.neighborFinset (eV (m, j)) \ S_same,
            if x ∈ S_same then (0 : ℝ) else 1) =
          ((P.oneSkeleton.neighborFinset (eV (m, j)) \ S_same).card : ℝ) := by
        have hc : ∀ x ∈ P.oneSkeleton.neighborFinset (eV (m, j)) \ S_same,
            (if x ∈ S_same then (0 : ℝ) else 1) = 1 :=
          fun x hx ↦ by simp only [(Finset.mem_sdiff.mp hx).2, ↓reduceIte]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hs0, add_zero, hs1, Finset.card_sdiff_of_subset hsame_sub, hsame_card,
        P.oneSkeleton.card_neighborFinset_eq_degree]
      have hdeg_ge2 : 2 ≤ P.oneSkeleton.degree (eV (m, j)) := by
        rw [hdeg_all]; split_ifs <;> omega
      rw [Nat.cast_sub hdeg_ge2, Nat.cast_ofNat]
    simp_rw [hu_inter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_V_P,
      nsmul_eq_mul]
    have hdeg_sum : (∑ x : P.Vertex, (P.oneSkeleton.degree x : ℝ)) = 2 * (9 * (L : ℝ) - 6) := by
      rw [← hE_eq]; exact_mod_cast P.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [hdeg_sum]; push_cast; ring
  have hineq3 : spectralGapRW P ≤ 4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) := by
    have hle := csInf_le
      (graphRayleighSet_bddBelow P (fun u v hadj ↦ (hcond_pos u v hadj).le) (stationaryRW P))
      ⟨f, hf_var_pos, rfl⟩
    have hquot : graphDirichletForm P (conductanceRW P) f / discreteVar P (stationaryRW P) f =
        4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) := by
      rw [div_eq_div_iff hf_var_pos.ne' hquad_pos.ne']
      have h2E_ne : 2 * (9 * (L : ℝ) - 6) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2E_ne
      calc 2 * (9 * (L : ℝ) - 6) *
            (graphDirichletForm P (conductanceRW P) f * ((L : ℝ) ^ 2 - (L : ℝ) + 2))
          = (2 * (9 * (L : ℝ) - 6) * graphDirichletForm P (conductanceRW P) f) *
              ((L : ℝ) ^ 2 - (L : ℝ) + 2) := by ring
        _ = 6 * ((L : ℝ) - 1) * ((L : ℝ) ^ 2 - (L : ℝ) + 2) := by rw [hf_dir]
        _ = 4 * ((3 / 2 : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) ^ 2 - (L : ℝ) + 2)) := by ring
        _ = 4 * (2 * (9 * (L : ℝ) - 6) * discreteVar P (stationaryRW P) f) := by rw [hf_var]
        _ = 2 * (9 * (L : ℝ) - 6) * (4 * discreteVar P (stationaryRW P) f) := by ring
    exact hle.trans_eq hquot
  -- 4. Final upper comparison `4 / (L^2 - L + 2) ≤ 54 / N_V^2`:
  have hNV_sq_pos : 0 < N_V ^ 2 := by rw [hNV_eq]; positivity
  have hineq4 : 4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) ≤ 54 / N_V ^ 2 := by
    rw [div_le_div_iff₀ hquad_pos hNV_sq_pos, hNV_eq]
    nlinarith [sq_nonneg ((L : ℝ) - 3 / 2)]
  exact ⟨hineq1, hineq2, hineq3, hineq4⟩

end StackedAntiprism

end RoughRicciPolytopes

end
