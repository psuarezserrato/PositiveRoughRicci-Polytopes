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

public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles

/-!
# Antiprism-Tentacle Fast Mixing and Exponentially Unbounded Canonical Distortion

This leaf module proves `thm_antiprism_tentacle_fast_mixing_unbounded_tau`
(`AlexandrovSpectralPolytopes-V7-2026.tex`, Example 1 Part 3, L1504–1536): for all integers
$2 \le s \le n$, the bounded-degree ($\delta_{\max} = 8$) simplicial $3$-polytope
`H := antiprismTentacle n s hs hsn` ($N_V = 4 n^2 + 2 + 3 s$) simultaneously satisfies:

1. **Fast $\Theta(N_V^{-1})$ unweighted random-walk spectral gap**:
   $$\frac{1}{84 n^2} \le \frac{1}{12 n^2 + 72 n s}
     \le \gamma\bigl(K_{\mathrm{RW}}(H_{n,s})\bigr)
     \le \frac{64}{3\,(4 n^2 + 2 + 3 s)};$$
2. **Exponentially unbounded canonical packing distortion**: for every canonical midsphere
   realization `C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn)` with
   `C.HasEdgeSegmentTangency` (deriving `IsSimplicialPolytope C.P_can` unconditionally from
   `IsSimplicialPolytope H` and `C.iso`),
   $$\tau(H_{n,s})^2 > \frac{9}{2\,(7 N_V - 8)}\,\Bigl(\frac{5}{4}\Bigr)^{\lfloor s / 2 \rfloor}.$$
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace Matrix
open scoped Classical BigOperators RealInnerProductSpace Topology Sym2

namespace RoughRicciPolytopes

/-! ### 0. Tracked Algebraic Helper Lemma (`tier: T0`) -/

-- tier: T0
theorem v7_tentacle_tau_sq_step_alg {t_min t_max N_V M_last : ℝ} {k : ℕ}
    (htmin : 0 < t_min) (htmax : 0 < t_max) (h4 : 4 ≤ N_V) (hk : 1 ≤ k)
    (htmax_lb : 12 / (7 * N_V - 8) ≤ t_max ^ 2)
    (hlast_lb : (1 / 2) * t_min ^ 2 < M_last)
    (hrec : (5 / 4 : ℝ) ^ (k - 1) * M_last ≤ 1 / 2) :
    9 / (2 * (7 * N_V - 8)) * (5 / 4 : ℝ) ^ k < (t_max / t_min) ^ 2 := by
  have _ := htmax
  have hden_pos : 0 < 7 * N_V - 8 := by linarith
  have hk_pow_pos : 0 < (5 / 4 : ℝ) ^ (k - 1) := by positivity
  have hk_split : (5 / 4 : ℝ) ^ k = (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, pow_add, pow_one]
  have htmin_sq_pos : 0 < t_min ^ 2 := sq_pos_of_pos htmin
  have hprod_lt : (5 / 4 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) * t_min ^ 2) < 1 / 2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hlast_lb hk_pow_pos) hrec
  have hpow_tmin : (5 / 4 : ℝ) ^ k * t_min ^ 2 < 5 / 4 := by
    rw [hk_split]; linarith
  rw [div_pow t_max t_min 2, lt_div_iff₀ htmin_sq_pos]
  have h9 : 9 / (2 * (7 * N_V - 8)) * ((5 / 4 : ℝ) ^ k * t_min ^ 2) <
      9 / (2 * (7 * N_V - 8)) * (5 / 4 : ℝ) :=
    mul_lt_mul_of_pos_left hpow_tmin (by positivity)
  have h12 : 9 / (2 * (7 * N_V - 8)) * (5 / 4 : ℝ) ≤ 12 / (7 * N_V - 8) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  linarith

/-! ### 1. Random-Walk Spectral Gap Upper Bound on `antiprismTentacle` -/

section SpectralGapUpperBound

-- tier: T1
private lemma tent_octXYZ_mkOctVert (n : ℕ) (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)) :
    octX (mkOctVert n x y z h) = x ∧
    octY (mkOctVert n x y z h) = y ∧
    octZ (mkOctVert n x y z h) = z := by
  have hx1 := neg_abs_le x; have hy1 := neg_abs_le y; have hz1 := neg_abs_le z
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg z
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octX, octY, octZ, mkOctVert, octCoord]; omega)

-- tier: T1
private lemma tent_octVert_ext {n : ℕ} {q₁ q₂ : OctSubVert n}
    (hx : octX q₁ = octX q₂) (hy : octY q₁ = octY q₂) (hz : octZ q₁ = octZ q₂) :
    q₁ = q₂ := by
  dsimp [octX, octY, octZ, octCoord] at hx hy hz
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

-- tier: T1
private lemma tent_octSgn_props (b : Bool) :
    ((octSgn b : ℤ) : ℝ) = octSgnR b ∧
    |octSgn b| = 1 ∧
    octSgn b * octSgn b = 1 ∧
    octSgnR b * octSgnR b = 1 := by
  cases b <;> simp [octSgn, octSgnR]

-- tier: T1
private lemma fin3_cases_tent (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def tentEdgeDiffSq {V : Type*} (f : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (f a - f b) ^ 2, fun a b ↦ by ring⟩ e

private lemma tentEdgeDiffSq_nonneg {V : Type*} (f : V → ℝ) (e : Sym2 V) :
    0 ≤ tentEdgeDiffSq f e := by
  induction e using Sym2.ind with
  | _ a b => exact sq_nonneg (f a - f b)

private lemma two_mul_sum_tentEdgeDiffSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    2 * (∑ e ∈ G.edgeFinset, tentEdgeDiffSq f e) =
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
  have hdiag : ∀ i, F_ord i i = 0 := fun i ↦ by simp [F_ord]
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
        ∑ p ∈ Finset.univ.filter
          (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ p.1 < p.2), F_ord p.1 p.2 := by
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
      ∑ e ∈ G.edgeFinset, tentEdgeDiffSq f e := by
    refine Finset.sum_bij (fun p _ ↦ s(vOrd.symm p.1, vOrd.symm p.2)) ?_ ?_ ?_ ?_
    · intro p hp; exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2.1
      have hlt₂ := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (vOrd.symm.injective h1) (vOrd.symm.injective h2)
      · exfalso
        have := vOrd.symm.injective h1
        have := vOrd.symm.injective h2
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

private lemma graphDirichletForm_conductanceRW_eq {d : ℕ} (P : ConvexPolytope d)
    (f : P.Vertex → ℝ) :
    graphDirichletForm P (conductanceRW P) f =
      (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) *
        ∑ e ∈ P.oneSkeleton.edgeFinset, tentEdgeDiffSq f e := by
  unfold graphDirichletForm
  have hu_eq : ∀ u : P.Vertex,
      (∑ v ∈ P.oneSkeleton.neighborFinset u, conductanceRW P u v * (f u - f v) ^ 2) =
      (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) *
        ∑ v ∈ P.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := fun u ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
    simp [conductanceRW, hadj]
  simp_rw [hu_eq, ← Finset.mul_sum, ← two_mul_sum_tentEdgeDiffSq P.oneSkeleton f]
  ring

-- tier: T1
private lemma sum_oct_weighted_sq_identity :
    ∀ n : ℕ, 12 * (∑ k ∈ Finset.Ico 1 n, (n - k) * k ^ 2) = n ^ 2 * (n ^ 2 - 1)
  | 0 => by simp
  | m + 1 => by
    have hsq_id : ∀ r : ℕ, 6 * (∑ k ∈ Finset.Ico 1 (r + 1), k ^ 2) =
        r * (r + 1) * (2 * r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1), Nat.mul_add]
        zify at ih ⊢
        linarith
    have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) * k ^ 2 =
        (∑ k ∈ Finset.Ico 1 m, (m - k) * k ^ 2) + ∑ k ∈ Finset.Ico 1 (m + 1), k ^ 2 := by
      cases m with
      | zero => simp
      | succ r =>
        have htop_l : ∑ k ∈ Finset.Ico 1 (r + 1 + 1), (r + 1 + 1 - k) * k ^ 2 =
            (∑ k ∈ Finset.Ico 1 (r + 1), (r + 1 + 1 - k) * k ^ 2) + (r + 1) ^ 2 := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
          have h1 : r + 1 + 1 - (r + 1) = 1 := by omega
          rw [h1, one_mul]
        have htop_r : ∑ k ∈ Finset.Ico 1 (r + 1 + 1), k ^ 2 =
            (∑ k ∈ Finset.Ico 1 (r + 1), k ^ 2) + (r + 1) ^ 2 :=
          Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1) (fun k ↦ k ^ 2)
        rw [htop_l, htop_r, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < r + 1 := (Finset.mem_Ico.mp hk).2
        have hsub : r + 1 + 1 - k = (r + 1 - k) + 1 := by omega
        rw [hsub, add_one_mul]
    rw [hsplit, Nat.mul_add, sum_oct_weighted_sq_identity m,
      show 12 * ∑ k ∈ Finset.Ico 1 (m + 1), k ^ 2 =
        2 * (6 * ∑ k ∈ Finset.Ico 1 (m + 1), k ^ 2) by ring,
      hsq_id m]
    cases m with
    | zero => simp
    | succ r =>
      have h1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (by omega)
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow 2 (r + 2) (by omega)
      zify [h1, h2]
      ring

private def tentEqXZ (r t : ℕ) : ℤ × ℤ :=
  if t < r then (((r - t : ℕ) : ℤ), (t : ℤ))
  else if t < 2 * r then (-((t - r : ℕ) : ℤ), ((2 * r - t : ℕ) : ℤ))
  else if t < 3 * r then (-((3 * r - t : ℕ) : ℤ), -((t - 2 * r : ℕ) : ℤ))
  else (((t - 3 * r : ℕ) : ℤ), -((4 * r - t : ℕ) : ℤ))

-- tier: T1
private lemma tentEqXZ_spec {r t : ℕ} (_hr : 1 ≤ r) (ht : t < 4 * r) :
    |(tentEqXZ r t).1| + |(tentEqXZ r t).2| = (r : ℤ) := by
  unfold tentEqXZ
  split_ifs with h1 h2 h3 <;> simp only [abs_neg, Int.abs_natCast] <;> omega

-- tier: T1
private lemma tentEqXZ_inj {r t₁ t₂ : ℕ} (_hr : 1 ≤ r) (ht₁ : t₁ < 4 * r) (ht₂ : t₂ < 4 * r)
    (heq : tentEqXZ r t₁ = tentEqXZ r t₂) : t₁ = t₂ := by
  unfold tentEqXZ at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

private abbrev TentLayerIdx (n : ℕ) : Type :=
  Σ k : Fin (n - 1), Fin (4 * (n - (k.1 + 1))) × Bool

private def tentEmbOct (n : ℕ) : Bool ⊕ TentLayerIdx n → OctSubVert n
  | Sum.inl true => mkOctVert n 0 (n : ℤ) 0 (by simp)
  | Sum.inl false => mkOctVert n 0 (-(n : ℤ)) 0 (by simp)
  | Sum.inr ⟨k, ⟨t, b⟩⟩ =>
      let r := n - (k.1 + 1)
      let xz := tentEqXZ r t.1
      let y : ℤ := if b then ((k.1 + 1 : ℕ) : ℤ) else -((k.1 + 1 : ℕ) : ℤ)
      mkOctVert n xz.1 y xz.2 (by
        have hk := k.2
        have hr : 1 ≤ r := by dsimp [r]; omega
        have habs := tentEqXZ_spec hr t.2
        have hy_abs : |y| = ((k.1 + 1 : ℕ) : ℤ) := by
          cases b
          · change |-((k.1 + 1 : ℕ) : ℤ)| = _
            rw [abs_neg, Int.abs_natCast]
          · change |((k.1 + 1 : ℕ) : ℤ)| = _
            rw [Int.abs_natCast]
        rw [hy_abs]
        have : (r : ℤ) + ((k.1 + 1 : ℕ) : ℤ) = (n : ℤ) := by dsimp [r]; omega
        linarith)

-- tier: T1
private lemma tentEmbOct_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (tentEmbOct n) := by
  have hpole : ∀ b : Bool,
      octY (tentEmbOct n (Sum.inl b)) = if b then (n : ℤ) else -(n : ℤ) := by
    intro b; cases b <;> { dsimp [tentEmbOct]; exact (tent_octXYZ_mkOctVert n _ _ _ _).2.1 }
  have hlayer : ∀ (k : Fin (n - 1)) (t : Fin (4 * (n - (k.1 + 1)))) (b : Bool),
      octX (tentEmbOct n (Sum.inr ⟨k, (t, b)⟩)) = (tentEqXZ (n - (k.1 + 1)) t.1).1 ∧
      octY (tentEmbOct n (Sum.inr ⟨k, (t, b)⟩)) =
        (if b then ((k.1 + 1 : ℕ) : ℤ) else -((k.1 + 1 : ℕ) : ℤ)) ∧
      octZ (tentEmbOct n (Sum.inr ⟨k, (t, b)⟩)) = (tentEqXZ (n - (k.1 + 1)) t.1).2 := by
    intro k t b; dsimp [tentEmbOct]; exact tent_octXYZ_mkOctVert n _ _ _ _
  rintro (b₁ | ⟨k₁, ⟨t₁, b₁⟩⟩) (b₂ | ⟨k₂, ⟨t₂, b₂⟩⟩) heq
  · have hy := ((hpole b₁).symm.trans (congrArg octY heq)).trans (hpole b₂)
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; dsimp at hy; omega
    · exfalso; dsimp at hy; omega
    · rfl
  · exfalso
    have hy := ((hpole b₁).symm.trans (congrArg octY heq)).trans (hlayer k₂ t₂ b₂).2.1
    have hk₂ := k₂.2
    cases b₁ <;> cases b₂ <;> { dsimp at hy; omega }
  · exfalso
    have hy := ((hlayer k₁ t₁ b₁).2.1.symm.trans (congrArg octY heq)).trans (hpole b₂)
    have hk₁ := k₁.2
    cases b₁ <;> cases b₂ <;> { dsimp at hy; omega }
  · have hy := ((hlayer k₁ t₁ b₁).2.1.symm.trans (congrArg octY heq)).trans
      (hlayer k₂ t₂ b₂).2.1
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; dsimp at hy; omega
      · exfalso; dsimp at hy; omega
      · rfl
    subst hb_eq
    have hk_eq : k₁ = k₂ := by
      apply Fin.ext
      cases b₁ <;> { dsimp at hy; omega }
    subst hk_eq
    have hx := ((hlayer k₁ t₁ b₁).1.symm.trans (congrArg octX heq)).trans (hlayer k₁ t₂ b₁).1
    have hz := ((hlayer k₁ t₁ b₁).2.2.symm.trans (congrArg octZ heq)).trans
      (hlayer k₁ t₂ b₁).2.2
    have hk₁ := k₁.2
    have ht_eq : t₁.1 = t₂.1 :=
      tentEqXZ_inj (by omega) t₁.2 t₂.2 (Prod.ext hx hz)
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ht_eq) rfl)))

private def tentRayleighRaw (n s : ℕ) : TentacleVert n s → ℝ
  | Sum.inl q => (octY q : ℝ)
  | Sum.inr _ => 0

-- tier: T2
private lemma tentRayleigh_var_lb {n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n)
    (deg_fn : TentacleVert n s → ℕ)
    (hdeg_oct : ∀ q : OctSubVert n,
      deg_fn (Sum.inl q) =
        if (∃ j : Fin 3, octBaseVert n hn j = q) then
          (if q = octBaseVert n hn 0 then 6 else 8)
        else
          (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6))
    (μ : ℝ) :
    let _ := hs
    4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2 ≤
      ∑ w : TentacleVert n s, (deg_fn w : ℝ) * (tentRayleighRaw n s w - μ) ^ 2 := by
  intro _
  let g_term : TentacleVert n s → ℝ := fun w ↦
    (deg_fn w : ℝ) * (tentRayleighRaw n s w - μ) ^ 2
  have hnn : ∀ w : TentacleVert n s, 0 ≤ g_term w := fun _ ↦ by positivity
  let embFull : Bool ⊕ TentLayerIdx n → TentacleVert n s := fun u ↦ Sum.inl (tentEmbOct n u)
  have hembFull_inj : Function.Injective embFull :=
    Sum.inl_injective.comp (tentEmbOct_inj hn)
  have hsub_sum : ∑ u : Bool ⊕ TentLayerIdx n, g_term (embFull u) ≤
      ∑ w : TentacleVert n s, g_term w := by
    rw [← Finset.sum_image (f := g_term) (fun x _ y _ h ↦ hembFull_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ ↦ hnn w
  rw [Fintype.sum_sum_type] at hsub_sum
  have hdeg_pole : ∀ b : Bool, 4 ≤ (deg_fn (embFull (Sum.inl b)) : ℝ) := fun b ↦ by
    have h4 : 4 ≤ deg_fn (Sum.inl (tentEmbOct n (Sum.inl b))) := by
      rw [hdeg_oct]; split_ifs <;> omega
    exact_mod_cast h4
  have hdeg_layer : ∀ p : TentLayerIdx n, 6 ≤ (deg_fn (embFull (Sum.inr p)) : ℝ) := by
    rintro ⟨k, ⟨t, b⟩⟩
    have h6 : 6 ≤ deg_fn (Sum.inl (tentEmbOct n (Sum.inr ⟨k, ⟨t, b⟩⟩))) := by
      set q := tentEmbOct n (Sum.inr ⟨k, ⟨t, b⟩⟩)
      have hy_q : octY q = if b then ((k.1 + 1 : ℕ) : ℤ) else -((k.1 + 1 : ℕ) : ℤ) := by
        dsimp [q, tentEmbOct]; exact (tent_octXYZ_mkOctVert n _ _ _ _).2.1
      have hy_abs : |octY q| = ((k.1 + 1 : ℕ) : ℤ) := by
        rw [hy_q]
        cases b
        · change |-((k.1 + 1 : ℕ) : ℤ)| = _; rw [abs_neg, Int.abs_natCast]
        · change |((k.1 + 1 : ℕ) : ℤ)| = _; rw [Int.abs_natCast]
      have hsum_abs : |octX q| + |octY q| + |octZ q| = (n : ℤ) := q.2
      have hk := k.2
      have hnot_ax : ¬ (|octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ)) := by
        have := abs_nonneg (octX q); have := abs_nonneg (octZ q)
        rw [hy_abs] at hsum_abs ⊢; omega
      rw [hdeg_oct q]; split_ifs <;> omega
    exact_mod_cast h6
  have hpole_lb : 8 * (n : ℝ) ^ 2 ≤ ∑ b : Bool, g_term (embFull (Sum.inl b)) := by
    rw [Fintype.sum_bool]
    have hy_t : tentRayleighRaw n s (embFull (Sum.inl true)) = (n : ℝ) := by
      dsimp [tentRayleighRaw, embFull, tentEmbOct]
      rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1, Int.cast_natCast]
    have hy_f : tentRayleighRaw n s (embFull (Sum.inl false)) = -(n : ℝ) := by
      dsimp [tentRayleighRaw, embFull, tentEmbOct]
      rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1, Int.cast_neg, Int.cast_natCast]
    have h1 := mul_le_mul_of_nonneg_right (hdeg_pole true)
      (sq_nonneg (tentRayleighRaw n s (embFull (Sum.inl true)) - μ))
    have h2 := mul_le_mul_of_nonneg_right (hdeg_pole false)
      (sq_nonneg (tentRayleighRaw n s (embFull (Sum.inl false)) - μ))
    dsimp only [g_term]
    rw [hy_t] at h1 ⊢; rw [hy_f] at h2 ⊢
    nlinarith [sq_nonneg μ]
  have hlayer_lb : 4 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 ≤
      ∑ p : TentLayerIdx n, g_term (embFull (Sum.inr p)) := by
    rw [show (Finset.univ : Finset (TentLayerIdx n)) =
        (Finset.univ : Finset (Fin (n - 1))).sigma
          (fun k ↦ (Finset.univ : Finset (Fin (4 * (n - (k.1 + 1))) × Bool))) from rfl,
      Finset.sum_sigma]
    have hk_each : ∀ k : Fin (n - 1),
        48 * ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 ≤
          ∑ tb : Fin (4 * (n - (k.1 + 1))) × Bool,
            g_term (embFull (Sum.inr ⟨k, tb⟩)) := by
      intro k
      rw [Fintype.sum_prod_type]
      have ht_each : ∀ t : Fin (4 * (n - (k.1 + 1))),
          12 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 ≤
            ∑ b : Bool, g_term (embFull (Sum.inr ⟨k, (t, b)⟩)) := by
        intro t
        rw [Fintype.sum_bool]
        have hy_t : tentRayleighRaw n s (embFull (Sum.inr ⟨k, (t, true)⟩)) =
            ((k.1 + 1 : ℕ) : ℝ) := by
          dsimp [tentRayleighRaw, embFull, tentEmbOct]
          rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1]
          push_cast; rfl
        have hy_f : tentRayleighRaw n s (embFull (Sum.inr ⟨k, (t, false)⟩)) =
            -((k.1 + 1 : ℕ) : ℝ) := by
          dsimp [tentRayleighRaw, embFull, tentEmbOct]
          rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1]
          push_cast; ring
        have h1 := mul_le_mul_of_nonneg_right (hdeg_layer ⟨k, (t, true)⟩)
          (sq_nonneg (tentRayleighRaw n s (embFull (Sum.inr ⟨k, (t, true)⟩)) - μ))
        have h2 := mul_le_mul_of_nonneg_right (hdeg_layer ⟨k, (t, false)⟩)
          (sq_nonneg (tentRayleighRaw n s (embFull (Sum.inr ⟨k, (t, false)⟩)) - μ))
        dsimp only [g_term]
        rw [hy_t] at h1 ⊢; rw [hy_f] at h2 ⊢
        nlinarith [sq_nonneg μ]
      calc 48 * ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2
          = ∑ _t : Fin (4 * (n - (k.1 + 1))), 12 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ _ := Finset.sum_le_sum fun t _ ↦ ht_each t
    have hsum_k : (∑ k : Fin (n - 1),
          48 * ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2) =
        4 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 := by
      have hbij : (∑ k : Fin (n - 1), (n - (k.1 + 1)) * (k.1 + 1) ^ 2) =
          ∑ m ∈ Finset.Ico 1 n, (n - m) * m ^ 2 := by
        refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_Ico.mpr ⟨by omega, by have := k.2; omega⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
        · intro m hm
          obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hm
          exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro _ _; rfl
      have hid_nat := sum_oct_weighted_sq_identity n
      have hid_real : (12 : ℝ) *
          (∑ k : Fin (n - 1), ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2) =
          (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
        have h1 : (12 : ℝ) * (∑ m ∈ Finset.Ico 1 n, ((n - m) * m ^ 2 : ℕ)) =
            ((n ^ 2 * (n ^ 2 - 1) : ℕ) : ℝ) := by exact_mod_cast hid_nat
        rw [← hbij] at h1
        push_cast at h1 ⊢
        rw [Nat.cast_sub (by nlinarith : 1 ≤ n ^ 2)] at h1
        push_cast at h1
        exact h1
      have h4 : (∑ k : Fin (n - 1),
            48 * ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2) =
          4 * ((12 : ℝ) *
            ∑ k : Fin (n - 1), ((n - (k.1 + 1) : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h4, hid_real]; ring
    exact hsum_k ▸ Finset.sum_le_sum fun k _ ↦ hk_each k
  linarith

-- tier: T2
private lemma tentRayleigh_tri_sum_eq {n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) :
    (∑ p : TentacleTri n s hn × Fin 3,
      (tentRayleighRaw n s (tentacleTri n s hs hn p.1 p.2) -
        tentRayleighRaw n s (tentacleTri n s hs hn p.1 (triNext3 p.2))) ^ 2) =
      16 * (n : ℝ) ^ 2 + 4 := by
  have hL : 3 ≤ s + 1 := by omega
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hbase_tri_eq : ∀ t : OctSubTri n,
      (∑ i : Fin 3, (octY (octTri n hn t i) - octY (octTri n hn t (triNext3 i)) : ℝ) ^ 2) =
        2 := by
    intro t
    have hsgn_sq : octSgnR t.1.2.1 ^ 2 = 1 := by
      have := (tent_octSgn_props t.1.2.1).2.2.2; nlinarith
    have hy_val : ∀ i : Fin 3,
        (octY (octTri n hn t i) : ℝ) = octSgnR t.1.2.1 * ((octUnsigned n t i).2.1 : ℝ) := by
      intro i
      have h : octY (octTri n hn t i) = octSgn t.1.2.1 * ((octUnsigned n t i).2.1 : ℤ) := by
        dsimp [octTri]; exact (tent_octXYZ_mkOctVert n _ _ _ _).2.1
      rw [h, Int.cast_mul, (tent_octSgn_props t.1.2.1).1, Int.cast_natCast]
    rw [Fin.sum_univ_three]
    simp only [hy_val]
    have ha := t.2.1.2; have hb := t.2.2.2
    dsimp [octUnsigned, triNext3]
    split_ifs with hlt
    · dsimp; push_cast; linear_combination 2 * hsgn_sq
    · dsimp
      have hb1 : ((n - 1 - t.2.2.1 + 1 : ℕ) : ℝ) = ((n - 1 - t.2.2.1 : ℕ) : ℝ) + 1 := by
        push_cast; rfl
      rw [hb1]; linear_combination 2 * hsgn_sq
  have hbase_sum : (∑ tb : TentacleBaseTri n hn, ∑ i : Fin 3,
        (tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inl tb) i) -
          tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inl tb) (triNext3 i))) ^ 2) =
      16 * (n : ℝ) ^ 2 - 2 := by
    have hterm : ∀ tb : TentacleBaseTri n hn,
        (∑ i : Fin 3,
          (tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inl tb) i) -
            tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inl tb) (triNext3 i))) ^ 2) =
          2 := fun tb ↦ hbase_tri_eq tb.1
    rw [Finset.sum_congr rfl fun tb _ ↦ hterm tb, Finset.sum_const, nsmul_eq_mul]
    have hcard_base : (Finset.univ : Finset (TentacleBaseTri n hn)).card = 8 * n ^ 2 - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_unique (α := {x // x = octSpliceTri n hn})]
      dsimp [OctSubTri]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hsq : n * n = n ^ 2 := (sq n).symm
      omega
    rw [hcard_base, Nat.cast_sub (by nlinarith : 1 ≤ 8 * n ^ 2)]
    push_cast; ring
  set target : AntiprismVert (s + 1) := (⟨0, Nat.zero_lt_succ s⟩, 1)
  have hf_emb : ∀ v : AntiprismVert (s + 1),
      tentRayleighRaw n s (tentacleEmbedVert n s hn v) = if v = target then 1 else 0 := by
    rintro ⟨m, j⟩
    by_cases hm0 : m.1 = 0
    · have hm_eq : m = ⟨0, Nat.zero_lt_succ s⟩ := Fin.ext hm0
      rw [hm_eq]
      have hlt : n - 1 < n := by omega
      rcases fin3_cases_tent j with rfl | rfl | rfl
      · have hne : ((⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)), (0 : Fin 3)) ≠ target :=
          fun h ↦ absurd (Prod.mk.inj h).2 (by decide)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        dsimp [tentacleEmbedVert, tentRayleighRaw, octBaseVert, octTri]
        rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1]
        dsimp [octSpliceTri, octUnsigned, octSgn]; simp [hlt]
      · have heq : ((⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)), (1 : Fin 3)) = target := rfl
        rw [ite_eq_left_iff.mpr fun h ↦ (h heq).elim]
        dsimp [tentacleEmbedVert, tentRayleighRaw, octBaseVert, octTri]
        rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1]
        dsimp [octSpliceTri, octUnsigned, octSgn]; simp [hlt]
      · have hne : ((⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)), (2 : Fin 3)) ≠ target :=
          fun h ↦ absurd (Prod.mk.inj h).2 (by decide)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        dsimp [tentacleEmbedVert, tentRayleighRaw, octBaseVert, octTri]
        rw [(tent_octXYZ_mkOctVert n _ _ _ _).2.1]
        dsimp [octSpliceTri, octUnsigned, octSgn]; simp [hlt]
    · have hne : (m, j) ≠ target := fun h ↦
        hm0 (congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      simp [tentacleEmbedVert, hm0, tentRayleighRaw]
  have hsub_sum : (∑ ts : TentacleSubTri s, ∑ i : Fin 3,
        (tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inr ts) i) -
          tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inr ts) (triNext3 i))) ^ 2) = 6 := by
    let S_inc := Finset.univ.filter (fun ts : TentacleSubTri s ↦
      ∃ i : Fin 3, antiprismTri (s + 1) hL ts.1 i = target)
    have hcard_S : S_inc.card = 3 := by
      simpa [S_inc, target] using antiprismTentacle_subTri_inc hs ⟨0, by omega⟩ 1
    have htri_inj := (antiprismSupportData (s + 1) hL).tri_inj
    have hts_val : ∀ ts : TentacleSubTri s,
        (∑ i : Fin 3,
          (tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inr ts) i) -
            tentRayleighRaw n s (tentacleTri n s hs hn (Sum.inr ts) (triNext3 i))) ^ 2) =
          if ts ∈ S_inc then 2 else 0 := by
      intro ts
      dsimp only [tentacleTri]
      simp_rw [hf_emb]
      by_cases hmem : ts ∈ S_inc
      · simp only [hmem, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hmem).2
        have hne_01 : antiprismTri (s + 1) hL ts.1 0 ≠ antiprismTri (s + 1) hL ts.1 1 :=
          (htri_inj ts.1).ne (by decide)
        have hne_02 : antiprismTri (s + 1) hL ts.1 0 ≠ antiprismTri (s + 1) hL ts.1 2 :=
          (htri_inj ts.1).ne (by decide)
        have hne_12 : antiprismTri (s + 1) hL ts.1 1 ≠ antiprismTri (s + 1) hL ts.1 2 :=
          (htri_inj ts.1).ne (by decide)
        rw [Fin.sum_univ_three,
          show triNext3 0 = 1 from rfl,
          show triNext3 1 = 2 from rfl,
          show triNext3 2 = 0 from rfl]
        rcases fin3_cases_tent i₀ with rfl | rfl | rfl
        · have h1 : antiprismTri (s + 1) hL ts.1 1 ≠ target := hi₀ ▸ hne_01.symm
          have h2 : antiprismTri (s + 1) hL ts.1 2 ≠ target := hi₀ ▸ hne_02.symm
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
          norm_num
        · have h0 : antiprismTri (s + 1) hL ts.1 0 ≠ target := hi₀ ▸ hne_01
          have h2 : antiprismTri (s + 1) hL ts.1 2 ≠ target := hi₀ ▸ hne_12.symm
          rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
          norm_num
        · have h0 : antiprismTri (s + 1) hL ts.1 0 ≠ target := hi₀ ▸ hne_02
          have h1 : antiprismTri (s + 1) hL ts.1 1 ≠ target := hi₀ ▸ hne_12
          rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
          norm_num
      · simp only [hmem, ↓reduceIte]
        have hall : ∀ i : Fin 3,
            (if antiprismTri (s + 1) hL ts.1 i = target then (1 : ℝ) else 0) = 0 := fun i ↦
          ite_eq_right_iff.mpr fun hi ↦
            (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)).elim
        rw [Fin.sum_univ_three, hall 0, hall (triNext3 0), hall 1, hall (triNext3 1),
          hall 2, hall (triNext3 2)]
        norm_num
    simp_rw [hts_val, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, hcard_S, nsmul_eq_mul]
    norm_num
  rw [hbase_sum, hsub_sum]; ring

-- tier: T2
theorem antiprismTentacle_spectralGapRW_le (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    spectralGapRW (antiprismTentacle n s hs hsn) ≤
      64 / (3 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)) := by
  have hn : 2 ≤ n := hs.trans hsn
  suffices ∀ (H : ConvexPolytope 3) (eV : TentacleVert n s ≃ H.Vertex),
      H.oneSkeleton.edgeFinset.card = 12 * n ^ 2 + 9 * s →
      (∀ u v : TentacleVert n s, H.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = u ∧ tentacleTri n s hs hn t j = v) →
      (∀ q : OctSubVert n,
        H.oneSkeleton.degree (eV (Sum.inl q)) =
          if (∃ j : Fin 3, octBaseVert n hn j = q) then
            (if q = octBaseVert n hn 0 then 6 else 8)
          else
            (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6)) →
      spectralGapRW H ≤ 64 / (3 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)) by
    obtain ⟨_, _, _, hE_eq, _, eV, _, hadj_iff, hdeg_oct, _⟩ :=
      antiprismTentacle_card_and_maxDegree n s hs hsn
    exact this (antiprismTentacle n s hs hsn) eV hE_eq hadj_iff hdeg_oct
  intro H eV hE_eq hadj_iff hdeg_oct
  obtain ⟨hstat_pos, _, _, _, _, _, _⟩ := simpleRandomWalk_reversible_spec H (by decide)
  have hE_pos : 0 < (H.oneSkeleton.edgeFinset.card : ℝ) := by
    rw [hE_eq]; exact_mod_cast (by nlinarith : 0 < 12 * n ^ 2 + 9 * s)
  let f_ub : H.Vertex → ℝ := fun v ↦ tentRayleighRaw n s (eV.symm v)
  have hf_eV : ∀ w : TentacleVert n s, f_ub (eV w) = tentRayleighRaw n s w := fun w ↦ by
    simp [f_ub]
  set μ := discreteMean H (stationaryRW H) f_ub
  have h2E_var_eq : 2 * (H.oneSkeleton.edgeFinset.card : ℝ) *
      discreteVar H (stationaryRW H) f_ub =
      ∑ w : TentacleVert n s,
        (H.oneSkeleton.degree (eV w) : ℝ) * (tentRayleighRaw n s w - μ) ^ 2 := by
    unfold discreteVar
    rw [Finset.mul_sum, ← eV.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hf_eV w]
    change 2 * (H.oneSkeleton.edgeFinset.card : ℝ) *
      ((tentRayleighRaw n s w - μ) ^ 2 *
        ((H.oneSkeleton.degree (eV w) : ℝ) / (2 * (H.oneSkeleton.edgeFinset.card : ℝ)))) = _
    field_simp [hE_pos.ne']
  have hvar_lb : 4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2 ≤
      2 * (H.oneSkeleton.edgeFinset.card : ℝ) * discreteVar H (stationaryRW H) f_ub := by
    rw [h2E_var_eq]
    exact tentRayleigh_var_lb hs hn (fun w ↦ H.oneSkeleton.degree (eV w)) hdeg_oct μ
  have hvar_pos : 0 < discreteVar H (stationaryRW H) f_ub := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos : 0 < 4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2 := by positivity
    exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hvar_lb) (by positivity)
  let triEdge (t : TentacleTri n s hn) (i : Fin 3) : Sym2 H.Vertex :=
    s(eV (tentacleTri n s hs hn t i), eV (tentacleTri n s hs hn t (triNext3 i)))
  have hedge_sub_img : H.oneSkeleton.edgeFinset ⊆
      Finset.univ.image (fun p : TentacleTri n s hn × Fin 3 ↦ triEdge p.1 p.2) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.oneSkeleton.Adj u v := H.oneSkeleton.mem_edgeFinset.mp he
      rw [← eV.apply_symm_apply u, ← eV.apply_symm_apply v, hadj_iff] at hadj
      obtain ⟨t, i, j, hij, hi, hj⟩ := hadj
      rw [Finset.mem_image]
      have hcyc : j = triNext3 i ∨ i = triNext3 j := by
        fin_cases i <;> fin_cases j <;> simp [triNext3] at hij ⊢
      rcases hcyc with rfl | rfl
      · refine ⟨(t, i), Finset.mem_univ _, ?_⟩
        dsimp [triEdge]; rw [hi, hj, eV.apply_symm_apply, eV.apply_symm_apply]
      · refine ⟨(t, j), Finset.mem_univ _, ?_⟩
        dsimp [triEdge]; rw [hj, hi, eV.apply_symm_apply, eV.apply_symm_apply, Sym2.eq_swap]
  have hsum_edges_le : (∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f_ub e) ≤
      16 * (n : ℝ) ^ 2 + 4 := by
    calc ∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f_ub e
        ≤ ∑ e ∈ Finset.univ.image (fun p : TentacleTri n s hn × Fin 3 ↦ triEdge p.1 p.2),
            tentEdgeDiffSq f_ub e :=
          Finset.sum_le_sum_of_subset_of_nonneg hedge_sub_img
            fun e _ _ ↦ tentEdgeDiffSq_nonneg f_ub e
      _ ≤ ∑ p : TentacleTri n s hn × Fin 3, tentEdgeDiffSq f_ub (triEdge p.1 p.2) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ tentEdgeDiffSq_nonneg f_ub _
      _ = 16 * (n : ℝ) ^ 2 + 4 := by
          rw [← tentRayleigh_tri_sum_eq hs hn]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp [triEdge, tentEdgeDiffSq]
          rw [hf_eV, hf_eV]
  have hmem_ray : graphDirichletForm H (conductanceRW H) f_ub /
      discreteVar H (stationaryRW H) f_ub ∈
      graphRayleighSet H (conductanceRW H) (stationaryRW H) := ⟨f_ub, hvar_pos, rfl⟩
  have hgap_le_q : spectralGapRW H ≤
      graphDirichletForm H (conductanceRW H) f_ub / discreteVar H (stationaryRW H) f_ub := by
    have hc_nn : ∀ u v : H.Vertex, H.oneSkeleton.Adj u v → 0 ≤ conductanceRW H u v :=
      fun u v hadj ↦ by simp [conductanceRW, hadj]
    exact csInf_le (graphRayleighSet_bddBelow H hc_nn (stationaryRW H)) hmem_ray
  refine hgap_le_q.trans ?_
  rw [graphDirichletForm_conductanceRW_eq H f_ub, one_div_mul_eq_div, div_div]
  have hden1_pos : 0 < 4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2 := by
    have : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hstep1 : (∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f_ub e) /
        (2 * (H.oneSkeleton.edgeFinset.card : ℝ) * discreteVar H (stationaryRW H) f_ub) ≤
      (16 * (n : ℝ) ^ 2 + 4) / (4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2) := by
    calc (∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f_ub e) /
          (2 * (H.oneSkeleton.edgeFinset.card : ℝ) * discreteVar H (stationaryRW H) f_ub)
        ≤ (16 * (n : ℝ) ^ 2 + 4) /
            (2 * (H.oneSkeleton.edgeFinset.card : ℝ) * discreteVar H (stationaryRW H) f_ub) :=
          div_le_div_of_nonneg_right hsum_edges_le (by positivity)
      _ ≤ (16 * (n : ℝ) ^ 2 + 4) / (4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden1_pos hvar_lb
  refine hstep1.trans ?_
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_r : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hcast_N : ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) =
      4 * (n : ℝ) ^ 2 + 2 + 3 * (s : ℝ) := by push_cast; ring
  rw [hcast_N, div_le_div_iff₀ hden1_pos (by positivity)]
  have hid_poly : 64 * (4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 2) -
      (16 * (n : ℝ) ^ 2 + 4) * (3 * (4 * (n : ℝ) ^ 2 + 2 + 3 * (n : ℝ))) =
      64 * ((n : ℝ) - 2) ^ 4 + 368 * ((n : ℝ) - 2) ^ 3 +
        784 * ((n : ℝ) - 2) ^ 2 + 732 * ((n : ℝ) - 2) + 224 := by ring
  have hsub_nn : 0 ≤ (n : ℝ) - 2 := by linarith
  have hpoly_pos : 0 ≤ 64 * ((n : ℝ) - 2) ^ 4 + 368 * ((n : ℝ) - 2) ^ 3 +
      784 * ((n : ℝ) - 2) ^ 2 + 732 * ((n : ℝ) - 2) + 224 := by positivity
  have hmono_s : (16 * (n : ℝ) ^ 2 + 4) * (3 * (4 * (n : ℝ) ^ 2 + 2 + 3 * (s : ℝ))) ≤
      (16 * (n : ℝ) ^ 2 + 4) * (3 * (4 * (n : ℝ) ^ 2 + 2 + 3 * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end SpectralGapUpperBound

/-! ### 2. Random-Walk Spectral Gap Lower Bound on `antiprismTentacle` -/

section SpectralGapLowerBound

private def chainEnergy1D {K : ℕ} (h : Fin K → ℝ) : ℝ :=
  ∑ k : Fin (K - 1),
    (h ⟨k.1 + 1, by have := k.2; omega⟩ - h ⟨k.1, by have := k.2; omega⟩) ^ 2

private lemma chainEnergy1D_nonneg {K : ℕ} (h : Fin K → ℝ) : 0 ≤ chainEnergy1D h :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

-- tier: T1
private lemma chain1D_diff_sq_le {K : ℕ} (h : Fin K → ℝ) (i j : Fin K) :
    (h i - h j) ^ 2 ≤ (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) * chainEnergy1D h := by
  have hle_case : ∀ {a b : ℕ} (ha : a < K) (hb : b < K), a ≤ b →
      (h ⟨b, hb⟩ - h ⟨a, ha⟩) ^ 2 ≤ ((b - a : ℕ) : ℝ) *
        ∑ m ∈ Finset.Ico a b,
          if hm : m + 1 < K then (h ⟨m + 1, hm⟩ - h ⟨m, by omega⟩) ^ 2 else 0 := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    revert hb
    induction d with
    | zero =>
      intro hb; simp
    | succ m ih =>
      rw [show a + (m + 1) = a + m + 1 by omega]
      intro hb
      have hbm : a + m < K := by omega
      have ih_m := ih hbm
      have htop : ∑ r ∈ Finset.Ico a (a + m + 1),
          (if hr : r + 1 < K then (h ⟨r + 1, hr⟩ - h ⟨r, by omega⟩) ^ 2 else 0) =
          (∑ r ∈ Finset.Ico a (a + m),
            if hr : r + 1 < K then (h ⟨r + 1, hr⟩ - h ⟨r, by omega⟩) ^ 2 else 0) +
          (h ⟨a + m + 1, hb⟩ - h ⟨a + m, hbm⟩) ^ 2 := by
        rw [Finset.sum_Ico_succ_top (by omega : a ≤ a + m)]
        simp only [hb, ↓reduceDIte]
      rw [htop]
      have hsub1 : a + m + 1 - a = m + 1 := by omega
      have hsub0 : a + m - a = m := by omega
      rw [hsub1]; rw [hsub0] at ih_m
      set S := ∑ r ∈ Finset.Ico a (a + m),
        if hr : r + 1 < K then (h ⟨r + 1, hr⟩ - h ⟨r, by omega⟩) ^ 2 else 0
      set δ := h ⟨a + m + 1, hb⟩ - h ⟨a + m, hbm⟩
      set Δ := h ⟨a + m, hbm⟩ - h ⟨a, ha⟩
      have hsplit_h : h ⟨a + m + 1, hb⟩ - h ⟨a, ha⟩ = Δ + δ := by dsimp [Δ, δ]; ring
      rw [hsplit_h]
      by_cases hm0 : m = 0
      · subst hm0; simp at ih_m
        rw [ih_m]; simp [S]
      · have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        push_cast
        have hid : (m : ℝ) * (((m : ℝ) + 1) * (S + δ ^ 2) - (Δ + δ) ^ 2) =
            ((m : ℝ) + 1) * ((m : ℝ) * S - Δ ^ 2) + ((m : ℝ) * δ - Δ) ^ 2 := by ring
        have hmul_nn : 0 ≤ (m : ℝ) * (((m : ℝ) + 1) * (S + δ ^ 2) - (Δ + δ) ^ 2) := by
          rw [hid]; nlinarith [sq_nonneg ((m : ℝ) * δ - Δ)]
        have hnn := nonneg_of_mul_nonneg_right hmul_nn hm_pos
        linarith
  have hsub_en : ∀ {a b : ℕ}, a ≤ b → b < K →
      (∑ m ∈ Finset.Ico a b,
        if hm : m + 1 < K then (h ⟨m + 1, hm⟩ - h ⟨m, by omega⟩) ^ 2 else 0) ≤
        chainEnergy1D h := by
    intro a b hab hb
    unfold chainEnergy1D
    let emb : Fin (K - 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hmap : (∑ k : Fin (K - 1),
          (h ⟨k.1 + 1, by have := k.2; omega⟩ - h ⟨k.1, by have := k.2; omega⟩) ^ 2) =
        ∑ m ∈ (Finset.univ : Finset (Fin (K - 1))).map emb,
          if hm : m + 1 < K then (h ⟨m + 1, hm⟩ - h ⟨m, by omega⟩) ^ 2 else 0 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 + 1 < K := by have := k.2; omega
      simp [emb, hk]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by split_ifs <;> positivity
    intro m hm
    have hlt : m < K - 1 := by have := (Finset.mem_Ico.mp hm).2; omega
    exact Finset.mem_map.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, rfl⟩
  rcases le_total i.1 j.1 with hij | hji
  · have hnat : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 := by omega
    rw [hnat, show (h i - h j) ^ 2 = (h j - h i) ^ 2 by ring]
    exact (hle_case i.2 j.2 hij).trans
      (mul_le_mul_of_nonneg_left (hsub_en hij j.2) (by positivity))
  · have hnat : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
    rw [hnat]
    exact (hle_case j.2 i.2 hji).trans
      (mul_le_mul_of_nonneg_left (hsub_en hji i.2) (by positivity))

-- tier: T1
private lemma sum_fin_val_mul_two :
    ∀ r : ℕ, 2 * (∑ i : Fin r, i.1) = r * (r - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    have ih := sum_fin_val_mul_two m
    dsimp
    cases m with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hid_m : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
      omega

-- tier: T1
private lemma sum_fin_pair_abs_diff_mul_three :
    ∀ K : ℕ, 3 * (∑ i : Fin K, ∑ j : Fin K, Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) =
      K * (K ^ 2 - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    dsimp
    simp only [sub_self, Int.natAbs_zero, add_zero]
    have hlast_r : ∀ i : Fin m, Int.natAbs ((i.1 : ℤ) - (m : ℤ)) = m - i.1 :=
      fun i ↦ by have := i.2; omega
    have hlast_l : ∀ j : Fin m, Int.natAbs ((m : ℤ) - (j.1 : ℤ)) = m - j.1 :=
      fun j ↦ by have := j.2; omega
    simp_rw [hlast_r, hlast_l]
    have htail_two : 2 * (∑ i : Fin m, (m - i.1)) = m * (m + 1) := by
      have hid := sum_fin_val_mul_two m
      have hadd : (∑ i : Fin m, (m - i.1)) + (∑ i : Fin m, i.1) = m * m := by
        rw [← Finset.sum_add_distrib]
        have hc : ∀ i : Fin m, (m - i.1) + i.1 = m := fun i ↦ by have := i.2; omega
        simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      cases m with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel] at hid
        have hm1 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) := by ring
        have hm2 : (t + 1) * (t + 1 + 1) = (t + 1) * t + 2 * (t + 1) := by ring
        omega
    have ih := sum_fin_pair_abs_diff_mul_three m
    cases m with
    | zero => simp
    | succ t =>
      have h1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (by omega)
      have h2 : 1 ≤ (t + 2) ^ 2 := Nat.one_le_pow 2 (t + 2) (by omega)
      zify [h1, h2] at ih htail_two ⊢
      linarith

-- tier: T1
private lemma sum_fin_abs_sub_mul_two {K : ℕ} (i₀ : Fin K) :
    2 * (∑ j : Fin K, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) =
      i₀.1 * (i₀.1 + 1) + (K - 1 - i₀.1) * (K - i₀.1) := by
  let S_lt := (Finset.univ : Finset (Fin K)).filter (fun j ↦ j.1 < i₀.1)
  let S_ge := (Finset.univ : Finset (Fin K)).filter (fun j ↦ i₀.1 ≤ j.1)
  have huniv : (Finset.univ : Finset (Fin K)) = S_lt ∪ S_ge := by
    ext j
    simp only [S_lt, S_ge, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge j.1 i₀.1
  have hdisj : Disjoint S_lt S_ge :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      Nat.not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [show (∑ j : Fin K, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) =
      ∑ j ∈ (Finset.univ : Finset (Fin K)), Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ)) from rfl,
    huniv, Finset.sum_union hdisj, Nat.mul_add]
  have h1 : 2 * (∑ j ∈ S_lt, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) = i₀.1 * (i₀.1 + 1) := by
    have hbij : (∑ j ∈ S_lt, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) =
        ∑ r : Fin i₀.1, (r.1 + 1) := by
      refine Finset.sum_bij (fun j hj ↦ ⟨i₀.1 - 1 - j.1, by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have hlt₁ := (Finset.mem_filter.mp hj₁).2
        have hlt₂ := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro r _
        have hi₀ := i₀.2; have hr := r.2
        refine ⟨⟨i₀.1 - 1 - r.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        dsimp; omega
    rw [hbij]
    have hsp : (∑ r : Fin i₀.1, (r.1 + 1)) = (∑ r : Fin i₀.1, r.1) + i₀.1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [hsp, Nat.mul_add, sum_fin_val_mul_two i₀.1]
    cases h : i₀.1 with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel]; ring
  have h2 : 2 * (∑ j ∈ S_ge, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) =
      (K - 1 - i₀.1) * (K - i₀.1) := by
    have hbij : (∑ j ∈ S_ge, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) =
        ∑ r : Fin (K - i₀.1), r.1 := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - i₀.1, by
          have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have hge₁ := (Finset.mem_filter.mp hj₁).2
        have hge₂ := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro r _
        have hi₀ := i₀.2; have hr := r.2
        refine ⟨⟨i₀.1 + r.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hge := (Finset.mem_filter.mp hj).2
        dsimp; omega
    rw [hbij, sum_fin_val_mul_two (K - i₀.1)]
    have hi₀ := i₀.2
    have hsub : K - i₀.1 - 1 = K - 1 - i₀.1 := by omega
    rw [hsub, Nat.mul_comm]
  rw [h1, h2]

-- tier: T1
private lemma add_sq_le_add_mul_add {a b d₁ d₂ E₁ E₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (ha : a ^ 2 ≤ d₁ * E₁) (hb : b ^ 2 ≤ d₂ * E₂) :
    (a + b) ^ 2 ≤ (d₁ + d₂) * (E₁ + E₂) := by
  have hprod : (a * b) ^ 2 ≤ (d₁ * E₂) * (d₂ * E₁) := by
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
      _ ≤ (d₁ * E₁) * (d₂ * E₂) := mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hd₁ hE₁)
      _ = (d₁ * E₂) * (d₂ * E₁) := by ring
  have cross_le : 2 * a * b ≤ d₁ * E₂ + d₂ * E₁ := by
    nlinarith [sq_nonneg (d₁ * E₂ - d₂ * E₁), sq_nonneg (a * b - d₁ * E₂), hprod,
      mul_nonneg hd₁ hE₂, mul_nonneg hd₂ hE₁]
  nlinarith

-- tier: T1
private lemma jensen_fin_mean_sq {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, w x) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, (w x) ^ 2 := by
  set M := (Fintype.card ι : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  set μ := M⁻¹ * ∑ x : ι, w x
  have hsum_w : ∑ x : ι, w x = M * μ := by dsimp [μ]; field_simp [hM_pos.ne']
  have hnn : 0 ≤ ∑ x : ι, (w x - μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ x : ι, (w x - μ) ^ 2) = (∑ x : ι, (w x) ^ 2) - M * μ ^ 2 := by
    have hterm : ∀ x : ι, (w x - μ) ^ 2 = (w x) ^ 2 - 2 * μ * w x + μ ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_w,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [M]; ring
  have hle : M * μ ^ 2 ≤ ∑ x : ι, (w x) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
  rwa [inv_mul_cancel_left₀ hM_pos.ne'] at hmul

/-- Pillowcase grid map `octGridPsi n A B` from `[-n, n]²` onto `OctSubVert n`. -/
private def octGridPsi (n : ℕ) (A B : ℤ) (hA : A.natAbs ≤ n) (hB : B.natAbs ≤ n) :
    OctSubVert n :=
  let a := A.natAbs
  let b := B.natAbs
  let sA : ℤ := if 0 ≤ A then 1 else -1
  let sB : ℤ := if 0 ≤ B then 1 else -1
  if hab : a + b ≤ n then
    mkOctVert n ((n : ℤ) - (a : ℤ) - (b : ℤ)) A B (by
      have ha_abs : |A| = (a : ℤ) := Int.abs_eq_natAbs A
      have hb_abs : |B| = (b : ℤ) := Int.abs_eq_natAbs B
      have hx_nn : 0 ≤ (n : ℤ) - (a : ℤ) - (b : ℤ) := by omega
      rw [abs_of_nonneg hx_nn, ha_abs, hb_abs]; omega)
  else
    mkOctVert n ((n : ℤ) - (a : ℤ) - (b : ℤ))
      (sA * ((n - b : ℕ) : ℤ)) (sB * ((n - a : ℕ) : ℤ)) (by
      have hsA : |sA| = 1 := by dsimp [sA]; split_ifs <;> norm_num
      have hsB : |sB| = 1 := by dsimp [sB]; split_ifs <;> norm_num
      have hx_neg : (n : ℤ) - (a : ℤ) - (b : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos hx_neg, abs_mul, abs_mul, hsA, hsB, one_mul, one_mul,
        Int.abs_natCast, Int.abs_natCast]
      omega)

-- tier: T1
private lemma octGridPsi_xyz (n : ℕ) (A B : ℤ) (hA : A.natAbs ≤ n) (hB : B.natAbs ≤ n) :
    octX (octGridPsi n A B hA hB) = (n : ℤ) - (A.natAbs : ℤ) - (B.natAbs : ℤ) ∧
    octY (octGridPsi n A B hA hB) =
      (if A.natAbs + B.natAbs ≤ n then A
       else (if 0 ≤ A then 1 else -1) * ((n - B.natAbs : ℕ) : ℤ)) ∧
    octZ (octGridPsi n A B hA hB) =
      (if A.natAbs + B.natAbs ≤ n then B
       else (if 0 ≤ B then 1 else -1) * ((n - A.natAbs : ℕ) : ℤ)) := by
  unfold octGridPsi
  dsimp only
  split_ifs with hab <;> exact tent_octXYZ_mkOctVert n _ _ _ _

-- tier: T1
private lemma octTri_up_xyz {n : ℕ} (hn : 2 ≤ n) (sX sY sZ : Bool) (u v : Fin n)
    (huv : u.1 + v.1 < n) (i : Fin 3) :
    let w := ![
      (u.1 + 1, v.1, n - 1 - u.1 - v.1),
      (u.1, v.1 + 1, n - 1 - u.1 - v.1),
      (u.1, v.1, n - 1 - u.1 - v.1 + 1)] i
    octX (octTri n hn ((sX, sY, sZ), (u, v)) i) = octSgn sX * (w.1 : ℤ) ∧
    octY (octTri n hn ((sX, sY, sZ), (u, v)) i) = octSgn sY * (w.2.1 : ℤ) ∧
    octZ (octTri n hn ((sX, sY, sZ), (u, v)) i) = octSgn sZ * (w.2.2 : ℤ) := by
  unfold octTri octUnsigned
  dsimp only
  simp only [huv, ↓reduceIte]
  exact tent_octXYZ_mkOctVert n _ _ _ _

/-- Bijective fundamental domain `OctFundIdx n` of `OctSubVert n` (`4 n² + 2` elements). -/
private inductive OctFundIdx (n : ℕ) : Type
  | intSq : Fin (2 * n - 1) × Fin (2 * n - 1) → OctFundIdx n
  | rimPosA : Fin n → OctFundIdx n
  | rimNegA : Fin n → OctFundIdx n
  | rimPosB : Fin n → OctFundIdx n
  | rimNegB : Fin n → OctFundIdx n
  | poleNegX : OctFundIdx n
  deriving DecidableEq

private def octFundEquivSum (n : ℕ) :
    OctFundIdx n ≃
      (Fin (2 * n - 1) × Fin (2 * n - 1)) ⊕
        ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Unit) where
  toFun
    | .intSq p => Sum.inl p
    | .rimPosA k => Sum.inr (Sum.inl (Sum.inl k))
    | .rimNegA k => Sum.inr (Sum.inl (Sum.inr k))
    | .rimPosB k => Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))
    | .rimNegB k => Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))
    | .poleNegX => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl p => .intSq p
    | Sum.inr (Sum.inl (Sum.inl k)) => .rimPosA k
    | Sum.inr (Sum.inl (Sum.inr k)) => .rimNegA k
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl k))) => .rimPosB k
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr k))) => .rimNegB k
    | Sum.inr (Sum.inr (Sum.inr ())) => .poleNegX
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with p | ((k | k) | (k | k) | ⟨⟩) <;> rfl

private instance (n : ℕ) : Fintype (OctFundIdx n) :=
  Fintype.ofEquiv _ (octFundEquivSum n).symm

private def octFundCoord {n : ℕ} (hn : 2 ≤ n) : OctFundIdx n → ℤ × ℤ
  | .intSq (i, j) => ((i.1 : ℤ) - ((n - 1 : ℕ) : ℤ), (j.1 : ℤ) - ((n - 1 : ℕ) : ℤ))
  | .rimPosA k => ((n : ℤ), (k.1 : ℤ))
  | .rimNegA k => (-(n : ℤ), (k.1 : ℤ))
  | .rimPosB k => ((k.1 : ℤ), (n : ℤ))
  | .rimNegB k => ((k.1 : ℤ), -(n : ℤ))
  | .poleNegX =>
      let _ := hn
      ((n : ℤ), (n : ℤ))

private lemma octFundCoord_bounds {n : ℕ} (hn : 2 ≤ n) (u : OctFundIdx n) :
    (octFundCoord hn u).1.natAbs ≤ n ∧ (octFundCoord hn u).2.natAbs ≤ n := by
  cases u with
  | intSq p =>
    have := p.1.2; have := p.2.2
    dsimp [octFundCoord]; omega
  | rimPosA k => have := k.2; dsimp [octFundCoord]; omega
  | rimNegA k => have := k.2; dsimp [octFundCoord]; omega
  | rimPosB k => have := k.2; dsimp [octFundCoord]; omega
  | rimNegB k => have := k.2; dsimp [octFundCoord]; omega
  | poleNegX => dsimp [octFundCoord]; omega

private def octFundMap {n : ℕ} (hn : 2 ≤ n) (u : OctFundIdx n) : OctSubVert n :=
  octGridPsi n (octFundCoord hn u).1 (octFundCoord hn u).2
    (octFundCoord_bounds hn u).1 (octFundCoord_bounds hn u).2

-- tier: T2
private lemma octFundMap_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (octFundMap hn) := by
  have hcard_eq : Fintype.card (OctFundIdx n) = Fintype.card (OctSubVert n) := by
    rw [Fintype.card_congr (octFundEquivSum n), (octSub_card_and_incTri hn).1]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    zify [show 1 ≤ 2 * n by omega]
    ring
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard_eq⟩
  -- Coordinate characterization of each constructor of `OctFundIdx n`:
  have hint_spec : ∀ p : Fin (2 * n - 1) × Fin (2 * n - 1),
      let q := octFundMap hn (.intSq p)
      let A : ℤ := (p.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
      let B : ℤ := (p.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
      (0 < octX q ∨ (octY q ≠ 0 ∧ octZ q ≠ 0)) ∧
      (if 0 ≤ octX q then octY q = A ∧ octZ q = B
       else A.natAbs = n - (octZ q).natAbs ∧ B.natAbs = n - (octY q).natAbs ∧
         (0 ≤ A ↔ 0 < octY q) ∧ (0 ≤ B ↔ 0 < octZ q)) := by
    rintro ⟨i, j⟩
    have hi := i.2; have hj := j.2
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n ((i.1 : ℤ) - ((n - 1 : ℕ) : ℤ))
      ((j.1 : ℤ) - ((n - 1 : ℕ) : ℤ))
      (octFundCoord_bounds hn (.intSq (i, j))).1 (octFundCoord_bounds hn (.intSq (i, j))).2
    change octX (octFundMap hn (.intSq (i, j))) = _ at hx
    change octY (octFundMap hn (.intSq (i, j))) = _ at hy
    change octZ (octFundMap hn (.intSq (i, j))) = _ at hz
    set A : ℤ := (i.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    set B : ℤ := (j.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    have ha_lt : A.natAbs ≤ n - 1 := by omega
    have hb_lt : B.natAbs ≤ n - 1 := by omega
    by_cases hab : A.natAbs + B.natAbs ≤ n
    · have hx_nn : 0 ≤ octX (octFundMap hn (.intSq (i, j))) := by rw [hx]; omega
      simp only [hab, ↓reduceIte] at hy hz
      simp only [hx_nn, ↓reduceIte, hy, hz, and_self, and_true]
      by_cases hx_pos : 0 < octX (octFundMap hn (.intSq (i, j)))
      · exact Or.inl hx_pos
      · right
        rw [hx] at hx_pos
        exact ⟨by omega, by omega⟩
    · have hx_neg : ¬ 0 ≤ octX (octFundMap hn (.intSq (i, j))) := by rw [hx]; omega
      simp only [hab, ↓reduceIte] at hy hz
      simp only [hx_neg, ↓reduceIte]
      have hy_nz : octY (octFundMap hn (.intSq (i, j))) ≠ 0 := by
        rw [hy]; split_ifs <;> simp <;> omega
      have hz_nz : octZ (octFundMap hn (.intSq (i, j))) ≠ 0 := by
        rw [hz]; split_ifs <;> simp <;> omega
      refine ⟨Or.inr ⟨hy_nz, hz_nz⟩, ?_, ?_, ?_, ?_⟩
      · rw [hz]; split_ifs <;> simp <;> omega
      · rw [hy]; split_ifs <;> simp <;> omega
      · rw [hy]; by_cases hA0 : 0 ≤ A
        · simp [hA0]; omega
        · simp [hA0]
      · rw [hz]; by_cases hB0 : 0 ≤ B
        · simp [hB0]; omega
        · simp [hB0]
  have hrim_pA : ∀ k : Fin n,
      octX (octFundMap hn (.rimPosA k)) = -(k.1 : ℤ) ∧
      octY (octFundMap hn (.rimPosA k)) = ((n - k.1 : ℕ) : ℤ) ∧
      octZ (octFundMap hn (.rimPosA k)) = 0 := by
    intro k; have hk := k.2
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n (n : ℤ) (k.1 : ℤ)
      (octFundCoord_bounds hn (.rimPosA k)).1 (octFundCoord_bounds hn (.rimPosA k)).2
    change octX (octFundMap hn (.rimPosA k)) = _ at hx
    change octY (octFundMap hn (.rimPosA k)) = _ at hy
    change octZ (octFundMap hn (.rimPosA k)) = _ at hz
    rw [hx, hy, hz]
    refine ⟨by omega, ?_, ?_⟩ <;> (split_ifs <;> simp <;> omega)
  have hrim_nA : ∀ k : Fin n,
      octX (octFundMap hn (.rimNegA k)) = -(k.1 : ℤ) ∧
      octY (octFundMap hn (.rimNegA k)) = -((n - k.1 : ℕ) : ℤ) ∧
      octZ (octFundMap hn (.rimNegA k)) = 0 := by
    intro k; have hk := k.2
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n (-(n : ℤ)) (k.1 : ℤ)
      (octFundCoord_bounds hn (.rimNegA k)).1 (octFundCoord_bounds hn (.rimNegA k)).2
    change octX (octFundMap hn (.rimNegA k)) = _ at hx
    change octY (octFundMap hn (.rimNegA k)) = _ at hy
    change octZ (octFundMap hn (.rimNegA k)) = _ at hz
    rw [hx, hy, hz]
    refine ⟨by omega, ?_, ?_⟩ <;> (split_ifs <;> simp <;> omega)
  have hrim_pB : ∀ k : Fin n,
      octX (octFundMap hn (.rimPosB k)) = -(k.1 : ℤ) ∧
      octY (octFundMap hn (.rimPosB k)) = 0 ∧
      octZ (octFundMap hn (.rimPosB k)) = ((n - k.1 : ℕ) : ℤ) := by
    intro k; have hk := k.2
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n (k.1 : ℤ) (n : ℤ)
      (octFundCoord_bounds hn (.rimPosB k)).1 (octFundCoord_bounds hn (.rimPosB k)).2
    change octX (octFundMap hn (.rimPosB k)) = _ at hx
    change octY (octFundMap hn (.rimPosB k)) = _ at hy
    change octZ (octFundMap hn (.rimPosB k)) = _ at hz
    rw [hx, hy, hz]
    refine ⟨by omega, ?_, ?_⟩ <;> (split_ifs <;> simp <;> omega)
  have hrim_nB : ∀ k : Fin n,
      octX (octFundMap hn (.rimNegB k)) = -(k.1 : ℤ) ∧
      octY (octFundMap hn (.rimNegB k)) = 0 ∧
      octZ (octFundMap hn (.rimNegB k)) = -((n - k.1 : ℕ) : ℤ) := by
    intro k; have hk := k.2
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n (k.1 : ℤ) (-(n : ℤ))
      (octFundCoord_bounds hn (.rimNegB k)).1 (octFundCoord_bounds hn (.rimNegB k)).2
    change octX (octFundMap hn (.rimNegB k)) = _ at hx
    change octY (octFundMap hn (.rimNegB k)) = _ at hy
    change octZ (octFundMap hn (.rimNegB k)) = _ at hz
    rw [hx, hy, hz]
    refine ⟨by omega, ?_, ?_⟩ <;> (split_ifs <;> simp <;> omega)
  have hpole_spec :
      octX (octFundMap hn .poleNegX) = -(n : ℤ) ∧
      octY (octFundMap hn .poleNegX) = 0 ∧
      octZ (octFundMap hn .poleNegX) = 0 := by
    obtain ⟨hx, hy, hz⟩ := octGridPsi_xyz n (n : ℤ) (n : ℤ)
      (octFundCoord_bounds hn .poleNegX).1 (octFundCoord_bounds hn .poleNegX).2
    change octX (octFundMap hn .poleNegX) = _ at hx
    change octY (octFundMap hn .poleNegX) = _ at hy
    change octZ (octFundMap hn .poleNegX) = _ at hz
    rw [hx, hy, hz]
    have hnot2 : ¬ (n + n ≤ n) := by omega
    exact ⟨by omega, by simp [hnot2], by simp [hnot2]⟩
  -- Tag function `(0..5)` separating the 6 constructors via `(octX, octY, octZ)`:
  let regionTag (q : OctSubVert n) : ℕ :=
    if 0 < octX q ∨ (octY q ≠ 0 ∧ octZ q ≠ 0) then 0
    else if octZ q = 0 ∧ 0 < octY q then 1
    else if octZ q = 0 ∧ octY q < 0 then 2
    else if octY q = 0 ∧ 0 < octZ q then 3
    else if octY q = 0 ∧ octZ q < 0 then 4
    else 5
  have htag_val : ∀ u : OctFundIdx n,
      regionTag (octFundMap hn u) = match u with
        | .intSq _ => 0 | .rimPosA _ => 1 | .rimNegA _ => 2
        | .rimPosB _ => 3 | .rimNegB _ => 4 | .poleNegX => 5 := by
    intro u
    cases u with
    | intSq p =>
      have hs := (hint_spec p).1
      dsimp only [regionTag]; simp only [hs, ↓reduceIte]
    | rimPosA k =>
      obtain ⟨hx, hy, hz⟩ := hrim_pA k; have hk := k.2
      dsimp [regionTag]; rw [hx, hy, hz]; split_ifs <;> omega
    | rimNegA k =>
      obtain ⟨hx, hy, hz⟩ := hrim_nA k; have hk := k.2
      dsimp [regionTag]; rw [hx, hy, hz]; split_ifs <;> omega
    | rimPosB k =>
      obtain ⟨hx, hy, hz⟩ := hrim_pB k; have hk := k.2
      dsimp [regionTag]; rw [hx, hy, hz]; split_ifs <;> omega
    | rimNegB k =>
      obtain ⟨hx, hy, hz⟩ := hrim_nB k; have hk := k.2
      dsimp [regionTag]; rw [hx, hy, hz]; split_ifs <;> omega
    | poleNegX =>
      obtain ⟨hx, hy, hz⟩ := hpole_spec
      dsimp [regionTag]; rw [hx, hy, hz]; split_ifs <;> omega
  intro u₁ u₂ heq
  have hreg := ((htag_val u₁).symm.trans (congrArg regionTag heq)).trans (htag_val u₂)
  cases u₁ <;> cases u₂ <;> try (dsimp at hreg; omega)
  · rename_i p₁ p₂
    have hs₁ := (hint_spec p₁).2
    have hs₂ := (hint_spec p₂).2
    rw [heq] at hs₁
    have hp1 := p₁.1.2; have hp2 := p₁.2.2; have hq1 := p₂.1.2; have hq2 := p₂.2.2
    by_cases hx0 : 0 ≤ octX (octFundMap hn (.intSq p₂))
    · simp only [hx0, ↓reduceIte] at hs₁ hs₂
      exact congrArg OctFundIdx.intSq
        (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · simp only [hx0, ↓reduceIte] at hs₁ hs₂
      have hA_eq : (p₁.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ) = (p₂.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ) := by
        have habs : ((p₁.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs =
            ((p₂.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs := hs₁.1.trans hs₂.1.symm
        have hsgn : (0 ≤ (p₁.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ)) ↔
            (0 ≤ (p₂.1.1 : ℤ) - ((n - 1 : ℕ) : ℤ)) := hs₁.2.2.1.trans hs₂.2.2.1.symm
        omega
      have hB_eq : (p₁.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ) = (p₂.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ) := by
        have habs : ((p₁.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs =
            ((p₂.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs := hs₁.2.1.trans hs₂.2.1.symm
        have hsgn : (0 ≤ (p₁.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ)) ↔
            (0 ≤ (p₂.2.1 : ℤ) - ((n - 1 : ℕ) : ℤ)) := hs₁.2.2.2.trans hs₂.2.2.2.symm
        omega
      exact congrArg OctFundIdx.intSq
        (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rename_i k₁ k₂
    have hx := ((hrim_pA k₁).1.symm.trans (congrArg octX heq)).trans (hrim_pA k₂).1
    exact congrArg OctFundIdx.rimPosA (Fin.ext (by omega))
  · rename_i k₁ k₂
    have hx := ((hrim_nA k₁).1.symm.trans (congrArg octX heq)).trans (hrim_nA k₂).1
    exact congrArg OctFundIdx.rimNegA (Fin.ext (by omega))
  · rename_i k₁ k₂
    have hx := ((hrim_pB k₁).1.symm.trans (congrArg octX heq)).trans (hrim_pB k₂).1
    exact congrArg OctFundIdx.rimPosB (Fin.ext (by omega))
  · rename_i k₁ k₂
    have hx := ((hrim_nB k₁).1.symm.trans (congrArg octX heq)).trans (hrim_nB k₂).1
    exact congrArg OctFundIdx.rimNegB (Fin.ext (by omega))
  · rfl

-- tier: T1
private lemma octSgn_mul_nat_props (s : Bool) (m : ℕ) :
    (octSgn s * (m : ℤ)).natAbs = m ∧
    (1 ≤ m → ((if 0 ≤ octSgn s * (m : ℤ) then (1 : ℤ) else -1) = octSgn s)) := by
  cases s
  · simp [octSgn]; omega
  · simp [octSgn]

private lemma tent_vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma tent_vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

-- tier: T2
private lemma octGridPsi_pos_step_A {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) (ha : a < n) (hb : b ≤ n)
    (sY sZ : Bool)
    (hA : (octSgn sY * (a : ℤ)).natAbs ≤ n)
    (hA1 : (octSgn sY * ((a + 1 : ℕ) : ℤ)).natAbs ≤ n)
    (hB : (octSgn sZ * (b : ℤ)).natAbs ≤ n) :
    ∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧
      octTri n hn t i = octGridPsi n (octSgn sY * (a : ℤ)) (octSgn sZ * (b : ℤ)) hA hB ∧
      octTri n hn t j =
        octGridPsi n (octSgn sY * ((a + 1 : ℕ) : ℤ)) (octSgn sZ * (b : ℤ)) hA1 hB := by
  have ha_nat := (octSgn_mul_nat_props sY a).1
  have ha1_nat := (octSgn_mul_nat_props sY (a + 1)).1
  have hb_nat := (octSgn_mul_nat_props sZ b).1
  have hs1 : octSgn true = 1 := rfl
  have hs0 : octSgn false = -1 := rfl
  by_cases hab : a + b < n
  · have huv_lt : (n - 1 - a - b) + a < n := by omega
    let t : OctSubTri n := ((true, sY, sZ), (⟨n - 1 - a - b, by omega⟩, ⟨a, ha⟩))
    refine ⟨t, 0, 1, by decide, ?_, ?_⟩
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn true sY sZ ⟨n - 1 - a - b, by omega⟩ ⟨a, ha⟩ huv_lt 0
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB
      have hle_ab : (octSgn sY * (a : ℤ)).natAbs + (octSgn sZ * (b : ℤ)).natAbs ≤ n := by omega
      simp only [hle_ab, ↓reduceIte] at py pz
      dsimp only [Matrix.cons_val_zero] at tx ty tz
      exact tent_octVert_ext (by rw [tx, px, hs1, ha_nat, hb_nat]; omega)
        (by rw [ty, py])
        (by rw [tz, pz, show n - 1 - (n - 1 - a - b) - a = b by omega])
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn true sY sZ ⟨n - 1 - a - b, by omega⟩ ⟨a, ha⟩ huv_lt 1
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA1 hB
      have hle_ab1 :
          (octSgn sY * ((a + 1 : ℕ) : ℤ)).natAbs + (octSgn sZ * (b : ℤ)).natAbs ≤ n := by omega
      simp only [hle_ab1, ↓reduceIte] at py pz
      dsimp only [tent_vec3_one] at tx ty tz
      exact tent_octVert_ext (by rw [tx, px, hs1, ha1_nat, hb_nat]; omega)
        (by rw [ty, py])
        (by rw [tz, pz, show n - 1 - (n - 1 - a - b) - a = b by omega])
  · have hge : n ≤ a + b := Nat.le_of_not_lt hab
    have huv_lt : (a + b - n) + (n - b) < n := by omega
    let t : OctSubTri n :=
      ((false, sY, sZ), (⟨a + b - n, by omega⟩, ⟨n - b, by omega⟩))
    refine ⟨t, 2, 0, by decide, ?_, ?_⟩
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn false sY sZ ⟨a + b - n, by omega⟩ ⟨n - b, by omega⟩ huv_lt 2
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB
      dsimp only [tent_vec3_two] at tx ty tz
      apply tent_octVert_ext
      · rw [tx, px, hs0, ha_nat, hb_nat]; omega
      · rw [ty, py, ha_nat, hb_nat]
        by_cases hle_ab : a + b ≤ n
        · simp only [hle_ab, ↓reduceIte, show n - b = a by omega]
        · simp only [hle_ab, ↓reduceIte, (octSgn_mul_nat_props sY a).2 (by omega)]
      · rw [tz, pz, ha_nat, hb_nat,
          show n - 1 - (a + b - n) - (n - b) + 1 = n - a by omega]
        by_cases hle_ab : a + b ≤ n
        · simp only [hle_ab, ↓reduceIte, show n - a = b by omega]
        · simp only [hle_ab, ↓reduceIte, (octSgn_mul_nat_props sZ b).2 (by omega)]
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn false sY sZ ⟨a + b - n, by omega⟩ ⟨n - b, by omega⟩ huv_lt 0
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA1 hB
      have hnot1 : ¬ (a + 1) + b ≤ n := by omega
      dsimp only [Matrix.cons_val_zero] at tx ty tz
      apply tent_octVert_ext
      · rw [tx, px, hs0, ha1_nat, hb_nat]; omega
      · rw [ty, py, ha1_nat, hb_nat]
        simp only [hnot1, ↓reduceIte, (octSgn_mul_nat_props sY (a + 1)).2 (by omega)]
      · rw [tz, pz, ha1_nat, hb_nat,
          show n - 1 - (a + b - n) - (n - b) = n - (a + 1) by omega]
        simp only [hnot1, ↓reduceIte, (octSgn_mul_nat_props sZ b).2 (by omega)]

-- tier: T2
private lemma octGridPsi_pos_step_B {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) (ha : a ≤ n) (_hb : b < n)
    (sY sZ : Bool)
    (hA : (octSgn sY * (a : ℤ)).natAbs ≤ n)
    (hB : (octSgn sZ * (b : ℤ)).natAbs ≤ n)
    (hB1 : (octSgn sZ * ((b + 1 : ℕ) : ℤ)).natAbs ≤ n) :
    ∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧
      octTri n hn t i = octGridPsi n (octSgn sY * (a : ℤ)) (octSgn sZ * (b : ℤ)) hA hB ∧
      octTri n hn t j =
        octGridPsi n (octSgn sY * (a : ℤ)) (octSgn sZ * ((b + 1 : ℕ) : ℤ)) hA hB1 := by
  have ha_nat := (octSgn_mul_nat_props sY a).1
  have hb_nat := (octSgn_mul_nat_props sZ b).1
  have hb1_nat := (octSgn_mul_nat_props sZ (b + 1)).1
  have hs1 : octSgn true = 1 := rfl
  have hs0 : octSgn false = -1 := rfl
  by_cases hab : a + b < n
  · have huv_lt : (n - 1 - a - b) + a < n := by omega
    let t : OctSubTri n := ((true, sY, sZ), (⟨n - 1 - a - b, by omega⟩, ⟨a, by omega⟩))
    refine ⟨t, 0, 2, by decide, ?_, ?_⟩
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn true sY sZ ⟨n - 1 - a - b, by omega⟩ ⟨a, by omega⟩ huv_lt 0
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB
      have hle_ab : (octSgn sY * (a : ℤ)).natAbs + (octSgn sZ * (b : ℤ)).natAbs ≤ n := by omega
      simp only [hle_ab, ↓reduceIte] at py pz
      dsimp only [Matrix.cons_val_zero] at tx ty tz
      exact tent_octVert_ext (by rw [tx, px, hs1, ha_nat, hb_nat]; omega)
        (by rw [ty, py])
        (by rw [tz, pz, show n - 1 - (n - 1 - a - b) - a = b by omega])
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn true sY sZ ⟨n - 1 - a - b, by omega⟩ ⟨a, by omega⟩ huv_lt 2
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB1
      have hle_ab1 :
          (octSgn sY * (a : ℤ)).natAbs + (octSgn sZ * ((b + 1 : ℕ) : ℤ)).natAbs ≤ n := by omega
      simp only [hle_ab1, ↓reduceIte] at py pz
      dsimp only [tent_vec3_two] at tx ty tz
      exact tent_octVert_ext (by rw [tx, px, hs1, ha_nat, hb1_nat]; omega)
        (by rw [ty, py])
        (by rw [tz, pz, show n - 1 - (n - 1 - a - b) - a + 1 = b + 1 by omega])
  · have hge : n ≤ a + b := Nat.le_of_not_lt hab
    have huv_lt : (a + b - n) + (n - 1 - b) < n := by omega
    let t : OctSubTri n :=
      ((false, sY, sZ), (⟨a + b - n, by omega⟩, ⟨n - 1 - b, by omega⟩))
    refine ⟨t, 1, 0, by decide, ?_, ?_⟩
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn false sY sZ ⟨a + b - n, by omega⟩ ⟨n - 1 - b, by omega⟩ huv_lt 1
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB
      dsimp only [tent_vec3_one] at tx ty tz
      apply tent_octVert_ext
      · rw [tx, px, hs0, ha_nat, hb_nat]; omega
      · rw [ty, py, ha_nat, hb_nat, show n - 1 - b + 1 = n - b by omega]
        by_cases hle_ab : a + b ≤ n
        · simp only [hle_ab, ↓reduceIte, show n - b = a by omega]
        · simp only [hle_ab, ↓reduceIte, (octSgn_mul_nat_props sY a).2 (by omega)]
      · rw [tz, pz, ha_nat, hb_nat,
          show n - 1 - (a + b - n) - (n - 1 - b) = n - a by omega]
        by_cases hle_ab : a + b ≤ n
        · simp only [hle_ab, ↓reduceIte, show n - a = b by omega]
        · simp only [hle_ab, ↓reduceIte, (octSgn_mul_nat_props sZ b).2 (by omega)]
    · obtain ⟨tx, ty, tz⟩ :=
        octTri_up_xyz hn false sY sZ ⟨a + b - n, by omega⟩ ⟨n - 1 - b, by omega⟩ huv_lt 0
      obtain ⟨px, py, pz⟩ := octGridPsi_xyz n _ _ hA hB1
      have hnot1 : ¬ a + (b + 1) ≤ n := by omega
      dsimp only [Matrix.cons_val_zero] at tx ty tz
      apply tent_octVert_ext
      · rw [tx, px, hs0, ha_nat, hb1_nat]; omega
      · rw [ty, py, ha_nat, hb1_nat, show n - 1 - b = n - (b + 1) by omega]
        simp only [hnot1, ↓reduceIte, (octSgn_mul_nat_props sY a).2 (by omega)]
      · rw [tz, pz, ha_nat, hb1_nat,
          show n - 1 - (a + b - n) - (n - 1 - b) = n - a by omega]
        simp only [hnot1, ↓reduceIte, (octSgn_mul_nat_props sZ (b + 1)).2 (by omega)]

-- tier: T2
private lemma octGridPsi_adj_step {n : ℕ} (hn : 2 ≤ n) :
    (∀ (A B : ℤ) (hA : A.natAbs ≤ n) (hA1 : (A + 1).natAbs ≤ n) (hB : B.natAbs ≤ n),
      ∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧
        octTri n hn t i = octGridPsi n A B hA hB ∧
        octTri n hn t j = octGridPsi n (A + 1) B hA1 hB) ∧
    (∀ (A B : ℤ) (hA : A.natAbs ≤ n) (hB : B.natAbs ≤ n) (hB1 : (B + 1).natAbs ≤ n),
      ∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧
        octTri n hn t i = octGridPsi n A B hA hB ∧
        octTri n hn t j = octGridPsi n A (B + 1) hA hB1) := by
  have hpsi_ext : ∀ (A₁ B₁ A₂ B₂ : ℤ) hA₁ hB₁ hA₂ hB₂,
      A₁ = A₂ → B₁ = B₂ → octGridPsi n A₁ B₁ hA₁ hB₁ = octGridPsi n A₂ B₂ hA₂ hB₂ := by
    intro A₁ B₁ A₂ B₂ _ _ _ _ h1 h2; subst h1; subst h2; rfl
  refine ⟨?_, ?_⟩
  · intro A B hA hA1 hB
    set sZ : Bool := decide (0 ≤ B)
    have hB_eq : B = octSgn sZ * (B.natAbs : ℤ) := by
      by_cases h0 : 0 ≤ B <;>
        (simp only [sZ, h0, decide_true, decide_false, octSgn, Bool.false_eq_true, ↓reduceIte]
         omega)
    have hBs : (octSgn sZ * (B.natAbs : ℤ)).natAbs ≤ n := by
      rw [(octSgn_mul_nat_props sZ B.natAbs).1]; exact hB
    by_cases hA0 : 0 ≤ A
    · have ha : A.natAbs < n := by omega
      obtain ⟨t, i, j, hij, hi, hj⟩ := octGridPsi_pos_step_A hn A.natAbs B.natAbs ha hB true sZ
        (by rw [(octSgn_mul_nat_props true A.natAbs).1]; omega)
        (by rw [(octSgn_mul_nat_props true (A.natAbs + 1)).1]; omega) hBs
      refine ⟨t, i, j, hij,
        hi.trans (hpsi_ext _ _ _ _ _ _ _ _ (by dsimp [octSgn]; omega) hB_eq.symm),
        hj.trans (hpsi_ext _ _ _ _ _ _ _ _ (by dsimp [octSgn]; omega) hB_eq.symm)⟩
    · set a := (A + 1).natAbs
      have ha : a < n := by omega
      obtain ⟨t, i, j, hij, hi, hj⟩ := octGridPsi_pos_step_A hn a B.natAbs ha hB false sZ
        (by rw [(octSgn_mul_nat_props false a).1]; omega)
        (by rw [(octSgn_mul_nat_props false (a + 1)).1]; omega) hBs
      refine ⟨t, j, i, hij.symm,
        hj.trans (hpsi_ext _ _ _ _ _ _ _ _ (by dsimp [a, octSgn]; omega) hB_eq.symm),
        hi.trans (hpsi_ext _ _ _ _ _ _ _ _ (by dsimp [a, octSgn]; omega) hB_eq.symm)⟩
  · intro A B hA hB hB1
    set sY : Bool := decide (0 ≤ A)
    have hA_eq : A = octSgn sY * (A.natAbs : ℤ) := by
      by_cases h0 : 0 ≤ A <;>
        (simp only [sY, h0, decide_true, decide_false, octSgn, Bool.false_eq_true, ↓reduceIte]
         omega)
    have hAs : (octSgn sY * (A.natAbs : ℤ)).natAbs ≤ n := by
      rw [(octSgn_mul_nat_props sY A.natAbs).1]; exact hA
    by_cases hB0 : 0 ≤ B
    · have hb : B.natAbs < n := by omega
      obtain ⟨t, i, j, hij, hi, hj⟩ := octGridPsi_pos_step_B hn A.natAbs B.natAbs hA hb sY true
        hAs (by rw [(octSgn_mul_nat_props true B.natAbs).1]; omega)
        (by rw [(octSgn_mul_nat_props true (B.natAbs + 1)).1]; omega)
      refine ⟨t, i, j, hij,
        hi.trans (hpsi_ext _ _ _ _ _ _ _ _ hA_eq.symm (by dsimp [octSgn]; omega)),
        hj.trans (hpsi_ext _ _ _ _ _ _ _ _ hA_eq.symm (by dsimp [octSgn]; omega))⟩
    · set b := (B + 1).natAbs
      have hb : b < n := by omega
      obtain ⟨t, i, j, hij, hi, hj⟩ := octGridPsi_pos_step_B hn A.natAbs b hA hb sY false
        hAs (by rw [(octSgn_mul_nat_props false b).1]; omega)
        (by rw [(octSgn_mul_nat_props false (b + 1)).1]; omega)
      refine ⟨t, j, i, hij.symm,
        hj.trans (hpsi_ext _ _ _ _ _ _ _ _ hA_eq.symm (by dsimp [b, octSgn]; omega)),
        hi.trans (hpsi_ext _ _ _ _ _ _ _ _ hA_eq.symm (by dsimp [b, octSgn]; omega))⟩

/-- Disjoint edge index type `TentCongEdgeIdx n s`: interior horizontal/vertical grid edges,
four half-rim transition families, the `(-n, 0, 0)` pole edge, and the `3 s` tentacle path edges. -/
private inductive TentCongEdgeIdx (n s : ℕ) : Type
  | intH : Fin (2 * n - 2) × Fin (2 * n - 1) → TentCongEdgeIdx n s
  | intV : Fin (2 * n - 1) × Fin (2 * n - 2) → TentCongEdgeIdx n s
  | rimPA : Fin n → TentCongEdgeIdx n s
  | rimNA : Fin n → TentCongEdgeIdx n s
  | rimPB : Fin n → TentCongEdgeIdx n s
  | rimNB : Fin n → TentCongEdgeIdx n s
  | poleE : TentCongEdgeIdx n s
  | tentE : Fin s × Fin 3 → TentCongEdgeIdx n s
  deriving DecidableEq

private def tentCongEdgeEquivSum (n s : ℕ) :
    TentCongEdgeIdx n s ≃
      ((Fin (2 * n - 2) × Fin (2 * n - 1)) ⊕ (Fin (2 * n - 1) × Fin (2 * n - 2))) ⊕
      (((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ (Unit ⊕ (Fin s × Fin 3))) where
  toFun
    | .intH p => Sum.inl (Sum.inl p)
    | .intV p => Sum.inl (Sum.inr p)
    | .rimPA k => Sum.inr (Sum.inl (Sum.inl (Sum.inl k)))
    | .rimNA k => Sum.inr (Sum.inl (Sum.inl (Sum.inr k)))
    | .rimPB k => Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
    | .rimNB k => Sum.inr (Sum.inl (Sum.inr (Sum.inr k)))
    | .poleE => Sum.inr (Sum.inr (Sum.inl ()))
    | .tentE p => Sum.inr (Sum.inr (Sum.inr p))
  invFun
    | Sum.inl (Sum.inl p) => .intH p
    | Sum.inl (Sum.inr p) => .intV p
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl k))) => .rimPA k
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr k))) => .rimNA k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl k))) => .rimPB k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr k))) => .rimNB k
    | Sum.inr (Sum.inr (Sum.inl ())) => .poleE
    | Sum.inr (Sum.inr (Sum.inr p)) => .tentE p
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with (p | p) | (((k | k) | (k | k)) | (⟨⟩ | p)) <;> rfl

private instance (n s : ℕ) : Fintype (TentCongEdgeIdx n s) :=
  Fintype.ofEquiv _ (tentCongEdgeEquivSum n s).symm

private def tentCongPair {n s : ℕ} (hn : 2 ≤ n) :
    TentCongEdgeIdx n s → TentacleVert n s × TentacleVert n s
  | .intH (i, j) =>
      (Sum.inl (octFundMap hn (.intSq (⟨i.1, by omega⟩, j))),
       Sum.inl (octFundMap hn (.intSq (⟨i.1 + 1, by omega⟩, j))))
  | .intV (i, j) =>
      (Sum.inl (octFundMap hn (.intSq (i, ⟨j.1, by omega⟩))),
       Sum.inl (octFundMap hn (.intSq (i, ⟨j.1 + 1, by omega⟩))))
  | .rimPA k =>
      (Sum.inl (octFundMap hn (.intSq (⟨2 * n - 2, by omega⟩, ⟨n - 1 + k.1, by omega⟩))),
       Sum.inl (octFundMap hn (.rimPosA k)))
  | .rimNA k =>
      (Sum.inl (octFundMap hn (.rimNegA k)),
       Sum.inl (octFundMap hn (.intSq (⟨0, by omega⟩, ⟨n - 1 + k.1, by omega⟩))))
  | .rimPB k =>
      (Sum.inl (octFundMap hn (.intSq (⟨n - 1 + k.1, by omega⟩, ⟨2 * n - 2, by omega⟩))),
       Sum.inl (octFundMap hn (.rimPosB k)))
  | .rimNB k =>
      (Sum.inl (octFundMap hn (.rimNegB k)),
       Sum.inl (octFundMap hn (.intSq (⟨n - 1 + k.1, by omega⟩, ⟨0, by omega⟩))))
  | .poleE =>
      (Sum.inl (octFundMap hn (.rimPosA ⟨n - 1, by omega⟩)),
       Sum.inl (octFundMap hn .poleNegX))
  | .tentE (m, j) =>
      (tentacleEmbedVert n s hn (⟨m.1, by omega⟩, j),
       tentacleEmbedVert n s hn (⟨m.1 + 1, by omega⟩, j))

-- tier: T2
private lemma tentCongSym2_inj_and_adj {n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Function.Injective (fun idx : TentCongEdgeIdx n s ↦
      s((tentCongPair hn idx).1, (tentCongPair hn idx).2)) ∧
    (∀ idx : TentCongEdgeIdx n s,
      ∃ (t : TentacleTri n s hn) (i j : Fin 3), i ≠ j ∧
        tentacleTri n s hs hn t i = (tentCongPair hn idx).1 ∧
        tentacleTri n s hs hn t j = (tentCongPair hn idx).2) := by
  have hL : 3 ≤ s + 1 := by omega
  have hbij_fund := octFundMap_bijective hn
  let invV : TentacleVert n s → OctFundIdx n ⊕ (Fin s × Fin 3)
    | Sum.inl q => Sum.inl (Function.surjInv hbij_fund.2 q)
    | Sum.inr p => Sum.inr p
  have hinvV_fund : ∀ u : OctFundIdx n, invV (Sum.inl (octFundMap hn u)) = Sum.inl u := fun u ↦
    congrArg Sum.inl (hbij_fund.1 (Function.surjInv_eq hbij_fund.2 (octFundMap hn u)))
  -- Edge class tag `(0..7)` invariant under `Sym2` swap:
  let pairTag (u v : OctFundIdx n ⊕ (Fin s × Fin 3)) : ℕ :=
    match u, v with
    | Sum.inl (.intSq p₁), Sum.inl (.intSq p₂) => if p₁.2 = p₂.2 then 0 else 1
    | Sum.inl (.rimPosA _), Sum.inl .poleNegX => 6
    | Sum.inl .poleNegX, Sum.inl (.rimPosA _) => 6
    | Sum.inl (.rimPosA _), Sum.inl _ => 2
    | Sum.inl _, Sum.inl (.rimPosA _) => 2
    | Sum.inl (.rimNegA _), Sum.inl _ => 3
    | Sum.inl _, Sum.inl (.rimNegA _) => 3
    | Sum.inl (.rimPosB _), Sum.inl _ => 4
    | Sum.inl _, Sum.inl (.rimPosB _) => 4
    | Sum.inl (.rimNegB _), Sum.inl _ => 5
    | Sum.inl _, Sum.inl (.rimNegB _) => 5
    | _, _ => 7
  have hpairTag_symm : ∀ u v, pairTag u v = pairTag v u := by
    rintro (u | u) (v | v)
    · cases u <;> cases v <;> simp [pairTag, eq_comm]
    · cases u <;> rfl
    · cases v <;> rfl
    · rfl
  let symTag : Sym2 (TentacleVert n s) → ℕ :=
    Sym2.lift ⟨fun a b ↦ pairTag (invV a) (invV b), fun a b ↦ hpairTag_symm _ _⟩
  have hsymTag_val : ∀ idx : TentCongEdgeIdx n s,
      symTag s((tentCongPair hn idx).1, (tentCongPair hn idx).2) =
        match idx with
        | .intH _ => 0 | .intV _ => 1 | .rimPA _ => 2 | .rimNA _ => 3
        | .rimPB _ => 4 | .rimNB _ => 5 | .poleE => 6 | .tentE _ => 7 := by
    intro idx
    cases idx with
    | intH p => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]; simp [pairTag]
    | intV p =>
      dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
      have hne : (⟨p.2.1, by omega⟩ : Fin (2 * n - 1)) ≠ ⟨p.2.1 + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [pairTag, hne]
    | rimPA k => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
    | rimNA k => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
    | rimPB k => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
    | rimNB k => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
    | poleE => dsimp [symTag, tentCongPair]; rw [hinvV_fund, hinvV_fund]
    | tentE p =>
      dsimp [symTag, tentCongPair]
      have hr : tentacleEmbedVert n s hn (⟨p.1.1 + 1, by omega⟩, p.2) = Sum.inr p := rfl
      rw [hr]
      rcases tentacleEmbedVert n s hn (⟨p.1.1, by omega⟩, p.2) with u0 | _
      · cases invV (Sum.inl u0) with
        | inl u1 => cases u1 <;> rfl
        | inr _ => rfl
      · rfl
  have hinj : Function.Injective (fun idx : TentCongEdgeIdx n s ↦
      s((tentCongPair hn idx).1, (tentCongPair hn idx).2)) := by
    intro idx₁ idx₂ heq
    have htag := ((hsymTag_val idx₁).symm.trans (congrArg symTag heq)).trans (hsymTag_val idx₂)
    have hinj_f : ∀ {u₁ u₂ : OctFundIdx n},
        (Sum.inl (octFundMap hn u₁) : TentacleVert n s) = Sum.inl (octFundMap hn u₂) → u₁ = u₂ :=
      fun h ↦ hbij_fund.1 (Sum.inl.inj h)
    cases idx₁ <;> cases idx₂ <;> try (dsimp at htag; omega)
    · rename_i p₁ p₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := hinj_f h1; have e2 := hinj_f h2
        injection e1 with ep1; injection ep1 with ei1 ej1
        have vi1 := congrArg Fin.val ei1; dsimp at vi1
        exact congrArg TentCongEdgeIdx.intH (Prod.ext (Fin.ext vi1) ej1)
      · exfalso
        have e1 := hinj_f h1; have e2 := hinj_f h2
        injection e1 with ep1; injection ep1 with ei1 _
        injection e2 with ep2; injection ep2 with ei2 _
        have v1 := congrArg Fin.val ei1; have v2 := congrArg Fin.val ei2
        dsimp at v1 v2; omega
    · rename_i p₁ p₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := hinj_f h1; have e2 := hinj_f h2
        injection e1 with ep1; injection ep1 with ei1 ej1
        have vj1 := congrArg Fin.val ej1; dsimp at vj1
        exact congrArg TentCongEdgeIdx.intV (Prod.ext ei1 (Fin.ext vj1))
      · exfalso
        have e1 := hinj_f h1; have e2 := hinj_f h2
        injection e1 with ep1; injection ep1 with _ ej1
        injection e2 with ep2; injection ep2 with _ ej2
        have v1 := congrArg Fin.val ej1; have v2 := congrArg Fin.val ej2
        dsimp at v1 v2; omega
    · rename_i k₁ k₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · injection (hinj_f h2) with hk; exact congrArg TentCongEdgeIdx.rimPA hk
      · exfalso; cases (hinj_f h1)
    · rename_i k₁ k₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · injection (hinj_f h1) with hk; exact congrArg TentCongEdgeIdx.rimNA hk
      · exfalso; cases (hinj_f h2)
    · rename_i k₁ k₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · injection (hinj_f h2) with hk; exact congrArg TentCongEdgeIdx.rimPB hk
      · exfalso; cases (hinj_f h1)
    · rename_i k₁ k₂
      dsimp [tentCongPair] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · injection (hinj_f h1) with hk; exact congrArg TentCongEdgeIdx.rimNB hk
      · exfalso; cases (hinj_f h2)
    · rfl
    · rename_i p₁ p₂
      dsimp [tentCongPair] at heq
      have hemb_inj := (tentacle_combinatorial_props hs hn).1
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have hp := hemb_inj h2
        have hm := congrArg (fun x : AntiprismVert (s + 1) ↦ x.1.1) hp
        have hj := congrArg Prod.snd hp
        dsimp at hm hj
        exact congrArg TentCongEdgeIdx.tentE (Prod.ext (Fin.ext (by omega)) hj)
      · exfalso
        have hp1 := hemb_inj h1; have hp2 := hemb_inj h2
        have hm1 := congrArg (fun x : AntiprismVert (s + 1) ↦ x.1.1) hp1
        have hm2 := congrArg (fun x : AntiprismVert (s + 1) ↦ x.1.1) hp2
        dsimp at hm1 hm2; omega
  -- Lift every `OctSubTri` edge into `TentacleTri` (`octSpliceTri` uses its twin in `OctSubTri`):
  have hoct_to_tent : ∀ {q₁ q₂ : OctSubVert n},
      (∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧
        octTri n hn t i = q₁ ∧ octTri n hn t j = q₂) →
      ∃ (t : TentacleTri n s hn) (i j : Fin 3), i ≠ j ∧
        tentacleTri n s hs hn t i = Sum.inl q₁ ∧
        tentacleTri n s hs hn t j = Sum.inl q₂ := by
    rintro q₁ q₂ ⟨t, i, j, hij, hi, hj⟩
    by_cases hsp : t = octSpliceTri n hn
    · obtain ⟨t', i', j', ht'_ne, hi', hj'⟩ := (octSub_tri_combinatorics hn).2.2.2 t i j hij
      exact ⟨Sum.inl ⟨t', hsp ▸ ht'_ne⟩, i', j',
        fun h ↦ ((octSub_tri_combinatorics hn).1 t).ne hij
          (hi'.symm.trans ((congrArg _ h).trans hj')),
        congrArg Sum.inl (hi'.trans hi), congrArg Sum.inl (hj'.trans hj)⟩
    · exact ⟨Sum.inl ⟨t, hsp⟩, i, j, hij, congrArg Sum.inl hi, congrArg Sum.inl hj⟩
  obtain ⟨hstep_A, hstep_B⟩ := octGridPsi_adj_step hn
  have hpsi_congr : ∀ {A₁ B₁ A₂ B₂ : ℤ} {hA₁ hB₁ hA₂ hB₂},
      A₁ = A₂ → B₁ = B₂ → octGridPsi n A₁ B₁ hA₁ hB₁ = octGridPsi n A₂ B₂ hA₂ hB₂ := by
    intro A₁ B₁ A₂ B₂ _ _ _ _ e1 e2; subst e1; subst e2; rfl
  refine ⟨hinj, fun idx ↦ ?_⟩
  cases idx with
  | intH p =>
    obtain ⟨i, j⟩ := p; have hi := i.2; have hj := j.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    set A := (i.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    set B := (j.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_A A B (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr rfl rfl), h2.trans (hpsi_congr (by dsimp [A]; omega) rfl)⟩
  | intV p =>
    obtain ⟨i, j⟩ := p; have hi := i.2; have hj := j.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    set A := (i.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    set B := (j.1 : ℤ) - ((n - 1 : ℕ) : ℤ)
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_B A B (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr rfl rfl), h2.trans (hpsi_congr rfl (by dsimp [B]; omega))⟩
  | rimPA k =>
    have hk := k.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_A ((n : ℤ) - 1) (k.1 : ℤ) (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr (by omega) (by omega)),
      h2.trans (hpsi_congr (by omega) rfl)⟩
  | rimNA k =>
    have hk := k.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_A (-(n : ℤ)) (k.1 : ℤ) (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr rfl rfl),
      h2.trans (hpsi_congr (by omega) (by omega))⟩
  | rimPB k =>
    have hk := k.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_B (k.1 : ℤ) ((n : ℤ) - 1) (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr (by omega) (by omega)),
      h2.trans (hpsi_congr rfl (by omega))⟩
  | rimNB k =>
    have hk := k.2
    dsimp [tentCongPair, octFundMap, octFundCoord]
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_B (k.1 : ℤ) (-(n : ℤ)) (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr rfl rfl),
      h2.trans (hpsi_congr (by omega) (by omega))⟩
  | poleE =>
    dsimp [tentCongPair, octFundMap, octFundCoord]
    obtain ⟨t, i₀, j₀, hij, h1, h2⟩ :=
      hstep_B (n : ℤ) ((n : ℤ) - 1) (by omega) (by omega) (by omega)
    exact hoct_to_tent ⟨t, i₀, j₀, hij,
      h1.trans (hpsi_congr rfl (by omega)),
      h2.trans (hpsi_congr rfl (by omega))⟩
  | tentE p =>
    obtain ⟨m, j⟩ := p
    refine ⟨Sum.inr ⟨Sum.inl (m, j, false), Sum.inl_ne_inr⟩, 0, 1, by decide, ?_, ?_⟩
    · dsimp [tentacleTri, antiprismTri, tentCongPair]
    · dsimp [tentacleTri, antiprismTri, tentCongPair]

-- tier: T2
private lemma grid2D_var_and_pt_bound {n : ℕ} (hn : 2 ≤ n)
    (g : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) :
    let K := 2 * n - 1
    let μ : ℝ := ((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g p.1 p.2
    let Eh_row (j : Fin K) : ℝ := chainEnergy1D (fun i : Fin K ↦ g i j)
    let Ev_col (i : Fin K) : ℝ := chainEnergy1D (fun j : Fin K ↦ g i j)
    let Eh := ∑ j : Fin K, Eh_row j
    let Ev := ∑ i : Fin K, Ev_col i
    (∑ p : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2) ≤
      ((5 / 3 : ℝ) * (n : ℝ) - 1 / 2) * ((n : ℝ) - 1) * (Eh + Ev) ∧
    (∀ (i₀ j₀ : Fin K) (Si Sj Mi : ℝ),
      (∑ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ)) = Si →
      (∑ j : Fin K, (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) = Sj →
      (∀ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) ≤ Mi) →
      (g i₀ j₀ - μ) ^ 2 ≤
        ((Si + Sj) / (K : ℝ)) * Eh_row j₀ + ((Mi * (K : ℝ) + Sj) / (K : ℝ) ^ 2) * Ev) ∧
    (∀ (val_rim : ℝ) (i₀ j₀ : Fin K) (e_sq : ℝ),
      (val_rim - g i₀ j₀) ^ 2 ≤ e_sq →
      (val_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + (K : ℝ)⁻¹ * Ev) ∧
      (val_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + (K : ℝ)⁻¹ * Eh)) := by
  intro K μ Eh_row Ev_col Eh Ev
  have hK_pos_nat : 0 < K := by dsimp [K]; omega
  have : Nonempty (Fin K) := ⟨⟨0, hK_pos_nat⟩⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hK1_inv : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hK_pos.ne'
  have hK2_inv : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hK_pos.ne')
  have hK_r : (K : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp [K]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hc_K2 : (Fintype.card (Fin K × Fin K) : ℝ) = (K : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hS_single_ub : ∀ i₀ : Fin K,
      (∑ j : Fin K, (Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ)) : ℝ)) ≤
        (K : ℝ) * ((n : ℝ) - 1) := by
    intro i₀
    have hid_nat := sum_fin_abs_sub_mul_two i₀
    have hi₀ := i₀.2
    have hle_nat : 2 * (∑ j : Fin K, Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ))) ≤
        2 * K * (n - 1) := by
      rw [hid_nat]
      set a := i₀.1
      set b := K - 1 - i₀.1
      have hab : a + b = 2 * (n - 1) := by dsimp [a, b, K]; omega
      have hK_ab : K = a + b + 1 := by dsimp [a, b, K]; omega
      have h1 : K - i₀.1 = b + 1 := by dsimp [b]; omega
      rw [h1, hK_ab]; nlinarith
    have hr : (2 : ℝ) * (∑ j : Fin K, (Int.natAbs ((j.1 : ℤ) - (i₀.1 : ℤ)) : ℝ)) ≤
        ((2 * K * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hr
    push_cast at hr; linarith
  have hS_pair : (∑ i₁ : Fin K, ∑ i₂ : Fin K, (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
      4 * (K : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / 3 := by
    have hid_nat := sum_fin_pair_abs_diff_mul_three K
    have hid_r : (3 : ℝ) *
        (∑ i₁ : Fin K, ∑ i₂ : Fin K, (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
        ((K * (K ^ 2 - 1) : ℕ) : ℝ) := by exact_mod_cast hid_nat
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 K hK_pos_nat), Nat.cast_pow, Nat.cast_one]
      at hid_r
    have hK2 : (K : ℝ) * ((K : ℝ) ^ 2 - 1) = 4 * (K : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
      rw [hK_r]; ring
    linarith
  have hint_var : (∑ p : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2) ≤
      ((5 / 3 : ℝ) * (n : ℝ) - 1 / 2) * ((n : ℝ) - 1) * (Eh + Ev) := by
    have hvar_id : (K : ℝ) ^ 2 * (∑ p : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2) =
        (1 / 2 : ℝ) * ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          (g p.1 p.2 - g q.1 q.2) ^ 2 := by
      have hsum_g : ∑ p : Fin K × Fin K, g p.1 p.2 = (K : ℝ) ^ 2 * μ := by
        dsimp [μ]; linear_combination -((∑ p : Fin K × Fin K, g p.1 p.2)) * hK2_inv
      have hexp : ∀ p q : Fin K × Fin K,
          (g p.1 p.2 - g q.1 q.2) ^ 2 =
            (g p.1 p.2 - μ) ^ 2 - 2 * (g p.1 p.2 - μ) * (g q.1 q.2 - μ) +
              (g q.1 q.2 - μ) ^ 2 := fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmid0 : (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          2 * (g p.1 p.2 - μ) * (g q.1 q.2 - μ)) = 0 := by
        have h0 : ∑ q : Fin K × Fin K, (g q.1 q.2 - μ) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hc_K2, sub_self]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [← Finset.mul_sum, h0, mul_zero]
      have hl : (∑ p : Fin K × Fin K, ∑ _q : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2) =
          (K : ℝ) ^ 2 * ∑ p : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_K2, ← Finset.mul_sum]
      have hr : (∑ _p : Fin K × Fin K, ∑ q : Fin K × Fin K, (g q.1 q.2 - μ) ^ 2) =
          (K : ℝ) ^ 2 * ∑ q : Fin K × Fin K, (g q.1 q.2 - μ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_K2]
      rw [hl, hmid0, hr]; ring
    have hpair_le : ∀ p q : Fin K × Fin K,
        (g p.1 p.2 - g q.1 q.2) ^ 2 ≤
          ((Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) : ℝ) +
            (Int.natAbs ((p.2.1 : ℤ) - (q.2.1 : ℤ)) : ℝ)) *
            (Eh_row p.2 + Ev_col q.1) := by
      intro p q
      rw [show g p.1 p.2 - g q.1 q.2 = (g p.1 p.2 - g q.1 p.2) + (g q.1 p.2 - g q.1 q.2) by ring]
      exact add_sq_le_add_mul_add (by positivity) (by positivity)
        (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _)
        (chain1D_diff_sq_le (fun i ↦ g i p.2) p.1 q.1)
        (chain1D_diff_sq_le (fun j ↦ g q.1 j) p.2 q.2)
    have hsum_quad_le :
        (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          ((Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) : ℝ) +
            (Int.natAbs ((p.2.1 : ℤ) - (q.2.1 : ℤ)) : ℝ)) *
            (Eh_row p.2 + Ev_col q.1)) ≤
        (K : ℝ) ^ 2 * ((10 / 3 : ℝ) * (n : ℝ) - 1) * ((n : ℝ) - 1) * (Eh + Ev) := by
      simp_rw [Fintype.sum_prod_type]
      have hexp4 : ∀ i₁ j₁ i₂ j₂ : Fin K,
          ((Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ) +
            (Int.natAbs ((j₁.1 : ℤ) - (j₂.1 : ℤ)) : ℝ)) * (Eh_row j₁ + Ev_col i₂) =
          Eh_row j₁ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ) +
          Eh_row j₁ * (Int.natAbs ((j₂.1 : ℤ) - (j₁.1 : ℤ)) : ℝ) +
          Ev_col i₂ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ) +
          Ev_col i₂ * (Int.natAbs ((j₁.1 : ℤ) - (j₂.1 : ℤ)) : ℝ) := fun i₁ j₁ i₂ j₂ ↦ by
        have hsym : Int.natAbs ((j₁.1 : ℤ) - (j₂.1 : ℤ)) =
            Int.natAbs ((j₂.1 : ℤ) - (j₁.1 : ℤ)) := by omega
        rw [hsym]; ring
      simp_rw [hexp4, Finset.sum_add_distrib]
      have hcard_K : ∀ c : ℝ, (∑ _x : Fin K, c) = (K : ℝ) * c := fun c ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ht1 : (∑ i₁ : Fin K, ∑ j₁ : Fin K, ∑ i₂ : Fin K, ∑ _j₂ : Fin K,
            Eh_row j₁ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
          (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * Eh := by
        rw [Finset.sum_comm]
        have hrow1 : ∀ j₁ : Fin K,
            (∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ _j₂ : Fin K,
              Eh_row j₁ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
            ((K : ℝ) * Eh_row j₁) *
              (4 * (K : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / 3) := fun j₁ ↦ by
          have hmul_c : ∀ i₁ i₂ : Fin K,
              (K : ℝ) * (Eh_row j₁ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
                ((K : ℝ) * Eh_row j₁) * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ) :=
            fun _ _ ↦ (mul_assoc _ _ _).symm
          simp_rw [hcard_K, hmul_c, ← Finset.mul_sum]
          rw [hS_pair]
        simp_rw [hrow1, ← Finset.sum_mul, ← Finset.mul_sum]
        dsimp [Eh]; ring
      have ht2 : (∑ _i₁ : Fin K, ∑ j₁ : Fin K, ∑ _i₂ : Fin K, ∑ j₂ : Fin K,
            Eh_row j₁ * (Int.natAbs ((j₂.1 : ℤ) - (j₁.1 : ℤ)) : ℝ)) ≤
          (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Eh := by
        simp_rw [← Finset.mul_sum, hcard_K]
        have hj_le : ∀ j₁ : Fin K,
            Eh_row j₁ * ((K : ℝ) * ∑ j₂ : Fin K, (Int.natAbs ((j₂.1 : ℤ) - (j₁.1 : ℤ)) : ℝ)) ≤
            Eh_row j₁ * ((K : ℝ) * ((K : ℝ) * ((n : ℝ) - 1))) := fun j₁ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hS_single_ub j₁) hK_pos.le) (chainEnergy1D_nonneg _)
        calc _ ≤ (K : ℝ) * ∑ j₁ : Fin K, Eh_row j₁ * ((K : ℝ) * ((K : ℝ) * ((n : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ ↦ hj_le j₁) hK_pos.le
          _ = (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Eh := by rw [← Finset.sum_mul]; dsimp [Eh]; ring
      have ht3 : (∑ i₁ : Fin K, ∑ _j₁ : Fin K, ∑ i₂ : Fin K, ∑ _j₂ : Fin K,
            Ev_col i₂ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) ≤
          (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Ev := by
        rw [Finset.sum_comm, hcard_K]
        have hcomm_in : (∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ _j₂ : Fin K,
              Ev_col i₂ * (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) =
            ∑ i₂ : Fin K, (K : ℝ) * (Ev_col i₂ *
              ∑ i₁ : Fin K, (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp_rw [hcard_K, ← Finset.mul_sum]
        rw [hcomm_in]
        have hi_le : ∀ i₂ : Fin K,
            (K : ℝ) * (Ev_col i₂ * ∑ i₁ : Fin K, (Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) : ℝ)) ≤
            (K : ℝ) * (Ev_col i₂ * ((K : ℝ) * ((n : ℝ) - 1))) := fun i₂ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hS_single_ub i₂) (chainEnergy1D_nonneg _)) hK_pos.le
        calc _ ≤ (K : ℝ) * ∑ i₂ : Fin K, (K : ℝ) * (Ev_col i₂ * ((K : ℝ) * ((n : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₂ _ ↦ hi_le i₂) hK_pos.le
          _ = (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Ev := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [Ev]; ring
      have ht4 : (∑ _i₁ : Fin K, ∑ j₁ : Fin K, ∑ i₂ : Fin K, ∑ j₂ : Fin K,
            Ev_col i₂ * (Int.natAbs ((j₁.1 : ℤ) - (j₂.1 : ℤ)) : ℝ)) =
          (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * Ev := by
        rw [hcard_K]
        have hcomm_in : (∑ j₁ : Fin K, ∑ i₂ : Fin K, ∑ j₂ : Fin K,
              Ev_col i₂ * (Int.natAbs ((j₁.1 : ℤ) - (j₂.1 : ℤ)) : ℝ)) =
            ∑ i₂ : Fin K, Ev_col i₂ * (4 * (K : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / 3) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [hS_pair]
        rw [hcomm_in, ← Finset.sum_mul]
        dsimp [Ev]; ring
      have hK3_id : (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) +
          (K : ℝ) ^ 3 * ((n : ℝ) - 1) =
          (K : ℝ) ^ 2 * ((10 / 3 : ℝ) * (n : ℝ) - 1) * ((n : ℝ) - 1) := by
        calc (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) +
              (K : ℝ) ^ 3 * ((n : ℝ) - 1)
            = (K : ℝ) ^ 2 * ((4 / 3 : ℝ) * (n : ℝ) + (K : ℝ)) * ((n : ℝ) - 1) := by ring
          _ = _ := by rw [hK_r]; ring
      calc _ ≤ (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * Eh +
              (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Eh +
              (K : ℝ) ^ 3 * ((n : ℝ) - 1) * Ev +
              (4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * Ev :=
            add_le_add (add_le_add (add_le_add ht1.le ht2) ht3) ht4.le
        _ = ((4 / 3 : ℝ) * (K : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) - 1) +
              (K : ℝ) ^ 3 * ((n : ℝ) - 1)) * (Eh + Ev) := by ring
        _ = (K : ℝ) ^ 2 * ((10 / 3 : ℝ) * (n : ℝ) - 1) * ((n : ℝ) - 1) * (Eh + Ev) := by
            rw [hK3_id]
    have hle_mul : (K : ℝ) ^ 2 * (∑ p : Fin K × Fin K, (g p.1 p.2 - μ) ^ 2) ≤
        (K : ℝ) ^ 2 * (((5 / 3 : ℝ) * (n : ℝ) - 1 / 2) * ((n : ℝ) - 1) * (Eh + Ev)) := by
      have h1 : (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K, (g p.1 p.2 - g q.1 q.2) ^ 2) ≤
          ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
            ((Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) : ℝ) +
              (Int.natAbs ((p.2.1 : ℤ) - (q.2.1 : ℤ)) : ℝ)) * (Eh_row p.2 + Ev_col q.1) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair_le p q
      linarith
    exact le_of_mul_le_mul_left hle_mul (sq_pos_of_pos hK_pos)
  have hpt_sub_mu : ∀ (i₀ j₀ : Fin K) (Si Sj Mi : ℝ),
      (∑ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ)) = Si →
      (∑ j : Fin K, (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) = Sj →
      (∀ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) ≤ Mi) →
      (g i₀ j₀ - μ) ^ 2 ≤
        ((Si + Sj) / (K : ℝ)) * Eh_row j₀ + ((Mi * (K : ℝ) + Sj) / (K : ℝ) ^ 2) * Ev := by
    intro i₀ j₀ Si Sj Mi hSi hSj hMi
    have hmean_diff : g i₀ j₀ - μ =
        (Fintype.card (Fin K × Fin K) : ℝ)⁻¹ * ∑ q : Fin K × Fin K, (g i₀ j₀ - g q.1 q.2) := by
      rw [hc_K2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_K2]
      dsimp [μ]; linear_combination -g i₀ j₀ * hK2_inv
    rw [hmean_diff]
    refine (jensen_fin_mean_sq (fun q : Fin K × Fin K ↦ g i₀ j₀ - g q.1 q.2)).trans ?_
    rw [hc_K2]
    have hterm_le : ∀ q : Fin K × Fin K,
        (g i₀ j₀ - g q.1 q.2) ^ 2 ≤
          ((Int.natAbs ((q.1.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) +
            (Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Eh_row j₀ +
          (Mi + (Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Ev_col q.1 := by
      intro q
      have h1 : (g i₀ j₀ - g q.1 q.2) ^ 2 ≤
          ((Int.natAbs ((i₀.1 : ℤ) - (q.1.1 : ℤ)) : ℝ) +
            (Int.natAbs ((j₀.1 : ℤ) - (q.2.1 : ℤ)) : ℝ)) * (Eh_row j₀ + Ev_col q.1) := by
        rw [show g i₀ j₀ - g q.1 q.2 = (g i₀ j₀ - g q.1 j₀) + (g q.1 j₀ - g q.1 q.2) by ring]
        exact add_sq_le_add_mul_add (by positivity) (by positivity)
          (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _)
          (chain1D_diff_sq_le (fun i ↦ g i j₀) i₀ q.1)
          (chain1D_diff_sq_le (fun j ↦ g q.1 j) j₀ q.2)
      have hs1 : Int.natAbs ((i₀.1 : ℤ) - (q.1.1 : ℤ)) =
          Int.natAbs ((q.1.1 : ℤ) - (i₀.1 : ℤ)) := by omega
      have hs2 : Int.natAbs ((j₀.1 : ℤ) - (q.2.1 : ℤ)) =
          Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) := by omega
      rw [hs1, hs2] at h1
      have h2 := mul_le_mul_of_nonneg_right
        (add_le_add_right (hMi q.1) (Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) : ℝ))
        (chainEnergy1D_nonneg (fun j ↦ g q.1 j))
      dsimp only [Ev_col]
      linarith
    have hsum_ub : (∑ q : Fin K × Fin K, (g i₀ j₀ - g q.1 q.2) ^ 2) ≤
        (K : ℝ) * (Si + Sj) * Eh_row j₀ + (Mi * (K : ℝ) + Sj) * Ev := by
      calc (∑ q : Fin K × Fin K, (g i₀ j₀ - g q.1 q.2) ^ 2)
          ≤ ∑ q : Fin K × Fin K,
              (((Int.natAbs ((q.1.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) +
                (Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Eh_row j₀ +
              (Mi + (Int.natAbs ((q.2.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Ev_col q.1) :=
            Finset.sum_le_sum fun q _ ↦ hterm_le q
        _ = (K : ℝ) * (Si + Sj) * Eh_row j₀ + (Mi * (K : ℝ) + Sj) * Ev := by
            rw [Fintype.sum_prod_type]
            simp_rw [Finset.sum_add_distrib]
            have ha : (∑ i : Fin K, ∑ j : Fin K,
                  ((Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) +
                    (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Eh_row j₀) =
                (K : ℝ) * (Si + Sj) * Eh_row j₀ := by
              have hrow_a : ∀ i : Fin K,
                  (∑ j : Fin K,
                    ((Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) +
                      (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Eh_row j₀) =
                  ((K : ℝ) * (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) + Sj) * Eh_row j₀ :=
                fun i ↦ by
                  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, hSj]
              simp_rw [hrow_a, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hSi,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have hb : (∑ i : Fin K, ∑ j : Fin K,
                  (Mi + (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Ev_col i) =
                (Mi * (K : ℝ) + Sj) * Ev := by
              have hrow : ∀ i : Fin K,
                  (∑ j : Fin K, (Mi + (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) * Ev_col i) =
                  (Mi * (K : ℝ) + Sj) * Ev_col i := fun i ↦ by
                rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, hSj]
                ring
              simp_rw [hrow, ← Finset.mul_sum]; rfl
            rw [ha, hb]
    have hmul := mul_le_mul_of_nonneg_left hsum_ub (inv_nonneg.mpr (sq_pos_of_pos hK_pos).le)
    refine hmul.trans_eq ?_
    apply mul_left_cancel₀ (pow_ne_zero 2 hK_pos.ne')
    rw [← mul_assoc, hK2_inv, one_mul]
    have hdiv1 : (K : ℝ) ^ 2 * (((Si + Sj) / (K : ℝ)) * Eh_row j₀) =
        (K : ℝ) * (Si + Sj) * Eh_row j₀ := by field_simp [hK_pos.ne']
    have hdiv2 : (K : ℝ) ^ 2 * (((Mi * (K : ℝ) + Sj) / (K : ℝ) ^ 2) * Ev) =
        (Mi * (K : ℝ) + Sj) * Ev := by field_simp [hK_pos.ne']
    linarith
  have hrim_step : ∀ (val_rim : ℝ) (i₀ j₀ : Fin K) (e_sq : ℝ),
      (val_rim - g i₀ j₀) ^ 2 ≤ e_sq →
      (val_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + (K : ℝ)⁻¹ * Ev) ∧
      (val_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + (K : ℝ)⁻¹ * Eh) := by
    intro val_rim i₀ j₀ e_sq he_sq
    have he_nn : 0 ≤ e_sq := (sq_nonneg _).trans he_sq
    have hmean_diff : val_rim - μ =
        (Fintype.card (Fin K × Fin K) : ℝ)⁻¹ * ∑ q : Fin K × Fin K, (val_rim - g q.1 q.2) := by
      rw [hc_K2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_K2]
      dsimp [μ]; linear_combination -val_rim * hK2_inv
    have hd_ub : ∀ a b : Fin K, (Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) : ℝ) ≤ 2 * (n : ℝ) - 2 := by
      intro a b; have := a.2; have := b.2; dsimp [K] at *
      have hle : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 2 * n - 2 := by omega
      exact (Nat.cast_le.mpr hle).trans_eq (by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring)
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · rw [hmean_diff]
      refine (jensen_fin_mean_sq (fun q : Fin K × Fin K ↦ val_rim - g q.1 q.2)).trans ?_
      rw [hc_K2]
      have hq_le : ∀ q : Fin K × Fin K,
          (val_rim - g q.1 q.2) ^ 2 ≤
            (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + Ev_col q.1) := fun q ↦ by
        have hbc : (g i₀ j₀ - g q.1 q.2) ^ 2 ≤
            (4 * (n : ℝ) - 4) * (Eh_row j₀ + Ev_col q.1) := by
          rw [show g i₀ j₀ - g q.1 q.2 = (g i₀ j₀ - g q.1 j₀) + (g q.1 j₀ - g q.1 q.2) by ring]
          refine (add_sq_le_add_mul_add (by positivity) (by positivity)
            (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _)
            (chain1D_diff_sq_le (fun i ↦ g i j₀) i₀ q.1)
            (chain1D_diff_sq_le (fun j ↦ g q.1 j) j₀ q.2)).trans ?_
          exact mul_le_mul_of_nonneg_right
            (by linarith [hd_ub i₀ q.1, hd_ub j₀ q.2])
            (add_nonneg (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _))
        have habc : ((val_rim - g i₀ j₀) + (g i₀ j₀ - g q.1 q.2)) ^ 2 ≤
            (1 + (4 * (n : ℝ) - 4)) * (e_sq + (Eh_row j₀ + Ev_col q.1)) :=
          add_sq_le_add_mul_add zero_le_one (by linarith)
            he_nn (add_nonneg (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _))
            (by rwa [one_mul]) hbc
        linarith [show (val_rim - g i₀ j₀) + (g i₀ j₀ - g q.1 q.2) = val_rim - g q.1 q.2 by ring]
      calc ((K : ℝ) ^ 2)⁻¹ * ∑ q : Fin K × Fin K, (val_rim - g q.1 q.2) ^ 2
          ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ q : Fin K × Fin K,
              (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + Ev_col q.1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hq_le q) (by positivity)
        _ = (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + (K : ℝ)⁻¹ * Ev) := by
            have hsum_q : (∑ q : Fin K × Fin K,
                  (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + Ev_col q.1)) =
                (4 * (n : ℝ) - 3) * ((K : ℝ) ^ 2 * (e_sq + Eh_row j₀) + (K : ℝ) * Ev) := by
              rw [← Finset.mul_sum, Fintype.sum_prod_type]
              have hrow_q : ∀ i : Fin K,
                  (∑ _j : Fin K, (e_sq + Eh_row j₀ + Ev_col i)) =
                    (K : ℝ) * (e_sq + Eh_row j₀) + (K : ℝ) * Ev_col i := fun i ↦ by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
              simp_rw [hrow_q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              dsimp [Ev]; ring
            rw [hsum_q]
            apply mul_left_cancel₀ (pow_ne_zero 2 hK_pos.ne')
            rw [← mul_assoc, hK2_inv, one_mul]
            linear_combination -(4 * (n : ℝ) - 3) * (K : ℝ) * Ev * hK1_inv
    · rw [hmean_diff]
      refine (jensen_fin_mean_sq (fun q : Fin K × Fin K ↦ val_rim - g q.1 q.2)).trans ?_
      rw [hc_K2]
      have hq_le : ∀ q : Fin K × Fin K,
          (val_rim - g q.1 q.2) ^ 2 ≤
            (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + Eh_row q.2) := fun q ↦ by
        have hbc : (g i₀ j₀ - g q.1 q.2) ^ 2 ≤
            (4 * (n : ℝ) - 4) * (Ev_col i₀ + Eh_row q.2) := by
          rw [show g i₀ j₀ - g q.1 q.2 = (g i₀ j₀ - g i₀ q.2) + (g i₀ q.2 - g q.1 q.2) by ring]
          refine (add_sq_le_add_mul_add (by positivity) (by positivity)
            (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _)
            (chain1D_diff_sq_le (fun j ↦ g i₀ j) j₀ q.2)
            (chain1D_diff_sq_le (fun i ↦ g i q.2) i₀ q.1)).trans ?_
          exact mul_le_mul_of_nonneg_right
            (by linarith [hd_ub j₀ q.2, hd_ub i₀ q.1])
            (add_nonneg (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _))
        have habc : ((val_rim - g i₀ j₀) + (g i₀ j₀ - g q.1 q.2)) ^ 2 ≤
            (1 + (4 * (n : ℝ) - 4)) * (e_sq + (Ev_col i₀ + Eh_row q.2)) :=
          add_sq_le_add_mul_add zero_le_one (by linarith)
            he_nn (add_nonneg (chainEnergy1D_nonneg _) (chainEnergy1D_nonneg _))
            (by rwa [one_mul]) hbc
        linarith [show (val_rim - g i₀ j₀) + (g i₀ j₀ - g q.1 q.2) = val_rim - g q.1 q.2 by ring]
      calc ((K : ℝ) ^ 2)⁻¹ * ∑ q : Fin K × Fin K, (val_rim - g q.1 q.2) ^ 2
          ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ q : Fin K × Fin K,
              (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + Eh_row q.2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hq_le q) (by positivity)
        _ = (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + (K : ℝ)⁻¹ * Eh) := by
            have hsum_q : (∑ q : Fin K × Fin K,
                  (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + Eh_row q.2)) =
                (4 * (n : ℝ) - 3) * ((K : ℝ) ^ 2 * (e_sq + Ev_col i₀) + (K : ℝ) * Eh) := by
              rw [← Finset.mul_sum, Fintype.sum_prod_type]
              dsimp only
              rw [Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [Eh]; ring
            rw [hsum_q]
            apply mul_left_cancel₀ (pow_ne_zero 2 hK_pos.ne')
            rw [← mul_assoc, hK2_inv, one_mul]
            linear_combination -(4 * (n : ℝ) - 3) * (K : ℝ) * Eh * hK1_inv
  exact ⟨hint_var, hpt_sub_mu, hrim_step⟩

-- tier: T2
private lemma grid2D_pt_bound_symm {n : ℕ} (hn : 2 ≤ n)
    (g : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ)
    (i₀ j₀ : Fin (2 * n - 1)) (Si Sj Mi Mj : ℝ)
    (hSi : (∑ i : Fin (2 * n - 1), (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ)) = Si)
    (hSj : (∑ j : Fin (2 * n - 1), (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ)) = Sj)
    (hMi : ∀ i : Fin (2 * n - 1), (Int.natAbs ((i.1 : ℤ) - (i₀.1 : ℤ)) : ℝ) ≤ Mi)
    (hMj : ∀ j : Fin (2 * n - 1), (Int.natAbs ((j.1 : ℤ) - (j₀.1 : ℤ)) : ℝ) ≤ Mj) :
    let K := 2 * n - 1
    let μ : ℝ := ((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g p.1 p.2
    let Eh := ∑ j : Fin K, chainEnergy1D (fun i : Fin K ↦ g i j)
    let Ev := ∑ i : Fin K, chainEnergy1D (fun j : Fin K ↦ g i j)
    2 * (g i₀ j₀ - μ) ^ 2 ≤
      ((Si + Sj) / (K : ℝ) + (Mj * (K : ℝ) + Si) / (K : ℝ) ^ 2) * Eh +
      ((Sj + Si) / (K : ℝ) + (Mi * (K : ℝ) + Sj) / (K : ℝ) ^ 2) * Ev := by
  intro K μ Eh Ev
  let g_sw (j i : Fin K) : ℝ := g i j
  have hμ_sw : (((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g_sw p.1 p.2) = μ := by
    dsimp [μ, g_sw]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have h1_raw := (grid2D_var_and_pt_bound hn g).2.1 i₀ j₀ Si Sj Mi hSi hSj hMi
  have h1_row : chainEnergy1D (fun i : Fin K ↦ g i j₀) ≤ Eh :=
    Finset.single_le_sum (f := fun j : Fin K ↦ chainEnergy1D (fun i : Fin K ↦ g i j))
      (fun _ _ ↦ chainEnergy1D_nonneg _) (Finset.mem_univ j₀)
  have hSi_nn : 0 ≤ (Si + Sj) / (K : ℝ) := by
    rw [← hSi, ← hSj]
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)
  have h1 : (g i₀ j₀ - μ) ^ 2 ≤
      ((Si + Sj) / (K : ℝ)) * Eh + ((Mi * (K : ℝ) + Sj) / (K : ℝ) ^ 2) * Ev :=
    h1_raw.trans (add_le_add (mul_le_mul_of_nonneg_left h1_row hSi_nn) le_rfl)
  have h2_raw := (grid2D_var_and_pt_bound hn g_sw).2.1 j₀ i₀ Sj Si Mj hSj hSi hMj
  change (g i₀ j₀ - (((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g_sw p.1 p.2)) ^ 2 ≤
    ((Sj + Si) / (K : ℝ)) * chainEnergy1D (fun j : Fin K ↦ g i₀ j) +
    ((Mj * (K : ℝ) + Si) / (K : ℝ) ^ 2) * Eh at h2_raw
  rw [hμ_sw] at h2_raw
  have h2_col : chainEnergy1D (fun j : Fin K ↦ g i₀ j) ≤ Ev :=
    Finset.single_le_sum (f := fun i : Fin K ↦ chainEnergy1D (fun j : Fin K ↦ g i j))
      (fun _ _ ↦ chainEnergy1D_nonneg _) (Finset.mem_univ i₀)
  have hSj_nn : 0 ≤ (Sj + Si) / (K : ℝ) := by rw [add_comm Sj Si]; exact hSi_nn
  have h2 : (g i₀ j₀ - μ) ^ 2 ≤
      ((Sj + Si) / (K : ℝ)) * Ev + ((Mj * (K : ℝ) + Si) / (K : ℝ) ^ 2) * Eh :=
    h2_raw.trans (add_le_add (mul_le_mul_of_nonneg_left h2_col hSj_nn) le_rfl)
  linarith only [h1, h2]

-- tier: T2
private lemma tentacle_base_vert_bounds {n s : ℕ} (hn : 2 ≤ n) (f : TentacleVert n s → ℝ) :
    let K := 2 * n - 1
    let g (i j : Fin K) : ℝ := f (Sum.inl (octFundMap hn (.intSq (i, j))))
    let μ : ℝ := ((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g p.1 p.2
    let Eh := ∑ j : Fin K, chainEnergy1D (fun i : Fin K ↦ g i j)
    let Ev := ∑ i : Fin K, chainEnergy1D (fun j : Fin K ↦ g i j)
    (f (Sum.inl (octBaseVert n hn 0)) - μ) ^ 2 ≤
      ((1 / 2 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) ∧
    (f (Sum.inl (octBaseVert n hn 1)) - μ) ^ 2 ≤
      ((7 / 12 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) ∧
    (f (Sum.inl (octBaseVert n hn 2)) - μ) ^ 2 ≤
      ((7 / 12 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) := by
  intro K g μ Eh Ev
  have hK_pos_nat : 0 < K := by dsimp [K]; omega
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hK_r : (K : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp [K]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hEh_nn : 0 ≤ Eh := Finset.sum_nonneg fun j _ ↦ chainEnergy1D_nonneg _
  have hEv_nn : 0 ≤ Ev := Finset.sum_nonneg fun i _ ↦ chainEnergy1D_nonneg _
  let idx_c : Fin K := ⟨n - 1, by dsimp [K]; omega⟩
  let idx_p : Fin K := ⟨n, by dsimp [K]; omega⟩
  have hsp_lt : (n - 1) + 0 < n := by omega
  have hbase0_eq : octFundMap hn (.intSq (idx_c, idx_c)) = octBaseVert n hn 0 := by
    obtain ⟨px, py, pz⟩ := octGridPsi_xyz n (octFundCoord hn (.intSq (idx_c, idx_c))).1
      (octFundCoord hn (.intSq (idx_c, idx_c))).2
      (octFundCoord_bounds hn (.intSq (idx_c, idx_c))).1
      (octFundCoord_bounds hn (.intSq (idx_c, idx_c))).2
    change octX (octFundMap hn (.intSq (idx_c, idx_c))) = _ at px
    change octY (octFundMap hn (.intSq (idx_c, idx_c))) = _ at py
    change octZ (octFundMap hn (.intSq (idx_c, idx_c))) = _ at pz
    obtain ⟨bx, by_, bz⟩ :=
      octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 0
    change octX (octBaseVert n hn 0) = _ at bx
    change octY (octBaseVert n hn 0) = _ at by_
    change octZ (octBaseVert n hn 0) = _ at bz
    dsimp [octFundCoord, idx_c, octSgn] at px py pz bx by_ bz
    exact tent_octVert_ext (by rw [px, bx]; omega)
      (by rw [py, by_]; split_ifs <;> omega)
      (by rw [pz, bz]; split_ifs <;> omega)
  have hbase1_eq : octFundMap hn (.intSq (idx_p, idx_c)) = octBaseVert n hn 1 := by
    obtain ⟨px, py, pz⟩ := octGridPsi_xyz n (octFundCoord hn (.intSq (idx_p, idx_c))).1
      (octFundCoord hn (.intSq (idx_p, idx_c))).2
      (octFundCoord_bounds hn (.intSq (idx_p, idx_c))).1
      (octFundCoord_bounds hn (.intSq (idx_p, idx_c))).2
    change octX (octFundMap hn (.intSq (idx_p, idx_c))) = _ at px
    change octY (octFundMap hn (.intSq (idx_p, idx_c))) = _ at py
    change octZ (octFundMap hn (.intSq (idx_p, idx_c))) = _ at pz
    obtain ⟨bx, by_, bz⟩ :=
      octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 1
    change octX (octBaseVert n hn 1) = _ at bx
    change octY (octBaseVert n hn 1) = _ at by_
    change octZ (octBaseVert n hn 1) = _ at bz
    dsimp [octFundCoord, idx_p, idx_c, octSgn] at px py pz bx by_ bz
    exact tent_octVert_ext (by rw [px, bx]; omega)
      (by rw [py, by_]; split_ifs <;> omega)
      (by rw [pz, bz]; split_ifs <;> omega)
  have hbase2_eq : octFundMap hn (.intSq (idx_c, idx_p)) = octBaseVert n hn 2 := by
    obtain ⟨px, py, pz⟩ := octGridPsi_xyz n (octFundCoord hn (.intSq (idx_c, idx_p))).1
      (octFundCoord hn (.intSq (idx_c, idx_p))).2
      (octFundCoord_bounds hn (.intSq (idx_c, idx_p))).1
      (octFundCoord_bounds hn (.intSq (idx_c, idx_p))).2
    change octX (octFundMap hn (.intSq (idx_c, idx_p))) = _ at px
    change octY (octFundMap hn (.intSq (idx_c, idx_p))) = _ at py
    change octZ (octFundMap hn (.intSq (idx_c, idx_p))) = _ at pz
    obtain ⟨bx, by_, bz⟩ :=
      octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 2
    change octX (octBaseVert n hn 2) = _ at bx
    change octY (octBaseVert n hn 2) = _ at by_
    change octZ (octBaseVert n hn 2) = _ at bz
    dsimp [octFundCoord, idx_p, idx_c, octSgn] at px py pz bx by_ bz
    exact tent_octVert_ext (by rw [px, bx]; omega)
      (by rw [py, by_]; split_ifs <;> omega)
      (by rw [pz, bz]; split_ifs <;> omega)
  have hS_c : (∑ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (idx_c.1 : ℤ)) : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    set S_c_nat := ∑ i : Fin K, Int.natAbs ((i.1 : ℤ) - (idx_c.1 : ℤ))
    have hid : 2 * S_c_nat = idx_c.1 * (idx_c.1 + 1) + (K - 1 - idx_c.1) * (K - idx_c.1) :=
      sum_fin_abs_sub_mul_two idx_c
    have heq_n : 2 * S_c_nat = 2 * (n * (n - 1)) := by
      rw [hid]; dsimp [idx_c, K]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : 2 * n - 1 - 1 - (n - 1) = n - 1 := by omega
      have h3 : 2 * n - 1 - (n - 1) = n := by omega
      rw [h1, h2, h3]; ring
    have h_eq : S_c_nat = n * (n - 1) := by omega
    rw [← Nat.cast_sum]
    change (S_c_nat : ℝ) = _
    rw [h_eq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hS_p : (∑ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (idx_p.1 : ℤ)) : ℝ)) =
      (n : ℝ) ^ 2 - (n : ℝ) + 1 := by
    have hid := sum_fin_abs_sub_mul_two idx_p
    have heq_n : 2 * (∑ i : Fin K, Int.natAbs ((i.1 : ℤ) - (idx_p.1 : ℤ))) =
        n * (n + 1) + (n - 2) * (n - 1) := by
      rw [hid]; dsimp [idx_p, K]
      have h1 : 2 * n - 1 - 1 - n = n - 2 := by omega
      have h2 : 2 * n - 1 - n = n - 1 := by omega
      rw [h1, h2]
    have hr := congrArg (Nat.cast (R := ℝ)) heq_n
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_two, Nat.cast_one] at hr
    linarith
  have hMc : ∀ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (idx_c.1 : ℤ)) : ℝ) ≤ (n : ℝ) - 1 := fun i ↦ by
    have hi := i.2; dsimp [idx_c, K] at hi ⊢
    have : Int.natAbs ((i.1 : ℤ) - ((n - 1 : ℕ) : ℤ)) ≤ n - 1 := by omega
    exact (Nat.cast_le.mpr this).trans_eq (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp)
  have hMp : ∀ i : Fin K, (Int.natAbs ((i.1 : ℤ) - (idx_p.1 : ℤ)) : ℝ) ≤ (n : ℝ) := fun i ↦ by
    have hi := i.2; dsimp [idx_p, K] at hi ⊢
    exact_mod_cast (by omega : Int.natAbs ((i.1 : ℤ) - (n : ℤ)) ≤ n)
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hca0 : ((n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
      (((n : ℝ) - 1) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by
    have h1 : ((n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hK_pos, hK_r]; nlinarith
    have h2 : (((n : ℝ) - 1) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hK_pos), hK_r]; nlinarith
    linarith
  have hcp1 : (((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ≤
      (7 / 6 : ℝ) * (n : ℝ) := by
    rw [div_le_iff₀ hK_pos, hK_r]; nlinarith
  have hcp2 : (((n : ℝ) - 1) * (K : ℝ) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hK_pos), hK_r]; nlinarith
  have hcp3 : ((n : ℝ) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hK_pos), hK_r]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hbase0_eq]
    have hs : 2 * (g idx_c idx_c - μ) ^ 2 ≤
        (((n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
          (((n : ℝ) - 1) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) * Eh +
        (((n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
          (((n : ℝ) - 1) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) * Ev :=
      grid2D_pt_bound_symm hn g idx_c idx_c _ _ _ _ hS_c hS_c hMc hMc
    have hmE := mul_le_mul_of_nonneg_right hca0 hEh_nn
    have hmV := mul_le_mul_of_nonneg_right hca0 hEv_nn
    linarith only [hs, hmE, hmV]
  · rw [← hbase1_eq]
    have hs : 2 * (g idx_p idx_c - μ) ^ 2 ≤
        ((((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
          (((n : ℝ) - 1) * (K : ℝ) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) ^ 2) * Eh +
        (((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) +
          ((n : ℝ) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) * Ev :=
      grid2D_pt_bound_symm hn g idx_p idx_c _ _ _ _ hS_p hS_c hMp hMc
    have hcE : ((((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
        (((n : ℝ) - 1) * (K : ℝ) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) ^ 2) ≤
        (7 / 6 : ℝ) * (n : ℝ) + 1 := by linarith only [hcp1, hcp2]
    have hcV : (((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) +
        ((n : ℝ) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) ≤
        (7 / 6 : ℝ) * (n : ℝ) + 1 := by
      have heq_num : ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) =
          (((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) := by ring
      linarith only [heq_num, hcp1, hcp3]
    have hmE := mul_le_mul_of_nonneg_right hcE hEh_nn
    have hmV := mul_le_mul_of_nonneg_right hcV hEv_nn
    linarith only [hs, hmE, hmV]
  · rw [← hbase2_eq]
    have hs : 2 * (g idx_c idx_p - μ) ^ 2 ≤
        (((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) +
          ((n : ℝ) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) * Eh +
        ((((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
          (((n : ℝ) - 1) * (K : ℝ) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) ^ 2) * Ev :=
      grid2D_pt_bound_symm hn g idx_c idx_p _ _ _ _ hS_c hS_p hMc hMp
    have hcE : (((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) +
        ((n : ℝ) * (K : ℝ) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) ^ 2) ≤
        (7 / 6 : ℝ) * (n : ℝ) + 1 := by
      have heq_num : ((n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) =
          (((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) := by ring
      linarith only [heq_num, hcp1, hcp3]
    have hcV : ((((n : ℝ) ^ 2 - (n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) - 1)) / (K : ℝ) +
        (((n : ℝ) - 1) * (K : ℝ) + ((n : ℝ) ^ 2 - (n : ℝ) + 1)) / (K : ℝ) ^ 2) ≤
        (7 / 6 : ℝ) * (n : ℝ) + 1 := by linarith only [hcp1, hcp2]
    have hmE := mul_le_mul_of_nonneg_right hcE hEh_nn
    have hmV := mul_le_mul_of_nonneg_right hcV hEv_nn
    linarith only [hs, hmE, hmV]

-- tier: T2
private lemma tentacle_rim_and_pole_bounds {n s : ℕ} (hn : 2 ≤ n)
    (f : TentacleVert n s → ℝ) :
    let K := 2 * n - 1
    let g (i j : Fin K) : ℝ := f (Sum.inl (octFundMap hn (.intSq (i, j))))
    let μ : ℝ := ((K : ℝ) ^ 2)⁻¹ * ∑ p : Fin K × Fin K, g p.1 p.2
    let Eh : ℝ := ∑ j : Fin K, chainEnergy1D (fun i : Fin K ↦ g i j)
    let Ev : ℝ := ∑ i : Fin K, chainEnergy1D (fun j : Fin K ↦ g i j)
    let E_rPA : ℝ := ∑ k : Fin n,
      (f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2
    let E_rNA : ℝ := ∑ k : Fin n,
      (f (tentCongPair hn (.rimNA k)).1 - f (tentCongPair hn (.rimNA k)).2) ^ 2
    let E_rPB : ℝ := ∑ k : Fin n,
      (f (tentCongPair hn (.rimPB k)).1 - f (tentCongPair hn (.rimPB k)).2) ^ 2
    let E_rNB : ℝ := ∑ k : Fin n,
      (f (tentCongPair hn (.rimNB k)).1 - f (tentCongPair hn (.rimNB k)).2) ^ 2
    let E_pole : ℝ := (f (tentCongPair hn .poleE).1 - f (tentCongPair hn .poleE).2) ^ 2
    (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosA k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rPA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev ∧
    (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegA k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rNA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev ∧
    (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosB k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rPB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh ∧
    (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegB k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rNB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh ∧
    4 * (f (Sum.inl (octFundMap hn .poleNegX)) - μ) ^ 2 ≤
      8 * E_pole + 8 * (4 * (n : ℝ) - 3) * (E_rPA + Eh + Ev) := by
  intro K g μ Eh Ev E_rPA E_rNA E_rPB E_rNB E_pole
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by dsimp [K]; omega)
  have hK_r : (K : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp [K]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  let Eh_row (j : Fin K) : ℝ := chainEnergy1D (fun i : Fin K ↦ g i j)
  let Ev_col (i : Fin K) : ℝ := chainEnergy1D (fun j : Fin K ↦ g i j)
  have hEh_nn : 0 ≤ Eh := Finset.sum_nonneg fun j _ ↦ chainEnergy1D_nonneg _
  have hEv_nn : 0 ≤ Ev := Finset.sum_nonneg fun i _ ↦ chainEnergy1D_nonneg _
  obtain ⟨_, _, hrim_all⟩ := grid2D_var_and_pt_bound hn g
  have hEh_single_le : ∀ j₀ : Fin K, Eh_row j₀ ≤ Eh := fun j₀ ↦
    Finset.single_le_sum (f := Eh_row) (fun j _ ↦ chainEnergy1D_nonneg _) (Finset.mem_univ j₀)
  have hrim_step : ∀ (u_rim : TentacleVert n s) (i₀ j₀ : Fin K) (e_sq : ℝ),
      (f u_rim - g i₀ j₀) ^ 2 ≤ e_sq →
      (f u_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Eh_row j₀ + (K : ℝ)⁻¹ * Ev) ∧
      (f u_rim - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (e_sq + Ev_col i₀ + (K : ℝ)⁻¹ * Eh) :=
    fun u_rim i₀ j₀ e_sq he ↦ hrim_all (f u_rim) i₀ j₀ e_sq he
  let shiftFin : Fin n ↪ Fin K :=
    ⟨fun k ↦ ⟨n - 1 + k.1, by have := k.2; dsimp [K]; omega⟩,
     fun k₁ k₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hsub_Eh : (∑ k : Fin n, Eh_row (shiftFin k)) ≤ Eh := by
    rw [← Finset.sum_map Finset.univ shiftFin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ chainEnergy1D_nonneg _
  have hsub_Ev : (∑ k : Fin n, Ev_col (shiftFin k)) ≤ Ev := by
    rw [← Finset.sum_map Finset.univ shiftFin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ chainEnergy1D_nonneg _
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrat_ub : (n : ℝ) * ((4 * (n : ℝ) - 3) * (K : ℝ)⁻¹) ≤ 2 * (n : ℝ) := by
    have h1 : (4 * (n : ℝ) - 3) * (K : ℝ)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hK_pos, hK_r]; linarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ)) |> fun h ↦ by linarith
  have hrimPA_ub : (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosA k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rPA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev := by
    have hk_le : ∀ k : Fin n,
        (f (Sum.inl (octFundMap hn (.rimPosA k))) - μ) ^ 2 ≤
          (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2 +
              Eh_row (shiftFin k) + (K : ℝ)⁻¹ * Ev) := fun k ↦
      (hrim_step (Sum.inl (octFundMap hn (.rimPosA k)))
        ⟨2 * n - 2, by omega⟩ (shiftFin k)
        ((f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2)
        (by
          have heq : g ⟨2 * n - 2, by omega⟩ (shiftFin k) = f (tentCongPair hn (.rimPA k)).1 :=
            congrArg (fun p ↦ f (Sum.inl (octFundMap hn (.intSq p))))
              (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          have heq2 : (Sum.inl (octFundMap hn (.rimPosA k)) : TentacleVert n s) =
              (tentCongPair hn (.rimPA k)).2 := rfl
          rw [heq, heq2]; exact (by ring : (_ - _) ^ 2 = (_ - _) ^ 2).le)).1
    calc _ ≤ ∑ k : Fin n, (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2 +
              Eh_row (shiftFin k) + (K : ℝ)⁻¹ * Ev) := Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = (4 * (n : ℝ) - 3) * E_rPA + (4 * (n : ℝ) - 3) * (∑ k : Fin n, Eh_row (shiftFin k)) +
            ((n : ℝ) * ((4 * (n : ℝ) - 3) * (K : ℝ)⁻¹)) * Ev := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [E_rPA]; ring
      _ ≤ _ := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_Eh (by linarith)))
          (mul_le_mul_of_nonneg_right hrat_ub hEv_nn)
  have hrimNA_ub : (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegA k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rNA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev := by
    have hk_le : ∀ k : Fin n,
        (f (Sum.inl (octFundMap hn (.rimNegA k))) - μ) ^ 2 ≤
          (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimNA k)).1 - f (tentCongPair hn (.rimNA k)).2) ^ 2 +
              Eh_row (shiftFin k) + (K : ℝ)⁻¹ * Ev) := fun k ↦
      (hrim_step (Sum.inl (octFundMap hn (.rimNegA k)))
        ⟨0, by omega⟩ (shiftFin k)
        ((f (tentCongPair hn (.rimNA k)).1 - f (tentCongPair hn (.rimNA k)).2) ^ 2)
        (by
          have heq : g ⟨0, by omega⟩ (shiftFin k) = f (tentCongPair hn (.rimNA k)).2 :=
            congrArg (fun p ↦ f (Sum.inl (octFundMap hn (.intSq p))))
              (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          have heq1 : (Sum.inl (octFundMap hn (.rimNegA k)) : TentacleVert n s) =
              (tentCongPair hn (.rimNA k)).1 := rfl
          rw [heq, heq1])).1
    calc _ ≤ ∑ k : Fin n, (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimNA k)).1 - f (tentCongPair hn (.rimNA k)).2) ^ 2 +
              Eh_row (shiftFin k) + (K : ℝ)⁻¹ * Ev) := Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = (4 * (n : ℝ) - 3) * E_rNA + (4 * (n : ℝ) - 3) * (∑ k : Fin n, Eh_row (shiftFin k)) +
            ((n : ℝ) * ((4 * (n : ℝ) - 3) * (K : ℝ)⁻¹)) * Ev := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [E_rNA]; ring
      _ ≤ _ := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_Eh (by linarith)))
          (mul_le_mul_of_nonneg_right hrat_ub hEv_nn)
  have hrimPB_ub : (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosB k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rPB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh := by
    have hk_le : ∀ k : Fin n,
        (f (Sum.inl (octFundMap hn (.rimPosB k))) - μ) ^ 2 ≤
          (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimPB k)).1 - f (tentCongPair hn (.rimPB k)).2) ^ 2 +
              Ev_col (shiftFin k) + (K : ℝ)⁻¹ * Eh) := fun k ↦
      (hrim_step (Sum.inl (octFundMap hn (.rimPosB k)))
        (shiftFin k) ⟨2 * n - 2, by omega⟩
        ((f (tentCongPair hn (.rimPB k)).1 - f (tentCongPair hn (.rimPB k)).2) ^ 2)
        (by
          have heq : g (shiftFin k) ⟨2 * n - 2, by omega⟩ = f (tentCongPair hn (.rimPB k)).1 :=
            congrArg (fun p ↦ f (Sum.inl (octFundMap hn (.intSq p))))
              (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          have heq2 : (Sum.inl (octFundMap hn (.rimPosB k)) : TentacleVert n s) =
              (tentCongPair hn (.rimPB k)).2 := rfl
          rw [heq, heq2]; exact (by ring : (_ - _) ^ 2 = (_ - _) ^ 2).le)).2
    calc _ ≤ ∑ k : Fin n, (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimPB k)).1 - f (tentCongPair hn (.rimPB k)).2) ^ 2 +
              Ev_col (shiftFin k) + (K : ℝ)⁻¹ * Eh) := Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = (4 * (n : ℝ) - 3) * E_rPB + (4 * (n : ℝ) - 3) * (∑ k : Fin n, Ev_col (shiftFin k)) +
            ((n : ℝ) * ((4 * (n : ℝ) - 3) * (K : ℝ)⁻¹)) * Eh := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [E_rPB]; ring
      _ ≤ _ := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_Ev (by linarith)))
          (mul_le_mul_of_nonneg_right hrat_ub hEh_nn)
  have hrimNB_ub : (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegB k))) - μ) ^ 2) ≤
      (4 * (n : ℝ) - 3) * E_rNB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh := by
    have hk_le : ∀ k : Fin n,
        (f (Sum.inl (octFundMap hn (.rimNegB k))) - μ) ^ 2 ≤
          (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimNB k)).1 - f (tentCongPair hn (.rimNB k)).2) ^ 2 +
              Ev_col (shiftFin k) + (K : ℝ)⁻¹ * Eh) := fun k ↦
      (hrim_step (Sum.inl (octFundMap hn (.rimNegB k)))
        (shiftFin k) ⟨0, by omega⟩
        ((f (tentCongPair hn (.rimNB k)).1 - f (tentCongPair hn (.rimNB k)).2) ^ 2)
        (by
          have heq : g (shiftFin k) ⟨0, by omega⟩ = f (tentCongPair hn (.rimNB k)).2 :=
            congrArg (fun p ↦ f (Sum.inl (octFundMap hn (.intSq p))))
              (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          have heq1 : (Sum.inl (octFundMap hn (.rimNegB k)) : TentacleVert n s) =
              (tentCongPair hn (.rimNB k)).1 := rfl
          rw [heq, heq1])).2
    calc _ ≤ ∑ k : Fin n, (4 * (n : ℝ) - 3) *
            ((f (tentCongPair hn (.rimNB k)).1 - f (tentCongPair hn (.rimNB k)).2) ^ 2 +
              Ev_col (shiftFin k) + (K : ℝ)⁻¹ * Eh) := Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = (4 * (n : ℝ) - 3) * E_rNB + (4 * (n : ℝ) - 3) * (∑ k : Fin n, Ev_col (shiftFin k)) +
            ((n : ℝ) * ((4 * (n : ℝ) - 3) * (K : ℝ)⁻¹)) * Eh := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [E_rNB]; ring
      _ ≤ _ := add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_Ev (by linarith)))
          (mul_le_mul_of_nonneg_right hrat_ub hEh_nn)
  let k_top : Fin n := ⟨n - 1, by omega⟩
  have hpole_ub : 4 * (f (Sum.inl (octFundMap hn .poleNegX)) - μ) ^ 2 ≤
      8 * E_pole + 8 * (4 * (n : ℝ) - 3) * (E_rPA + Eh + Ev) := by
    have htwo : (f (Sum.inl (octFundMap hn .poleNegX)) - μ) ^ 2 ≤
        2 * E_pole + 2 * (f (Sum.inl (octFundMap hn (.rimPosA k_top))) - μ) ^ 2 := by
      have he : (f (Sum.inl (octFundMap hn .poleNegX)) -
          f (Sum.inl (octFundMap hn (.rimPosA k_top)))) ^ 2 = E_pole := by
        dsimp [E_pole, tentCongPair, k_top]; ring
      nlinarith [sq_nonneg ((f (Sum.inl (octFundMap hn .poleNegX)) -
          f (Sum.inl (octFundMap hn (.rimPosA k_top)))) -
        (f (Sum.inl (octFundMap hn (.rimPosA k_top))) - μ))]
    have hkt_le : (f (Sum.inl (octFundMap hn (.rimPosA k_top))) - μ) ^ 2 ≤
        (4 * (n : ℝ) - 3) * (E_rPA + Eh + Ev) := by
      have h1 := (hrim_step (Sum.inl (octFundMap hn (.rimPosA k_top)))
        ⟨2 * n - 2, by omega⟩ (shiftFin k_top)
        ((f (tentCongPair hn (.rimPA k_top)).1 - f (tentCongPair hn (.rimPA k_top)).2) ^ 2)
        (by
          have heq : g ⟨2 * n - 2, by omega⟩ (shiftFin k_top) =
              f (tentCongPair hn (.rimPA k_top)).1 :=
            congrArg (fun p ↦ f (Sum.inl (octFundMap hn (.intSq p))))
              (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          have heq2 : (Sum.inl (octFundMap hn (.rimPosA k_top)) : TentacleVert n s) =
              (tentCongPair hn (.rimPA k_top)).2 := rfl
          rw [heq, heq2]; exact (by ring : (_ - _) ^ 2 = (_ - _) ^ 2).le)).1
      have he_le : (f (tentCongPair hn (.rimPA k_top)).1 -
          f (tentCongPair hn (.rimPA k_top)).2) ^ 2 ≤ E_rPA :=
        Finset.single_le_sum
          (f := fun k : Fin n ↦
            (f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k_top)
      have hEh_le := hEh_single_le (shiftFin k_top)
      have hK_inv_le1 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hK_r]; linarith)
      have hEv_le : (K : ℝ)⁻¹ * Ev ≤ Ev := mul_le_of_le_one_left hEv_nn hK_inv_le1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    linarith
  exact ⟨hrimPA_ub, hrimNA_ub, hrimPB_ub, hrimNB_ub, hpole_ub⟩

-- tier: T2
private lemma tentacle_poincare_sum_bound {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (deg_fn : TentacleVert n s → ℕ)
    (hdeg_oct : ∀ q : OctSubVert n,
      deg_fn (Sum.inl q) =
        if (∃ j : Fin 3, octBaseVert n (hs.trans hsn) j = q) then
          (if q = octBaseVert n (hs.trans hsn) 0 then 6 else 8)
        else
          (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6))
    (hdeg_tent : ∀ p : Fin s × Fin 3, deg_fn (Sum.inr p) = if p.1.1 = s - 1 then 4 else 6)
    (f : TentacleVert n s → ℝ) :
    let hn : 2 ≤ n := hs.trans hsn
    ∃ μ : ℝ,
      (∑ w : TentacleVert n s, (deg_fn w : ℝ) * (f w - μ) ^ 2) ≤
        (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ)) *
          ∑ idx : TentCongEdgeIdx n s,
            (f (tentCongPair hn idx).1 - f (tentCongPair hn idx).2) ^ 2 := by
  intro hn
  let g (i j : Fin (2 * n - 1)) : ℝ := f (Sum.inl (octFundMap hn (.intSq (i, j))))
  set μ : ℝ := (((2 * n - 1 : ℕ) : ℝ) ^ 2)⁻¹ *
    ∑ p : Fin (2 * n - 1) × Fin (2 * n - 1), g p.1 p.2
  refine ⟨μ, ?_⟩
  let Eh_row (j : Fin (2 * n - 1)) : ℝ := chainEnergy1D (fun i : Fin (2 * n - 1) ↦ g i j)
  let Ev_col (i : Fin (2 * n - 1)) : ℝ := chainEnergy1D (fun j : Fin (2 * n - 1) ↦ g i j)
  set Eh := ∑ j : Fin (2 * n - 1), Eh_row j
  set Ev := ∑ i : Fin (2 * n - 1), Ev_col i
  set E_rPA := ∑ k : Fin n,
    (f (tentCongPair hn (.rimPA k)).1 - f (tentCongPair hn (.rimPA k)).2) ^ 2
  set E_rNA := ∑ k : Fin n,
    (f (tentCongPair hn (.rimNA k)).1 - f (tentCongPair hn (.rimNA k)).2) ^ 2
  set E_rPB := ∑ k : Fin n,
    (f (tentCongPair hn (.rimPB k)).1 - f (tentCongPair hn (.rimPB k)).2) ^ 2
  set E_rNB := ∑ k : Fin n,
    (f (tentCongPair hn (.rimNB k)).1 - f (tentCongPair hn (.rimNB k)).2) ^ 2
  set E_pole := (f (tentCongPair hn .poleE).1 - f (tentCongPair hn .poleE).2) ^ 2
  set E_tent := ∑ p : Fin s × Fin 3,
    (f (tentCongPair hn (.tentE p)).1 - f (tentCongPair hn (.tentE p)).2) ^ 2
  have hEh_nn : 0 ≤ Eh := Finset.sum_nonneg fun j _ ↦ chainEnergy1D_nonneg _
  have hEv_nn : 0 ≤ Ev := Finset.sum_nonneg fun i _ ↦ chainEnergy1D_nonneg _
  have hint_var : 6 * (∑ p : Fin (2 * n - 1) × Fin (2 * n - 1), (g p.1 p.2 - μ) ^ 2) ≤
      (10 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 3) * (Eh + Ev) := by
    have hraw : (∑ p : Fin (2 * n - 1) × Fin (2 * n - 1), (g p.1 p.2 - μ) ^ 2) ≤
        ((5 / 3 : ℝ) * (n : ℝ) - 1 / 2) * ((n : ℝ) - 1) * (Eh + Ev) :=
      (grid2D_var_and_pt_bound hn g).1
    have h6 := mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 6)
    exact h6.trans_eq (by ring)
  obtain ⟨hu0_sq, hu1_sq, hu2_sq⟩ :
      (f (Sum.inl (octBaseVert n hn 0)) - μ) ^ 2 ≤
        ((1 / 2 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) ∧
      (f (Sum.inl (octBaseVert n hn 1)) - μ) ^ 2 ≤
        ((7 / 12 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) ∧
      (f (Sum.inl (octBaseVert n hn 2)) - μ) ^ 2 ≤
        ((7 / 12 : ℝ) * (n : ℝ) + 1 / 2) * (Eh + Ev) :=
    tentacle_base_vert_bounds hn f
  obtain ⟨hrimPA_ub, hrimNA_ub, hrimPB_ub, hrimNB_ub, hpole_ub⟩ :
      (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosA k))) - μ) ^ 2) ≤
        (4 * (n : ℝ) - 3) * E_rPA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev ∧
      (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegA k))) - μ) ^ 2) ≤
        (4 * (n : ℝ) - 3) * E_rNA + (4 * (n : ℝ) - 3) * Eh + 2 * (n : ℝ) * Ev ∧
      (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosB k))) - μ) ^ 2) ≤
        (4 * (n : ℝ) - 3) * E_rPB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh ∧
      (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegB k))) - μ) ^ 2) ≤
        (4 * (n : ℝ) - 3) * E_rNB + (4 * (n : ℝ) - 3) * Ev + 2 * (n : ℝ) * Eh ∧
      4 * (f (Sum.inl (octFundMap hn .poleNegX)) - μ) ^ 2 ≤
        8 * E_pole + 8 * (4 * (n : ℝ) - 3) * (E_rPA + Eh + Ev) :=
    tentacle_rim_and_pole_bounds hn f
  have hsp_lt : (n - 1) + 0 < n := by omega
  have hEh_eq : Eh = ∑ p : Fin (2 * n - 2) × Fin (2 * n - 1),
      (f (tentCongPair hn (.intH p)).1 - f (tentCongPair hn (.intH p)).2) ^ 2 := by
    dsimp [Eh, Eh_row, chainEnergy1D]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g, tentCongPair]; ring
  have hEv_eq : Ev = ∑ p : Fin (2 * n - 1) × Fin (2 * n - 2),
      (f (tentCongPair hn (.intV p)).1 - f (tentCongPair hn (.intV p)).2) ^ 2 := by
    dsimp [Ev, Ev_col, chainEnergy1D]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ ?_
    dsimp [g, tentCongPair]; ring
  have hE_tot_eq : (∑ idx : TentCongEdgeIdx n s,
      (f (tentCongPair hn idx).1 - f (tentCongPair hn idx).2) ^ 2) =
      Eh + Ev + E_rPA + E_rNA + E_rPB + E_rNB + E_pole + E_tent := by
    rw [← (tentCongEdgeEquivSum n s).symm.sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    rw [hEh_eq, hEv_eq]
    dsimp [tentCongEdgeEquivSum, E_rPA, E_rNA, E_rPB, E_rNB, E_pole, E_tent]
    ring
  have hE_parts_nn : 0 ≤ E_rPA ∧ 0 ≤ E_rNA ∧ 0 ≤ E_rPB ∧ 0 ≤ E_rNB ∧ 0 ≤ E_pole ∧ 0 ≤ E_tent :=
    ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
     Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
     sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hpole_deg4 : deg_fn (Sum.inl (octFundMap hn .poleNegX)) = 4 := by
    have hpx : octX (octFundMap hn .poleNegX) = -(n : ℤ) := by
      obtain ⟨hx, _, _⟩ := octGridPsi_xyz n (n : ℤ) (n : ℤ)
        (octFundCoord_bounds hn .poleNegX).1 (octFundCoord_bounds hn .poleNegX).2
      change octX (octFundMap hn .poleNegX) = _ at hx
      rw [hx]; omega
    have hnot_base : ¬ ∃ j : Fin 3, octBaseVert n hn j = octFundMap hn .poleNegX := by
      rintro ⟨j, hj⟩
      have hxp : octX (octBaseVert n hn j) = -(n : ℤ) := (congrArg octX hj).trans hpx
      obtain ⟨bx, _, _⟩ := octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt j
      change octX (octBaseVert n hn j) = _ at bx
      rw [bx] at hxp
      rcases fin3_cases_tent j with rfl | rfl | rfl <;> (dsimp [octSgn] at hxp; omega)
    have hax : |octX (octFundMap hn .poleNegX)| = (n : ℤ) := by
      rw [hpx, abs_neg, Int.abs_natCast]
    rw [hdeg_oct, ite_eq_right_iff.mpr fun h ↦ (hnot_base h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inl hax)).elim]
  -- Split `TentacleVert = OctSubVert ⊕ (Fin s × Fin 3)`:
  rw [Fintype.sum_sum_type]
  -- Base `OctSubVert` sum: `deg ≤ 6` everywhere except `+2` on `u₁, u₂` and `= 4` on `poleNegX`:
  let eFund : OctFundIdx n ≃ OctSubVert n := Equiv.ofBijective _ (octFundMap_bijective hn)
  have hbase_total_ub : (∑ q : OctSubVert n, (deg_fn (Sum.inl q) : ℝ) * (f (Sum.inl q) - μ) ^ 2) ≤
      (10 * (n : ℝ) ^ 2 + (280 / 3 : ℝ) * (n : ℝ) - 55) * (Eh + Ev) +
      (56 * (n : ℝ) - 42) * E_rPA +
      (24 * (n : ℝ) - 18) * (E_rNA + E_rPB + E_rNB) + 8 * E_pole := by
    have hdeg_split : ∀ q : OctSubVert n,
        (deg_fn (Sum.inl q) : ℝ) * (f (Sum.inl q) - μ) ^ 2 ≤
          (if q = octFundMap hn .poleNegX then 4 else 6) * (f (Sum.inl q) - μ) ^ 2 +
          (if q = octBaseVert n hn 1 then 2 * (f (Sum.inl q) - μ) ^ 2 else 0) +
          (if q = octBaseVert n hn 2 then 2 * (f (Sum.inl q) - μ) ^ 2 else 0) := by
      intro q
      set sq_q := (f (Sum.inl q) - μ) ^ 2
      have hsq_nn : 0 ≤ sq_q := sq_nonneg _
      by_cases hp : q = octFundMap hn .poleNegX
      · rw [ite_eq_left_iff.mpr fun hn_p ↦ (hn_p hp).elim, hp, hpole_deg4]; push_cast
        have hif1 : 0 ≤ (if octFundMap hn .poleNegX = octBaseVert n hn 1 then
            2 * sq_q else 0) := by split_ifs <;> positivity
        have hif2 : 0 ≤ (if octFundMap hn .poleNegX = octBaseVert n hn 2 then
            2 * sq_q else 0) := by split_ifs <;> positivity
        linarith only [hif1, hif2]
      · rw [ite_eq_right_iff.mpr fun hp' ↦ (hp hp').elim]
        by_cases h1 : q = octBaseVert n hn 1
        · have hdeg8 : deg_fn (Sum.inl q) ≤ 8 := by
            rw [h1, hdeg_oct]; split_ifs <;> omega
          have hd_r : (deg_fn (Sum.inl q) : ℝ) ≤ 8 := by exact_mod_cast hdeg8
          rw [ite_eq_left_iff.mpr fun hn1 ↦ (hn1 h1).elim]
          have hnn_if : 0 ≤ (if q = octBaseVert n hn 2 then 2 * sq_q else 0) := by
            split_ifs <;> positivity
          have hm := mul_le_mul_of_nonneg_right hd_r hsq_nn
          linarith only [hm, hnn_if]
        · rw [ite_eq_right_iff.mpr fun h1' ↦ (h1 h1').elim, add_zero]
          by_cases h2 : q = octBaseVert n hn 2
          · have hdeg8 : deg_fn (Sum.inl q) ≤ 8 := by
              rw [h2, hdeg_oct]; split_ifs <;> omega
            have hd_r : (deg_fn (Sum.inl q) : ℝ) ≤ 8 := by exact_mod_cast hdeg8
            rw [ite_eq_left_iff.mpr fun hn2 ↦ (hn2 h2).elim]
            have hm := mul_le_mul_of_nonneg_right hd_r hsq_nn
            linarith only [hm]
          · rw [ite_eq_right_iff.mpr fun h2' ↦ (h2 h2').elim, add_zero]
            have hdeg6 : deg_fn (Sum.inl q) ≤ 6 := by
              rw [hdeg_oct]
              split_ifs with hsp h0
              · omega
              · exfalso
                obtain ⟨j, rfl⟩ := hsp
                rcases fin3_cases_tent j with rfl | rfl | rfl
                · exact h0 rfl
                · exact h1 rfl
                · exact h2 rfl
              · omega
              · omega
            have hd_r : (deg_fn (Sum.inl q) : ℝ) ≤ 6 := by exact_mod_cast hdeg6
            exact mul_le_mul_of_nonneg_right hd_r hsq_nn
    calc (∑ q : OctSubVert n, (deg_fn (Sum.inl q) : ℝ) * (f (Sum.inl q) - μ) ^ 2)
        ≤ ∑ q : OctSubVert n,
            ((if q = octFundMap hn .poleNegX then 4 else 6) * (f (Sum.inl q) - μ) ^ 2 +
            (if q = octBaseVert n hn 1 then 2 * (f (Sum.inl q) - μ) ^ 2 else 0) +
            (if q = octBaseVert n hn 2 then 2 * (f (Sum.inl q) - μ) ^ 2 else 0)) :=
          Finset.sum_le_sum fun q _ ↦ hdeg_split q
      _ = (∑ u : OctFundIdx n,
            (if octFundMap hn u = octFundMap hn .poleNegX then 4 else 6) *
              (f (Sum.inl (octFundMap hn u)) - μ) ^ 2) +
          2 * (f (Sum.inl (octBaseVert n hn 1)) - μ) ^ 2 +
          2 * (f (Sum.inl (octBaseVert n hn 2)) - μ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [← eFund.sum_comp]
          rfl
      _ = 6 * (∑ p : Fin (2 * n - 1) × Fin (2 * n - 1), (g p.1 p.2 - μ) ^ 2) +
          6 * (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosA k))) - μ) ^ 2) +
          6 * (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegA k))) - μ) ^ 2) +
          6 * (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimPosB k))) - μ) ^ 2) +
          6 * (∑ k : Fin n, (f (Sum.inl (octFundMap hn (.rimNegB k))) - μ) ^ 2) +
          4 * (f (Sum.inl (octFundMap hn .poleNegX)) - μ) ^ 2 +
          2 * (f (Sum.inl (octBaseVert n hn 1)) - μ) ^ 2 +
          2 * (f (Sum.inl (octBaseVert n hn 2)) - μ) ^ 2 := by
          have hinj_f := (octFundMap_bijective hn).1
          have hite_u : ∀ u : OctFundIdx n,
              (if octFundMap hn u = octFundMap hn .poleNegX then (4 : ℝ) else 6) =
                if u = .poleNegX then 4 else 6 := fun u ↦ by
            by_cases h : u = .poleNegX
            · subst h; simp
            · have hne : octFundMap hn u ≠ octFundMap hn .poleNegX := fun he ↦ h (hinj_f he)
              simp only [h, hne, ↓reduceIte]
          simp_rw [hite_u]
          rw [← (octFundEquivSum n).symm.sum_comp]
          simp only [Fintype.sum_sum_type, Fintype.sum_unique]
          dsimp [octFundEquivSum, g]
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ _ := by
          linarith only [hint_var, hrimPA_ub, hrimNA_ub, hrimPB_ub, hrimNB_ub, hpole_ub,
            hu1_sq, hu2_sq]
  -- 5. Tentacle vertices `Fin s × Fin 3` (`deg ≤ 6`):
  have htent_total_ub : (∑ p : Fin s × Fin 3, (deg_fn (Sum.inr p) : ℝ) * (f (Sum.inr p) - μ) ^ 2) ≤
      12 * (s : ℝ) ^ 2 * E_tent + (20 * (n : ℝ) * (s : ℝ) + 18 * (s : ℝ)) * (Eh + Ev) := by
    let h_ch (j : Fin 3) (m : Fin (s + 1)) : ℝ := f (tentacleEmbedVert n s hn (m, j))
    have hE_tent_eq : (∑ j : Fin 3, chainEnergy1D (h_ch j)) = E_tent := by
      dsimp [chainEnergy1D, h_ch, E_tent, tentCongPair]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs1 : s + 1 - 1 = s := by omega
      refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun m₁ _ m₂ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun m _ ↦ ?_
      ring
    have hp_le : ∀ r : Fin s, ∀ j : Fin 3,
        (deg_fn (Sum.inr (r, j)) : ℝ) * (f (Sum.inr (r, j)) - μ) ^ 2 ≤
          12 * (s : ℝ) * chainEnergy1D (h_ch j) +
          12 * (f (Sum.inl (octBaseVert n hn j)) - μ) ^ 2 := by
      intro r j
      have hd6 : (deg_fn (Sum.inr (r, j)) : ℝ) ≤ 6 := by
        rw [hdeg_tent]; split_ifs <;> norm_num
      have hsplit2 : (f (Sum.inr (r, j)) - μ) ^ 2 ≤
          2 * (h_ch j ⟨r.1 + 1, by omega⟩ - h_ch j ⟨0, by omega⟩) ^ 2 +
          2 * (f (Sum.inl (octBaseVert n hn j)) - μ) ^ 2 := by
        have h1 : h_ch j ⟨r.1 + 1, by omega⟩ = f (Sum.inr (r, j)) := rfl
        have h0 : h_ch j ⟨0, by omega⟩ = f (Sum.inl (octBaseVert n hn j)) := rfl
        rw [h1, h0]
        have hsq := sq_nonneg ((f (Sum.inr (r, j)) - f (Sum.inl (octBaseVert n hn j))) -
          (f (Sum.inl (octBaseVert n hn j)) - μ))
        nlinarith only [hsq]
      have hch_le : (h_ch j ⟨r.1 + 1, by omega⟩ - h_ch j ⟨0, by omega⟩) ^ 2 ≤
          (s : ℝ) * chainEnergy1D (h_ch j) := by
        refine (chain1D_diff_sq_le (h_ch j) ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩).trans ?_
        have hr_le : Int.natAbs ((((r.1 + 1 : ℕ) : ℤ) - 0)) ≤ s := by have := r.2; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le) (chainEnergy1D_nonneg _)
      have hm := mul_le_mul_of_nonneg_right hd6 (sq_nonneg (f (Sum.inr (r, j)) - μ))
      linarith only [hm, hsplit2, hch_le]
    calc (∑ p : Fin s × Fin 3, (deg_fn (Sum.inr p) : ℝ) * (f (Sum.inr p) - μ) ^ 2)
        = ∑ r : Fin s, ∑ j : Fin 3, (deg_fn (Sum.inr (r, j)) : ℝ) * (f (Sum.inr (r, j)) - μ) ^ 2 :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _r : Fin s, ∑ j : Fin 3,
            (12 * (s : ℝ) * chainEnergy1D (h_ch j) +
              12 * (f (Sum.inl (octBaseVert n hn j)) - μ) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ hp_le r j
      _ = 12 * (s : ℝ) ^ 2 * E_tent +
            12 * (s : ℝ) * (∑ j : Fin 3, (f (Sum.inl (octBaseVert n hn j)) - μ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE_tent_eq, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 12 * (s : ℝ) ^ 2 * E_tent + (20 * (n : ℝ) * (s : ℝ) + 18 * (s : ℝ)) * (Eh + Ev) := by
          rw [Fin.sum_univ_three]
          have hsum3 : (f (Sum.inl (octBaseVert n hn 0)) - μ) ^ 2 +
              (f (Sum.inl (octBaseVert n hn 1)) - μ) ^ 2 +
              (f (Sum.inl (octBaseVert n hn 2)) - μ) ^ 2 ≤
              ((5 / 3 : ℝ) * (n : ℝ) + 3 / 2) * (Eh + Ev) := by
            linarith only [hu0_sq, hu1_sq, hu2_sq]
          have hs_nn : (0 : ℝ) ≤ 12 * (s : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_left hsum3 hs_nn
          have hm' : 12 * (s : ℝ) * (((5 / 3 : ℝ) * (n : ℝ) + 3 / 2) * (Eh + Ev)) =
              (20 * (n : ℝ) * (s : ℝ) + 18 * (s : ℝ)) * (Eh + Ev) := by ring
          linarith only [hm, hm']
  -- 6. Final coefficient comparison against `12 * n^2 + 72 * n * s`:
  rw [hE_tot_eq]
  set C_max := 12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ)
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsn_r : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_int : (10 * (n : ℝ) ^ 2 + (280 / 3 : ℝ) * (n : ℝ) - 55) +
      (20 * (n : ℝ) * (s : ℝ) + 18 * (s : ℝ)) ≤ C_max := by
    dsimp only [C_max]
    have hprod : 0 ≤ ((s : ℝ) - 2) * (52 * (n : ℝ) - 18) :=
      mul_nonneg (by linarith only [hs_r]) (by linarith only [hn_r])
    nlinarith only [hs_r, hn_r, hprod]
  have hc_rPA : 56 * (n : ℝ) - 42 ≤ C_max := by
    dsimp only [C_max]; nlinarith only [hs_r, hn_r]
  have hc_rim : 24 * (n : ℝ) - 18 ≤ C_max := by
    dsimp only [C_max]; nlinarith only [hs_r, hn_r]
  have hc_pole : (8 : ℝ) ≤ C_max := by
    dsimp only [C_max]; nlinarith only [hs_r, hn_r]
  have hc_tent : 12 * (s : ℝ) ^ 2 ≤ C_max := by
    dsimp only [C_max]
    have hsq_sn := mul_le_mul hsn_r hsn_r (by positivity) (by positivity)
    nlinarith only [hs_r, hn_r, hsq_sn]
  obtain ⟨hnn1, hnn2, hnn3, hnn4, hnn5, hnn6⟩ := hE_parts_nn
  have hm_int := mul_le_mul_of_nonneg_right hc_int (add_nonneg hEh_nn hEv_nn)
  have hm_rPA := mul_le_mul_of_nonneg_right hc_rPA hnn1
  have hm_rim := mul_le_mul_of_nonneg_right hc_rim (add_nonneg (add_nonneg hnn2 hnn3) hnn4)
  have hm_pole := mul_le_mul_of_nonneg_right hc_pole hnn5
  have hm_tent := mul_le_mul_of_nonneg_right hc_tent hnn6
  linarith only [hbase_total_ub, htent_total_ub, hm_int, hm_rPA, hm_rim, hm_pole, hm_tent]

-- tier: T2
theorem antiprismTentacle_spectralGapRW_ge (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    (84 * (n : ℝ) ^ 2)⁻¹ ≤ (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ∧
    (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ≤
      spectralGapRW (antiprismTentacle n s hs hsn) := by
  have hn : 2 ≤ n := hs.trans hsn
  have hfirst : (84 * (n : ℝ) ^ 2)⁻¹ ≤ (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ :=
    v7_tentacle_rw_denom_bound (by exact_mod_cast hs) (by exact_mod_cast hsn)
  refine ⟨hfirst, ?_⟩
  suffices ∀ (H : ConvexPolytope 3) (eV : TentacleVert n s ≃ H.Vertex),
      H.oneSkeleton.edgeFinset.card = 12 * n ^ 2 + 9 * s →
      (∀ u v : TentacleVert n s, H.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = u ∧ tentacleTri n s hs hn t j = v) →
      (∀ q : OctSubVert n,
        H.oneSkeleton.degree (eV (Sum.inl q)) =
          if (∃ j : Fin 3, octBaseVert n hn j = q) then
            (if q = octBaseVert n hn 0 then 6 else 8)
          else
            (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6)) →
      (∀ p : Fin s × Fin 3,
        H.oneSkeleton.degree (eV (Sum.inr p)) = if p.1.1 = s - 1 then 4 else 6) →
      (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ≤ spectralGapRW H by
    obtain ⟨_, _, _, hE_eq, _, eV, _, hadj_iff, hdeg_oct, hdeg_tent⟩ :=
      antiprismTentacle_card_and_maxDegree n s hs hsn
    exact this (antiprismTentacle n s hs hsn) eV hE_eq hadj_iff hdeg_oct hdeg_tent
  intro H eV hE_eq hadj_iff hdeg_oct hdeg_tent
  obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ := simpleRandomWalk_reversible_spec H (by decide)
  have hE_pos : 0 < (H.oneSkeleton.edgeFinset.card : ℝ) := by
    rw [hE_eq]; exact_mod_cast (by nlinarith : 0 < 12 * n ^ 2 + 9 * s)
  set C_den := 12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ)
  have hC_pos : 0 < C_den := by
    dsimp [C_den]
    have : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : 0 ≤ (s : ℝ) := by positivity
    positivity
  obtain ⟨hinj_sym, hadj_cong⟩ := tentCongSym2_inj_and_adj hs hn
  refine le_csInf (graphRayleighSet_nonempty H (by decide) (conductanceRW H) hstat_pos hstat_sum) ?_
  rintro q_ray ⟨f, hvar_pos, rfl⟩
  rw [ ← one_div, div_le_div_iff₀ hC_pos hvar_pos, one_mul,
    graphDirichletForm_conductanceRW_eq H f]
  obtain ⟨μ, hpoinc⟩ := tentacle_poincare_sum_bound hs hsn
    (fun w ↦ H.oneSkeleton.degree (eV w)) hdeg_oct hdeg_tent (fun w ↦ f (eV w))
  -- Relate `discreteVar H (stationaryRW H) f` to the degree-weighted sum at `μ`:
  have hvar_ub : 2 * (H.oneSkeleton.edgeFinset.card : ℝ) * discreteVar H (stationaryRW H) f ≤
      ∑ w : TentacleVert n s, (H.oneSkeleton.degree (eV w) : ℝ) * (f (eV w) - μ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (discreteVar_le_sum_sub_sq H hstat_sum f μ)
      (by positivity : 0 ≤ 2 * (H.oneSkeleton.edgeFinset.card : ℝ))
    refine h1.trans_eq ?_
    rw [Finset.mul_sum, ← eV.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change 2 * (H.oneSkeleton.edgeFinset.card : ℝ) *
      ((f (eV w) - μ) ^ 2 *
        ((H.oneSkeleton.degree (eV w) : ℝ) / (2 * (H.oneSkeleton.edgeFinset.card : ℝ)))) = _
    field_simp [hE_pos.ne']
  -- Embed `TentCongEdgeIdx n s` into `H.oneSkeleton.edgeFinset`:
  let edgeOfIdx (idx : TentCongEdgeIdx n s) : Sym2 H.Vertex :=
    s(eV (tentCongPair hn idx).1, eV (tentCongPair hn idx).2)
  have hedge_inj : Function.Injective edgeOfIdx := by
    intro a b heq
    have hmap : Sym2.map eV s((tentCongPair hn a).1, (tentCongPair hn a).2) =
        Sym2.map eV s((tentCongPair hn b).1, (tentCongPair hn b).2) := heq
    exact hinj_sym ((Sym2.map.injective eV.injective) hmap)
  have hedge_mem : ∀ idx : TentCongEdgeIdx n s, edgeOfIdx idx ∈ H.oneSkeleton.edgeFinset := by
    intro idx
    exact H.oneSkeleton.mem_edgeFinset.mpr ((hadj_iff _ _).mpr (hadj_cong idx))
  have hcong_le_edges :
      (∑ idx : TentCongEdgeIdx n s,
        (f (eV (tentCongPair hn idx).1) - f (eV (tentCongPair hn idx).2)) ^ 2) ≤
      ∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f e := by
    have hcongr : ∀ idx : TentCongEdgeIdx n s,
        (f (eV (tentCongPair hn idx).1) - f (eV (tentCongPair hn idx).2)) ^ 2 =
          tentEdgeDiffSq f (edgeOfIdx idx) := fun _ ↦ rfl
    simp_rw [hcongr]
    rw [← Finset.sum_image (f := tentEdgeDiffSq f) (fun x _ y _ h ↦ hedge_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ tentEdgeDiffSq_nonneg f e
    intro e he
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he
    exact hedge_mem idx
  have hchain := hvar_ub.trans (hpoinc.trans (mul_le_mul_of_nonneg_left hcong_le_edges hC_pos.le))
  have h2E_pos : 0 < 2 * (H.oneSkeleton.edgeFinset.card : ℝ) := by positivity
  have hdiv := (le_div_iff₀ h2E_pos).mpr (by linarith :
    discreteVar H (stationaryRW H) f * (2 * (H.oneSkeleton.edgeFinset.card : ℝ)) ≤
      (∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f e) * C_den)
  linarith [show ((∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f e) * C_den) /
      (2 * (H.oneSkeleton.edgeFinset.card : ℝ)) =
    1 / (2 * (H.oneSkeleton.edgeFinset.card : ℝ)) *
      (∑ e ∈ H.oneSkeleton.edgeFinset, tentEdgeDiffSq f e) * C_den by ring]

end SpectralGapLowerBound

/-! ### 3. Unconditional Simpliciality of `C.P_can` and Separating Antiprism Belt Hyperplanes -/

section CanonicalSimplicialAndBelts

-- tier: T1
private lemma vandermonde_quad_zero_tent {a b c x₁ x₂ x₃ : ℝ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (e1 : a + b * x₁ + c * x₁ ^ 2 = 0)
    (e2 : a + b * x₂ + c * x₂ ^ 2 = 0)
    (e3 : a + b * x₃ + c * x₃ ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc_prod : c * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) = 0 := by
    linear_combination -((x₂ - x₃) * e1 + (x₃ - x₁) * e2 + (x₁ - x₂) * e3)
  have hd_ne : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
      (sub_ne_zero.mpr h13.symm)
  have hc0 : c = 0 := (mul_eq_zero.mp hc_prod).resolve_right hd_ne
  rw [hc0, zero_mul, add_zero] at e1 e2
  have hb_prod : b * (x₁ - x₂) = 0 := by linear_combination e1 - e2
  have hb0 : b = 0 := (mul_eq_zero.mp hb_prod).resolve_right (sub_ne_zero.mpr h12)
  rw [hb0, zero_mul, add_zero] at e1
  exact ⟨e1, hb0, hc0⟩

-- tier: T2
private lemma exists_separating_moment_vec (Q : ConvexPolytope 3) :
    ∃ w₀ : Euc 3, ∀ u v : Q.Vertex, u ≠ v → ⟪w₀, u.1 - v.1⟫ ≠ 0 := by
  set N₀ := Fintype.card Q.Vertex
  set M := 2 * N₀ ^ 2 + 1
  let w_fn (k : Fin M) : Euc 3 := WithLp.toLp 2 ![1, (k.1 : ℝ), (k.1 : ℝ) ^ 2]
  by_contra hall
  push Not at hall
  let S_pairs : Finset (Q.Vertex × Q.Vertex) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let Fib (p : Q.Vertex × Q.Vertex) : Finset (Fin M) :=
    Finset.univ.filter fun k ↦ ⟪w_fn k, p.1.1 - p.2.1⟫ = 0
  have hcov : (Finset.univ : Finset (Fin M)) ⊆ S_pairs.biUnion Fib := by
    intro k _
    obtain ⟨u, v, huv, h0⟩ := hall (w_fn k)
    exact Finset.mem_biUnion.mpr ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hfib_le2 : ∀ p ∈ S_pairs, (Fib p).card ≤ 2 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hT_card
    obtain ⟨k₁, k₂, k₃, hk12, hk13, hk23, rfl⟩ := hT_card
    have hin3 : ∀ (k : Fin M) (d : Euc 3),
        ⟪w_fn k, d⟫ = d 0 + d 1 * (k.1 : ℝ) + d 2 * (k.1 : ℝ) ^ 2 := fun k d ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w_fn, mul_comm]
    have e1 : (p.1.1 - p.2.1) 0 + (p.1.1 - p.2.1) 1 * (k₁.1 : ℝ) +
        (p.1.1 - p.2.1) 2 * (k₁.1 : ℝ) ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have e2 : (p.1.1 - p.2.1) 0 + (p.1.1 - p.2.1) 1 * (k₂.1 : ℝ) +
        (p.1.1 - p.2.1) 2 * (k₂.1 : ℝ) ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have e3 : (p.1.1 - p.2.1) 0 + (p.1.1 - p.2.1) 1 * (k₃.1 : ℝ) +
        (p.1.1 - p.2.1) 2 * (k₃.1 : ℝ) ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have hr_ne : ∀ {a b : Fin M}, a ≠ b → (a.1 : ℝ) ≠ (b.1 : ℝ) := fun h he ↦
      h (Fin.ext (Nat.cast_injective he))
    obtain ⟨hd0, hd1, hd2⟩ :=
      vandermonde_quad_zero_tent (hr_ne hk12) (hr_ne hk13) (hr_ne hk23) e1 e2 e3
    have hd_zero : p.1.1 - p.2.1 = 0 := by
      ext r; fin_cases r <;> simp [hd0, hd1, hd2]
    exact hp_ne (Subtype.ext (sub_eq_zero.mp hd_zero))
  have hS_le : S_pairs.card ≤ N₀ ^ 2 := by
    calc S_pairs.card ≤ (Finset.univ : Finset (Q.Vertex × Q.Vertex)).card :=
          Finset.card_filter_le _ _
      _ = N₀ ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  have hM_le : M ≤ 2 * N₀ ^ 2 := by
    calc M = (Finset.univ : Finset (Fin M)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ (S_pairs.biUnion Fib).card := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ S_pairs, (Fib p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S_pairs, 2 := Finset.sum_le_sum hfib_le2
      _ = S_pairs.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N₀ ^ 2 * 2 := Nat.mul_le_mul_right 2 hS_le
      _ = 2 * N₀ ^ 2 := mul_comm _ 2
  dsimp [M] at hM_le
  omega

-- tier: T2
private lemma facet_compl_connected (Q : ConvexPolytope 3) (F : Q.Facet) :
    (Finset.univ \ F.vertices).Nonempty ∧
    ∀ u ∈ Finset.univ \ F.vertices, ∀ v ∈ Finset.univ \ F.vertices,
      ∃ p : Q.oneSkeleton.Walk u v, ∀ z ∈ p.support, z ∉ F.vertices := by
  obtain ⟨c_int, hc_int⟩ := Q.interior_nonempty
  obtain ⟨n_F, d_F, _, hd_pos, hon_F, _⟩ := F.exists_unit_normal hc_int
  obtain ⟨ℓ_F, hℓ_F⟩ := F.isExposed F.nonempty
  obtain ⟨u₀, hu₀⟩ := F.vertices_nonempty
  set M_val := ℓ_F u₀.1
  have hu₀_car : u₀.1 ∈ F.carrier := (F.mem_vertices_iff u₀).mp hu₀
  have hℓ_le_M : ∀ x ∈ Q.carrier, ℓ_F x ≤ M_val := (hℓ_F ▸ hu₀_car).2
  have hℓ_on_F : ∀ u ∈ F.vertices, ℓ_F u.1 = M_val := fun u hu ↦ by
    have hu_car := (F.mem_vertices_iff u).mp hu
    exact le_antisymm (hℓ_le_M u.1 u.2.1) ((hℓ_F ▸ hu_car).2 u₀.1 u₀.2.1)
  have hℓ_lt_off : ∀ v : Q.Vertex, v ∉ F.vertices → ℓ_F v.1 < M_val := fun v hv ↦ by
    refine lt_of_le_of_ne (hℓ_le_M v.1 v.2.1) fun heq ↦ hv ?_
    rw [F.mem_vertices_iff, hℓ_F]
    exact ⟨v.2.1, fun z hz ↦ (hℓ_le_M z hz).trans_eq heq.symm⟩
  have hsdiff_ne : (Finset.univ \ F.vertices).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_F : ∀ v : Q.Vertex, v ∈ F.vertices := fun v ↦ by
      by_contra hv
      have hm : v ∈ Finset.univ \ F.vertices := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hemp] at hm; exact Finset.notMem_empty v hm
    have hc_mem_Q : c_int ∈ convexHull ℝ Q.vertices :=
      Q.carrier_eq_convexHull_vertices ▸ interior_subset hc_int
    have hsub_d : convexHull ℝ Q.vertices ⊆ {y : Euc 3 | ⟪n_F, y - c_int⟫ = d_F} :=
      convexHull_min
        (fun x hx ↦ hon_F x ((F.mem_vertices_iff ⟨x, hx⟩).mp (hall_F ⟨x, hx⟩)))
        (fun x₁ hx₁ x₂ hx₂ a b _ _ hab ↦ by
          show ⟪n_F, (a • x₁ + b • x₂) - c_int⟫ = d_F
          have hs : (a • x₁ + b • x₂) - c_int = a • (x₁ - c_int) + b • (x₂ - c_int) := by
            calc (a • x₁ + b • x₂) - c_int = (a • x₁ + b • x₂) - (a + b) • c_int := by
                  rw [hab, one_smul]
              _ = _ := by module
          rw [hs, inner_add_right, inner_smul_right, inner_smul_right]
          change a * ⟪n_F, x₁ - c_int⟫ + b * ⟪n_F, x₂ - c_int⟫ = d_F
          rw [hx₁, hx₂, ← add_mul, hab, one_mul])
    have h0_eq : ⟪n_F, c_int - c_int⟫ = d_F := hsub_d hc_mem_Q
    rw [sub_self, inner_zero_right] at h0_eq
    linarith
  refine ⟨hsdiff_ne, ?_⟩
  obtain ⟨v₀, hv₀_sd⟩ := hsdiff_ne
  have hv₀_not : v₀ ∉ F.vertices := (Finset.mem_sdiff.mp hv₀_sd).2
  obtain ⟨w₀, hw₀⟩ := exists_separating_moment_vec Q
  let S_diff : Finset (Q.Vertex × Q.Vertex) :=
    Finset.univ.filter fun p ↦ ℓ_F p.1.1 ≠ ℓ_F p.2.1
  have hS_ne : S_diff.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [hℓ_on_F u₀ hu₀]; exact (hℓ_lt_off v₀ hv₀_not).ne'⟩⟩
  set gap := S_diff.inf' hS_ne fun p ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|
  have hgap_pos : 0 < gap := by
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' hS_ne fun p ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|
    dsimp only [gap]; rw [hp_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  have hV_ne : (Finset.univ : Finset (Q.Vertex × Q.Vertex)).Nonempty :=
    ⟨(u₀, u₀), Finset.mem_univ _⟩
  set B := (Finset.univ : Finset (Q.Vertex × Q.Vertex)).sup' hV_ne
    (fun p ↦ |⟪w₀, p.1.1 - p.2.1⟫|) + 1
  have hB_pos : 0 < B := by
    have hge : 0 ≤ (Finset.univ : Finset (Q.Vertex × Q.Vertex)).sup' hV_ne
        (fun p ↦ |⟪w₀, p.1.1 - p.2.1⟫|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun p : Q.Vertex × Q.Vertex ↦ |⟪w₀, p.1.1 - p.2.1⟫|)
        (Finset.mem_univ (u₀, u₀)))
    dsimp [B]; linarith
  set ε := gap / (2 * B)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  let L : Euc 3 →L[ℝ] ℝ := (-ℓ_F) + ε • InnerProductSpace.toDual ℝ (Euc 3) w₀
  have hL_diff : ∀ a b : Q.Vertex, L a.1 - L b.1 = (ℓ_F b.1 - ℓ_F a.1) + ε * ⟪w₀, a.1 - b.1⟫ := by
    intro a b
    change (-ℓ_F a.1 + ε * ⟪w₀, a.1⟫) - (-ℓ_F b.1 + ε * ⟪w₀, b.1⟫) = _
    rw [inner_sub_right]; ring
  have hεw_lt : ∀ a b : Q.Vertex, |ε * ⟪w₀, a.1 - b.1⟫| < gap / 2 := fun a b ↦ by
    rw [abs_mul, abs_of_pos hε_pos]
    have hle_B : |⟪w₀, a.1 - b.1⟫| < B := by
      have h1 := Finset.le_sup' (fun p : Q.Vertex × Q.Vertex ↦ |⟪w₀, p.1.1 - p.2.1⟫|)
        (Finset.mem_univ (a, b))
      dsimp [B]; linarith
    calc ε * |⟪w₀, a.1 - b.1⟫| < ε * B := mul_lt_mul_of_pos_left hle_B hε_pos
      _ = gap / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
  have hL_inj : Function.Injective (fun z : Q.Vertex ↦ L z.1) := by
    intro a b hab
    by_contra hne
    have hd0 : L a.1 - L b.1 = 0 := sub_eq_zero.mpr hab
    rw [hL_diff] at hd0
    by_cases hℓ_eq : ℓ_F a.1 = ℓ_F b.1
    · rw [hℓ_eq, sub_self, zero_add] at hd0
      exact hw₀ a b hne ((mul_eq_zero.mp hd0).resolve_left hε_pos.ne')
    · have hmem : (a, b) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_eq⟩
      have hge_gap : gap ≤ |ℓ_F a.1 - ℓ_F b.1| :=
        Finset.inf'_le (fun p : Q.Vertex × Q.Vertex ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|) hmem
      have habs_eq : |ℓ_F a.1 - ℓ_F b.1| = |ε * ⟪w₀, a.1 - b.1⟫| := by
        have h1 : ℓ_F a.1 - ℓ_F b.1 = ε * ⟪w₀, a.1 - b.1⟫ := by linarith
        rw [h1]
      linarith [hεw_lt a b]
  have hL_sep : ∀ u ∈ F.vertices, ∀ v ∉ F.vertices, L u.1 < L v.1 := by
    intro u hu v hv
    have hu_eq := hℓ_on_F u hu
    have hv_lt := hℓ_lt_off v hv
    have hmem : (u, v) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hge_gap : gap ≤ |ℓ_F u.1 - ℓ_F v.1| :=
      Finset.inf'_le (fun p : Q.Vertex × Q.Vertex ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|) hmem
    rw [abs_of_pos (by linarith)] at hge_gap
    have herr := (abs_lt.mp (hεw_lt v u)).1
    have hd := hL_diff v u
    linarith
  have hQn : (Finset.univ : Finset Q.Vertex).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  obtain ⟨v_top, _, hv_top_eq⟩ := Finset.exists_mem_eq_sup' hQn (fun z : Q.Vertex ↦ L z.1)
  have hL_le_top : ∀ z : Q.Vertex, L z.1 ≤ L v_top.1 := fun z ↦
    (Finset.le_sup' (fun w : Q.Vertex ↦ L w.1) (Finset.mem_univ z)).trans_eq hv_top_eq
  have hexp_self : IsExposed ℝ Q.carrier Q.carrier := fun _ ↦ ⟨0, by simp⟩
  have hwalk_to_top : ∀ (k : ℕ) (v : Q.Vertex), v ∉ F.vertices →
      (Finset.univ.filter (fun w : Q.Vertex ↦ L v.1 < L w.1)).card ≤ k →
      ∃ p : Q.oneSkeleton.Walk v v_top, ∀ z ∈ p.support, z ∉ F.vertices := by
    intro k
    induction k with
    | zero =>
      intro v hv hcard0
      have hv_eq : v = v_top := by
        apply hL_inj
        apply le_antisymm (hL_le_top v)
        by_contra hlt; push Not at hlt
        have hm : v_top ∈ Finset.univ.filter (fun w : Q.Vertex ↦ L v.1 < L w.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hc := Finset.card_pos.mpr ⟨v_top, hm⟩
        omega
      subst hv_eq
      exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by simp at hz; subst hz; exact hv⟩
    | succ k ih =>
      intro v hv hcard
      by_cases hex : ∃ w : Q.Vertex, w.1 ∈ Q.carrier ∧ L v.1 < L w.1
      · obtain ⟨w, _, hadj, hlt_vw⟩ := Q.exists_adj_gt_of_lt hexp_self v.2.1 L hex
        have hw_not : w ∉ F.vertices := fun hwF ↦
          not_lt_of_gt hlt_vw (hL_sep w hwF v hv)
        have hssub : Finset.univ.filter (fun z : Q.Vertex ↦ L w.1 < L z.1) ⊂
            Finset.univ.filter (fun z : Q.Vertex ↦ L v.1 < L z.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, hlt_vw.trans (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ?_⟩
          have hm : w ∈ Finset.univ.filter (fun z : Q.Vertex ↦ L v.1 < L z.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt_vw⟩
          rw [← heq] at hm
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2
        have hlt_c := Finset.card_lt_card hssub
        obtain ⟨p_w, hp_w⟩ := ih w hw_not (by omega)
        refine ⟨SimpleGraph.Walk.cons hadj p_w, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hv
        · exact hp_w z hz'
      · push Not at hex
        have hv_eq : v = v_top :=
          hL_inj (le_antisymm (hL_le_top v) (hex v_top v_top.2.1))
        subst hv_eq
        exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by simp at hz; subst hz; exact hv⟩
  intro u hu v hv
  obtain ⟨pu, hpu⟩ := hwalk_to_top (Fintype.card Q.Vertex) u (Finset.mem_sdiff.mp hu).2
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  obtain ⟨pv, hpv⟩ := hwalk_to_top (Fintype.card Q.Vertex) v (Finset.mem_sdiff.mp hv).2
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  refine ⟨pu.append pv.reverse, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with h1 | h2
  · exact hpu z h1
  · have h2' := List.mem_of_mem_tail h2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
    exact hpv z h2'

-- tier: T2
private lemma facet_of_strict_plane_tri (Q : ConvexPolytope 3) (w : Fin 3 → Q.Vertex)
    (ν : Euc 3) (M_p : ℝ)
    (hc_ne : eucCross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0)
    (hon : ∀ i : Fin 3, ⟪ν, (w i).1⟫ = M_p)
    (hoff : ∀ z : Q.Vertex, z ∉ Finset.univ.image w → ⟪ν, z.1⟫ < M_p) :
    ∃ G : Q.Facet, G.vertices = Finset.univ.image w := by
  set S_w : Set (Euc 3) := Set.range fun i : Fin 3 ↦ (w i).1
  let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) ν
  have hℓ_apply : ∀ z : Euc 3, ℓ z = ⟪ν, z⟫ := fun _ ↦ rfl
  have hℓ_vert_le : ∀ z : Q.Vertex, ℓ z.1 ≤ M_p := fun z ↦ by
    by_cases hz : z ∈ Finset.univ.image w
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hon i).le
    · exact (hoff z hz).le
  have hℓ_le_Q : ∀ x ∈ Q.carrier, ℓ x ≤ M_p := by
    rw [Q.carrier_eq_convexHull_vertices]
    refine convexHull_min (fun x hx ↦ show x ∈ {y : Euc 3 | ℓ y ≤ M_p} from hℓ_vert_le ⟨x, hx⟩) ?_
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    show ℓ (a • x₁ + b • x₂) ≤ M_p
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x₁ + b * ℓ x₂ ≤ a * M_p + b * M_p :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = M_p := by rw [← add_mul, hab, one_mul]
  have hconv_eq : convexHull ℝ S_w = {x ∈ Q.carrier | ∀ z ∈ Q.carrier, ℓ z ≤ ℓ x} := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨(w i).2.1, fun z hz ↦ (hℓ_le_Q z hz).trans_eq (hon i).symm⟩
      · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        refine ⟨Q.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
        have h1 := hx₁.2 z hz; have h2 := hx₂.2 z hz
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
          _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
          _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
              add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    · rintro x ⟨hxQ, hx_max⟩
      have hx_eq : ⟪ν, x⟫ = M_p :=
        le_antisymm (hℓ_le_Q x hxQ) ((hon 0).symm.trans_le (hx_max (w 0).1 (w 0).2.1))
      rw [Q.carrier_eq_convexHull_vertices, convexHull_eq] at hxQ
      obtain ⟨ι, s_f, wt, q_f, hwt₀, hwt₁, hq_mem, hx_cm⟩ := hxQ
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt₁] at hx_cm
      subst hx_cm
      have hmem_Sw : ∀ j ∈ s_f, 0 < wt j → q_f j ∈ S_w := by
        intro j hj hwj_pos
        have hqj_V := hq_mem j hj
        let vj : Q.Vertex := ⟨q_f j, hqj_V⟩
        by_contra hnot
        have hvj_not : vj ∉ Finset.univ.image w := fun hm ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          exact hnot ⟨i, congrArg Subtype.val hi⟩
        have hlt_v : ⟪ν, q_f j⟫ < M_p := hoff vj hvj_not
        have hlt_sum : (∑ m ∈ s_f, wt m * ⟪ν, q_f m⟫) < ∑ m ∈ s_f, wt m * M_p := by
          refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, mul_lt_mul_of_pos_left hlt_v hwj_pos⟩
          exact mul_le_mul_of_nonneg_left (hℓ_vert_le ⟨q_f m, hq_mem m hm⟩) (hwt₀ m hm)
        rw [inner_sum] at hx_eq
        simp only [inner_smul_right] at hx_eq
        rw [← Finset.sum_mul, hwt₁, one_mul] at hlt_sum
        linarith
      let q' : ι → Euc 3 := fun j ↦ if 0 < wt j then q_f j else (w 0).1
      have hsum_q' : (∑ j ∈ s_f, wt j • q_f j) = ∑ j ∈ s_f, wt j • q' j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [q']
        split_ifs with hp
        · rfl
        · have hw0 : wt j = 0 := le_antisymm (not_lt.mp hp) (hwt₀ j hj)
          simp [hw0]
      rw [hsum_q']
      exact (convex_convexHull ℝ S_w).sum_mem hwt₀ hwt₁ fun j hj ↦ by
        dsimp only [q']
        split_ifs with hp
        · exact subset_convexHull ℝ S_w (hmem_Sw j hj hp)
        · exact subset_convexHull ℝ S_w ⟨0, rfl⟩
  have hfin2 : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ S_w)) + 1 = 3 := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    set u1 := (w 1).1 - (w 0).1
    set u2 := (w 2).1 - (w 0).1
    have hvspan_eq : vectorSpan ℝ S_w = Submodule.span ℝ ({u1, u2} : Set (Euc 3)) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨0, rfl⟩ : (w 0).1 ∈ S_w)]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rcases fin3_cases_tent i with rfl | rfl | rfl
        · simp
        · exact Submodule.subset_span (by simp [u1])
        · exact Submodule.subset_span (by simp [u2])
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨(w 1).1, ⟨1, rfl⟩, rfl⟩
        · exact Submodule.subset_span ⟨(w 2).1, ⟨2, rfl⟩, rfl⟩
    rw [hvspan_eq]
    have hli : LinearIndependent ℝ ![u1, u2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      dsimp at hg
      by_contra hgi
      fin_cases i
      · have hcross := congrArg (fun z ↦ eucCross3 z u2) hg
        have hc_add : eucCross3 (g 0 • u1 + g 1 • u2) u2 = g 0 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 (0 : Euc 3) u2 = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc_ne ((smul_eq_zero.mp hcross).resolve_left hgi)
      · have hcross := congrArg (fun z ↦ eucCross3 u1 z) hg
        have hc_add : eucCross3 u1 (g 0 • u1 + g 1 • u2) = g 1 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 u1 (0 : Euc 3) = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc_ne ((smul_eq_zero.mp hcross).resolve_left hgi)
    have hrange2 : Set.range ![u1, u2] = ({u1, u2} : Set (Euc 3)) := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hrange2, finrank_span_eq_card hli, Fintype.card_fin]
  let G : Q.Facet :=
    { carrier := convexHull ℝ S_w
      nonempty := ⟨(w 0).1, subset_convexHull ℝ S_w ⟨0, rfl⟩⟩
      isExposed := fun _ ↦ ⟨ℓ, hconv_eq⟩
      finrank_add_one := hfin2 }
  refine ⟨G, ?_⟩
  ext z
  simp only [ConvexPolytope.Facet.mem_vertices_iff, G, hconv_eq, Set.mem_sep_iff]
  constructor
  · rintro ⟨_, hz_max⟩
    by_contra hnot
    exact not_lt_of_ge (hz_max (w 0).1 (w 0).2.1) ((hoff z hnot).trans_eq (hon 0).symm)
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(w i).2.1, fun y hy ↦ (hℓ_le_Q y hy).trans_eq (hon i).symm⟩

-- tier: T2
private lemma threeCycle_plane_and_bary {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex)
    (hadj01 : C.P_can.oneSkeleton.Adj (w 0) (w 1))
    (hadj12 : C.P_can.oneSkeleton.Adj (w 1) (w 2))
    (hadj20 : C.P_can.oneSkeleton.Adj (w 2) (w 0)) :
    let x (i : Fin 3) : Euc 3 := C.r_mid⁻¹ • ((w i).1 - C.c)
    ∃ (ν : Euc 3) (d : ℝ),
      ‖ν‖ = 1 ∧ 0 ≤ d ∧ d < 1 ∧
      1 - d ^ 2 =
        C.canTangentLen (w 0) * C.canTangentLen (w 1) * C.canTangentLen (w 2) /
          (C.canTangentLen (w 0) + C.canTangentLen (w 1) + C.canTangentLen (w 2)) ∧
      eucCross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 ∧
      (∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d) ∧
      (∀ y : Euc 3, ⟪ν, y⟫ = d →
        ∃ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 1 ∧
          y = α 0 • x 0 + α 1 • x 1 + α 2 • x 2 ∧
          (‖y‖ ≤ 1 → 0 ≤ α 0 ∧ 0 ≤ α 1 ∧ 0 ≤ α 2)) := by
  intro x
  have hr_pos := C.r_mid_pos
  let t (i : Fin 3) : ℝ := C.canTangentLen (w i)
  have ht0 : 0 < t 0 := C.canTangentLen_pos (w 0)
  have ht1 : 0 < t 1 := C.canTangentLen_pos (w 1)
  have ht2 : 0 < t 2 := C.canTangentLen_pos (w 2)
  have htsum_pos : 0 < t 0 + t 1 + t 2 := by positivity
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hn3 : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hin3]; ring
  have hx_norm_sq : ∀ i : Fin 3, ⟪x i, x i⟫ = 1 + t i ^ 2 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq]
    dsimp [x, t]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), mul_pow,
      C.one_add_sq_canTangentLen (w i)]
    dsimp [CanonicalMidsphere3.canVertexNormRatio]
    rw [dist_eq_norm]; field_simp [hr_pos.ne']
  have hx_inner_adj : ∀ {i j : Fin 3}, C.P_can.oneSkeleton.Adj (w i) (w j) →
      ⟪x i, x j⟫ = 1 - t i * t j := by
    intro i j hadj
    have hlen := C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj
    have hxdiff : ‖x i - x j‖ = t i + t j := by
      have hs : x i - x j = C.r_mid⁻¹ • ((w i).1 - (w j).1) := by dsimp [x]; module
      rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hlen,
        inv_mul_cancel_left₀ hr_pos.ne']
    have hsq := norm_sub_sq_real (x i) (x j)
    rw [hxdiff, ← real_inner_self_eq_norm_sq (x i), ← real_inner_self_eq_norm_sq (x j),
      hx_norm_sq i, hx_norm_sq j] at hsq
    linarith
  have hx01 : ⟪x 0, x 1⟫ = 1 - t 0 * t 1 := hx_inner_adj hadj01
  have hx12 : ⟪x 1, x 2⟫ = 1 - t 1 * t 2 := hx_inner_adj hadj12
  have hx20 : ⟪x 2, x 0⟫ = 1 - t 2 * t 0 := hx_inner_adj hadj20
  have hx10 : ⟪x 1, x 0⟫ = 1 - t 0 * t 1 := by rw [real_inner_comm, hx01]
  have hx21 : ⟪x 2, x 1⟫ = 1 - t 1 * t 2 := by rw [real_inner_comm, hx12]
  have hx02 : ⟪x 0, x 2⟫ = 1 - t 2 * t 0 := by rw [real_inner_comm, hx20]
  set u1 := x 1 - x 0
  set u2 := x 2 - x 0
  set n_raw := eucCross3 u1 u2
  have hn_raw_sq : ‖n_raw‖ ^ 2 = 4 * t 0 * t 1 * t 2 * (t 0 + t 1 + t 2) := by
    have hlagr : ‖n_raw‖ ^ 2 = ⟪u1, u1⟫ * ⟪u2, u2⟫ - ⟪u1, u2⟫ ^ 2 := by
      rw [hn3 n_raw, hin3 u1 u1, hin3 u2 u2, hin3 u1 u2]
      dsimp [n_raw, eucCross3]; ring
    have hu11 : ⟪u1, u1⟫ = (t 0 + t 1) ^ 2 := by
      dsimp [u1]; rw [inner_sub_left, inner_sub_right, inner_sub_right,
        hx_norm_sq 1, hx_norm_sq 0, hx10, hx01]; ring
    have hu22 : ⟪u2, u2⟫ = (t 0 + t 2) ^ 2 := by
      dsimp [u2]; rw [inner_sub_left, inner_sub_right, inner_sub_right,
        hx_norm_sq 2, hx_norm_sq 0, hx20, hx02]; ring
    have hu12 : ⟪u1, u2⟫ = t 0 ^ 2 + t 0 * t 1 + t 0 * t 2 - t 1 * t 2 := by
      dsimp [u1, u2]; rw [inner_sub_left, inner_sub_right, inner_sub_right,
        hx12, hx10, hx02, hx_norm_sq 0]; ring
    rw [hlagr, hu11, hu22, hu12]; ring
  have hn_raw_pos : 0 < ‖n_raw‖ := by
    have hp4 : 0 < 4 * t 0 * t 1 * t 2 * (t 0 + t 1 + t 2) := by positivity
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn_raw_sq; linarith
  have hcross_orig_ne : eucCross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 := by
    intro h0
    have hsc : n_raw = (C.r_mid⁻¹ ^ 2) • eucCross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) := by
      have hu1_s : u1 = C.r_mid⁻¹ • ((w 1).1 - (w 0).1) := by dsimp [u1, x]; module
      have hu2_s : u2 = C.r_mid⁻¹ • ((w 2).1 - (w 0).1) := by dsimp [u2, x]; module
      dsimp only [n_raw]; rw [hu1_s, hu2_s]
      ext m; fin_cases m <;> simp [eucCross3] <;> ring
    rw [h0, smul_zero] at hsc
    exact hn_raw_pos.ne' (by rw [hsc, norm_zero])
  let ν₀ : Euc 3 := ‖n_raw‖⁻¹ • n_raw
  have hν₀_norm : ‖ν₀‖ = 1 := by
    dsimp [ν₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_raw_pos),
      inv_mul_cancel₀ hn_raw_pos.ne']
  let sgn : ℝ := if 0 ≤ ⟪ν₀, x 0⟫ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 ∧ |sgn| = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  let ν : Euc 3 := sgn • ν₀
  have hν_norm : ‖ν‖ = 1 := by
    dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, hsgn_sq.2, one_mul, hν₀_norm]
  set d := ⟪ν, x 0⟫
  have hd_nn : 0 ≤ d := by
    dsimp [d, ν, sgn]
    split_ifs with h
    · rw [one_smul]; exact h
    · rw [neg_one_smul, inner_neg_left]; linarith
  have hn_orth1 : ⟪n_raw, u1⟫ = 0 := by rw [hin3]; dsimp [n_raw, eucCross3]; ring
  have hn_orth2 : ⟪n_raw, u2⟫ = 0 := by rw [hin3]; dsimp [n_raw, eucCross3]; ring
  have hν_orth1 : ⟪ν, u1⟫ = 0 := by
    dsimp [ν, ν₀]; rw [real_inner_smul_left, real_inner_smul_left, hn_orth1, mul_zero, mul_zero]
  have hν_orth2 : ⟪ν, u2⟫ = 0 := by
    dsimp [ν, ν₀]; rw [real_inner_smul_left, real_inner_smul_left, hn_orth2, mul_zero, mul_zero]
  have hν_xi : ∀ i : Fin 3, ⟪ν, x i⟫ = d := fun i ↦ by
    rcases fin3_cases_tent i with rfl | rfl | rfl
    · rfl
    · have : x 1 = x 0 + u1 := by dsimp [u1]; abel
      rw [this, inner_add_right, hν_orth1, add_zero]
    · have : x 2 = x 0 + u2 := by dsimp [u2]; abel
      rw [this, inner_add_right, hν_orth2, add_zero]
  have hon_wi : ∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d := fun i ↦ by
    have hxi : (w i).1 - C.c = C.r_mid • x i := by
      dsimp [x]; rw [smul_inv_smul₀ hr_pos.ne']
    rw [hxi, inner_smul_right, hν_xi i]
  -- Weighted incenter `c_w = d • ν` and `1 - d^2 = t 0 * t 1 * t 2 / (t 0 + t 1 + t 2)`:
  let c_w : Euc 3 :=
    (2 * (t 0 + t 1 + t 2))⁻¹ • ((t 1 + t 2) • x 0 + (t 2 + t 0) • x 1 + (t 0 + t 1) • x 2)
  have hcw_nu : ⟪ν, c_w⟫ = d := by
    dsimp [c_w]
    simp only [inner_smul_right, inner_add_right, hν_xi]
    field_simp [htsum_pos.ne']; ring
  have hcw_xi : ∀ i : Fin 3,
      ⟪c_w, x i⟫ = 1 - t 0 * t 1 * t 2 / (t 0 + t 1 + t 2) := fun i ↦ by
    dsimp [c_w]
    simp only [real_inner_smul_left, inner_add_left]
    rcases fin3_cases_tent i with rfl | rfl | rfl
    · rw [hx_norm_sq 0, hx10, hx20]; field_simp [htsum_pos.ne']; ring
    · rw [hx01, hx_norm_sq 1, hx21]; field_simp [htsum_pos.ne']; ring
    · rw [hx02, hx12, hx_norm_sq 2]; field_simp [htsum_pos.ne']; ring
  have hcw_eq_dnu : c_w = d • ν := by
    set z_d := c_w - d • ν
    have hz_u1 : ⟪z_d, u1⟫ = 0 := by
      dsimp [z_d, u1]
      rw [inner_sub_left, inner_sub_right, hcw_xi 1, hcw_xi 0, sub_self,
        real_inner_smul_left, hν_orth1, mul_zero, sub_zero]
    have hz_u2 : ⟪z_d, u2⟫ = 0 := by
      dsimp [z_d, u2]
      rw [inner_sub_left, inner_sub_right, hcw_xi 2, hcw_xi 0, sub_self,
        real_inner_smul_left, hν_orth2, mul_zero, sub_zero]
    have hz_nu : ⟪z_d, ν⟫ = 0 := by
      dsimp [z_d]
      rw [inner_sub_left, real_inner_comm ν c_w, hcw_nu, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, sub_self]
    have hn_eq_nu : n_raw = (sgn * ‖n_raw‖) • ν := by
      dsimp [ν, ν₀]
      rw [smul_smul, smul_smul]
      have hc1 : sgn * ‖n_raw‖ * sgn * ‖n_raw‖⁻¹ = 1 := by
        calc sgn * ‖n_raw‖ * sgn * ‖n_raw‖⁻¹
            = sgn ^ 2 * (‖n_raw‖ * ‖n_raw‖⁻¹) := by ring
          _ = 1 := by rw [hsgn_sq.1, mul_inv_cancel₀ hn_raw_pos.ne', one_mul]
      rw [hc1, one_smul]
    have hz_nraw : ⟪z_d, n_raw⟫ = 0 := by
      rw [hn_eq_nu, inner_smul_right, hz_nu, mul_zero]
    have hbaccab : eucCross3 z_d n_raw = ⟪z_d, u2⟫ • u1 - ⟪z_d, u1⟫ • u2 := by
      rw [hin3 z_d u2, hin3 z_d u1]
      ext m; fin_cases m <;> simp [n_raw, eucCross3] <;> ring
    rw [hz_u2, hz_u1, zero_smul, zero_smul, sub_self] at hbaccab
    have hlagr_z : ‖z_d‖ ^ 2 * ‖n_raw‖ ^ 2 = ‖eucCross3 z_d n_raw‖ ^ 2 + ⟪z_d, n_raw⟫ ^ 2 := by
      rw [hn3 z_d, hn3 n_raw, hn3 (eucCross3 z_d n_raw), hin3 z_d n_raw]
      dsimp [eucCross3]; ring
    rw [hbaccab, norm_zero, hz_nraw] at hlagr_z
    have hz0 : ‖z_d‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right
      (sq_pos_of_pos hn_raw_pos).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz0))
  have hd_sq_id : 1 - d ^ 2 = t 0 * t 1 * t 2 / (t 0 + t 1 + t 2) := by
    have h1 : ⟪c_w, x 0⟫ = d ^ 2 := by
      rw [hcw_eq_dnu, real_inner_smul_left, hν_xi 0, sq]
    linarith [hcw_xi 0]
  have hd_lt1 : d < 1 := by
    have h1 : d ^ 2 < 1 := by
      have hpos_q : 0 < t 0 * t 1 * t 2 / (t 0 + t 1 + t 2) := by positivity
      linarith [hd_sq_id]
    nlinarith
  have hn_eq_nu_g : n_raw = (sgn * ‖n_raw‖) • ν := by
    dsimp [ν, ν₀]
    rw [smul_smul, smul_smul]
    have hc1 : sgn * ‖n_raw‖ * sgn * ‖n_raw‖⁻¹ = 1 := by
      calc sgn * ‖n_raw‖ * sgn * ‖n_raw‖⁻¹
          = sgn ^ 2 * (‖n_raw‖ * ‖n_raw‖⁻¹) := by ring
        _ = 1 := by rw [hsgn_sq.1, mul_inv_cancel₀ hn_raw_pos.ne', one_mul]
    rw [hc1, one_smul]
  -- Barycentric decomposition for any `y : Euc 3` with `⟪ν, y⟫ = d`:
  have hbary_plane : ∀ y : Euc 3, ⟪ν, y⟫ = d →
      ∃ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 1 ∧
        y = α 0 • x 0 + α 1 • x 1 + α 2 • x 2 ∧
        (‖y‖ ≤ 1 → 0 ≤ α 0 ∧ 0 ≤ α 1 ∧ 0 ≤ α 2) := by
    intro y hy
    have hvy_n : ⟪y - x 0, n_raw⟫ = 0 := by
      rw [hn_eq_nu_g, inner_smul_right, real_inner_comm ν (y - x 0), inner_sub_right, hy,
        hν_xi 0, sub_self, mul_zero]
    let α1 : ℝ := ⟪y - x 0, eucCross3 u2 n_raw⟫ / ‖n_raw‖ ^ 2
    let α2 : ℝ := ⟪y - x 0, eucCross3 n_raw u1⟫ / ‖n_raw‖ ^ 2
    let α : Fin 3 → ℝ := ![1 - α1 - α2, α1, α2]
    have hα_sum : α 0 + α 1 + α 2 = 1 := by dsimp [α]; ring
    have hcramer : ‖n_raw‖ ^ 2 • (y - x 0) =
        ⟪y - x 0, eucCross3 u2 n_raw⟫ • u1 + ⟪y - x 0, eucCross3 n_raw u1⟫ • u2 +
        ⟪y - x 0, n_raw⟫ • n_raw := by
      rw [hn3 n_raw, hin3 (y - x 0) (eucCross3 u2 n_raw),
        hin3 (y - x 0) (eucCross3 n_raw u1), hin3 (y - x 0) n_raw]
      ext m; fin_cases m <;> simp [n_raw, eucCross3] <;> ring
    rw [hvy_n, zero_smul, add_zero] at hcramer
    have hnsq_pos : 0 < ‖n_raw‖ ^ 2 := sq_pos_of_pos hn_raw_pos
    have hy_eq : y = α 0 • x 0 + α 1 • x 1 + α 2 • x 2 := by
      have hsc := congrArg ((‖n_raw‖ ^ 2)⁻¹ • ·) hcramer
      rw [inv_smul_smul₀ hnsq_pos.ne', smul_add, smul_smul, smul_smul] at hsc
      have ha1 : (‖n_raw‖ ^ 2)⁻¹ * ⟪y - x 0, eucCross3 u2 n_raw⟫ = α1 := div_eq_inv_mul _ _ |>.symm
      have ha2 : (‖n_raw‖ ^ 2)⁻¹ * ⟪y - x 0, eucCross3 n_raw u1⟫ = α2 := div_eq_inv_mul _ _ |>.symm
      rw [ha1, ha2] at hsc
      calc y = x 0 + (y - x 0) := by abel
        _ = x 0 + (α1 • (x 1 - x 0) + α2 • (x 2 - x 0)) := by rw [hsc]
        _ = α 0 • x 0 + α 1 • x 1 + α 2 • x 2 := by dsimp [α]; module
    refine ⟨α, hα_sum, hy_eq, fun hyn ↦ ?_⟩
    have hyn_sq : ⟪y, y⟫ ≤ 1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg y]
    have hy_norm_expand : ⟪y, y⟫ = 1 + 2 * ((α 0 * t 0) ^ 2 + (α 1 * t 1) ^ 2 + (α 2 * t 2) ^ 2) -
        (α 0 * t 0 + α 1 * t 1 + α 2 * t 2) ^ 2 := by
      conv_lhs => rw [hy_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        hx_norm_sq, hx01, hx10, hx12, hx21, hx20, hx02]
      linear_combination (α 0 + α 1 + α 2 + 1) * hα_sum
    set q0 := α 0 * t 0; set q1 := α 1 * t 1; set q2 := α 2 * t 2
    have hq_ineq : 2 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) ≤ (q0 + q1 + q2) ^ 2 := by linarith
    have hnot_all_neg : ¬ (q0 ≤ 0 ∧ q1 ≤ 0 ∧ q2 ≤ 0) := by
      rintro ⟨h0, h1, h2⟩
      have ha0 : α 0 ≤ 0 := nonpos_of_mul_nonpos_left h0 ht0
      have ha1 : α 1 ≤ 0 := nonpos_of_mul_nonpos_left h1 ht1
      have ha2 : α 2 ≤ 0 := nonpos_of_mul_nonpos_left h2 ht2
      linarith
    have hq_nn : 0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 := by
      have hid0 : (q0 + q1 + q2) ^ 2 - 2 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) =
          -q0 ^ 2 + 2 * q0 * (q1 + q2) - (q1 - q2) ^ 2 := by ring
      have hid1 : (q0 + q1 + q2) ^ 2 - 2 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) =
          -q1 ^ 2 + 2 * q1 * (q0 + q2) - (q0 - q2) ^ 2 := by ring
      have hid2 : (q0 + q1 + q2) ^ 2 - 2 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) =
          -q2 ^ 2 + 2 * q2 * (q0 + q1) - (q0 - q1) ^ 2 := by ring
      by_contra hneg
      rcases le_or_gt 0 q0 with h0p | h0n <;>
        rcases le_or_gt 0 q1 with h1p | h1n <;>
        rcases le_or_gt 0 q2 with h2p | h2n
      · exact hneg ⟨h0p, h1p, h2p⟩
      · have hs_q := sq_nonneg (q0 - q1)
        nlinarith only [hq_ineq, hid2, hs_q, h0p, h1p, h2n]
      · have hs_q := sq_nonneg (q0 - q2)
        nlinarith only [hq_ineq, hid1, hs_q, h0p, h1n, h2p]
      · have hs_q := sq_nonneg (q1 - q2)
        have h0_pos : 0 < q0 :=
          lt_of_le_of_ne h0p fun h0 ↦ hnot_all_neg ⟨h0.symm.le, h1n.le, h2n.le⟩
        have hm_neg := mul_neg_of_pos_of_neg h0_pos (add_neg h1n h2n)
        linarith only [hq_ineq, hid0, hs_q, sq_pos_of_pos h0_pos, hm_neg]
      · have hs_q := sq_nonneg (q1 - q2)
        nlinarith only [hq_ineq, hid0, hs_q, h0n, h1p, h2p]
      · have hs_q := sq_nonneg (q0 - q2)
        have h1_pos : 0 < q1 :=
          lt_of_le_of_ne h1p fun h1 ↦ hnot_all_neg ⟨h0n.le, h1.symm.le, h2n.le⟩
        have hm_neg := mul_neg_of_pos_of_neg h1_pos (add_neg h0n h2n)
        linarith only [hq_ineq, hid1, hs_q, sq_pos_of_pos h1_pos, hm_neg]
      · have hs_q := sq_nonneg (q0 - q1)
        have h2_pos : 0 < q2 :=
          lt_of_le_of_ne h2p fun h2 ↦ hnot_all_neg ⟨h0n.le, h1n.le, h2.symm.le⟩
        have hm_neg := mul_neg_of_pos_of_neg h2_pos (add_neg h0n h1n)
        linarith only [hq_ineq, hid2, hs_q, sq_pos_of_pos h2_pos, hm_neg]
      · exact hnot_all_neg ⟨h0n.le, h1n.le, h2n.le⟩
    exact ⟨nonneg_of_mul_nonneg_left hq_nn.1 ht0,
      nonneg_of_mul_nonneg_left hq_nn.2.1 ht1,
      nonneg_of_mul_nonneg_left hq_nn.2.2 ht2⟩
  exact ⟨ν, d, hν_norm, hd_nn, hd_lt1, hd_sq_id, hcross_orig_ne, hon_wi, hbary_plane⟩

-- tier: T2
private lemma threeCycle_plane_and_incircle {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex)
    (hadj01 : C.P_can.oneSkeleton.Adj (w 0) (w 1))
    (hadj12 : C.P_can.oneSkeleton.Adj (w 1) (w 2))
    (hadj20 : C.P_can.oneSkeleton.Adj (w 2) (w 0)) :
    ∃ (ν : Euc 3) (d : ℝ),
      ‖ν‖ = 1 ∧ 0 ≤ d ∧ d < 1 ∧
      1 - d ^ 2 =
        C.canTangentLen (w 0) * C.canTangentLen (w 1) * C.canTangentLen (w 2) /
          (C.canTangentLen (w 0) + C.canTangentLen (w 1) + C.canTangentLen (w 2)) ∧
      eucCross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 ∧
      (∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d) ∧
      (∀ u : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, u.coeEuc⟫ = d →
        ∃ i : Fin 3,
          RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos u ∈ C.primalVertexClosedCap (w i)) ∧
      (∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w → ⟪ν, z.1 - C.c⟫ ≠ C.r_mid * d) ∧
      (∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        a ∉ Finset.univ.image w → b ∉ Finset.univ.image w →
        (⟪ν, a.1 - C.c⟫ < C.r_mid * d ↔ ⟪ν, b.1 - C.c⟫ < C.r_mid * d)) := by
  have hr_pos := C.r_mid_pos
  let x (i : Fin 3) : Euc 3 := C.r_mid⁻¹ • ((w i).1 - C.c)
  obtain ⟨ν, d, hν_norm, hd_nn, hd_lt1, hd_sq_id, hcross_orig_ne, hon_wi, hbary_plane⟩ :=
    threeCycle_plane_and_bary C hseg w hadj01 hadj12 hadj20
  -- Circle covering `Γ_w ⊆ ⋃ i, U_pClosed (w i)`:
  let H_scale := RoundSphere.scaleHomeomorph 2 C.c hr_pos
  have hcirc_cov : ∀ u : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, u.coeEuc⟫ = d →
      ∃ i : Fin 3, H_scale u ∈ C.primalVertexClosedCap (w i) := by
    intro u hu_d
    have hu_n : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
    obtain ⟨α, hα_sum, hu_eq, hα_nn⟩ := hbary_plane u.coeEuc hu_d
    obtain ⟨ha0, ha1, ha2⟩ := hα_nn hu_n.le
    have hsum1 : α 0 * ⟪u.coeEuc, x 0⟫ + α 1 * ⟪u.coeEuc, x 1⟫ + α 2 * ⟪u.coeEuc, x 2⟫ = 1 := by
      have h1 : ⟪u.coeEuc, α 0 • x 0 + α 1 • x 1 + α 2 • x 2⟫ = 1 := by
        rw [← hu_eq, real_inner_self_eq_norm_sq, hu_n, one_pow]
      have hs0 := inner_smul_right u.coeEuc (x 0) (α 0)
      have hs1 := inner_smul_right u.coeEuc (x 1) (α 1)
      have hs2 := inner_smul_right u.coeEuc (x 2) (α 2)
      rw [inner_add_right, inner_add_right, hs0, hs1, hs2] at h1
      exact h1
    have hex_ge1 : ∃ i : Fin 3, 1 ≤ ⟪u.coeEuc, x i⟫ := by
      by_contra hlt; push Not at hlt
      have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2
      have hlt_s : α 0 * ⟪u.coeEuc, x 0⟫ + α 1 * ⟪u.coeEuc, x 1⟫ + α 2 * ⟪u.coeEuc, x 2⟫ <
          α 0 * 1 + α 1 * 1 + α 2 * 1 := by
        by_cases p0 : 0 < α 0
        · nlinarith only [ha0, ha1, ha2, h0, h1, h2, p0]
        · by_cases p1 : 0 < α 1
          · nlinarith only [ha0, ha1, ha2, h0, h1, h2, p1]
          · have p2 : 0 < α 2 := by linarith only [hα_sum, p0, p1]
            nlinarith only [ha0, ha1, ha2, h0, h1, h2, p2]
      linarith only [hsum1, hα_sum, hlt_s]
    obtain ⟨i, hi_ge1⟩ := hex_ge1
    refine ⟨i, ?_⟩
    show C.r_mid ^ 2 ≤ ⟪(H_scale u).coeEuc - C.c, (w i).1 - C.c⟫
    have hsc_u : (H_scale u).coeEuc - C.c = C.r_mid • u.coeEuc := by
      change (C.c + C.r_mid • u.coeEuc) - C.c = _
      exact add_sub_cancel_left C.c _
    have hwi_s : (w i).1 - C.c = C.r_mid • x i := by
      dsimp [x]; rw [smul_inv_smul₀ hr_pos.ne']
    rw [hsc_u, hwi_s, real_inner_smul_left, inner_smul_right]
    have hrm2 : 0 < C.r_mid ^ 2 := sq_pos_of_pos hr_pos
    nlinarith only [hi_ge1, hrm2]
  -- Exterior point ray-piercing helper: if `⟪ν, y⟫ = d` and `1 < ‖y‖`, find `u_st` on `Γ_w`
  -- with `1 < ⟪u_st, y⟫`:
  have hext_pierce : ∀ y : Euc 3, ⟪ν, y⟫ = d → 1 < ‖y‖ →
      ∃ u_st : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, u_st.coeEuc⟫ = d ∧ 1 < ⟪u_st.coeEuc, y⟫ := by
    intro y hy_d hy_gt1
    have hyn_sq : 1 < ‖y‖ ^ 2 := by nlinarith only [hy_gt1]
    have hden_pos : 0 < ‖y‖ ^ 2 - d ^ 2 := by nlinarith only [hyn_sq, hd_lt1, hd_nn]
    have hnum_pos : 0 < 1 - d ^ 2 := by nlinarith only [hd_lt1, hd_nn]
    set s_st := Real.sqrt ((1 - d ^ 2) / (‖y‖ ^ 2 - d ^ 2))
    have hs_pos : 0 < s_st := Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
    have hs_sq : s_st ^ 2 * (‖y‖ ^ 2 - d ^ 2) = 1 - d ^ 2 := by
      dsimp [s_st]
      rw [Real.sq_sqrt (div_nonneg hnum_pos.le hden_pos.le), div_mul_cancel₀ _ hden_pos.ne']
    let q_st : Euc 3 := d • ν + s_st • (y - d • ν)
    have horth_yd : ⟪ν, y - d • ν⟫ = 0 := by
      rw [inner_sub_right, hy_d, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm,
        one_pow, mul_one, sub_self]
    have hyd_sq : ‖y - d • ν‖ ^ 2 = ‖y‖ ^ 2 - d ^ 2 := by
      have hy_d' : ⟪y, ν⟫ = d := (real_inner_comm ν y).trans hy_d
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn, hν_norm, mul_one,
        real_inner_smul_right, hy_d']
      ring
    have hq_norm : ‖q_st‖ = 1 := by
      have hsq : ‖q_st‖ ^ 2 = 1 := by
        dsimp [q_st]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn, hν_norm, mul_one,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hyd_sq,
          real_inner_smul_left, inner_smul_right, horth_yd, mul_zero, mul_zero, mul_zero,
          add_zero, hs_sq]
        ring
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg q_st])
    let u_st : RoundSphere 2 (0 : Euc 3) 1 :=
      RoundSphere.ofSphere ⟨q_st, mem_sphere_zero_iff_norm.mpr hq_norm⟩
    have hu_d : ⟪ν, u_st.coeEuc⟫ = d := by
      change ⟪ν, q_st⟫ = d
      dsimp [q_st]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow,
        mul_one, inner_smul_right, horth_yd, mul_zero, add_zero]
    have hu_gt1 : 1 < ⟪u_st.coeEuc, y⟫ := by
      change 1 < ⟪q_st, y⟫
      have hqy : ⟪q_st, y⟫ = d ^ 2 + s_st * (‖y‖ ^ 2 - d ^ 2) := by
        have hs1 := real_inner_smul_left ν y d
        have hs2 := real_inner_smul_left (y - d • ν) y s_st
        dsimp [q_st]
        rw [inner_add_left, hs1, hs2, hy_d, inner_sub_left, real_inner_self_eq_norm_sq, hs1, hy_d]
        ring
      rw [hqy]
      have hlt_sq : (1 - d ^ 2) ^ 2 < (s_st * (‖y‖ ^ 2 - d ^ 2)) ^ 2 := by
        calc (1 - d ^ 2) ^ 2 = (1 - d ^ 2) * (1 - d ^ 2) := sq _
          _ < (1 - d ^ 2) * (‖y‖ ^ 2 - d ^ 2) :=
              mul_lt_mul_of_pos_left (by linarith only [hyn_sq]) hnum_pos
          _ = (s_st ^ 2 * (‖y‖ ^ 2 - d ^ 2)) * (‖y‖ ^ 2 - d ^ 2) := by rw [hs_sq]
          _ = (s_st * (‖y‖ ^ 2 - d ^ 2)) ^ 2 := by ring
      have hlt_val : 1 - d ^ 2 < s_st * (‖y‖ ^ 2 - d ^ 2) :=
        (sq_lt_sq₀ hnum_pos.le (mul_pos hs_pos hden_pos).le).mp hlt_sq
      linarith only [hlt_val]
    exact ⟨u_st, hu_d, hu_gt1⟩
  -- Open-vs-closed primal cap exclusion from `closedPrimalCap_card_le_two`:
  have hopen_excl : ∀ (u : RoundSphere 2 (0 : Euc 3) 1) (v₁ v₂ : C.P_can.Vertex),
      v₁ ≠ v₂ → H_scale u ∈ C.primalVertexOpenCap v₁ →
      H_scale u ∉ C.primalVertexClosedCap v₂ := by
    intro u v₁ v₂ hne hopen hclosed
    have hcl1 : H_scale u ∈ C.primalVertexClosedCap v₁ :=
      le_of_lt (show C.r_mid ^ 2 < _ from hopen)
    obtain ⟨hadj, heq_p⟩ := (C.closedPrimalCap_card_le_two hseg (H_scale u)).2 hne hcl1 hclosed
    have hpolar := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
      (subset_affineSpan ℝ ({v₁.1, v₂.1} : Set (Euc 3)) (Set.mem_insert v₁.1 {v₂.1}))
    have hop_lt : C.r_mid ^ 2 < ⟪(H_scale u).coeEuc - C.c, v₁.1 - C.c⟫ := hopen
    rw [heq_p, hpolar] at hop_lt
    exact lt_irrefl _ hop_lt
  -- Vertex avoidance:
  have hvert_avoid : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w →
      ⟪ν, z.1 - C.c⟫ ≠ C.r_mid * d := by
    intro z hz_not heq_z
    let y_z : Euc 3 := C.r_mid⁻¹ • (z.1 - C.c)
    have hyz_d : ⟪ν, y_z⟫ = d := by
      dsimp [y_z]; rw [inner_smul_right, heq_z, inv_mul_cancel_left₀ hr_pos.ne']
    have hyz_gt1 : 1 < ‖y_z‖ := by
      dsimp [y_z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      have hgt : C.r_mid < ‖z.1 - C.c‖ := by
        simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center z
      exact (one_lt_inv_mul₀ hr_pos).mpr hgt
    obtain ⟨u_st, hu_d, hu_gt1⟩ := hext_pierce y_z hyz_d hyz_gt1
    obtain ⟨i, hi_cl⟩ := hcirc_cov u_st hu_d
    have hz_ne_wi : z ≠ w i := fun h ↦ hz_not (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
    have hz_open : H_scale u_st ∈ C.primalVertexOpenCap z := by
      show C.r_mid ^ 2 < ⟪(H_scale u_st).coeEuc - C.c, z.1 - C.c⟫
      have hsc_u : (H_scale u_st).coeEuc - C.c = C.r_mid • u_st.coeEuc :=
        add_sub_cancel_left C.c _
      have hz_s : z.1 - C.c = C.r_mid • y_z := by dsimp [y_z]; rw [smul_inv_smul₀ hr_pos.ne']
      rw [hsc_u, hz_s, real_inner_smul_left, inner_smul_right]
      have hrm2 : 0 < C.r_mid ^ 2 := sq_pos_of_pos hr_pos
      nlinarith only [hu_gt1, hrm2]
    exact hopen_excl u_st z (w i) hz_ne_wi hz_open hi_cl
  -- Open-segment avoidance & same-side equivalence for edges disjoint from `image w`:
  have hedge_open_avoid : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
      a ∉ Finset.univ.image w → b ∉ Finset.univ.image w →
      ∀ p ∈ openSegment ℝ a.1 b.1, ⟪ν, p - C.c⟫ ≠ C.r_mid * d := by
    intro a b hadj ha_not hb_not p hp_seg heq_p
    let y_p : Euc 3 := C.r_mid⁻¹ • (p - C.c)
    have hyp_d : ⟪ν, y_p⟫ = d := by
      dsimp [y_p]; rw [inner_smul_right, heq_p, inv_mul_cancel_left₀ hr_pos.ne']
    by_cases hyp_gt1 : 1 < ‖y_p‖
    · obtain ⟨u_st, hu_d, hu_gt1⟩ := hext_pierce y_p hyp_d hyp_gt1
      obtain ⟨i, hi_cl⟩ := hcirc_cov u_st hu_d
      obtain ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩ := hp_seg
      have hyp_comb : y_p = c₁ • (C.r_mid⁻¹ • (a.1 - C.c)) +
          c₂ • (C.r_mid⁻¹ • (b.1 - C.c)) := by
        dsimp [y_p]
        have hs : (c₁ • a.1 + c₂ • b.1) - C.c = c₁ • (a.1 - C.c) + c₂ • (b.1 - C.c) := by
          calc (c₁ • a.1 + c₂ • b.1) - C.c = (c₁ • a.1 + c₂ • b.1) - (c₁ + c₂) • C.c := by
                rw [hc12, one_smul]
            _ = _ := by module
        rw [hs, smul_add, smul_comm c₁, smul_comm c₂]
      rw [hyp_comb, inner_add_right,
        inner_smul_right u_st.coeEuc (C.r_mid⁻¹ • (a.1 - C.c)) c₁,
        inner_smul_right u_st.coeEuc (C.r_mid⁻¹ • (b.1 - C.c)) c₂] at hu_gt1
      have hor_ab : 1 < ⟪u_st.coeEuc, C.r_mid⁻¹ • (a.1 - C.c)⟫ ∨
          1 < ⟪u_st.coeEuc, C.r_mid⁻¹ • (b.1 - C.c)⟫ := by
        by_contra hboth; push Not at hboth
        nlinarith only [hu_gt1, hboth, hc₁, hc₂, hc12]
      rcases hor_ab with ha_gt | hb_gt
      · have ha_ne : a ≠ w i := fun h ↦ ha_not (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
        have ha_open : H_scale u_st ∈ C.primalVertexOpenCap a := by
          show C.r_mid ^ 2 < ⟪(H_scale u_st).coeEuc - C.c, a.1 - C.c⟫
          have hsc_u : (H_scale u_st).coeEuc - C.c = C.r_mid • u_st.coeEuc :=
            add_sub_cancel_left C.c _
          rw [hsc_u, real_inner_smul_left]
          rw [inner_smul_right] at ha_gt
          have hm := mul_lt_mul_of_pos_left ha_gt (sq_pos_of_pos hr_pos)
          field_simp [hr_pos.ne'] at hm ⊢; linarith only [hm]
        exact hopen_excl u_st a (w i) ha_ne ha_open hi_cl
      · have hb_ne : b ≠ w i := fun h ↦ hb_not (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ i))
        have hb_open : H_scale u_st ∈ C.primalVertexOpenCap b := by
          show C.r_mid ^ 2 < ⟪(H_scale u_st).coeEuc - C.c, b.1 - C.c⟫
          have hsc_u : (H_scale u_st).coeEuc - C.c = C.r_mid • u_st.coeEuc :=
            add_sub_cancel_left C.c _
          rw [hsc_u, real_inner_smul_left]
          rw [inner_smul_right] at hb_gt
          have hm := mul_lt_mul_of_pos_left hb_gt (sq_pos_of_pos hr_pos)
          field_simp [hr_pos.ne'] at hm ⊢; linarith only [hm]
        exact hopen_excl u_st b (w i) hb_ne hb_open hi_cl
    · push Not at hyp_gt1
      obtain ⟨α, hα_sum, hyp_eq, hα_nn⟩ := hbary_plane y_p hyp_d
      obtain ⟨ha0, ha1, ha2⟩ := hα_nn hyp_gt1
      have hp_comb : p = α 0 • (w 0).1 + α 1 • (w 1).1 + α 2 • (w 2).1 := by
        have hp_c : p - C.c = C.r_mid • y_p := by dsimp [y_p]; rw [smul_inv_smul₀ hr_pos.ne']
        have hp_sub : p - C.c = α 0 • ((w 0).1 - C.c) + α 1 • ((w 1).1 - C.c) +
            α 2 • ((w 2).1 - C.c) := by
          rw [hp_c, hyp_eq, smul_add, smul_add]
          dsimp only
          simp only [smul_comm C.r_mid, inv_smul_smul₀ hr_pos.ne']
        calc p = (p - C.c) + (α 0 + α 1 + α 2) • C.c := by rw [hα_sum, one_smul, sub_add_cancel]
          _ = _ := by rw [hp_sub]; module
      have hp_seg_cl : p ∈ segment ℝ a.1 b.1 := openSegment_subset_segment ℝ a.1 b.1 hp_seg
      obtain ⟨ℓ_e, hℓ_e⟩ := hadj.2 ⟨p, hp_seg_cl⟩
      have hp_max : ∀ z ∈ C.P_can.carrier, ℓ_e z ≤ ℓ_e p := (hℓ_e ▸ hp_seg_cl).2
      have hex_pos : ∃ i : Fin 3, 0 < α i := by
        by_cases p0 : 0 < α 0
        · exact ⟨0, p0⟩
        · by_cases p1 : 0 < α 1
          · exact ⟨1, p1⟩
          · exact ⟨2, by linarith⟩
      obtain ⟨i₀, hi₀_pos⟩ := hex_pos
      have hwi_seg : (w i₀).1 ∈ segment ℝ a.1 b.1 := by
        rw [hℓ_e]
        refine ⟨(w i₀).2.1, fun z hz ↦ (hp_max z hz).trans_eq ?_⟩
        apply le_antisymm _ (hp_max (w i₀).1 (w i₀).2.1)
        by_contra hlt_i; push Not at hlt_i
        have hlp : ℓ_e p = α 0 * ℓ_e (w 0).1 + α 1 * ℓ_e (w 1).1 + α 2 * ℓ_e (w 2).1 := by
          rw [hp_comb, map_add, map_add, map_smul, map_smul, map_smul]
          simp [smul_eq_mul]
        have hl0 := hp_max (w 0).1 (w 0).2.1
        have hl1 := hp_max (w 1).1 (w 1).2.1
        have hl2 := hp_max (w 2).1 (w 2).2.1
        have hid_sum : α 0 * ℓ_e p + α 1 * ℓ_e p + α 2 * ℓ_e p = ℓ_e p := by
          linear_combination ℓ_e p * hα_sum
        rcases fin3_cases_tent i₀ with rfl | rfl | rfl
        · have m0 := mul_lt_mul_of_pos_left hlt_i hi₀_pos
          have m1 := mul_le_mul_of_nonneg_left hl1 ha1
          have m2 := mul_le_mul_of_nonneg_left hl2 ha2
          linarith only [hlp, hid_sum, m0, m1, m2]
        · have m0 := mul_le_mul_of_nonneg_left hl0 ha0
          have m1 := mul_lt_mul_of_pos_left hlt_i hi₀_pos
          have m2 := mul_le_mul_of_nonneg_left hl2 ha2
          linarith only [hlp, hid_sum, m0, m1, m2]
        · have m0 := mul_le_mul_of_nonneg_left hl0 ha0
          have m1 := mul_le_mul_of_nonneg_left hl1 ha1
          have m2 := mul_lt_mul_of_pos_left hlt_i hi₀_pos
          linarith only [hlp, hid_sum, m0, m1, m2]
      have hinter := C.P_can.vertices_inter_edge hadj
      have hmem_pair : (w i₀).1 ∈ ({a.1, b.1} : Set (Euc 3)) := by
        rw [← hinter]; exact ⟨(w i₀).2, hwi_seg⟩
      rcases hmem_pair with hwa | hwb
      · exact ha_not (Subtype.ext hwa.symm ▸ Finset.mem_image_of_mem w (Finset.mem_univ i₀))
      · exact hb_not (Subtype.ext (Set.mem_singleton_iff.mp hwb).symm ▸
          Finset.mem_image_of_mem w (Finset.mem_univ i₀))
  have hedge_same : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
      a ∉ Finset.univ.image w → b ∉ Finset.univ.image w →
      (⟪ν, a.1 - C.c⟫ < C.r_mid * d ↔ ⟪ν, b.1 - C.c⟫ < C.r_mid * d) := by
    have half : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        a ∉ Finset.univ.image w → b ∉ Finset.univ.image w →
        ⟪ν, a.1 - C.c⟫ < C.r_mid * d → ⟪ν, b.1 - C.c⟫ < C.r_mid * d := by
      intro a b hadj ha_not hb_not ha_lt
      by_contra hb_ge; push Not at hb_ge
      have hb_gt : C.r_mid * d < ⟪ν, b.1 - C.c⟫ :=
        lt_of_le_of_ne hb_ge (hvert_avoid b hb_not).symm
      set va := ⟪ν, a.1 - C.c⟫
      set vb := ⟪ν, b.1 - C.c⟫
      have hden : 0 < vb - va := by linarith only [ha_lt, hb_gt]
      set θ := (C.r_mid * d - va) / (vb - va)
      have hθ0 : 0 < θ := div_pos (by linarith only [ha_lt]) hden
      have hθ1 : 0 < 1 - θ := by
        have : 1 - θ = (vb - C.r_mid * d) / (vb - va) := by dsimp [θ]; field_simp [hden.ne']; ring
        rw [this]; exact div_pos (by linarith only [hb_gt]) hden
      let p_mid : Euc 3 := (1 - θ) • a.1 + θ • b.1
      have hp_seg : p_mid ∈ openSegment ℝ a.1 b.1 := ⟨1 - θ, θ, hθ1, hθ0, by ring, rfl⟩
      have hp_eq : ⟪ν, p_mid - C.c⟫ = C.r_mid * d := by
        have hs : p_mid - C.c = (1 - θ) • (a.1 - C.c) + θ • (b.1 - C.c) := by
          dsimp [p_mid]; module
        rw [hs, inner_add_right, inner_smul_right, inner_smul_right]
        change (1 - θ) * va + θ * vb = C.r_mid * d
        dsimp [θ]; field_simp [hden.ne']; ring
      exact hedge_open_avoid a b hadj ha_not hb_not p_mid hp_seg hp_eq
    intro a b hadj ha_not hb_not
    exact ⟨half a b hadj ha_not hb_not, half b a hadj.symm hb_not ha_not⟩
  exact ⟨ν, d, hν_norm, hd_nn, hd_lt1, hd_sq_id, hcross_orig_ne, hon_wi, hcirc_cov,
    hvert_avoid, hedge_same⟩

-- tier: T2
private lemma antiprismTentacle_can_simplicial_and_belts (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn))
    (hseg : C.HasEdgeSegmentTangency) :
    let hn : 2 ≤ n := hs.trans hsn
    IsSimplicialPolytope C.P_can ∧
    ∃ (eV_can : TentacleVert n s ≃ C.P_can.Vertex),
      (∀ x y : TentacleVert n s,
        C.P_can.oneSkeleton.Adj (eV_can x) (eV_can y) ↔
          ∃ (t : TentacleTri n s hn) (i j : Fin 3),
            i ≠ j ∧ tentacleTri n s hs hn t i = x ∧ tentacleTri n s hs hn t j = y) ∧
      (∀ r : Fin s,
        let w_r (j : Fin 3) : C.P_can.Vertex :=
          eV_can (tentacleEmbedVert n s hn (⟨r.1, by omega⟩, j))
        ∃ (ν_r : Euc 3) (d_r ε_r : ℝ),
          ‖ν_r‖ = 1 ∧ 0 ≤ d_r ∧ d_r < 1 ∧ (ε_r = 1 ∨ ε_r = -1) ∧
          1 - d_r ^ 2 =
            C.canTangentLen (w_r 0) * C.canTangentLen (w_r 1) * C.canTangentLen (w_r 2) /
              (C.canTangentLen (w_r 0) + C.canTangentLen (w_r 1) + C.canTangentLen (w_r 2)) ∧
          (∀ j : Fin 3, ⟪ν_r, (w_r j).1 - C.c⟫ = C.r_mid * d_r) ∧
          (∀ u : RoundSphere 2 (0 : Euc 3) 1, ⟪ν_r, u.coeEuc⟫ = d_r →
            ∃ j : Fin 3,
              RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos u ∈
                C.primalVertexClosedCap (w_r j)) ∧
          (∀ (m : Fin (s + 1)) (j : Fin 3), r.1 < m.1 →
            C.r_mid * (ε_r * d_r) <
              ⟪ε_r • ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫) ∧
          (∀ (m : Fin (s + 1)) (j : Fin 3), m.1 < r.1 →
            C.r_mid * (-ε_r * d_r) <
              ⟪-ε_r • ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫) ∧
          (∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
            C.r_mid * (-ε_r * d_r) <
              ⟪-ε_r • ν_r, (eV_can (Sum.inl q)).1 - C.c⟫)) := by
  intro hn
  have hL : 3 ≤ s + 1 := by omega
  let H := antiprismTentacle n s hs hsn
  obtain ⟨_, _, _, _, eV_raw, eF_raw, _, heF_verts_raw, hadj_H_raw⟩ :=
    (tentacleClosedData n s hs hsn).toSupportTriData3.facets_and_skeleton
  let eV : TentacleVert n s ≃ H.Vertex := eV_raw
  let eF : TentacleTri n s hn ≃ H.Facet := eF_raw
  have heF_verts : ∀ t : TentacleTri n s hn,
      (eF t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (tentacleTri n s hs hn t i)) :=
    heF_verts_raw
  have hadj_H : ∀ u v : TentacleVert n s,
      H.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = u ∧ tentacleTri n s hs hn t j = v :=
    hadj_H_raw
  obtain ⟨hemb_inj, _, htri_inj, _, _, hedge_twin⟩ := tentacle_combinatorial_props hs hn
  let eV_can : TentacleVert n s ≃ C.P_can.Vertex := eV.trans C.iso.symm.toEquiv
  have hadj_can : ∀ x y : TentacleVert n s,
      C.P_can.oneSkeleton.Adj (eV_can x) (eV_can y) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = x ∧ tentacleTri n s hs hn t j = y := fun x y ↦ by
    change C.P_can.oneSkeleton.Adj (C.iso.symm (eV x)) (C.iso.symm (eV y)) ↔ _
    rw [SimpleGraph.Iso.map_adj_iff C.iso.symm, hadj_H]
  -- Walk invariance helper along `C.P_can.oneSkeleton`:
  have hwalk_same_side : ∀ (V_bad : Finset C.P_can.Vertex) (ν : Euc 3) (M_cut : ℝ),
      (∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        a ∉ V_bad → b ∉ V_bad → (⟪ν, a.1 - C.c⟫ < M_cut ↔ ⟪ν, b.1 - C.c⟫ < M_cut)) →
      ∀ {u v : C.P_can.Vertex} (p : C.P_can.oneSkeleton.Walk u v),
        (∀ z ∈ p.support, z ∉ V_bad) →
        (⟪ν, u.1 - C.c⟫ < M_cut ↔ ⟪ν, v.1 - C.c⟫ < M_cut) := by
    intro V_bad ν M_cut hstep u v p hp
    induction p with
    | nil => rfl
    | @cons a b c hadj p_rest ih =>
      have ha : a ∉ V_bad := hp a (by simp)
      have hb : b ∉ V_bad := hp b (by simp)
      exact (hstep a b hadj ha hb).trans (ih fun z hz ↦ hp z
        (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz))
  -- Interior ball around `C.c` guarantees at least one vertex has `< C.r_mid * d` for `0 ≤ d`:
  obtain ⟨r_in, hr_in_pos, hball_in⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp C.c_mem_interior)
  have hex_vert_lt : ∀ (ν : Euc 3) (d : ℝ), ‖ν‖ = 1 → 0 ≤ d →
      ∃ z₀ : C.P_can.Vertex, ⟪ν, z₀.1 - C.c⟫ < C.r_mid * d := by
    intro ν d hν hd
    by_contra hall_ge; push Not at hall_ge
    let p_neg : Euc 3 := C.c - (r_in / 2) • ν
    have hp_ball : p_neg ∈ Metric.ball C.c r_in := by
      have hp_sub : p_neg - C.c = -((r_in / 2) • ν) := by dsimp [p_neg]; abel
      rw [Metric.mem_ball, dist_eq_norm, hp_sub,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν, mul_one]
      linarith
    have hp_Q : p_neg ∈ convexHull ℝ C.P_can.vertices :=
      C.P_can.carrier_eq_convexHull_vertices ▸ hball_in hp_ball
    have hsub_ge : convexHull ℝ C.P_can.vertices ⊆ {y : Euc 3 | C.r_mid * d ≤ ⟪ν, y - C.c⟫} :=
      convexHull_min (fun y hy ↦ hall_ge ⟨y, hy⟩) fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        show C.r_mid * d ≤ ⟪ν, (a • y₁ + b • y₂) - C.c⟫
        have hs : (a • y₁ + b • y₂) - C.c = a • (y₁ - C.c) + b • (y₂ - C.c) := by
          calc (a • y₁ + b • y₂) - C.c = (a • y₁ + b • y₂) - (a + b) • C.c := by rw [hab, one_smul]
            _ = _ := by module
        rw [hs, inner_add_right, inner_smul_right, inner_smul_right]
        calc C.r_mid * d = (a + b) * (C.r_mid * d) := by rw [hab, one_mul]
          _ = a * (C.r_mid * d) + b * (C.r_mid * d) := add_mul _ _ _
          _ ≤ a * ⟪ν, y₁ - C.c⟫ + b * ⟪ν, y₂ - C.c⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
    have hge : C.r_mid * d ≤ ⟪ν, p_neg - C.c⟫ := hsub_ge hp_Q
    have hp_sub : p_neg - C.c = -((r_in / 2) • ν) := by dsimp [p_neg]; abel
    have hval : ⟪ν, p_neg - C.c⟫ = -(r_in / 2) := by
      rw [hp_sub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, hν,
        one_pow, mul_one]
    rw [hval] at hge
    nlinarith [C.r_mid_pos]
  -- 1. Construct a canonical facet `G_t : C.P_can.Facet` for every `t : TentacleTri n s hn`:
  have hex_G : ∀ t : TentacleTri n s hn,
      ∃ G_t : C.P_can.Facet,
        G_t.vertices = Finset.univ.image (fun i : Fin 3 ↦ eV_can (tentacleTri n s hs hn t i)) := by
    intro t
    let w_t (i : Fin 3) : C.P_can.Vertex := eV_can (tentacleTri n s hs hn t i)
    have hadj_wt : ∀ i j : Fin 3, i ≠ j → C.P_can.oneSkeleton.Adj (w_t i) (w_t j) :=
      fun i j hij ↦ (hadj_can _ _).mpr ⟨t, i, j, hij, rfl, rfl⟩
    obtain ⟨ν_t, d_t, hν_t, hd_t_nn, _, _, hc_ne, hon_t, _, hvert_av, hedge_sm⟩ :=
      threeCycle_plane_and_incircle C hseg w_t
        (hadj_wt 0 1 (by decide)) (hadj_wt 1 2 (by decide)) (hadj_wt 2 0 (by decide))
    -- Transport `facet_compl_connected H (eF t)` via `C.iso.symm`:
    obtain ⟨_, hconn_H⟩ := facet_compl_connected H (eF t)
    have himg_iff : ∀ z : C.P_can.Vertex,
        z ∈ Finset.univ.image w_t ↔ C.iso z ∈ (eF t).vertices := fun z ↦ by
      rw [heF_verts t]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, (C.iso.apply_symm_apply _).symm⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by
          change C.iso.symm (eV (tentacleTri n s hs hn t i)) = z
          rw [← C.iso.symm_apply_apply z, ← hi]⟩
    obtain ⟨z₀, hz₀_lt⟩ := hex_vert_lt ν_t d_t hν_t hd_t_nn
    have hz₀_not : z₀ ∉ Finset.univ.image w_t := fun hm ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact hz₀_lt.ne (hon_t i)
    have hoff_lt : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w_t →
        ⟪ν_t, z.1⟫ < ⟪ν_t, C.c⟫ + C.r_mid * d_t := by
      intro z hz_not
      have hz₀_H : C.iso z₀ ∈ Finset.univ \ (eF t).vertices :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (himg_iff z₀).mpr hz₀_not⟩
      have hz_H : C.iso z ∈ Finset.univ \ (eF t).vertices :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (himg_iff z).mpr hz_not⟩
      obtain ⟨p_H, hp_H⟩ := hconn_H (C.iso z₀) hz₀_H (C.iso z) hz_H
      let p_can_raw := p_H.map C.iso.symm.toHom
      have hp_can : ∀ q ∈ p_can_raw.support, q ∉ Finset.univ.image w_t := by
        intro q hq hm
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
        obtain ⟨q_H, hq_H, rfl⟩ := hq
        exact hp_H q_H hq_H (by simpa [C.iso.apply_symm_apply] using (himg_iff _).mp hm)
      have hz_lt_c : ⟪ν_t, (C.iso.symm (C.iso z)).1 - C.c⟫ < C.r_mid * d_t :=
        (hwalk_same_side (Finset.univ.image w_t) ν_t (C.r_mid * d_t) hedge_sm p_can_raw hp_can).mp
          (by simpa [C.iso.symm_apply_apply] using hz₀_lt)
      rw [C.iso.symm_apply_apply] at hz_lt_c
      rw [inner_sub_right] at hz_lt_c
      linarith
    exact facet_of_strict_plane_tri C.P_can w_t ν_t (⟪ν_t, C.c⟫ + C.r_mid * d_t) hc_ne
      (fun i ↦ by have h := hon_t i; rw [inner_sub_right] at h; linarith) hoff_lt
  choose G hG_verts using hex_G
  let S_fac : Finset C.P_can.Facet := Finset.univ.image G
  have hS_ne : S_fac.Nonempty := ⟨G (Sum.inr ⟨Sum.inr true, by simp⟩),
    Finset.mem_image_of_mem G (Finset.mem_univ _)⟩
  have hS_eq_and_simp : S_fac = C.P_can.facets ∧ IsSimplicialPolytope C.P_can := by
    refine facets_eq_of_edge_closed_triangles C.P_can S_fac (Finset.subset_univ _) hS_ne ?_ ?_
    · intro F hF
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF
      rw [hG_verts t]
      have hw_inj : Function.Injective (fun i : Fin 3 ↦ eV_can (tentacleTri n s hs hn t i)) :=
        eV_can.injective.comp (htri_inj t)
      refine ⟨by rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin],
        fun u hu v hv huv ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hadj_can _ _).mpr ⟨t, i, j,
        fun hij ↦ huv (congrArg (fun k ↦ eV_can (tentacleTri n s hs hn t k)) hij), rfl, rfl⟩
    · intro F hF u hu v hv huv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF
      rw [hG_verts t] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg (fun k ↦ eV_can (tentacleTri n s hs hn t k)) h)
      obtain ⟨t', i', j', ht'_ne, hi', hj'⟩ := hedge_twin t i j hij
      refine ⟨G t', Finset.mem_image_of_mem G (Finset.mem_univ t'), ?_, ?_, ?_⟩
      · intro hGt_eq
        have hv_eq : (G t').vertices = (G t).vertices := congrArg _ hGt_eq
        rw [hG_verts t', hG_verts t] at hv_eq
        have hset_eq : ∀ k : Fin 3, ∃ m : Fin 3,
            tentacleTri n s hs hn t m = tentacleTri n s hs hn t' k := fun k ↦ by
          have hm : eV_can (tentacleTri n s hs hn t' k) ∈
              Finset.univ.image (fun m : Fin 3 ↦ eV_can (tentacleTri n s hs hn t m)) := by
            rw [← hv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
          obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp hm
          exact ⟨m, eV_can.injective hm_eq⟩
        exact ht'_ne ((tentacleClosedData n s hs hsn).tri_set_inj hset_eq)
      · rw [hG_verts t', ← hi']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i')
      · rw [hG_verts t', ← hj']; exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
  refine ⟨hS_eq_and_simp.2, eV_can, hadj_can, ?_⟩
  -- 2. Base `Outer(0)` connectedness in `C.P_can.oneSkeleton` via `octSubClosedData n hn`:
  have houter0_conn : ∀ q₁ q₂ : OctSubVert n,
      (¬ ∃ j : Fin 3, octBaseVert n hn j = q₁) →
      (¬ ∃ j : Fin 3, octBaseVert n hn j = q₂) →
      ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl q₁)) (eV_can (Sum.inl q₂)),
        ∀ z ∈ p.support, ∃ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) ∧
          z = eV_can (Sum.inl q) := by
    obtain ⟨_, _, _, _, eVo, eFo, _, heFo_verts, hadj_oct⟩ :=
      (octSubClosedData n hn).toSupportTriData3.facets_and_skeleton
    obtain ⟨_, hconn_oct⟩ := facet_compl_connected
      (octSubClosedData n hn).toSupportTriData3.toPolytope (eFo (octSpliceTri n hn))
    have hnot_sp : ∀ q : OctSubVert n,
        eVo q ∈ Finset.univ \ (eFo (octSpliceTri n hn)).vertices ↔
          ¬ ∃ j : Fin 3, octBaseVert n hn j = q := fun q ↦ by
      rw [Finset.mem_sdiff, heFo_verts]
      simp only [Finset.mem_univ, true_and, Finset.mem_image, eVo.injective.eq_iff]
      rfl
    intro q₁ q₂ hq₁ hq₂
    obtain ⟨p_o, hp_o⟩ := hconn_oct (eVo q₁) ((hnot_sp q₁).mpr hq₁) (eVo q₂) ((hnot_sp q₂).mpr hq₂)
    -- Lift any walk in `octSub` avoiding `octSpliceTri` to `C.P_can.oneSkeleton`:
    have hlift : ∀ {u v : (octSubClosedData n hn).toSupportTriData3.toPolytope.Vertex}
        (pw : (octSubClosedData n hn).toSupportTriData3.toPolytope.oneSkeleton.Walk u v),
        (∀ z ∈ pw.support, z ∉ (eFo (octSpliceTri n hn)).vertices) →
        ∃ pc : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl (eVo.symm u)))
            (eV_can (Sum.inl (eVo.symm v))),
          ∀ z ∈ pc.support, ∃ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) ∧
            z = eV_can (Sum.inl q) := by
      intro u v pw hpw
      induction pw with
      | @nil w =>
        refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        have hzu : z = eV_can (Sum.inl (eVo.symm w)) := by simpa using hz
        refine ⟨eVo.symm w, ?_, hzu⟩
        exact (hnot_sp _).mp (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by simpa [eVo.apply_symm_apply] using hpw w (by simp)⟩)
      | @cons a b c hadj_ab pw_rest ih =>
        have ha_not : a ∉ (eFo (octSpliceTri n hn)).vertices := hpw a (by simp)
        have hadj_sym : (octSubClosedData n hn).toSupportTriData3.toPolytope.oneSkeleton.Adj
            (eVo (eVo.symm a)) (eVo (eVo.symm b)) := by
          simpa [eVo.apply_symm_apply] using hadj_ab
        obtain ⟨t_o, i₀, j₀, hij₀, hti₀, htj₀⟩ := (hadj_oct _ _).mp hadj_sym
        have hto_ne : t_o ≠ octSpliceTri n hn := by
          intro hsp; subst hsp
          apply ha_not
          rw [heFo_verts]
          exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀,
            (congrArg eVo hti₀).trans (eVo.apply_symm_apply a)⟩
        have hadj_c : C.P_can.oneSkeleton.Adj (eV_can (Sum.inl (eVo.symm a)))
            (eV_can (Sum.inl (eVo.symm b))) :=
          (hadj_can _ _).mpr ⟨Sum.inl ⟨t_o, hto_ne⟩, i₀, j₀, hij₀,
            congrArg Sum.inl hti₀, congrArg Sum.inl htj₀⟩
        obtain ⟨pc_rest, hpc_rest⟩ := ih fun z hz ↦ hpw z
          (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)
        refine ⟨SimpleGraph.Walk.cons hadj_c pc_rest, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨eVo.symm a, (hnot_sp _).mp (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simpa [eVo.apply_symm_apply] using ha_not⟩), rfl⟩
        · exact hpc_rest z hz'
    obtain ⟨pc, hpc⟩ := hlift p_o hp_o
    refine ⟨pc.copy (by rw [eVo.symm_apply_apply]) (by rw [eVo.symm_apply_apply]), fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hz
    exact hpc z hz
  -- Also `octBaseVert 0` is adjacent in `C.P_can` to some `q_nb ∉ range octBaseVert`:
  have hex_base0_out_nb : ∃ q_nb : OctSubVert n,
      (¬ ∃ j : Fin 3, octBaseVert n hn j = q_nb) ∧
      C.P_can.oneSkeleton.Adj (eV_can (Sum.inl (octBaseVert n hn 0)))
        (eV_can (Sum.inl q_nb)) := by
    let t_nb : OctSubTri n := ((true, false, true), (⟨n - 1, by omega⟩, ⟨0, by omega⟩))
    have ht_ne : t_nb ≠ octSpliceTri n hn := fun h ↦ by
      have h1 := congrArg (fun p : OctSubTri n ↦ p.1.2.1) h
      simp [t_nb, octSpliceTri] at h1
    have h0_eq : octTri n hn t_nb 0 = octBaseVert n hn 0 := by
      have hsp_lt : (n - 1) + 0 < n := by omega
      obtain ⟨ax, ay, az⟩ :=
        octTri_up_xyz hn true false true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 0
      obtain ⟨bx, by_, bz⟩ :=
        octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 0
      dsimp only [Matrix.cons_val_zero] at ax ay az bx by_ bz
      change octX (octTri n hn t_nb 0) = _ at ax
      change octY (octTri n hn t_nb 0) = _ at ay
      change octZ (octTri n hn t_nb 0) = _ at az
      change octX (octBaseVert n hn 0) = _ at bx
      change octY (octBaseVert n hn 0) = _ at by_
      change octZ (octBaseVert n hn 0) = _ at bz
      exact tent_octVert_ext (by rw [ax, bx]) (by rw [ay, by_]; simp) (by rw [az, bz])
    let q_nb : OctSubVert n := octTri n hn t_nb 1
    have hq_not : ¬ ∃ j : Fin 3, octBaseVert n hn j = q_nb := by
      rintro ⟨j, hj⟩
      have hsp_lt : (n - 1) + 0 < n := by omega
      obtain ⟨_, qy, _⟩ := octTri_up_xyz hn true false true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt 1
      obtain ⟨_, by_, _⟩ := octTri_up_xyz hn true true true ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hsp_lt j
      dsimp only [tent_vec3_one] at qy
      change octY q_nb = _ at qy
      change octY (octBaseVert n hn j) = _ at by_
      have hy_eq : octY (octBaseVert n hn j) = octY q_nb := congrArg octY hj
      rw [by_, qy] at hy_eq
      rcases fin3_cases_tent j with rfl | rfl | rfl <;> (dsimp [octSgn] at hy_eq; omega)
    exact ⟨q_nb, hq_not, (hadj_can _ _).mpr
      ⟨Sum.inl ⟨t_nb, ht_ne⟩, 0, 1, by decide, congrArg Sum.inl h0_eq, rfl⟩⟩
  -- 3. Belt separation for every `r : Fin s`:
  intro r
  let w_r (j : Fin 3) : C.P_can.Vertex :=
    eV_can (tentacleEmbedVert n s hn (⟨r.1, by omega⟩, j))
  have hadj_wr : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → C.P_can.oneSkeleton.Adj (w_r j₁) (w_r j₂) := by
    intro j₁ j₂ hj
    have hjk : j₂ = triNext3 j₁ ∨ j₁ = triNext3 j₂ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact (hj rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    rcases hjk with rfl | hrev
    · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (r, j₁, true), Sum.inl_ne_inr⟩, 0, 1,
        by decide, rfl, rfl⟩
    · rw [hrev]
      exact ((hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (r, j₂, true), Sum.inl_ne_inr⟩, 0, 1,
        by decide, rfl, rfl⟩).symm
  obtain ⟨ν_r, d_r, hν_r, hd_r_nn, hd_r_lt1, hd_r_sq, hc_r_ne, hon_wr, hcirc_r,
    hvert_av_r, hedge_sm_r⟩ :=
    threeCycle_plane_and_incircle C hseg w_r
      (hadj_wr 0 1 (by decide)) (hadj_wr 1 2 (by decide)) (hadj_wr 2 0 (by decide))
  set V_r := Finset.univ.image w_r
  -- `V_r` is NOT `G_t.vertices` for any `t : TentacleTri n s hn`:
  have hVr_not_facet : ∀ t : TentacleTri n s hn, (G t).vertices ≠ V_r := by
    intro t heq_v
    rw [hG_verts t] at heq_v
    have hmem_emb : ∀ i : Fin 3, ∃ j : Fin 3,
        tentacleTri n s hs hn t i = tentacleEmbedVert n s hn (⟨r.1, by omega⟩, j) := fun i ↦ by
      have hm : eV_can (tentacleTri n s hs hn t i) ∈ V_r := by
        rw [← heq_v]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, eV_can.injective hj.symm⟩
    rcases t with ⟨t_oct, ht_ne_sp⟩ | ⟨t_sub, ht_ne_bot⟩
    · by_cases hr0 : r.1 = 0
      · have hset_oct : ∀ i : Fin 3, ∃ j : Fin 3,
            octTri n hn (octSpliceTri n hn) j = octTri n hn t_oct i := fun i ↦ by
          obtain ⟨j, hj⟩ := hmem_emb i
          dsimp [tentacleTri, tentacleEmbedVert] at hj
          simp only [hr0, ↓reduceDIte] at hj
          exact ⟨j, (Sum.inl.inj hj).symm⟩
        exact ht_ne_sp ((octSubClosedData n hn).tri_set_inj hset_oct)
      · obtain ⟨j, hj⟩ := hmem_emb 0
        dsimp [tentacleTri, tentacleEmbedVert] at hj
        simp only [hr0, ↓reduceDIte] at hj
        cases hj
    · rcases t_sub with ⟨ℓ, k, b⟩ | b
      · obtain ⟨j0, hj0⟩ := hmem_emb 0
        obtain ⟨j2, hj2⟩ := hmem_emb 2
        have ha0 := hemb_inj hj0
        have ha2 := hemb_inj hj2
        have hl0 : ℓ.1 = r.1 := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (by
          cases b <;> exact ha0)
        have hl2 : ℓ.1 + 1 = r.1 := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (by
          cases b <;> exact ha2)
        omega
      · cases b
        · exact ht_ne_bot rfl
        · obtain ⟨j0, hj0⟩ := hmem_emb 0
          have ha0 := hemb_inj hj0
          have hs_eq : s = r.1 := by
            have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) ha0
            dsimp [antiprismTri] at hv; omega
          have := r.2; omega
  -- Helper: adjacent layers `(m, j)` and `(m + 1, j)` are adjacent in `C.P_can`, and `(m, j) ∉ V_r`
  -- iff `m.1 ≠ r.1`:
  have hmem_Vr_emb : ∀ (m : Fin (s + 1)) (j : Fin 3),
      eV_can (tentacleEmbedVert n s hn (m, j)) ∈ V_r ↔ m.1 = r.1 := fun m j ↦ by
    simp only [V_r, Finset.mem_image, Finset.mem_univ, true_and, w_r,
      eV_can.injective.eq_iff, hemb_inj.eq_iff, Prod.mk.injEq, Fin.ext_iff]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1.symm, fun h ↦ ⟨j, h.symm, rfl⟩⟩
  have hmem_Vr_inl : ∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
      eV_can (Sum.inl q) ∉ V_r := by
    intro q hq hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have heq := eV_can.injective hj
    by_cases hr0 : r.1 = 0 <;> simp only [tentacleEmbedVert, hr0, ↓reduceDIte] at heq
    · exact hq ⟨j, Sum.inl.inj heq⟩
    · cases heq
  have hadj_layer_step : ∀ (m : Fin s) (j : Fin 3),
      C.P_can.oneSkeleton.Adj (eV_can (tentacleEmbedVert n s hn (⟨m.1, by omega⟩, j)))
        (eV_can (tentacleEmbedVert n s hn (⟨m.1 + 1, by omega⟩, j))) := fun m j ↦
    (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (m, j, false), Sum.inl_ne_inr⟩, 0, 1,
      by decide, rfl, rfl⟩
  have hadj_belt_j : ∀ (m : Fin (s + 1)) (j : Fin 3), j ≠ 0 →
      C.P_can.oneSkeleton.Adj (eV_can (tentacleEmbedVert n s hn (m, 0)))
        (eV_can (tentacleEmbedVert n s hn (m, j))) := by
    intro m j hj0
    by_cases hms : m.1 < s
    · rcases fin3_cases_tent j with rfl | rfl | rfl
      · exact (hj0 rfl).elim
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (⟨m.1, hms⟩, 0, true), Sum.inl_ne_inr⟩,
          0, 1, by decide, rfl, rfl⟩
      · exact ((hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (⟨m.1, hms⟩, 2, true), Sum.inl_ne_inr⟩,
          0, 1, by decide, rfl, rfl⟩).symm
    · have hm2 := m.2
      have hm_eq : m = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp; omega)
      rw [hm_eq]
      rcases fin3_cases_tent j with rfl | rfl | rfl
      · exact (hj0 rfl).elim
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inr true, by simp⟩, 0, 1, by decide, rfl, rfl⟩
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inr true, by simp⟩, 0, 2, by decide, rfl, rfl⟩
  -- All inner vertices `(m, j)` (`r.1 < m.1`) share the sign of `u_tip := (s, 0)`:
  let u_tip : C.P_can.Vertex := eV_can (tentacleEmbedVert n s hn (⟨s, Nat.lt_succ_self s⟩, 0))
  have hinner_same_tip : ∀ (m : Fin (s + 1)) (j : Fin 3), r.1 < m.1 →
      (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫ < C.r_mid * d_r ↔
        ⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r) := by
    have h0_to_tip : ∀ (k : ℕ) (m : Fin (s + 1)), r.1 < m.1 → s - m.1 ≤ k →
        (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, 0))).1 - C.c⟫ < C.r_mid * d_r ↔
          ⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r) := by
      intro k
      induction k with
      | zero =>
        intro m _ hk0
        have hm2 := m.2
        have hm_s : m = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp; omega)
        rw [hm_s]
      | succ k ih =>
        intro m hrm hk
        by_cases hms : m.1 = s
        · have hm_s : m = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext hms
          rw [hm_s]
        · have hm2 := m.2
          have hlt_s : m.1 < s := by omega
          have hstep := hedge_sm_r
            (eV_can (tentacleEmbedVert n s hn (m, 0)))
            (eV_can (tentacleEmbedVert n s hn (⟨m.1 + 1, by omega⟩, 0)))
            (by simpa using hadj_layer_step ⟨m.1, hlt_s⟩ 0)
            (mt (hmem_Vr_emb m 0).mp (by omega))
            (mt (hmem_Vr_emb ⟨m.1 + 1, by omega⟩ 0).mp (by dsimp; omega))
          exact hstep.trans (ih ⟨m.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    intro m j hrm
    have hj_eq : (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫ < C.r_mid * d_r ↔
        ⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, 0))).1 - C.c⟫ < C.r_mid * d_r) := by
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · exact (hedge_sm_r _ _ (hadj_belt_j m j hj0)
          (mt (hmem_Vr_emb m 0).mp (by omega))
          (mt (hmem_Vr_emb m j).mp (by omega))).symm
    exact hj_eq.trans (h0_to_tip (s - m.1) m hrm le_rfl)
  -- All outer vertices share the sign of `u_out := eV_can (Sum.inl q_nb)`:
  obtain ⟨q_nb, hq_nb_not, hadj_b0_nb⟩ := hex_base0_out_nb
  let u_out : C.P_can.Vertex := eV_can (Sum.inl q_nb)
  have houter_inl_same : ∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
      (⟪ν_r, (eV_can (Sum.inl q)).1 - C.c⟫ < C.r_mid * d_r ↔
        ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) := by
    intro q hq
    obtain ⟨pw, hpw⟩ := houter0_conn q q_nb hq hq_nb_not
    exact hwalk_same_side V_r ν_r (C.r_mid * d_r) hedge_sm_r pw fun z hz ↦ by
      obtain ⟨q', hq', rfl⟩ := hpw z hz
      exact hmem_Vr_inl q' hq'
  have houter_emb_same : ∀ (m : Fin (s + 1)) (j : Fin 3), m.1 < r.1 →
      (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫ < C.r_mid * d_r ↔
        ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) := by
    have h0_to_out : ∀ (m : ℕ) (hm : m < r.1),
        (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (⟨m, by have := r.2; omega⟩, 0))).1 - C.c⟫ <
            C.r_mid * d_r ↔
          ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) := by
      intro m
      induction m with
      | zero =>
        intro hr_pos
        have hb0 : tentacleEmbedVert n s hn (⟨0, by omega⟩, 0) = Sum.inl (octBaseVert n hn 0) := rfl
        rw [hb0]
        exact hedge_sm_r _ _ hadj_b0_nb
          (mt (hmem_Vr_emb ⟨0, by omega⟩ 0).mp (by dsimp; omega))
          (hmem_Vr_inl q_nb hq_nb_not)
      | succ m ih =>
        intro hmr
        have hstep := hedge_sm_r
          (eV_can (tentacleEmbedVert n s hn (⟨m + 1, by have := r.2; omega⟩, 0)))
          (eV_can (tentacleEmbedVert n s hn (⟨m, by have := r.2; omega⟩, 0)))
          (hadj_layer_step ⟨m, by have := r.2; omega⟩ 0).symm
          (mt (hmem_Vr_emb ⟨m + 1, by have := r.2; omega⟩ 0).mp (by dsimp; omega))
          (mt (hmem_Vr_emb ⟨m, by have := r.2; omega⟩ 0).mp (by dsimp; omega))
        exact hstep.trans (ih (by omega))
    intro m j hmr
    have hj_eq : (⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, j))).1 - C.c⟫ < C.r_mid * d_r ↔
        ⟪ν_r, (eV_can (tentacleEmbedVert n s hn (m, 0))).1 - C.c⟫ < C.r_mid * d_r) := by
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · exact (hedge_sm_r _ _ (hadj_belt_j m j hj0)
          (mt (hmem_Vr_emb m 0).mp (by omega))
          (mt (hmem_Vr_emb m j).mp (by omega))).symm
    exact hj_eq.trans (h0_to_out m.1 hmr)
  -- `u_tip` and `u_out` CANNOT lie on the same side of `Π_r` (otherwise `V_r` would be a facet!):
  have hopp_sides : ¬ (⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r ↔
      ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) := by
    intro hiff
    -- Every `z ∉ V_r` is either in `Outer(r)` or `Inner(r)`:
    have hall_iff_tip : ∀ z : C.P_can.Vertex, z ∉ V_r →
        (⟪ν_r, z.1 - C.c⟫ < C.r_mid * d_r ↔ ⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r) := by
      intro z hz_not
      set x_z := eV_can.symm z
      have hz_eq : eV_can x_z = z := eV_can.apply_symm_apply z
      rw [← hz_eq] at hz_not ⊢
      rcases x_z with q | ⟨m_sub, j⟩
      · by_cases hsp : ∃ j : Fin 3, octBaseVert n hn j = q
        · obtain ⟨j, rfl⟩ := hsp
          have hb : (Sum.inl (octBaseVert n hn j) : TentacleVert n s) =
              tentacleEmbedVert n s hn (⟨0, by omega⟩, j) := rfl
          rw [hb] at hz_not ⊢
          have hr_ne0 : 0 < r.1 := by
            have := mt (hmem_Vr_emb ⟨0, by omega⟩ j).mpr hz_not
            dsimp at this; omega
          exact (houter_emb_same ⟨0, by omega⟩ j hr_ne0).trans hiff.symm
        · exact (houter_inl_same q hsp).trans hiff.symm
      · have hm_lt_s := m_sub.2
        have hemb_m : (Sum.inr (m_sub, j) : TentacleVert n s) =
            tentacleEmbedVert n s hn (⟨m_sub.1 + 1, by omega⟩, j) := rfl
        rw [hemb_m] at hz_not ⊢
        have hm_ne_r : m_sub.1 + 1 ≠ r.1 := by
          have := mt (hmem_Vr_emb ⟨m_sub.1 + 1, by omega⟩ j).mpr hz_not
          dsimp at this; exact this
        rcases lt_or_gt_of_ne hm_ne_r with hlt | hgt
        · exact (houter_emb_same ⟨m_sub.1 + 1, by omega⟩ j hlt).trans hiff.symm
        · exact hinner_same_tip ⟨m_sub.1 + 1, by omega⟩ j hgt
    -- Choose sign `s₀ ∈ {1, -1}` putting all `z ∉ V_r` strictly below the plane:
    have hutip_ne : ⟪ν_r, u_tip.1 - C.c⟫ ≠ C.r_mid * d_r :=
      hvert_av_r u_tip (mt (hmem_Vr_emb ⟨s, Nat.lt_succ_self s⟩ 0).mp
        (by have := r.2; dsimp; omega))
    let s₀ : ℝ := if ⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r then 1 else -1
    have hoff_s₀ : ∀ z : C.P_can.Vertex, z ∉ V_r →
        ⟪s₀ • ν_r, z.1⟫ < ⟪s₀ • ν_r, C.c⟫ + C.r_mid * (s₀ * d_r) := by
      intro z hz_not
      have hiff_z := hall_iff_tip z hz_not
      have hz_ne := hvert_av_r z hz_not
      dsimp [s₀]
      split_ifs with hlt_tip
      · rw [one_smul, one_mul]
        have hlt_z := hiff_z.mpr hlt_tip
        rw [inner_sub_right] at hlt_z; linarith
      · rw [neg_one_smul, inner_neg_left, inner_neg_left]
        have hge_z : C.r_mid * d_r ≤ ⟪ν_r, z.1 - C.c⟫ :=
          not_lt.mp (mt hiff_z.mp hlt_tip)
        have hgt_z : C.r_mid * d_r < ⟪ν_r, z.1 - C.c⟫ := lt_of_le_of_ne hge_z hz_ne.symm
        rw [inner_sub_right] at hgt_z; linarith
    obtain ⟨G_r, hGr_verts⟩ := facet_of_strict_plane_tri C.P_can w_r (s₀ • ν_r)
      (⟪s₀ • ν_r, C.c⟫ + C.r_mid * (s₀ * d_r)) hc_r_ne
      (fun j ↦ by
        rw [real_inner_smul_left, real_inner_smul_left]
        have h := hon_wr j; rw [inner_sub_right] at h
        linear_combination s₀ * h)
      hoff_s₀
    have hGr_S : G_r ∈ S_fac := hS_eq_and_simp.1.symm ▸ Finset.mem_univ G_r
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hGr_S
    exact hVr_not_facet t hGr_verts
  -- Set `ε_r := -1` if `u_tip` is `< C.r_mid * d_r`, else `+1`:
  let ε_r : ℝ := if ⟪ν_r, u_tip.1 - C.c⟫ < C.r_mid * d_r then -1 else 1
  have hε_cases : ε_r = 1 ∨ ε_r = -1 := by
    dsimp [ε_r]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine ⟨ν_r, d_r, ε_r, hν_r, hd_r_nn, hd_r_lt1, hε_cases, hd_r_sq, hon_wr, hcirc_r,
    ?_, ?_, ?_⟩
  · intro m j hrm
    have hiff_m := hinner_same_tip m j hrm
    have hm_ne := hvert_av_r _ (mt (hmem_Vr_emb m j).mp (by omega))
    dsimp [ε_r]
    split_ifs with hlt_tip
    · have hlt_m := hiff_m.mpr hlt_tip
      rw [neg_one_smul, inner_neg_left]; linarith
    · rw [one_smul, one_mul]
      have hge_m := not_lt.mp (mt hiff_m.mp hlt_tip)
      exact lt_of_le_of_ne hge_m hm_ne.symm
  · intro m j hmr
    have hiff_m := houter_emb_same m j hmr
    have hm_ne := hvert_av_r _ (mt (hmem_Vr_emb m j).mp (by omega))
    dsimp [ε_r]
    split_ifs with hlt_tip
    · rw [neg_neg, one_smul, one_mul]
      have hnot_out : ¬ (⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) :=
        fun ho ↦ hopp_sides ⟨fun _ ↦ ho, fun _ ↦ hlt_tip⟩
      have hge_m := not_lt.mp (mt hiff_m.mp hnot_out)
      exact lt_of_le_of_ne hge_m hm_ne.symm
    · rw [neg_one_smul, inner_neg_left]
      have hout_lt : ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r := by
        by_contra hnot_out
        exact hopp_sides ⟨fun ht ↦ (hlt_tip ht).elim, fun ho ↦ (hnot_out ho).elim⟩
      have hlt_m := hiff_m.mpr hout_lt
      linarith
  · intro q hq
    have hiff_q := houter_inl_same q hq
    have hq_ne := hvert_av_r _ (hmem_Vr_inl q hq)
    dsimp [ε_r]
    split_ifs with hlt_tip
    · rw [neg_neg, one_smul, one_mul]
      have hnot_out : ¬ (⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r) :=
        fun ho ↦ hopp_sides ⟨fun _ ↦ ho, fun _ ↦ hlt_tip⟩
      have hge_q := not_lt.mp (mt hiff_q.mp hnot_out)
      exact lt_of_le_of_ne hge_q hq_ne.symm
    · rw [neg_one_smul, inner_neg_left]
      have hout_lt : ⟪ν_r, u_out.1 - C.c⟫ < C.r_mid * d_r := by
        by_contra hnot_out
        exact hopp_sides ⟨fun ht ↦ (hlt_tip ht).elim, fun ho ↦ (hnot_out ho).elim⟩
      have hlt_q := hiff_q.mpr hout_lt
      linarith

end CanonicalSimplicialAndBelts

/-! ### 4. Exponential Canonical Packing Distortion Lower Bound along Antiprism Belts -/

section ExponentialDistortionLowerBound

-- tier: T2
private lemma tent_unitSphereProbMeasure_open_halfspace {n_vec : Euc 3} (hn : ‖n_vec‖ = 1)
    {s_val : ℝ} (hs_lo : -1 < s_val) (hs_hi : s_val < 1) :
    unitSphereProbMeasure 3 {u : RoundSphere 2 (0 : Euc 3) 1 | s_val < ⟪n_vec, u.coeEuc⟫} =
      ENNReal.ofReal ((1 - s_val) / 2) ∧
    MeasurableSet {u : RoundSphere 2 (0 : Euc 3) 1 | s_val < ⟪n_vec, u.coeEuc⟫} := by
  let u₀ : RoundSphere 2 (0 : Euc 3) 1 :=
    RoundSphere.ofSphere ⟨n_vec, mem_sphere_zero_iff_norm.mpr hn⟩
  set α := Real.arccos s_val
  have hα_pos : 0 < α := Real.arccos_pos.mpr hs_hi
  have hα_le_pi : α ≤ Real.pi := Real.arccos_le_pi s_val
  have hcos_α : Real.cos α = s_val := Real.cos_arccos hs_lo.le hs_hi.le
  have hsin_sq_α : Real.sin (α / 2) ^ 2 = (1 - s_val) / 2 := by
    have h1 := Real.cos_two_mul (α / 2)
    have h2 := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring, hcos_α] at h1
    linarith only [h1, h2]
  have hopen_eq :
      {u : RoundSphere 2 (0 : Euc 3) 1 | s_val < ⟪n_vec, u.coeEuc⟫} = Metric.ball u₀ α := by
    ext u
    simp only [Set.mem_ofPred_eq, Metric.mem_ball]
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have hu_n : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
    have hang_eq : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
        InnerProductGeometry.angle n_vec u.coeEuc := by
      rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]; rfl
    rw [hang_eq]
    have hθ_Icc : InnerProductGeometry.angle n_vec u.coeEuc ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨hα_pos.le, hα_le_pi⟩
    rw [← Real.strictAntiOn_cos.lt_iff_gt hα_Icc hθ_Icc, hcos_α,
      InnerProductGeometry.cos_angle, hn, hu_n, one_mul, div_one]
  have ho : IsOpen {u : RoundSphere 2 (0 : Euc 3) 1 | s_val < ⟪n_vec, u.coeEuc⟫} :=
    isOpen_lt continuous_const
      (continuous_const.inner (continuous_subtype_val.comp RoundSphere.continuous_toSphere))
  refine ⟨?_, ho.measurableSet⟩
  rw [hopen_eq, (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀).2 hα_pos hα_le_pi, hsin_sq_α]

-- tier: T1
private lemma tent_belt_cap_sum_four_gt {t₀ t₁ t₂ R₀ R₁ R₂ d : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hR₀_sq : R₀ ^ 2 = 1 + t₀ ^ 2) (hR₁_sq : R₁ ^ 2 = 1 + t₁ ^ 2)
    (hR₂_sq : R₂ ^ 2 = 1 + t₂ ^ 2)
    (hd_sq : 1 - d ^ 2 = t₀ * t₁ * t₂ / (t₀ + t₁ + t₂)) :
    (1 - d ^ 2) / 2 < 4 * ((1 - R₀⁻¹) / 2 + (1 - R₁⁻¹) / 2 + (1 - R₂⁻¹) / 2) := by
  have hcap_pos : ∀ {t R : ℝ}, 0 < t → 0 < R → R ^ 2 = 1 + t ^ 2 → 0 < (1 - R⁻¹) / 2 := by
    intro t R ht hR hsq
    have hR2 : (1 : ℝ) ^ 2 < R ^ 2 := by nlinarith only [hsq, sq_pos_of_pos ht]
    have hR_gt1 : 1 < R := (sq_lt_sq₀ zero_le_one hR.le).mp hR2
    have hinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
    linarith only [hinv]
  have hcap_ge1 : ∀ {t R : ℝ}, 1 ≤ t → 0 < R → R ^ 2 = 1 + t ^ 2 → 1 / 8 < (1 - R⁻¹) / 2 := by
    intro t R ht hR hsq
    have hR2 : (4 / 3 : ℝ) ^ 2 < R ^ 2 := by nlinarith only [hsq, ht]
    have hR_gt : 4 / 3 < R := (sq_lt_sq₀ (by norm_num) hR.le).mp hR2
    have hinv : R⁻¹ < (4 / 3 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hR_gt
    norm_num at hinv
    linarith only [hinv]
  have hcap_lt1 : ∀ {t R : ℝ}, 0 < t → t < 1 → 0 < R → R ^ 2 = 1 + t ^ 2 →
      t ^ 2 / 8 < (1 - R⁻¹) / 2 := by
    intro t R ht ht1 hR hsq
    have hR2 : R ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith only [hsq, ht, ht1]
    have hR_lt : R < 3 / 2 := (sq_lt_sq₀ hR.le (by norm_num)).mp hR2
    have hid : (1 - R⁻¹) / 2 = t ^ 2 / (2 * R * (R + 1)) := by
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      calc (1 - R⁻¹) * (2 * R * (R + 1)) = 2 * ((1 - R⁻¹) * R) * (R + 1) := by ring
        _ = 2 * (R - 1) * (R + 1) := by rw [sub_mul, one_mul, inv_mul_cancel₀ hR.ne']
        _ = 2 * (R ^ 2 - 1) := by ring
        _ = t ^ 2 * 2 := by rw [hsq]; ring
    rw [hid]
    exact div_lt_div_of_pos_left (sq_pos_of_pos ht) (by positivity) (by nlinarith only [hR, hR_lt])
  have hp0 := hcap_pos ht₀ hR₀ hR₀_sq
  have hp1 := hcap_pos ht₁ hR₁ hR₁_sq
  have hp2 := hcap_pos ht₂ hR₂ hR₂_sq
  have hd_nn := sq_nonneg d
  by_cases hg0 : 1 ≤ t₀
  · have hb0 := hcap_ge1 hg0 hR₀ hR₀_sq
    linarith only [hd_nn, hb0, hp1, hp2]
  · by_cases hg1 : 1 ≤ t₁
    · have hb1 := hcap_ge1 hg1 hR₁ hR₁_sq
      linarith only [hd_nn, hp0, hb1, hp2]
    · by_cases hg2 : 1 ≤ t₂
      · have hb2 := hcap_ge1 hg2 hR₂ hR₂_sq
        linarith only [hd_nn, hp0, hp1, hb2]
      · have hc0 := hcap_lt1 ht₀ (not_le.mp hg0) hR₀ hR₀_sq
        have hc1 := hcap_lt1 ht₁ (not_le.mp hg1) hR₁ hR₁_sq
        have hc2 := hcap_lt1 ht₂ (not_le.mp hg2) hR₂ hR₂_sq
        have hpoly : t₀ * t₁ * t₂ / (t₀ + t₁ + t₂) < t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have hid_p : (t₀ + t₁ + t₂) * (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) - t₀ * t₁ * t₂ =
              t₀ ^ 3 + (t₁ ^ 3 + t₂ ^ 3 + t₀ * (t₁ - t₂) ^ 2 +
                t₀ ^ 2 * (t₁ + t₂) + t₁ * t₂ * (t₀ + t₁ + t₂)) := by ring
          have hp_c : 0 < t₀ ^ 3 := by positivity
          have hp_r : 0 ≤ t₁ ^ 3 + t₂ ^ 3 + t₀ * (t₁ - t₂) ^ 2 +
              t₀ ^ 2 * (t₁ + t₂) + t₁ * t₂ * (t₀ + t₁ + t₂) := by positivity
          linarith only [hid_p, hp_c, hp_r]
        linarith only [hd_sq, hpoly, hc0, hc1, hc2]

-- tier: T2
private lemma tent_primalCap_subset_belt_halfspace {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex) {ν : Euc 3} {d s_dir : ℝ}
    (hs_dir : s_dir = 1 ∨ s_dir = -1)
    (hcirc : ∀ u : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, u.coeEuc⟫ = d →
      ∃ j : Fin 3, RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos u ∈
        C.primalVertexClosedCap (w j))
    {u v : C.P_can.Vertex} (hadj : C.P_can.oneSkeleton.Adj u v)
    (hu_not : ∀ j : Fin 3, u ≠ w j)
    (hu_side : C.r_mid * (s_dir * d) < ⟪s_dir • ν, u.1 - C.c⟫)
    (hv_side : C.r_mid * (s_dir * d) < ⟪s_dir • ν, v.1 - C.c⟫) :
    (∀ z : RoundSphere 2 (0 : Euc 3) 1,
      RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos z ∈ C.primalVertexOpenCap u →
      s_dir * d < ⟪s_dir • ν, z.coeEuc⟫) ∧
    (∀ z : RoundSphere 2 (0 : Euc 3) 1,
      RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos z ∈ C.primalVertexClosedCap u →
      s_dir * d ≤ ⟪s_dir • ν, z.coeEuc⟫) := by
  let H_scale := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  have hr_pos : 0 < C.r_mid := C.r_mid_pos
  have hs_sq : s_dir ^ 2 = 1 := by rcases hs_dir with rfl | rfl <;> norm_num
  have hopen_sub : ∀ z : RoundSphere 2 (0 : Euc 3) 1,
      H_scale z ∈ C.primalVertexOpenCap u → s_dir * d < ⟪s_dir • ν, z.coeEuc⟫ := by
    intro z hz_open
    have hz_n : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
    have hz_in : C.r_mid < ⟪z.coeEuc, u.1 - C.c⟫ := by
      have hop : C.r_mid ^ 2 < ⟪(H_scale z).coeEuc - C.c, u.1 - C.c⟫ := hz_open
      have hsc : (H_scale z).coeEuc - C.c = C.r_mid • z.coeEuc := add_sub_cancel_left C.c _
      rw [hsc, real_inner_smul_left] at hop
      exact lt_of_mul_lt_mul_left
        (by linarith only [hop] : C.r_mid * C.r_mid < C.r_mid * ⟪z.coeEuc, u.1 - C.c⟫) hr_pos.le
    let p_e : Euc 3 := C.tangencyPoint s(u, v)
    have hpe_norm : ‖p_e - C.c‖ = C.r_mid := by
      simpa [dist_eq_norm] using Metric.mem_sphere.mp (C.tangencyPoint_adj_mem_sphere hadj)
    have hpe_u : ⟪p_e - C.c, u.1 - C.c⟫ = C.r_mid ^ 2 :=
      C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
        (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) (Set.mem_insert u.1 {v.1}))
    obtain ⟨a, b, ha, hb, hab, hp_seg⟩ := hseg hadj
    have hpe_side : C.r_mid * (s_dir * d) < ⟪s_dir • ν, p_e - C.c⟫ := by
      have hsub : p_e - C.c = a • (u.1 - C.c) + b • (v.1 - C.c) := by
        calc p_e - C.c = (a • u.1 + b • v.1) - (a + b) • C.c := by rw [hp_seg, hab, one_smul]
          _ = _ := by module
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      have hcomb : (a + b) * (C.r_mid * (s_dir * d)) = C.r_mid * (s_dir * d) := by
        rw [hab, one_mul]
      by_cases ha0 : 0 < a
      · have h1 := mul_lt_mul_of_pos_left hu_side ha0
        have h2 := mul_le_mul_of_nonneg_left hv_side.le hb
        linarith only [h1, h2, hcomb]
      · have hb0 : 0 < b := by linarith only [ha, hab, ha0]
        have h1 := mul_le_mul_of_nonneg_left hu_side.le ha
        have h2 := mul_lt_mul_of_pos_left hv_side hb0
        linarith only [h1, h2, hcomb]
    let z₀ : Euc 3 := C.r_mid⁻¹ • (p_e - C.c)
    have hz₀_n : ‖z₀‖ = 1 := by
      dsimp [z₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hpe_norm,
        inv_mul_cancel₀ hr_pos.ne']
    have hz₀_u : ⟪z₀, u.1 - C.c⟫ = C.r_mid := by
      dsimp [z₀]; rw [real_inner_smul_left, hpe_u]; field_simp [hr_pos.ne']
    have hz₀_side : s_dir * d < ⟪s_dir • ν, z₀⟫ := by
      dsimp [z₀]; rw [inner_smul_right]
      have hm := mul_lt_mul_of_pos_left hpe_side (inv_pos.mpr hr_pos)
      rwa [inv_mul_cancel_left₀ hr_pos.ne'] at hm
    by_contra hz_le; push Not at hz_le
    let q_fn (θ : ℝ) : Euc 3 := (1 - θ) • z₀ + θ • z.coeEuc
    have hq_u : ∀ θ ∈ Set.Icc (0 : ℝ) 1, C.r_mid ≤ ⟪q_fn θ, u.1 - C.c⟫ := fun θ ⟨h0, h1⟩ ↦ by
      dsimp [q_fn]
      rw [inner_add_left, real_inner_smul_left z₀ _ (1 - θ),
        real_inner_smul_left z.coeEuc _ θ, hz₀_u]
      have h10 : 0 ≤ 1 - θ := sub_nonneg.mpr h1
      nlinarith only [h0, h10, hz_in]
    have hq_pos_le1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < ‖q_fn θ‖ ∧ ‖q_fn θ‖ ≤ 1 := fun θ hθ ↦ by
      have hle_in := (hq_u θ hθ).trans (real_inner_le_norm (q_fn θ) (u.1 - C.c))
      have hq_ne : q_fn θ ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_mul] at hle_in; linarith only [hr_pos, hle_in]
      have hle1 : ‖q_fn θ‖ ≤ 1 := by
        dsimp [q_fn]
        calc ‖(1 - θ) • z₀ + θ • z.coeEuc‖ ≤ ‖(1 - θ) • z₀‖ + ‖θ • z.coeEuc‖ := norm_add_le _ _
          _ = (1 - θ) + θ := by
              rw [norm_smul (1 - θ) z₀, norm_smul θ z.coeEuc, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1,
                hz₀_n, hz_n, mul_one, mul_one]
          _ = 1 := sub_add_cancel 1 θ
      exact ⟨norm_pos_iff.mpr hq_ne, hle1⟩
    let γ_fn (θ : ℝ) : Euc 3 := ‖q_fn θ‖⁻¹ • q_fn θ
    let φ_fn (θ : ℝ) : ℝ := ⟪s_dir • ν, γ_fn θ⟫
    have hφ_cont : ContinuousOn φ_fn (Set.Icc 0 1) := by
      have hq_cont : Continuous q_fn :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      refine continuousOn_const.inner
        (ContinuousOn.smul (f := fun θ ↦ ‖q_fn θ‖⁻¹) (g := q_fn) ?_ hq_cont.continuousOn)
      exact hq_cont.norm.continuousOn.inv₀ fun θ hθ ↦ (hq_pos_le1 θ hθ).1.ne'
    have hφ0 : s_dir * d < φ_fn 0 := by dsimp [φ_fn, γ_fn, q_fn]; simp [hz₀_n, hz₀_side]
    have hφ1 : φ_fn 1 ≤ s_dir * d := by dsimp [φ_fn, γ_fn, q_fn]; simp [hz_n, hz_le]
    obtain ⟨θ_st, hθ_Icc, hφ_eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hφ_cont ⟨hφ1, hφ0.le⟩
    have hθ_pos : 0 < θ_st := lt_of_le_of_ne hθ_Icc.1 fun h0 ↦ hφ0.ne' (h0 ▸ hφ_eq)
    obtain ⟨hq_st_pos, hq_st_le1⟩ := hq_pos_le1 θ_st hθ_Icc
    have hγ_norm : ‖γ_fn θ_st‖ = 1 := by
      dsimp [γ_fn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_st_pos),
        inv_mul_cancel₀ hq_st_pos.ne']
    let u_st : RoundSphere 2 (0 : Euc 3) 1 :=
      RoundSphere.ofSphere ⟨γ_fn θ_st, mem_sphere_zero_iff_norm.mpr hγ_norm⟩
    have hu_st_d : ⟪ν, u_st.coeEuc⟫ = d := by
      have h1 : s_dir * ⟪ν, γ_fn θ_st⟫ = s_dir * d := by rwa [← real_inner_smul_left]
      change ⟪ν, γ_fn θ_st⟫ = d
      linear_combination s_dir * h1 - (⟪ν, γ_fn θ_st⟫ - d) * hs_sq
    obtain ⟨j, hj_cl⟩ := hcirc u_st hu_st_d
    have hu_st_open : H_scale u_st ∈ C.primalVertexOpenCap u := by
      show C.r_mid ^ 2 < ⟪(H_scale u_st).coeEuc - C.c, u.1 - C.c⟫
      have hsc : (H_scale u_st).coeEuc - C.c = C.r_mid • γ_fn θ_st := add_sub_cancel_left C.c _
      have hqu_gt : C.r_mid < ⟪q_fn θ_st, u.1 - C.c⟫ := by
        dsimp [q_fn]
        rw [inner_add_left, real_inner_smul_left z₀ _ (1 - θ_st),
          real_inner_smul_left z.coeEuc _ θ_st, hz₀_u]
        have h10 : 0 ≤ 1 - θ_st := sub_nonneg.mpr hθ_Icc.2
        nlinarith only [hθ_pos, h10, hz_in]
      have hinv_ge1 : 1 ≤ ‖q_fn θ_st‖⁻¹ := (one_le_inv₀ hq_st_pos).mpr hq_st_le1
      have hγu_gt : C.r_mid < ⟪γ_fn θ_st, u.1 - C.c⟫ := by
        dsimp [γ_fn]; rw [real_inner_smul_left]
        nlinarith only [hr_pos, hqu_gt, hinv_ge1]
      rw [hsc, real_inner_smul_left]
      nlinarith only [hr_pos, hγu_gt]
    obtain ⟨hadj_uw, heq_pe⟩ :=
      (C.closedPrimalCap_card_le_two hseg (H_scale u_st)).2 (hu_not j)
        (le_of_lt (show C.r_mid ^ 2 < _ from hu_st_open)) hj_cl
    have hpol := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_uw
      (subset_affineSpan ℝ ({u.1, (w j).1} : Set (Euc 3)) (Set.mem_insert u.1 {(w j).1}))
    have hop_lt : C.r_mid ^ 2 < ⟪(H_scale u_st).coeEuc - C.c, u.1 - C.c⟫ := hu_st_open
    rw [heq_pe, hpol] at hop_lt
    exact lt_irrefl _ hop_lt
  refine ⟨hopen_sub, fun z hz_cl ↦ ?_⟩
  by_contra hlt_z; push Not at hlt_z
  have hz_n : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
  have hz_in : C.r_mid ≤ ⟪z.coeEuc, u.1 - C.c⟫ := by
    have hcl : C.r_mid ^ 2 ≤ ⟪(H_scale z).coeEuc - C.c, u.1 - C.c⟫ := hz_cl
    have hsc : (H_scale z).coeEuc - C.c = C.r_mid • z.coeEuc := add_sub_cancel_left C.c _
    rw [hsc, real_inner_smul_left] at hcl
    exact le_of_mul_le_mul_left
      (by linarith only [hcl] : C.r_mid * C.r_mid ≤ C.r_mid * ⟪z.coeEuc, u.1 - C.c⟫) hr_pos
  have hnu_gt : C.r_mid < ‖u.1 - C.c‖ := by
    simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center u
  have hnu_pos : 0 < ‖u.1 - C.c‖ := hr_pos.trans hnu_gt
  let x_u : Euc 3 := ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
  have hxu_n : ‖x_u‖ = 1 := by
    dsimp [x_u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu_pos),
      inv_mul_cancel₀ hnu_pos.ne']
  have hxu_u : ⟪x_u, u.1 - C.c⟫ = ‖u.1 - C.c‖ := by
    dsimp [x_u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnu_pos.ne']
  let p_fn (t : ℝ) : Euc 3 := (1 - t) • z.coeEuc + t • x_u
  have hp_cont : Continuous p_fn :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hp0_n : ‖p_fn 0‖ ≠ 0 := by simp [p_fn, hz_n]
  have hψ_cont : ContinuousAt (fun t : ℝ ↦ ⟪s_dir • ν, ‖p_fn t‖⁻¹ • p_fn t⟫) 0 :=
    continuousAt_const.inner ((hp_cont.norm.continuousAt.inv₀ hp0_n).smul hp_cont.continuousAt)
  have hψ0 : ⟪s_dir • ν, ‖p_fn 0‖⁻¹ • p_fn 0⟫ < s_dir * d := by simp [p_fn, hz_n, hlt_z]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hψ_cont.eventually (gt_mem_nhds hψ0))
  set t₀ : ℝ := min (1 / 2) (δ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hd_t₀ : dist t₀ 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht₀_pos]
    linarith [min_le_right (1 / 2) (δ / 2)]
  have hψ_lt : ⟪s_dir • ν, ‖p_fn t₀‖⁻¹ • p_fn t₀⟫ < s_dir * d := hδ_ball hd_t₀
  have hpu_gt : C.r_mid < ⟪p_fn t₀, u.1 - C.c⟫ := by
    dsimp [p_fn]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu_u]
    have h1t : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt1
    nlinarith only [ht₀_pos, h1t, hz_in, hnu_gt]
  have hp_pos : 0 < ‖p_fn t₀‖ := by
    have hle_in := hpu_gt.le.trans (real_inner_le_norm (p_fn t₀) (u.1 - C.c))
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_mul] at hle_in; linarith only [hr_pos, hle_in]
  have hp_le1 : ‖p_fn t₀‖ ≤ 1 := by
    dsimp [p_fn]
    calc ‖(1 - t₀) • z.coeEuc + t₀ • x_u‖ ≤ ‖(1 - t₀) • z.coeEuc‖ + ‖t₀ • x_u‖ := norm_add_le _ _
      _ = (1 - t₀) + t₀ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr ht₀_lt1), abs_of_pos ht₀_pos, hz_n, hxu_n, mul_one, mul_one]
      _ = 1 := sub_add_cancel 1 t₀
  have hn_unit : ‖‖p_fn t₀‖⁻¹ • p_fn t₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
  let z_t : RoundSphere 2 (0 : Euc 3) 1 :=
    RoundSphere.ofSphere ⟨‖p_fn t₀‖⁻¹ • p_fn t₀, mem_sphere_zero_iff_norm.mpr hn_unit⟩
  have hzt_open : H_scale z_t ∈ C.primalVertexOpenCap u := by
    show C.r_mid ^ 2 < ⟪(H_scale z_t).coeEuc - C.c, u.1 - C.c⟫
    have hsc : (H_scale z_t).coeEuc - C.c = C.r_mid • (‖p_fn t₀‖⁻¹ • p_fn t₀) :=
      add_sub_cancel_left C.c _
    have hinv_ge1 : 1 ≤ ‖p_fn t₀‖⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le1
    have h1 : C.r_mid < ‖p_fn t₀‖⁻¹ * ⟪p_fn t₀, u.1 - C.c⟫ := by
      nlinarith only [hr_pos, hpu_gt, hinv_ge1]
    rw [hsc, real_inner_smul_left, real_inner_smul_left, sq]
    exact mul_lt_mul_of_pos_left h1 hr_pos
  exact (hopen_sub z_t hzt_open).not_gt hψ_lt

-- tier: T2
private lemma sphere_open_cap_subset_of_disjoint_bdry_and_common_pt
    {n₁ n₂ : Euc 3} {δ₁ δ₂ : ℝ}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hδ₁_lo : -1 < δ₁) (hδ₁_hi : δ₁ < 1)
    (hδ₂_lo : -1 < δ₂) (hδ₂_hi : δ₂ < 1)
    (hno_bdry : ∀ y : RoundSphere 2 (0 : Euc 3) 1,
      δ₂ < ⟪n₂, y.coeEuc⟫ → ⟪n₁, y.coeEuc⟫ ≠ δ₁)
    {z₀ : RoundSphere 2 (0 : Euc 3) 1}
    (hz₀_2 : δ₂ < ⟪n₂, z₀.coeEuc⟫) (hz₀_1 : δ₁ < ⟪n₁, z₀.coeEuc⟫) :
    (∀ z : RoundSphere 2 (0 : Euc 3) 1, δ₂ < ⟪n₂, z.coeEuc⟫ → δ₁ < ⟪n₁, z.coeEuc⟫) ∧
    δ₁ ≤ δ₂ := by
  have hsame_pole : ∀ z : RoundSphere 2 (0 : Euc 3) 1, δ₂ < ⟪n₂, z.coeEuc⟫ →
      (δ₁ < ⟪n₁, z.coeEuc⟫ ↔ δ₁ < ⟪n₁, n₂⟫) := by
    intro z hz_2
    by_cases hzeq : z.coeEuc = n₂
    · rw [hzeq]
    · have hz_n : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
      have hin_lt1 : ⟪n₂, z.coeEuc⟫ < 1 := by
        have hpos : 0 < ‖z.coeEuc - n₂‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzeq))
        rw [norm_sub_sq_real, hz_n, hn₂, real_inner_comm n₂ z.coeEuc] at hpos
        linarith only [hpos]
      have hin_gt_m1 : -1 < ⟪n₂, z.coeEuc⟫ := hδ₂_lo.trans hz_2
      set α := Real.arccos ⟪n₂, z.coeEuc⟫
      have hα_pos : 0 < α := Real.arccos_pos.mpr hin_lt1
      have hα_lt_pi : α < Real.pi := Real.arccos_lt_pi.mpr hin_gt_m1
      have hcos_α : Real.cos α = ⟪n₂, z.coeEuc⟫ := Real.cos_arccos hin_gt_m1.le hin_lt1.le
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
      let v_p : Euc 3 := z.coeEuc - Real.cos α • n₂
      have hvp_orth : ⟪n₂, v_p⟫ = 0 := by
        dsimp [v_p]
        rw [inner_sub_right, hcos_α, inner_smul_right, real_inner_self_eq_norm_sq, hn₂]
        ring
      have hvp_norm : ‖v_p‖ = Real.sin α := by
        have hsq : ‖v_p‖ ^ 2 = Real.sin α ^ 2 := by
          dsimp [v_p]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hz_n, hn₂,
            inner_smul_right, real_inner_comm n₂ z.coeEuc, ← hcos_α]
          have hcs := Real.sin_sq_add_cos_sq α
          linarith only [hcs]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsin_pos.le]
      let w_p : Euc 3 := (Real.sin α)⁻¹ • v_p
      have hwp_n : ‖w_p‖ = 1 := by
        dsimp [w_p]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hvp_norm,
          inv_mul_cancel₀ hsin_pos.ne']
      have hwp_orth : ⟪n₂, w_p⟫ = 0 := by
        dsimp [w_p]; rw [inner_smul_right, hvp_orth, mul_zero]
      have hz_decomp : z.coeEuc = Real.cos α • n₂ + Real.sin α • w_p := by
        dsimp [w_p, v_p]; rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
      let γ (t : ℝ) : Euc 3 := Real.cos (t * α) • n₂ + Real.sin (t * α) • w_p
      have hγ_unit : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ by
        have hsq : ‖γ t‖ ^ 2 = 1 := by
          dsimp [γ]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, hn₂, hwp_n, real_inner_smul_left, inner_smul_right,
            hwp_orth, mul_zero, mul_zero, mul_zero, add_zero]
          have hcs := Real.cos_sq_add_sin_sq (t * α)
          linarith only [hcs]
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (γ t)])
      have hγ_in2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ₂ < ⟪n₂, γ t⟫ := fun t ⟨ht0, ht1⟩ ↦ by
        have hin_γ : ⟪n₂, γ t⟫ = Real.cos (t * α) := by
          dsimp [γ]
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hn₂, hwp_orth]
          ring
        rw [hin_γ]
        have hcos_ge : Real.cos α ≤ Real.cos (t * α) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg ht0 hα_pos.le,
              (mul_le_of_le_one_left hα_pos.le ht1).trans hα_lt_pi.le⟩
            ⟨hα_pos.le, hα_lt_pi.le⟩
            (mul_le_of_le_one_left hα_pos.le ht1)
        linarith only [hz_2, hcos_α, hcos_ge]
      have hγ_ne_δ₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪n₁, γ t⟫ ≠ δ₁ := fun t ht ↦
        hno_bdry (RoundSphere.ofSphere ⟨γ t, mem_sphere_zero_iff_norm.mpr (hγ_unit t)⟩)
          (hγ_in2 t ht)
      have hγ_cont : Continuous (fun t : ℝ ↦ ⟪n₁, γ t⟫) :=
        continuous_const.inner
          (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).smul
              continuous_const).add
            ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).smul continuous_const))
      have hγ0 : γ 0 = n₂ := by simp [γ]
      have hγ1 : γ 1 = z.coeEuc := by dsimp [γ]; rw [one_mul, ← hz_decomp]
      constructor
      · intro hz_1
        by_contra hn2_le; push Not at hn2_le
        have h0_le : ⟪n₁, γ 0⟫ ≤ δ₁ := hγ0 ▸ hn2_le
        have h1_lt : δ₁ < ⟪n₁, γ 1⟫ := hγ1 ▸ hz_1
        obtain ⟨t_m, ht_Icc, ht_eq⟩ :=
          intermediate_value_Icc (zero_le_one' ℝ) hγ_cont.continuousOn ⟨h0_le, h1_lt.le⟩
        exact hγ_ne_δ₁ t_m ht_Icc ht_eq
      · intro hn2_1
        by_contra hz_le; push Not at hz_le
        have h0_lt : δ₁ < ⟪n₁, γ 0⟫ := hγ0 ▸ hn2_1
        have h1_le : ⟪n₁, γ 1⟫ ≤ δ₁ := hγ1 ▸ hz_le
        obtain ⟨t_m, ht_Icc, ht_eq⟩ :=
          intermediate_value_Icc' (zero_le_one' ℝ) hγ_cont.continuousOn ⟨h1_le, h0_lt.le⟩
        exact hγ_ne_δ₁ t_m ht_Icc ht_eq
  have hpole_1 : δ₁ < ⟪n₁, n₂⟫ := (hsame_pole z₀ hz₀_2).mp hz₀_1
  have hsub : ∀ z : RoundSphere 2 (0 : Euc 3) 1, δ₂ < ⟪n₂, z.coeEuc⟫ → δ₁ < ⟪n₁, z.coeEuc⟫ :=
    fun z hz_2 ↦ (hsame_pole z hz_2).mpr hpole_1
  refine ⟨hsub, ?_⟩
  have hm1 := (tent_unitSphereProbMeasure_open_halfspace hn₁ hδ₁_lo hδ₁_hi).1
  have hm2 := (tent_unitSphereProbMeasure_open_halfspace hn₂ hδ₂_lo hδ₂_hi).1
  have hle_m : unitSphereProbMeasure 3 {u : RoundSphere 2 (0 : Euc 3) 1 | δ₂ < ⟪n₂, u.coeEuc⟫} ≤
      unitSphereProbMeasure 3 {u : RoundSphere 2 (0 : Euc 3) 1 | δ₁ < ⟪n₁, u.coeEuc⟫} :=
    measure_mono fun z hz ↦ hsub z hz
  rw [hm1, hm2] at hle_m
  have hle_r := (ENNReal.ofReal_le_ofReal_iff (by linarith only [hδ₁_hi])).mp hle_m
  linarith only [hle_r]

-- tier: T2
/-- **Exponentially Unbounded Canonical Packing Distortion on `antiprismTentacle`
(`AlexandrovSpectralPolytopes-V7-2026.tex`, Example 1 Part 3, L1521–1536)**:
for all `2 ≤ s ≤ n` and EVERY canonical midsphere realization
`C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn)` satisfying `C.HasEdgeSegmentTangency`,
$$\tau(H_{n,s})^2 > \frac{9}{2\,(7\,(4 n^2 + 2 + 3 s) - 8)}\,
  \Bigl(\frac{5}{4}\Bigr)^{\lfloor s / 2 \rfloor}.$$ -/
theorem antiprismTentacle_canPackingDistortion_gt (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn))
    (hseg : C.HasEdgeSegmentTangency) :
    9 / (2 * (7 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) - 8)) * (5 / 4 : ℝ) ^ (s / 2) <
      C.canPackingDistortion ^ 2 := by
  have hn : 2 ≤ n := hs.trans hsn
  let H := antiprismTentacle n s hs hsn
  obtain ⟨_, hV_H, _, _, _, eV_H, _, hadj_H, hdeg_oct_H, _⟩ :=
    antiprismTentacle_card_and_maxDegree n s hs hsn
  obtain ⟨hemb_inj, _, _, _, _, _⟩ := tentacle_combinatorial_props hs hn
  obtain ⟨hSimp_can, eV_can, hadj_can, hbelts⟩ :=
    antiprismTentacle_can_simplicial_and_belts n s hs hsn C hseg
  choose νOf dOf εOf hbelt_spec using hbelts
  let H_scale : RoundSphere 2 (0 : Euc 3) 1 ≃ₜ RoundSphere 2 C.c C.r_mid :=
    RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  let U_pOpen (v : C.P_can.Vertex) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    H_scale ⁻¹' C.primalVertexOpenCap v
  let capArea (v : C.P_can.Vertex) : ℝ := (1 - (C.canVertexNormRatio v)⁻¹) / 2
  have hcap_pos : ∀ v : C.P_can.Vertex, 0 < capArea v := fun v ↦ by
    dsimp [capArea]
    have := inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v)
    linarith
  have hUp_meas : ∀ v : C.P_can.Vertex,
      unitSphereProbMeasure 3 (U_pOpen v) = ENNReal.ofReal (capArea v) ∧
      MeasurableSet (U_pOpen v) := fun v ↦ by
    have hRv_gt1 : 1 < C.canVertexNormRatio v := C.one_lt_canVertexNormRatio v
    have hRv_pos : 0 < C.canVertexNormRatio v := zero_lt_one.trans hRv_gt1
    have hnv : ‖v.1 - C.c‖ = C.r_mid * C.canVertexNormRatio v := by
      dsimp [CanonicalMidsphere3.canVertexNormRatio]
      rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
    have hp : 0 < ‖v.1 - C.c‖ := by rw [hnv]; exact mul_pos C.r_mid_pos hRv_pos
    let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hunit_v : ‖x_v‖ = 1 := by
      dsimp [x_v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hiff : U_pOpen v =
        {u : RoundSphere 2 (0 : Euc 3) 1 | (C.canVertexNormRatio v)⁻¹ < ⟪x_v, u.coeEuc⟫} := by
      ext u
      simp only [U_pOpen, Set.mem_preimage, CanonicalMidsphere3.primalVertexOpenCap,
        Set.mem_ofPred_eq, H_scale, RoundSphere.scaleHomeomorph]
      change C.r_mid ^ 2 <
        ⟪(RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c, v.1 - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, real_inner_smul_left]
      have hlhs : C.r_mid ^ 2 = (C.r_mid * ‖v.1 - C.c‖) * (C.canVertexNormRatio v)⁻¹ := by
        rw [hnv]; field_simp [C.r_mid_pos.ne', hRv_pos.ne']
      have hrhs : C.r_mid * ⟪u.coeEuc, v.1 - C.c⟫ =
          (C.r_mid * ‖v.1 - C.c‖) * ⟪x_v, u.coeEuc⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_comm (v.1 - C.c) u.coeEuc]
        field_simp [hp.ne']
      rw [hlhs, hrhs]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (mul_pos C.r_mid_pos hp).le,
        fun h ↦ mul_lt_mul_of_pos_left h (mul_pos C.r_mid_pos hp)⟩
    have hm := tent_unitSphereProbMeasure_open_halfspace hunit_v
      (by linarith [inv_pos.mpr hRv_pos]) (inv_lt_one_of_one_lt₀ hRv_gt1)
    exact ⟨hiff ▸ hm.1, hiff ▸ hm.2⟩
  -- Adjacency helper along every belt `(m, j) ~ (m, triNext3 j)` and inside `OuterBase`:
  have hadj_belt_next : ∀ (m : Fin (s + 1)) (j : Fin 3),
      C.P_can.oneSkeleton.Adj (eV_can (tentacleEmbedVert n s hn (m, j)))
        (eV_can (tentacleEmbedVert n s hn (m, triNext3 j))) := by
    intro m j
    by_cases hms : m.1 < s
    · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inl (⟨m.1, hms⟩, j, true), Sum.inl_ne_inr⟩,
        0, 1, by decide, rfl, rfl⟩
    · have hm2 := m.2
      have hm_eq : m = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp; omega)
      rw [hm_eq]
      rcases fin3_cases_tent j with rfl | rfl | rfl
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inr true, by simp⟩, 0, 1, by decide, rfl, rfl⟩
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inr true, by simp⟩, 1, 2, by decide, rfl, rfl⟩
      · exact (hadj_can _ _).mpr ⟨Sum.inr ⟨Sum.inr true, by simp⟩, 2, 0, by decide, rfl, rfl⟩
  have hex_outer_base_nb : ∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
      ∃ q' : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q') ∧
        C.P_can.oneSkeleton.Adj (eV_can (Sum.inl q)) (eV_can (Sum.inl q')) := by
    intro q hq
    -- Degree of `eV_can (Sum.inl q)` in `C.P_can` is `≥ 4`:
    have hdeg_ge4 : 4 ≤ C.P_can.oneSkeleton.degree (eV_can (Sum.inl q)) := by
      -- Map via `C.iso`: `C.iso (eV_can (Sum.inl q))` is a vertex of `H` of degree `≥ 4`:
      let v_H : H.Vertex := C.iso (eV_can (Sum.inl q))
      have hdeg_eq : C.P_can.oneSkeleton.degree (eV_can (Sum.inl q)) =
          H.oneSkeleton.degree v_H := (C.iso.degree_eq (eV_can (Sum.inl q))).symm
      rw [hdeg_eq, ← eV_H.apply_symm_apply v_H]
      rcases hx : eV_H.symm v_H with q_H | p_H
      · rw [hdeg_oct_H q_H]; split_ifs <;> omega
      · -- Even on `Sum.inr p_H`, `antiprismTentacle_card_and_maxDegree` gives degree `4` or `6`:
        have hdeg_t := (antiprismTentacle_card_and_maxDegree n s hs hsn).2.2.2.2.2
        obtain ⟨eV_H', _, _, hdo', hdt'⟩ := hdeg_t
        rw [← eV_H'.apply_symm_apply (eV_H (Sum.inr p_H))]
        rcases eV_H'.symm (eV_H (Sum.inr p_H)) with qo | pt
        · rw [hdo' qo]; split_ifs <;> omega
        · rw [hdt' pt]; split_ifs <;> omega
    set S_nb := C.P_can.oneSkeleton.neighborFinset (eV_can (Sum.inl q))
    set S_sp : Finset C.P_can.Vertex :=
      Finset.univ.image (fun j : Fin 3 ↦ eV_can (Sum.inl (octBaseVert n hn j)))
    have hcard_sp : S_sp.card ≤ 3 := Finset.card_image_le.trans (by simp)
    have hcard_nb : 4 ≤ S_nb.card := by
      rwa [C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
    have hnot_sub : ¬ (S_nb ⊆ S_sp) := fun hsub ↦ by
      have := (Finset.card_le_card hsub).trans hcard_sp; omega
    obtain ⟨w_nb, hw_nb_mem, hw_not_sp⟩ := Finset.not_subset.mp hnot_sub
    have hadj_w : C.P_can.oneSkeleton.Adj (eV_can (Sum.inl q)) w_nb :=
      (C.P_can.oneSkeleton.mem_neighborFinset _ _).mp hw_nb_mem
    have hw_eq : eV_can (eV_can.symm w_nb) = w_nb := eV_can.apply_symm_apply w_nb
    rw [← hw_eq] at hadj_w hw_not_sp
    obtain ⟨t_nb, i₀, j₀, _, hti₀, htj₀⟩ := (hadj_can _ _).mp hadj_w
    rcases t_nb with tb | ts
    · dsimp [tentacleTri] at htj₀
      refine ⟨octTri n hn tb.1 j₀, fun ⟨j_sp, hj_sp⟩ ↦ hw_not_sp ?_, htj₀ ▸ hadj_w⟩
      rw [← htj₀, ← hj_sp]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j_sp)
    · exfalso
      dsimp [tentacleTri] at hti₀
      by_cases hm0 : (antiprismTri (s + 1) (by omega) ts.1 i₀).1.1 = 0 <;>
        simp only [tentacleEmbedVert, hm0, ↓reduceDIte] at hti₀
      · exact hq ⟨_, Sum.inl.inj hti₀⟩
      · cases hti₀
  -- Belt properties for each `r : Fin s`:
  let wBelt (r : Fin s) (j : Fin 3) : C.P_can.Vertex :=
    eV_can (tentacleEmbedVert n s hn (⟨r.1, by omega⟩, j))
  have hn_in_unit : ∀ r : Fin s, ‖εOf r • νOf r‖ = 1 := fun r ↦ by
    obtain ⟨hν, _, _, hε, _, _, _, _, _, _⟩ := hbelt_spec r
    rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    rcases hε with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hn_out_unit : ∀ r : Fin s, ‖(-εOf r) • νOf r‖ = 1 := fun r ↦ by
    rw [neg_smul, norm_neg]; exact hn_in_unit r
  have hδ_bounds : ∀ r : Fin s,
      (-1 < εOf r * dOf r ∧ εOf r * dOf r < 1) ∧
      (-1 < -εOf r * dOf r ∧ -εOf r * dOf r < 1) := fun r ↦ by
    obtain ⟨_, hd0, hd1, hε, _, _, _, _, _, _⟩ := hbelt_spec r
    rcases hε with h1 | hm1
    · rw [h1]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [hm1]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- Monotonicity `εOf r * dOf r ≤ εOf r' * dOf r'` for `r.1 < r'.1`:
  have hδ_mono : ∀ (r r' : Fin s), r.1 < r'.1 → εOf r * dOf r ≤ εOf r' * dOf r' := by
    intro r r' hrr'
    obtain ⟨hν_r, _, _, hε_r, _, _, hcirc_r, hin_r, _, _⟩ := hbelt_spec r
    obtain ⟨hν_r', _, _, hε_r', _, _, hcirc_r', hin_r', hout_r', _⟩ := hbelt_spec r'
    have hno_bdry : ∀ y : RoundSphere 2 (0 : Euc 3) 1,
        εOf r' * dOf r' < ⟪εOf r' • νOf r', y.coeEuc⟫ →
        ⟪εOf r • νOf r, y.coeEuc⟫ ≠ εOf r * dOf r := by
      intro y hy_in' heq_r
      have hy_dr : ⟪νOf r, y.coeEuc⟫ = dOf r := by
        rw [real_inner_smul_left] at heq_r
        rcases hε_r with h1 | hm1 <;> [rw [h1] at heq_r; rw [hm1] at heq_r] <;> linarith
      obtain ⟨j, hj_cl⟩ := hcirc_r y hy_dr
      have hnot_wr' : ∀ j' : Fin 3, wBelt r j ≠ wBelt r' j' := fun j' heq ↦ by
        have hp := hemb_inj (eV_can.injective heq)
        have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) hp
        dsimp at hv; omega
      have hadj_wr : C.P_can.oneSkeleton.Adj (wBelt r j) (wBelt r (triNext3 j)) :=
        hadj_belt_next ⟨r.1, by omega⟩ j
      have hcl_out := (tent_primalCap_subset_belt_halfspace C hseg (wBelt r')
        (by rcases hε_r' with h1 | hm1 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
          : -εOf r' = 1 ∨ -εOf r' = -1)
        hcirc_r' hadj_wr hnot_wr'
        (hout_r' ⟨r.1, by omega⟩ j hrr')
        (hout_r' ⟨r.1, by omega⟩ (triNext3 j) hrr')).2 y hj_cl
      rw [neg_smul, inner_neg_left] at hcl_out
      linarith only [hy_in', hcl_out]
    -- Common point `z_tip` at tip vertex `(s, 0)` belongs to both `Cap_in(r')` and `Cap_in(r)`:
    let u_tip : C.P_can.Vertex := eV_can (tentacleEmbedVert n s hn (⟨s, Nat.lt_succ_self s⟩, 0))
    have hntip_gt : C.r_mid < ‖u_tip.1 - C.c‖ := by
      simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center u_tip
    have hntip_pos : 0 < ‖u_tip.1 - C.c‖ := C.r_mid_pos.trans hntip_gt
    have hutip_unit : ‖‖u_tip.1 - C.c‖⁻¹ • (u_tip.1 - C.c)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hntip_pos),
        inv_mul_cancel₀ hntip_pos.ne']
    let z_tip : RoundSphere 2 (0 : Euc 3) 1 :=
      RoundSphere.ofSphere ⟨‖u_tip.1 - C.c‖⁻¹ • (u_tip.1 - C.c),
        mem_sphere_zero_iff_norm.mpr hutip_unit⟩
    have hztip_open : H_scale z_tip ∈ C.primalVertexOpenCap u_tip := by
      show C.r_mid ^ 2 < ⟪(H_scale z_tip).coeEuc - C.c, u_tip.1 - C.c⟫
      have hsc : (H_scale z_tip).coeEuc - C.c =
          C.r_mid • (‖u_tip.1 - C.c‖⁻¹ • (u_tip.1 - C.c)) := add_sub_cancel_left C.c _
      rw [hsc, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hc : ‖u_tip.1 - C.c‖⁻¹ * ‖u_tip.1 - C.c‖ ^ 2 = ‖u_tip.1 - C.c‖ := by
        field_simp [hntip_pos.ne']
      rw [hc, sq]
      exact mul_lt_mul_of_pos_left hntip_gt C.r_mid_pos
    have hadj_tip : C.P_can.oneSkeleton.Adj u_tip
        (eV_can (tentacleEmbedVert n s hn (⟨s, Nat.lt_succ_self s⟩, triNext3 0))) :=
      hadj_belt_next ⟨s, Nat.lt_succ_self s⟩ 0
    have htip_in_r : εOf r * dOf r < ⟪εOf r • νOf r, z_tip.coeEuc⟫ :=
      (tent_primalCap_subset_belt_halfspace C hseg (wBelt r) hε_r hcirc_r hadj_tip
        (fun j heq ↦ by
          have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
            (hemb_inj (eV_can.injective heq))
          have := r.2; dsimp at hv; omega)
        (hin_r ⟨s, Nat.lt_succ_self s⟩ 0 (by have := r.2; dsimp; omega))
        (hin_r ⟨s, Nat.lt_succ_self s⟩ (triNext3 0) (by have := r.2; dsimp; omega))).1
        z_tip hztip_open
    have htip_in_r' : εOf r' * dOf r' < ⟪εOf r' • νOf r', z_tip.coeEuc⟫ :=
      (tent_primalCap_subset_belt_halfspace C hseg (wBelt r') hε_r' hcirc_r' hadj_tip
        (fun j heq ↦ by
          have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
            (hemb_inj (eV_can.injective heq))
          have := r'.2; dsimp at hv; omega)
        (hin_r' ⟨s, Nat.lt_succ_self s⟩ 0 (by have := r'.2; dsimp; omega))
        (hin_r' ⟨s, Nat.lt_succ_self s⟩ (triNext3 0) (by have := r'.2; dsimp; omega))).1
        z_tip hztip_open
    exact (sphere_open_cap_subset_of_disjoint_bdry_and_common_pt
      (hn_in_unit r) (hn_in_unit r')
      (hδ_bounds r).1.1 (hδ_bounds r).1.2 (hδ_bounds r').1.1 (hδ_bounds r').1.2
      hno_bdry htip_in_r' htip_in_r).2
  -- Define `InnerFinset m`, `OuterFinset m`, `BeltFinset r`, and cap-area sums `a_seq`, `b_seq`:
  let embCan (p : Fin (s + 1) × Fin 3) : C.P_can.Vertex := eV_can (tentacleEmbedVert n s hn p)
  have hembCan_inj : Function.Injective embCan := eV_can.injective.comp hemb_inj
  let InnerFinset (m : ℕ) : Finset C.P_can.Vertex :=
    (Finset.univ.filter (fun p : Fin (s + 1) × Fin 3 ↦ m ≤ p.1.1)).image embCan
  let OuterBaseFinset : Finset C.P_can.Vertex :=
    (Finset.univ.filter (fun q : OctSubVert n ↦ ¬ ∃ j : Fin 3, octBaseVert n hn j = q)).image
      (fun q ↦ eV_can (Sum.inl q))
  let OuterBeltFinset (m : ℕ) : Finset C.P_can.Vertex :=
    (Finset.univ.filter (fun p : Fin (s + 1) × Fin 3 ↦ p.1.1 < m)).image embCan
  let OuterFinset (m : ℕ) : Finset C.P_can.Vertex := OuterBaseFinset ∪ OuterBeltFinset m
  let BeltFinset (r : Fin s) : Finset C.P_can.Vertex := Finset.univ.image (wBelt r)
  let a_seq (m : ℕ) : ℝ := ∑ v ∈ InnerFinset m, capArea v
  let b_seq (m : ℕ) : ℝ := ∑ v ∈ OuterFinset m, capArea v
  let S_belt (r : Fin s) : ℝ := ∑ v ∈ BeltFinset r, capArea v
  -- Disjointness of `OuterBaseFinset` from `range embCan`:
  have hdisj_base_emb : ∀ p : Fin (s + 1) × Fin 3, embCan p ∉ OuterBaseFinset := by
    intro p hm
    obtain ⟨q, hq_f, heq⟩ := Finset.mem_image.mp hm
    have hq_not := (Finset.mem_filter.mp hq_f).2
    have hpq := eV_can.injective heq
    by_cases hp0 : p.1.1 = 0 <;> simp only [tentacleEmbedVert, hp0, ↓reduceDIte] at hpq
    · exact hq_not ⟨p.2, (Sum.inl.inj hpq).symm⟩
    · cases hpq
  -- Finset subset cap-area bound helper:
  have hsum_sub_cap : ∀ (S : Finset C.P_can.Vertex) (n_v : Euc 3) (δ : ℝ),
      ‖n_v‖ = 1 → -1 < δ → δ < 1 →
      (∀ u ∈ S, ∀ z : RoundSphere 2 (0 : Euc 3) 1,
        H_scale z ∈ C.primalVertexOpenCap u → δ < ⟪n_v, z.coeEuc⟫) →
      (∑ u ∈ S, capArea u) ≤ (1 - δ) / 2 := by
    intro S n_v δ hn_v hδ_lo hδ_hi hsub_S
    have hdisj : Pairwise fun u v : C.P_can.Vertex ↦ Disjoint (U_pOpen u) (U_pOpen v) :=
      fun u v huv ↦ (C.primalVertexOpenCap_pairwiseDisjoint hseg huv).preimage H_scale
    have hbi : (∑ u ∈ S, unitSphereProbMeasure 3 (U_pOpen u)) =
        unitSphereProbMeasure 3 (⋃ u ∈ S, U_pOpen u) :=
      (measure_biUnion_finset (fun u _ v _ huv ↦ hdisj huv) fun u _ ↦ (hUp_meas u).2).symm
    have hle_m : unitSphereProbMeasure 3 (⋃ u ∈ S, U_pOpen u) ≤
        unitSphereProbMeasure 3 {z : RoundSphere 2 (0 : Euc 3) 1 | δ < ⟪n_v, z.coeEuc⟫} := by
      refine measure_mono fun z hz ↦ ?_
      obtain ⟨u, huS, hzu⟩ := Set.mem_iUnion₂.mp hz
      exact hsub_S u huS z hzu
    rw [← hbi, (tent_unitSphereProbMeasure_open_halfspace hn_v hδ_lo hδ_hi).1] at hle_m
    simp_rw [(hUp_meas _).1] at hle_m
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ (hcap_pos u).le] at hle_m
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith only [hδ_hi])).mp hle_m
  -- Belt identities & step inequalities for every `r : Fin s`:
  have hbelt_step : ∀ r : Fin s,
      a_seq r.1 = S_belt r + a_seq (r.1 + 1) ∧
      b_seq (r.1 + 1) = b_seq r.1 + S_belt r ∧
      a_seq (r.1 + 1) ≤ (1 - εOf r * dOf r) / 2 ∧
      b_seq r.1 ≤ (1 - (-εOf r * dOf r)) / 2 ∧
      (1 - dOf r ^ 2) / 2 < 4 * S_belt r := by
    intro r
    obtain ⟨_, _, _, hε_r, hd_sq_r, _, hcirc_r, hin_r, hout_r, hout_inl_r⟩ := hbelt_spec r
    -- 1. `InnerFinset r.1 = BeltFinset r ∪ InnerFinset (r.1 + 1)` disjointly:
    have hBelt_eq : BeltFinset r =
        (Finset.univ.filter (fun p : Fin (s + 1) × Fin 3 ↦ p.1.1 = r.1)).image embCan := by
      ext v
      simp only [BeltFinset, wBelt, embCan, Finset.mem_image, Finset.mem_univ, Finset.mem_filter,
        true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(⟨r.1, by omega⟩, j), rfl, rfl⟩
      · rintro ⟨⟨m, j⟩, hmr, rfl⟩
        have hm_eq : m = ⟨r.1, by omega⟩ := Fin.ext hmr
        exact ⟨j, by rw [hm_eq]⟩
    have hInner_split : InnerFinset r.1 = BeltFinset r ∪ InnerFinset (r.1 + 1) := by
      dsimp only [InnerFinset]
      rw [hBelt_eq, ← Finset.image_union]
      congr 1; ext ⟨m, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hInner_disj : Disjoint (BeltFinset r) (InnerFinset (r.1 + 1)) := by
      rw [hBelt_eq, Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hv2
      have := hembCan_inj heq; subst this
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      omega
    have ha_eq : a_seq r.1 = S_belt r + a_seq (r.1 + 1) := by
      dsimp [a_seq, S_belt]; rw [hInner_split, Finset.sum_union hInner_disj]
    -- 2. `OuterFinset (r.1 + 1) = OuterFinset r.1 ∪ BeltFinset r` disjointly:
    have hOuterB_split : OuterBeltFinset (r.1 + 1) = OuterBeltFinset r.1 ∪ BeltFinset r := by
      dsimp only [OuterBeltFinset]
      rw [hBelt_eq, ← Finset.image_union]
      congr 1; ext ⟨m, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hOuter_split : OuterFinset (r.1 + 1) = OuterFinset r.1 ∪ BeltFinset r := by
      dsimp [OuterFinset]; rw [hOuterB_split, Finset.union_assoc]
    have hOuter_disj : Disjoint (OuterFinset r.1) (BeltFinset r) := by
      rw [hBelt_eq, Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hv2
      rcases Finset.mem_union.mp hv1 with hbase | hbelt
      · exact hdisj_base_emb p₂ hbase
      · obtain ⟨p₁, hp₁, heq⟩ := Finset.mem_image.mp hbelt
        have := hembCan_inj heq; subst this
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        omega
    have hb_eq : b_seq (r.1 + 1) = b_seq r.1 + S_belt r := by
      dsimp [b_seq, S_belt]; rw [hOuter_split, Finset.sum_union hOuter_disj]
    -- 3. `a_seq (r.1 + 1) ≤ (1 - εOf r * dOf r) / 2`:
    have ha_ub : a_seq (r.1 + 1) ≤ (1 - εOf r * dOf r) / 2 := by
      refine hsum_sub_cap (InnerFinset (r.1 + 1)) (εOf r • νOf r) (εOf r * dOf r)
        (hn_in_unit r) (hδ_bounds r).1.1 (hδ_bounds r).1.2 fun u hu ↦ ?_
      obtain ⟨⟨m, j⟩, hmf, rfl⟩ := Finset.mem_image.mp hu
      have hrm : r.1 < m.1 := by have := (Finset.mem_filter.mp hmf).2; dsimp at this; omega
      exact (tent_primalCap_subset_belt_halfspace C hseg (wBelt r) hε_r hcirc_r
        (hadj_belt_next m j)
        (fun j' heq ↦ by
          have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
            (hemb_inj (eV_can.injective heq))
          dsimp at hv; omega)
        (hin_r m j hrm) (hin_r m (triNext3 j) hrm)).1
    -- 4. `b_seq r.1 ≤ (1 - (-εOf r * dOf r)) / 2`:
    have hb_ub : b_seq r.1 ≤ (1 - (-εOf r * dOf r)) / 2 := by
      have h_eps_neg : -εOf r = 1 ∨ -εOf r = -1 := by
        rcases hε_r with h1 | hm1 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      refine hsum_sub_cap (OuterFinset r.1) ((-εOf r) • νOf r) (-εOf r * dOf r)
        (hn_out_unit r) (hδ_bounds r).2.1 (hδ_bounds r).2.2 fun u hu ↦ ?_
      rcases Finset.mem_union.mp hu with hbase | hbelt
      · obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hbase
        have hq_not := (Finset.mem_filter.mp hqf).2
        obtain ⟨q', hq'_not, hadj_qq'⟩ := hex_outer_base_nb q hq_not
        have hnot_wr : ∀ j' : Fin 3, eV_can (Sum.inl q) ≠ wBelt r j' := fun j' heq ↦ by
          have hpq := eV_can.injective heq
          dsimp [tentacleEmbedVert] at hpq
          split_ifs at hpq with hr0
          exact hq_not ⟨j', (Sum.inl.inj hpq).symm⟩
        exact (tent_primalCap_subset_belt_halfspace C hseg (wBelt r) h_eps_neg hcirc_r
          hadj_qq' hnot_wr (hout_inl_r q hq_not) (hout_inl_r q' hq'_not)).1
      · obtain ⟨⟨m, j⟩, hmf, rfl⟩ := Finset.mem_image.mp hbelt
        have hmr : m.1 < r.1 := (Finset.mem_filter.mp hmf).2
        exact (tent_primalCap_subset_belt_halfspace C hseg (wBelt r) h_eps_neg hcirc_r
          (hadj_belt_next m j)
          (fun j' heq ↦ by
            have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
              (hemb_inj (eV_can.injective heq))
            dsimp at hv; omega)
          (hout_r m j hmr) (hout_r m (triNext3 j) hmr)).1
    -- 5. `(1 - dOf r ^ 2) / 2 < 4 * S_belt r`:
    have hS_eq3 : S_belt r =
        capArea (wBelt r 0) + capArea (wBelt r 1) + capArea (wBelt r 2) := by
      have hw_inj : Function.Injective (wBelt r) := fun j₁ j₂ h ↦
        (Prod.mk.inj (hemb_inj (eV_can.injective h))).2
      dsimp [S_belt, BeltFinset]
      rw [Finset.sum_image fun x _ y _ h ↦ hw_inj h, Fin.sum_univ_three]
    have h4_gt : (1 - dOf r ^ 2) / 2 < 4 * S_belt r := by
      rw [hS_eq3]
      exact tent_belt_cap_sum_four_gt
        (C.canTangentLen_pos _) (C.canTangentLen_pos _) (C.canTangentLen_pos _)
        (C.canVertexNormRatio_pos _) (C.canVertexNormRatio_pos _) (C.canVertexNormRatio_pos _)
        (C.one_add_sq_canTangentLen _).symm (C.one_add_sq_canTangentLen _).symm
        (C.one_add_sq_canTangentLen _).symm hd_sq_r
    exact ⟨ha_eq, hb_eq, ha_ub, hb_ub, h4_gt⟩
  -- Lower bound `t_min ^ 2 / 6 < capArea v` for every vertex `v` (using `N_V ≥ 24`):
  set N_V : ℝ := ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)
  have hNV_card : (Fintype.card H.Vertex : ℝ) = N_V := by
    dsimp [N_V]; exact_mod_cast hV_H
  have hNV_ge24 : 24 ≤ N_V := by
    dsimp [N_V]; exact_mod_cast (by nlinarith : 24 ≤ 4 * n ^ 2 + 2 + 3 * s)
  have htmin_sq_le_half : C.canTangentMin ^ 2 ≤ 1 / 2 := by
    have hbd := canonical_tmin_and_circumradius_bounds C hseg
    have h12 : C.canTangentMin ^ 2 ≤ 12 / N_V := by
      have := hbd.2.1.trans hbd.2.2.1
      rwa [hNV_card] at this
    exact h12.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hcap_gt_tmin6 : ∀ v : C.P_can.Vertex, C.canTangentMin ^ 2 / 6 < capArea v := by
    intro v
    set R_min := Real.sqrt (1 + C.canTangentMin ^ 2)
    have hRmin_pos : 0 < R_min := Real.sqrt_pos.mpr (by positivity)
    have hRmin_sq : R_min ^ 2 = 1 + C.canTangentMin ^ 2 := Real.sq_sqrt (by positivity)
    have hRv_ge : R_min ≤ C.canVertexNormRatio v := by
      have hsq : C.canVertexNormRatio v ^ 2 = 1 + C.canTangentLen v ^ 2 :=
        (C.one_add_sq_canTangentLen v).symm
      have hle := pow_le_pow_left₀ C.canTangentMin_pos.le (C.canTangentMin_le v) 2
      rw [← Real.sqrt_sq (C.canVertexNormRatio_pos v).le, hsq]
      exact Real.sqrt_le_sqrt (by linarith)
    have hRmin_lt : R_min < 9 / 7 :=
      (sq_lt_sq₀ hRmin_pos.le (by norm_num)).mp (by linarith only [hRmin_sq, htmin_sq_le_half])
    have hid_min : (1 - R_min⁻¹) / 2 = C.canTangentMin ^ 2 / (2 * R_min * (R_min + 1)) := by
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      calc (1 - R_min⁻¹) * (2 * R_min * (R_min + 1))
          = 2 * ((1 - R_min⁻¹) * R_min) * (R_min + 1) := by ring
        _ = 2 * (R_min - 1) * (R_min + 1) := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hRmin_pos.ne']
        _ = 2 * (R_min ^ 2 - 1) := by ring
        _ = C.canTangentMin ^ 2 * 2 := by rw [hRmin_sq]; ring
    have hlt_min : C.canTangentMin ^ 2 / 6 < (1 - R_min⁻¹) / 2 := by
      rw [hid_min]
      exact div_lt_div_of_pos_left (sq_pos_of_pos C.canTangentMin_pos) (by positivity)
        (by nlinarith only [hRmin_pos, hRmin_lt])
    have hle_cap : (1 - R_min⁻¹) / 2 ≤ capArea v := by
      dsimp [capArea]
      have hinv := inv_anti₀ hRmin_pos hRv_ge
      linarith only [hinv]
    exact hlt_min.trans_le hle_cap
  have hcard3_gt : ∀ S : Finset C.P_can.Vertex, 3 ≤ S.card →
      (1 / 2 : ℝ) * C.canTangentMin ^ 2 < ∑ v ∈ S, capArea v := by
    intro S hS3
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hgt : ∑ _v ∈ S, (C.canTangentMin ^ 2 / 6) < ∑ v ∈ S, capArea v :=
      Finset.sum_lt_sum_of_nonempty hS_ne fun v _ ↦ hcap_gt_tmin6 v
    rw [Finset.sum_const, nsmul_eq_mul] at hgt
    have h3_r : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS3
    have ht_nn : 0 ≤ C.canTangentMin ^ 2 / 6 := by positivity
    nlinarith only [hgt, h3_r, ht_nn]
  -- `3 ≤ (InnerFinset s).card` and `3 ≤ (OuterFinset 0).card`:
  have hInner_s_ge3 : 3 ≤ (InnerFinset s).card := by
    let tipMap (j : Fin 3) : C.P_can.Vertex := embCan (⟨s, Nat.lt_succ_self s⟩, j)
    have htip_inj : Function.Injective tipMap := fun j₁ j₂ h ↦
      (Prod.mk.inj (hembCan_inj h)).2
    have hsub : Finset.univ.image tipMap ⊆ InnerFinset s := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(⟨s, Nat.lt_succ_self s⟩, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
    calc 3 = (Finset.univ.image tipMap).card := by
          rw [Finset.card_image_of_injective _ htip_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (InnerFinset s).card := Finset.card_le_card hsub
  have hOuter_0_ge3 : 3 ≤ (OuterFinset 0).card := by
    have hcard_oct := (octSub_card_and_incTri hn).1
    let S_oct_sp : Finset (OctSubVert n) := Finset.univ.image (octBaseVert n hn)
    have hsp_le3 : S_oct_sp.card ≤ 3 := Finset.card_image_le.trans (by simp)
    have hfilt_eq : Finset.univ.filter
        (fun q : OctSubVert n ↦ ¬ ∃ j : Fin 3, octBaseVert n hn j = q) =
        Finset.univ \ S_oct_sp := by
      ext q; simp [S_oct_sp]
    have hbase_card : 3 ≤ OuterBaseFinset.card := by
      have hinj_inl : Function.Injective (fun q : OctSubVert n ↦ eV_can (Sum.inl q)) :=
        eV_can.injective.comp Sum.inl_injective
      dsimp [OuterBaseFinset]
      rw [Finset.card_image_of_injective _ hinj_inl, hfilt_eq,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_oct]
      have : 16 ≤ 4 * n ^ 2 := by nlinarith
      omega
    exact hbase_card.trans (Finset.card_le_card Finset.subset_union_left)
  -- `htmax_lb : 12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2`:
  have htmax_lb : 12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2 := by
    have h := (canonical_tmax_sq_ge C hseg hSimp_can).2.2.1
    rwa [hNV_card] at h
  -- Split at midpoint `k := s / 2`:
  set k : ℕ := s / 2
  have hk_ge1 : 1 ≤ k := by omega
  have hk_lt_s : k < s := by omega
  let k_fin : Fin s := ⟨k, hk_lt_s⟩
  have htau_eq : C.canPackingDistortion ^ 2 = (C.canTangentMax / C.canTangentMin) ^ 2 := rfl
  rw [htau_eq]
  by_cases hk_sign : 0 ≤ εOf k_fin * dOf k_fin
  · -- Branch 1: `0 ≤ ε_r * d_r` for all `k ≤ r.1 < s`; shrink inward toward `a_seq s`:
    have ha_step : ∀ r : Fin s, k ≤ r.1 → (5 / 4 : ℝ) * a_seq (r.1 + 1) ≤ a_seq r.1 := by
      intro r hkr
      have hδ_nn : 0 ≤ εOf r * dOf r := by
        rcases eq_or_lt_of_le hkr with heq | hlt
        · have hrk : r = k_fin := Fin.ext heq.symm
          rwa [hrk]
        · exact hk_sign.trans (hδ_mono k_fin r hlt)
      obtain ⟨_, hd0, hd1, hε_r, _, _, _, _, _, _⟩ := hbelt_spec r
      have hsq_eq : (εOf r * dOf r) ^ 2 = dOf r ^ 2 := by
        rcases hε_r with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> ring
      have hδ_le1 : εOf r * dOf r ≤ 1 := (hδ_bounds r).1.2.le
      have hsq_le_δ : dOf r ^ 2 ≤ εOf r * dOf r := by
        rw [← hsq_eq]; nlinarith only [hδ_nn, hδ_le1]
      obtain ⟨ha_eq, _, ha_ub, _, h4_gt⟩ := hbelt_step r
      linarith only [ha_eq, ha_ub, h4_gt, hsq_le_δ]
    have ha_pow : ∀ m : ℕ, m ≤ s - 1 - k →
        (5 / 4 : ℝ) ^ m * a_seq s ≤ a_seq (s - m) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hstep_m := ihm (by omega)
        let r_m : Fin s := ⟨s - (m + 1), by omega⟩
        have hr_succ : r_m.1 + 1 = s - m := by dsimp [r_m]; omega
        have hstep_r := ha_step r_m (by dsimp [r_m]; omega)
        rw [hr_succ] at hstep_r
        calc (5 / 4 : ℝ) ^ (m + 1) * a_seq s
            = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ m * a_seq s) := by rw [pow_succ']; ring
          _ ≤ (5 / 4 : ℝ) * a_seq (s - m) := mul_le_mul_of_nonneg_left hstep_m (by norm_num)
          _ ≤ a_seq (s - (m + 1)) := hstep_r
    have hak1_le : a_seq (k + 1) ≤ 1 / 2 := by
      have hub := (hbelt_step k_fin).2.2.1
      change a_seq (k + 1) ≤ (1 - εOf k_fin * dOf k_fin) / 2 at hub
      linarith only [hub, hk_sign]
    have hlast_lb : (1 / 2 : ℝ) * C.canTangentMin ^ 2 < a_seq s := hcard3_gt _ hInner_s_ge3
    have has_pos : 0 < a_seq s :=
      lt_of_le_of_lt (by positivity) hlast_lb
    have hrec : (5 / 4 : ℝ) ^ (k - 1) * a_seq s ≤ 1 / 2 := by
      have hpow_mono : (5 / 4 : ℝ) ^ (k - 1) ≤ (5 / 4 : ℝ) ^ (s - 1 - k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 := mul_le_mul_of_nonneg_right hpow_mono has_pos.le
      have h2 := ha_pow (s - 1 - k) le_rfl
      have hs_sub : s - (s - 1 - k) = k + 1 := by omega
      rw [hs_sub] at h2
      exact (h1.trans h2).trans hak1_le
    exact v7_tentacle_tau_sq_step_alg C.canTangentMin_pos C.canTangentMax_pos
      (by linarith only [hNV_ge24]) hk_ge1 htmax_lb hlast_lb hrec
  · -- Branch 2: `ε_r * d_r < 0` for all `r.1 < k`; shrink outward toward `b_seq 0`:
    have hk_neg : εOf k_fin * dOf k_fin < 0 := not_le.mp hk_sign
    have hb_step : ∀ r : Fin s, r.1 < k → (5 / 4 : ℝ) * b_seq r.1 ≤ b_seq (r.1 + 1) := by
      intro r hrk
      have hδ_neg : εOf r * dOf r < 0 := (hδ_mono r k_fin hrk).trans_lt hk_neg
      have hmδ_pos : 0 < -εOf r * dOf r := by linarith only [hδ_neg]
      obtain ⟨_, _, _, hε_r, _, _, _, _, _, _⟩ := hbelt_spec r
      have hsq_eq : (-εOf r * dOf r) ^ 2 = dOf r ^ 2 := by
        rcases hε_r with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> ring
      have hmδ_le1 : -εOf r * dOf r ≤ 1 := (hδ_bounds r).2.2.le
      have hsq_le_mδ : dOf r ^ 2 ≤ -εOf r * dOf r := by
        rw [← hsq_eq]; nlinarith only [hmδ_pos, hmδ_le1]
      obtain ⟨_, hb_eq, _, hb_ub, h4_gt⟩ := hbelt_step r
      linarith only [hb_eq, hb_ub, h4_gt, hsq_le_mδ]
    have hb_pow : ∀ m : ℕ, m ≤ k - 1 → (5 / 4 : ℝ) ^ m * b_seq 0 ≤ b_seq m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hstep_m := ihm (by omega)
        let r_m : Fin s := ⟨m, by omega⟩
        have hstep_r := hb_step r_m (by dsimp [r_m]; omega)
        calc (5 / 4 : ℝ) ^ (m + 1) * b_seq 0
            = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ m * b_seq 0) := by rw [pow_succ']; ring
          _ ≤ (5 / 4 : ℝ) * b_seq m := mul_le_mul_of_nonneg_left hstep_m (by norm_num)
          _ ≤ b_seq (m + 1) := hstep_r
    let km1_fin : Fin s := ⟨k - 1, by omega⟩
    have hbkm1_le : b_seq (k - 1) ≤ 1 / 2 := by
      have hneg_km1 : εOf km1_fin * dOf km1_fin < 0 :=
        (hδ_mono km1_fin k_fin (by dsimp [km1_fin, k_fin]; omega)).trans_lt hk_neg
      have hub := (hbelt_step km1_fin).2.2.2.1
      change b_seq (k - 1) ≤ (1 - (-εOf km1_fin * dOf km1_fin)) / 2 at hub
      linarith only [hub, hneg_km1]
    have hlast_lb : (1 / 2 : ℝ) * C.canTangentMin ^ 2 < b_seq 0 := hcard3_gt _ hOuter_0_ge3
    have hrec : (5 / 4 : ℝ) ^ (k - 1) * b_seq 0 ≤ 1 / 2 :=
      (hb_pow (k - 1) le_rfl).trans hbkm1_le
    exact v7_tentacle_tau_sq_step_alg C.canTangentMin_pos C.canTangentMax_pos
      (by linarith only [hNV_ge24]) hk_ge1 htmax_lb hlast_lb hrec

end ExponentialDistortionLowerBound

/-! ### 5. Master Theorem: Fast Mixing and Exponentially Unbounded $\tau$ on `antiprismTentacle` -/

-- tier: T2
/-- **Antiprism-Tentacle Fast Mixing and Exponentially Unbounded Canonical Distortion
(`AlexandrovSpectralPolytopes-V7-2026.tex`, Example 1 Part 3, L1504–1536)**:
for all integers $2 \le s \le n$, the bounded-degree ($\delta_{\max} = 8$) simplicial $3$-polytope
`antiprismTentacle n s hs hsn` ($N_V = 4 n^2 + 2 + 3 s$) simultaneously has $\Theta(N_V^{-1})$
random-walk spectral gap and $\tau^2 \gtrsim N_V^{-1} (5/4)^{\lfloor s / 2 \rfloor}$ across every
canonical midsphere realization `C` with `HasEdgeSegmentTangency`. -/
theorem thm_antiprism_tentacle_fast_mixing_unbounded_tau
    (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    ((84 * (n : ℝ) ^ 2)⁻¹ ≤ (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ∧
      (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ≤
        spectralGapRW (antiprismTentacle n s hs hsn) ∧
      spectralGapRW (antiprismTentacle n s hs hsn) ≤
        64 / (3 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ))) ∧
    (∀ (C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn)),
      C.HasEdgeSegmentTangency →
      9 / (2 * (7 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) - 8)) * (5 / 4 : ℝ) ^ (s / 2) <
        C.canPackingDistortion ^ 2) := by
  obtain ⟨h1, h2⟩ := antiprismTentacle_spectralGapRW_ge n s hs hsn
  exact ⟨⟨h1, h2, antiprismTentacle_spectralGapRW_le n s hs hsn⟩,
    fun C hseg ↦ antiprismTentacle_canPackingDistortion_gt n s hs hsn C hseg⟩

end RoughRicciPolytopes

end
