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

public import RoughRicciPolytopes.Families.Trigonometric4Polytope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Realization-Space Combinatorial Invariants (`thm:realization-invariants`)

This module formalizes §5.3 (`AlexandrovSpectralPolytopes-2026.tex`, L2434–2595):

1. **Euclidean Similarities on `ConvexPolytope d`** (`similarityFun`, `similarityPolytope`,
   `similarityPolytope_faceLatticeEquivalent`):
   Under $x \mapsto s\,U x + b$ ($s > 0$, $U \in O(d)$, $b \in \mathbb{R}^d$), intrinsic boundary
   distances, $R_{\partial P}$, $D_V(P)$, and $D_{\partial P}$ scale by $s$,
   $\varsigma_{\partial P}$ and $m_{\mathrm{bar}}$ are invariant, and routed conductances,
   $M_{\mathrm{deg}}$, and $\lambda_1(G(P), c, m)$ scale by $s^{-2}$, leaving
   $\gamma(K_{\mathrm{std}})$ and $M_{\mathrm{deg}} D_{\partial P}^2$ invariant
   (`realization_similarity_ratio_cancel`, `realization_similarity_spectral_cancel`).
2. **Admissible Spectral Pairs $\mathcal{A}(P')$ & Realization-Space Invariants**:
   Defines `AdmissibleSpectralPairs P'`, `roughRatioInf` ($\rho_{\mathrm{rough}}$), `stretchInf`
   ($\varsigma_\partial^*$), `gammaStdSup` ($\Gamma_{\mathrm{std}}^*$), `cSpecInf`
   ($\mathcal{C}_{\mathrm{spec}}^*$), and hyperoctahedral-symmetric hypercube invariants
   `SymmetricHypercubePairs`, `gammaStdSym` ($\Gamma_{\mathrm{std}}^{\mathrm{sym}}$), and
   `cSpecSym` ($\mathcal{C}_{\mathrm{spec}}^{\mathrm{sym}}$).
3. **Theorem `thm_realization_invariants` (`thm:realization-invariants`, Parts (1)–(4))**:
   - **Part (1)**: Euclidean similarity invariance (both pointwise on realizations and on the
     combinatorial invariants), $\Gamma_{\mathrm{std}}^*(\mathcal{L}) \in (0, 2]$, and for
     $\Delta(\mathcal{L}) \ge 2$: $\Gamma_{\mathrm{std}}^*(\mathcal{L}) \le 1$ and
     $\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}) \ge \pi^2 / ((d + 1)\,\Gamma_{\mathrm{std}}^*
     (\mathcal{L})) \ge \pi^2 / (d + 1)$.
   - **Part (2)**: Exact cross-polytope extremum $\Gamma_{\mathrm{std}}^*(\mathcal{L}(\beta_d)) = 1$
     and $\pi^2 / (d + 1) \le \mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(\beta_d)) \le 4 d (d - 1)$.
   - **Part (3)**: Exact simplex extremum $\Gamma_{\mathrm{std}}^*(\mathcal{L}(T_d)) = (d + 1)/d$
     and $d\pi^2 / (d + 1)^2 \le \mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(T_d)) \le 2(d - 1)^2
     \max\{1, (d + 1)^2 / (2 d (d - 1))\}$ (`v3_simplex_trace_cspec_lb`), together with general and
     symmetric hypercube bounds $\frac{2}{d} \le \Gamma_{\mathrm{std}}^*(\mathcal{L}(Q_d)) \le 1$,
     $\Gamma_{\mathrm{std}}^{\mathrm{sym}}(\mathcal{L}(Q_d)) = \frac{2}{d}$,
     $\frac{\pi^2}{d + 1} \le \mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(Q_d)) \le
     \frac{1}{3}d(d - 1)(d^2 - 1)(d + 2)$, and $\frac{d\pi^2}{2(d + 1)} \le
     \mathcal{C}_{\mathrm{spec}}^{\mathrm{sym}}(\mathcal{L}(Q_d)) \le
     \frac{1}{3}d(d - 1)(d^2 - 1)(d + 2)$.
   - **Part (4)**: $P_{\mathrm{trig}}(2q) \in \mathcal{R}(\mathcal{L}(C_4(2q)))$ yielding
     $\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(C_4(2q))) \le \frac{27}{2}\pi^2 C_1 q^2 < 204\pi^2
     q^2 = O(q^2)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 0. Pre-Verified `T0` Cancellation & Trace Helper Lemmas -/

-- tier: T0
theorem realization_similarity_ratio_cancel {s R D : ℝ}
    (hs : 0 < s) (hD : 0 < D) :
    (s * R) / (s * D) = R / D := by
  field_simp

-- tier: T0
theorem realization_similarity_spectral_cancel {s lam D : ℝ}
    (hs : 0 < s) :
    (s ^ (-(2 : ℤ)) * lam) * (s * D) ^ 2 = lam * D ^ 2 := by
  field_simp [hs.ne']

-- tier: T0
theorem v3_simplex_trace_cspec_lb {d γ M D : ℝ}
    (hd : 0 < d) (hγ_ub : d * γ ≤ d + 1) (hγ : 0 < γ) (hM : 0 < M) (hD : 0 < D)
    (hspec : Real.pi ^ 2 / ((d + 1) * D ^ 2) ≤ M * γ) :
    d * Real.pi ^ 2 / (d + 1) ^ 2 ≤ M * D ^ 2 := by
  have _ := hγ
  have hd1 : 0 < d + 1 := by linarith
  have h1 : Real.pi ^ 2 ≤ M * γ * ((d + 1) * D ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hspec
  have h2 : d * Real.pi ^ 2 ≤ M * D ^ 2 * (d + 1) * (d * γ) := by
    have hm := mul_le_mul_of_nonneg_left h1 hd.le
    linarith only [hm, show d * (M * γ * ((d + 1) * D ^ 2)) =
      M * D ^ 2 * (d + 1) * (d * γ) by ring]
  have h3 : M * D ^ 2 * (d + 1) * (d * γ) ≤ M * D ^ 2 * (d + 1) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hγ_ub (by positivity : 0 ≤ M * D ^ 2 * (d + 1))
    linarith only [hm, show M * D ^ 2 * (d + 1) * (d + 1) = M * D ^ 2 * (d + 1) ^ 2 by ring]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h2, h3]

/-! ### 1. Euclidean Similarities on `ConvexPolytope d` (`x ↦ s • U x + b`) -/

/-- Ambient Euclidean similarity $x \mapsto s\,U x + b$ on `Euc d`. -/
def similarityFun {d : ℕ} (s : ℝ) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) (x : Euc d) : Euc d :=
  s • U x + b

/-- Inverse Euclidean similarity $y \mapsto U^{-1}(s^{-1}(y - b))$ on `Euc d`. -/
def similarityInv {d : ℕ} (s : ℝ) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) (y : Euc d) : Euc d :=
  U.symm (s⁻¹ • (y - b))

theorem similarityInv_eq_similarityFun {d : ℕ} (s : ℝ) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) :
    similarityInv s U b = similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) := by
  ext y i
  dsimp [similarityInv, similarityFun]
  rw [smul_sub, map_sub]
  simp [sub_eq_add_neg]

theorem similarityInv_apply {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b x : Euc d) :
    similarityInv s U b (similarityFun s U b x) = x := by
  dsimp [similarityInv, similarityFun]
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, U.symm_apply_apply]

theorem similarityFun_inv {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b y : Euc d) :
    similarityFun s U b (similarityInv s U b y) = y := by
  dsimp [similarityInv, similarityFun]
  rw [U.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_add_cancel]

theorem similarityFun_injective {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d)
    (b : Euc d) : Function.Injective (similarityFun s U b) :=
  Function.LeftInverse.injective (similarityInv_apply hs U b)

theorem similarityFun_sub {d : ℕ} (s : ℝ) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b x y : Euc d) :
    similarityFun s U b x - similarityFun s U b y = s • U (x - y) := by
  dsimp [similarityFun]
  rw [map_sub, smul_sub]
  abel

theorem norm_similarityFun_sub {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d)
    (b x y : Euc d) :
    ‖similarityFun s U b x - similarityFun s U b y‖ = s * ‖x - y‖ := by
  rw [similarityFun_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs, U.norm_map]

theorem dist_similarityFun {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d)
    (b x y : Euc d) :
    dist (similarityFun s U b x) (similarityFun s U b y) = s * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, norm_similarityFun_sub hs U b]

-- tier: T0
theorem similarityFun_comb {d : ℕ} (s : ℝ) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d)
    {a c : ℝ} (hac : a + c = 1) (x y : Euc d) :
    similarityFun s U b (a • x + c • y) =
      a • similarityFun s U b x + c • similarityFun s U b y := by
  have hc_eq : c = 1 - a := by linarith only [hac]
  subst hc_eq
  dsimp [similarityFun]
  rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  module

/-- Homeomorphism of `Euc d` induced by a Euclidean similarity ($s > 0$). -/
def similarityHomeomorph {d : ℕ} {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) :
    Euc d ≃ₜ Euc d where
  toFun := similarityFun s U b
  invFun := similarityInv s U b
  left_inv := similarityInv_apply hs U b
  right_inv := similarityFun_inv hs U b
  continuous_toFun := by
    unfold similarityFun
    exact (U.continuous.const_smul s).add continuous_const
  continuous_invFun := by
    unfold similarityInv
    exact U.symm.continuous.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)

theorem similarityFun_mem_frontier_iff {d : ℕ} {s : ℝ} (hs : 0 < s)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) (S : Set (Euc d)) (x : Euc d) :
    similarityFun s U b x ∈ frontier (similarityFun s U b '' S) ↔ x ∈ frontier S := by
  let Φ := similarityHomeomorph hs U b
  have hΦ : (Φ : Euc d → Euc d) = similarityFun s U b := rfl
  rw [← hΦ, frontier, frontier, ← Φ.image_closure S, ← Φ.image_interior S,
    ← Set.image_sdiff Φ.injective]
  exact Φ.injective.mem_set_image

theorem similarityFun_image_convexHull {d : ℕ} {s : ℝ} (_hs : 0 < s)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) (S : Set (Euc d)) :
    similarityFun s U b '' convexHull ℝ S = convexHull ℝ (similarityFun s U b '' S) := by
  let L : Euc d →ᵃ[ℝ] Euc d :=
    { toFun := similarityFun s U b
      linear := s • U.toLinearMap
      map_vadd' := fun p v ↦ by
        dsimp [similarityFun]
        rw [map_add, smul_add]
        abel }
  have hL : (L : Euc d → Euc d) = similarityFun s U b := rfl
  rw [← hL]
  exact L.image_convexHull S

/-- Pushforward of a full-dimensional convex $d$-polytope `P` under $x \mapsto s\,U x + b$
($s > 0$). -/
def similarityPolytope {d : ℕ} (P : ConvexPolytope d) {s : ℝ} (hs : 0 < s)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) : ConvexPolytope d where
  carrier := similarityFun s U b '' P.carrier
  pts := P.pts.image (similarityFun s U b)
  carrier_eq_convexHull := by
    rw [P.carrier_eq_convexHull, similarityFun_image_convexHull hs U b, Finset.coe_image]
  interior_nonempty := by
    let Φ := similarityHomeomorph hs U b
    have hΦ : (Φ : Euc d → Euc d) = similarityFun s U b := rfl
    rw [← hΦ, ← Φ.image_interior P.carrier]
    exact P.interior_nonempty.image Φ

theorem similarityFun_isExposed_iff {d : ℕ} {s : ℝ} (hs : 0 < s)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) (C E : Set (Euc d)) :
    IsExposed ℝ C E ↔ IsExposed ℝ (similarityFun s U b '' C) (similarityFun s U b '' E) := by
  have himp : ∀ {s' : ℝ} (hs' : 0 < s') (U' : Euc d ≃ₗᵢ[ℝ] Euc d) (b' : Euc d)
      {C' E' : Set (Euc d)},
      IsExposed ℝ C' E' →
      IsExposed ℝ (similarityFun s' U' b' '' C') (similarityFun s' U' b' '' E') := by
    intro s' hs' U' b' C' E' hE' ⟨y₀, hy₀⟩
    obtain ⟨x₀, hx₀E, rfl⟩ := hy₀
    obtain ⟨ℓ, hℓ⟩ := hE' ⟨x₀, hx₀E⟩
    let A_inv : Euc d →L[ℝ] Euc d := s'⁻¹ • U'.symm.toLinearIsometry.toContinuousLinearMap
    let ℓ' : Euc d →L[ℝ] ℝ := ℓ.comp A_inv
    have hdiff : ∀ x z : Euc d,
        ℓ' (similarityFun s' U' b' z) - ℓ' (similarityFun s' U' b' x) = ℓ z - ℓ x := by
      intro x z
      dsimp only [ℓ']
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub ℓ,
        ← map_sub A_inv, similarityFun_sub]
      have hA : A_inv (s' • U' (z - x)) = z - x := by
        dsimp [A_inv]
        rw [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
          U'.symm.coe_toLinearIsometry, map_smul, U'.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hs'.ne', one_smul]
      rw [hA, map_sub]
    refine ⟨ℓ', ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxE, rfl⟩
      have hx_mem : x ∈ {x ∈ C' | ∀ z ∈ C', ℓ z ≤ ℓ x} := hℓ ▸ hxE
      refine ⟨⟨x, hx_mem.1, rfl⟩, ?_⟩
      rintro _ ⟨z, hzC, rfl⟩
      have hle := hx_mem.2 z hzC
      have hd := hdiff x z
      linarith only [hle, hd]
    · rintro ⟨⟨x, hxC, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hℓ]
      refine ⟨hxC, fun z hzC ↦ ?_⟩
      have hle := hmax (similarityFun s' U' b' z) ⟨z, hzC, rfl⟩
      have hd := hdiff x z
      linarith only [hle, hd]
  refine ⟨himp hs U b, fun h ↦ ?_⟩
  have hback := himp (inv_pos.mpr hs) U.symm (-U.symm (s⁻¹ • b)) h
  have hcomp_C :
      similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) '' (similarityFun s U b '' C) = C := by
    rw [← Set.image_comp, ← similarityInv_eq_similarityFun]
    have hid : similarityInv s U b ∘ similarityFun s U b = id :=
      funext (similarityInv_apply hs U b)
    rw [hid, Set.image_id]
  have hcomp_E :
      similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) '' (similarityFun s U b '' E) = E := by
    rw [← Set.image_comp, ← similarityInv_eq_similarityFun]
    have hid : similarityInv s U b ∘ similarityFun s U b = id :=
      funext (similarityInv_apply hs U b)
    rw [hid, Set.image_id]
  rwa [hcomp_C, hcomp_E] at hback

theorem similarityFun_mem_vertices_iff {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) (x : Euc d) :
    similarityFun s U b x ∈ Q.vertices ↔ x ∈ P.vertices := by
  have hinj := similarityFun_injective hs U b
  constructor
  · rintro ⟨hyQ, hext⟩
    rw [hcar] at hyQ
    refine ⟨hinj.mem_set_image.mp hyQ, fun u hu v hv hopen ↦ ?_⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, hsum, heq⟩ := hopen
    have hin : similarityFun s U b x ∈
        openSegment ℝ (similarityFun s U b u) (similarityFun s U b v) :=
      ⟨c₁, c₂, hc₁, hc₂, hsum,
        (similarityFun_comb s U b hsum u v).symm.trans (congrArg (similarityFun s U b) heq)⟩
    exact hinj (hext (hcar ▸ ⟨u, hu, rfl⟩) (hcar ▸ ⟨v, hv, rfl⟩) hin)
  · rintro ⟨hxP, hext⟩
    refine ⟨hcar ▸ ⟨x, hxP, rfl⟩, fun u' hu' v' hv' hopen ↦ ?_⟩
    rw [hcar] at hu' hv'
    obtain ⟨u, huP, rfl⟩ := hu'
    obtain ⟨v, hvP, rfl⟩ := hv'
    obtain ⟨c₁, c₂, hc₁, hc₂, hsum, heq⟩ := hopen
    have hin : x ∈ openSegment ℝ u v :=
      ⟨c₁, c₂, hc₁, hc₂, hsum, hinj ((similarityFun_comb s U b hsum u v).trans heq)⟩
    exact congrArg (similarityFun s U b) (hext huP hvP hin)

/-- Vertex bijection `P.Vertex ≃ Q.Vertex` induced by
`Q.carrier = similarityFun s U b '' P.carrier`. -/
def simVertexEquivOfCarrier {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    P.Vertex ≃ Q.Vertex where
  toFun v := ⟨similarityFun s U b v.1, (similarityFun_mem_vertices_iff hs hcar v.1).mpr v.2⟩
  invFun w := ⟨similarityInv s U b w.1, by
    have hw := w.2
    rw [← similarityFun_inv hs U b w.1] at hw
    exact (similarityFun_mem_vertices_iff hs hcar _).mp hw⟩
  left_inv v := Subtype.ext (similarityInv_apply hs U b v.1)
  right_inv w := Subtype.ext (similarityFun_inv hs U b w.1)

/-- Vertex bijection `P.Vertex ≃ (similarityPolytope P hs U b).Vertex`. -/
def simVertexEquiv {d : ℕ} (P : ConvexPolytope d) {s : ℝ} (hs : 0 < s)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) :
    P.Vertex ≃ (similarityPolytope P hs U b).Vertex :=
  simVertexEquivOfCarrier hs rfl

/-- Every Euclidean similarity preserves the face lattice (`IsFaceLatticeEquivalent`). -/
theorem similarityPolytope_faceLatticeEquivalent {d : ℕ} (P : ConvexPolytope d)
    {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) :
    IsFaceLatticeEquivalent P (similarityPolytope P hs U b) := by
  let Q := similarityPolytope P hs U b
  let e := simVertexEquiv P hs U b
  have hinj := similarityFun_injective hs U b
  refine ⟨e, fun S ↦ ?_⟩
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨similarityFun s U b '' E, (similarityFun_isExposed_iff hs U b P.carrier E).mp hE, ?_⟩
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvE, rfl⟩
      exact ⟨v.1, hvE, rfl⟩
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hval : similarityFun s U b (e.symm w).1 = w.1 :=
        congrArg Subtype.val (e.apply_symm_apply w)
      exact hinj.mem_set_image.mp (hval ▸ hw)
  · rintro ⟨E', hE', hmap⟩
    let E : Set (Euc d) := similarityInv s U b '' E'
    have himg_E : similarityFun s U b '' E = E' := by
      dsimp [E]
      rw [← Set.image_comp]
      have hid : similarityFun s U b ∘ similarityInv s U b = id :=
        funext (similarityFun_inv hs U b)
      rw [hid, Set.image_id]
    have hE : IsExposed ℝ P.carrier E := by
      rw [similarityFun_isExposed_iff hs U b P.carrier E, himg_E]
      exact hE'
    refine ⟨E, hE, ?_⟩
    ext v
    have hmv : (e v ∈ S.map e.toEmbedding) ↔ v ∈ S := by simp
    rw [← hmv, hmap]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change similarityFun s U b v.1 ∈ E' ↔ v.1 ∈ E
    rw [← himg_E]
    exact hinj.mem_set_image

/-- Graph isomorphism `P.oneSkeleton ≃g Q.oneSkeleton` induced by a Euclidean similarity. -/
def simOneSkeletonIsoOfCarrier {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    P.oneSkeleton ≃g Q.oneSkeleton where
  toEquiv := simVertexEquivOfCarrier hs hcar
  map_rel_iff' := by
    intro u v
    let e := simVertexEquivOfCarrier hs hcar
    change (e u ≠ e v ∧ IsExposed ℝ Q.carrier (segment ℝ (e u).1 (e v).1)) ↔
      (u ≠ v ∧ IsExposed ℝ P.carrier (segment ℝ u.1 v.1))
    rw [e.injective.ne_iff]
    have hseg : segment ℝ (e u).1 (e v).1 = similarityFun s U b '' segment ℝ u.1 v.1 := by
      change segment ℝ (similarityFun s U b u.1) (similarityFun s U b v.1) = _
      rw [← convexHull_pair, ← convexHull_pair, similarityFun_image_convexHull hs U b]
      simp
    rw [hseg, hcar, ← similarityFun_isExposed_iff hs U b P.carrier (segment ℝ u.1 v.1)]

/-! ### 2. Intrinsic Boundary Metric, Covering Radius, Diameter, & Stretch Under Similarities -/

/-- Boundary map `BoundaryPoint P → BoundaryPoint Q` induced by
`Q.carrier = similarityFun s U b '' P.carrier`. -/
def simBoundaryMap {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier)
    (x : BoundaryPoint P) : BoundaryPoint Q :=
  ⟨similarityFun s U b x.val,
    hcar ▸ (similarityFun_mem_frontier_iff hs U b P.carrier x.val).mpr x.mem_frontier⟩

theorem simBoundaryMap_dist_le {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier)
    (x y : BoundaryPoint P) :
    dist (simBoundaryMap hs hcar x) (simBoundaryMap hs hcar y) ≤ s * dist x y := by
  by_cases hd2 : 2 ≤ d
  · rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd2,
      BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd2]
    let ψ : ↥(frontier P.carrier) → ↥(frontier Q.carrier) := fun z ↦
      ⟨similarityFun s U b z.1,
        hcar ▸ (similarityFun_mem_frontier_iff hs U b P.carrier z.1).mpr z.2⟩
    have hψ_cont : Continuous ψ := by
      refine Continuous.subtype_mk ?_ _
      dsimp [similarityFun]
      exact ((U.continuous.comp continuous_subtype_val).const_smul s).add continuous_const
    set c : ℝ≥0∞ := ENNReal.ofReal s
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hed : TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
        (simBoundaryMap hs hcar y).toFrontier ≤
        c * TauCeti.intrinsicEDist x.toFrontier y.toFrontier := by
      have hinv_le : c⁻¹ * TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
          (simBoundaryMap hs hcar y).toFrontier ≤
          TauCeti.intrinsicEDist x.toFrontier y.toFrontier := by
        rw [TauCeti.intrinsicEDist_eq_iInf_isCurveJoining (x := x.toFrontier)]
        refine le_iInf₂ fun γ hγ ↦ ?_
        have hγ' : TauCeti.IsCurveJoining (ψ ∘ γ)
            (simBoundaryMap hs hcar x).toFrontier (simBoundaryMap hs hcar y).toFrontier :=
          ⟨hψ_cont.comp_continuousOn hγ.continuousOn,
            Subtype.ext (by
              change similarityFun s U b (γ 0).1 = similarityFun s U b x.val
              rw [hγ.source]; rfl),
            Subtype.ext (by
              change similarityFun s U b (γ 1).1 = similarityFun s U b y.val
              rw [hγ.target]; rfl)⟩
        have h1 : TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
            (simBoundaryMap hs hcar y).toFrontier ≤ eVariationOn (ψ ∘ γ) (Icc 0 1) := by
          rw [TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
          exact iInf₂_le (ψ ∘ γ) hγ'
        have hvar : eVariationOn (ψ ∘ γ) (Icc 0 1) ≤ c * eVariationOn γ (Icc 0 1) := by
          rw [eVariationOn, eVariationOn, ENNReal.mul_iSup]
          refine iSup_le fun p ↦ le_iSup_of_le p ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hstep : edist ((ψ ∘ γ) (p.2.1 (i + 1))) ((ψ ∘ γ) (p.2.1 i)) =
              c * edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) := by
            rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq]
            change ENNReal.ofReal
                (dist (similarityFun s U b (γ (p.2.1 (i + 1))).val)
                  (similarityFun s U b (γ (p.2.1 i)).val)) =
              c * ENNReal.ofReal (dist (γ (p.2.1 (i + 1))).val (γ (p.2.1 i)).val)
            rw [dist_similarityFun hs U b, ENNReal.ofReal_mul hs.le]
          exact hstep.le
        calc c⁻¹ * TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
              (simBoundaryMap hs hcar y).toFrontier
            ≤ c⁻¹ * (c * eVariationOn γ (Icc 0 1)) :=
              mul_le_mul_of_nonneg_left (h1.trans hvar) zero_le
          _ = eVariationOn γ (Icc 0 1) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
      calc TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
            (simBoundaryMap hs hcar y).toFrontier
          = c * (c⁻¹ * TauCeti.intrinsicEDist (simBoundaryMap hs hcar x).toFrontier
              (simBoundaryMap hs hcar y).toFrontier) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
        _ ≤ c * TauCeti.intrinsicEDist x.toFrontier y.toFrontier :=
            mul_le_mul_of_nonneg_left hinv_le zero_le
    have hfin : c * TauCeti.intrinsicEDist x.toFrontier y.toFrontier ≠ ⊤ :=
      ENNReal.mul_ne_top hctop (intrinsicEDist_frontier_ne_top P hd2 x.toFrontier y.toFrontier)
    exact (ENNReal.toReal_mono hfin hed).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le])
  · change (if 2 ≤ d then _ else dist (similarityFun s U b x.val) (similarityFun s U b y.val)) ≤
      s * (if 2 ≤ d then _ else dist x.val y.val)
    rw [ite_eq_right hd2, ite_eq_right hd2, dist_similarityFun hs U b]

theorem simBoundaryMap_dist_eq {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier)
    (x y : BoundaryPoint P) :
    dist (simBoundaryMap hs hcar x) (simBoundaryMap hs hcar y) = s * dist x y := by
  have hcar_inv : P.carrier =
      similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) '' Q.carrier := by
    rw [hcar, ← Set.image_comp, ← similarityInv_eq_similarityFun]
    have hid : similarityInv s U b ∘ similarityFun s U b = id :=
      funext (similarityInv_apply hs U b)
    rw [hid, Set.image_id]
  apply le_antisymm (simBoundaryMap_dist_le hs hcar x y)
  have hback := simBoundaryMap_dist_le (inv_pos.mpr hs) hcar_inv
    (simBoundaryMap hs hcar x) (simBoundaryMap hs hcar y)
  have hx_back : simBoundaryMap (inv_pos.mpr hs) hcar_inv (simBoundaryMap hs hcar x) = x := by
    apply BoundaryPoint.ext
    change similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) (similarityFun s U b x.val) = x.val
    rw [← similarityInv_eq_similarityFun]
    exact similarityInv_apply hs U b x.val
  have hy_back : simBoundaryMap (inv_pos.mpr hs) hcar_inv (simBoundaryMap hs hcar y) = y := by
    apply BoundaryPoint.ext
    change similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) (similarityFun s U b y.val) = y.val
    rw [← similarityInv_eq_similarityFun]
    exact similarityInv_apply hs U b y.val
  rw [hx_back, hy_back] at hback
  have hm := mul_le_mul_of_nonneg_left hback hs.le
  rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hm

/-- Bijection `BoundaryPoint P ≃ BoundaryPoint Q` scaling intrinsic distances by `s`. -/
def simBoundaryEquivOfCarrier {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    BoundaryPoint P ≃ BoundaryPoint Q :=
  have hcar_inv : P.carrier =
      similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) '' Q.carrier := by
    rw [hcar, ← Set.image_comp, ← similarityInv_eq_similarityFun]
    have hid : similarityInv s U b ∘ similarityFun s U b = id :=
      funext (similarityInv_apply hs U b)
    rw [hid, Set.image_id]
  { toFun := simBoundaryMap hs hcar
    invFun := simBoundaryMap (inv_pos.mpr hs) hcar_inv
    left_inv := fun x ↦ BoundaryPoint.ext (by
      change similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) (similarityFun s U b x.val) = x.val
      rw [← similarityInv_eq_similarityFun]; exact similarityInv_apply hs U b x.val)
    right_inv := fun y ↦ BoundaryPoint.ext (by
      change similarityFun s U b (similarityFun s⁻¹ U.symm (-U.symm (s⁻¹ • b)) y.val) = y.val
      rw [← similarityInv_eq_similarityFun]; exact similarityFun_inv hs U b y.val) }

@[simp]
theorem simBoundaryEquivOfCarrier_apply {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) (x : BoundaryPoint P) :
    simBoundaryEquivOfCarrier hs hcar x = simBoundaryMap hs hcar x := rfl

theorem simBoundaryMap_vertexBoundaryPoint {d : ℕ} {P Q : ConvexPolytope d} (hd1 : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) (v : P.Vertex) :
    simBoundaryMap hs hcar (vertexBoundaryPoint P hd1 v) =
      vertexBoundaryPoint Q hd1 (simVertexEquivOfCarrier hs hcar v) :=
  BoundaryPoint.ext rfl

theorem boundaryDiam_similarity_of_carrier {d : ℕ} {P Q : ConvexPolytope d} (hd1 : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    boundaryDiam Q = s * boundaryDiam P := by
  let eB := simBoundaryEquivOfCarrier hs hcar
  have hle_fwd : boundaryDiam Q ≤ s * boundaryDiam P := by
    unfold boundaryDiam
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hs.le Metric.diam_nonneg) fun x' _ y' _ ↦ ?_
    have hx' : x' = simBoundaryMap hs hcar (eB.symm x') := (eB.apply_symm_apply x').symm
    have hy' : y' = simBoundaryMap hs hcar (eB.symm y') := (eB.apply_symm_apply y').symm
    rw [hx', hy', simBoundaryMap_dist_eq hs hcar]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)) hs.le
  have hle_bwd : s * boundaryDiam P ≤ boundaryDiam Q := by
    obtain ⟨x₀⟩ := BoundaryPoint.nonempty P hd1
    have hdiv : boundaryDiam P ≤ boundaryDiam Q / s := by
      unfold boundaryDiam
      refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hs.le) fun x _ y _ ↦ ?_
      rw [le_div_iff₀ hs, mul_comm, ← simBoundaryMap_dist_eq hs hcar x y]
      exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)
    exact (le_div_iff₀' hs).mp hdiv
  exact le_antisymm hle_fwd hle_bwd

theorem vertexBoundaryDiam_similarity_of_carrier {d : ℕ} {P Q : ConvexPolytope d} (hd1 : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    vertexBoundaryDiam Q hd1 = s * vertexBoundaryDiam P hd1 := by
  let eV := simVertexEquivOfCarrier hs hcar
  have hbdd_P : Bornology.IsBounded (vertexBoundarySet P hd1) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hbdd_Q : Bornology.IsBounded (vertexBoundarySet Q hd1) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  apply le_antisymm
  · unfold vertexBoundaryDiam
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hs.le Metric.diam_nonneg) ?_
    rintro _ ⟨u', rfl⟩ _ ⟨v', rfl⟩
    have hu' : u' = eV (eV.symm u') := (eV.apply_symm_apply u').symm
    have hv' : v' = eV (eV.symm v') := (eV.apply_symm_apply v').symm
    rw [hu', hv', ← simBoundaryMap_vertexBoundaryPoint hd1 hs hcar,
      ← simBoundaryMap_vertexBoundaryPoint hd1 hs hcar, simBoundaryMap_dist_eq hs hcar]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd_P ⟨_, rfl⟩ ⟨_, rfl⟩) hs.le
  · have hdiv : vertexBoundaryDiam P hd1 ≤ vertexBoundaryDiam Q hd1 / s := by
      unfold vertexBoundaryDiam
      refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hs.le) ?_
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      rw [le_div_iff₀ hs, mul_comm, ← simBoundaryMap_dist_eq hs hcar,
        simBoundaryMap_vertexBoundaryPoint hd1 hs hcar,
        simBoundaryMap_vertexBoundaryPoint hd1 hs hcar]
      exact Metric.dist_le_diam_of_mem hbdd_Q ⟨_, rfl⟩ ⟨_, rfl⟩
    exact (le_div_iff₀' hs).mp hdiv

theorem boundaryVoronoiRadius_similarity_of_carrier {d : ℕ} {P Q : ConvexPolytope d} (hd1 : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) :
    boundaryVoronoiRadius Q hd1 = s * boundaryVoronoiRadius P hd1 := by
  let eV := simVertexEquivOfCarrier hs hcar
  let eB := simBoundaryEquivOfCarrier hs hcar
  have hnear : ∀ x : BoundaryPoint P,
      nearestVertexDist Q hd1 (simBoundaryMap hs hcar x) = s * nearestVertexDist P hd1 x := by
    intro x
    apply le_antisymm
    · rw [← div_le_iff₀' hs]
      unfold nearestVertexDist
      rw [Finset.le_inf'_iff]
      intro v _
      rw [div_le_iff₀' hs, ← simBoundaryMap_dist_eq hs hcar,
        simBoundaryMap_vertexBoundaryPoint hd1 hs hcar]
      exact Finset.inf'_le _ (Finset.mem_univ (eV v))
    · unfold nearestVertexDist
      rw [Finset.le_inf'_iff]
      intro v' _
      have hv' : v' = eV (eV.symm v') := (eV.apply_symm_apply v').symm
      rw [hv', ← simBoundaryMap_vertexBoundaryPoint hd1 hs hcar, simBoundaryMap_dist_eq hs hcar]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ (eV.symm v'))) hs.le
  apply le_antisymm
  · refine boundaryVoronoiRadius_le_of_forall Q hd1 fun y ↦ ?_
    let x := eB.symm y
    have hy : y = simBoundaryMap hs hcar x := (eB.apply_symm_apply y).symm
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : P.Vertex ↦ dist (vertexBoundaryPoint P hd1 u) x)
    refine ⟨eV v, ?_⟩
    rw [hy, ← simBoundaryMap_vertexBoundaryPoint hd1 hs hcar, simBoundaryMap_dist_eq hs hcar]
    have hle : dist (vertexBoundaryPoint P hd1 v) x ≤ boundaryVoronoiRadius P hd1 := by
      have : dist (vertexBoundaryPoint P hd1 v) x = nearestVertexDist P hd1 x := hv.symm
      rw [this]; exact nearestVertexDist_le_boundaryVoronoiRadius P hd1 x
    exact mul_le_mul_of_nonneg_left hle hs.le
  · rw [← le_div_iff₀' hs]
    refine boundaryVoronoiRadius_le_of_forall P hd1 fun x ↦ ?_
    obtain ⟨v', _, hv'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u' : Q.Vertex ↦ dist (vertexBoundaryPoint Q hd1 u') (simBoundaryMap hs hcar x))
    refine ⟨eV.symm v', ?_⟩
    rw [le_div_iff₀' hs, ← simBoundaryMap_dist_eq hs hcar,
      simBoundaryMap_vertexBoundaryPoint hd1 hs hcar, eV.apply_symm_apply]
    have : dist (vertexBoundaryPoint Q hd1 v') (simBoundaryMap hs hcar x) =
        nearestVertexDist Q hd1 (simBoundaryMap hs hcar x) := hv'.symm
    rw [this]; exact nearestVertexDist_le_boundaryVoronoiRadius Q hd1 _

theorem euclideanSkeletonPathDist_similarity_of_carrier {d : ℕ} {P Q : ConvexPolytope d}
    {s : ℝ} (hs : 0 < s) {U : Euc d ≃ₗᵢ[ℝ] Euc d} {b : Euc d}
    (hcar : Q.carrier = similarityFun s U b '' P.carrier) (u v : P.Vertex) :
    euclideanSkeletonPathDist Q
        (simVertexEquivOfCarrier hs hcar u) (simVertexEquivOfCarrier hs hcar v) =
      s * euclideanSkeletonPathDist P u v := by
  let φ := simOneSkeletonIsoOfCarrier hs hcar
  have hwalk_len : ∀ {x y : P.Vertex} (w : P.oneSkeleton.Walk x y),
      euclideanWalkLen Q (w.map φ.toHom) = s * euclideanWalkLen P w := by
    intro x y w
    induction w with
    | nil => simp [euclideanWalkLen]
    | @cons a c z _ p ih =>
      simp only [SimpleGraph.Walk.map_cons, euclideanWalkLen, ih]
      change ‖(φ a).1 - (φ c).1‖ + s * euclideanWalkLen P p =
        s * (‖a.1 - c.1‖ + euclideanWalkLen P p)
      have hnorm : ‖(φ a).1 - (φ c).1‖ = s * ‖a.1 - c.1‖ :=
        norm_similarityFun_sub hs U b a.1 c.1
      rw [hnorm]; ring
  have hwalk_inv : ∀ {x' y' : Q.Vertex} (w' : Q.oneSkeleton.Walk x' y'),
      euclideanWalkLen P (w'.map φ.symm.toHom) = s⁻¹ * euclideanWalkLen Q w' := by
    intro x' y' w'
    induction w' with
    | nil => simp [euclideanWalkLen]
    | @cons a' c' z' _ p' ih =>
      simp only [SimpleGraph.Walk.map_cons, euclideanWalkLen, ih]
      change ‖(φ.symm a').1 - (φ.symm c').1‖ + s⁻¹ * euclideanWalkLen Q p' =
        s⁻¹ * (‖a'.1 - c'.1‖ + euclideanWalkLen Q p')
      have ha : a'.1 = similarityFun s U b (φ.symm a').1 :=
        congrArg Subtype.val (φ.apply_symm_apply a').symm
      have hc : c'.1 = similarityFun s U b (φ.symm c').1 :=
        congrArg Subtype.val (φ.apply_symm_apply c').symm
      have hnorm : ‖a'.1 - c'.1‖ = s * ‖(φ.symm a').1 - (φ.symm c').1‖ := by
        rw [ha, hc]; exact norm_similarityFun_sub hs U b _ _
      have hinv_n : ‖(φ.symm a').1 - (φ.symm c').1‖ = s⁻¹ * ‖a'.1 - c'.1‖ := by
        rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      rw [hinv_n]; ring
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
    calc euclideanSkeletonPathDist Q (φ u) (φ v)
        ≤ euclideanWalkLen Q (w.map φ.toHom) := euclideanSkeletonPathDist_le_walk Q _
      _ = s * euclideanWalkLen P w := hwalk_len w
      _ = s * euclideanSkeletonPathDist P u v := by rw [hw]
  · obtain ⟨w', _, hw'⟩ := exists_isPath_euclideanWalkLen_eq Q (φ u) (φ v)
    have h1 : euclideanSkeletonPathDist P (φ.symm (φ u)) (φ.symm (φ v)) ≤
        s⁻¹ * euclideanSkeletonPathDist Q (φ u) (φ v) := by
      calc euclideanSkeletonPathDist P (φ.symm (φ u)) (φ.symm (φ v))
          ≤ euclideanWalkLen P (w'.map φ.symm.toHom) := euclideanSkeletonPathDist_le_walk P _
        _ = s⁻¹ * euclideanWalkLen Q w' := hwalk_inv w'
        _ = s⁻¹ * euclideanSkeletonPathDist Q (φ u) (φ v) := by rw [hw']
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at h1
    have hm := mul_le_mul_of_nonneg_left h1 hs.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hm

/-- Pointwise similarity invariance of the rough covering-diameter ratio $4 R_{\partial P} / D_V(P)$
and the boundary stretch factor $\varsigma_{\partial P}(P)$. -/
theorem similarityPolytope_roughRatio_and_stretch {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d) :
    let Q := similarityPolytope P hs U b
    4 * boundaryVoronoiRadius Q (by omega) / vertexBoundaryDiam Q (by omega) =
      4 * boundaryVoronoiRadius P (by omega) / vertexBoundaryDiam P (by omega) ∧
    boundaryStretchFactor Q = boundaryStretchFactor P := by
  intro Q
  have hd1 : 1 ≤ d := by omega
  have hD_pos : 0 < vertexBoundaryDiam P hd1 := vertexBoundaryDiam_pos P hd
  refine ⟨?_, ?_⟩
  · rw [boundaryVoronoiRadius_similarity_of_carrier hd1 hs (Q := Q) rfl,
      vertexBoundaryDiam_similarity_of_carrier hd1 hs (Q := Q) rfl,
      show 4 * (s * boundaryVoronoiRadius P hd1) = s * (4 * boundaryVoronoiRadius P hd1) by ring]
    exact realization_similarity_ratio_cancel hs hD_pos
  · let eV := simVertexEquiv P hs U b
    have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd
    have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₀, v₀, hne₀⟩ := exists_pair_ne P.Vertex
    let pairsP : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
    let pairsQ : Finset (Q.Vertex × Q.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
    have hneP : pairsP.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne₀⟩⟩
    have hneQ : pairsQ.Nonempty :=
      ⟨(eV u₀, eV v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective.ne hne₀⟩⟩
    rw [boundaryStretchFactor, boundaryStretchFactor,
      dite_eq_left hd, dite_eq_left hd, dite_eq_left hneQ, dite_eq_left hneP]
    have hratio : ∀ (u v : P.Vertex), u ≠ v →
        euclideanSkeletonPathDist Q (eV u) (eV v) /
          dist (vertexBoundaryPoint Q hd1 (eV u)) (vertexBoundaryPoint Q hd1 (eV v)) =
        euclideanSkeletonPathDist P u v /
          dist (vertexBoundaryPoint P hd1 u) (vertexBoundaryPoint P hd1 v) := by
      intro u v huv
      have hd_pos : 0 < dist (vertexBoundaryPoint P hd1 u) (vertexBoundaryPoint P hd1 v) :=
        dist_pos.mpr (fun h ↦ huv (vertexBoundaryPoint_injective P hd1 h))
      dsimp only [eV, simVertexEquiv]
      rw [euclideanSkeletonPathDist_similarity_of_carrier hs (Q := Q) rfl u v,
        ← simBoundaryMap_vertexBoundaryPoint hd1 hs (Q := Q) rfl u,
        ← simBoundaryMap_vertexBoundaryPoint hd1 hs (Q := Q) rfl v,
        simBoundaryMap_dist_eq hs (Q := Q) rfl]
      exact realization_similarity_ratio_cancel hs hd_pos
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨u', v'⟩ hp'
      have hne' : eV.symm u' ≠ eV.symm v' :=
        eV.symm.injective.ne (Finset.mem_filter.mp hp').2
      have hmP : (eV.symm u', eV.symm v') ∈ pairsP :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      have heq : euclideanSkeletonPathDist Q u' v' /
          dist (vertexBoundaryPoint Q hd1 u') (vertexBoundaryPoint Q hd1 v') =
          euclideanSkeletonPathDist P (eV.symm u') (eV.symm v') /
            dist (vertexBoundaryPoint P hd1 (eV.symm u'))
              (vertexBoundaryPoint P hd1 (eV.symm v')) := by
        conv_lhs => rw [← eV.apply_symm_apply u', ← eV.apply_symm_apply v']
        exact hratio _ _ hne'
      rw [heq]
      exact Finset.le_sup'
        (f := fun p : P.Vertex × P.Vertex ↦
          euclideanSkeletonPathDist P p.1 p.2 /
            dist (vertexBoundaryPoint P hd1 p.1) (vertexBoundaryPoint P hd1 p.2)) hmP
    · rw [Finset.sup'_le_iff]
      rintro ⟨u, v⟩ hp
      have hne_uv : u ≠ v := (Finset.mem_filter.mp hp).2
      have hmQ : (eV u, eV v) ∈ pairsQ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective.ne hne_uv⟩
      rw [← hratio u v hne_uv]
      exact Finset.le_sup'
        (f := fun p : Q.Vertex × Q.Vertex ↦
          euclideanSkeletonPathDist Q p.1 p.2 /
            dist (vertexBoundaryPoint Q hd1 p.1) (vertexBoundaryPoint Q hd1 p.2)) hmQ

/-! ### 3. Graph Isomorphism & Conductance-Scaling Laws for `graphSpectralGap` and `M_deg` -/

/-- Transporting `(c, m)` along any $1$-skeleton isomorphism `φ : P.oneSkeleton ≃g Q.oneSkeleton`
and scaling conductances by `κ > 0` scales `graphSpectralGap` and `maxConductanceDegOf` by `κ`,
leaving `spectralGapStdOf` invariant. -/
theorem graphIso_scale_spectral_quantities {d : ℕ} {P Q : ConvexPolytope d} (hd1 : 1 ≤ d)
    (φ : P.oneSkeleton ≃g Q.oneSkeleton) {κ : ℝ} (hκ : 0 < κ)
    {c : P.Vertex → P.Vertex → ℝ} {m : P.Vertex → ℝ}
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    (hm_pos : ∀ u, 0 < m u) (hm_sum : ∑ u, m u = 1) :
    let c' : Q.Vertex → Q.Vertex → ℝ := fun u' v' ↦ κ * c (φ.symm u') (φ.symm v')
    let m' : Q.Vertex → ℝ := fun u' ↦ m (φ.symm u')
    maxConductanceDegOf Q c' m' = κ * maxConductanceDegOf P c m ∧
    graphSpectralGap Q c' m' = κ * graphSpectralGap P c m ∧
    spectralGapStdOf Q c' m' = spectralGapStdOf P c m := by
  intro c' m'
  have hm'_pos : ∀ u', 0 < m' u' := fun u' ↦ hm_pos (φ.symm u')
  have hm'_sum : ∑ u', m' u' = 1 :=
    (φ.toEquiv.symm.sum_comp m).trans hm_sum
  have hnb_sum : ∀ u : P.Vertex,
      (∑ v' ∈ Q.oneSkeleton.neighborFinset (φ u), c' (φ u) v') =
        κ * ∑ v ∈ P.oneSkeleton.neighborFinset u, c u v := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v' _ ↦ φ.symm v')
      (fun v' hv' ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hv' ⊢
        have hadj := (φ.symm.map_rel_iff).mpr hv'
        rwa [φ.symm_apply_apply] at hadj)
      (fun _ _ _ _ h ↦ φ.symm.injective h)
      (fun v hv ↦ ⟨φ v, by
        rw [SimpleGraph.mem_neighborFinset] at hv ⊢
        exact (φ.map_rel_iff).mpr hv, φ.symm_apply_apply v⟩)
      (fun v' _ ↦ by dsimp [c']; rw [φ.symm_apply_apply])
  have hM_eq : maxConductanceDegOf Q c' m' = κ * maxConductanceDegOf P c m := by
    apply le_antisymm
    · unfold maxConductanceDegOf
      rw [Finset.sup'_le_iff]
      intro u' _
      have hu' : u' = φ (φ.symm u') := (φ.apply_symm_apply u').symm
      rw [hu', hnb_sum (φ.symm u')]
      dsimp only [m']
      rw [φ.symm_apply_apply, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup'
          (f := fun u : P.Vertex ↦ (∑ v ∈ P.oneSkeleton.neighborFinset u, c u v) / m u)
          (Finset.mem_univ _)) hκ.le
    · rw [← le_div_iff₀' hκ]
      unfold maxConductanceDegOf
      rw [Finset.sup'_le_iff]
      intro u _
      rw [le_div_iff₀' hκ, ← mul_div_assoc, ← hnb_sum u]
      have hm_eq : m u = m' (φ u) := by dsimp [m']; rw [φ.symm_apply_apply]
      rw [hm_eq]
      exact Finset.le_sup'
        (f := fun u' : Q.Vertex ↦ (∑ v' ∈ Q.oneSkeleton.neighborFinset u', c' u' v') / m' u')
        (Finset.mem_univ (φ u))
  have hvar_eq : ∀ g : Q.Vertex → ℝ, discreteVar Q m' g = discreteVar P m (g ∘ φ) := by
    intro g
    have hmean : discreteMean Q m' g = discreteMean P m (g ∘ φ) := by
      unfold discreteMean
      rw [← φ.toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [m']; rw [φ.symm_apply_apply]
    unfold discreteVar
    rw [hmean, ← φ.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [m']; rw [φ.symm_apply_apply]
  have hdir_eq : ∀ g : Q.Vertex → ℝ,
      graphDirichletForm Q c' g = κ * graphDirichletForm P c (g ∘ φ) := by
    intro g
    unfold graphDirichletForm
    rw [← φ.toEquiv.sum_comp]
    have hrow : ∀ u : P.Vertex,
        (∑ v' ∈ Q.oneSkeleton.neighborFinset (φ u),
          c' (φ u) v' * (g (φ u) - g v') ^ 2) =
        κ * ∑ v ∈ P.oneSkeleton.neighborFinset u, c u v * (g (φ u) - g (φ v)) ^ 2 := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v' _ ↦ φ.symm v')
        (fun v' hv' ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hv' ⊢
          have hadj := (φ.symm.map_rel_iff).mpr hv'
          rwa [φ.symm_apply_apply] at hadj)
        (fun _ _ _ _ h ↦ φ.symm.injective h)
        (fun v hv ↦ ⟨φ v, by
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          exact (φ.map_rel_iff).mpr hv, φ.symm_apply_apply v⟩)
        (fun v' _ ↦ by
          dsimp [c']
          rw [φ.symm_apply_apply, φ.apply_symm_apply, mul_assoc])
    have hsum : (∑ u : P.Vertex, ∑ v' ∈ Q.oneSkeleton.neighborFinset (φ.toEquiv u),
          c' (φ.toEquiv u) v' * (g (φ.toEquiv u) - g v') ^ 2) =
        κ * ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
          c u v * ((g ∘ φ) u - (g ∘ φ) v) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ hrow u
    rw [hsum]; ring
  have hbdd_P : BddBelow (graphRayleighSet P c m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hvp, rfl⟩
    refine div_nonneg ?_ hvp.le
    unfold graphDirichletForm
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    exact mul_nonneg (hc_pos u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)).le (sq_nonneg _)
  have hbdd_Q : BddBelow (graphRayleighSet Q c' m') := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, hvq, rfl⟩
    rw [hdir_eq g, hvar_eq g]
    refine div_nonneg (mul_nonneg hκ.le ?_) ((hvar_eq g).symm ▸ hvq.le)
    unfold graphDirichletForm
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    exact mul_nonneg (hc_pos u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)).le (sq_nonneg _)
  have hgap_eq : graphSpectralGap Q c' m' = κ * graphSpectralGap P c m := by
    apply le_antisymm
    · rw [← div_le_iff₀' hκ]
      refine le_csInf (graphRayleighSet_nonempty P hd1 c hm_pos hm_sum) ?_
      rintro _ ⟨f, hvp, rfl⟩
      let g : Q.Vertex → ℝ := f ∘ φ.symm
      have hg_comp : g ∘ φ = f := funext fun u ↦ by dsimp [g]; rw [φ.symm_apply_apply]
      have hvq : 0 < discreteVar Q m' g := by rwa [hvar_eq g, hg_comp]
      have hmemQ : graphDirichletForm Q c' g / discreteVar Q m' g ∈ graphRayleighSet Q c' m' :=
        ⟨g, hvq, rfl⟩
      have hle := csInf_le hbdd_Q hmemQ
      rw [hdir_eq g, hvar_eq g, hg_comp, mul_div_assoc] at hle
      exact (div_le_iff₀' hκ).mpr hle
    · refine le_csInf (graphRayleighSet_nonempty Q hd1 c' hm'_pos hm'_sum) ?_
      rintro _ ⟨g, hvq, rfl⟩
      have hvp : 0 < discreteVar P m (g ∘ φ) := (hvar_eq g) ▸ hvq
      have hmemP : graphDirichletForm P c (g ∘ φ) / discreteVar P m (g ∘ φ) ∈
          graphRayleighSet P c m := ⟨g ∘ φ, hvp, rfl⟩
      rw [hdir_eq g, hvar_eq g, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd_P hmemP) hκ.le
  refine ⟨hM_eq, hgap_eq, ?_⟩
  unfold spectralGapStdOf
  have hM_pos : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd1 hc_pos hm_pos
  rw [hgap_eq, hM_eq, mul_div_mul_left _ _ hκ.ne']

/-! ### 4. Universal Trace & Non-Complete Spectral Bounds on Reversible Weighted Graphs -/

/-- **Universal Vertex-Indicator Trace Bound (`L2498`, `L2513–2515`)**:
for every `P : ConvexPolytope d` (`3 ≤ d`) and every symmetric positive edge conductance `c` and
positive probability weight `m` on `P.Vertex`,
$$(|V(P)| - 1)\,\gamma(K_{\mathrm{std}}(P, c, m)) \le |V(P)|.$$ -/
theorem spectralGapStdOf_mul_card_sub_one_le {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} {m : P.Vertex → ℝ}
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    (hm_pos : ∀ u, 0 < m u) (hm_sum : ∑ u, m u = 1) :
    ((Fintype.card P.Vertex : ℝ) - 1) * spectralGapStdOf P c m ≤ (Fintype.card P.Vertex : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd2
  have hM_pos : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd1 hc_pos hm_pos
  have hbdd : BddBelow (graphRayleighSet P c m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hvf, rfl⟩
    refine div_nonneg ?_ hvf.le
    unfold graphDirichletForm
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    exact mul_nonneg (hc_pos u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)).le (sq_nonneg _)
  -- Test vertex indicator `g_u(x) := if x = u then 1 else 0` at each `u : P.Vertex`:
  have hvertex_rayleigh : ∀ u : P.Vertex,
      (1 - m u) * graphSpectralGap P c m ≤ maxConductanceDegOf P c m := by
    intro u
    have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, hv₁u⟩ := exists_ne u
    have h1mu_pos : 0 < 1 - m u := by
      have hv₁_er : v₁ ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hv₁u, Finset.mem_univ v₁⟩
      have hle : m u + m v₁ ≤ ∑ x : P.Vertex, m x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have h1 : m v₁ ≤ ∑ x ∈ Finset.univ.erase u, m x :=
          Finset.single_le_sum (fun x _ ↦ (hm_pos x).le) hv₁_er
        linarith only [h1]
      have hmv₁ := hm_pos v₁
      linarith only [hle, hm_sum, hmv₁]
    let g : P.Vertex → ℝ := fun x ↦ if x = u then 1 else 0
    have hmean_g : discreteMean P m g = m u := by
      unfold discreteMean
      dsimp only [g]
      simp [ite_mul]
    have hvar_g : discreteVar P m g = m u * (1 - m u) := by
      unfold discreteVar
      rw [hmean_g, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hu_term : (g u - m u) ^ 2 * m u = (1 - m u) ^ 2 * m u := by simp [g]
      have her_sum : ∑ x ∈ Finset.univ.erase u, (g x - m u) ^ 2 * m x =
          (m u) ^ 2 * (1 - m u) := by
        have hcongr : ∀ x ∈ Finset.univ.erase u, (g x - m u) ^ 2 * m x = (m u) ^ 2 * m x := by
          intro x hx
          have hne : x ≠ u := (Finset.mem_erase.mp hx).1
          simp only [g, hne, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
        have hsum_er : ∑ x ∈ Finset.univ.erase u, m x = 1 - m u := by
          have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ u)
          linarith only [this, hm_sum]
        rw [hsum_er]
      rw [hu_term, her_sum]; ring
    have hvar_pos : 0 < discreteVar P m g := by
      rw [hvar_g]; exact mul_pos (hm_pos u) h1mu_pos
    have hdir_g : graphDirichletForm P c g = ∑ y ∈ P.oneSkeleton.neighborFinset u, c u y := by
      unfold graphDirichletForm
      have hprod : ∀ x y : P.Vertex, P.oneSkeleton.Adj x y → g x * g y = 0 := by
        intro x y hadj
        dsimp only [g]
        by_cases hxu : x = u
        · subst hxu; simp [hadj.ne.symm]
        · simp [hxu]
      have hsq_split : ∀ x : P.Vertex, ∀ y ∈ P.oneSkeleton.neighborFinset x,
          c x y * (g x - g y) ^ 2 = c x y * (g x) ^ 2 + c x y * (g y) ^ 2 := by
        intro x y hy
        have hz := hprod x y ((P.oneSkeleton.mem_neighborFinset x y).mp hy)
        have : (g x - g y) ^ 2 = (g x) ^ 2 - 2 * (g x * g y) + (g y) ^ 2 := by ring
        rw [this, hz]; ring
      have h1 : (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g x - g y) ^ 2) =
          (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g x) ^ 2) +
            ∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g y) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦
          (Finset.sum_congr rfl (hsq_split x)).trans Finset.sum_add_distrib
      have hsym_sum : (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g y) ^ 2) =
          ∑ y : P.Vertex, ∑ x ∈ P.oneSkeleton.neighborFinset y, c y x * (g y) ^ 2 := by
        have hnf : ∀ z : P.Vertex,
            P.oneSkeleton.neighborFinset z = Finset.univ.filter (P.oneSkeleton.Adj z) := fun z ↦ by
          ext w; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [hnf, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : P.oneSkeleton.Adj x y
        · rw [ite_eq_left h, ite_eq_left h.symm, hc_symm x y]
        · have hn : ¬ P.oneSkeleton.Adj y x := fun h' ↦ h h'.symm
          rw [ite_eq_right h, ite_eq_right hn]
      have heval_sum : (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g x) ^ 2) =
          ∑ y ∈ P.oneSkeleton.neighborFinset u, c u y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hu : ∑ y ∈ P.oneSkeleton.neighborFinset u, c u y * (g u) ^ 2 =
            ∑ y ∈ P.oneSkeleton.neighborFinset u, c u y := by simp [g]
        have her : ∑ x ∈ Finset.univ.erase u,
            ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (g x) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : x ≠ u := (Finset.mem_erase.mp hx).1
          simp [g, hne]
        rw [hu, her, add_zero]
      rw [h1, hsym_sum, heval_sum]
      linarith only
    have hdeg_le := sum_neighborFinset_le_maxConductanceDegOf P (c := c) hm_pos u
    have hmem : graphDirichletForm P c g / discreteVar P m g ∈ graphRayleighSet P c m :=
      ⟨g, hvar_pos, rfl⟩
    have hgap_le : graphSpectralGap P c m ≤ graphDirichletForm P c g / discreteVar P m g :=
      csInf_le hbdd hmem
    have hmul := (le_div_iff₀ hvar_pos).mp hgap_le
    rw [hdir_g, hvar_g] at hmul
    have hmu_pos := hm_pos u
    have htarget : m u * ((1 - m u) * graphSpectralGap P c m) ≤
        m u * maxConductanceDegOf P c m := by
      linarith only [hmul, hdeg_le,
        show graphSpectralGap P c m * (m u * (1 - m u)) =
          m u * ((1 - m u) * graphSpectralGap P c m) by ring,
        show maxConductanceDegOf P c m * m u = m u * maxConductanceDegOf P c m by ring]
    exact le_of_mul_le_mul_left htarget hmu_pos
  have hsum_u := Finset.sum_le_sum (s := (Finset.univ : Finset P.Vertex))
    (fun u _ ↦ hvertex_rayleigh u)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hm_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_u
  unfold spectralGapStdOf
  rw [← mul_div_assoc, div_le_iff₀ hM_pos]
  exact hsum_u

/-- Universal upper bound $\gamma(K_{\mathrm{std}}(P, c, m)) \le 2$ for all `3 ≤ d`. -/
theorem spectralGapStdOf_le_two {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} {m : P.Vertex → ℝ}
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    (hm_pos : ∀ u, 0 < m u) (hm_sum : ∑ u, m u = 1) :
    spectralGapStdOf P c m ≤ 2 := by
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three (by omega)
  have hN : (3 : ℝ) ≤ (Fintype.card P.Vertex : ℝ) := Nat.cast_le.mpr hcard
  have htr := spectralGapStdOf_mul_card_sub_one_le P hd hc_symm hc_pos hm_pos hm_sum
  have hpos_sub : 0 < (Fintype.card P.Vertex : ℝ) - 1 := by linarith only [hN]
  have h1 : spectralGapStdOf P c m ≤
      (Fintype.card P.Vertex : ℝ) / ((Fintype.card P.Vertex : ℝ) - 1) :=
    (le_div_iff₀' hpos_sub).mpr htr
  have h2 : (Fintype.card P.Vertex : ℝ) / ((Fintype.card P.Vertex : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hpos_sub]
    linarith only [hN]
  exact h1.trans h2

/-- When `2 ≤ P.combDiam`, there exist distinct non-adjacent vertices `u ≠ v` of `P.oneSkeleton`. -/
theorem exists_nonadj_of_two_le_combDiam {d : ℕ} (P : ConvexPolytope d)
    (hdiam : 2 ≤ P.combDiam) :
    ∃ u v : P.Vertex, u ≠ v ∧ ¬ P.oneSkeleton.Adj u v := by
  by_contra hall
  push Not at hall
  have hed_le : P.oneSkeleton.ediam ≤ 1 := by
    rw [SimpleGraph.ediam_def]
    refine iSup_le fun p ↦ ?_
    by_cases heq : p.1 = p.2
    · rw [heq, SimpleGraph.edist_self]; exact zero_le
    · have hadj := hall p.1 p.2 heq
      exact (SimpleGraph.Walk.edist_le (SimpleGraph.Walk.cons hadj .nil)).trans_eq (by simp)
  have hcomb_le : P.combDiam ≤ 1 := by
    unfold ConvexPolytope.combDiam SimpleGraph.diam
    have h := ENat.toNat_le_toNat hed_le (by decide : (1 : ℕ∞) ≠ ⊤)
    simpa using h
  omega

/-- **Universal Non-Complete Markov Bound (`L2499–2509`)**:
whenever `2 ≤ P.combDiam`, every symmetric edge-positive conductance `c` and positive probability
weight `m` on `P.Vertex` satisfies $\gamma(K_{\mathrm{std}}(P, c, m)) \le 1$. -/
theorem spectralGapStdOf_le_one_of_two_le_combDiam {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (hdiam : 2 ≤ P.combDiam)
    {c : P.Vertex → P.Vertex → ℝ} {m : P.Vertex → ℝ}
    (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    (hm_pos : ∀ u, 0 < m u) (hm_sum : ∑ u, m u = 1) :
    spectralGapStdOf P c m ≤ 1 := by
  have _ := hm_sum
  have hd1 : 1 ≤ d := by omega
  have hM_pos : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd1 hc_pos hm_pos
  obtain ⟨u, v, huv_ne, hnot_adj⟩ := exists_nonadj_of_two_le_combDiam P hdiam
  let f : P.Vertex → ℝ := fun w ↦
    if w = u then (m u)⁻¹ else if w = v then -(m v)⁻¹ else 0
  have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩
  have hmu_ne : m u ≠ 0 := (hm_pos u).ne'
  have hmv_ne : m v ≠ 0 := (hm_pos v).ne'
  have hmean0 : discreteMean P m f = 0 := by
    unfold discreteMean
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_er]
    have hu_t : f u * m u = 1 := by dsimp [f]; simp [inv_mul_cancel₀ hmu_ne]
    have hv_t : f v * m v = -1 := by
      dsimp [f]; rw [ite_eq_right huv_ne.symm, ite_eq_left rfl, neg_mul, inv_mul_cancel₀ hmv_ne]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, f w * m w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
      have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [f, h1, h2]
    rw [hu_t, hv_t, hrest]; ring
  have hvar_eq : discreteVar P m f = ∑ x : P.Vertex, (f x) ^ 2 * m x :=
    discreteVar_eq_sum_sq_of_mean_zero P hmean0
  have hvar_pos : 0 < discreteVar P m f := by
    rw [hvar_eq]
    have hfu : f u = (m u)⁻¹ := by simp [f]
    have ht_pos : 0 < (f u) ^ 2 * m u := by
      rw [hfu]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr (hm_pos u))) (hm_pos u)
    exact lt_of_lt_of_le ht_pos
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (sq_nonneg _) (hm_pos x).le) (Finset.mem_univ u))
  -- For any adjacent `x ~ y`, `{x, y} ≠ {u, v}`, so `f x * f y = 0`:
  have hprod_zero : ∀ x : P.Vertex, ∀ y ∈ P.oneSkeleton.neighborFinset x, f x * f y = 0 := by
    intro x y hy
    have hadj : P.oneSkeleton.Adj x y := (P.oneSkeleton.mem_neighborFinset x y).mp hy
    dsimp only [f]
    by_cases hxu : x = u
    · have hyu : y ≠ u := fun h ↦ hadj.ne (hxu.trans h.symm)
      have hyv : y ≠ v := fun h ↦ hnot_adj (h ▸ (hxu ▸ hadj))
      rw [ite_eq_left hxu, ite_eq_right hyu, ite_eq_right hyv, mul_zero]
    · by_cases hxv : x = v
      · have hyu : y ≠ u := fun h ↦ hnot_adj ((h ▸ (hxv ▸ hadj)).symm)
        have hyv : y ≠ v := fun h ↦ hadj.ne (hxv.trans h.symm)
        rw [ite_eq_right hxu, ite_eq_left hxv, ite_eq_right hyu, ite_eq_right hyv, mul_zero]
      · rw [ite_eq_right hxu, ite_eq_right hxv, zero_mul]
  have hdir_le : graphDirichletForm P c f ≤ maxConductanceDegOf P c m * discreteVar P m f := by
    unfold graphDirichletForm
    have hsq_split : ∀ x : P.Vertex, ∀ y ∈ P.oneSkeleton.neighborFinset x,
        c x y * (f x - f y) ^ 2 = c x y * (f x) ^ 2 + c x y * (f y) ^ 2 := by
      intro x y hy
      have hz := hprod_zero x y hy
      have : (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := by ring
      rw [this, hz]; ring
    have h1 : (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f x - f y) ^ 2) =
        (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f x) ^ 2) +
          ∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦
        (Finset.sum_congr rfl (hsq_split x)).trans Finset.sum_add_distrib
    have hsym_sum : (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f y) ^ 2) =
        ∑ y : P.Vertex, ∑ x ∈ P.oneSkeleton.neighborFinset y, c y x * (f y) ^ 2 := by
      have hnf : ∀ z : P.Vertex,
          P.oneSkeleton.neighborFinset z = Finset.univ.filter (P.oneSkeleton.Adj z) := fun z ↦ by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hnf, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : P.oneSkeleton.Adj x y
      · rw [ite_eq_left h, ite_eq_left h.symm, hc_symm x y]
      · have hn : ¬ P.oneSkeleton.Adj y x := fun h' ↦ h h'.symm
        rw [ite_eq_right h, ite_eq_right hn]
    have hdir_eq : (1 / 2 : ℝ) *
          (∑ x : P.Vertex, ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f x - f y) ^ 2) =
        ∑ x : P.Vertex, (f x) ^ 2 * (∑ y ∈ P.oneSkeleton.neighborFinset x, c x y) := by
      rw [h1, hsym_sum]
      have hfactor : ∀ x : P.Vertex,
          (∑ y ∈ P.oneSkeleton.neighborFinset x, c x y * (f x) ^ 2) =
            (f x) ^ 2 * ∑ y ∈ P.oneSkeleton.neighborFinset x, c x y := fun x ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      simp_rw [hfactor]
      linarith only
    rw [hdir_eq, hvar_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hdeg := sum_neighborFinset_le_maxConductanceDegOf P (c := c) hm_pos x
    have hm := mul_le_mul_of_nonneg_left hdeg (sq_nonneg (f x))
    linarith only [hm,
      show (f x) ^ 2 * (maxConductanceDegOf P c m * m x) =
        maxConductanceDegOf P c m * ((f x) ^ 2 * m x) by ring]
  have hbdd : BddBelow (graphRayleighSet P c m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, hvg, rfl⟩
    refine div_nonneg ?_ hvg.le
    unfold graphDirichletForm
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b hb ↦ ?_)
    exact mul_nonneg (hc_pos a b ((P.oneSkeleton.mem_neighborFinset a b).mp hb)).le (sq_nonneg _)
  have hgap_le : graphSpectralGap P c m ≤ maxConductanceDegOf P c m := by
    have hmem : graphDirichletForm P c f / discreteVar P m f ∈ graphRayleighSet P c m :=
      ⟨f, hvar_pos, rfl⟩
    exact (csInf_le hbdd hmem).trans ((div_le_iff₀ hvar_pos).mpr hdir_le)
  unfold spectralGapStdOf
  exact (div_le_one hM_pos).mpr hgap_le

/-! ### 5. Admissible Spectral Pairs $\mathcal{A}(P')$ and Combinatorial Invariants -/

/-- Generator pairs of $\mathcal{A}(P')$: `(c, m)` arising from a pulling triangulation `T₀` on a
Euclidean-similar copy `P₀` of `P'` (`P'.carrier = similarityFun s U b '' P₀.carrier`), where
conductances scale by `s ^ (-(2 : ℤ))` and barycentric weights are unchanged (`L2440–2441`,
`L2497`). -/
def IsRoutedGeneratorPair {d : ℕ} (P' : ConvexPolytope d)
    (c : P'.Vertex → P'.Vertex → ℝ) (m : P'.Vertex → ℝ) : Prop :=
  ∃ (P₀ : ConvexPolytope d) (s : ℝ) (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d)
    (hcar : P'.carrier = similarityFun s U b '' P₀.carrier) (T₀ : PullingTriangulation P₀),
    let e := simVertexEquivOfCarrier hs hcar
    (∀ u v : P'.Vertex, c u v = s ^ (-(2 : ℤ)) * routedConductance P₀ T₀ (e.symm u) (e.symm v)) ∧
    (∀ v : P'.Vertex, m v = T₀.baryWeight (e.symm v))

/-- **Admissible Spectral Pairs $\mathcal{A}(P')$ (`L2440–2441`)**:
pairs `(c, m)` in the convex hull of `IsRoutedGeneratorPair P'` satisfying the Theorem A spectral
lower bound $\lambda_1(G(P'), c, m) \ge \pi^2 / ((d + 1)\,D_{\partial P'}^2)$. -/
def AdmissibleSpectralPairs {d : ℕ} (P' : ConvexPolytope d) :
    Set ((P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)) :=
  {p | (∃ (k : ℕ) (_ : 0 < k) (w : Fin k → ℝ)
          (c_gen : Fin k → P'.Vertex → P'.Vertex → ℝ) (m_gen : Fin k → P'.Vertex → ℝ),
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, IsRoutedGeneratorPair P' (c_gen i) (m_gen i)) ∧
          (∀ u v, p.1 u v = ∑ i, w i * c_gen i u v) ∧
          (∀ v, p.2 v = ∑ i, w i * m_gen i v)) ∧
       Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P') ^ 2) ≤ graphSpectralGap P' p.1 p.2}

theorem routedGeneratorPair_of_pullingTriangulation {d : ℕ} (P' : ConvexPolytope d)
    (T : PullingTriangulation P') :
    IsRoutedGeneratorPair P' (routedConductance P' T) T.baryWeight := by
  have hid_car :
      P'.carrier = similarityFun 1 (LinearIsometryEquiv.refl ℝ (Euc d)) 0 '' P'.carrier := by
    have hid : similarityFun 1 (LinearIsometryEquiv.refl ℝ (Euc d)) 0 = id := by
      ext x i; simp [similarityFun]
    rw [hid, Set.image_id]
  refine ⟨P', 1, one_pos, LinearIsometryEquiv.refl ℝ (Euc d), 0, hid_car, T, ?_, ?_⟩
  · intro u v
    have he_u : (simVertexEquivOfCarrier one_pos hid_car).symm u = u :=
      Subtype.ext (by simp [simVertexEquivOfCarrier, similarityInv]; rfl)
    have he_v : (simVertexEquivOfCarrier one_pos hid_car).symm v = v :=
      Subtype.ext (by simp [simVertexEquivOfCarrier, similarityInv]; rfl)
    rw [he_u, he_v, one_zpow, one_mul]
  · intro v
    have he_v : (simVertexEquivOfCarrier one_pos hid_car).symm v = v :=
      Subtype.ext (by simp [simVertexEquivOfCarrier, similarityInv]; rfl)
    rw [he_v]

/-- Every single pulling triangulation `(routedConductance P' T, T.baryWeight)` belongs to
`AdmissibleSpectralPairs P'` (`L2441`). -/
theorem pullingTriangulation_mem_admissibleSpectralPairs {d : ℕ} (P' : ConvexPolytope d)
    (T : PullingTriangulation P') :
    (routedConductance P' T, T.baryWeight) ∈ AdmissibleSpectralPairs P' := by
  refine ⟨⟨1, Nat.zero_lt_one, fun _ ↦ 1, fun _ ↦ routedConductance P' T, fun _ ↦ T.baryWeight,
    fun _ ↦ one_pos, by simp, fun _ ↦ routedGeneratorPair_of_pullingTriangulation P' T,
    fun u v ↦ by simp, fun v ↦ by simp⟩,
    graphSpectralGap_routed_ge_pi_sq P' T⟩

/-- Every ambient symmetry pushforward `(pushedConductance P' T g, pushedBaryWeight P' T g)` is a
`RoutedGeneratorPair` (`s = 1`, `U = g.iso.linearIsometryEquiv`, `b = g.iso 0`). -/
theorem pushedPair_isRoutedGeneratorPair {d : ℕ} (P' : ConvexPolytope d)
    (T : PullingTriangulation P') (g : PolytopeSymmetry P') :
    IsRoutedGeneratorPair P' (pushedConductance P' T g) (pushedBaryWeight P' T g) := by
  let U_g : Euc d ≃ₗᵢ[ℝ] Euc d := g.iso.linearIsometryEquiv
  have hg_eq : (g.iso : Euc d → Euc d) = similarityFun 1 U_g (g.iso 0) := by
    funext x
    have hlin := g.iso.toAffineEquiv.toAffineMap.linear_apply_vsub x 0
    change U_g (x - 0) = g.iso x - g.iso 0 at hlin
    rw [sub_zero] at hlin
    simp [similarityFun, hlin]
  have hcar : P'.carrier = similarityFun 1 U_g (g.iso 0) '' P'.carrier := by
    rw [← hg_eq]; exact g.map_carrier.symm
  refine ⟨P', 1, one_pos, U_g, g.iso 0, hcar, T, ?_, ?_⟩
  · intro u v
    have he_eq : ∀ w : P'.Vertex,
        (simVertexEquivOfCarrier one_pos hcar).symm w = g.toPerm.symm w := by
      intro w
      apply (simVertexEquivOfCarrier one_pos hcar).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change w.1 = similarityFun 1 U_g (g.iso 0) (g.toPerm.symm w).1
      rw [← hg_eq]
      exact (congrArg Subtype.val (g.toPerm.apply_symm_apply w)).symm
    rw [he_eq u, he_eq v, one_zpow, one_mul]
    rfl
  · intro v
    have he_v : (simVertexEquivOfCarrier one_pos hcar).symm v = g.toPerm.symm v := by
      apply (simVertexEquivOfCarrier one_pos hcar).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change v.1 = similarityFun 1 U_g (g.iso 0) (g.toPerm.symm v).1
      rw [← hg_eq]
      exact (congrArg Subtype.val (g.toPerm.apply_symm_apply v)).symm
    rw [he_v]; rfl

/-- Whenever an $\operatorname{Aut}(P')$-orbit-averaged pair `(orbitAvgConductance P' T,
orbitAvgBaryWeight P' T)` satisfies the Poincaré threshold $\lambda_1 \ge \pi^2 / ((d + 1) D^2)$
(in particular whenever `orbitSymmetryRatio P' T = 1` or on `kuhnPullingTriangulation`), it belongs
to `AdmissibleSpectralPairs P'` (`L2441`). -/
theorem orbitAvgPair_mem_admissibleSpectralPairs {d : ℕ} (P' : ConvexPolytope d)
    (T : PullingTriangulation P')
    (hspec : Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P') ^ 2) ≤
      graphSpectralGap P' (orbitAvgConductance P' T) (orbitAvgBaryWeight P' T)) :
    (orbitAvgConductance P' T, orbitAvgBaryWeight P' T) ∈ AdmissibleSpectralPairs P' := by
  let k := Fintype.card (PolytopeSymmetry P')
  have hk : 0 < k := Fintype.card_pos
  let eG : Fin k ≃ PolytopeSymmetry P' := (Fintype.equivFin (PolytopeSymmetry P')).symm
  refine ⟨⟨k, hk, fun _ ↦ (k : ℝ)⁻¹,
    fun i ↦ pushedConductance P' T (eG i),
    fun i ↦ pushedBaryWeight P' T (eG i),
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hk),
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
         mul_inv_cancel₀ (Nat.cast_pos.mpr hk).ne'],
    fun i ↦ pushedPair_isRoutedGeneratorPair P' T (eG i),
    fun u v ↦ by
      dsimp only
      unfold orbitAvgConductance
      rw [Finset.mul_sum, ← eG.sum_comp (fun g ↦ (k : ℝ)⁻¹ * pushedConductance P' T g u v)],
    fun v ↦ by
      dsimp only
      unfold orbitAvgBaryWeight
      rw [Finset.mul_sum, ← eG.sum_comp (fun g ↦ (k : ℝ)⁻¹ * pushedBaryWeight P' T g v)]⟩,
    hspec⟩

/-- Every `(c, m) ∈ AdmissibleSpectralPairs P'` is symmetric, strictly edge-positive, zero off
$1$-skeleton edges, and has strictly positive vertex weights summing to `1`. -/
theorem admissibleSpectralPairs_properties {d : ℕ} {P' : ConvexPolytope d}
    {p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)}
    (hp : p ∈ AdmissibleSpectralPairs P') :
    3 ≤ d ∧
    (∀ u v, p.1 u v = p.1 v u) ∧
    (∀ u v, ¬ P'.oneSkeleton.Adj u v → p.1 u v = 0) ∧
    (∀ u v, P'.oneSkeleton.Adj u v → 0 < p.1 u v) ∧
    (∀ v, 0 < p.2 v) ∧
    (∑ v, p.2 v = 1) ∧
    Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P') ^ 2) ≤ graphSpectralGap P' p.1 p.2 := by
  obtain ⟨⟨k, hk, w, c_gen, m_gen, hw_pos, hw_sum, hgen, hc_sum, hm_sum_w⟩, hspec⟩ := hp
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨P₀_0, _, _, _, _, _, T₀_0, _, _⟩ := hgen i₀
  have hd3 : 3 ≤ d := T₀_0.three_le_dim
  have hgen_props : ∀ i : Fin k,
      (∀ u v, c_gen i u v = c_gen i v u) ∧
      (∀ u v, ¬ P'.oneSkeleton.Adj u v → c_gen i u v = 0) ∧
      (∀ u v, P'.oneSkeleton.Adj u v → 0 < c_gen i u v) ∧
      (∀ v, 0 < m_gen i v) ∧
      (∑ v, m_gen i v = 1) := by
    intro i
    obtain ⟨P₀, s, hs, U, b, hcar, T₀, hc_i, hm_i⟩ := hgen i
    let φ := simOneSkeletonIsoOfCarrier hs hcar
    let e := simVertexEquivOfCarrier hs hcar
    have hs2_pos : 0 < s ^ (-(2 : ℤ)) := zpow_pos hs _
    refine ⟨fun u v ↦ by rw [hc_i u v, hc_i v u, routedConductance_symm],
      fun u v hnot ↦ by
        have hnot₀ : ¬ P₀.oneSkeleton.Adj (e.symm u) (e.symm v) :=
          fun h ↦ hnot ((φ.symm.map_rel_iff).mp h)
        rw [hc_i u v, routedConductance_of_not_adj P₀ T₀ hnot₀, mul_zero],
      fun u v hadj ↦ by
        have hadj₀ : P₀.oneSkeleton.Adj (e.symm u) (e.symm v) :=
          (φ.symm.map_rel_iff).mpr hadj
        rw [hc_i u v]
        exact mul_pos hs2_pos (routedConductance_pos P₀ T₀ hadj₀),
      fun v ↦ by rw [hm_i v]; exact T₀.baryWeight_pos _,
      by
        simp_rw [hm_i]
        exact (φ.toEquiv.symm.sum_comp T₀.baryWeight).trans T₀.sum_baryWeight_eq_one⟩
  refine ⟨hd3,
    fun u v ↦ by
      rw [hc_sum u v, hc_sum v u]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hgen_props i).1 u v],
    fun u v hnot ↦ by
      rw [hc_sum u v]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [(hgen_props i).2.1 u v hnot, mul_zero],
    fun u v hadj ↦ by
      rw [hc_sum u v]
      exact lt_of_lt_of_le (mul_pos (hw_pos i₀) ((hgen_props i₀).2.2.1 u v hadj))
        (Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hw_pos i).le ((hgen_props i).2.2.1 u v hadj).le)
          (Finset.mem_univ i₀)),
    fun v ↦ by
      rw [hm_sum_w v]
      exact lt_of_lt_of_le (mul_pos (hw_pos i₀) ((hgen_props i₀).2.2.2.1 v))
        (Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hw_pos i).le ((hgen_props i).2.2.2.1 v).le)
          (Finset.mem_univ i₀)),
    by
      simp_rw [hm_sum_w]
      rw [Finset.sum_comm]
      have hi_one : ∀ i : Fin k, ∑ v : P'.Vertex, w i * m_gen i v = w i := fun i ↦ by
        rw [← Finset.mul_sum, (hgen_props i).2.2.2.2, mul_one]
      simp_rw [hi_one]
      exact hw_sum,
    hspec⟩

/-- Pushing `(c, m) ∈ AdmissibleSpectralPairs P` forward along any Euclidean similarity
`Q := similarityPolytope P hs U b` produces an admissible pair in `AdmissibleSpectralPairs Q` with
identical `spectralGapStdOf` and identical conditioning-diameter product `M_deg * D_∂^2`. -/
theorem similarityPolytope_push_admissiblePair {d : ℕ} (P : ConvexPolytope d)
    {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d)
    {p : (P.Vertex → P.Vertex → ℝ) × (P.Vertex → ℝ)} (hp : p ∈ AdmissibleSpectralPairs P) :
    let Q := similarityPolytope P hs U b
    let e := simVertexEquiv P hs U b
    let c' : Q.Vertex → Q.Vertex → ℝ := fun u' v' ↦ s ^ (-(2 : ℤ)) * p.1 (e.symm u') (e.symm v')
    let m' : Q.Vertex → ℝ := fun v' ↦ p.2 (e.symm v')
    (c', m') ∈ AdmissibleSpectralPairs Q ∧
    spectralGapStdOf Q c' m' = spectralGapStdOf P p.1 p.2 ∧
    maxConductanceDegOf Q c' m' * (boundaryDiam Q) ^ 2 =
      maxConductanceDegOf P p.1 p.2 * (boundaryDiam P) ^ 2 := by
  intro Q e c' m'
  obtain ⟨hd3, _, _, hc_pos, hm_pos, hm_sum, hspec⟩ := admissibleSpectralPairs_properties hp
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hs2_pos : 0 < s ^ (-(2 : ℤ)) := zpow_pos hs _
  let φ : P.oneSkeleton ≃g Q.oneSkeleton := simOneSkeletonIsoOfCarrier hs rfl
  obtain ⟨hM_sc, hgap_sc, hstd_eq⟩ :=
    graphIso_scale_spectral_quantities hd1 φ hs2_pos hc_pos hm_pos hm_sum
  change maxConductanceDegOf Q c' m' = _ at hM_sc
  change graphSpectralGap Q c' m' = _ at hgap_sc
  change spectralGapStdOf Q c' m' = _ at hstd_eq
  have hD_sc : boundaryDiam Q = s * boundaryDiam P :=
    boundaryDiam_similarity_of_carrier hd1 hs (Q := Q) rfl
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P hd2
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  -- Verify `IsRoutedGeneratorPair` closes under composition of Euclidean similarities:
  obtain ⟨⟨k, hk, w, c_gen, m_gen, hw_pos, hw_sum, hgen, hc_w, hm_w⟩, _⟩ := hp
  have hgen' : ∀ i : Fin k,
      IsRoutedGeneratorPair Q
        (fun u' v' ↦ s ^ (-(2 : ℤ)) * c_gen i (e.symm u') (e.symm v'))
        (fun v' ↦ m_gen i (e.symm v')) := by
    intro i
    obtain ⟨P₀, s₀, hs₀, U₀, b₀, hcar₀, T₀, hc₀, hm₀⟩ := hgen i
    let s₁ := s * s₀
    have hs₁ : 0 < s₁ := mul_pos hs hs₀
    let U₁ : Euc d ≃ₗᵢ[ℝ] Euc d := U₀.trans U
    let b₁ : Euc d := s • U b₀ + b
    have hcomp_sim : similarityFun s U b ∘ similarityFun s₀ U₀ b₀ = similarityFun s₁ U₁ b₁ := by
      ext1 x
      dsimp [similarityFun, s₁, U₁, b₁]
      rw [map_add, map_smul, smul_add, smul_smul]
      abel
    have hcar₁ : Q.carrier = similarityFun s₁ U₁ b₁ '' P₀.carrier := by
      change similarityFun s U b '' P.carrier = _
      rw [hcar₀, ← Set.image_comp, hcomp_sim]
    refine ⟨P₀, s₁, hs₁, U₁, b₁, hcar₁, T₀, ?_, ?_⟩
    · intro u' v'
      dsimp only
      let e₀ := simVertexEquivOfCarrier hs₀ hcar₀
      let e₁ := simVertexEquivOfCarrier hs₁ hcar₁
      have he_comp : ∀ z : Q.Vertex, e₀.symm (e.symm z) = e₁.symm z := by
        intro z
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        apply Subtype.ext
        change similarityFun s₁ U₁ b₁ (e₀.symm (e.symm z)).1 = z.1
        rw [← hcomp_sim]
        change similarityFun s U b (e₀ (e₀.symm (e.symm z))).1 = z.1
        rw [e₀.apply_symm_apply]
        exact congrArg Subtype.val (e.apply_symm_apply z)
      rw [hc₀ (e.symm u') (e.symm v'), he_comp u', he_comp v', ← mul_assoc]
      congr 1
      dsimp [s₁]
      rw [mul_zpow]
    · intro v'
      dsimp only
      let e₀ := simVertexEquivOfCarrier hs₀ hcar₀
      let e₁ := simVertexEquivOfCarrier hs₁ hcar₁
      have he_comp : e₀.symm (e.symm v') = e₁.symm v' := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        apply Subtype.ext
        change similarityFun s₁ U₁ b₁ (e₀.symm (e.symm v')).1 = v'.1
        rw [← hcomp_sim]
        change similarityFun s U b (e₀ (e₀.symm (e.symm v'))).1 = v'.1
        rw [e₀.apply_symm_apply]
        exact congrArg Subtype.val (e.apply_symm_apply v')
      rw [hm₀ (e.symm v'), he_comp]
  have hspec_Q :
      Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam Q) ^ 2) ≤ graphSpectralGap Q c' m' := by
    rw [hD_sc, hgap_sc, div_le_iff₀ (mul_pos hd1_pos (sq_pos_of_pos (mul_pos hs hD_pos)))]
    have h1 : Real.pi ^ 2 ≤ graphSpectralGap P p.1 p.2 * (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) :=
      (div_le_iff₀ (mul_pos hd1_pos (sq_pos_of_pos hD_pos))).mp hspec
    have hcancel := realization_similarity_spectral_cancel hs
      (lam := graphSpectralGap P p.1 p.2) (D := boundaryDiam P)
    set sz : ℝ := s ^ (-(2 : ℤ))
    set D₂ : ℝ := (s * boundaryDiam P) ^ 2
    change sz * graphSpectralGap P p.1 p.2 * D₂ = graphSpectralGap P p.1 p.2 * boundaryDiam P ^ 2
      at hcancel
    change Real.pi ^ 2 ≤ sz * graphSpectralGap P p.1 p.2 * (((d : ℝ) + 1) * D₂)
    have hrw1 : sz * graphSpectralGap P p.1 p.2 * (((d : ℝ) + 1) * D₂) =
        ((d : ℝ) + 1) * (sz * graphSpectralGap P p.1 p.2 * D₂) := by ring
    have hrw2 : graphSpectralGap P p.1 p.2 * (((d : ℝ) + 1) * boundaryDiam P ^ 2) =
        ((d : ℝ) + 1) * (graphSpectralGap P p.1 p.2 * boundaryDiam P ^ 2) := by ring
    rw [hrw1, hcancel, ← hrw2]
    exact h1
  refine ⟨⟨⟨k, hk, w,
    fun i u' v' ↦ s ^ (-(2 : ℤ)) * c_gen i (e.symm u') (e.symm v'),
    fun i v' ↦ m_gen i (e.symm v'),
    hw_pos, hw_sum, hgen',
    fun u' v' ↦ by
      dsimp [c']; rw [hc_w (e.symm u') (e.symm v'), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring,
    fun v' ↦ by dsimp [m']; exact hm_w (e.symm v')⟩, hspec_Q⟩,
    hstd_eq, ?_⟩
  rw [hM_sc, hD_sc]
  exact realization_similarity_spectral_cancel hs

/-! ### 6. Definitions of the Four Combinatorial Invariants + Hypercube Symmetric Variants -/

/-- Set of rough covering-diameter ratios over $\mathcal{R}(\mathcal{L}(P))$ (`L2444`). -/
def roughRatioSet {d : ℕ} (P : ConvexPolytope d) (hd1 : 1 ≤ d) : Set ℝ :=
  {r : ℝ | ∃ P' : ConvexPolytope d, IsFaceLatticeEquivalent P P' ∧
    r = 4 * boundaryVoronoiRadius P' hd1 / vertexBoundaryDiam P' hd1}

/-- Realization-space rough covering-diameter infimum
$\rho_{\mathrm{rough}}(\mathcal{L}(P)) := \inf_{P' \in \mathcal{R}(\mathcal{L}(P))}
4 R_{\partial P'}(P') / D_V(P')$ (`L2444`). -/
def roughRatioInf {d : ℕ} (P : ConvexPolytope d) (hd1 : 1 ≤ d) : ℝ :=
  sInf (roughRatioSet P hd1)

/-- Set of boundary stretch factors over $\mathcal{R}(\mathcal{L}(P))$ (`L2445`). -/
def stretchSet {d : ℕ} (P : ConvexPolytope d) : Set ℝ :=
  {s : ℝ | ∃ P' : ConvexPolytope d, IsFaceLatticeEquivalent P P' ∧
    s = boundaryStretchFactor P'}

/-- Realization-space boundary stretch infimum
$\varsigma_\partial^*(\mathcal{L}(P)) := \inf_{P' \in \mathcal{R}(\mathcal{L}(P))}
\varsigma_{\partial P'}(P') \ge 1$ (`L2445`). -/
def stretchInf {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  sInf (stretchSet P)

/-- Set of normalized Markov gaps $\gamma(K_{\mathrm{std}})$ over $\mathcal{R}(\mathcal{L}(P))$ and
$\mathcal{A}(P')$ (`L2446`). -/
def gammaStdSet {d : ℕ} (P : ConvexPolytope d) : Set ℝ :=
  {g : ℝ | ∃ (P' : ConvexPolytope d)
    (p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)),
    IsFaceLatticeEquivalent P P' ∧ p ∈ AdmissibleSpectralPairs P' ∧
    g = spectralGapStdOf P' p.1 p.2}

/-- Realization-space normalized Markov gap supremum
$\Gamma_{\mathrm{std}}^*(\mathcal{L}(P)) := \sup_{P' \in \mathcal{R}(\mathcal{L}(P))}
\sup_{(c, m) \in \mathcal{A}(P')} \gamma(K_{\mathrm{std}}(P', c, m))$ (`L2446`). -/
def gammaStdSup {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  sSup (gammaStdSet P)

/-- Set of conditioning-diameter products $M_{\mathrm{deg}}(P', c, m)\,D_{\partial P'}^2$ over
$\mathcal{R}(\mathcal{L}(P))$ and $\mathcal{A}(P')$ (`L2447`). -/
def cSpecSet {d : ℕ} (P : ConvexPolytope d) : Set ℝ :=
  {q : ℝ | ∃ (P' : ConvexPolytope d)
    (p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)),
    IsFaceLatticeEquivalent P P' ∧ p ∈ AdmissibleSpectralPairs P' ∧
    q = maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2}

/-- Realization-space spectral conditioning infimum
$\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(P)) := \inf_{P' \in \mathcal{R}(\mathcal{L}(P))}
\inf_{(c, m) \in \mathcal{A}(P')} M_{\mathrm{deg}}(P', c, m)\,D_{\partial P'}^2$ (`L2447`). -/
def cSpecInf {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  sInf (cSpecSet P)

/-- Hyperoctahedral-invariant admissible spectral pairs $\mathcal{A}^{\mathrm{sym}}(P') \subseteq
\mathcal{A}(P')$ on a hypercube realization $P' \in \mathcal{R}(\mathcal{L}(Q_d))$
(`L2449–2450`). -/
def SymmetricHypercubePairs (d : ℕ) (hd : 3 ≤ d) (P' : ConvexPolytope d) :
    Set ((P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)) :=
  {p | p ∈ AdmissibleSpectralPairs P' ∧
    ∃ φ : (unitHypercube d hd).oneSkeleton ≃g P'.oneSkeleton,
      ∀ g : PolytopeSymmetry (unitHypercube d hd),
        ∃ g' : PolytopeSymmetry P',
          (∀ v : (unitHypercube d hd).Vertex, g'.toPerm (φ v) = φ (g.toPerm v)) ∧
          (∀ u' v' : P'.Vertex, p.1 (g'.toPerm u') (g'.toPerm v') = p.1 u' v') ∧
          (∀ v' : P'.Vertex, p.2 (g'.toPerm v') = p.2 v')}

/-- Set of normalized Markov gaps over $\mathcal{A}^{\mathrm{sym}}(P')$ for
$P' \in \mathcal{R}(\mathcal{L}(Q_d))$ (`L2450`). -/
def gammaStdSymSet (d : ℕ) (hd : 3 ≤ d) : Set ℝ :=
  {g : ℝ | ∃ (P' : ConvexPolytope d)
    (p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)),
    IsFaceLatticeEquivalent (unitHypercube d hd) P' ∧ p ∈ SymmetricHypercubePairs d hd P' ∧
    g = spectralGapStdOf P' p.1 p.2}

/-- Symmetric hypercube Markov gap supremum $\Gamma_{\mathrm{std}}^{\mathrm{sym}}(\mathcal{L}(Q_d))$
(`L2450`). -/
def gammaStdSym (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  sSup (gammaStdSymSet d hd)

/-- Set of conditioning-diameter products over $\mathcal{A}^{\mathrm{sym}}(P')$ for
$P' \in \mathcal{R}(\mathcal{L}(Q_d))$ (`L2450`). -/
def cSpecSymSet (d : ℕ) (hd : 3 ≤ d) : Set ℝ :=
  {q : ℝ | ∃ (P' : ConvexPolytope d)
    (p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)),
    IsFaceLatticeEquivalent (unitHypercube d hd) P' ∧ p ∈ SymmetricHypercubePairs d hd P' ∧
    q = maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2}

/-- Symmetric hypercube spectral conditioning infimum
$\mathcal{C}_{\mathrm{spec}}^{\mathrm{sym}}(\mathcal{L}(Q_d))$ (`L2450`). -/
def cSpecSym (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  sInf (cSpecSymSet d hd)

/-! ### 7. Nonemptiness, Boundedness, and Part (1)–(4) Proofs -/

theorem gammaStdSet_nonempty_and_bddAbove {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (gammaStdSet P).Nonempty ∧ BddAbove (gammaStdSet P) := by
  let T₀ := canonicalPullingTriangulation P hd
  refine ⟨⟨spectralGapStd P T₀, P, (routedConductance P T₀, T₀.baryWeight),
    IsFaceLatticeEquivalent.refl P,
    pullingTriangulation_mem_admissibleSpectralPairs P T₀, rfl⟩,
    ⟨2, ?_⟩⟩
  rintro _ ⟨P', p, _, hp, rfl⟩
  obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp
  exact spectralGapStdOf_le_two P' hd hc_symm hc_pos hm_pos hm_sum

theorem cSpecSet_nonempty_and_bddBelow {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (cSpecSet P).Nonempty ∧ BddBelow (cSpecSet P) := by
  let T₀ := canonicalPullingTriangulation P hd
  refine ⟨⟨maxConductanceDeg P T₀ * (boundaryDiam P) ^ 2, P,
    (routedConductance P T₀, T₀.baryWeight), IsFaceLatticeEquivalent.refl P,
    pullingTriangulation_mem_admissibleSpectralPairs P T₀, rfl⟩,
    ⟨0, ?_⟩⟩
  rintro _ ⟨P', p, _, hp, rfl⟩
  obtain ⟨_, _, _, hc_pos, hm_pos, _, _⟩ := admissibleSpectralPairs_properties hp
  exact mul_nonneg (maxConductanceDegOf_pos P' (by omega) hc_pos hm_pos).le (sq_nonneg _)

theorem invariants_congr_of_faceLatticeEquivalent {d : ℕ} {P Q : ConvexPolytope d}
    (hd1 : 1 ≤ d) (hPQ : IsFaceLatticeEquivalent P Q) :
    roughRatioInf P hd1 = roughRatioInf Q hd1 ∧
    stretchInf P = stretchInf Q ∧
    gammaStdSup P = gammaStdSup Q ∧
    cSpecInf P = cSpecInf Q := by
  have hr : roughRatioSet P hd1 = roughRatioSet Q hd1 := by
    ext r
    exact ⟨fun ⟨P', h, hr⟩ ↦ ⟨P', hPQ.symm.trans h, hr⟩,
      fun ⟨P', h, hr⟩ ↦ ⟨P', hPQ.trans h, hr⟩⟩
  have hs : stretchSet P = stretchSet Q := by
    ext s
    exact ⟨fun ⟨P', h, hs⟩ ↦ ⟨P', hPQ.symm.trans h, hs⟩,
      fun ⟨P', h, hs⟩ ↦ ⟨P', hPQ.trans h, hs⟩⟩
  have hg : gammaStdSet P = gammaStdSet Q := by
    ext g
    exact ⟨fun ⟨P', p, h, hp, hg⟩ ↦ ⟨P', p, hPQ.symm.trans h, hp, hg⟩,
      fun ⟨P', p, h, hp, hg⟩ ↦ ⟨P', p, hPQ.trans h, hp, hg⟩⟩
  have hc : cSpecSet P = cSpecSet Q := by
    ext c
    exact ⟨fun ⟨P', p, h, hp, hc⟩ ↦ ⟨P', p, hPQ.symm.trans h, hp, hc⟩,
      fun ⟨P', p, h, hp, hc⟩ ↦ ⟨P', p, hPQ.trans h, hp, hc⟩⟩
  exact ⟨by rw [roughRatioInf, roughRatioInf, hr],
    by rw [stretchInf, stretchInf, hs],
    by rw [gammaStdSup, gammaStdSup, hg],
    by rw [cSpecInf, cSpecInf, hc]⟩

/-- **Theorem `thm:realization-invariants` Part (1) (`L2455–2464`)**:
Euclidean similarity invariance of all four invariants, $1 \le \varsigma_\partial^*(\mathcal{L})$,
$\Gamma_{\mathrm{std}}^*(\mathcal{L}) \in (0, 2]$, universal product inequality
$\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}) \ge
\pi^2 / ((d + 1)\,\Gamma_{\mathrm{std}}^*(\mathcal{L}))$,
and non-complete bound $\Gamma_{\mathrm{std}}^*(\mathcal{L}) \le 1$,
$\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}) \ge \pi^2 / (d + 1)$ whenever
$\Delta(\mathcal{L}) \ge 2$. -/
theorem thm_realization_invariants_part1 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (∀ {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d),
      let P_sim := similarityPolytope P hs U b
      roughRatioInf P_sim (by omega) = roughRatioInf P (by omega) ∧
      stretchInf P_sim = stretchInf P ∧
      gammaStdSup P_sim = gammaStdSup P ∧
      cSpecInf P_sim = cSpecInf P) ∧
    1 ≤ stretchInf P ∧
    0 < gammaStdSup P ∧
    gammaStdSup P ≤ 2 ∧
    Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
    (2 ≤ P.combDiam →
      gammaStdSup P ≤ 1 ∧
      Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
      Real.pi ^ 2 / ((d : ℝ) + 1) ≤ Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P)) := by
  obtain ⟨hne_g, hbdd_g⟩ := gammaStdSet_nonempty_and_bddAbove P hd
  obtain ⟨hne_c, _⟩ := cSpecSet_nonempty_and_bddBelow P hd
  let T₀ := canonicalPullingTriangulation P hd
  have hT₀_mem : spectralGapStd P T₀ ∈ gammaStdSet P :=
    ⟨P, (routedConductance P T₀, T₀.baryWeight), IsFaceLatticeEquivalent.refl P,
      pullingTriangulation_mem_admissibleSpectralPairs P T₀, rfl⟩
  have hT₀_pos : 0 < spectralGapStd P T₀ := by
    have hcond := (spectralGapStd_ge_conditioning P T₀).1
    have hM_pos := maxConductanceDeg_pos P T₀
    have hD_pos := boundaryDiam_pos P (by omega)
    exact lt_of_lt_of_le (by positivity) hcond
  have hγ_pos : 0 < gammaStdSup P := lt_of_lt_of_le hT₀_pos (le_csSup hbdd_g hT₀_mem)
  have hγ_le2 : gammaStdSup P ≤ 2 := by
    refine csSup_le hne_g ?_
    rintro _ ⟨P', p, _, hp, rfl⟩
    obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp
    exact spectralGapStdOf_le_two P' hd hc_symm hc_pos hm_pos hm_sum
  have hstretch_ge1 : 1 ≤ stretchInf P := by
    refine le_csInf ⟨boundaryStretchFactor P, P, IsFaceLatticeEquivalent.refl P, rfl⟩ ?_
    rintro _ ⟨P', _, rfl⟩
    exact one_le_boundaryStretchFactor P' (by omega)
  have hcSpec_lb : Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P := by
    refine le_csInf hne_c ?_
    rintro _ ⟨P', p, hfl, hp, rfl⟩
    obtain ⟨_, _, _, hc_pos, hm_pos, _, hspec⟩ := admissibleSpectralPairs_properties hp
    have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
    have hM_pos : 0 < maxConductanceDegOf P' p.1 p.2 :=
      maxConductanceDegOf_pos P' (by omega) hc_pos hm_pos
    have hD_pos : 0 < boundaryDiam P' := boundaryDiam_pos P' (by omega)
    have hγ_le_sup : spectralGapStdOf P' p.1 p.2 ≤ gammaStdSup P :=
      le_csSup hbdd_g ⟨P', p, hfl, hp, rfl⟩
    have hgap_eq : graphSpectralGap P' p.1 p.2 =
        maxConductanceDegOf P' p.1 p.2 * spectralGapStdOf P' p.1 p.2 := by
      unfold spectralGapStdOf
      exact (mul_div_cancel₀ _ hM_pos.ne').symm
    rw [hgap_eq] at hspec
    have h1 : Real.pi ^ 2 ≤
        (maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2) *
          (((d : ℝ) + 1) * spectralGapStdOf P' p.1 p.2) := by
      have hm := (div_le_iff₀ (mul_pos hd1_pos (sq_pos_of_pos hD_pos))).mp hspec
      linarith only [hm,
        show maxConductanceDegOf P' p.1 p.2 * spectralGapStdOf P' p.1 p.2 *
            (((d : ℝ) + 1) * (boundaryDiam P') ^ 2) =
          (maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2) *
            (((d : ℝ) + 1) * spectralGapStdOf P' p.1 p.2) by ring]
    have h2 : (maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2) *
          (((d : ℝ) + 1) * spectralGapStdOf P' p.1 p.2) ≤
        (maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2) *
          (((d : ℝ) + 1) * gammaStdSup P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ_le_sup hd1_pos.le) (by positivity)
    exact (div_le_iff₀ (mul_pos hd1_pos hγ_pos)).mpr (h1.trans h2)
  refine ⟨fun {s} hs U b ↦ ?_, hstretch_ge1, hγ_pos, hγ_le2, hcSpec_lb, fun hdiam ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := invariants_congr_of_faceLatticeEquivalent (by omega)
      (similarityPolytope_faceLatticeEquivalent P hs U b).symm
    exact ⟨h1, h2, h3, h4⟩
  · have hγ_le1 : gammaStdSup P ≤ 1 := by
      refine csSup_le hne_g ?_
      rintro _ ⟨P', p, hfl, hp, rfl⟩
      obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp
      have hdiam' : 2 ≤ P'.combDiam := hfl.combDiam_eq ▸ hdiam
      exact spectralGapStdOf_le_one_of_two_le_combDiam P' hd hdiam' hc_symm hc_pos hm_pos hm_sum
    have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
    refine ⟨hγ_le1, hcSpec_lb, ?_⟩
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hd1_pos hγ_pos)
      (by
        have hm := mul_le_mul_of_nonneg_left hγ_le1 hd1_pos.le
        linarith only [hm])

/-- **Theorem `thm:realization-invariants` Part (2) (`L2466–2472`)**:
Exact realization extremum for the cross-polytope lattice $\mathcal{L}(\beta_d)$ (`3 ≤ d`):
$$\Gamma_{\mathrm{std}}^*(\mathcal{L}(\beta_d)) = 1, \qquad
  \frac{\pi^2}{d + 1} \le \mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(\beta_d)) \le 4 d (d - 1).$$ -/
theorem thm_realization_invariants_part2 (d : ℕ) (hd : 3 ≤ d) :
    let B := crossPolytope d hd
    gammaStdSup B = 1 ∧
    Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf B ∧
    cSpecInf B ≤ 4 * (d : ℝ) * ((d : ℝ) - 1) := by
  intro B
  have hpart1 := thm_realization_invariants_part1 B hd
  have hdiam2 : 2 ≤ B.combDiam := by rw [crossPolytope_combDiam d hd]
  obtain ⟨hγ_le1, hc_lb1, hc_lb2⟩ := hpart1.2.2.2.2.2 hdiam2
  obtain ⟨_, hbdd_g⟩ := gammaStdSet_nonempty_and_bddAbove B hd
  obtain ⟨_, hbdd_c⟩ := cSpecSet_nonempty_and_bddBelow B hd
  let T₀ := canonicalPullingTriangulation B hd
  obtain ⟨_, _, hM_eq, _, hstd_eq, _⟩ := crossPolytope_spectral_invariants d hd T₀
  have hγ_ge1 : 1 ≤ gammaStdSup B := by
    rw [← hstd_eq]
    exact le_csSup hbdd_g ⟨B, (routedConductance B T₀, T₀.baryWeight),
      IsFaceLatticeEquivalent.refl B, pullingTriangulation_mem_admissibleSpectralPairs B T₀, rfl⟩
  have hc_ub : cSpecInf B ≤ 4 * (d : ℝ) * ((d : ℝ) - 1) := by
    have hmem : maxConductanceDeg B T₀ * (boundaryDiam B) ^ 2 ∈ cSpecSet B :=
      ⟨B, (routedConductance B T₀, T₀.baryWeight), IsFaceLatticeEquivalent.refl B,
        pullingTriangulation_mem_admissibleSpectralPairs B T₀, rfl⟩
    refine (csInf_le hbdd_c hmem).trans_eq ?_
    have hd_real : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hd_real]
    have hd_pos : (0 : ℝ) < d := by linarith only [hd_real]
    rw [hM_eq, crossPolytope_boundaryDiam d hd, mul_pow,
      Real.sq_sqrt (div_nonneg hd_pos.le hd1_pos.le)]
    field_simp [hd1_pos.ne']; ring
  exact ⟨le_antisymm hγ_le1 hγ_ge1, hc_lb2.trans hc_lb1, hc_ub⟩

/-- Directed-edge transitivity of `PolytopeSymmetry (unitHypercube d hd)` on
`(unitHypercube d hd).oneSkeleton`. -/
theorem unitHypercube_directedEdge_transitive {d : ℕ} (hd : 3 ≤ d)
    {u₁ v₁ u₂ v₂ : (unitHypercube d hd).Vertex}
    (h₁ : (unitHypercube d hd).oneSkeleton.Adj u₁ v₁)
    (h₂ : (unitHypercube d hd).oneSkeleton.Adj u₂ v₂) :
    ∃ g : PolytopeSymmetry (unitHypercube d hd),
      g.toPerm u₁ = u₂ ∧ g.toPerm v₁ = v₂ := by
  let τ₁ := (unitVertexEquiv d hd).symm u₁
  let σ₁ := (unitVertexEquiv d hd).symm v₁
  let τ₂ := (unitVertexEquiv d hd).symm u₂
  let σ₂ := (unitVertexEquiv d hd).symm v₂
  have hu₁ : u₁ = unitVertexEquiv d hd τ₁ := ((unitVertexEquiv d hd).apply_symm_apply u₁).symm
  have hv₁ : v₁ = unitVertexEquiv d hd σ₁ := ((unitVertexEquiv d hd).apply_symm_apply v₁).symm
  have hu₂ : u₂ = unitVertexEquiv d hd τ₂ := ((unitVertexEquiv d hd).apply_symm_apply u₂).symm
  have hv₂ : v₂ = unitVertexEquiv d hd σ₂ := ((unitVertexEquiv d hd).apply_symm_apply v₂).symm
  rw [hu₁, hv₁, unitHypercube_adj_iff_card_diff_eq_one] at h₁
  rw [hu₂, hv₂, unitHypercube_adj_iff_card_diff_eq_one] at h₂
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp h₂
  have hσ₁ : σ₁ = Function.update τ₁ i₁ (!τ₁ i₁) := by
    ext j; by_cases hj : j = i₁
    · rw [hj]; have hm : i₁ ∈ boolDiffFinset τ₁ σ₁ := hi₁ ▸ Finset.mem_singleton_self i₁
      have hne_b : τ₁ i₁ ≠ σ₁ i₁ := (Finset.mem_filter.mp hm).2
      rw [Function.update_self]; revert hne_b; cases τ₁ i₁ <;> cases σ₁ i₁ <;> decide
    · rw [Function.update_of_ne hj]; by_contra hne_b
      have hm : j ∈ boolDiffFinset τ₁ σ₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne_b⟩
      rw [hi₁] at hm; exact hj (Finset.mem_singleton.mp hm)
  have hσ₂ : σ₂ = Function.update τ₂ i₂ (!τ₂ i₂) := by
    ext j; by_cases hj : j = i₂
    · rw [hj]; have hm : i₂ ∈ boolDiffFinset τ₂ σ₂ := hi₂ ▸ Finset.mem_singleton_self i₂
      have hne_b : τ₂ i₂ ≠ σ₂ i₂ := (Finset.mem_filter.mp hm).2
      rw [Function.update_self]; revert hne_b; cases τ₂ i₂ <;> cases σ₂ i₂ <;> decide
    · rw [Function.update_of_ne hj]; by_contra hne_b
      have hm : j ∈ boolDiffFinset τ₂ σ₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne_b⟩
      rw [hi₂] at hm; exact hj (Finset.mem_singleton.mp hm)
  let π : Equiv.Perm (Fin d) := Equiv.swap i₁ i₂
  let flip : Fin d → Bool := fun j ↦ bne (τ₂ j) (τ₁ (π.symm j))
  have hact : ∀ τ : Fin d → Bool,
      (cubeSymmetry d hd π flip).toPerm (unitVertexEquiv d hd τ) =
        unitVertexEquiv d hd (fun j ↦ bne (flip j) (τ (π.symm j))) := fun τ ↦ by
    apply Subtype.ext; ext j
    change (if flip j then -(unitCorner τ) (π.symm j) else (unitCorner τ) (π.symm j)) +
      (if flip j then 1 else 0) = unitCorner (fun k ↦ bne (flip k) (τ (π.symm k))) j
    rw [unitCorner_apply, unitCorner_apply]
    cases flip j <;> cases τ (π.symm j) <;> norm_num
  refine ⟨cubeSymmetry d hd π flip, ?_, ?_⟩
  · rw [hu₁, hu₂, hact]; congr 1; ext j; dsimp only [flip]
    cases τ₂ j <;> cases τ₁ (π.symm j) <;> rfl
  · rw [hv₁, hv₂, hσ₁, hσ₂, hact]; congr 1; ext j
    by_cases hj : j = i₂
    · rw [hj]; have hsymm : π.symm i₂ = i₁ := Equiv.swap_apply_right i₁ i₂
      dsimp only [flip]; rw [hsymm, Function.update_self, Function.update_self]
      cases τ₂ i₂ <;> cases τ₁ i₁ <;> rfl
    · have hsymm_ne : π.symm j ≠ i₁ := fun h ↦ hj (by
        have h1 := congrArg π h; rw [π.apply_symm_apply, Equiv.swap_apply_left] at h1; exact h1)
      dsimp only [flip]; rw [Function.update_of_ne hsymm_ne, Function.update_of_ne hj]
      cases τ₂ j <;> cases τ₁ (π.symm j) <;> rfl

/-- On any vertex-transitive and directed-edge-transitive polytope `Q`, any `PolytopeSymmetry Q`-
invariant pair `(c_Q, m_Q)` supported positively on `Q.oneSkeleton` with `∑ m_Q = 1` satisfies
`spectralGapStdOf Q c_Q m_Q = spectralGapRW Q`. -/
theorem spectralGapStdOf_eq_spectralGapRW_of_symm {d : ℕ} (Q : ConvexPolytope d) (hd1 : 1 ≤ d)
    (hvt : IsVertexTransitivePolytope Q)
    (hedge_trans : ∀ {u₁ v₁ u₂ v₂ : Q.Vertex},
      Q.oneSkeleton.Adj u₁ v₁ → Q.oneSkeleton.Adj u₂ v₂ →
      ∃ g : PolytopeSymmetry Q, g.toPerm u₁ = u₂ ∧ g.toPerm v₁ = v₂)
    {c_Q : Q.Vertex → Q.Vertex → ℝ} {m_Q : Q.Vertex → ℝ}
    (hc_off : ∀ u v, ¬ Q.oneSkeleton.Adj u v → c_Q u v = 0)
    (hc_pos : ∀ u v, Q.oneSkeleton.Adj u v → 0 < c_Q u v)
    (hm_pos : ∀ v, 0 < m_Q v) (hm_sum : ∑ v, m_Q v = 1)
    (hc_inv : ∀ (g : PolytopeSymmetry Q) (u v : Q.Vertex),
      c_Q (g.toPerm u) (g.toPerm v) = c_Q u v)
    (hm_inv : ∀ (g : PolytopeSymmetry Q) (v : Q.Vertex), m_Q (g.toPerm v) = m_Q v) :
    spectralGapStdOf Q c_Q m_Q = spectralGapRW Q := by
  have _ := hm_pos
  have hstat_inv : ∀ v₁ v₂ : Q.Vertex, stationaryRW Q v₁ = stationaryRW Q v₂ := by
    intro v₁ v₂
    obtain ⟨g, rfl⟩ := hvt v₁ v₂
    unfold stationaryRW
    congr 2
    rw [← Q.oneSkeleton.card_neighborFinset_eq_degree,
      ← Q.oneSkeleton.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ g.toPerm w)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact (PolytopeSymmetry.toPerm_adj_iff g v₁ w).mpr hw)
      (fun _ _ _ _ h ↦ g.toPerm.injective h)
      (fun w' hw' ↦ ⟨g.toPerm.symm w', by
        rw [SimpleGraph.mem_neighborFinset] at hw' ⊢
        exact (PolytopeSymmetry.toPerm_adj_iff g v₁ (g.toPerm.symm w')).mp
          (by rwa [g.toPerm.apply_symm_apply]),
        g.toPerm.apply_symm_apply w'⟩)
  have hmQ_eq_stat : m_Q = stationaryRW Q := by
    have hstat_sum := (simpleRandomWalk_reversible_spec Q hd1).2.1
    have hcard_pos : 0 < (Fintype.card Q.Vertex : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨v₀⟩ := (inferInstance : Nonempty Q.Vertex)
    have hm_const : ∀ v : Q.Vertex, m_Q v = m_Q v₀ := fun v ↦ by
      obtain ⟨g, rfl⟩ := hvt v₀ v; exact hm_inv g v₀
    have h1 : (Fintype.card Q.Vertex : ℝ) * m_Q v₀ = 1 := by
      have hs := hm_sum; simp_rw [hm_const] at hs
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have h2 : (Fintype.card Q.Vertex : ℝ) * stationaryRW Q v₀ = 1 := by
      have hs := hstat_sum; simp_rw [fun v ↦ hstat_inv v v₀] at hs
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hv₀_eq : m_Q v₀ = stationaryRW Q v₀ :=
      mul_left_cancel₀ hcard_pos.ne' (h1.trans h2.symm)
    ext v
    rw [hm_const v, hv₀_eq, hstat_inv v₀ v]
  obtain ⟨⟨a₀, b₀⟩, hab₀_m⟩ := polytopeDirectedEdges_nonempty Q hd1
  have hab₀ : Q.oneSkeleton.Adj a₀ b₀ := (mem_polytopeDirectedEdges_iff Q _).mp hab₀_m
  let α : ℝ := c_Q a₀ b₀
  have hα_pos : 0 < α := hc_pos a₀ b₀ hab₀
  have hcQ_const : ∀ u v : Q.Vertex, c_Q u v = if Q.oneSkeleton.Adj u v then α else 0 := by
    intro u v
    by_cases hadj : Q.oneSkeleton.Adj u v
    · rw [ite_eq_left hadj]
      obtain ⟨g, rfl, rfl⟩ := hedge_trans hab₀ hadj
      exact hc_inv g a₀ b₀
    · rw [ite_eq_right hadj]
      exact hc_off u v hadj
  have hE_pos : 0 < 2 * (Q.oneSkeleton.edgeFinset.card : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos Q hd1))
  let κ : ℝ := α * (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))
  have hκ_pos : 0 < κ := mul_pos hα_pos hE_pos
  have hcQ_scale : ∀ u v : Q.Vertex, c_Q u v = κ * conductanceRW Q u v := by
    intro u v
    rw [hcQ_const u v]
    unfold conductanceRW
    by_cases hadj : Q.oneSkeleton.Adj u v
    · rw [ite_eq_left hadj, ite_eq_left hadj]
      dsimp only [κ]
      rw [mul_assoc, mul_one_div_cancel hE_pos.ne', mul_one]
    · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero]
  have hrw_spec := simpleRandomWalk_reversible_spec Q hd1
  have hscale_rw := (graphIso_scale_spectral_quantities (d := d) (P := Q) (Q := Q) hd1
    SimpleGraph.Iso.refl hκ_pos
    hrw_spec.2.2.2.1 hrw_spec.1 hrw_spec.2.1).2.2
  have hc_id : (fun u v ↦ κ * conductanceRW Q u v) = c_Q :=
    funext fun u ↦ funext (fun v ↦ (hcQ_scale u v).symm)
  change spectralGapStdOf Q (fun u v ↦ κ * conductanceRW Q u v) (stationaryRW Q) =
    spectralGapStdOf Q (conductanceRW Q) (stationaryRW Q) at hscale_rw
  have h1 : spectralGapStdOf Q c_Q m_Q =
      spectralGapStdOf Q (fun u v ↦ κ * conductanceRW Q u v) (stationaryRW Q) := by
    rw [hc_id, hmQ_eq_stat]
  exact h1.trans (hscale_rw.trans hrw_spec.2.2.2.2.2.2)

theorem symmetricHypercubePair_gapStd_eq {d : ℕ} (hd : 3 ≤ d)
    {P' : ConvexPolytope d}
    {p : (P'.Vertex → P'.Vertex → ℝ) × (P'.Vertex → ℝ)}
    (hp : p ∈ SymmetricHypercubePairs d hd P') :
    spectralGapStdOf P' p.1 p.2 = 2 / (d : ℝ) := by
  obtain ⟨hp_adm, φ, hsym⟩ := hp
  obtain ⟨_, _, hc_off, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp_adm
  let c_Q : (unitHypercube d hd).Vertex → (unitHypercube d hd).Vertex → ℝ :=
    fun u v ↦ p.1 (φ u) (φ v)
  let m_Q : (unitHypercube d hd).Vertex → ℝ := fun v ↦ p.2 (φ v)
  have hmQ_sum : ∑ v, m_Q v = 1 := (φ.toEquiv.sum_comp p.2).trans hm_sum
  have hiso_P' := (graphIso_scale_spectral_quantities
    (d := d) (P := unitHypercube d hd) (Q := P') (by omega)
    φ one_pos (c := c_Q) (m := m_Q)
    (fun u v h ↦ hc_pos (φ u) (φ v) ((φ.map_rel_iff).mpr h))
    (fun v ↦ hm_pos (φ v)) hmQ_sum).2.2
  have hc_back : (fun u' v' ↦ 1 * c_Q (φ.symm u') (φ.symm v')) = p.1 := by
    ext u' v'; dsimp [c_Q]; rw [one_mul, φ.apply_symm_apply, φ.apply_symm_apply]
  have hm_back : (fun v' ↦ m_Q (φ.symm v')) = p.2 := by
    ext v'; dsimp [m_Q]; rw [φ.apply_symm_apply]
  rw [hc_back, hm_back] at hiso_P'
  rw [hiso_P',
    spectralGapStdOf_eq_spectralGapRW_of_symm (unitHypercube d hd) (by omega)
      (isVertexTransitive_unitHypercube d hd) (unitHypercube_directedEdge_transitive hd)
      (fun u v hn ↦ hc_off (φ u) (φ v) (fun h ↦ hn ((φ.map_rel_iff).mp h)))
      (fun u v h ↦ hc_pos (φ u) (φ v) ((φ.map_rel_iff).mpr h))
      (fun v ↦ hm_pos (φ v)) hmQ_sum
      (fun g u v ↦ by
        obtain ⟨g', hconj, hc_g', _⟩ := hsym g
        rw [← hconj u, ← hconj v, hc_g' (φ u) (φ v)])
      (fun g v ↦ by
        obtain ⟨g', hconj, _, hm_g'⟩ := hsym g
        rw [← hconj v, hm_g' (φ v)]),
    (graphSpectralGap_and_walk_gaps_kuhn d hd).2.2]

/-- **Theorem `thm:realization-invariants` Part (3) (`L2474–2483`)**:
Exact simplex extremum $\Gamma_{\mathrm{std}}^*(\mathcal{L}(T_d)) = \frac{d + 1}{d}$ and
$C_{\mathrm{spec}}^*(\mathcal{L}(T_d))$ bounds, plus general and hyperoctahedral-symmetric hypercube
bounds on $\mathcal{L}(Q_d)$. -/
theorem thm_realization_invariants_part3 (d : ℕ) (hd : 3 ≤ d) :
    let T_d := regularSimplex d hd
    let Q_d := unitHypercube d hd
    gammaStdSup T_d = ((d : ℝ) + 1) / (d : ℝ) ∧
    (d : ℝ) * Real.pi ^ 2 / ((d : ℝ) + 1) ^ 2 ≤ cSpecInf T_d ∧
    cSpecInf T_d ≤
      2 * ((d : ℝ) - 1) ^ 2 *
        max 1 (((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1))) ∧
    2 / (d : ℝ) ≤ gammaStdSup Q_d ∧
    gammaStdSup Q_d ≤ 1 ∧
    gammaStdSym d hd = 2 / (d : ℝ) ∧
    Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf Q_d ∧
    cSpecInf Q_d ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 ∧
    (d : ℝ) * Real.pi ^ 2 / (2 * ((d : ℝ) + 1)) ≤ cSpecSym d hd ∧
    cSpecSym d hd ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 := by
  intro T_d Q_d
  have hd_real : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < d := by linarith only [hd_real]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hd_real]
  -- 1. Simplex `T_d`:
  obtain ⟨hne_gT, hbdd_gT⟩ := gammaStdSet_nonempty_and_bddAbove T_d hd
  obtain ⟨hne_cT, hbdd_cT⟩ := cSpecSet_nonempty_and_bddBelow T_d hd
  let TT := canonicalPullingTriangulation T_d hd
  obtain ⟨_, _, hMT, _, hstdT, _⟩ := regularSimplex_spectral_invariants d hd TT
  have hγT_ub : gammaStdSup T_d ≤ ((d : ℝ) + 1) / (d : ℝ) := by
    refine csSup_le hne_gT ?_
    rintro _ ⟨P', p, hfl, hp, rfl⟩
    obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, _⟩ := admissibleSpectralPairs_properties hp
    have htr := spectralGapStdOf_mul_card_sub_one_le P' hd hc_symm hc_pos hm_pos hm_sum
    have hcard : Fintype.card P'.Vertex = d + 1 :=
      hfl.symm.card_vertex_eq.trans (regularSimplex_card_vertex d hd)
    rw [hcard] at htr
    push_cast at htr
    rw [add_sub_cancel_right] at htr
    exact (le_div_iff₀' hd_pos).mpr htr
  have hγT_lb : ((d : ℝ) + 1) / (d : ℝ) ≤ gammaStdSup T_d := by
    rw [← hstdT]
    exact le_csSup hbdd_gT ⟨T_d, (routedConductance T_d TT, TT.baryWeight),
      IsFaceLatticeEquivalent.refl T_d,
      pullingTriangulation_mem_admissibleSpectralPairs T_d TT, rfl⟩
  have hcT_lb : (d : ℝ) * Real.pi ^ 2 / ((d : ℝ) + 1) ^ 2 ≤ cSpecInf T_d := by
    refine le_csInf hne_cT ?_
    rintro _ ⟨P', p, hfl, hp, rfl⟩
    obtain ⟨_, hc_symm, _, hc_pos, hm_pos, hm_sum, hspec⟩ := admissibleSpectralPairs_properties hp
    have htr := spectralGapStdOf_mul_card_sub_one_le P' hd hc_symm hc_pos hm_pos hm_sum
    have hcard : Fintype.card P'.Vertex = d + 1 :=
      hfl.symm.card_vertex_eq.trans (regularSimplex_card_vertex d hd)
    rw [hcard] at htr; push_cast at htr; rw [add_sub_cancel_right] at htr
    have hM_pos : 0 < maxConductanceDegOf P' p.1 p.2 :=
      maxConductanceDegOf_pos P' (by omega) hc_pos hm_pos
    have hD_pos : 0 < boundaryDiam P' := boundaryDiam_pos P' (by omega)
    have hgap_pos : 0 < graphSpectralGap P' p.1 p.2 :=
      lt_of_lt_of_le (by positivity) hspec
    have hγ_pos : 0 < spectralGapStdOf P' p.1 p.2 := div_pos hgap_pos hM_pos
    have hspec' : Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P') ^ 2) ≤
        maxConductanceDegOf P' p.1 p.2 * spectralGapStdOf P' p.1 p.2 := by
      unfold spectralGapStdOf
      rwa [mul_div_cancel₀ _ hM_pos.ne']
    exact v3_simplex_trace_cspec_lb hd_pos htr hγ_pos hM_pos hD_pos hspec'
  have hcT_ub : cSpecInf T_d ≤
      2 * ((d : ℝ) - 1) ^ 2 *
        max 1 (((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1))) := by
    have hmem : maxConductanceDeg T_d TT * (boundaryDiam T_d) ^ 2 ∈ cSpecSet T_d :=
      ⟨T_d, (routedConductance T_d TT, TT.baryWeight), IsFaceLatticeEquivalent.refl T_d,
        pullingTriangulation_mem_admissibleSpectralPairs T_d TT, rfl⟩
    refine (csInf_le hbdd_cT hmem).trans_eq ?_
    rw [hMT, regularSimplex_boundaryDiam d hd]
    congr 1
    set r := ((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_sq : r ^ 2 = ((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1)) := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rcases le_total 1 r with h1r | hr1
    · have h1r_sq : 1 ≤ r ^ 2 := by nlinarith only [h1r]
      rw [max_eq_right h1r, ← hr_sq, max_eq_right h1r_sq]
    · have hr1_sq : r ^ 2 ≤ 1 := by nlinarith only [hr1, hr_nn]
      rw [max_eq_left hr1, ← hr_sq, max_eq_left hr1_sq, one_pow]
  -- 2. Hypercube `Q_d`:
  have hQ_part1 := thm_realization_invariants_part1 Q_d hd
  have hQ_diam2 : 2 ≤ Q_d.combDiam := by rw [unitHypercube_combDiam d hd]; omega
  obtain ⟨hγQ_ub, hcQ_lb1, hcQ_lb2⟩ := hQ_part1.2.2.2.2.2 hQ_diam2
  obtain ⟨_, hbdd_gQ⟩ := gammaStdSet_nonempty_and_bddAbove Q_d hd
  obtain ⟨_, hbdd_cQ⟩ := cSpecSet_nonempty_and_bddBelow Q_d hd
  let TK := kuhnPullingTriangulation d hd
  let c_bar := orbitAvgConductance Q_d TK
  let m_bar := orbitAvgBaryWeight Q_d TK
  have hprop_k := prop_hypercube_d5_loss d hd
  have hM_k : maxConductanceDegOf Q_d c_bar m_bar =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := hprop_k.2.2.2.1
  have hgap_k : graphSpectralGap Q_d c_bar m_bar =
      2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := hprop_k.2.2.2.2.1
  have hstd_k : spectralGapStdOf Q_d c_bar m_bar = 2 / (d : ℝ) := hprop_k.2.2.2.2.2.1
  have hD_k : boundaryDiam Q_d = Real.sqrt ((d : ℝ) + 2) := hprop_k.2.2.2.2.2.2.2.1
  have hspec_k : Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam Q_d) ^ 2) ≤
      graphSpectralGap Q_d c_bar m_bar := by
    rw [hD_k, Real.sq_sqrt (by positivity), hgap_k]
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    have hpi_sq_lt : Real.pi ^ 2 < 16 := by nlinarith only [hpi_lt, hpi_nn]
    have hlb_lt_one : Real.pi ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith only [hd_real, hpi_sq_lt]
    have hge10 : 10 ≤ 2 * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) / 3 := by nlinarith only [hd_real]
    linarith only [hlb_lt_one, hge10]
  have hk_adm : (c_bar, m_bar) ∈ AdmissibleSpectralPairs Q_d :=
    orbitAvgPair_mem_admissibleSpectralPairs Q_d TK hspec_k
  have hk_sym : (c_bar, m_bar) ∈ SymmetricHypercubePairs d hd Q_d := by
    refine ⟨hk_adm, SimpleGraph.Iso.refl, fun g ↦ ⟨g, fun _ ↦ rfl, ?_, ?_⟩⟩
    · exact (rem_orbit_averaging_pulling Q_d TK).2.1 g
    · exact (rem_orbit_averaging_pulling Q_d TK).1 g
  have hγQ_lb : 2 / (d : ℝ) ≤ gammaStdSup Q_d := by
    rw [← hstd_k]
    exact le_csSup hbdd_gQ ⟨Q_d, (c_bar, m_bar), IsFaceLatticeEquivalent.refl Q_d, hk_adm, rfl⟩
  have hprod_k : maxConductanceDegOf Q_d c_bar m_bar * (boundaryDiam Q_d) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 := by
    rw [hM_k, hD_k, Real.sq_sqrt (by positivity)]; ring
  have hcQ_ub : cSpecInf Q_d ≤
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 := by
    rw [← hprod_k]
    exact csInf_le hbdd_cQ ⟨Q_d, (c_bar, m_bar), IsFaceLatticeEquivalent.refl Q_d, hk_adm, rfl⟩
  -- Symmetric hypercube invariants `gammaStdSym` and `cSpecSym`:
  have hne_gsym : (gammaStdSymSet d hd).Nonempty :=
    ⟨2 / (d : ℝ), Q_d, (c_bar, m_bar), IsFaceLatticeEquivalent.refl Q_d, hk_sym, hstd_k.symm⟩
  have hbdd_gsym : BddAbove (gammaStdSymSet d hd) :=
    ⟨2 / (d : ℝ), by
      rintro _ ⟨P', p, _, hp, rfl⟩
      exact (symmetricHypercubePair_gapStd_eq hd hp).le⟩
  have hγQ_sym : gammaStdSym d hd = 2 / (d : ℝ) :=
    le_antisymm
      (csSup_le hne_gsym (by
        rintro _ ⟨P', p, _, hp, rfl⟩
        exact (symmetricHypercubePair_gapStd_eq hd hp).le))
      (le_csSup hbdd_gsym
        ⟨Q_d, (c_bar, m_bar), IsFaceLatticeEquivalent.refl Q_d, hk_sym, hstd_k.symm⟩)
  have hne_csym : (cSpecSymSet d hd).Nonempty :=
    ⟨maxConductanceDegOf Q_d c_bar m_bar * (boundaryDiam Q_d) ^ 2, Q_d, (c_bar, m_bar),
      IsFaceLatticeEquivalent.refl Q_d, hk_sym, rfl⟩
  have hbdd_csym : BddBelow (cSpecSymSet d hd) :=
    ⟨0, by
      rintro _ ⟨P', p, _, hp, rfl⟩
      obtain ⟨_, _, _, hc_pos, hm_pos, _, _⟩ := admissibleSpectralPairs_properties hp.1
      exact mul_nonneg (maxConductanceDegOf_pos P' (by omega) hc_pos hm_pos).le (sq_nonneg _)⟩
  have hcQ_sym_lb : (d : ℝ) * Real.pi ^ 2 / (2 * ((d : ℝ) + 1)) ≤ cSpecSym d hd := by
    refine le_csInf hne_csym ?_
    rintro _ ⟨P', p, _, hp, rfl⟩
    obtain ⟨_, _, _, hc_pos, hm_pos, _, hspec⟩ := admissibleSpectralPairs_properties hp.1
    have hM_pos : 0 < maxConductanceDegOf P' p.1 p.2 :=
      maxConductanceDegOf_pos P' (by omega) hc_pos hm_pos
    have hD_pos : 0 < boundaryDiam P' := boundaryDiam_pos P' (by omega)
    have hstd_p := symmetricHypercubePair_gapStd_eq hd hp
    have hgap_p : graphSpectralGap P' p.1 p.2 = maxConductanceDegOf P' p.1 p.2 * (2 / (d : ℝ)) := by
      rw [← hstd_p]; unfold spectralGapStdOf; exact (mul_div_cancel₀ _ hM_pos.ne').symm
    rw [hgap_p] at hspec
    have hd1_add : 0 < (d : ℝ) + 1 := by positivity
    have h1 := (div_le_iff₀ (mul_pos hd1_add (sq_pos_of_pos hD_pos))).mp hspec
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left h1 hd_pos.le
    have hrhs : (d : ℝ) * (maxConductanceDegOf P' p.1 p.2 * (2 / (d : ℝ)) *
        (((d : ℝ) + 1) * (boundaryDiam P') ^ 2)) =
        maxConductanceDegOf P' p.1 p.2 * (boundaryDiam P') ^ 2 * (2 * ((d : ℝ) + 1)) := by
      field_simp [hd_pos.ne']
    linarith only [hm, hrhs]
  have hcQ_sym_ub : cSpecSym d hd ≤
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 := by
    rw [← hprod_k]
    exact csInf_le hbdd_csym ⟨Q_d, (c_bar, m_bar), IsFaceLatticeEquivalent.refl Q_d, hk_sym, rfl⟩
  exact ⟨le_antisymm hγT_ub hγT_lb, hcT_lb, hcT_ub,
    hγQ_lb, hγQ_ub, hγQ_sym, hcQ_lb2.trans hcQ_lb1, hcQ_ub, hcQ_sym_lb, hcQ_sym_ub⟩

/-- **Theorem `thm:realization-invariants` Part (4) (`L2485–2493`, `L2590`)**:
Polynomial $O(q^2)$ spectral conditioning on $2$-neighborly cyclic $4$-polytopes
$\mathcal{L}(C_4(2q))$ (`3 ≤ q`), witnessed by $P_{\mathrm{trig}}(2q) \in \mathcal{R}(\mathcal{L}
(C_4(2q)))$ with uniform vertex weights $1 / (2q)$, $D_{\partial P_{\mathrm{trig}}(2q)} \le
\sqrt{2}\,\pi$, $M_{\mathrm{deg}}(P_{\mathrm{trig}}(2q)) \le \frac{27}{4} C_1 q^2 < 102 q^2$, and
$\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(C_4(2q))) \le \frac{27}{2}\pi^2 C_1 q^2 <
204\pi^2 q^2$. -/
theorem thm_realization_invariants_part4 (q : ℕ) (hq : 3 ≤ q) :
    let P_t := trigonometric4Polytope q hq
    let C_2q := cyclicPolytope 4 (2 * q) (by decide) (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))
    IsFaceLatticeEquivalent C_2q P_t ∧
    (∀ (T : PullingTriangulation P_t) (v : P_t.Vertex), T.baryWeight v = 1 / (2 * (q : ℝ))) ∧
    boundaryDiam P_t ≤ Real.sqrt 2 * Real.pi ∧
    (∀ T : PullingTriangulation P_t,
      maxConductanceDeg P_t T ≤ (27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2 ∧
      maxConductanceDeg P_t T < 102 * (q : ℝ) ^ 2) ∧
    cSpecInf C_2q ≤ (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 ∧
    cSpecInf C_2q < 204 * Real.pi ^ 2 * (q : ℝ) ^ 2 := by
  intro P_t C_2q
  have hfl : IsFaceLatticeEquivalent C_2q P_t :=
    (trigonometric4Polytope_faceLatticeEquivalent_cyclic q hq).symm
  obtain ⟨_, hbdd_c⟩ := cSpecSet_nonempty_and_bddBelow C_2q (by decide)
  let T₀ := canonicalPullingTriangulation P_t (by decide)
  have hmem : maxConductanceDeg P_t T₀ * (boundaryDiam P_t) ^ 2 ∈ cSpecSet C_2q :=
    ⟨P_t, (routedConductance P_t T₀, T₀.baryWeight), hfl,
      pullingTriangulation_mem_admissibleSpectralPairs P_t T₀, rfl⟩
  have hinf_le : cSpecInf C_2q ≤ maxConductanceDeg P_t T₀ * (boundaryDiam P_t) ^ 2 :=
    csInf_le hbdd_c hmem
  have hD_le := trigonometric4Polytope_boundaryDiam_le q hq
  have hD_pos := boundaryDiam_pos P_t (by decide)
  have hD_sq : (boundaryDiam P_t) ^ 2 ≤ 2 * Real.pi ^ 2 := by
    calc (boundaryDiam P_t) ^ 2
        ≤ (Real.sqrt 2 * Real.pi) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le 2
      _ = 2 * Real.pi ^ 2 := by rw [mul_pow, Real.sq_sqrt two_pos.le]
  obtain ⟨hM_le, hM_lt⟩ := trigonometric4Polytope_maxConductanceDeg_le q hq T₀
  have hM_pos := maxConductanceDeg_pos P_t T₀
  have hprod_le : maxConductanceDeg P_t T₀ * (boundaryDiam P_t) ^ 2 ≤
      (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 := by
    have hm := mul_le_mul hM_le hD_sq (sq_nonneg _) (by unfold ptrigC1; positivity)
    linarith only [hm,
      show ((27 / 4 : ℝ) * ptrigC1 * (q : ℝ) ^ 2) * (2 * Real.pi ^ 2) =
        (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 by ring]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hprod_lt : (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 <
      204 * Real.pi ^ 2 * (q : ℝ) ^ 2 := by
    have hlt_c := v3_ptrig_mdeg_coeff_lt
    have hpos_f : 0 < 2 * Real.pi ^ 2 * (q : ℝ) ^ 2 := by positivity
    have hm := mul_lt_mul_of_pos_right hlt_c hpos_f
    unfold ptrigC1
    linarith only [hm,
      show ((27 / 4 : ℝ) * ((10 * Real.sqrt 17 + 4) / 3)) * (2 * Real.pi ^ 2 * (q : ℝ) ^ 2) =
        (27 / 2 : ℝ) * Real.pi ^ 2 * ((10 * Real.sqrt 17 + 4) / 3) * (q : ℝ) ^ 2 by ring,
      show 102 * (2 * Real.pi ^ 2 * (q : ℝ) ^ 2) = 204 * Real.pi ^ 2 * (q : ℝ) ^ 2 by ring]
  exact ⟨hfl,
    trigonometric4Polytope_baryWeight q hq,
    hD_le,
    trigonometric4Polytope_maxConductanceDeg_le q hq,
    hinf_le.trans hprod_le,
    (hinf_le.trans hprod_le).trans_lt hprod_lt⟩

/-- **Master Theorem `thm:realization-invariants` (Bounds and Extrema for Realization-Space
Invariants, `AlexandrovSpectralPolytopes-2026.tex` L2452–2494)** combining Parts (1)–(4). -/
theorem thm_realization_invariants (d : ℕ) (hd : 3 ≤ d) (P : ConvexPolytope d)
    (q : ℕ) (hq : 3 ≤ q) :
    -- Part (1): Similarity invariance, `1 ≤ ς_∂^*`, `Γ_std^* ∈ (0, 2]`, & `Δ ≥ 2` bounds
    ((∀ {s : ℝ} (hs : 0 < s) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (b : Euc d),
        let P_sim := similarityPolytope P hs U b
        roughRatioInf P_sim (by omega) = roughRatioInf P (by omega) ∧
        stretchInf P_sim = stretchInf P ∧
        gammaStdSup P_sim = gammaStdSup P ∧
        cSpecInf P_sim = cSpecInf P) ∧
      1 ≤ stretchInf P ∧
      0 < gammaStdSup P ∧
      gammaStdSup P ≤ 2 ∧
      Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
      (2 ≤ P.combDiam →
        gammaStdSup P ≤ 1 ∧
        Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P) ≤ cSpecInf P ∧
        Real.pi ^ 2 / ((d : ℝ) + 1) ≤ Real.pi ^ 2 / (((d : ℝ) + 1) * gammaStdSup P))) ∧
    -- Part (2): Exact cross-polytope extremum `L(β_d)`
    (gammaStdSup (crossPolytope d hd) = 1 ∧
      Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf (crossPolytope d hd) ∧
      cSpecInf (crossPolytope d hd) ≤ 4 * (d : ℝ) * ((d : ℝ) - 1)) ∧
    -- Part (3): Exact regular simplex extremum `L(T_d)` & hypercube `L(Q_d)` bounds
    (gammaStdSup (regularSimplex d hd) = ((d : ℝ) + 1) / (d : ℝ) ∧
      (d : ℝ) * Real.pi ^ 2 / ((d : ℝ) + 1) ^ 2 ≤ cSpecInf (regularSimplex d hd) ∧
      cSpecInf (regularSimplex d hd) ≤
        2 * ((d : ℝ) - 1) ^ 2 *
          max 1 (((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1))) ∧
      2 / (d : ℝ) ≤ gammaStdSup (unitHypercube d hd) ∧
      gammaStdSup (unitHypercube d hd) ≤ 1 ∧
      gammaStdSym d hd = 2 / (d : ℝ) ∧
      Real.pi ^ 2 / ((d : ℝ) + 1) ≤ cSpecInf (unitHypercube d hd) ∧
      cSpecInf (unitHypercube d hd) ≤
        (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3 ∧
      (d : ℝ) * Real.pi ^ 2 / (2 * ((d : ℝ) + 1)) ≤ cSpecSym d hd ∧
      cSpecSym d hd ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) / 3) ∧
    -- Part (4): `O(q^2)` spectral conditioning on `L(C_4(2q))` via `P_trig(2q)`
    (IsFaceLatticeEquivalent
        (cyclicPolytope 4 (2 * q) (by decide) (Nat.le_of_succ_le (v3_ptrig_min_vertices hq)))
        (trigonometric4Polytope q hq) ∧
      cSpecInf (cyclicPolytope 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))) ≤
        (27 / 2 : ℝ) * Real.pi ^ 2 * ptrigC1 * (q : ℝ) ^ 2 ∧
      cSpecInf (cyclicPolytope 4 (2 * q) (by decide)
        (Nat.le_of_succ_le (v3_ptrig_min_vertices hq))) <
        204 * Real.pi ^ 2 * (q : ℝ) ^ 2) := by
  obtain ⟨hfl4, _, _, _, hle4, hlt4⟩ := thm_realization_invariants_part4 q hq
  exact ⟨thm_realization_invariants_part1 P hd,
    thm_realization_invariants_part2 d hd,
    thm_realization_invariants_part3 d hd,
    ⟨hfl4, hle4, hlt4⟩⟩

end RoughRicciPolytopes

end
