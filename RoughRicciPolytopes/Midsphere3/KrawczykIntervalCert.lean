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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

/-!
# Banach–Krawczyk Existence Theorem & Zero-`native_decide` Fixed-Point Dyadic Interval Engine

This module provides the general analytical and computational verification engine supporting
Proposition 17 (`prop:canonical-I2-I3-interval`) and Table 2:

1. **Banach–Krawczyk Existence & Uniqueness (`krawczyk_existsUnique_root`)**:
   For any $C^1$ map $F : (\mathrm{Fin}\,m \to \mathbb{R}) \to (\mathrm{Fin}\,m \to \mathbb{R})$,
   center $\hat{x}$, radius $r > 0$, closed $\ell^\infty$ box $B = \overline{B}_\infty(\hat{x}, r)$,
   and approximate inverse Jacobian $A \in \mathbb{R}^{m \times m}$ satisfying
   $\|A F(\hat{x})\|_\infty \le \eta$, $\sup_{x \in B} \|I - A J_F(x)\|_\infty \le \theta < 1$,
   and $\eta + \theta r \le r$, there exists a unique $x^* \in B$ such that $F(x^*) = 0$.
2. **Unbundled Fixed-Point Dyadic Interval Engine (`DI`)**:
   Pure `ℤ`-backed dyadic intervals `[lo / 2^p, hi / 2^p]` with outward-rounded `Int.ediv`
   arithmetic, `√5` squaring enclosures, $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$ linear combinations,
   and 3D dot/cross product evaluators — zero `native_decide`, zero `Rat` GCD overhead.
3. **Generic Linear-Parameterized Quartic Edge-Tangency System (`EdgeSpec d`)**:
   Exact Fréchet derivative (`edgeSystemF_hasFDerivAt`), exact Taylor-Hessian decomposition
   `J(xHat + δ) = J(xHat) + H(xHat)·δ + Q(δ)`, Cauchy–Schwarz remainder bound
   `|Q_{e,j}(δ)| ≤ 648 r²`, and sound per-row kernel-verifiable `Bool` checkers lifted directly
   to `krawczyk_edgeSystem_cert` via `krawczyk_existsUnique_root`.
-/

open scoped BigOperators NNReal ENNReal
open Set Metric Filter Topology

namespace RoughRicciPolytopes

/-! ### 1. Tracked Arithmetic Helpers (`tier: T0`) -/

-- tier: T0
theorem krawczyk_int_ediv_mul_le (a d : ℤ) (hd : 0 < d) : a / d * d ≤ a := by
  have hmod : 0 ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  linarith

-- tier: T0
theorem krawczyk_int_le_cdiv_mul (a d : ℤ) (hd : 0 < d) : a ≤ -((-a) / d) * d := by
  have h := krawczyk_int_ediv_mul_le (-a) d hd
  linarith

-- tier: T0
theorem krawczyk_abs_le_max_neg_self {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ max (-a) b := by
  rw [abs_le]
  exact ⟨by linarith [le_max_left (-a) b], hb.trans (le_max_right (-a) b)⟩

-- tier: T0
theorem krawczyk_contraction_unique {θ d : ℝ} (hθ : θ < 1) (hd : 0 ≤ d) (hle : d ≤ θ * d) :
    d = 0 := by
  nlinarith

-- tier: T0
theorem krawczyk_pow_two_pos (p : ℕ) : (0 : ℝ) < (2 : ℝ) ^ p := by
  positivity

-- tier: T0
theorem krawczyk_rem_quad_cubic_le {M C L r : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    24 * M * C * L ^ 2 * r ^ 2 + 8 * C * L ^ 3 * r ^ 3 ≤
      (24 * M * C * L ^ 2 + 8 * C * L ^ 3) * r ^ 2 := by
  have _ := hM
  have _ := hr0
  have hc : 0 ≤ 8 * C * L ^ 3 := by positivity
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
  nlinarith

-- tier: T0
theorem krawczyk_edge_foot_num_alg (A B C : ℝ) :
    (B - C) * A + (A - C) * C = A * B - C ^ 2 := by
  ring

-- tier: T0
theorem krawczyk_edge_norm_gt_one_alg (A B C : ℝ) :
    A * (A + B - 2 * C) - (A * B - C ^ 2) = (A - C) ^ 2 := by
  ring

/-! ### 2. Banach–Krawczyk Existence & Uniqueness Theorem (`krawczyk_existsUnique_root`) -/

section BanachKrawczyk

/-- Continuous linear map `(Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` associated with a real `m × m` matrix. -/
noncomputable def matToCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

-- tier: T1
@[simp]
theorem matToCLM_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    matToCLM M v = M.mulVec v :=
  rfl

-- tier: T1
theorem matToCLM_one {m : ℕ} :
    matToCLM (1 : Matrix (Fin m) (Fin m) ℝ) = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext v i
  simp [Matrix.one_mulVec]

-- tier: T1
theorem matToCLM_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matToCLM (A * B) = (matToCLM A).comp (matToCLM B) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

-- tier: T1
theorem matToCLM_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  ext v i
  simp [Matrix.sub_mulVec]

-- tier: T1
/-- Closed $\ell^\infty$ ball membership characterization on `Fin m → ℝ`. -/
theorem mem_closedBall_pi_iff {m : ℕ} {xHat x : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall xHat r ↔ ∀ i : Fin m, |x i - xHat i| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

-- tier: T1
/-- Operator $\ell^\infty$ norm bound from maximum absolute row sum. -/
theorem opNorm_matToCLM_le_of_rowSum_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hrow : ∀ i : Fin m, ∑ j : Fin m, |M i j| ≤ C) :
    ‖matToCLM M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]
  intro i
  rw [matToCLM_apply, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin m, M i j * v j|
      ≤ ∑ j : Fin m, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin m, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _)
    _ = (∑ j : Fin m, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v)

-- tier: T2
/-- **Banach–Krawczyk Existence & Uniqueness Theorem**:
If $F : (\mathrm{Fin}\,m \to \mathbb{R}) \to (\mathrm{Fin}\,m \to \mathbb{R})$ has Fréchet
derivative `matToCLM (J x)` on the closed $\ell^\infty$ box $B = \overline{B}_\infty(\hat{x}, r)$
($r > 0$), and $A \in \mathbb{R}^{m \times m}$ obeys $\|A F(\hat{x})\|_\infty \le \eta$,
$\sup_{x \in B} \|I - A J(x)\|_\infty \le \theta < 1$, and $\eta + \theta r \le r$, then there
exists a unique $x^* \in B$ with $F(x^*) = 0$. -/
theorem krawczyk_existsUnique_root {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ))
    (J : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (xHat : Fin m → ℝ) {r η θ : ℝ}
    (hr : 0 < r) (hη : 0 ≤ η) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hderiv : ∀ x ∈ Metric.closedBall xHat r, HasFDerivAt F (matToCLM (J x)) x)
    (hres : ∀ i : Fin m, |(A.mulVec (F xHat)) i| ≤ η)
    (hcontr : ∀ x ∈ Metric.closedBall xHat r, ∀ i : Fin m,
      ∑ j : Fin m, |((1 : Matrix (Fin m) (Fin m) ℝ) - A * J x) i j| ≤ θ)
    (hself : η + θ * r ≤ r) :
    ∃! xStar : Fin m → ℝ, xStar ∈ Metric.closedBall xHat r ∧ F xStar = 0 := by
  let B : Set (Fin m → ℝ) := Metric.closedBall xHat r
  let K : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ x - A.mulVec (F x)
  let θnn : ℝ≥0 := ⟨θ, hθ0⟩
  have hK_deriv : ∀ x ∈ B, HasFDerivAt K (matToCLM (1 - A * J x)) x := fun x hx ↦ by
    have hAF : HasFDerivAt (fun y ↦ A.mulVec (F y)) ((matToCLM A).comp (matToCLM (J x))) x :=
      (matToCLM A).hasFDerivAt.comp x (hderiv x hx)
    have hsub := (hasFDerivAt_id x).sub hAF
    rw [← matToCLM_one, ← matToCLM_mul, ← matToCLM_sub] at hsub
    exact hsub
  have hK_lip : LipschitzOnWith θnn K B := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hK_deriv x hx).differentiableAt)
      (fun x hx ↦ ?_) (convex_closedBall xHat r)
    rw [(hK_deriv x hx).fderiv]
    exact NNReal.coe_le_coe.mp (opNorm_matToCLM_le_of_rowSum_le _ hθ0 (hcontr x hx))
  have hK_xHat : dist (K xHat) xHat ≤ η := by
    rw [dist_eq_norm]
    have hdiff : K xHat - xHat = -(A.mulVec (F xHat)) := by
      dsimp [K]; abel
    rw [hdiff, norm_neg, pi_norm_le_iff_of_nonneg hη]
    intro i
    simpa [Real.norm_eq_abs] using hres i
  have hxHat_B : xHat ∈ B := Metric.mem_closedBall_self hr.le
  have hK_maps : MapsTo K B B := fun x hx ↦ by
    show dist (K x) xHat ≤ r
    have h1 : dist (K x) (K xHat) ≤ θ * dist x xHat := hK_lip.dist_le_mul x hx xHat hxHat_B
    have h2 : dist x xHat ≤ r := hx
    have hmul : θ * dist x xHat ≤ θ * r := mul_le_mul_of_nonneg_left h2 hθ0
    have htri := dist_triangle (K x) (K xHat) xHat
    linarith
  have hK_contr : ContractingWith θnn (hK_maps.restrict K B B) := by
    refine ⟨hθ1, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact hK_lip.dist_le_mul x.1 x.2 y.1 y.2
  have hB_comp : IsComplete B := Metric.isClosed_closedBall.isComplete
  obtain ⟨xStar, hxStar_B, hxStar_fix, _, _⟩ :=
    hK_contr.exists_fixedPoint' hB_comp hK_maps hxHat_B (edist_ne_top _ _)
  -- Invertibility of `A` from `‖1 - A * J xHat‖_∞ ≤ θ < 1` on finite-dimensional `Fin m → ℝ`:
  have hAJ_inj : Function.Injective (Matrix.toLin' (A * J xHat)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_eq : v = matToCLM (1 - A * J xHat) v := by
      rw [matToCLM_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      change v = v - (Matrix.toLin' (A * J xHat)) v
      rw [hv, sub_zero]
    have hnorm_le : ‖v‖ ≤ θ * ‖v‖ := by
      calc ‖v‖ = ‖matToCLM (1 - A * J xHat) v‖ := congrArg norm hv_eq
        _ ≤ ‖matToCLM (1 - A * J xHat)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ θ * ‖v‖ := mul_le_mul_of_nonneg_right
            (opNorm_matToCLM_le_of_rowSum_le _ hθ0 (hcontr xHat hxHat_B)) (norm_nonneg v)
    exact norm_eq_zero.mp (krawczyk_contraction_unique hθ1 (norm_nonneg v) hnorm_le)
  have hAJ_surj : Function.Surjective (Matrix.toLin' (A * J xHat)) :=
    LinearMap.injective_iff_surjective.mp hAJ_inj
  have hA_surj : Function.Surjective (Matrix.toLin' A) := fun w ↦ by
    obtain ⟨u, hu⟩ := hAJ_surj w
    exact ⟨(J xHat).mulVec u, by simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hu⟩
  have hA_inj : Function.Injective (Matrix.toLin' A) :=
    LinearMap.injective_iff_surjective.mpr hA_surj
  have hA_zero_iff : ∀ v : Fin m → ℝ, A.mulVec v = 0 ↔ v = 0 := fun v ↦ by
    constructor
    · intro h
      exact hA_inj (by simpa [Matrix.toLin'_apply] using h)
    · rintro rfl; simp
  have hfix_iff : ∀ x : Fin m → ℝ, K x = x ↔ F x = 0 := fun x ↦ by
    dsimp [K]
    rw [sub_eq_self, hA_zero_iff]
  refine ⟨xStar, ⟨hxStar_B, (hfix_iff xStar).mp hxStar_fix⟩, ?_⟩
  rintro y ⟨hy_B, hy_F⟩
  have hy_fix : K y = y := (hfix_iff y).mpr hy_F
  have hd_le : dist y xStar ≤ θ * dist y xStar := by
    have h1 : dist (K y) (K xStar) ≤ θ * dist y xStar := hK_lip.dist_le_mul y hy_B xStar hxStar_B
    rwa [hy_fix, hxStar_fix] at h1
  exact dist_eq_zero.mp (krawczyk_contraction_unique hθ1 dist_nonneg hd_le)

end BanachKrawczyk

/-! ### 3. Zero-`native_decide` Fixed-Point Dyadic Interval Arithmetic (`DI`) -/

/-- Unbundled fixed-point dyadic interval `[lo / 2^p, hi / 2^p]` with zero proof fields during
kernel evaluation. -/
structure DI where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- Exact real containment `x ∈ [I.lo / 2^p, I.hi / 2^p]`, written division-free. -/
def DI.Mem (p : ℕ) (x : ℝ) (I : DI) : Prop :=
  (I.lo : ℝ) ≤ x * (2 : ℝ) ^ p ∧ x * (2 : ℝ) ^ p ≤ (I.hi : ℝ)

/-- Exact representation of elements of $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$ as `(a, b)` for
$(a + b\sqrt{5}) / 4$. -/
abbrev Q5 := ℤ × ℤ

/-- Real evaluation of `ab : Q5` as `(ab.1 + ab.2 * √5) / 4`. -/
noncomputable def q5Real (ab : Q5) : ℝ :=
  ((ab.1 : ℝ) + (ab.2 : ℝ) * Real.sqrt 5) / 4

namespace DI

/-- Zero dyadic interval. -/
def zero : DI := ⟨0, 0⟩

/-- Exact point dyadic interval `[k / 2^p, k / 2^p]`. -/
def point (k : ℤ) : DI := ⟨k, k⟩

/-- Exact integer constant `n` scaled by `scale = 2^p`. -/
def constS (scale n : ℤ) : DI := ⟨n * scale, n * scale⟩

/-- Exact integer constant `n` at precision `p`. -/
def const (p : ℕ) (n : ℤ) : DI := constS ((2 : ℤ) ^ p) n

/-- Interval negation. -/
def neg (a : DI) : DI := ⟨-a.hi, -a.lo⟩

/-- Interval addition. -/
def add (a b : DI) : DI := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval subtraction. -/
def sub (a b : DI) : DI := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Exact multiplication by an integer scalar `k`. -/
def scaleInt (k : ℤ) (a : DI) : DI :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

/-- Outward-rounded division by a positive integer `d > 0`. -/
def divPos (d : ℤ) (a : DI) : DI :=
  ⟨a.lo / d, -((-a.hi) / d)⟩

/-- Fast C++-primitive `2^s` in `ℤ` via `Int.ofNat (2 ^ s)` (O(1) kernel depth). -/
def pow2Z (s : ℕ) : ℤ :=
  Int.ofNat (2 ^ s)

/-- Check whether a dyadic interval is identically `[0, 0]`. -/
def isZero (a : DI) : Bool :=
  a.lo == 0 && a.hi == 0

/-- Check whether `a` is contained in `b` (`b.lo ≤ a.lo ∧ a.hi ≤ b.hi`). -/
def subset (a b : DI) : Bool :=
  b.lo ≤ a.lo && a.hi ≤ b.hi

/-- Outward-rounded division by `2^s`. -/
def divPow2 (s : ℕ) (a : DI) : DI :=
  divPos (pow2Z s) a

/-- Precision conversion from `pFrom` to `pTo` with outward rounding when truncating. -/
def reprec (pFrom pTo : ℕ) (a : DI) : DI :=
  if pFrom ≤ pTo then
    let sh := pow2Z (pTo - pFrom)
    ⟨a.lo * sh, a.hi * sh⟩
  else
    divPow2 (pFrom - pTo) a

/-- Outward-rounded multiplication at fixed scale `scale = 2^p`. -/
def mulS (scale : ℤ) (a b : DI) : DI :=
  let c1 := a.lo * b.lo
  let c2 := a.lo * b.hi
  let c3 := a.hi * b.lo
  let c4 := a.hi * b.hi
  let lo := min (min c1 c2) (min c3 c4)
  let hi := max (max c1 c2) (max c3 c4)
  ⟨lo / scale, -((-hi) / scale)⟩

/-- Outward-rounded multiplication at precision `p`. -/
def mul (p : ℕ) (a b : DI) : DI :=
  mulS (pow2Z p) a b

/-- Outward-rounded squaring at fixed scale `scale = 2^p`. -/
def sqS (scale : ℤ) (a : DI) : DI :=
  mulS scale a a

/-- Upper bound `max (-a.lo) a.hi` on `|x| * 2^p`. -/
def absUb (a : DI) : ℤ :=
  max (-a.lo) a.hi

/-- Symmetric interval widening by `δ ≥ 0` ULPs. -/
def widen (a : DI) (δ : ℤ) : DI :=
  ⟨a.lo - δ, a.hi + δ⟩

/-- Dyadic enclosure of `ab : Q5` from an enclosure `s5` of `√5` at precision `p`. -/
def ofQ5S (scale : ℤ) (s5 : DI) (ab : Q5) : DI :=
  divPos 4 (add (constS scale ab.1) (scaleInt ab.2 s5))

/-- 3D dot product at fixed scale `scale = 2^p`. -/
def dot3S (scale : ℤ) (u v : Fin 3 → DI) : DI :=
  add (add (mulS scale (u 0) (v 0)) (mulS scale (u 1) (v 1))) (mulS scale (u 2) (v 2))

/-- 3D vector subtraction. -/
def vsub3 (u v : Fin 3 → DI) : Fin 3 → DI
  | ⟨0, _⟩ => sub (u 0) (v 0)
  | ⟨1, _⟩ => sub (u 1) (v 1)
  | ⟨2, _⟩ => sub (u 2) (v 2)

/-- 3D vector addition. -/
def vadd3 (u v : Fin 3 → DI) : Fin 3 → DI
  | ⟨0, _⟩ => add (u 0) (v 0)
  | ⟨1, _⟩ => add (u 1) (v 1)
  | ⟨2, _⟩ => add (u 2) (v 2)

/-- 3D cross product at fixed scale `scale = 2^p`. -/
def cross3S (scale : ℤ) (u v : Fin 3 → DI) : Fin 3 → DI
  | ⟨0, _⟩ => sub (mulS scale (u 1) (v 2)) (mulS scale (u 2) (v 1))
  | ⟨1, _⟩ => sub (mulS scale (u 2) (v 0)) (mulS scale (u 0) (v 2))
  | ⟨2, _⟩ => sub (mulS scale (u 0) (v 1)) (mulS scale (u 1) (v 0))

/-- List sum of dyadic intervals. -/
def listSum : List DI → DI
  | [] => zero
  | a :: rest => add a (listSum rest)

/-- `Fin n` sum of dyadic intervals (tail-recursive via `Fin.foldl`). -/
def finSum {n : ℕ} (f : Fin n → DI) : DI :=
  Fin.foldl n (fun acc i ↦ add acc (f i)) zero

-- Soundness theorems (`tier: T1`)

-- tier: T1
theorem mem_zero (p : ℕ) : Mem p 0 zero := by
  simp [Mem, zero]

-- tier: T1
theorem mem_point (p : ℕ) (k : ℤ) : Mem p ((k : ℝ) / (2 : ℝ) ^ p) (point k) := by
  have hp : ((2 : ℝ) ^ p) ≠ 0 := (krawczyk_pow_two_pos p).ne'
  simp [Mem, point, div_mul_cancel₀ _ hp]

-- tier: T1
theorem mem_constS {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p) (n : ℤ) :
    Mem p (n : ℝ) (constS scale n) := by
  subst hscale
  simp [Mem, constS]

-- tier: T1
theorem mem_neg {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) : Mem p (-x) (neg a) := by
  rcases ha with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩ <;> simp only [neg, Int.cast_neg] <;> linarith

-- tier: T1
theorem mem_add {p : ℕ} {x y : ℝ} {a b : DI} (ha : Mem p x a) (hb : Mem p y b) :
    Mem p (x + y) (add a b) := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  refine ⟨?_, ?_⟩ <;> simp only [add, Int.cast_add] <;> linarith

-- tier: T1
theorem mem_sub {p : ℕ} {x y : ℝ} {a b : DI} (ha : Mem p x a) (hb : Mem p y b) :
    Mem p (x - y) (sub a b) := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  refine ⟨?_, ?_⟩ <;> simp only [sub, Int.cast_sub] <;> linarith

-- tier: T1
theorem mem_scaleInt {p : ℕ} {x : ℝ} {a : DI} (k : ℤ) (ha : Mem p x a) :
    Mem p ((k : ℝ) * x) (scaleInt k a) := by
  rcases ha with ⟨h1, h2⟩
  unfold scaleInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul, mul_assoc]
    · exact mul_le_mul_of_nonneg_left h1 hkR
    · exact mul_le_mul_of_nonneg_left h2 hkR
  · have hkR : (k : ℝ) ≤ 0 := by
      have : k ≤ 0 := by omega
      exact_mod_cast this
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul, mul_assoc]
    · exact mul_le_mul_of_nonpos_left h2 hkR
    · exact mul_le_mul_of_nonpos_left h1 hkR

-- tier: T1
theorem mem_divPos {p : ℕ} {x : ℝ} {a : DI} {d : ℤ} (hd : 0 < d) (ha : Mem p x a) :
    Mem p (x / (d : ℝ)) (divPos d a) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hlo : ((a.lo / d : ℤ) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := by
    exact_mod_cast krawczyk_int_ediv_mul_le a.lo d hd
  have hhi : (a.hi : ℝ) ≤ ((-((-a.hi) / d) : ℤ) : ℝ) * (d : ℝ) := by
    exact_mod_cast krawczyk_int_le_cdiv_mul a.hi d hd
  rcases ha with ⟨h1, h2⟩
  have hrew : x / (d : ℝ) * (2 : ℝ) ^ p * (d : ℝ) = x * (2 : ℝ) ^ p := by
    field_simp [hdR.ne']
  refine ⟨?_, ?_⟩
  · dsimp [divPos]
    nlinarith
  · dsimp [divPos]
    nlinarith

-- tier: T1
theorem pow2Z_eq (s : ℕ) : pow2Z s = (2 : ℤ) ^ s := by
  simp [pow2Z]

-- tier: T1
theorem mem_eq_zero_of_isZero {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) (hz : a.isZero = true) :
    x = 0 := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at hz
  rcases ha with ⟨h1, h2⟩
  rw [hz.1, Int.cast_zero] at h1
  rw [hz.2, Int.cast_zero] at h2
  have hmul : x * (2 : ℝ) ^ p = 0 := le_antisymm h2 h1
  exact (mul_eq_zero.mp hmul).resolve_right (krawczyk_pow_two_pos p).ne'

-- tier: T1
theorem mem_of_subset {p : ℕ} {x : ℝ} {a b : DI} (ha : Mem p x a) (hs : a.subset b = true) :
    Mem p x b := by
  simp only [subset, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases ha with ⟨h1, h2⟩
  have hlo : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hs.1
  have hhi : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast hs.2
  exact ⟨hlo.trans h1, h2.trans hhi⟩

-- tier: T1
theorem mem_divPow2 {p : ℕ} (s : ℕ) {x : ℝ} {a : DI} (ha : Mem p x a) :
    Mem p (x / (2 : ℝ) ^ s) (divPow2 s a) := by
  have h := mem_divPos (d := (2 : ℤ) ^ s) (by positivity) ha
  simpa [divPow2, pow2Z_eq] using h

-- tier: T1
theorem mem_reprec {pFrom pTo : ℕ} {x : ℝ} {a : DI} (ha : Mem pFrom x a) :
    Mem pTo x (reprec pFrom pTo a) := by
  unfold reprec
  split_ifs with hle
  · rcases ha with ⟨h1, h2⟩
    have hpow : (2 : ℝ) ^ pTo = (2 : ℝ) ^ pFrom * (2 : ℝ) ^ (pTo - pFrom) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (pTo - pFrom) := by positivity
    refine ⟨?_, ?_⟩ <;> simp only [pow2Z_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    · rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hpos
    · rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hpos
  · have hlt : pTo ≤ pFrom := by omega
    have h := mem_divPow2 (pFrom - pTo) ha
    rcases h with ⟨h1, h2⟩
    have hpow : x / (2 : ℝ) ^ (pFrom - pTo) * (2 : ℝ) ^ pFrom = x * (2 : ℝ) ^ pTo := by
      have hp : (2 : ℝ) ^ pFrom = (2 : ℝ) ^ pTo * (2 : ℝ) ^ (pFrom - pTo) := by
        rw [← pow_add, Nat.add_sub_of_le hlt]
      have hne : (2 : ℝ) ^ (pFrom - pTo) ≠ 0 := (krawczyk_pow_two_pos _).ne'
      rw [hp]
      field_simp [hne]
    rw [hpow] at h1 h2
    exact ⟨h1, h2⟩

-- tier: T1
theorem mem_mulS {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {x y : ℝ} {a b : DI} (ha : Mem p x a) (hb : Mem p y b) :
    Mem p (x * y) (mulS scale a b) := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  set X := x * (2 : ℝ) ^ p
  set Y := y * (2 : ℝ) ^ p
  have hXY_lo : ((min (min (a.lo * b.lo) (a.lo * b.hi))
      (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) ≤ X * Y := by
    push_cast
    rcases le_total 0 X with hX | hX
    · rcases le_total 0 (b.lo : ℝ) with hb0 | hb0
      · have h1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ X * (b.lo : ℝ) := mul_le_mul_of_nonneg_right ha1 hb0
        have h2 : X * (b.lo : ℝ) ≤ X * Y := mul_le_mul_of_nonneg_left hb1 hX
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h1.trans h2)
      · have h1 : (a.hi : ℝ) * (b.lo : ℝ) ≤ X * (b.lo : ℝ) := mul_le_mul_of_nonpos_right ha2 hb0
        have h2 : X * (b.lo : ℝ) ≤ X * Y := mul_le_mul_of_nonneg_left hb1 hX
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h1.trans h2)
    · rcases le_total 0 (b.hi : ℝ) with hb0 | hb0
      · have h1 : (a.lo : ℝ) * (b.hi : ℝ) ≤ X * (b.hi : ℝ) := mul_le_mul_of_nonneg_right ha1 hb0
        have h2 : X * (b.hi : ℝ) ≤ X * Y := mul_le_mul_of_nonpos_left hb2 hX
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h1.trans h2)
      · have h1 : (a.hi : ℝ) * (b.hi : ℝ) ≤ X * (b.hi : ℝ) := mul_le_mul_of_nonpos_right ha2 hb0
        have h2 : X * (b.hi : ℝ) ≤ X * Y := mul_le_mul_of_nonpos_left hb2 hX
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h1.trans h2)
  have hXY_hi : X * Y ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi))
      (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) := by
    push_cast
    rcases le_total 0 X with hX | hX
    · rcases le_total 0 (b.hi : ℝ) with hb0 | hb0
      · have h1 : X * Y ≤ X * (b.hi : ℝ) := mul_le_mul_of_nonneg_left hb2 hX
        have h2 : X * (b.hi : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := mul_le_mul_of_nonneg_right ha2 hb0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h1 : X * Y ≤ X * (b.hi : ℝ) := mul_le_mul_of_nonneg_left hb2 hX
        have h2 : X * (b.hi : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := mul_le_mul_of_nonpos_right ha1 hb0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rcases le_total 0 (b.lo : ℝ) with hb0 | hb0
      · have h1 : X * Y ≤ X * (b.lo : ℝ) := mul_le_mul_of_nonpos_left hb1 hX
        have h2 : X * (b.lo : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := mul_le_mul_of_nonneg_right ha2 hb0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h1 : X * Y ≤ X * (b.lo : ℝ) := mul_le_mul_of_nonpos_left hb1 hX
        have h2 : X * (b.lo : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := mul_le_mul_of_nonpos_right ha1 hb0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hsc_pos : (0 : ℤ) < scale := by rw [hscale]; positivity
  have hsc_posR : (0 : ℝ) < (2 : ℝ) ^ p := krawczyk_pow_two_pos p
  have hsc_cast : (scale : ℝ) = (2 : ℝ) ^ p := by rw [hscale]; norm_cast
  have hXY_eq : X * Y = (x * y * (2 : ℝ) ^ p) * (2 : ℝ) ^ p := by dsimp [X, Y]; ring
  set loI := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set hiI := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hdiv_lo : ((loI / scale : ℤ) : ℝ) * (2 : ℝ) ^ p ≤ (loI : ℝ) := by
    rw [← hsc_cast]; exact_mod_cast krawczyk_int_ediv_mul_le loI scale hsc_pos
  have hdiv_hi : (hiI : ℝ) ≤ ((-((-hiI) / scale) : ℤ) : ℝ) * (2 : ℝ) ^ p := by
    rw [← hsc_cast]; exact_mod_cast krawczyk_int_le_cdiv_mul hiI scale hsc_pos
  refine ⟨?_, ?_⟩
  · change ((loI / scale : ℤ) : ℝ) ≤ x * y * (2 : ℝ) ^ p
    nlinarith
  · change x * y * (2 : ℝ) ^ p ≤ ((-((-hiI) / scale) : ℤ) : ℝ)
    nlinarith

-- tier: T1
theorem mem_mul {p : ℕ} {x y : ℝ} {a b : DI} (ha : Mem p x a) (hb : Mem p y b) :
    Mem p (x * y) (mul p a b) :=
  mem_mulS (pow2Z_eq p) ha hb

-- tier: T1
theorem mem_sqS {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {x : ℝ} {a : DI} (ha : Mem p x a) :
    Mem p (x ^ 2) (sqS scale a) := by
  rw [sq]; exact mem_mulS hscale ha ha

-- tier: T1
theorem abs_le_absUb {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) :
    |x| * (2 : ℝ) ^ p ≤ (a.absUb : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ p := krawczyk_pow_two_pos p
  have hrew : |x| * (2 : ℝ) ^ p = |x * (2 : ℝ) ^ p| := by
    rw [abs_mul, abs_of_pos hpos]
  rw [hrew]
  have h := krawczyk_abs_le_max_neg_self ha.1 ha.2
  simpa [absUb] using h

-- tier: T1
theorem mem_widen {p : ℕ} {x y : ℝ} {a : DI} {δ : ℤ}
    (ha : Mem p x a) (hdiff : |y - x| * (2 : ℝ) ^ p ≤ (δ : ℝ)) :
    Mem p y (widen a δ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ p := krawczyk_pow_two_pos p
  have habs : |(y - x) * (2 : ℝ) ^ p| ≤ (δ : ℝ) := by
    rwa [abs_mul, abs_of_pos hpos]
  rcases abs_le.mp habs with ⟨hd1, hd2⟩
  rcases ha with ⟨ha1, ha2⟩
  refine ⟨?_, ?_⟩ <;> simp only [widen, Int.cast_sub, Int.cast_add] <;> linarith

-- tier: T1
theorem mem_sqrt5_of_sq {p : ℕ} {lo hi : ℤ}
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo * lo ≤ 5 * (2 : ℤ) ^ (2 * p))
    (hhi : 5 * (2 : ℤ) ^ (2 * p) ≤ hi * hi) :
    Mem p (Real.sqrt 5) ⟨lo, hi⟩ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ p := krawczyk_pow_two_pos p
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have hsq5 : (Real.sqrt 5 * (2 : ℝ) ^ p) ^ 2 = 5 * (2 : ℝ) ^ (2 * p) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), ← pow_mul, mul_comm p 2]
  have hloR_sq : (lo : ℝ) ^ 2 ≤ (Real.sqrt 5 * (2 : ℝ) ^ p) ^ 2 := by
    rw [hsq5, sq]
    exact_mod_cast hlo
  have hhiR_sq : (Real.sqrt 5 * (2 : ℝ) ^ p) ^ 2 ≤ (hi : ℝ) ^ 2 := by
    rw [hsq5, sq]
    exact_mod_cast hhi
  have hs5_nn : (0 : ℝ) ≤ Real.sqrt 5 * (2 : ℝ) ^ p := by positivity
  exact ⟨(sq_le_sq₀ hloR hs5_nn).mp hloR_sq, (sq_le_sq₀ hs5_nn hhiR).mp hhiR_sq⟩

-- tier: T1
theorem mem_sqrt_of_sq {p : ℕ} {x : ℝ} {lo hi : ℤ} (hx : 0 ≤ x)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : (lo : ℝ) ^ 2 ≤ x * ((2 : ℝ) ^ p) ^ 2)
    (hhi : x * ((2 : ℝ) ^ p) ^ 2 ≤ (hi : ℝ) ^ 2) :
    Mem p (Real.sqrt x) ⟨lo, hi⟩ := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have hsq : (Real.sqrt x * (2 : ℝ) ^ p) ^ 2 = x * ((2 : ℝ) ^ p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx]
  have hnn : (0 : ℝ) ≤ Real.sqrt x * (2 : ℝ) ^ p := by positivity
  exact ⟨(sq_le_sq₀ hloR hnn).mp (by rwa [hsq]), (sq_le_sq₀ hnn hhiR).mp (by rwa [hsq])⟩

-- tier: T1
theorem mem_ofQ5S {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : Mem p (Real.sqrt 5) s5) (ab : Q5) :
    Mem p (q5Real ab) (ofQ5S scale s5 ab) := by
  unfold q5Real ofQ5S
  have h1 := mem_add (mem_constS hscale ab.1) (mem_scaleInt ab.2 hs5)
  have h2 := mem_divPos (d := 4) (by decide) h1
  simpa using h2

-- tier: T1
theorem mem_dot3S {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {u v : Fin 3 → ℝ} {ui vi : Fin 3 → DI}
    (hu : ∀ c : Fin 3, Mem p (u c) (ui c)) (hv : ∀ c : Fin 3, Mem p (v c) (vi c)) :
    Mem p (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) (dot3S scale ui vi) :=
  mem_add (mem_add (mem_mulS hscale (hu 0) (hv 0)) (mem_mulS hscale (hu 1) (hv 1)))
    (mem_mulS hscale (hu 2) (hv 2))

-- tier: T1
theorem mem_vsub3 {p : ℕ} {u v : Fin 3 → ℝ} {ui vi : Fin 3 → DI}
    (hu : ∀ c : Fin 3, Mem p (u c) (ui c)) (hv : ∀ c : Fin 3, Mem p (v c) (vi c)) :
    ∀ c : Fin 3, Mem p (u c - v c) (vsub3 ui vi c) := fun c ↦ by
  fin_cases c <;> exact mem_sub (hu _) (hv _)

-- tier: T1
theorem mem_vadd3 {p : ℕ} {u v : Fin 3 → ℝ} {ui vi : Fin 3 → DI}
    (hu : ∀ c : Fin 3, Mem p (u c) (ui c)) (hv : ∀ c : Fin 3, Mem p (v c) (vi c)) :
    ∀ c : Fin 3, Mem p (u c + v c) (vadd3 ui vi c) := fun c ↦ by
  fin_cases c <;> exact mem_add (hu _) (hv _)

-- tier: T1
theorem mem_cross3S {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {u v : Fin 3 → ℝ} {ui vi : Fin 3 → DI}
    (hu : ∀ c : Fin 3, Mem p (u c) (ui c)) (hv : ∀ c : Fin 3, Mem p (v c) (vi c)) :
    ∀ c : Fin 3,
      Mem p (match c.1 with
        | 0 => u 1 * v 2 - u 2 * v 1
        | 1 => u 2 * v 0 - u 0 * v 2
        | _ => u 0 * v 1 - u 1 * v 0) (cross3S scale ui vi c) := fun c ↦ by
  fin_cases c
  · exact mem_sub (mem_mulS hscale (hu 1) (hv 2)) (mem_mulS hscale (hu 2) (hv 1))
  · exact mem_sub (mem_mulS hscale (hu 2) (hv 0)) (mem_mulS hscale (hu 0) (hv 2))
  · exact mem_sub (mem_mulS hscale (hu 0) (hv 1)) (mem_mulS hscale (hu 1) (hv 0))

-- tier: T1
theorem mem_listSum {α : Type*} {p : ℕ} (L : List α) (fR : α → ℝ) (fI : α → DI)
    (hf : ∀ a ∈ L, Mem p (fR a) (fI a)) :
    Mem p (L.map fR).sum (listSum (L.map fI)) := by
  induction L with
  | nil => exact mem_zero p
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, listSum]
    exact mem_add (hf a (by simp)) (ih fun b hb ↦ hf b (by simp [hb]))

-- tier: T1
theorem mem_finSum {n p : ℕ} (fR : Fin n → ℝ) (fI : Fin n → DI)
    (hf : ∀ i : Fin n, Mem p (fR i) (fI i)) :
    Mem p (∑ i : Fin n, fR i) (finSum fI) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, finSum, Fin.foldl_zero]
    exact mem_zero p
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, finSum, Fin.foldl_succ_last]
    exact mem_add (ih (fun i ↦ fR i.castSucc) (fun i ↦ fI i.castSucc) (fun i ↦ hf i.castSucc))
      (hf (Fin.last k))

-- tier: T1
theorem pos_of_lo_pos {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) (hlo : 0 < a.lo) :
    0 < x := by
  have h1 : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hlo
  have h2 : (0 : ℝ) < x * (2 : ℝ) ^ p := lt_of_lt_of_le h1 ha.1
  exact pos_of_mul_pos_left h2 (krawczyk_pow_two_pos p).le

-- tier: T1
theorem lt_of_sub_lo_pos {p : ℕ} {x y : ℝ} {a b : DI}
    (ha : Mem p x a) (hb : Mem p y b) (hlo : 0 < (sub b a).lo) :
    x < y := by
  have hsub := pos_of_lo_pos (mem_sub hb ha) hlo
  linarith

-- tier: T1
theorem le_div_of_hi_le {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) :
    x ≤ (a.hi : ℝ) / (2 : ℝ) ^ p :=
  (le_div_iff₀ (krawczyk_pow_two_pos p)).mpr ha.2

-- tier: T1
theorem div_le_of_lo_le {p : ℕ} {x : ℝ} {a : DI} (ha : Mem p x a) :
    (a.lo : ℝ) / (2 : ℝ) ^ p ≤ x :=
  (div_le_iff₀ (krawczyk_pow_two_pos p)).mpr ha.1

end DI

/-! ### 4. Generic Linear-Parameterized Quartic Edge-Tangency System (`EdgeSpec d`) -/

section EdgeSystem

/-- Sparse linear parameterization of a 3D vertex as a sum of `x p.1 * q5Real (p.2 c)`. -/
abbrev VecSpec (d : ℕ) := List (Fin d × (Fin 3 → Q5))

/-- Edge specification `(vaSpec, vbSpec)` of two linearly parameterized 3D vertices. -/
abbrev EdgeSpec (d : ℕ) := VecSpec d × VecSpec d

/-- 3D Euclidean inner product on `Fin 3 → ℝ`. -/
def dot3R (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 3D Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def norm3R (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3R u u)

-- tier: T1
theorem dot3R_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3R u u := by
  unfold dot3R
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

-- tier: T1
theorem norm3R_nonneg (u : Fin 3 → ℝ) : 0 ≤ norm3R u :=
  Real.sqrt_nonneg _

-- tier: T1
theorem norm3R_sq (u : Fin 3 → ℝ) : norm3R u ^ 2 = dot3R u u :=
  Real.sq_sqrt (dot3R_self_nonneg u)

-- tier: T1
theorem abs_dot3R_le (u v : Fin 3 → ℝ) : |dot3R u v| ≤ norm3R u * norm3R v := by
  have hlag : dot3R u u * dot3R v v - dot3R u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 := by
    unfold dot3R; ring
  have hsq : |dot3R u v| ^ 2 ≤ (norm3R u * norm3R v) ^ 2 := by
    rw [sq_abs, mul_pow, norm3R_sq, norm3R_sq]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2)]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm3R_nonneg u) (norm3R_nonneg v))).mp hsq

-- tier: T1
theorem norm3R_add_le (u v : Fin 3 → ℝ) :
    norm3R (fun c ↦ u c + v c) ≤ norm3R u + norm3R v := by
  have hcs : dot3R u v ≤ norm3R u * norm3R v := (le_abs_self _).trans (abs_dot3R_le u v)
  have hsq : norm3R (fun c ↦ u c + v c) ^ 2 ≤ (norm3R u + norm3R v) ^ 2 := by
    rw [norm3R_sq, add_sq, norm3R_sq, norm3R_sq]
    have hexp : dot3R (fun c ↦ u c + v c) (fun c ↦ u c + v c) =
        dot3R u u + 2 * dot3R u v + dot3R v v := by unfold dot3R; ring
    linarith
  exact (sq_le_sq₀ (norm3R_nonneg _) (add_nonneg (norm3R_nonneg u) (norm3R_nonneg v))).mp hsq

-- tier: T1
theorem norm3R_smul (a : ℝ) (u : Fin 3 → ℝ) :
    norm3R (fun c ↦ a * u c) = |a| * norm3R u := by
  have hsq : norm3R (fun c ↦ a * u c) ^ 2 = (|a| * norm3R u) ^ 2 := by
    rw [norm3R_sq, mul_pow, sq_abs, norm3R_sq]
    unfold dot3R; ring
  exact (sq_eq_sq₀ (norm3R_nonneg _) (mul_nonneg (abs_nonneg a) (norm3R_nonneg u))).mp hsq

-- tier: T1
theorem norm3R_zero : norm3R (fun _ ↦ 0) = 0 := by
  simp [norm3R, dot3R]

/-- Real 3D vertex evaluation for `vs : VecSpec d` at parameter `x : Fin d → ℝ`. -/
noncomputable def evalVecReal {d : ℕ} (vs : VecSpec d) (x : Fin d → ℝ) (c : Fin 3) : ℝ :=
  (vs.map fun p ↦ x p.1 * q5Real (p.2 c)).sum

/-- Constant partial derivative of `evalVecReal vs` with respect to parameter `j : Fin d`. -/
noncomputable def evalVecDerivReal {d : ℕ} (vs : VecSpec d) (j : Fin d) (c : Fin 3) : ℝ :=
  (vs.map fun p ↦ if p.1 = j then q5Real (p.2 c) else 0).sum

-- tier: T1
theorem evalVecReal_add {d : ℕ} (vs : VecSpec d) (x δ : Fin d → ℝ) (c : Fin 3) :
    evalVecReal vs (x + δ) c = evalVecReal vs x c + evalVecReal vs δ c := by
  induction vs with
  | nil => simp [evalVecReal]
  | cons p rest ih =>
    simp only [evalVecReal, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    linarith [add_mul (x p.1) (δ p.1) (q5Real (p.2 c))]

-- tier: T1
theorem evalVecReal_eq_sum_deriv {d : ℕ} (vs : VecSpec d) (δ : Fin d → ℝ) (c : Fin 3) :
    evalVecReal vs δ c = ∑ q : Fin d, δ q * evalVecDerivReal vs q c := by
  induction vs with
  | nil => simp [evalVecReal, evalVecDerivReal]
  | cons p rest ih =>
    simp only [evalVecReal, evalVecDerivReal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hsplit : ∑ q : Fin d, δ q *
        ((if p.1 = q then q5Real (p.2 c) else 0) +
          (rest.map (fun r ↦ if r.1 = q then q5Real (r.2 c) else 0)).sum) =
        (∑ q : Fin d, if p.1 = q then δ q * q5Real (p.2 c) else 0) +
        ∑ q : Fin d, δ q * (rest.map (fun r ↦ if r.1 = q then q5Real (r.2 c) else 0)).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]
    have hsingle : (∑ q : Fin d, if p.1 = q then δ q * q5Real (p.2 c) else 0) =
        δ p.1 * q5Real (p.2 c) := by
      simp
    rw [hsingle]

-- tier: T1
theorem evalVecDerivReal_eq_zero_of_not_mem {d : ℕ} (vs : VecSpec d) (j : Fin d)
    (hnot : ∀ p ∈ vs, p.1 ≠ j) (c : Fin 3) :
    evalVecDerivReal vs j c = 0 := by
  induction vs with
  | nil => simp [evalVecDerivReal]
  | cons p rest ih =>
    simp only [evalVecDerivReal, List.map_cons, List.sum_cons]
    have hp : p.1 ≠ j := hnot p (by simp)
    rw [ite_eq_right hp, zero_add]
    exact ih fun q hq ↦ hnot q (by simp [hq])

-- tier: T1
theorem norm3R_evalVecReal_le {d : ℕ} (vs : VecSpec d) (δ : Fin d → ℝ) {C r : ℝ}
    (_hC : 0 ≤ C) (hr : 0 ≤ r)
    (hcols : ∀ p ∈ vs, norm3R (fun c ↦ q5Real (p.2 c)) ≤ C)
    (hδ : ∀ q : Fin d, |δ q| ≤ r) :
    norm3R (evalVecReal vs δ) ≤ (vs.length : ℝ) * C * r := by
  induction vs with
  | nil =>
    have h0 : evalVecReal ([] : VecSpec d) δ = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0, norm3R_zero]
    simp
  | cons p rest ih =>
    have hp_le : norm3R (fun c ↦ q5Real (p.2 c)) ≤ C := hcols p (by simp)
    have hrest_le := ih fun q hq ↦ hcols q (by simp [hq])
    have heq : evalVecReal (p :: rest) δ =
        fun c ↦ (δ p.1 * q5Real (p.2 c)) + evalVecReal rest δ c := by
      funext c; simp [evalVecReal]
    rw [heq]
    have h1 := norm3R_add_le (fun c ↦ δ p.1 * q5Real (p.2 c)) (evalVecReal rest δ)
    have h2 : norm3R (fun c ↦ δ p.1 * q5Real (p.2 c)) ≤ C * r := by
      rw [norm3R_smul]
      calc |δ p.1| * norm3R (fun c ↦ q5Real (p.2 c))
          ≤ r * C := mul_le_mul (hδ p.1) hp_le (norm3R_nonneg _) hr
        _ = C * r := mul_comm r C
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

-- tier: T1
theorem norm3R_evalVecDerivReal_le {d : ℕ} (vs : VecSpec d) (j : Fin d) {C : ℝ}
    (hC : 0 ≤ C) (hnodup : (vs.map Prod.fst).Nodup)
    (hcols : ∀ p ∈ vs, norm3R (fun c ↦ q5Real (p.2 c)) ≤ C) :
    norm3R (evalVecDerivReal vs j) ≤ C := by
  induction vs with
  | nil =>
    have h0 : evalVecDerivReal ([] : VecSpec d) j = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0, norm3R_zero]
    exact hC
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases hnodup with ⟨hp_not, hrest_nodup⟩
    by_cases hpj : p.1 = j
    · have hrest0 : ∀ c : Fin 3, evalVecDerivReal rest j c = 0 := fun c ↦
        evalVecDerivReal_eq_zero_of_not_mem rest j
          (fun q hq hqj ↦ hp_not ⟨q, hq, hqj.trans hpj.symm⟩) c
      have heq : evalVecDerivReal (p :: rest) j = fun c ↦ q5Real (p.2 c) := by
        funext c
        change (if p.1 = j then q5Real (p.2 c) else 0) + evalVecDerivReal rest j c = _
        rw [ite_eq_left hpj, hrest0 c, add_zero]
      rw [heq]
      exact hcols p (by simp)
    · have heq : evalVecDerivReal (p :: rest) j = evalVecDerivReal rest j := by
        funext c; simp [evalVecDerivReal, hpj]
      rw [heq]
      exact ih hrest_nodup (fun q hq ↦ hcols q (by simp [hq]))

/-- Quartic unit-sphere edge-tangency polynomial
$F_e(v_a, v_b) = \|v_a\|^2 \|v_b\|^2 - \langle v_a, v_b \rangle^2 - \|v_b - v_a\|^2$. -/
def edgeEqReal (va vb : Fin 3 → ℝ) : ℝ :=
  dot3R va va * dot3R vb vb - dot3R va vb ^ 2 -
    dot3R (fun c ↦ vb c - va c) (fun c ↦ vb c - va c)

/-- Gradient of `edgeEqReal` with respect to `va`. -/
def edgeGradA (va vb : Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  2 * (dot3R vb vb * va c - dot3R va vb * vb c + (vb c - va c))

/-- Gradient of `edgeEqReal` with respect to `vb`. -/
def edgeGradB (va vb : Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  2 * (dot3R va va * vb c - dot3R va vb * va c - (vb c - va c))

/-- Quartic edge-tangency system `F : (Fin d → ℝ) → (Fin d → ℝ)`. -/
noncomputable def edgeSystemF {d : ℕ} (edges : Fin d → EdgeSpec d) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun e ↦ edgeEqReal (evalVecReal (edges e).1 x) (evalVecReal (edges e).2 x)

/-- Exact Jacobian matrix `J(x)` of `edgeSystemF edges`. -/
noncomputable def edgeSystemJ {d : ℕ} (edges : Fin d → EdgeSpec d) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun e j ↦
    let va := evalVecReal (edges e).1 x
    let vb := evalVecReal (edges e).2 x
    dot3R (edgeGradA va vb) (evalVecDerivReal (edges e).1 j) +
      dot3R (edgeGradB va vb) (evalVecDerivReal (edges e).2 j)

/-- Single second-derivative bilinear term of `edgeEqReal` along `(dva_p, dvb_p)` and
`(dva_q, dvb_q)`. -/
def edgeHessTerm (va vb dva_p dvb_p dva_q dvb_q : Fin 3 → ℝ) : ℝ :=
  let dnb2_q := 2 * dot3R vb dvb_q
  let dna2_q := 2 * dot3R va dva_q
  let dab_q := dot3R dva_q vb + dot3R va dvb_q
  let t1 := 2 * (dnb2_q * dot3R va dva_p + dot3R vb vb * dot3R dva_q dva_p -
      dab_q * dot3R vb dva_p - dot3R va vb * dot3R dvb_q dva_p +
      dot3R (fun c ↦ dvb_q c - dva_q c) dva_p)
  let t2 := 2 * (dna2_q * dot3R vb dvb_p + dot3R va va * dot3R dvb_q dvb_p -
      dab_q * dot3R va dvb_p - dot3R va vb * dot3R dva_q dvb_p -
      dot3R (fun c ↦ dvb_q c - dva_q c) dvb_p)
  t1 + t2

/-- Exact Hessian entry `∂²F_e / (∂x_j ∂x_q)` of `edgeSystemF edges`. -/
noncomputable def edgeSystemH {d : ℕ} (edges : Fin d → EdgeSpec d) (x : Fin d → ℝ)
    (e j q : Fin d) : ℝ :=
  edgeHessTerm (evalVecReal (edges e).1 x) (evalVecReal (edges e).2 x)
    (evalVecDerivReal (edges e).1 j) (evalVecDerivReal (edges e).2 j)
    (evalVecDerivReal (edges e).1 q) (evalVecDerivReal (edges e).2 q)

/-- Quadratic + cubic remainder term `J_{e,j}(xHat + δ) - J_{e,j}(xHat) - ∑_q H_{e,j,q}(xHat) δ_q`.
-/
def edgeQuadCubicRem (u v du dv cap cbp : Fin 3 → ℝ) : ℝ :=
  2 * ((dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
        dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap) +
      (dot3R dv dv * dot3R du cap - dot3R du dv * dot3R dv cap)) +
  2 * ((dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
        dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp) +
      (dot3R du du * dot3R dv cbp - dot3R du dv * dot3R du cbp))

/-- Remainder matrix entry `Q_{e,j}(xHat, δ)` of `edgeSystemJ`. -/
noncomputable def edgeSystemQ {d : ℕ} (edges : Fin d → EdgeSpec d)
    (xHat δ : Fin d → ℝ) (e j : Fin d) : ℝ :=
  edgeQuadCubicRem (evalVecReal (edges e).1 xHat) (evalVecReal (edges e).2 xHat)
    (evalVecReal (edges e).1 δ) (evalVecReal (edges e).2 δ)
    (evalVecDerivReal (edges e).1 j) (evalVecDerivReal (edges e).2 j)

/-- Exact algebraic expansion of `edgeGradA`/`edgeGradB` increment into linear + quadratic + cubic
parts. -/
-- tier: T1
theorem edgeGrad_taylor_identity (u v du dv cap cbp : Fin 3 → ℝ) :
    (dot3R (edgeGradA (fun c ↦ u c + du c) (fun c ↦ v c + dv c)) cap +
      dot3R (edgeGradB (fun c ↦ u c + du c) (fun c ↦ v c + dv c)) cbp) -
    (dot3R (edgeGradA u v) cap + dot3R (edgeGradB u v) cbp) =
    edgeHessTerm u v cap cbp du dv + edgeQuadCubicRem u v du dv cap cbp := by
  unfold edgeGradA edgeGradB edgeHessTerm edgeQuadCubicRem
  simp only [dot3R]
  ring

-- tier: T1
/-- Linearity of `edgeHessTerm` in its `(dva_q, dvb_q)` perturbation slot. -/
theorem edgeHessTerm_sum_pert {d : ℕ} (u v cap cbp : Fin 3 → ℝ)
    (δ : Fin d → ℝ) (da db : Fin d → Fin 3 → ℝ) :
    edgeHessTerm u v cap cbp
        (fun c ↦ ∑ q : Fin d, δ q * da q c) (fun c ↦ ∑ q : Fin d, δ q * db q c) =
      ∑ q : Fin d, δ q * edgeHessTerm u v cap cbp (da q) (db q) := by
  have hdot_r : ∀ (w : Fin 3 → ℝ) (g : Fin d → Fin 3 → ℝ),
      dot3R w (fun c ↦ ∑ q : Fin d, δ q * g q c) = ∑ q : Fin d, δ q * dot3R w (g q) := by
    intro w g
    unfold dot3R
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hdot_l : ∀ (g : Fin d → Fin 3 → ℝ) (w : Fin 3 → ℝ),
      dot3R (fun c ↦ ∑ q : Fin d, δ q * g q c) w = ∑ q : Fin d, δ q * dot3R (g q) w := by
    intro g w
    unfold dot3R
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hsub_r : (fun c ↦ (∑ q : Fin d, δ q * db q c) - (∑ q : Fin d, δ q * da q c)) =
      fun c ↦ ∑ q : Fin d, δ q * (db q c - da q c) := by
    funext c
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  unfold edgeHessTerm
  rw [hsub_r, hdot_r v db, hdot_r u da, hdot_l da v, hdot_r u db, hdot_l da cap, hdot_l db cap,
    hdot_l (fun q c ↦ db q c - da q c) cap, hdot_l db cbp, hdot_l da cbp,
    hdot_l (fun q c ↦ db q c - da q c) cbp]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

-- tier: T1
/-- Exact Jacobian Taylor decomposition `J(xHat + δ) - J(xHat) = H(xHat)·δ + Q(xHat, δ)`. -/
theorem edgeSystemJ_taylor_decomp {d : ℕ} (edges : Fin d → EdgeSpec d)
    (xHat δ : Fin d → ℝ) (e j : Fin d) :
    edgeSystemJ edges (xHat + δ) e j - edgeSystemJ edges xHat e j =
      (∑ q : Fin d, edgeSystemH edges xHat e j q * δ q) + edgeSystemQ edges xHat δ e j := by
  have hva : evalVecReal (edges e).1 (xHat + δ) =
      fun c ↦ evalVecReal (edges e).1 xHat c + evalVecReal (edges e).1 δ c :=
    funext fun c ↦ evalVecReal_add (edges e).1 xHat δ c
  have hvb : evalVecReal (edges e).2 (xHat + δ) =
      fun c ↦ evalVecReal (edges e).2 xHat c + evalVecReal (edges e).2 δ c :=
    funext fun c ↦ evalVecReal_add (edges e).2 xHat δ c
  have hda : evalVecReal (edges e).1 δ =
      fun c ↦ ∑ q : Fin d, δ q * evalVecDerivReal (edges e).1 q c :=
    funext fun c ↦ evalVecReal_eq_sum_deriv (edges e).1 δ c
  have hdb : evalVecReal (edges e).2 δ =
      fun c ↦ ∑ q : Fin d, δ q * evalVecDerivReal (edges e).2 q c :=
    funext fun c ↦ evalVecReal_eq_sum_deriv (edges e).2 δ c
  unfold edgeSystemJ edgeSystemH edgeSystemQ
  dsimp only
  rw [hva, hvb, edgeGrad_taylor_identity]
  congr 1
  rw [hda, hdb, edgeHessTerm_sum_pert]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

-- tier: T1
/-- Uniform Cauchy–Schwarz bound on the quadratic + cubic remainder `edgeQuadCubicRem`. -/
theorem abs_edgeQuadCubicRem_le {u v du dv cap cbp : Fin 3 → ℝ} {M C L r : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : norm3R u ≤ M) (hv : norm3R v ≤ M)
    (hdu : norm3R du ≤ L * r) (hdv : norm3R dv ≤ L * r)
    (hcap : norm3R cap ≤ C) (hcbp : norm3R cbp ≤ C) :
    |edgeQuadCubicRem u v du dv cap cbp| ≤ (24 * M * C * L ^ 2 + 8 * C * L ^ 3) * r ^ 2 := by
  have hLr : 0 ≤ L * r := mul_nonneg hL hr0
  have hdot_le : ∀ {x y : Fin 3 → ℝ} {bx by_ : ℝ},
      0 ≤ bx → 0 ≤ by_ → norm3R x ≤ bx → norm3R y ≤ by_ → |dot3R x y| ≤ bx * by_ :=
    fun {x y bx by_} hbx _ hx hy ↦
      (abs_dot3R_le x y).trans (mul_le_mul hx hy (norm3R_nonneg y) hbx)
  have hdv2 : |dot3R dv dv| ≤ (L * r) ^ 2 := by
    rw [sq]; exact hdot_le hLr hLr hdv hdv
  have hdu2 : |dot3R du du| ≤ (L * r) ^ 2 := by
    rw [sq]; exact hdot_le hLr hLr hdu hdu
  have hdudv : |dot3R du dv| ≤ (L * r) ^ 2 := by
    rw [sq]; exact hdot_le hLr hLr hdu hdv
  have hvdv : |dot3R v dv| ≤ M * (L * r) := hdot_le hM hLr hv hdv
  have hudu : |dot3R u du| ≤ M * (L * r) := hdot_le hM hLr hu hdu
  have hduv : |dot3R du v| ≤ (L * r) * M := hdot_le hLr hM hdu hv
  have hudv : |dot3R u dv| ≤ M * (L * r) := hdot_le hM hLr hu hdv
  have huc : |dot3R u cap| ≤ M * C := hdot_le hM hC hu hcap
  have hvc : |dot3R v cap| ≤ M * C := hdot_le hM hC hv hcap
  have hduc : |dot3R du cap| ≤ (L * r) * C := hdot_le hLr hC hdu hcap
  have hdvc : |dot3R dv cap| ≤ (L * r) * C := hdot_le hLr hC hdv hcap
  have hucb : |dot3R u cbp| ≤ M * C := hdot_le hM hC hu hcbp
  have hvcb : |dot3R v cbp| ≤ M * C := hdot_le hM hC hv hcbp
  have hducb : |dot3R du cbp| ≤ (L * r) * C := hdot_le hLr hC hdu hcbp
  have hdvcb : |dot3R dv cbp| ≤ (L * r) * C := hdot_le hLr hC hdv hcbp
  have hmul : ∀ {a b ba bb : ℝ}, 0 ≤ ba → 0 ≤ bb → |a| ≤ ba → |b| ≤ bb →
      |a * b| ≤ ba * bb := fun {a b ba bb} hba _ ha hb ↦ by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hba
  have hQ2_a : |dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
      dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap| ≤
      6 * M * C * L ^ 2 * r ^ 2 := by
    have h1 := hmul (sq_nonneg _) (mul_nonneg hM hC) hdv2 huc
    have h2 : |2 * dot3R v dv * dot3R du cap| ≤ 2 * (M * (L * r)) * ((L * r) * C) := by
      rw [mul_assoc, abs_mul, abs_of_pos two_pos]
      have hm := mul_le_mul_of_nonneg_left
        (hmul (mul_nonneg hM hLr) (mul_nonneg hLr hC) hvdv hduc) zero_le_two
      linarith
    have h3 := hmul (sq_nonneg _) (mul_nonneg hM hC) hdudv hvc
    have h4 : |(dot3R du v + dot3R u dv) * dot3R dv cap| ≤ (2 * M * (L * r)) * ((L * r) * C) := by
      refine hmul (by positivity) (mul_nonneg hLr hC) ?_ hdvc
      calc |dot3R du v + dot3R u dv|
          ≤ |dot3R du v| + |dot3R u dv| := abs_add_le _ _
        _ ≤ (L * r) * M + M * (L * r) := add_le_add hduv hudv
        _ = 2 * M * (L * r) := by ring
    have htri : |dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
        dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap| ≤
        |dot3R dv dv * dot3R u cap| + |2 * dot3R v dv * dot3R du cap| +
        |dot3R du dv * dot3R v cap| + |(dot3R du v + dot3R u dv) * dot3R dv cap| := by
      have t1 := abs_sub (dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
          dot3R du dv * dot3R v cap) ((dot3R du v + dot3R u dv) * dot3R dv cap)
      have t2 := abs_sub (dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap)
          (dot3R du dv * dot3R v cap)
      have t3 := abs_add_le (dot3R dv dv * dot3R u cap) (2 * dot3R v dv * dot3R du cap)
      linarith
    linarith [show (L * r) ^ 2 * (M * C) + 2 * (M * (L * r)) * (L * r * C) +
        (L * r) ^ 2 * (M * C) + 2 * M * (L * r) * (L * r * C) = 6 * M * C * L ^ 2 * r ^ 2 by ring]
  have hQ3_a : |dot3R dv dv * dot3R du cap - dot3R du dv * dot3R dv cap| ≤
      2 * C * L ^ 3 * r ^ 3 := by
    have h1 := hmul (sq_nonneg _) (mul_nonneg hLr hC) hdv2 hduc
    have h2 := hmul (sq_nonneg _) (mul_nonneg hLr hC) hdudv hdvc
    have htri := abs_sub (dot3R dv dv * dot3R du cap) (dot3R du dv * dot3R dv cap)
    linarith [show (L * r) ^ 2 * (L * r * C) + (L * r) ^ 2 * (L * r * C) =
      2 * C * L ^ 3 * r ^ 3 by ring]
  have hQ2_b : |dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
      dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp| ≤
      6 * M * C * L ^ 2 * r ^ 2 := by
    have h1 := hmul (sq_nonneg _) (mul_nonneg hM hC) hdu2 hvcb
    have h2 : |2 * dot3R u du * dot3R dv cbp| ≤ 2 * (M * (L * r)) * ((L * r) * C) := by
      rw [mul_assoc, abs_mul, abs_of_pos two_pos]
      have hm := mul_le_mul_of_nonneg_left
        (hmul (mul_nonneg hM hLr) (mul_nonneg hLr hC) hudu hdvcb) zero_le_two
      linarith
    have h3 := hmul (sq_nonneg _) (mul_nonneg hM hC) hdudv hucb
    have h4 : |(dot3R du v + dot3R u dv) * dot3R du cbp| ≤ (2 * M * (L * r)) * ((L * r) * C) := by
      refine hmul (by positivity) (mul_nonneg hLr hC) ?_ hducb
      calc |dot3R du v + dot3R u dv|
          ≤ |dot3R du v| + |dot3R u dv| := abs_add_le _ _
        _ ≤ (L * r) * M + M * (L * r) := add_le_add hduv hudv
        _ = 2 * M * (L * r) := by ring
    have htri : |dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
        dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp| ≤
        |dot3R du du * dot3R v cbp| + |2 * dot3R u du * dot3R dv cbp| +
        |dot3R du dv * dot3R u cbp| + |(dot3R du v + dot3R u dv) * dot3R du cbp| := by
      have t1 := abs_sub (dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
          dot3R du dv * dot3R u cbp) ((dot3R du v + dot3R u dv) * dot3R du cbp)
      have t2 := abs_sub (dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp)
          (dot3R du dv * dot3R u cbp)
      have t3 := abs_add_le (dot3R du du * dot3R v cbp) (2 * dot3R u du * dot3R dv cbp)
      linarith
    linarith [show (L * r) ^ 2 * (M * C) + 2 * (M * (L * r)) * (L * r * C) +
        (L * r) ^ 2 * (M * C) + 2 * M * (L * r) * (L * r * C) = 6 * M * C * L ^ 2 * r ^ 2 by ring]
  have hQ3_b : |dot3R du du * dot3R dv cbp - dot3R du dv * dot3R du cbp| ≤
      2 * C * L ^ 3 * r ^ 3 := by
    have h1 := hmul (sq_nonneg _) (mul_nonneg hLr hC) hdu2 hdvcb
    have h2 := hmul (sq_nonneg _) (mul_nonneg hLr hC) hdudv hducb
    have htri := abs_sub (dot3R du du * dot3R dv cbp) (dot3R du dv * dot3R du cbp)
    linarith [show (L * r) ^ 2 * (L * r * C) + (L * r) ^ 2 * (L * r * C) =
      2 * C * L ^ 3 * r ^ 3 by ring]
  unfold edgeQuadCubicRem
  have hsum_tri : |2 * ((dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
        dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap) +
      (dot3R dv dv * dot3R du cap - dot3R du dv * dot3R dv cap)) +
    2 * ((dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
        dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp) +
      (dot3R du du * dot3R dv cbp - dot3R du dv * dot3R du cbp))| ≤
      24 * M * C * L ^ 2 * r ^ 2 + 8 * C * L ^ 3 * r ^ 3 := by
    have t0 := abs_add_le
      (2 * ((dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
          dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap) +
        (dot3R dv dv * dot3R du cap - dot3R du dv * dot3R dv cap)))
      (2 * ((dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
          dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp) +
        (dot3R du du * dot3R dv cbp - dot3R du dv * dot3R du cbp)))
    have h2_abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [abs_mul (2 : ℝ), abs_mul (2 : ℝ), h2_abs] at t0
    have t1 := abs_add_le
      (dot3R dv dv * dot3R u cap + 2 * dot3R v dv * dot3R du cap -
        dot3R du dv * dot3R v cap - (dot3R du v + dot3R u dv) * dot3R dv cap)
      (dot3R dv dv * dot3R du cap - dot3R du dv * dot3R dv cap)
    have t2 := abs_add_le
      (dot3R du du * dot3R v cbp + 2 * dot3R u du * dot3R dv cbp -
        dot3R du dv * dot3R u cbp - (dot3R du v + dot3R u dv) * dot3R du cbp)
      (dot3R du du * dot3R dv cbp - dot3R du dv * dot3R du cbp)
    linarith
  exact hsum_tri.trans (krawczyk_rem_quad_cubic_le hM hC hL hr0 hr1)

-- tier: T2
/-- Exact Fréchet derivative of `edgeSystemF edges` at every point `x : Fin d → ℝ`. -/
theorem edgeSystemF_hasFDerivAt {d : ℕ} (edges : Fin d → EdgeSpec d) (x : Fin d → ℝ) :
    HasFDerivAt (edgeSystemF edges) (matToCLM (edgeSystemJ edges x)) x := by
  refine hasFDerivAt_pi'' fun e ↦ ?_
  have hlin_vec : ∀ (vs : VecSpec d) (c : Fin 3),
      HasFDerivAt (fun y : Fin d → ℝ ↦ evalVecReal vs y c)
        (∑ j : Fin d, (evalVecDerivReal vs j c) • ContinuousLinearMap.proj (R := ℝ) j) x := by
    intro vs c
    have hfun : (fun y : Fin d → ℝ ↦ evalVecReal vs y c) =
        fun y ↦ ∑ j : Fin d, y j * evalVecDerivReal vs j c :=
      funext fun y ↦ evalVecReal_eq_sum_deriv vs y c
    rw [hfun]
    exact HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_apply j x).mul_const (evalVecDerivReal vs j c)
  set ea := (edges e).1
  set eb := (edges e).2
  set va := evalVecReal ea x
  set vb := evalVecReal eb x
  let La : Fin 3 → (Fin d → ℝ) →L[ℝ] ℝ := fun c ↦
    ∑ j : Fin d, (evalVecDerivReal ea j c) • ContinuousLinearMap.proj (R := ℝ) j
  let Lb : Fin 3 → (Fin d → ℝ) →L[ℝ] ℝ := fun c ↦
    ∑ j : Fin d, (evalVecDerivReal eb j c) • ContinuousLinearMap.proj (R := ℝ) j
  have hda : ∀ c : Fin 3, HasFDerivAt (fun y ↦ evalVecReal ea y c) (La c) x :=
    fun c ↦ hlin_vec ea c
  have hdb : ∀ c : Fin 3, HasFDerivAt (fun y ↦ evalVecReal eb y c) (Lb c) x :=
    fun c ↦ hlin_vec eb c
  have hdot_deriv : ∀ {f g : (Fin d → ℝ) → Fin 3 → ℝ} {Lf Lg : Fin 3 → (Fin d → ℝ) →L[ℝ] ℝ},
      (∀ c, HasFDerivAt (fun y ↦ f y c) (Lf c) x) →
      (∀ c, HasFDerivAt (fun y ↦ g y c) (Lg c) x) →
      HasFDerivAt (fun y ↦ dot3R (f y) (g y))
        ((f x 0 • Lg 0 + g x 0 • Lf 0) + (f x 1 • Lg 1 + g x 1 • Lf 1) +
          (f x 2 • Lg 2 + g x 2 • Lf 2)) x := by
    intro f g Lf Lg hf hg
    exact (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
  have hna2 := hdot_deriv hda hda
  have hnb2 := hdot_deriv hdb hdb
  have hab := hdot_deriv hda hdb
  have hdiff : ∀ c : Fin 3,
      HasFDerivAt (fun y ↦ evalVecReal eb y c - evalVecReal ea y c) (Lb c - La c) x :=
    fun c ↦ (hdb c).sub (hda c)
  have hnd2 := hdot_deriv hdiff hdiff
  have hab_sq : HasFDerivAt (fun y ↦ dot3R (evalVecReal ea y) (evalVecReal eb y) ^ 2)
      ((dot3R va vb) • ((va 0 • Lb 0 + vb 0 • La 0) + (va 1 • Lb 1 + vb 1 • La 1) +
        (va 2 • Lb 2 + vb 2 • La 2)) +
      (dot3R va vb) • ((va 0 • Lb 0 + vb 0 • La 0) + (va 1 • Lb 1 + vb 1 • La 1) +
        (va 2 • Lb 2 + vb 2 • La 2))) x := by
    simpa only [sq] using hab.fun_mul hab
  have hF_e := ((hna2.fun_mul hnb2).fun_sub hab_sq).fun_sub hnd2
  change HasFDerivAt
    (fun y ↦ dot3R (evalVecReal ea y) (evalVecReal ea y) *
      dot3R (evalVecReal eb y) (evalVecReal eb y) -
      dot3R (evalVecReal ea y) (evalVecReal eb y) ^ 2 -
      dot3R (fun c ↦ evalVecReal eb y c - evalVecReal ea y c)
        (fun c ↦ evalVecReal eb y c - evalVecReal ea y c)) _ x
  convert hF_e using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matToCLM_apply,
    Matrix.mulVec, dotProduct, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    La, Lb, FunLike.coe_sum, Finset.sum_apply]
  have hLa_eq : ∀ c : Fin 3,
      (∑ j : Fin d, evalVecDerivReal ea j c * v j) =
        ∑ j : Fin d, v j * evalVecDerivReal ea j c := fun c ↦
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hLb_eq : ∀ c : Fin 3,
      (∑ j : Fin d, evalVecDerivReal eb j c * v j) =
        ∑ j : Fin d, v j * evalVecDerivReal eb j c := fun c ↦
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hLa_eq 0, hLa_eq 1, hLa_eq 2, hLb_eq 0, hLb_eq 1, hLb_eq 2]
  unfold edgeSystemJ edgeGradA edgeGradB dot3R
  dsimp only [va, vb]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 5. Fast Kernel-Verifiable Dyadic Evaluators & Master Certificate Theorem -/

/-- Check if parameter index `j` appears in `vs : VecSpec d`. -/
def vecSpecHasParam {d : ℕ} (vs : VecSpec d) (j : Fin d) : Bool :=
  vs.any fun p ↦ p.1 == j

/-- Dyadic evaluation of `evalVecReal vs x`. -/
def evalVecDI {d : ℕ} (scale : ℤ) (s5 : DI) (vs : VecSpec d) (x : Fin d → DI) : Fin 3 → DI :=
  fun c ↦ DI.listSum (vs.map fun p ↦ DI.mulS scale (x p.1) (DI.ofQ5S scale s5 (p.2 c)))

/-- Dyadic evaluation of `evalVecDerivReal vs j`. -/
def evalVecDerivDI {d : ℕ} (scale : ℤ) (s5 : DI) (vs : VecSpec d) (j : Fin d) : Fin 3 → DI :=
  if vecSpecHasParam vs j then
    fun c ↦ DI.listSum (vs.map fun p ↦ if p.1 == j then DI.ofQ5S scale s5 (p.2 c) else DI.zero)
  else
    fun _ ↦ DI.zero

/-- Dyadic evaluation of `edgeEqReal` on `es : EdgeSpec d`. -/
def evalEdgeFDI {d : ℕ} (scale : ℤ) (s5 : DI) (es : EdgeSpec d) (x : Fin d → DI) : DI :=
  let va := evalVecDI scale s5 es.1 x
  let vb := evalVecDI scale s5 es.2 x
  let na2 := DI.dot3S scale va va
  let nb2 := DI.dot3S scale vb vb
  let ab := DI.dot3S scale va vb
  let diff := DI.vsub3 vb va
  let nd2 := DI.dot3S scale diff diff
  DI.sub (DI.sub (DI.mulS scale na2 nb2) (DI.sqS scale ab)) nd2

/-- Precomputed per-edge data for fast Jacobian row evaluation. -/
structure EdgeJacCache (d : ℕ) where
  ea : VecSpec d
  eb : VecSpec d
  ga : Fin 3 → DI
  gb : Fin 3 → DI

/-- Build `EdgeJacCache` for a single edge `es : EdgeSpec d`. -/
def mkEdgeJacCache {d : ℕ} (scale : ℤ) (s5 : DI) (es : EdgeSpec d) (x : Fin d → DI) :
    EdgeJacCache d :=
  let va := evalVecDI scale s5 es.1 x
  let vb := evalVecDI scale s5 es.2 x
  let na2 := DI.dot3S scale va va
  let nb2 := DI.dot3S scale vb vb
  let ab := DI.dot3S scale va vb
  let diff := DI.vsub3 vb va
  let ga : Fin 3 → DI := fun c ↦
    DI.scaleInt 2 (DI.add (DI.sub (DI.mulS scale nb2 (va c)) (DI.mulS scale ab (vb c))) (diff c))
  let gb : Fin 3 → DI := fun c ↦
    DI.scaleInt 2 (DI.sub (DI.sub (DI.mulS scale na2 (vb c)) (DI.mulS scale ab (va c))) (diff c))
  ⟨es.1, es.2, ga, gb⟩

/-- Evaluate cached Jacobian entry `J_{e,j}` with fast zero skip when `j` is inactive. -/
def evalEdgeJacEntry {d : ℕ} (scale : ℤ) (s5 : DI) (cache : EdgeJacCache d) (j : Fin d) : DI :=
  let t1 := if vecSpecHasParam cache.ea j then
    DI.dot3S scale cache.ga (evalVecDerivDI scale s5 cache.ea j) else DI.zero
  let t2 := if vecSpecHasParam cache.eb j then
    DI.dot3S scale cache.gb (evalVecDerivDI scale s5 cache.eb j) else DI.zero
  DI.add t1 t2

/-- Precomputed per-edge data for fast Hessian row evaluation. -/
structure EdgeHesCache (d : ℕ) where
  ea : VecSpec d
  eb : VecSpec d
  va : Fin 3 → DI
  vb : Fin 3 → DI
  na2 : DI
  nb2 : DI
  ab : DI

/-- Build `EdgeHesCache` for a single edge `es : EdgeSpec d`. -/
def mkEdgeHesCache {d : ℕ} (scale : ℤ) (s5 : DI) (es : EdgeSpec d) (x : Fin d → DI) :
    EdgeHesCache d :=
  let va := evalVecDI scale s5 es.1 x
  let vb := evalVecDI scale s5 es.2 x
  ⟨es.1, es.2, va, vb, DI.dot3S scale va va, DI.dot3S scale vb vb, DI.dot3S scale va vb⟩

/-- Evaluate cached Hessian entry `H_{e,j,q}` with fast zero skip when `j` or `q` is inactive. -/
def evalEdgeHesEntry {d : ℕ} (scale : ℤ) (s5 : DI) (cache : EdgeHesCache d)
    (j q : Fin d) : DI :=
  let jA := vecSpecHasParam cache.ea j
  let jB := vecSpecHasParam cache.eb j
  let qA := vecSpecHasParam cache.ea q
  let qB := vecSpecHasParam cache.eb q
  if !(jA || jB) || !(qA || qB) then
    DI.zero
  else
    let dva_p := if jA then evalVecDerivDI scale s5 cache.ea j else fun _ ↦ DI.zero
    let dvb_p := if jB then evalVecDerivDI scale s5 cache.eb j else fun _ ↦ DI.zero
    let dva_q := if qA then evalVecDerivDI scale s5 cache.ea q else fun _ ↦ DI.zero
    let dvb_q := if qB then evalVecDerivDI scale s5 cache.eb q else fun _ ↦ DI.zero
    let dnb2_q := DI.scaleInt 2 (DI.dot3S scale cache.vb dvb_q)
    let dna2_q := DI.scaleInt 2 (DI.dot3S scale cache.va dva_q)
    let dab_q := DI.add (DI.dot3S scale dva_q cache.vb) (DI.dot3S scale cache.va dvb_q)
    let diff_q := DI.vsub3 dvb_q dva_q
    let t1 := if jA then
      DI.scaleInt 2 (DI.add
        (DI.sub (DI.sub
          (DI.add (DI.mulS scale dnb2_q (DI.dot3S scale cache.va dva_p))
            (DI.mulS scale cache.nb2 (DI.dot3S scale dva_q dva_p)))
          (DI.mulS scale dab_q (DI.dot3S scale cache.vb dva_p)))
          (DI.mulS scale cache.ab (DI.dot3S scale dvb_q dva_p)))
        (DI.dot3S scale diff_q dva_p))
      else DI.zero
    let t2 := if jB then
      DI.scaleInt 2 (DI.sub
        (DI.sub (DI.sub
          (DI.add (DI.mulS scale dna2_q (DI.dot3S scale cache.vb dvb_p))
            (DI.mulS scale cache.na2 (DI.dot3S scale dvb_q dvb_p)))
          (DI.mulS scale dab_q (DI.dot3S scale cache.va dvb_p)))
          (DI.mulS scale cache.ab (DI.dot3S scale dva_q dvb_p)))
        (DI.dot3S scale diff_q dvb_p))
      else DI.zero
    DI.add t1 t2

-- Soundness of the cached evaluators (`tier: T1`)

-- tier: T1
theorem mem_evalVecDI {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5)
    (vs : VecSpec d) {xR : Fin d → ℝ} {xI : Fin d → DI}
    (hx : ∀ q : Fin d, DI.Mem p (xR q) (xI q)) (c : Fin 3) :
    DI.Mem p (evalVecReal vs xR c) (evalVecDI scale s5 vs xI c) := by
  unfold evalVecReal evalVecDI
  exact DI.mem_listSum vs (fun q ↦ xR q.1 * q5Real (q.2 c))
    (fun q ↦ DI.mulS scale (xI q.1) (DI.ofQ5S scale s5 (q.2 c)))
    fun q _ ↦ DI.mem_mulS hscale (hx q.1) (DI.mem_ofQ5S hscale hs5 (q.2 c))

-- tier: T1
theorem mem_evalVecDerivDI {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5)
    (vs : VecSpec d) (j : Fin d) (c : Fin 3) :
    DI.Mem p (evalVecDerivReal vs j c) (evalVecDerivDI scale s5 vs j c) := by
  unfold evalVecDerivDI
  split_ifs with hhas
  · unfold evalVecDerivReal
    exact DI.mem_listSum vs (fun q ↦ if q.1 = j then q5Real (q.2 c) else 0)
      (fun q ↦ if q.1 == j then DI.ofQ5S scale s5 (q.2 c) else DI.zero)
      fun q _ ↦ by
        by_cases hq : q.1 = j
        · simp [hq, DI.mem_ofQ5S hscale hs5]
        · simp [hq, DI.mem_zero]
  · have hnot : ∀ q ∈ vs, q.1 ≠ j := by
      intro q hq hqj
      apply hhas
      rw [vecSpecHasParam, List.any_eq_true]
      exact ⟨q, hq, by simp [hqj]⟩
    rw [evalVecDerivReal_eq_zero_of_not_mem vs j hnot c]
    exact DI.mem_zero p

-- tier: T1
theorem mem_evalEdgeFDI {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5)
    (es : EdgeSpec d) {xR : Fin d → ℝ} {xI : Fin d → DI}
    (hx : ∀ q : Fin d, DI.Mem p (xR q) (xI q)) :
    DI.Mem p (edgeEqReal (evalVecReal es.1 xR) (evalVecReal es.2 xR))
      (evalEdgeFDI scale s5 es xI) := by
  have hva := mem_evalVecDI hscale hs5 es.1 hx
  have hvb := mem_evalVecDI hscale hs5 es.2 hx
  unfold edgeEqReal evalEdgeFDI
  exact DI.mem_sub
    (DI.mem_sub (DI.mem_mulS hscale (DI.mem_dot3S hscale hva hva) (DI.mem_dot3S hscale hvb hvb))
      (DI.mem_sqS hscale (DI.mem_dot3S hscale hva hvb)))
    (DI.mem_dot3S hscale (DI.mem_vsub3 hvb hva) (DI.mem_vsub3 hvb hva))

-- tier: T1
theorem mem_evalEdgeJacEntry {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5)
    (edges : Fin d → EdgeSpec d) {xR : Fin d → ℝ} {xI : Fin d → DI}
    (hx : ∀ q : Fin d, DI.Mem p (xR q) (xI q)) (e j : Fin d) :
    DI.Mem p (edgeSystemJ edges xR e j)
      (evalEdgeJacEntry scale s5 (mkEdgeJacCache scale s5 (edges e) xI) j) := by
  have hva := mem_evalVecDI hscale hs5 (edges e).1 hx
  have hvb := mem_evalVecDI hscale hs5 (edges e).2 hx
  have hga : ∀ c : Fin 3,
      DI.Mem p (edgeGradA (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR) c)
        ((mkEdgeJacCache scale s5 (edges e) xI).ga c) := fun c ↦ by
    unfold edgeGradA mkEdgeJacCache
    have h2 := DI.mem_scaleInt 2 (DI.mem_add
      (DI.mem_sub (DI.mem_mulS hscale (DI.mem_dot3S hscale hvb hvb) (hva c))
        (DI.mem_mulS hscale (DI.mem_dot3S hscale hva hvb) (hvb c)))
      (DI.mem_vsub3 hvb hva c))
    simpa [dot3R] using h2
  have hgb : ∀ c : Fin 3,
      DI.Mem p (edgeGradB (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR) c)
        ((mkEdgeJacCache scale s5 (edges e) xI).gb c) := fun c ↦ by
    unfold edgeGradB mkEdgeJacCache
    have h2 := DI.mem_scaleInt 2 (DI.mem_sub
      (DI.mem_sub (DI.mem_mulS hscale (DI.mem_dot3S hscale hva hva) (hvb c))
        (DI.mem_mulS hscale (DI.mem_dot3S hscale hva hvb) (hva c)))
      (DI.mem_vsub3 hvb hva c))
    simpa [dot3R] using h2
  unfold edgeSystemJ evalEdgeJacEntry
  dsimp only
  refine DI.mem_add ?_ ?_
  · split_ifs with hhas
    · exact DI.mem_dot3S hscale hga (mem_evalVecDerivDI hscale hs5 (edges e).1 j)
    · have hnot : ∀ q ∈ (edges e).1, q.1 ≠ j := fun q hq hqj ↦ hhas
        ((List.any_eq_true).mpr ⟨q, hq, by simp [hqj]⟩)
      have h0 : dot3R (edgeGradA (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR))
          (evalVecDerivReal (edges e).1 j) = 0 := by
        unfold dot3R
        simp [evalVecDerivReal_eq_zero_of_not_mem _ j hnot]
      rw [h0]; exact DI.mem_zero p
  · split_ifs with hhas
    · exact DI.mem_dot3S hscale hgb (mem_evalVecDerivDI hscale hs5 (edges e).2 j)
    · have hnot : ∀ q ∈ (edges e).2, q.1 ≠ j := fun q hq hqj ↦ hhas
        ((List.any_eq_true).mpr ⟨q, hq, by simp [hqj]⟩)
      have h0 : dot3R (edgeGradB (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR))
          (evalVecDerivReal (edges e).2 j) = 0 := by
        unfold dot3R
        simp [evalVecDerivReal_eq_zero_of_not_mem _ j hnot]
      rw [h0]; exact DI.mem_zero p

-- tier: T1
theorem mem_evalEdgeHesEntry {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5)
    (edges : Fin d → EdgeSpec d) {xR : Fin d → ℝ} {xI : Fin d → DI}
    (hx : ∀ q : Fin d, DI.Mem p (xR q) (xI q)) (e j q : Fin d) :
    DI.Mem p (edgeSystemH edges xR e j q)
      (evalEdgeHesEntry scale s5 (mkEdgeHesCache scale s5 (edges e) xI) j q) := by
  have hva := mem_evalVecDI hscale hs5 (edges e).1 hx
  have hvb := mem_evalVecDI hscale hs5 (edges e).2 hx
  have hzero_of_false : ∀ (vs : VecSpec d) (idx : Fin d),
      vecSpecHasParam vs idx = false → ∀ c : Fin 3, evalVecDerivReal vs idx c = 0 := by
    intro vs idx hf c
    refine evalVecDerivReal_eq_zero_of_not_mem vs idx (fun r hr hri ↦ ?_) c
    have htr : vecSpecHasParam vs idx = true :=
      (List.any_eq_true).mpr ⟨r, hr, by simp [hri]⟩
    exact Bool.false_ne_true (hf.symm.trans htr)
  have hda_j := mem_evalVecDerivDI hscale hs5 (edges e).1 j
  have hdb_j := mem_evalVecDerivDI hscale hs5 (edges e).2 j
  have hda_q := mem_evalVecDerivDI hscale hs5 (edges e).1 q
  have hdb_q := mem_evalVecDerivDI hscale hs5 (edges e).2 q
  unfold edgeSystemH evalEdgeHesEntry
  dsimp only [mkEdgeHesCache]
  by_cases hskip : (!(vecSpecHasParam (edges e).1 j || vecSpecHasParam (edges e).2 j) ||
      !(vecSpecHasParam (edges e).1 q || vecSpecHasParam (edges e).2 q)) = true
  · simp only [hskip, ↓reduceIte]
    -- Either `j` is absent from both `ea, eb`, or `q` is absent from both `ea, eb`:
    have hH0 : edgeHessTerm (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR)
        (evalVecDerivReal (edges e).1 j) (evalVecDerivReal (edges e).2 j)
        (evalVecDerivReal (edges e).1 q) (evalVecDerivReal (edges e).2 q) = 0 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hskip
      rcases hskip with ⟨hjA, hjB⟩ | ⟨hqA, hqB⟩
      · unfold edgeHessTerm dot3R
        simp [hzero_of_false _ j hjA, hzero_of_false _ j hjB]
      · unfold edgeHessTerm dot3R
        simp [hzero_of_false _ q hqA, hzero_of_false _ q hqB]
    rw [hH0]; exact DI.mem_zero p
  · simp only [hskip]
    have hdva_p : ∀ c, DI.Mem p (evalVecDerivReal (edges e).1 j c)
        ((if vecSpecHasParam (edges e).1 j = true then
          evalVecDerivDI scale s5 (edges e).1 j else fun _ ↦ DI.zero) c) := fun c ↦ by
      cases hjA : vecSpecHasParam (edges e).1 j
      · simp [hzero_of_false _ j hjA c, DI.mem_zero]
      · simpa using hda_j c
    have hdvb_p : ∀ c, DI.Mem p (evalVecDerivReal (edges e).2 j c)
        ((if vecSpecHasParam (edges e).2 j = true then
          evalVecDerivDI scale s5 (edges e).2 j else fun _ ↦ DI.zero) c) := fun c ↦ by
      cases hjB : vecSpecHasParam (edges e).2 j
      · simp [hzero_of_false _ j hjB c, DI.mem_zero]
      · simpa using hdb_j c
    have hdva_q : ∀ c, DI.Mem p (evalVecDerivReal (edges e).1 q c)
        ((if vecSpecHasParam (edges e).1 q = true then
          evalVecDerivDI scale s5 (edges e).1 q else fun _ ↦ DI.zero) c) := fun c ↦ by
      cases hqA : vecSpecHasParam (edges e).1 q
      · simp [hzero_of_false _ q hqA c, DI.mem_zero]
      · simpa using hda_q c
    have hdvb_q : ∀ c, DI.Mem p (evalVecDerivReal (edges e).2 q c)
        ((if vecSpecHasParam (edges e).2 q = true then
          evalVecDerivDI scale s5 (edges e).2 q else fun _ ↦ DI.zero) c) := fun c ↦ by
      cases hqB : vecSpecHasParam (edges e).2 q
      · simp [hzero_of_false _ q hqB c, DI.mem_zero]
      · simpa using hdb_q c
    have hna2 := DI.mem_dot3S hscale hva hva
    have hnb2 := DI.mem_dot3S hscale hvb hvb
    have hab := DI.mem_dot3S hscale hva hvb
    have hdnb2_q := DI.mem_scaleInt 2 (DI.mem_dot3S hscale hvb hdvb_q)
    have hdna2_q := DI.mem_scaleInt 2 (DI.mem_dot3S hscale hva hdva_q)
    have hdab_q := DI.mem_add (DI.mem_dot3S hscale hdva_q hvb) (DI.mem_dot3S hscale hva hdvb_q)
    have hdiff_q := DI.mem_vsub3 hdvb_q hdva_q
    unfold edgeHessTerm
    refine DI.mem_add ?_ ?_
    · cases hjA : vecSpecHasParam (edges e).1 j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : 2 * ((2 * dot3R (evalVecReal (edges e).2 xR) (evalVecDerivReal (edges e).2 q)) *
            dot3R (evalVecReal (edges e).1 xR) (evalVecDerivReal (edges e).1 j) +
            dot3R (evalVecReal (edges e).2 xR) (evalVecReal (edges e).2 xR) *
              dot3R (evalVecDerivReal (edges e).1 q) (evalVecDerivReal (edges e).1 j) -
            (dot3R (evalVecDerivReal (edges e).1 q) (evalVecReal (edges e).2 xR) +
              dot3R (evalVecReal (edges e).1 xR) (evalVecDerivReal (edges e).2 q)) *
              dot3R (evalVecReal (edges e).2 xR) (evalVecDerivReal (edges e).1 j) -
            dot3R (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR) *
              dot3R (evalVecDerivReal (edges e).2 q) (evalVecDerivReal (edges e).1 j) +
            dot3R (fun c ↦ evalVecDerivReal (edges e).2 q c - evalVecDerivReal (edges e).1 q c)
              (evalVecDerivReal (edges e).1 j)) = 0 := by
          unfold dot3R; simp [hzero_of_false _ j hjA]
        rw [h0]; exact DI.mem_zero p
      · simp only [↓reduceIte]
        have h1 := DI.mem_scaleInt 2 (DI.mem_add
          (DI.mem_sub (DI.mem_sub
            (DI.mem_add (DI.mem_mulS hscale hdnb2_q (DI.mem_dot3S hscale hva hdva_p))
              (DI.mem_mulS hscale hnb2 (DI.mem_dot3S hscale hdva_q hdva_p)))
            (DI.mem_mulS hscale hdab_q (DI.mem_dot3S hscale hvb hdva_p)))
            (DI.mem_mulS hscale hab (DI.mem_dot3S hscale hdvb_q hdva_p)))
          (DI.mem_dot3S hscale hdiff_q hdva_p))
        simpa [dot3R, hjA] using h1
    · cases hjB : vecSpecHasParam (edges e).2 j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : 2 * ((2 * dot3R (evalVecReal (edges e).1 xR) (evalVecDerivReal (edges e).1 q)) *
            dot3R (evalVecReal (edges e).2 xR) (evalVecDerivReal (edges e).2 j) +
            dot3R (evalVecReal (edges e).1 xR) (evalVecReal (edges e).1 xR) *
              dot3R (evalVecDerivReal (edges e).2 q) (evalVecDerivReal (edges e).2 j) -
            (dot3R (evalVecDerivReal (edges e).1 q) (evalVecReal (edges e).2 xR) +
              dot3R (evalVecReal (edges e).1 xR) (evalVecDerivReal (edges e).2 q)) *
              dot3R (evalVecReal (edges e).1 xR) (evalVecDerivReal (edges e).2 j) -
            dot3R (evalVecReal (edges e).1 xR) (evalVecReal (edges e).2 xR) *
              dot3R (evalVecDerivReal (edges e).1 q) (evalVecDerivReal (edges e).2 j) -
            dot3R (fun c ↦ evalVecDerivReal (edges e).2 q c - evalVecDerivReal (edges e).1 q c)
              (evalVecDerivReal (edges e).2 j)) = 0 := by
          unfold dot3R; simp [hzero_of_false _ j hjB]
        rw [h0]; exact DI.mem_zero p
      · simp only [↓reduceIte]
        have h2 := DI.mem_scaleInt 2 (DI.mem_sub
          (DI.mem_sub (DI.mem_sub
            (DI.mem_add (DI.mem_mulS hscale hdna2_q (DI.mem_dot3S hscale hvb hdvb_p))
              (DI.mem_mulS hscale hna2 (DI.mem_dot3S hscale hdvb_q hdvb_p)))
            (DI.mem_mulS hscale hdab_q (DI.mem_dot3S hscale hva hdvb_p)))
            (DI.mem_mulS hscale hab (DI.mem_dot3S hscale hdva_q hdvb_p)))
          (DI.mem_dot3S hscale hdiff_q hdvb_p))
        simpa [dot3R, hjB] using h2

/-- Check remainder regularity preconditions on `edges` and `xHat` at precision `pHes`:
every vertex spec has length `≤ 3`, distinct param indices, column norms `≤ 2`, and
center vertex norms `≤ 2`. -/
def checkEdgeSpecRegular {d : ℕ} (pRes pHes : ℕ) (s5Hes : DI)
    (edges : Fin d → EdgeSpec d) (xHatInt : Fin d → ℤ) : Bool :=
  let scaleHes : ℤ := DI.pow2Z pHes
  let xHes : Fin d → DI := fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))
  let checkVec (vs : VecSpec d) : Bool :=
    (vs.length ≤ 3) &&
    (vs.map Prod.fst).Nodup &&
    vs.all (fun p ↦
      let col : Fin 3 → DI := fun c ↦ DI.ofQ5S scaleHes s5Hes (p.2 c)
      (DI.dot3S scaleHes col col).hi ≤ 4 * scaleHes) &&
    (let v := evalVecDI scaleHes s5Hes vs xHes
     (DI.dot3S scaleHes v v).hi ≤ 4 * scaleHes)
  (List.finRange d).all fun e ↦ checkVec (edges e).1 && checkVec (edges e).2

/-- Kernel `Bool` checker for the residual bound `‖A F(xHat)‖_∞ ≤ ηNum / ηDen`. -/
def checkKrawczykResidual {d : ℕ} (pRes pJac : ℕ) (s5Res : DI)
    (edges : Fin d → EdgeSpec d) (xHatInt : Fin d → ℤ)
    (AInt : Fin d → Fin d → ℤ) (ηNum ηDen : ℤ) : Bool :=
  let scaleRes : ℤ := DI.pow2Z pRes
  let xRes : Fin d → DI := fun q ↦ DI.point (xHatInt q)
  let FArr : Array DI := Array.ofFn fun e : Fin d ↦ evalEdgeFDI scaleRes s5Res (edges e) xRes
  (List.finRange d).all fun i ↦
    let acc := DI.finSum fun k : Fin d ↦
      DI.mulS scaleRes (DI.reprec pJac pRes (DI.point (AInt i k)))
        (FArr[k.1]'(by simp [FArr]))
    acc.absUb * ηDen ≤ ηNum * scaleRes

/-- Kernel `Bool` checker for row `i` of the contraction bound
`∑_j |(I - A J(x))_{i,j}| ≤ θNum / θDen` across `B = closedBall xHat (1 / rDen)` using the exact
`I - A J(xHat) - (A H)·δ - A Q` decomposition. -/
def checkKrawczykRow {d : ℕ} (pRes pJac pHes : ℕ) (s5Jac s5Hes : DI)
    (edges : Fin d → EdgeSpec d) (xHatInt : Fin d → ℤ)
    (AInt : Fin d → Fin d → ℤ) (rDen θNum θDen : ℤ) (i : Fin d) : Bool :=
  let scaleJac : ℤ := (2 : ℤ) ^ pJac
  let scaleHes : ℤ := (2 : ℤ) ^ pHes
  let shiftJH : ℤ := (2 : ℤ) ^ (pJac - pHes)
  let xJac : Fin d → DI := fun q ↦ DI.reprec pRes pJac (DI.point (xHatInt q))
  let xHes : Fin d → DI := fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))
  let jacArr : Array (EdgeJacCache d) :=
    Array.ofFn fun k : Fin d ↦ mkEdgeJacCache scaleJac s5Jac (edges k) xJac
  let hesArr : Array (EdgeHesCache d) :=
    Array.ofFn fun k : Fin d ↦ mkEdgeHesCache scaleHes s5Hes (edges k) xHes
  let AHes : Array DI :=
    Array.ofFn fun k : Fin d ↦ DI.reprec pJac pHes (DI.point (AInt i k))
  let cErr : ℤ :=
    Fin.foldl d (fun sumJ j ↦
      let aj := DI.finSum fun k : Fin d ↦
        DI.mulS scaleJac (DI.point (AInt i k))
          (evalEdgeJacEntry scaleJac s5Jac (jacArr[k.1]'(by simp [jacArr])) j)
      let diag := if i == j then DI.constS scaleJac 1 else DI.zero
      sumJ + (DI.sub diag aj).absUb) 0
  let hErr : ℤ :=
    Fin.foldl d (fun sumJ j ↦
      sumJ + Fin.foldl d (fun sumQ q ↦
        let ah := DI.finSum fun k : Fin d ↦
          DI.mulS scaleHes (AHes[k.1]'(by simp [AHes]))
            (evalEdgeHesEntry scaleHes s5Hes (hesArr[k.1]'(by simp [hesArr])) j q)
        sumQ + ah.absUb) 0) 0
  let aRow : ℤ := Fin.foldl d (fun s k ↦ s + |AInt i k|) 0
  let lhs := (cErr * rDen * rDen + hErr * shiftJH * rDen + 6912 * (d : ℤ) * aRow) * θDen
  let rhs := θNum * scaleJac * rDen * rDen
  lhs ≤ rhs

-- Helper lemma relating `Fin.foldl` integer addition to `Finset.sum`.
-- tier: T1
theorem fin_foldl_add_eq_sum {n : ℕ} (f : Fin n → ℤ) (init : ℤ) :
    Fin.foldl n (fun acc i ↦ acc + f i) init = init + ∑ i : Fin n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc]
    ring

-- tier: T1
/-- Soundness of `checkEdgeSpecRegular`: implies `|edgeSystemQ edges xHat δ e j| ≤ 6912 * r^2`. -/
theorem abs_edgeSystemQ_le_of_check {d pRes pHes : ℕ} {s5Hes : DI}
    (hs5 : DI.Mem pHes (Real.sqrt 5) s5Hes)
    (edges : Fin d → EdgeSpec d) (xHatInt : Fin d → ℤ)
    (hreg : checkEdgeSpecRegular pRes pHes s5Hes edges xHatInt = true)
    {δ : Fin d → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ : ∀ q : Fin d, |δ q| ≤ r) (e j : Fin d) :
    let xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
    |edgeSystemQ edges xHat δ e j| ≤ 6912 * r ^ 2 := by
  dsimp only
  set xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
  have hxHat_hes : ∀ q : Fin d,
      DI.Mem pHes (xHat q) (DI.reprec pRes pHes (DI.point (xHatInt q))) := fun q ↦
    DI.mem_reprec (DI.mem_point pRes (xHatInt q))
  have hall := List.all_eq_true.mp hreg e (List.mem_finRange e)
  simp only [DI.pow2Z_eq, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hvec_props : ∀ (vs : VecSpec d),
      ((vs.length ≤ 3 ∧ (vs.map Prod.fst).Nodup) ∧
        vs.all (fun p ↦ decide ((DI.dot3S ((2 : ℤ) ^ pHes)
          (fun c ↦ DI.ofQ5S ((2 : ℤ) ^ pHes) s5Hes (p.2 c))
          (fun c ↦ DI.ofQ5S ((2 : ℤ) ^ pHes) s5Hes (p.2 c))).hi ≤ 4 * (2 : ℤ) ^ pHes)) = true) ∧
        (DI.dot3S ((2 : ℤ) ^ pHes)
          (evalVecDI ((2 : ℤ) ^ pHes) s5Hes vs
            (fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))))
          (evalVecDI ((2 : ℤ) ^ pHes) s5Hes vs
            (fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))))).hi ≤
          4 * (2 : ℤ) ^ pHes →
      norm3R (evalVecReal vs xHat) ≤ 2 ∧
      norm3R (evalVecReal vs δ) ≤ 6 * r ∧
      norm3R (evalVecDerivReal vs j) ≤ 2 := by
    intro vs ⟨⟨⟨hlen, hnodup⟩, hcols_b⟩, hnorm_b⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ pHes := krawczyk_pow_two_pos pHes
    have hcols : ∀ p ∈ vs, norm3R (fun c ↦ q5Real (p.2 c)) ≤ 2 := by
      intro p hp
      have hhi := of_decide_eq_true (List.all_eq_true.mp hcols_b p hp)
      have hmem := DI.mem_dot3S (p := pHes) rfl
        (fun c ↦ DI.mem_ofQ5S rfl hs5 (p.2 c)) (fun c ↦ DI.mem_ofQ5S rfl hs5 (p.2 c))
      have hleR : dot3R (fun c ↦ q5Real (p.2 c)) (fun c ↦ q5Real (p.2 c)) * (2 : ℝ) ^ pHes ≤
          4 * (2 : ℝ) ^ pHes := by
        have hhiR : ((DI.dot3S ((2 : ℤ) ^ pHes)
            (fun c ↦ DI.ofQ5S ((2 : ℤ) ^ pHes) s5Hes (p.2 c))
            (fun c ↦ DI.ofQ5S ((2 : ℤ) ^ pHes) s5Hes (p.2 c))).hi : ℝ) ≤
            4 * (2 : ℝ) ^ pHes := by exact_mod_cast hhi
        exact hmem.2.trans hhiR
      have hdot_le4 : dot3R (fun c ↦ q5Real (p.2 c)) (fun c ↦ q5Real (p.2 c)) ≤ 4 := by
        nlinarith
      exact (sq_le_sq₀ (norm3R_nonneg _) zero_le_two).mp (by rw [norm3R_sq]; linarith)
    have hvn : norm3R (evalVecReal vs xHat) ≤ 2 := by
      have hv_mem := mem_evalVecDI (p := pHes) rfl hs5 vs hxHat_hes
      have hmem := DI.mem_dot3S (p := pHes) rfl hv_mem hv_mem
      have hhiR : ((DI.dot3S ((2 : ℤ) ^ pHes)
          (evalVecDI ((2 : ℤ) ^ pHes) s5Hes vs
            (fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))))
          (evalVecDI ((2 : ℤ) ^ pHes) s5Hes vs
            (fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))))).hi : ℝ) ≤
          4 * (2 : ℝ) ^ pHes := by exact_mod_cast hnorm_b
      have hdot_le4 : dot3R (evalVecReal vs xHat) (evalVecReal vs xHat) ≤ 4 := by
        have hle := hmem.2.trans hhiR
        unfold dot3R
        nlinarith
      exact (sq_le_sq₀ (norm3R_nonneg _) zero_le_two).mp (by rw [norm3R_sq]; linarith)
    have hdu : norm3R (evalVecReal vs δ) ≤ 6 * r := by
      have h1 := norm3R_evalVecReal_le vs δ zero_le_two hr0 hcols hδ
      have hlenR : (vs.length : ℝ) ≤ 3 := by exact_mod_cast hlen
      nlinarith
    have hder : norm3R (evalVecDerivReal vs j) ≤ 2 :=
      norm3R_evalVecDerivReal_le vs j zero_le_two hnodup hcols
    exact ⟨hvn, hdu, hder⟩
  obtain ⟨hu, hdu, hcap⟩ := hvec_props (edges e).1 hall.1
  obtain ⟨hv, hdv, hcbp⟩ := hvec_props (edges e).2 hall.2
  have hq := abs_edgeQuadCubicRem_le zero_le_two zero_le_two (by norm_num : (0 : ℝ) ≤ 6)
    hr0 hr1 hu hv hdu hdv hcap hcbp
  simpa [edgeSystemQ] using hq.trans_eq (by ring)

-- tier: T2
/-- **Master Kernel-Verified Krawczyk Certificate Theorem (`krawczyk_edgeSystem_cert`)**:
Lifts the zero-`native_decide` dyadic kernel checks (`checkEdgeSpecRegular`,
`checkKrawczykResidual`, and per-row `checkKrawczykRow i`) directly through
`krawczyk_existsUnique_root` to yield a unique exact root `xStar ∈ closedBall xHat (1 / rDen)`
of `edgeSystemF edges`, together with the certified residual and contraction bounds. -/
theorem krawczyk_edgeSystem_cert {d pRes pJac pHes : ℕ}
    (hph : pHes ≤ pJac)
    {s5Res s5Jac s5Hes : DI}
    (hs5Res : DI.Mem pRes (Real.sqrt 5) s5Res)
    (hs5Jac : DI.Mem pJac (Real.sqrt 5) s5Jac)
    (hs5Hes : DI.Mem pHes (Real.sqrt 5) s5Hes)
    (edges : Fin d → EdgeSpec d)
    (xHatInt : Fin d → ℤ)
    (AInt : Fin d → Fin d → ℤ)
    {rDen ηNum ηDen θNum θDen : ℤ}
    (hrDen : 1 ≤ rDen)
    (hηNum : 0 ≤ ηNum) (hηDen : 0 < ηDen)
    (hθNum : 0 ≤ θNum) (hθDen : 0 < θDen) (hθLt : θNum < θDen)
    (hself_int : ηNum * θDen * rDen + θNum * ηDen ≤ ηDen * θDen)
    (hreg : checkEdgeSpecRegular pRes pHes s5Hes edges xHatInt = true)
    (hres_chk : checkKrawczykResidual pRes pJac s5Res edges xHatInt AInt ηNum ηDen = true)
    (hrow_chk : ∀ i : Fin d,
      checkKrawczykRow pRes pJac pHes s5Jac s5Hes edges xHatInt AInt rDen θNum θDen i = true) :
    let xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
    let A : Matrix (Fin d) (Fin d) ℝ := fun i k ↦ (AInt i k : ℝ) / (2 : ℝ) ^ pJac
    let r : ℝ := 1 / (rDen : ℝ)
    let η : ℝ := (ηNum : ℝ) / (ηDen : ℝ)
    let θ : ℝ := (θNum : ℝ) / (θDen : ℝ)
    (∀ i : Fin d, |(A.mulVec (edgeSystemF edges xHat)) i| ≤ η) ∧
    (∀ x ∈ Metric.closedBall xHat r, ∀ i : Fin d,
      ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤ θ) ∧
    (∃! xStar : Fin d → ℝ, xStar ∈ Metric.closedBall xHat r ∧ edgeSystemF edges xStar = 0) := by
  dsimp only
  set xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
  set A : Matrix (Fin d) (Fin d) ℝ := fun i k ↦ (AInt i k : ℝ) / (2 : ℝ) ^ pJac
  set r : ℝ := 1 / (rDen : ℝ)
  set η : ℝ := (ηNum : ℝ) / (ηDen : ℝ)
  set θ : ℝ := (θNum : ℝ) / (θDen : ℝ)
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast (show (0 : ℤ) < rDen by omega)
  have hr_pos : 0 < r := div_pos one_pos hrDen_pos
  have hr_le1 : r ≤ 1 := (div_le_one hrDen_pos).mpr (by exact_mod_cast hrDen)
  have hηDen_pos : (0 : ℝ) < (ηDen : ℝ) := Int.cast_pos.mpr hηDen
  have hθDen_pos : (0 : ℝ) < (θDen : ℝ) := Int.cast_pos.mpr hθDen
  have hη_nn : 0 ≤ η := div_nonneg (by exact_mod_cast hηNum) hηDen_pos.le
  have hθ_nn : 0 ≤ θ := div_nonneg (by exact_mod_cast hθNum) hθDen_pos.le
  have hθ_lt1 : θ < 1 := (div_lt_one hθDen_pos).mpr (Int.cast_lt.mpr hθLt)
  have hself : η + θ * r ≤ r := by
    have hR : (ηNum : ℝ) * (θDen : ℝ) * (rDen : ℝ) + (θNum : ℝ) * (ηDen : ℝ) ≤
        (ηDen : ℝ) * (θDen : ℝ) := by exact_mod_cast hself_int
    dsimp [η, θ, r]
    have hd_pos : 0 < (ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ) := by positivity
    have hmul : ((ηNum : ℝ) / (ηDen : ℝ) + (θNum : ℝ) / (θDen : ℝ) * (1 / (rDen : ℝ))) *
        ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) ≤
        (1 / (rDen : ℝ)) * ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) := by
      have h1 : ((ηNum : ℝ) / (ηDen : ℝ) + (θNum : ℝ) / (θDen : ℝ) * (1 / (rDen : ℝ))) *
          ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) =
          (ηNum : ℝ) * (θDen : ℝ) * (rDen : ℝ) + (θNum : ℝ) * (ηDen : ℝ) := by
        field_simp [hηDen_pos.ne', hθDen_pos.ne', hrDen_pos.ne']
      have h2 : (1 / (rDen : ℝ)) * ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) =
          (ηDen : ℝ) * (θDen : ℝ) := by
        field_simp [hrDen_pos.ne']
      linarith
    nlinarith
  -- 1. Residual bound `∀ i, |(A.mulVec (edgeSystemF edges xHat)) i| ≤ η`:
  have hres : ∀ i : Fin d, |(A.mulVec (edgeSystemF edges xHat)) i| ≤ η := by
    intro i
    have hi_chk := of_decide_eq_true (List.all_eq_true.mp hres_chk i (List.mem_finRange i))
    simp only [DI.pow2Z_eq] at hi_chk
    let FArr : Array DI :=
      Array.ofFn fun e : Fin d ↦
        evalEdgeFDI ((2 : ℤ) ^ pRes) s5Res (edges e) (fun q ↦ DI.point (xHatInt q))
    have hmem_acc : DI.Mem pRes (A.mulVec (edgeSystemF edges xHat) i)
        (DI.finSum fun k : Fin d ↦
          DI.mulS ((2 : ℤ) ^ pRes) (DI.reprec pJac pRes (DI.point (AInt i k)))
            (FArr[k.1]'(by simp [FArr]))) := by
      rw [Matrix.mulVec, dotProduct]
      refine DI.mem_finSum _ _ fun k ↦ ?_
      dsimp only [FArr]; rw [Array.getElem_ofFn]
      exact DI.mem_mulS rfl (DI.mem_reprec (DI.mem_point pJac (AInt i k)))
        (mem_evalEdgeFDI rfl hs5Res (edges k) fun q ↦ DI.mem_point pRes (xHatInt q))
    have habs := DI.abs_le_absUb hmem_acc
    have hiR : ((DI.finSum fun k : Fin d ↦
        DI.mulS ((2 : ℤ) ^ pRes) (DI.reprec pJac pRes (DI.point (AInt i k)))
          (FArr[k.1]'(by simp [FArr]))).absUb : ℝ) * (ηDen : ℝ) ≤
        (ηNum : ℝ) * (2 : ℝ) ^ pRes := by exact_mod_cast hi_chk
    have hpRes_pos : (0 : ℝ) < (2 : ℝ) ^ pRes := krawczyk_pow_two_pos pRes
    rw [show η = (ηNum : ℝ) / (ηDen : ℝ) from rfl, le_div_iff₀ hηDen_pos]
    nlinarith
  -- 2. Contraction bound across `Metric.closedBall xHat r`:
  have hcontr : ∀ x ∈ Metric.closedBall xHat r, ∀ i : Fin d,
      ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤ θ := by
    intro x hx i
    set δ : Fin d → ℝ := x - xHat
    have hx_eq : x = xHat + δ := by dsimp [δ]; abel
    have hδ_le : ∀ q : Fin d, |δ q| ≤ r := (mem_closedBall_pi_iff hr_pos.le).mp hx
    have hrow_i := of_decide_eq_true (hrow_chk i)
    -- Unpack the three integer accumulators in `checkKrawczykRow`:
    let scaleJac : ℤ := (2 : ℤ) ^ pJac
    let scaleHes : ℤ := (2 : ℤ) ^ pHes
    let xJac : Fin d → DI := fun q ↦ DI.reprec pRes pJac (DI.point (xHatInt q))
    let xHes : Fin d → DI := fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))
    let jacArr : Array (EdgeJacCache d) :=
      Array.ofFn fun k : Fin d ↦ mkEdgeJacCache scaleJac s5Jac (edges k) xJac
    let hesArr : Array (EdgeHesCache d) :=
      Array.ofFn fun k : Fin d ↦ mkEdgeHesCache scaleHes s5Hes (edges k) xHes
    let AHes : Array DI :=
      Array.ofFn fun k : Fin d ↦ DI.reprec pJac pHes (DI.point (AInt i k))
    have hc_mem : ∀ j : Fin d,
        DI.Mem pJac (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j)
          (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
            (DI.finSum fun k : Fin d ↦
              DI.mulS scaleJac (DI.point (AInt i k))
                (evalEdgeJacEntry scaleJac s5Jac (jacArr[k.1]'(by simp [jacArr])) j))) := by
      intro j
      have hdiag : DI.Mem pJac ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
          (if i == j then DI.constS scaleJac 1 else DI.zero) := by
        by_cases hij : i = j
        · subst hij; simpa [Matrix.one_apply] using DI.mem_constS (p := pJac) rfl 1
        · simp [hij, DI.mem_zero]
      have hmul : DI.Mem pJac ((A * edgeSystemJ edges xHat) i j)
          (DI.finSum fun k : Fin d ↦
            DI.mulS scaleJac (DI.point (AInt i k))
              (evalEdgeJacEntry scaleJac s5Jac (jacArr[k.1]'(by simp [jacArr])) j)) := by
        rw [Matrix.mul_apply]
        refine DI.mem_finSum _ _ fun k ↦ ?_
        dsimp only [jacArr]; rw [Array.getElem_ofFn]
        exact DI.mem_mulS rfl (DI.mem_point pJac (AInt i k))
          (mem_evalEdgeJacEntry rfl hs5Jac edges
            (fun q ↦ DI.mem_reprec (DI.mem_point pRes (xHatInt q))) k j)
      exact DI.mem_sub hdiag hmul
    have hh_mem : ∀ j q : Fin d,
        DI.Mem pHes (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q)
          (DI.finSum fun k : Fin d ↦
            DI.mulS scaleHes (AHes[k.1]'(by simp [AHes]))
              (evalEdgeHesEntry scaleHes s5Hes (hesArr[k.1]'(by simp [hesArr])) j q)) := by
      intro j q
      refine DI.mem_finSum _ _ fun k ↦ ?_
      dsimp only [AHes, hesArr]; rw [Array.getElem_ofFn, Array.getElem_ofFn]
      exact DI.mem_mulS rfl (DI.mem_reprec (DI.mem_point pJac (AInt i k)))
        (mem_evalEdgeHesEntry rfl hs5Hes edges
          (fun m ↦ DI.mem_reprec (DI.mem_point pRes (xHatInt m))) k j q)
    -- Pointwise triangle inequality on `(1 - A * J(xHat + δ)) i j`:
    have hentry_le : ∀ j : Fin d,
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j| +
        (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
      intro j
      have hdecomp :
          ((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j =
          ((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j -
          (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q) -
          (∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, hx_eq]
        have hdiff_k : ∑ k : Fin d, A i k * edgeSystemJ edges (xHat + δ) k j -
            ∑ k : Fin d, A i k * edgeSystemJ edges xHat k j =
            (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q) +
            ∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∀ k : Fin d,
              A i k * edgeSystemJ edges (xHat + δ) k j - A i k * edgeSystemJ edges xHat k j =
              (∑ q : Fin d, A i k * edgeSystemH edges xHat k j q * δ q) +
              A i k * edgeSystemQ edges xHat δ k j := fun k ↦ by
            rw [← mul_sub, edgeSystemJ_taylor_decomp, mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun q _ ↦ by ring
          rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_mul]
        linarith
      rw [hdecomp]
      have hlin_abs : |∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q| ≤
          (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r := by
        calc |∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q|
            ≤ ∑ q : Fin d, |(∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q| * |δ q| :=
              Finset.sum_congr rfl fun q _ ↦ abs_mul _ _
          _ ≤ ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q| * r :=
              Finset.sum_le_sum fun q _ ↦
                mul_le_mul_of_nonneg_left (hδ_le q) (abs_nonneg _)
          _ = (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r :=
              (Finset.sum_mul _ _ _).symm
      have hrem_abs : |∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j| ≤
          (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
        calc |∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j|
            ≤ ∑ k : Fin d, |A i k * edgeSystemQ edges xHat δ k j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin d, |A i k| * |edgeSystemQ edges xHat δ k j| :=
              Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
          _ ≤ ∑ k : Fin d, |A i k| * (6912 * r ^ 2) :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left
                  (abs_edgeSystemQ_le_of_check hs5Hes edges xHatInt hreg hr_pos.le hr_le1 hδ_le k j)
                  (abs_nonneg _)
          _ = (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := (Finset.sum_mul _ _ _).symm
      have htri1 := abs_sub
        (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j -
          ∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q)
        (∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j)
      have htri2 := abs_sub
        (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j)
        (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q)
      linarith
    -- Sum over `j : Fin d` and lift integer inequality `hrow_i`:
    set cErrZ : ℤ := ∑ j : Fin d,
      (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
        (DI.finSum fun k : Fin d ↦
          DI.mulS scaleJac (DI.point (AInt i k))
            (evalEdgeJacEntry scaleJac s5Jac (jacArr[k.1]'(by simp [jacArr])) j))).absUb
    set hErrZ : ℤ := ∑ j : Fin d, ∑ q : Fin d,
      (DI.finSum fun k : Fin d ↦
        DI.mulS scaleHes (AHes[k.1]'(by simp [AHes]))
          (evalEdgeHesEntry scaleHes s5Hes (hesArr[k.1]'(by simp [hesArr])) j q)).absUb
    set aRowZ : ℤ := ∑ k : Fin d, |AInt i k|
    have hrow_sum_eq :
        (cErrZ * rDen * rDen + hErrZ * (2 : ℤ) ^ (pJac - pHes) * rDen +
          6912 * (d : ℤ) * aRowZ) * θDen ≤ θNum * scaleJac * rDen * rDen := by
      simpa only [checkKrawczykRow, fin_foldl_add_eq_sum, zero_add, cErrZ, hErrZ, aRowZ,
        scaleJac, scaleHes, xJac, xHes, jacArr, hesArr, AHes] using hrow_i
    have hpJac_pos : (0 : ℝ) < (2 : ℝ) ^ pJac := krawczyk_pow_two_pos pJac
    have hpHes_pos : (0 : ℝ) < (2 : ℝ) ^ pHes := krawczyk_pow_two_pos pHes
    have hc_sum : (∑ j : Fin d,
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) * (2 : ℝ) ^ pJac ≤
        (cErrZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [cErrZ]
      exact Finset.sum_le_sum fun j _ ↦ DI.abs_le_absUb (hc_mem j)
    have hh_sum : (∑ j : Fin d, ∑ q : Fin d,
        |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * (2 : ℝ) ^ pHes ≤ (hErrZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [hErrZ]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ ↦ DI.abs_le_absUb (hh_mem j q)
    have ha_sum : (∑ k : Fin d, |A i k|) * (2 : ℝ) ^ pJac = (aRowZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [aRowZ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [A]
      rw [abs_div, abs_of_pos hpJac_pos, div_mul_cancel₀ _ hpJac_pos.ne']
    have hsum_j : ∑ j : Fin d,
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤
        (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
      calc ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j|
          ≤ ∑ j : Fin d,
              (|((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j| +
                (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
                (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hentry_le j
        _ = (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
            (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
            (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_split : (2 : ℝ) ^ pJac = (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) := by
      rw [← pow_add, Nat.add_sub_of_le hph]
    have hrow_R : ((cErrZ : ℝ) * (rDen : ℝ) * (rDen : ℝ) +
        (hErrZ : ℝ) * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) +
        6912 * (d : ℝ) * (aRowZ : ℝ)) * (θDen : ℝ) ≤
        (θNum : ℝ) * (2 : ℝ) ^ pJac * (rDen : ℝ) * (rDen : ℝ) := by
      exact_mod_cast hrow_sum_eq
    have hmul_pos : 0 < (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ) := by positivity
    have hcomb : ((∑ j : Fin d,
          |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) *
        ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) ≤
        θ * ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) := by
      have hlhs_eq : ((∑ j : Fin d,
            |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
          (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
          (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) *
          ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) =
          ((∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) *
              (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 +
            (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) *
              (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) +
            6912 * (d : ℝ) * ((∑ k : Fin d, |A i k|) * (2 : ℝ) ^ pJac)) * (θDen : ℝ) := by
        dsimp [r]
        rw [hpow_split]
        field_simp [hrDen_pos.ne']
      have hrhs_eq : θ * ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) =
          (θNum : ℝ) * (2 : ℝ) ^ pJac * (rDen : ℝ) * (rDen : ℝ) := by
        dsimp [θ]
        field_simp [hθDen_pos.ne']
      rw [hlhs_eq, hrhs_eq]
      have h1 : (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) *
          (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 ≤ (cErrZ : ℝ) * (rDen : ℝ) * (rDen : ℝ) := by
        have := mul_le_mul_of_nonneg_right hc_sum (sq_nonneg (rDen : ℝ))
        linarith
      have h2 : (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) *
          (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) ≤
          (hErrZ : ℝ) * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) := by
        have hpos_f : 0 ≤ (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hh_sum hpos_f
        linarith
      rw [ha_sum]
      nlinarith
    have hle_theta : (∑ j : Fin d,
          |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) ≤ θ := by
      nlinarith
    exact hsum_j.trans hle_theta
  exact ⟨hres, hcontr, krawczyk_existsUnique_root (edgeSystemF edges) (edgeSystemJ edges)
    xHat hr_pos hη_nn hθ_nn hθ_lt1 A (fun x _ ↦ edgeSystemF_hasFDerivAt edges x) hres hcontr hself⟩

/-! ### 6. Fast Sparse Table-Based Krawczyk Certificate Checkers (O(1) Kernel Depth) -/

/-- Sparse-skipping `Fin d` linear combination of dyadic intervals: skips entries equal to `[0,0]`
so zero Jacobian/Hessian entries incur zero `DI.mulS` or `DI.reprec` work in the Lean kernel. -/
def finSumSkip {d : ℕ} (coeff : Fin d → DI) (entry : Fin d → DI) (scale : ℤ) : DI :=
  Fin.foldl d (fun acc k ↦
    let e := entry k
    if e.isZero then acc else DI.add acc (DI.mulS scale (coeff k) e)) DI.zero

-- tier: T1
theorem mem_finSumSkip {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {cR eR : Fin d → ℝ} {cI eI : Fin d → DI}
    (hc : ∀ k, DI.Mem p (cR k) (cI k)) (he : ∀ k, DI.Mem p (eR k) (eI k)) :
    DI.Mem p (∑ k : Fin d, cR k * eR k) (finSumSkip cI eI scale) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ d),
      DI.Mem p (∑ k : Fin m, cR ⟨k.1, lt_of_lt_of_le k.2 hm⟩ * eR ⟨k.1, lt_of_lt_of_le k.2 hm⟩)
        (Fin.foldl m (fun acc k ↦
          let e := eI ⟨k.1, lt_of_lt_of_le k.2 hm⟩
          if e.isZero then acc
          else DI.add acc (DI.mulS scale (cI ⟨k.1, lt_of_lt_of_le k.2 hm⟩) e)) DI.zero) := by
    intro m hm
    induction m with
    | zero => simp [DI.mem_zero]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.foldl_succ_last]
      have hprev := ih (Nat.le_of_succ_le hm)
      dsimp only
      let idx : Fin d := ⟨k, hm⟩
      have hidx : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hm⟩ : Fin d) = idx := rfl
      rw [hidx]
      cases hz : (eI idx).isZero
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact DI.mem_add hprev (DI.mem_mulS hscale (hc idx) (he idx))
      · simp only [↓reduceIte]
        have he0 : eR idx = 0 := DI.mem_eq_zero_of_isZero (he idx) hz
        simpa [he0] using hprev
  simpa [finSumSkip] using hgen d le_rfl

/-- Per-edge residual enclosure checker: verifies `evalEdgeFDI` is contained in `FTab k`. -/
def checkEdgeFEntry {d : ℕ} (pRes : ℕ) (s5Res : DI) (edges : Fin d → EdgeSpec d)
    (xHatInt : Fin d → ℤ) (FTab : Fin d → DI) (k : Fin d) : Bool :=
  let scaleRes : ℤ := DI.pow2Z pRes
  let xRes : Fin d → DI := fun q ↦ DI.point (xHatInt q)
  (evalEdgeFDI scaleRes s5Res (edges k) xRes).subset (FTab k)

/-- Fast residual bound checker using a verified residual table `FTab`. -/
def checkKrawczykResidualFromTable {d : ℕ} (pRes pJac : ℕ) (FTab : Fin d → DI)
    (AInt : Fin d → Fin d → ℤ) (ηNum ηDen : ℤ) (i : Fin d) : Bool :=
  let scaleRes : ℤ := DI.pow2Z pRes
  let acc := DI.finSum fun k : Fin d ↦
    DI.mulS scaleRes (DI.reprec pJac pRes (DI.point (AInt i k))) (FTab k)
  acc.absUb * ηDen ≤ ηNum * scaleRes

/-- Per-edge Jacobian row checker: verifies `evalEdgeJacEntry` is contained in `JTab k j` for all
`j : Fin d`, computing `mkEdgeJacCache` once per edge `k`. -/
def checkEdgeJacRow {d : ℕ} (pRes pJac : ℕ) (s5Jac : DI) (edges : Fin d → EdgeSpec d)
    (xHatInt : Fin d → ℤ) (JTab : Fin d → Fin d → DI) (k : Fin d) : Bool :=
  let scaleJac : ℤ := DI.pow2Z pJac
  let xJac : Fin d → DI := fun q ↦ DI.reprec pRes pJac (DI.point (xHatInt q))
  let cache := mkEdgeJacCache scaleJac s5Jac (edges k) xJac
  (List.finRange d).all fun j ↦ (evalEdgeJacEntry scaleJac s5Jac cache j).subset (JTab k j)

/-- Per-edge Hessian slice checker: verifies `evalEdgeHesEntry` is contained in `HTab k j q` for
all `j, q : Fin d`, computing `mkEdgeHesCache` once per edge `k`. -/
def checkEdgeHesSlice {d : ℕ} (pRes pHes : ℕ) (s5Hes : DI) (edges : Fin d → EdgeSpec d)
    (xHatInt : Fin d → ℤ) (HTab : Fin d → Fin d → Fin d → DI) (k : Fin d) : Bool :=
  let scaleHes : ℤ := DI.pow2Z pHes
  let xHes : Fin d → DI := fun q ↦ DI.reprec pRes pHes (DI.point (xHatInt q))
  let cache := mkEdgeHesCache scaleHes s5Hes (edges k) xHes
  (List.finRange d).all fun j ↦
    (List.finRange d).all fun q ↦ (evalEdgeHesEntry scaleHes s5Hes cache j q).subset (HTab k j q)

/-- Fast per-row Krawczyk contraction checker using verified sparse tables `JTab` and `HTab`
with zero `Array.ofFn` overhead and sparse zero-skipping. -/
def checkKrawczykRowFromTables {d : ℕ} (pJac pHes : ℕ) (AInt : Fin d → Fin d → ℤ)
    (JTab : Fin d → Fin d → DI) (HTab : Fin d → Fin d → Fin d → DI)
    (rDen θNum θDen : ℤ) (i : Fin d) : Bool :=
  let scaleJac : ℤ := DI.pow2Z pJac
  let scaleHes : ℤ := DI.pow2Z pHes
  let shiftJH : ℤ := DI.pow2Z (pJac - pHes)
  let cErr : ℤ :=
    Fin.foldl d (fun sumJ j ↦
      let aj := finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac
      let diag := if i == j then DI.constS scaleJac 1 else DI.zero
      sumJ + (DI.sub diag aj).absUb) 0
  let hErr : ℤ :=
    Fin.foldl d (fun sumJ j ↦
      sumJ + Fin.foldl d (fun sumQ q ↦
        let ah := finSumSkip
          (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
          (fun k ↦ HTab k j q) scaleHes
        sumQ + ah.absUb) 0) 0
  let aRow : ℤ := Fin.foldl d (fun s k ↦ s + |AInt i k|) 0
  let lhs := (cErr * rDen * rDen + hErr * shiftJH * rDen + 6912 * (d : ℤ) * aRow) * θDen
  let rhs := θNum * scaleJac * rDen * rDen
  lhs ≤ rhs

-- tier: T2
/-- **Master Table-Verified Dyadic Krawczyk Certificate Theorem**:
splits Jacobian and Hessian evaluation into per-edge soundness checks (`checkEdgeJacRow`,
`checkEdgeHesSlice`) and fast sparse per-row contraction checks (`checkKrawczykRowFromTables`),
then discharges unique root existence via `krawczyk_existsUnique_root`. -/
theorem krawczyk_edgeSystem_cert_via_tables {d pRes pJac pHes : ℕ}
    (hpHes_le : pHes ≤ pJac)
    {s5Res s5Jac s5Hes : DI}
    (hs5Res : DI.Mem pRes (Real.sqrt 5) s5Res)
    (hs5Jac : DI.Mem pJac (Real.sqrt 5) s5Jac)
    (hs5Hes : DI.Mem pHes (Real.sqrt 5) s5Hes)
    (edges : Fin d → EdgeSpec d) (xHatInt : Fin d → ℤ) (AInt : Fin d → Fin d → ℤ)
    (FTab : Fin d → DI) (JTab : Fin d → Fin d → DI) (HTab : Fin d → Fin d → Fin d → DI)
    {rDen ηNum ηDen θNum θDen : ℤ}
    (hrDen : 1 ≤ rDen) (hηNum : 0 ≤ ηNum) (hηDen : 0 < ηDen)
    (hθNum : 0 ≤ θNum) (hθDen : 0 < θDen) (hθ_lt : θNum < θDen)
    (hself_int : ηNum * θDen * rDen + θNum * ηDen ≤ ηDen * θDen)
    (hreg : checkEdgeSpecRegular pRes pHes s5Hes edges xHatInt = true)
    (hF_chk : ∀ k : Fin d, checkEdgeFEntry pRes s5Res edges xHatInt FTab k = true)
    (hres_chk : ∀ i : Fin d,
      checkKrawczykResidualFromTable pRes pJac FTab AInt ηNum ηDen i = true)
    (hJ_chk : ∀ k : Fin d, checkEdgeJacRow pRes pJac s5Jac edges xHatInt JTab k = true)
    (hH_chk : ∀ k : Fin d, checkEdgeHesSlice pRes pHes s5Hes edges xHatInt HTab k = true)
    (hrow_chk : ∀ i : Fin d,
      checkKrawczykRowFromTables pJac pHes AInt JTab HTab rDen θNum θDen i = true) :
    let xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (AInt i j : ℝ) / (2 : ℝ) ^ pJac
    let r : ℝ := 1 / (rDen : ℝ)
    let η : ℝ := (ηNum : ℝ) / (ηDen : ℝ)
    let θ : ℝ := (θNum : ℝ) / (θDen : ℝ)
    (∀ i : Fin d, |(A.mulVec (edgeSystemF edges xHat)) i| ≤ η) ∧
    (∀ x ∈ Metric.closedBall xHat r, ∀ i : Fin d,
      ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤ θ) ∧
    (∃! xStar : Fin d → ℝ, xStar ∈ Metric.closedBall xHat r ∧ edgeSystemF edges xStar = 0) := by
  dsimp only
  set xHat : Fin d → ℝ := fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes
  set A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (AInt i j : ℝ) / (2 : ℝ) ^ pJac
  set r : ℝ := 1 / (rDen : ℝ)
  set η : ℝ := (ηNum : ℝ) / (ηDen : ℝ)
  set θ : ℝ := (θNum : ℝ) / (θDen : ℝ)
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hrDen)
  have hηDen_pos : (0 : ℝ) < (ηDen : ℝ) := Int.cast_pos.mpr hηDen
  have hθDen_pos : (0 : ℝ) < (θDen : ℝ) := Int.cast_pos.mpr hθDen
  have hr_pos : 0 < r := one_div_pos.mpr hrDen_pos
  have hr_le1 : r ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (rDen : ℝ) := by exact_mod_cast hrDen
    exact (div_le_one hrDen_pos).mpr h1
  have hη_nn : 0 ≤ η := div_nonneg (by exact_mod_cast hηNum) hηDen_pos.le
  have hθ_nn : 0 ≤ θ := div_nonneg (by exact_mod_cast hθNum) hθDen_pos.le
  have hθ_lt1 : θ < 1 := (div_lt_one hθDen_pos).mpr (Int.cast_lt.mpr hθ_lt)
  have hself : η + θ * r ≤ r := by
    have hselfR : (ηNum : ℝ) * (θDen : ℝ) * (rDen : ℝ) + (θNum : ℝ) * (ηDen : ℝ) ≤
        (ηDen : ℝ) * (θDen : ℝ) := by exact_mod_cast hself_int
    have hden_pos : 0 < (ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ) := by positivity
    have hmul : ((ηNum : ℝ) / (ηDen : ℝ) + (θNum : ℝ) / (θDen : ℝ) * (1 / (rDen : ℝ))) *
        ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) ≤
        (1 / (rDen : ℝ)) * ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) := by
      have h1 : ((ηNum : ℝ) / (ηDen : ℝ) + (θNum : ℝ) / (θDen : ℝ) * (1 / (rDen : ℝ))) *
          ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) =
          (ηNum : ℝ) * (θDen : ℝ) * (rDen : ℝ) + (θNum : ℝ) * (ηDen : ℝ) := by
        field_simp [hηDen_pos.ne', hθDen_pos.ne', hrDen_pos.ne']
      have h2 : (1 / (rDen : ℝ)) * ((ηDen : ℝ) * (θDen : ℝ) * (rDen : ℝ)) =
          (ηDen : ℝ) * (θDen : ℝ) := by
        field_simp [hrDen_pos.ne']
      linarith
    nlinarith
  -- Table soundness: `FTab`, `JTab`, `HTab` enclose exact real `F`, `J`, `H` at `xHat`:
  have hF_mem : ∀ k : Fin d, DI.Mem pRes (edgeSystemF edges xHat k) (FTab k) := fun k ↦
    DI.mem_of_subset
      (mem_evalEdgeFDI (DI.pow2Z_eq pRes) hs5Res (edges k) fun q ↦ DI.mem_point pRes (xHatInt q))
      (hF_chk k)
  have hJ_mem : ∀ k j : Fin d, DI.Mem pJac (edgeSystemJ edges xHat k j) (JTab k j) := fun k j ↦
    DI.mem_of_subset
      (mem_evalEdgeJacEntry (DI.pow2Z_eq pJac) hs5Jac edges
        (fun q ↦ DI.mem_reprec (DI.mem_point pRes (xHatInt q))) k j)
      (List.all_eq_true.mp (hJ_chk k) j (List.mem_finRange j))
  have hH_mem : ∀ k j q : Fin d, DI.Mem pHes (edgeSystemH edges xHat k j q) (HTab k j q) :=
    fun k j q ↦
      DI.mem_of_subset
        (mem_evalEdgeHesEntry (DI.pow2Z_eq pHes) hs5Hes edges
          (fun m ↦ DI.mem_reprec (DI.mem_point pRes (xHatInt m))) k j q)
        (List.all_eq_true.mp
          (List.all_eq_true.mp (hH_chk k) j (List.mem_finRange j)) q (List.mem_finRange q))
  -- 1. Residual bound:
  have hres : ∀ i : Fin d, |(A.mulVec (edgeSystemF edges xHat)) i| ≤ η := by
    intro i
    have hi_chk := of_decide_eq_true (hres_chk i)
    simp only [DI.pow2Z_eq] at hi_chk
    have hmem_acc : DI.Mem pRes (A.mulVec (edgeSystemF edges xHat) i)
        (DI.finSum fun k : Fin d ↦
          DI.mulS ((2 : ℤ) ^ pRes) (DI.reprec pJac pRes (DI.point (AInt i k))) (FTab k)) := by
      rw [Matrix.mulVec, dotProduct]
      exact DI.mem_finSum _ _ fun k ↦
        DI.mem_mulS rfl (DI.mem_reprec (DI.mem_point pJac (AInt i k))) (hF_mem k)
    have habs := DI.abs_le_absUb hmem_acc
    have hiR : ((DI.finSum fun k : Fin d ↦
        DI.mulS ((2 : ℤ) ^ pRes) (DI.reprec pJac pRes (DI.point (AInt i k)))
          (FTab k)).absUb : ℝ) * (ηDen : ℝ) ≤ (ηNum : ℝ) * (2 : ℝ) ^ pRes := by
      exact_mod_cast hi_chk
    have hpRes_pos : (0 : ℝ) < (2 : ℝ) ^ pRes := krawczyk_pow_two_pos pRes
    rw [show η = (ηNum : ℝ) / (ηDen : ℝ) from rfl, le_div_iff₀ hηDen_pos]
    nlinarith
  -- 2. Contraction bound:
  have hcontr : ∀ x ∈ Metric.closedBall xHat r, ∀ i : Fin d,
      ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤ θ := by
    intro x hx i
    set δ : Fin d → ℝ := x - xHat
    have hx_eq : x = xHat + δ := by dsimp [δ]; abel
    have hδ_le : ∀ q : Fin d, |δ q| ≤ r := (mem_closedBall_pi_iff hr_pos.le).mp hx
    have hrow_i := of_decide_eq_true (hrow_chk i)
    simp only [DI.pow2Z_eq] at hrow_i
    let scaleJac : ℤ := (2 : ℤ) ^ pJac
    let scaleHes : ℤ := (2 : ℤ) ^ pHes
    have hc_mem : ∀ j : Fin d,
        DI.Mem pJac (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j)
          (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
            (finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac)) := by
      intro j
      have hdiag : DI.Mem pJac ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
          (if i == j then DI.constS scaleJac 1 else DI.zero) := by
        by_cases hij : i = j
        · subst hij; simpa [Matrix.one_apply] using DI.mem_constS (p := pJac) rfl 1
        · have hne : (i == j) = false := beq_false_of_ne hij
          simpa [Matrix.one_apply, hij, hne] using DI.mem_zero pJac
      have hmul_j : DI.Mem pJac ((A * edgeSystemJ edges xHat) i j)
          (finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac) := by
        rw [Matrix.mul_apply]
        exact mem_finSumSkip (p := pJac) rfl (fun k ↦ DI.mem_point pJac (AInt i k))
          (fun k ↦ hJ_mem k j)
      simpa [Matrix.sub_apply] using DI.mem_sub hdiag hmul_j
    have hh_mem : ∀ j q : Fin d,
        DI.Mem pHes (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q)
          (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
            (fun k ↦ HTab k j q) scaleHes) := fun j q ↦
      mem_finSumSkip (p := pHes) rfl
        (fun k ↦ DI.mem_reprec (DI.mem_point pJac (AInt i k))) (fun k ↦ hH_mem k j q)
    have hentry : ∀ j : Fin d,
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤
          |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j| +
          (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
          (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
      intro j
      have hsplit : ((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j =
          ((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j -
          (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q) -
          ∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j := by
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        have hdiff_k : ∑ k : Fin d, A i k * edgeSystemJ edges x k j -
            ∑ k : Fin d, A i k * edgeSystemJ edges xHat k j =
            (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q) +
            ∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∀ k : Fin d,
              A i k * edgeSystemJ edges x k j - A i k * edgeSystemJ edges xHat k j =
                (∑ q : Fin d, A i k * edgeSystemH edges xHat k j q * δ q) +
                A i k * edgeSystemQ edges xHat δ k j := fun k ↦ by
            have hT := edgeSystemJ_taylor_decomp edges xHat δ k j
            rw [← hx_eq] at hT
            have h2 : edgeSystemJ edges x k j - edgeSystemJ edges xHat k j =
                (∑ q : Fin d, edgeSystemH edges xHat k j q * δ q) +
                edgeSystemQ edges xHat δ k j := hT
            calc A i k * edgeSystemJ edges x k j - A i k * edgeSystemJ edges xHat k j
                = A i k * (edgeSystemJ edges x k j - edgeSystemJ edges xHat k j) := by ring
              _ = A i k * ((∑ q : Fin d, edgeSystemH edges xHat k j q * δ q) +
                    edgeSystemQ edges xHat δ k j) := by rw [h2]
              _ = (∑ q : Fin d, A i k * edgeSystemH edges xHat k j q * δ q) +
                    A i k * edgeSystemQ edges xHat δ k j := by
                  rw [mul_add, Finset.mul_sum]
                  congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
          rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_mul]
        linarith
      rw [hsplit]
      have hlin_abs : |∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q| ≤
          (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r := by
        calc |∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q|
            ≤ ∑ q : Fin d, |(∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q| * r := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hδ_le q) (abs_nonneg _)
          _ = (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r := by
              rw [Finset.sum_mul]
      have hrem_abs : |∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j| ≤
          (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
        calc |∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j|
            ≤ ∑ k : Fin d, |A i k * edgeSystemQ edges xHat δ k j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin d, |A i k| * (6912 * r ^ 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_edgeSystemQ_le_of_check hs5Hes edges xHatInt hreg hr_pos.le hr_le1 hδ_le k j)
                (abs_nonneg _)
          _ = (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by rw [Finset.sum_mul]
      have htri1 := abs_sub
        (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j -
          ∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q)
        (∑ k : Fin d, A i k * edgeSystemQ edges xHat δ k j)
      have htri2 := abs_sub
        (((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j)
        (∑ q : Fin d, (∑ k : Fin d, A i k * edgeSystemH edges xHat k j q) * δ q)
      linarith
    set cErrZ : ℤ := ∑ j : Fin d,
      (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
        (finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac)).absUb
    set hErrZ : ℤ := ∑ j : Fin d, ∑ q : Fin d,
      (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
        (fun k ↦ HTab k j q) scaleHes).absUb
    set aRowZ : ℤ := ∑ k : Fin d, |AInt i k|
    have hc_sum : (∑ j : Fin d,
        |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) * (2 : ℝ) ^ pJac ≤
        (cErrZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [cErrZ]
      exact Finset.sum_le_sum fun j _ ↦ DI.abs_le_absUb (hc_mem j)
    have hh_sum : (∑ j : Fin d, ∑ q : Fin d,
        |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * (2 : ℝ) ^ pHes ≤ (hErrZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [hErrZ]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ ↦ DI.abs_le_absUb (hh_mem j q)
    have ha_sum : (∑ k : Fin d, |A i k|) * (2 : ℝ) ^ pJac = (aRowZ : ℝ) := by
      rw [Finset.sum_mul]
      push_cast [aRowZ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpJ : (0 : ℝ) < (2 : ℝ) ^ pJac := krawczyk_pow_two_pos pJac
      dsimp [A]
      rw [abs_div, abs_of_pos hpJ, div_mul_cancel₀ _ hpJ.ne']
    have hsum_j : ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j| ≤
        (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
      calc ∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges x) i j|
          ≤ ∑ j : Fin d, (|((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j| +
              (∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
              (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hentry j
        _ = (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
            (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
            (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hpow_split : (2 : ℝ) ^ pJac = (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) := by
      rw [← pow_add, Nat.add_sub_of_le hpHes_le]
    have hfold_c : Fin.foldl d (fun sumJ j ↦ sumJ +
        (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
          (finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac)).absUb) 0 =
        cErrZ := by
      simpa [cErrZ] using fin_foldl_add_eq_sum (fun j : Fin d ↦
        (DI.sub (if i == j then DI.constS scaleJac 1 else DI.zero)
          (finSumSkip (fun k ↦ DI.point (AInt i k)) (fun k ↦ JTab k j) scaleJac)).absUb) 0
    have hfold_h : Fin.foldl d (fun sumJ j ↦ sumJ +
        Fin.foldl d (fun sumQ q ↦ sumQ +
          (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
            (fun k ↦ HTab k j q) scaleHes).absUb) 0) 0 = hErrZ := by
      have hinner : ∀ j : Fin d,
          Fin.foldl d (fun sumQ q ↦ sumQ +
            (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
              (fun k ↦ HTab k j q) scaleHes).absUb) 0 =
          ∑ q : Fin d,
            (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
              (fun k ↦ HTab k j q) scaleHes).absUb := fun j ↦ by
        simpa using fin_foldl_add_eq_sum (fun q : Fin d ↦
          (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
            (fun k ↦ HTab k j q) scaleHes).absUb) 0
      simpa [hErrZ, hinner] using fin_foldl_add_eq_sum (fun j : Fin d ↦
        ∑ q : Fin d,
          (finSumSkip (fun k ↦ DI.reprec pJac pHes (DI.point (AInt i k)))
            (fun k ↦ HTab k j q) scaleHes).absUb) 0
    have hfold_a : Fin.foldl d (fun s k ↦ s + |AInt i k|) 0 = aRowZ := by
      simpa [aRowZ] using fin_foldl_add_eq_sum (fun k : Fin d ↦ |AInt i k|) 0
    have hrow_sum_eq : (cErrZ * rDen * rDen + hErrZ * (2 : ℤ) ^ (pJac - pHes) * rDen +
        6912 * (d : ℤ) * aRowZ) * θDen ≤ θNum * (2 : ℤ) ^ pJac * rDen * rDen := by
      dsimp only [scaleJac, scaleHes] at hfold_c hfold_h
      rw [hfold_c, hfold_h, hfold_a] at hrow_i
      exact hrow_i
    have hrowR : ((cErrZ : ℝ) * (rDen : ℝ) * (rDen : ℝ) +
        (hErrZ : ℝ) * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) +
        6912 * (d : ℝ) * (aRowZ : ℝ)) * (θDen : ℝ) ≤
        (θNum : ℝ) * (2 : ℝ) ^ pJac * (rDen : ℝ) * (rDen : ℝ) := by
      exact_mod_cast hrow_sum_eq
    have hmul_pos : 0 < (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ) := by positivity
    have hcomb : ((∑ j : Fin d,
          |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) *
        ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) ≤
        θ * ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) := by
      have hlhs_eq : ((∑ j : Fin d,
            |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
          (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
          (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2)) *
          ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) =
          ((∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) *
              (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 +
            (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) *
              (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) +
            6912 * (d : ℝ) * ((∑ k : Fin d, |A i k|) * (2 : ℝ) ^ pJac)) * (θDen : ℝ) := by
        dsimp [r]
        rw [hpow_split]
        field_simp [hrDen_pos.ne']
      have hrhs_eq : θ * ((2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 * (θDen : ℝ)) =
          (θNum : ℝ) * (2 : ℝ) ^ pJac * (rDen : ℝ) * (rDen : ℝ) := by
        dsimp [θ]
        field_simp [hθDen_pos.ne']
      rw [hlhs_eq, hrhs_eq]
      have h1 : (∑ j : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) *
          (2 : ℝ) ^ pJac * (rDen : ℝ) ^ 2 ≤ (cErrZ : ℝ) * (rDen : ℝ) * (rDen : ℝ) := by
        have := mul_le_mul_of_nonneg_right hc_sum (sq_nonneg (rDen : ℝ))
        linarith
      have h2 : (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) *
          (2 : ℝ) ^ pHes * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) ≤
          (hErrZ : ℝ) * (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) := by
        have hpos_f : 0 ≤ (2 : ℝ) ^ (pJac - pHes) * (rDen : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hh_sum hpos_f
        linarith
      rw [ha_sum]
      nlinarith
    have hle_theta : (∑ j : Fin d,
          |((1 : Matrix (Fin d) (Fin d) ℝ) - A * edgeSystemJ edges xHat) i j|) +
        (∑ j : Fin d, ∑ q : Fin d, |∑ k : Fin d, A i k * edgeSystemH edges xHat k j q|) * r +
        (d : ℝ) * (∑ k : Fin d, |A i k|) * (6912 * r ^ 2) ≤ θ := by
      nlinarith
    exact hsum_j.trans hle_theta
  exact ⟨hres, hcontr, krawczyk_existsUnique_root (edgeSystemF edges) (edgeSystemJ edges)
    xHat hr_pos hη_nn hθ_nn hθ_lt1 A (fun x _ ↦ edgeSystemF_hasFDerivAt edges x) hres hcontr hself⟩

end EdgeSystem

end RoughRicciPolytopes

end

