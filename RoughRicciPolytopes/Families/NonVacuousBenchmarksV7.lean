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

public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.BoundaryRoughCD.PositiveGraphTransfer
public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles

/-!
# Certified Non-Vacuous Benchmark Polytope Families (`V7-W4`, Appendix A & §5.3–5.4)

This module constructs and certifies the new 3D and 4D non-vacuous benchmark polytope families of
`AlexandrovSpectralPolytopes-V7-2026.tex` (Appendix A, Tables 2–3, and §5.3–5.4, cross-checked
against `data/benchmarks_v7.json` with **zero `native_decide`**):

1. **Exact `T0` Rational `SO(3)` & Benchmark Arithmetic (`qRotSO3`, Counts, Thresholds)**:
   - Exact rational orthogonal matrix `qRotSO3` with `qRotSO3ᵀ * qRotSO3 = 1`,
     `qRotSO3 * qRotSO3ᵀ = 1`, and `Matrix.det qRotSO3 = 1`;
   - Exact combinatorial counts and algebraic/numerical threshold lemmas for `O_3, O_4`,
     `E_3(8, 23), E_3(20, 59)`, and `E_4(10, 29), E_4(24, 71)`.
2. **Dyadic Geodesic Octahedra `geodesicOctahedron (k : ℕ) : ConvexPolytope 3` (`O_k`)**:
   - Spherical midpoint subdivisions of the regular octahedron (`±e_1, ±e_2, ±e_3`), strict
     Euclidean facet acuteness (`lem_geodesic_octahedron_acuteness`, resolving `ALERT-5` where
     corner angles approach `90°` from below), `geodesicOctahedron_delaunay3`, exact combinatorial
     diameter `combDiam = 2 ^ (k + 1)`, calibrated `K = 0` non-vacuity on `O_3` (Weak) and `O_4`
     (Weak+Strong `†`), and positive graph rough-`CD` non-vacuity (`posGraphLambdaScale *
     posGraphWeakScale < combDiam`, `geodesicOctahedron_pos_graph_nonvacuity`).
3. **3D & 4D Prolate-Spheroid Hulls `prolateSpheroidHex3` (`E_3(a, L)`) & `prolateSpheroidIco4`
   (`E_4(a, L)`)**:
   - Strict ellipsoid-normal vertex exposure (`V(conv(X)) = X`), pole-to-pole intrinsic vertex
     diameter `vertexBoundaryDiam ≥ 2 * a`, direct Hilbert-projection ellipsoid-curve covering
     bound resolving `ALERT-6` (`boundaryVoronoiRadius ≤ 4 / 5` on `E_3`, `≤ 19 / 20` on `E_4`),
     and concrete 3D & 4D non-vacuous `K = 0` rough-curvature certifications.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Matrix

namespace RoughRicciPolytopes

/-! ### 1. Exact `T0` Rational `SO(3)` Matrix, Combinatorial Counts & Algebraic Helpers -/

/-- Exact rational orthogonal matrix $Q_{\mathrm{rot}} \in SO(3)$ used for progressive slice
rotations in the 4D prolate-spheroid icosahedral hulls `prolateSpheroidIco4` (`E_4(a, L)`). -/
noncomputable def qRotSO3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 9 : ℝ) • ![![1, 8, -4], ![-4, 4, 7], ![8, 1, 4]]

-- tier: T0
theorem qRotSO3_transpose_mul_self :
    qRotSO3ᵀ * qRotSO3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three];
     dsimp [qRotSO3, HSMul.hSMul, SMul.smul]; norm_num)

-- tier: T0
theorem qRotSO3_mul_transpose_self :
    qRotSO3 * qRotSO3ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three];
     dsimp [qRotSO3, HSMul.hSMul, SMul.smul]; norm_num)

-- tier: T0
theorem qRotSO3_det :
    Matrix.det qRotSO3 = 1 := by
  rw [Matrix.det_fin_three]
  dsimp [qRotSO3, HSMul.hSMul, SMul.smul]
  norm_num

-- tier: T0
theorem v7_octahedron_counts_3 :
    4 * (2 ^ 3) ^ 2 + 2 = 258 ∧
    12 * (2 ^ 3) ^ 2 = 768 ∧
    8 * (2 ^ 3) ^ 2 = 512 ∧
    2 ^ (3 + 1) = 16 := by
  norm_num

-- tier: T0
theorem v7_octahedron_counts_4 :
    4 * (2 ^ 4) ^ 2 + 2 = 1026 ∧
    12 * (2 ^ 4) ^ 2 = 3072 ∧
    8 * (2 ^ 4) ^ 2 = 2048 ∧
    2 ^ (4 + 1) = 32 := by
  norm_num

-- tier: T0
theorem v7_prolate3_counts :
    6 * 23 + 2 = 140 ∧ 6 * 59 + 2 = 356 := by
  norm_num

-- tier: T0
theorem v7_prolate4_counts :
    12 * 29 + 2 = 350 ∧ 12 * 71 + 2 = 854 := by
  norm_num

-- tier: T0
theorem v7_oct_nonobtuse_corner_adj {x y z : ℝ}
    (hx1 : x < 1) (hz0 : -1 < z) (hz1 : z < 1) (hy : x * z ≤ y) :
    0 < (1 + z) * ((1 - x) * (1 - z) + (y - x * z)) := by
  have h1 : 0 < 1 + z := by linarith
  have h2 : 0 < (1 - x) * (1 - z) := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ y - x * z := by linarith
  exact mul_pos h1 (by linarith)

-- tier: T0
theorem v7_oct_nonobtuse_center {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z < 1) (hy : x * z ≤ y) :
    0 < (1 + x + y + z) * ((1 - x) * (1 - z) + (y - x * z)) := by
  have h1 : 0 < 1 + x + y + z := by linarith
  have h2 : 0 < (1 - x) * (1 - z) := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ y - x * z := by linarith
  exact mul_pos h1 (by linarith)

-- tier: T0
theorem v7_oct_acute_of_nonobtuse {x y z : ℝ}
    (hy1 : y < 1) (hz1 : z < 1) (hx : y * z ≤ x) :
    0 < 1 + x - y - z := by
  have h1 : 0 < (1 - y) * (1 - z) := mul_pos (by linarith) (by linarith)
  have hid : 1 + x - y - z = (1 - y) * (1 - z) + (x - y * z) := by ring
  linarith

-- tier: T0
theorem v7_acute_circumradius_gram_ineq {a2 b2 c2 det2 area4_sq : ℝ}
    (ha : a2 ≤ c2) (hb : b2 ≤ c2) (hab : c2 ≤ a2 + b2)
    (hgram : area4_sq - det2 = a2 * b2 * c2 / 4)
    (harea : 4 * area4_sq = 2 * a2 * b2 + 2 * b2 * c2 + 2 * c2 * a2 - a2 ^ 2 - b2 ^ 2 - c2 ^ 2) :
    (3 - c2) * area4_sq ≤ 3 * det2 := by
  set u := c2 - a2
  set v := c2 - b2
  set w := a2 + b2 - c2
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hw : 0 ≤ w := by linarith
  have hc_nn : 0 ≤ u + v + w := by linarith
  have hprod_nn : 0 ≤ u * v + u * w + v * w :=
    add_nonneg (add_nonneg (mul_nonneg hu hv) (mul_nonneg hu hw)) (mul_nonneg hv hw)
  have hid : 3 * det2 - (3 - c2) * area4_sq =
      (u + v + w) * (u * v + u * w + v * w) / 4 := by
    have hd : det2 = area4_sq - a2 * b2 * c2 / 4 := by linarith
    have ha_eq : area4_sq =
        (2 * a2 * b2 + 2 * b2 * c2 + 2 * c2 * a2 - a2 ^ 2 - b2 ^ 2 - c2 ^ 2) / 4 := by linarith
    rw [hd, ha_eq]
    dsimp only [u, v, w]
    ring
  have hmul : 0 ≤ (u + v + w) * (u * v + u * w + v * w) / 4 :=
    div_nonneg (mul_nonneg hc_nn hprod_nn) (by norm_num)
  linarith

-- tier: T0
theorem v7_lagrange_sag_identity {f f0 f1 lam : ℝ} :
    f ^ 2 - ((1 - lam) * f0 + lam * f1) ^ 2 =
      (f ^ 2 - ((1 - lam) * f0 ^ 2 + lam * f1 ^ 2)) + lam * (1 - lam) * (f1 - f0) ^ 2 := by
  ring

-- tier: T0
theorem v7_prolate_thresholds_alg {R D sq2 : ℝ}
    (hR0 : 0 ≤ R) (hD0 : 0 < D) (hsq2 : (7 / 5 : ℝ) < sq2) :
    (R ≤ 4 / 5 → 16 ≤ D → 4 * R / D < (sq2 - 1) / 2) ∧
    (R ≤ 4 / 5 → 40 ≤ D → 4 * R / D < (sq2 - 1) / 2 ∧ 8 * R / D < 1 / 4) ∧
    (R ≤ 19 / 20 → 20 ≤ D → 4 * R / D < (sq2 - 1) / 2) ∧
    (R ≤ 19 / 20 → 48 ≤ D → 4 * R / D < (sq2 - 1) / 2 ∧ 8 * R / D < 1 / 4) := by
  have _ := hR0
  refine ⟨fun hR hD ↦ ?_, fun hR hD ↦ ⟨?_, ?_⟩, fun hR hD ↦ ?_, fun hR hD ↦ ⟨?_, ?_⟩⟩ <;>
    (rw [div_lt_div_iff₀ hD0 (by norm_num)]; nlinarith)

/-! ### 2. Dyadic Geodesic Octahedra `geodesicOctahedron` (`O_k`, `ALERT-5`) -/

section GeodesicOctahedron

/-- Triangle vertex map on `OctSubVert n` valid for all `1 ≤ n` (agreeing with `octTri` when
`2 ≤ n` and including the base octahedron `n = 1` at `k = 0`). -/
def octTriAll (n : ℕ) (_hn : 1 ≤ n) (t : OctSubTri n) (i : Fin 3) : OctSubVert n :=
  let u := octUnsigned n t i
  mkOctVert n
    (if t.1.1 then (u.1 : ℤ) else -(u.1 : ℤ))
    (if t.1.2.1 then (u.2.1 : ℤ) else -(u.2.1 : ℤ))
    (if t.1.2.2 then (u.2.2 : ℤ) else -(u.2.2 : ℤ))
    (by
      have ha := t.2.1.2; have hb := t.2.2.2
      have hs : u.1 + u.2.1 + u.2.2 = n := by
        dsimp [u, octUnsigned]
        split_ifs with hlt <;> (fin_cases i <;> dsimp <;> omega)
      have hx : |if t.1.1 then (u.1 : ℤ) else -(u.1 : ℤ)| = (u.1 : ℤ) := by
        cases t.1.1 <;> simp
      have hy : |if t.1.2.1 then (u.2.1 : ℤ) else -(u.2.1 : ℤ)| = (u.2.1 : ℤ) := by
        cases t.1.2.1 <;> simp
      have hz : |if t.1.2.2 then (u.2.2 : ℤ) else -(u.2.2 : ℤ)| = (u.2.2 : ℤ) := by
        cases t.1.2.2 <;> simp
      rw [hx, hy, hz]
      exact_mod_cast hs)

-- tier: T1
private lemma octXYZ_mkOctVert_local (n : ℕ) (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)) :
    octX (mkOctVert n x y z h) = x ∧
    octY (mkOctVert n x y z h) = y ∧
    octZ (mkOctVert n x y z h) = z := by
  have hx1 := neg_abs_le x; have hy1 := neg_abs_le y; have hz1 := neg_abs_le z
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg z
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octX, octY, octZ, mkOctVert, octCoord]; omega)

-- tier: T1
private lemma octTriAll_xyz {n : ℕ} (hn : 1 ≤ n) (t : OctSubTri n) (i : Fin 3) :
    let u := octUnsigned n t i
    octX (octTriAll n hn t i) = (if t.1.1 then (u.1 : ℤ) else -(u.1 : ℤ)) ∧
    octY (octTriAll n hn t i) = (if t.1.2.1 then (u.2.1 : ℤ) else -(u.2.1 : ℤ)) ∧
    octZ (octTriAll n hn t i) = (if t.1.2.2 then (u.2.2 : ℤ) else -(u.2.2 : ℤ)) := by
  dsimp only [octTriAll]
  exact octXYZ_mkOctVert_local n _ _ _ _

-- tier: T1
private lemma octTriAll_eq_octTri {n : ℕ} (hn : 2 ≤ n) (t : OctSubTri n) (i : Fin 3) :
    octTriAll n (by omega) t i = octTri n hn t i := by
  obtain ⟨hx1, hy1, hz1⟩ := octTriAll_xyz (by omega : 1 ≤ n) t i
  have h2 : octX (octTri n hn t i) =
      (if t.1.1 then 1 else -1) * ((octUnsigned n t i).1 : ℤ) ∧
    octY (octTri n hn t i) =
      (if t.1.2.1 then 1 else -1) * ((octUnsigned n t i).2.1 : ℤ) ∧
    octZ (octTri n hn t i) =
      (if t.1.2.2 then 1 else -1) * ((octUnsigned n t i).2.2 : ℤ) := by
    dsimp [octTri, mkOctVert, octX, octY, octZ, octCoord, octSgn]
    set X := (if t.1.1 = true then (1 : ℤ) else -1) * ((octUnsigned n t i).1 : ℤ)
    set Y := (if t.1.2.1 = true then (1 : ℤ) else -1) * ((octUnsigned n t i).2.1 : ℤ)
    set Z := (if t.1.2.2 = true then (1 : ℤ) else -1) * ((octUnsigned n t i).2.2 : ℤ)
    have hsum : |X| + |Y| + |Z| = (n : ℤ) := by
      have ha := t.2.1.2; have hb := t.2.2.2
      have hu : (octUnsigned n t i).1 + (octUnsigned n t i).2.1 + (octUnsigned n t i).2.2 = n := by
        dsimp [octUnsigned]; split_ifs <;> (fin_cases i <;> dsimp <;> omega)
      have hX : |X| = ((octUnsigned n t i).1 : ℤ) := by dsimp [X]; cases t.1.1 <;> simp
      have hY : |Y| = ((octUnsigned n t i).2.1 : ℤ) := by dsimp [Y]; cases t.1.2.1 <;> simp
      have hZ : |Z| = ((octUnsigned n t i).2.2 : ℤ) := by dsimp [Z]; cases t.1.2.2 <;> simp
      rw [hX, hY, hZ]; exact_mod_cast hu
    have := neg_abs_le X; have := neg_abs_le Y; have := neg_abs_le Z
    have := abs_nonneg X; have := abs_nonneg Y; have := abs_nonneg Z
    exact ⟨by omega, by omega, by omega⟩
  have hxeq : octX (octTriAll n (by omega) t i) = octX (octTri n hn t i) := by
    rw [hx1, h2.1]; cases t.1.1 <;> simp
  have hyeq : octY (octTriAll n (by omega) t i) = octY (octTri n hn t i) := by
    rw [hy1, h2.2.1]; cases t.1.2.1 <;> simp
  have hzeq : octZ (octTriAll n (by omega) t i) = octZ (octTri n hn t i) := by
    rw [hz1, h2.2.2]; cases t.1.2.2 <;> simp
  dsimp [octX, octY, octZ, octCoord] at hxeq hyeq hzeq
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

-- tier: T2
private theorem octSub_combinatorics_pow2 (k : ℕ) :
    let n := 2 ^ k
    let hn : 1 ≤ n := Nat.one_le_pow k 2 (by decide)
    Fintype.card (OctSubVert n) = 4 * 4 ^ k + 2 ∧
    Fintype.card (OctSubTri n) = 8 * 4 ^ k ∧
    (∀ t : OctSubTri n, Function.Injective (octTriAll n hn t)) ∧
    (∀ {t₁ t₂ : OctSubTri n},
      (∀ i : Fin 3, ∃ j : Fin 3, octTriAll n hn t₂ j = octTriAll n hn t₁ i) → t₁ = t₂) ∧
    (∀ v : OctSubVert n, ∃ (t : OctSubTri n) (i : Fin 3), octTriAll n hn t i = v) ∧
    (∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
      ∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octTriAll n hn t' i' = octTriAll n hn t i ∧
          octTriAll n hn t' j' = octTriAll n hn t j) := by
  dsimp only
  have hcard_tri : Fintype.card (OctSubTri (2 ^ k)) = 8 * 4 ^ k := by
    simp only [OctSubTri, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    linarith
  rcases k with _ | m
  · refine ⟨by decide, hcard_tri, by decide, ?_, by decide, by decide⟩
    intro t₁ t₂ h
    revert h t₁ t₂
    decide
  · have hn2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ]; omega
    have hcomb := octSub_tri_combinatorics hn2
    have hcard_v : Fintype.card (OctSubVert (2 ^ (m + 1))) = 4 * 4 ^ (m + 1) + 2 := by
      rw [(octSub_card_and_incTri hn2).1]
      have hsq : (2 ^ (m + 1)) ^ 2 = 4 ^ (m + 1) := by
        calc (2 ^ (m + 1)) ^ 2 = (2 ^ 2) ^ (m + 1) := pow_right_comm 2 (m + 1) 2
          _ = 4 ^ (m + 1) := by norm_num
      rw [hsq]
    have hfun : octTriAll (2 ^ (m + 1)) (Nat.one_le_pow (m + 1) 2 (by decide)) =
        octTri (2 ^ (m + 1)) hn2 := by
      ext t i; rw [octTriAll_eq_octTri hn2 t i]
    rw [hfun]
    exact ⟨hcard_v, hcard_tri, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2⟩

/-- Recursive dyadic spherical midpoint embedding on the positive octant (`i + j ≤ 2 ^ k`). -/
def octGridPos : ℕ → ℕ → ℕ → Euc 3
  | 0, i, j =>
      if i = 1 ∧ j = 0 then WithLp.toLp 2 ![1, 0, 0]
      else if i = 0 ∧ j = 1 then WithLp.toLp 2 ![0, 1, 0]
      else WithLp.toLp 2 ![0, 0, 1]
  | k + 1, i, j =>
      let a := i / 2
      let b := j / 2
      if i % 2 = 0 then
        if j % 2 = 0 then octGridPos k a b
        else SphericalTriMesh.unitMidpoint (octGridPos k a (b + 1)) (octGridPos k a b)
      else
        if j % 2 = 0 then SphericalTriMesh.unitMidpoint (octGridPos k (a + 1) b) (octGridPos k a b)
        else SphericalTriMesh.unitMidpoint (octGridPos k (a + 1) b) (octGridPos k a (b + 1))

-- tier: T1
private lemma octGridPos_succ_eval (k a b : ℕ) :
    octGridPos (k + 1) (2 * a) (2 * b) = octGridPos k a b ∧
    octGridPos (k + 1) (2 * a + 1) (2 * b) =
      SphericalTriMesh.unitMidpoint (octGridPos k (a + 1) b) (octGridPos k a b) ∧
    octGridPos (k + 1) (2 * a) (2 * b + 1) =
      SphericalTriMesh.unitMidpoint (octGridPos k a (b + 1)) (octGridPos k a b) ∧
    octGridPos (k + 1) (2 * a + 1) (2 * b + 1) =
      SphericalTriMesh.unitMidpoint (octGridPos k (a + 1) b) (octGridPos k a (b + 1)) := by
  have he0 : ∀ m : ℕ, (2 * m) / 2 = m ∧ (2 * m) % 2 = 0 := fun m ↦ ⟨by omega, by omega⟩
  have ho1 : ∀ m : ℕ, (2 * m + 1) / 2 = m ∧ (2 * m + 1) % 2 = 1 := fun m ↦ ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [octGridPos, (he0 a).1, (he0 a).2, (he0 b).1, (he0 b).2]
  · simp [octGridPos, (ho1 a).1, (ho1 a).2, (he0 b).1, (he0 b).2]
  · simp [octGridPos, (he0 a).1, (he0 a).2, (ho1 b).1, (ho1 b).2]
  · simp [octGridPos, (ho1 a).1, (ho1 a).2, (ho1 b).1, (ho1 b).2]

-- tier: T2
private theorem octGridPos_norm_and_zeros :
    ∀ (k i j : ℕ), i + j ≤ 2 ^ k →
      ‖octGridPos k i j‖ = 1 ∧
      (∀ r : Fin 3, 0 ≤ (octGridPos k i j) r) ∧
      ((octGridPos k i j) 0 = 0 ↔ i = 0) ∧
      ((octGridPos k i j) 1 = 0 ↔ j = 0) ∧
      ((octGridPos k i j) 2 = 0 ↔ i + j = 2 ^ k) := by
  have hmid_props : ∀ u v : Euc 3,
      ‖u‖ = 1 → ‖v‖ = 1 → (∀ r : Fin 3, 0 ≤ u r) → (∀ r : Fin 3, 0 ≤ v r) →
      0 < ‖u + v‖ ∧ ‖SphericalTriMesh.unitMidpoint u v‖ = 1 ∧
      (∀ r : Fin 3, 0 ≤ (SphericalTriMesh.unitMidpoint u v) r) ∧
      (∀ r : Fin 3, (SphericalTriMesh.unitMidpoint u v) r = 0 ↔ u r = 0 ∧ v r = 0) := by
    intro u v hu hv hu0 hv0
    have hin_nn : 0 ≤ ⟪u, v⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      exact add_nonneg (add_nonneg (mul_nonneg (hv0 0) (hu0 0)) (mul_nonneg (hv0 1) (hu0 1)))
        (mul_nonneg (hv0 2) (hu0 2))
    have hsum_pos : 0 < ‖u + v‖ := by
      have hsq : ‖u + v‖ ^ 2 = 2 + 2 * ⟪u, v⟫ := by rw [norm_add_sq_real, hu, hv]; ring
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have hnorm1 : ‖SphericalTriMesh.unitMidpoint u v‖ = 1 := by
      dsimp [SphericalTriMesh.unitMidpoint]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsum_pos, inv_mul_cancel₀ hsum_pos.ne']
    refine ⟨hsum_pos, hnorm1, fun r ↦ ?_, fun r ↦ ?_⟩
    · dsimp [SphericalTriMesh.unitMidpoint]
      exact mul_nonneg (inv_nonneg.mpr hsum_pos.le) (add_nonneg (hu0 r) (hv0 r))
    · dsimp [SphericalTriMesh.unitMidpoint]
      rw [mul_eq_zero]
      simp only [inv_ne_zero hsum_pos.ne', false_or]
      exact ⟨fun h ↦ ⟨by linarith [hu0 r, hv0 r], by linarith [hu0 r, hv0 r]⟩,
        fun ⟨h1, h2⟩ ↦ by linarith⟩
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hcases : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, fun r ↦ ?_, ?_, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]; simp [octGridPos, Fin.sum_univ_three]
      · fin_cases r <;> simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
    · refine ⟨?_, fun r ↦ ?_, ?_, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]; simp [octGridPos, Fin.sum_univ_three]
      · fin_cases r <;> simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
    · refine ⟨?_, fun r ↦ ?_, ?_, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]; simp [octGridPos, Fin.sum_univ_three]
      · fin_cases r <;> simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
      · simp [octGridPos]
  | succ k ih =>
    intro i j hij
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    set a := i / 2
    set b := j / 2
    have hpar_i : i = 2 * a ∨ i = 2 * a + 1 := by omega
    have hpar_j : j = 2 * b ∨ j = 2 * b + 1 := by omega
    rcases hpar_i with hi | hi <;> rcases hpar_j with hj | hj
    · rw [hi, hj, (octGridPos_succ_eval k a b).1]
      obtain ⟨hn, hnn, hz0, hz1, hz2⟩ := ih a b (by omega)
      exact ⟨hn, hnn, by rw [hz0]; omega, by rw [hz1]; omega, by rw [hz2]; omega⟩
    · rw [hi, hj, (octGridPos_succ_eval k a b).2.2.1]
      obtain ⟨hn1, hnn1, hz10, hz11, hz12⟩ := ih a (b + 1) (by omega)
      obtain ⟨hn0, hnn0, hz00, hz01, hz02⟩ := ih a b (by omega)
      obtain ⟨_, hmn, hmnn, hmz⟩ := hmid_props _ _ hn1 hn0 hnn1 hnn0
      exact ⟨hmn, hmnn, by rw [hmz 0, hz10, hz00]; omega,
        by rw [hmz 1, hz11, hz01]; omega, by rw [hmz 2, hz12, hz02]; omega⟩
    · rw [hi, hj, (octGridPos_succ_eval k a b).2.1]
      obtain ⟨hn1, hnn1, hz10, hz11, hz12⟩ := ih (a + 1) b (by omega)
      obtain ⟨hn0, hnn0, hz00, hz01, hz02⟩ := ih a b (by omega)
      obtain ⟨_, hmn, hmnn, hmz⟩ := hmid_props _ _ hn1 hn0 hnn1 hnn0
      exact ⟨hmn, hmnn, by rw [hmz 0, hz10, hz00]; omega,
        by rw [hmz 1, hz11, hz01]; omega, by rw [hmz 2, hz12, hz02]; omega⟩
    · rw [hi, hj, (octGridPos_succ_eval k a b).2.2.2]
      obtain ⟨hn1, hnn1, hz10, hz11, hz12⟩ := ih (a + 1) b (by omega)
      obtain ⟨hn2, hnn2, hz20, hz21, hz22⟩ := ih a (b + 1) (by omega)
      obtain ⟨_, hmn, hmnn, hmz⟩ := hmid_props _ _ hn1 hn2 hnn1 hnn2
      exact ⟨hmn, hmnn, by rw [hmz 0, hz10, hz20]; omega,
        by rw [hmz 1, hz11, hz21]; omega, by rw [hmz 2, hz12, hz22]; omega⟩

/-- Coordinate octant reflection `(±x, ±y, ±z)` on `Euc 3`. -/
def octReflect (s : Bool × Bool × Bool) (p : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![octSgnR s.1 * p 0, octSgnR s.2.1 * p 1, octSgnR s.2.2 * p 2]

-- tier: T1
private lemma octReflect_props (s : Bool × Bool × Bool) (p q : Euc 3) :
    octReflect s (octReflect s p) = p ∧
    ⟪octReflect s p, octReflect s q⟫ = ⟪p, q⟫ ∧
    ‖octReflect s p‖ = ‖p‖ ∧
    octReflect s (p + q) = octReflect s p + octReflect s q ∧
    (∀ c : ℝ, octReflect s (c • p) = c • octReflect s p) := by
  have hs : ∀ b : Bool, octSgnR b * octSgnR b = 1 := fun b ↦ by cases b <;> simp [octSgnR]
  have hin_all : ∀ a b : Euc 3, ⟪octReflect s a, octReflect s b⟫ = ⟪a, b⟫ := fun a b ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [octReflect]
    have h0 : (octSgnR s.1 * b 0) * (octSgnR s.1 * a 0) = b 0 * a 0 := by
      calc (octSgnR s.1 * b 0) * (octSgnR s.1 * a 0)
          = (octSgnR s.1 * octSgnR s.1) * (b 0 * a 0) := by ring
        _ = b 0 * a 0 := by rw [hs s.1, one_mul]
    have h1 : (octSgnR s.2.1 * b 1) * (octSgnR s.2.1 * a 1) = b 1 * a 1 := by
      calc (octSgnR s.2.1 * b 1) * (octSgnR s.2.1 * a 1)
          = (octSgnR s.2.1 * octSgnR s.2.1) * (b 1 * a 1) := by ring
        _ = b 1 * a 1 := by rw [hs s.2.1, one_mul]
    have h2 : (octSgnR s.2.2 * b 2) * (octSgnR s.2.2 * a 2) = b 2 * a 2 := by
      calc (octSgnR s.2.2 * b 2) * (octSgnR s.2.2 * a 2)
          = (octSgnR s.2.2 * octSgnR s.2.2) * (b 2 * a 2) := by ring
        _ = b 2 * a 2 := by rw [hs s.2.2, one_mul]
    change (octSgnR s.1 * b 0) * (octSgnR s.1 * a 0) +
        (octSgnR s.2.1 * b 1) * (octSgnR s.2.1 * a 1) +
        (octSgnR s.2.2 * b 2) * (octSgnR s.2.2 * a 2) =
      b 0 * a 0 + b 1 * a 1 + b 2 * a 2
    rw [h0, h1, h2]
  have hnorm : ‖octReflect s p‖ = ‖p‖ := by
    have hsq : ‖octReflect s p‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hin_all p p]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨?_, hin_all p q, hnorm, ?_, fun c ↦ ?_⟩
  · ext r; fin_cases r <;> (dsimp [octReflect]; rw [← mul_assoc, hs _, one_mul])
  · ext r; fin_cases r <;> (simp [octReflect]; ring)
  · ext r; fin_cases r <;> (simp [octReflect]; ring)

/-- Unit-sphere vertex embedding of `OctSubVert (2 ^ k)` for `geodesicOctahedron k`. -/
def geodesicOctPos (k : ℕ) (q : OctSubVert (2 ^ k)) : Euc 3 :=
  octReflect (decide (0 ≤ octX q), decide (0 ≤ octY q), decide (0 ≤ octZ q))
    (octGridPos k (octX q).natAbs (octY q).natAbs)

-- tier: T1
private lemma geodesicOctPos_norm_and_tri (k : ℕ) :
    let n := 2 ^ k
    let hn : 1 ≤ n := Nat.one_le_pow k 2 (by decide)
    (∀ q : OctSubVert n, ‖geodesicOctPos k q‖ = 1) ∧
    (∀ (t : OctSubTri n) (i : Fin 3),
      let u := octUnsigned n t i
      geodesicOctPos k (octTriAll n hn t i) =
        octReflect t.1 (octGridPos k u.1 u.2.1)) := by
  dsimp only
  have hsum_v : ∀ q : OctSubVert (2 ^ k), (octX q).natAbs + (octY q).natAbs ≤ 2 ^ k := by
    intro q
    have h := q.2
    change |octX q| + |octY q| + |octZ q| = ((2 ^ k : ℕ) : ℤ) at h
    have hx := Int.natCast_natAbs (octX q)
    have hy := Int.natCast_natAbs (octY q)
    have hz := abs_nonneg (octZ q)
    omega
  refine ⟨fun q ↦ ?_, fun t i ↦ ?_⟩
  · dsimp [geodesicOctPos]
    rw [(octReflect_props _ _ 0).2.2.1]
    exact (octGridPos_norm_and_zeros k _ _ (hsum_v q)).1
  · set u := octUnsigned (2 ^ k) t i
    set q := octTriAll (2 ^ k) (Nat.one_le_pow k 2 (by decide)) t i
    obtain ⟨hx, hy, hz⟩ := octTriAll_xyz (Nat.one_le_pow k 2 (by decide)) t i
    have hu_sum : u.1 + u.2.1 + u.2.2 = 2 ^ k := by
      have ha := t.2.1.2; have hb := t.2.2.2
      dsimp [u, octUnsigned]; split_ifs <;> (fin_cases i <;> dsimp <;> omega)
    have hx_abs : (octX q).natAbs = u.1 := by
      change (octX (octTriAll (2 ^ k) _ t i)).natAbs = u.1
      rw [hx]; cases t.1.1 <;> simp [u]
    have hy_abs : (octY q).natAbs = u.2.1 := by
      change (octY (octTriAll (2 ^ k) _ t i)).natAbs = u.2.1
      rw [hy]; cases t.1.2.1 <;> simp [u]
    obtain ⟨_, _, hz0, hz1, hz2⟩ := octGridPos_norm_and_zeros k u.1 u.2.1 (by omega)
    dsimp only [geodesicOctPos]
    rw [hx_abs, hy_abs]
    ext r
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl
    · dsimp [octReflect]
      by_cases h0 : u.1 = 0
      · rw [hz0.mpr h0]; ring
      · have hne : (octUnsigned (2 ^ k) t i).1 ≠ 0 := h0
        congr 2; dsimp [q]; rw [hx]
        cases t.1.1 <;> simp [hne]
    · dsimp [octReflect]
      by_cases h0 : u.2.1 = 0
      · rw [hz1.mpr h0]; ring
      · have hne : (octUnsigned (2 ^ k) t i).2.1 ≠ 0 := h0
        congr 2; dsimp [q]; rw [hy]
        cases t.1.2.1 <;> simp [hne]
    · dsimp [octReflect]
      by_cases h0 : u.2.2 = 0
      · have hij : u.1 + u.2.1 = 2 ^ k := by omega
        rw [hz2.mpr hij]; ring
      · have hne : (octUnsigned (2 ^ k) t i).2.2 ≠ 0 := h0
        congr 2; dsimp [q]; rw [hz]
        cases t.1.2.2 <;> simp [hne]

/-- Positive-octant triangle vertex embedding for `geodesicOctahedron k`. -/
def octPosTriVert (k : ℕ) (ab : Fin (2 ^ k) × Fin (2 ^ k)) (i : Fin 3) : Euc 3 :=
  let u := octUnsignedGrid (2 ^ k) ab i
  octGridPos k u.1 u.2.1

/-- Child triangle vertex map for a 3-point parent `(P 0, P 1, P 2)` under spherical midpoint
subdivision (`inl 0` corner at `0`, `inl 1` corner at `1`, `inl 2` corner at `2`, `inr ()` center
subtriangle `(m_{01}, m_{02}, m_{12})`). -/
def sphSubChild (P : Fin 3 → Euc 3) : (Fin 3 ⊕ Unit) → Fin 3 → Euc 3
  | Sum.inl ⟨0, _⟩ =>
      ![P 0, SphericalTriMesh.unitMidpoint (P 0) (P 1), SphericalTriMesh.unitMidpoint (P 0) (P 2)]
  | Sum.inl ⟨1, _⟩ =>
      ![SphericalTriMesh.unitMidpoint (P 0) (P 1), P 1, SphericalTriMesh.unitMidpoint (P 1) (P 2)]
  | Sum.inl ⟨2, _⟩ =>
      ![SphericalTriMesh.unitMidpoint (P 0) (P 2), SphericalTriMesh.unitMidpoint (P 1) (P 2), P 2]
  | Sum.inr () =>
      ![SphericalTriMesh.unitMidpoint (P 0) (P 1),
        SphericalTriMesh.unitMidpoint (P 0) (P 2),
        SphericalTriMesh.unitMidpoint (P 1) (P 2)]

-- tier: T2
private theorem octPosTri_child_bijection (k : ℕ) :
    (∀ ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
      ∃ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (ch : Fin 3 ⊕ Unit),
        ∀ i : Fin 3, octPosTriVert (k + 1) ab' i = sphSubChild (octPosTriVert k ab) ch i) ∧
    (∀ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (ch : Fin 3 ⊕ Unit),
      ∃ ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
        ∀ i : Fin 3, octPosTriVert (k + 1) ab' i = sphSubChild (octPosTriVert k ab) ch i) := by
  have hn_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp_lt : ∀ (m : ℕ) {a b : Fin (2 ^ m)}, a.1 + b.1 < 2 ^ m →
      octPosTriVert m (a, b) 0 = octGridPos m (a.1 + 1) b.1 ∧
      octPosTriVert m (a, b) 1 = octGridPos m a.1 (b.1 + 1) ∧
      octPosTriVert m (a, b) 2 = octGridPos m a.1 b.1 := fun m {a b} h ↦ by
    dsimp [octPosTriVert, octUnsignedGrid, octUnsigned]
    simp [h]
  have hp_ge : ∀ (m : ℕ) {a b : Fin (2 ^ m)}, ¬ (a.1 + b.1 < 2 ^ m) →
      octPosTriVert m (a, b) 0 = octGridPos m (2 ^ m - 1 - a.1 + 1) (2 ^ m - 1 - b.1 + 1) ∧
      octPosTriVert m (a, b) 1 = octGridPos m (2 ^ m - 1 - a.1 + 1) (2 ^ m - 1 - b.1) ∧
      octPosTriVert m (a, b) 2 = octGridPos m (2 ^ m - 1 - a.1) (2 ^ m - 1 - b.1 + 1) :=
    fun m {a b} h ↦ by
      dsimp [octPosTriVert, octUnsignedGrid, octUnsigned]
      simp [h]
  let childIdx : (Fin (2 ^ k) × Fin (2 ^ k)) → (Fin 3 ⊕ Unit) →
      Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) :=
    fun ⟨a, b⟩ ch ↦
      if hlt : a.1 + b.1 < 2 ^ k then
        match ch with
        | Sum.inl ⟨0, _⟩ => (⟨2 * a.1 + 1, by omega⟩, ⟨2 * b.1, by omega⟩)
        | Sum.inl ⟨1, _⟩ => (⟨2 * a.1, by omega⟩, ⟨2 * b.1 + 1, by omega⟩)
        | Sum.inl ⟨2, _⟩ => (⟨2 * a.1, by omega⟩, ⟨2 * b.1, by omega⟩)
        | Sum.inr () =>
            (⟨2 * 2 ^ k - 1 - 2 * a.1, by omega⟩, ⟨2 * 2 ^ k - 1 - 2 * b.1, by omega⟩)
      else
        let A := 2 ^ k - 1 - a.1
        let B := 2 ^ k - 1 - b.1
        match ch with
        | Sum.inl ⟨0, _⟩ =>
            (⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩,
             ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩)
        | Sum.inl ⟨1, _⟩ =>
            (⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩, ⟨2 * 2 ^ k - 1 - 2 * B, by omega⟩)
        | Sum.inl ⟨2, _⟩ =>
            (⟨2 * 2 ^ k - 1 - 2 * A, by omega⟩, ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩)
        | Sum.inr () => (⟨2 * A + 1, by omega⟩, ⟨2 * B + 1, by omega⟩)
  have hchild_eq : ∀ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (ch : Fin 3 ⊕ Unit) (i : Fin 3),
      octPosTriVert (k + 1) (childIdx ab ch) i = sphSubChild (octPosTriVert k ab) ch i := by
    rintro ⟨a, b⟩ ch i
    have ha := a.2; have hb := b.2
    obtain ⟨he00, he10, he01, he11⟩ := octGridPos_succ_eval k a.1 b.1
    by_cases hlt : a.1 + b.1 < 2 ^ k
    · obtain ⟨hp0, hp1, hp2⟩ := hp_lt k hlt
      rcases ch with c | ⟨⟩
      · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) c with rfl | rfl | rfl
        · have hc_val : childIdx (a, b) (Sum.inl 0) =
              (⟨2 * a.1 + 1, by omega⟩, ⟨2 * b.1, by omega⟩) := by simp [childIdx, hlt]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_lt (k + 1) (a := ⟨2 * a.1 + 1, by omega⟩) (b := ⟨2 * b.1, by omega⟩)
              (by dsimp; omega)
          have he20 := (octGridPos_succ_eval k (a.1 + 1) b.1).1
          rw [show 2 * (a.1 + 1) = 2 * a.1 + 1 + 1 by omega] at he20
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hp0]; exact he20
          · dsimp [sphSubChild] at *; rw [hq1, hp0, hp1]; exact he11
          · dsimp [sphSubChild] at *; rw [hq2, hp0, hp2]; exact he10
        · have hc_val : childIdx (a, b) (Sum.inl 1) =
              (⟨2 * a.1, by omega⟩, ⟨2 * b.1 + 1, by omega⟩) := by simp [childIdx, hlt]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_lt (k + 1) (a := ⟨2 * a.1, by omega⟩) (b := ⟨2 * b.1 + 1, by omega⟩)
              (by dsimp; omega)
          have he02 := (octGridPos_succ_eval k a.1 (b.1 + 1)).1
          rw [show 2 * (b.1 + 1) = 2 * b.1 + 1 + 1 by omega] at he02
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hp0, hp1]; exact he11
          · dsimp [sphSubChild] at *; rw [hq1, hp1]; exact he02
          · dsimp [sphSubChild] at *; rw [hq2, hp1, hp2]; exact he01
        · have hc_val : childIdx (a, b) (Sum.inl 2) =
              (⟨2 * a.1, by omega⟩, ⟨2 * b.1, by omega⟩) := by simp [childIdx, hlt]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_lt (k + 1) (a := ⟨2 * a.1, by omega⟩) (b := ⟨2 * b.1, by omega⟩) (by dsimp; omega)
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hp0, hp2]; exact he10
          · dsimp [sphSubChild] at *; rw [hq1, hp1, hp2]; exact he01
          · dsimp [sphSubChild] at *; rw [hq2, hp2]; exact he00
      · have hc_val : childIdx (a, b) (Sum.inr ()) =
            (⟨2 * 2 ^ k - 1 - 2 * a.1, by omega⟩,
             ⟨2 * 2 ^ k - 1 - 2 * b.1, by omega⟩) := by simp [childIdx, hlt]
        rw [hc_val]
        obtain ⟨hq0, hq1, hq2⟩ :=
          hp_ge (k + 1) (a := ⟨2 * 2 ^ k - 1 - 2 * a.1, by omega⟩)
            (b := ⟨2 * 2 ^ k - 1 - 2 * b.1, by omega⟩) (by dsimp; omega)
        have hA : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - 2 * a.1) = 2 * a.1 := by omega
        have hB : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - 2 * b.1) = 2 * b.1 := by omega
        fin_cases i
        · dsimp [sphSubChild] at *; rw [hq0, hA, hB, hp0, hp1]; exact he11
        · dsimp [sphSubChild] at *; rw [hq1, hA, hB, hp0, hp2]; exact he10
        · dsimp [sphSubChild] at *; rw [hq2, hA, hB, hp1, hp2]; exact he01
    · obtain ⟨hp0, hp1, hp2⟩ := hp_ge k hlt
      set A := 2 ^ k - 1 - a.1
      set B := 2 ^ k - 1 - b.1
      have hAB : A + B ≤ 2 ^ k - 2 := by omega
      obtain ⟨_, _, _, hE11⟩ := octGridPos_succ_eval k A B
      have hE22 := (octGridPos_succ_eval k (A + 1) (B + 1)).1
      have hE21 := (octGridPos_succ_eval k (A + 1) B).2.2.1
      have hE12 := (octGridPos_succ_eval k A (B + 1)).2.1
      have hE20 := (octGridPos_succ_eval k (A + 1) B).1
      have hE02 := (octGridPos_succ_eval k A (B + 1)).1
      rw [show 2 * (A + 1) = 2 * A + 1 + 1 by omega,
        show 2 * (B + 1) = 2 * B + 1 + 1 by omega] at hE22
      rw [show 2 * (A + 1) = 2 * A + 1 + 1 by omega] at hE21 hE20
      rw [show 2 * (B + 1) = 2 * B + 1 + 1 by omega] at hE12 hE02
      rcases ch with c | ⟨⟩
      · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) c with rfl | rfl | rfl
        · have hc_val : childIdx (a, b) (Sum.inl 0) =
              (⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩,
               ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩) := by simp [childIdx, hlt, A, B]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_ge (k + 1) (a := ⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩)
              (b := ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩) (by dsimp; omega)
          have hA' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - (2 * A + 1)) = 2 * A + 1 := by omega
          have hB' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - (2 * B + 1)) = 2 * B + 1 := by omega
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hA', hB', hp0]; exact hE22
          · dsimp [sphSubChild] at *; rw [hq1, hA', hB', hp0, hp1]; exact hE21
          · dsimp [sphSubChild] at *; rw [hq2, hA', hB', hp0, hp2]; exact hE12
        · have hc_val : childIdx (a, b) (Sum.inl 1) =
              (⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩,
               ⟨2 * 2 ^ k - 1 - 2 * B, by omega⟩) := by simp [childIdx, hlt, A, B]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_ge (k + 1) (a := ⟨2 * 2 ^ k - 1 - (2 * A + 1), by omega⟩)
              (b := ⟨2 * 2 ^ k - 1 - 2 * B, by omega⟩) (by dsimp; omega)
          have hA' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - (2 * A + 1)) = 2 * A + 1 := by omega
          have hB' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - 2 * B) = 2 * B := by omega
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hA', hB', hp0, hp1]; exact hE21
          · dsimp [sphSubChild] at *; rw [hq1, hA', hB', hp1]; exact hE20
          · dsimp [sphSubChild] at *; rw [hq2, hA', hB', hp1, hp2]; exact hE11
        · have hc_val : childIdx (a, b) (Sum.inl 2) =
              (⟨2 * 2 ^ k - 1 - 2 * A, by omega⟩,
               ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩) := by simp [childIdx, hlt, A, B]
          rw [hc_val]
          obtain ⟨hq0, hq1, hq2⟩ :=
            hp_ge (k + 1) (a := ⟨2 * 2 ^ k - 1 - 2 * A, by omega⟩)
              (b := ⟨2 * 2 ^ k - 1 - (2 * B + 1), by omega⟩) (by dsimp; omega)
          have hA' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - 2 * A) = 2 * A := by omega
          have hB' : 2 ^ (k + 1) - 1 - (2 * 2 ^ k - 1 - (2 * B + 1)) = 2 * B + 1 := by omega
          fin_cases i
          · dsimp [sphSubChild] at *; rw [hq0, hA', hB', hp0, hp2]; exact hE12
          · dsimp [sphSubChild] at *; rw [hq1, hA', hB', hp1, hp2]; exact hE11
          · dsimp [sphSubChild] at *; rw [hq2, hA', hB', hp2]; exact hE02
      · have hc_val : childIdx (a, b) (Sum.inr ()) =
            (⟨2 * A + 1, by omega⟩, ⟨2 * B + 1, by omega⟩) := by simp [childIdx, hlt, A, B]
        rw [hc_val]
        obtain ⟨hq0, hq1, hq2⟩ :=
          hp_lt (k + 1) (a := ⟨2 * A + 1, by omega⟩) (b := ⟨2 * B + 1, by omega⟩) (by dsimp; omega)
        fin_cases i
        · dsimp [sphSubChild] at *; rw [hq0, hp0, hp1]; exact hE21
        · dsimp [sphSubChild] at *; rw [hq1, hp0, hp2]; exact hE12
        · dsimp [sphSubChild] at *; rw [hq2, hp1, hp2]; exact hE11
  refine ⟨fun ⟨a', b'⟩ ↦ ?_, fun ab ch ↦ ⟨childIdx ab ch, hchild_eq ab ch⟩⟩
  have ha' : a'.1 < 2 * 2 ^ k := hpow ▸ a'.2
  have hb' : b'.1 < 2 * 2 ^ k := hpow ▸ b'.2
  by_cases hlt' : a'.1 + b'.1 < 2 * 2 ^ k
  · have hpar_a : a'.1 = 2 * (a'.1 / 2) ∨ a'.1 = 2 * (a'.1 / 2) + 1 := by omega
    have hpar_b : b'.1 = 2 * (b'.1 / 2) ∨ b'.1 = 2 * (b'.1 / 2) + 1 := by omega
    rcases hpar_a with ha0 | ha1 <;> rcases hpar_b with hb0 | hb1
    · have hlt_q : a'.1 / 2 + b'.1 / 2 < 2 ^ k := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a'.1 / 2, by omega⟩, ⟨b'.1 / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 2) := by
        simp only [childIdx, ab, hlt_q, ↓reduceDIte]
        exact Prod.ext (Fin.ext ha0) (Fin.ext hb0)
      exact ⟨ab, Sum.inl 2, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 2) i⟩
    · have hlt_q : a'.1 / 2 + b'.1 / 2 < 2 ^ k := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a'.1 / 2, by omega⟩, ⟨b'.1 / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 1) := by
        simp only [childIdx, ab, hlt_q, ↓reduceDIte]
        exact Prod.ext (Fin.ext ha0) (Fin.ext hb1)
      exact ⟨ab, Sum.inl 1, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 1) i⟩
    · have hlt_q : a'.1 / 2 + b'.1 / 2 < 2 ^ k := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a'.1 / 2, by omega⟩, ⟨b'.1 / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 0) := by
        simp only [childIdx, ab, hlt_q, ↓reduceDIte]
        exact Prod.ext (Fin.ext ha1) (Fin.ext hb0)
      exact ⟨ab, Sum.inl 0, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 0) i⟩
    · have hnot_q : ¬ ((2 ^ k - 1 - a'.1 / 2) + (2 ^ k - 1 - b'.1 / 2) < 2 ^ k) := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) :=
        (⟨2 ^ k - 1 - a'.1 / 2, by omega⟩, ⟨2 ^ k - 1 - b'.1 / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inr ()) := by
        simp only [childIdx, ab, hnot_q, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact ⟨ab, Sum.inr (), fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inr ()) i⟩
  · have hpar_A : 2 * 2 ^ k - 1 - a'.1 = 2 * ((2 * 2 ^ k - 1 - a'.1) / 2) ∨
        2 * 2 ^ k - 1 - a'.1 = 2 * ((2 * 2 ^ k - 1 - a'.1) / 2) + 1 := by omega
    have hpar_B : 2 * 2 ^ k - 1 - b'.1 = 2 * ((2 * 2 ^ k - 1 - b'.1) / 2) ∨
        2 * 2 ^ k - 1 - b'.1 = 2 * ((2 * 2 ^ k - 1 - b'.1) / 2) + 1 := by omega
    rcases hpar_A with hA0 | hA1 <;> rcases hpar_B with hB0 | hB1
    · have hlt_Q : (2 * 2 ^ k - 1 - a'.1) / 2 + (2 * 2 ^ k - 1 - b'.1) / 2 < 2 ^ k := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) :=
        (⟨(2 * 2 ^ k - 1 - a'.1) / 2, by omega⟩, ⟨(2 * 2 ^ k - 1 - b'.1) / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inr ()) := by
        simp only [childIdx, ab, hlt_Q, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact ⟨ab, Sum.inr (), fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inr ()) i⟩
    · have hnot_Q : ¬ ((2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2) +
          (2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2) < 2 ^ k) := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) :=
        (⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2, by omega⟩,
         ⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 2) := by
        simp only [childIdx, ab, hnot_Q, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact ⟨ab, Sum.inl 2, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 2) i⟩
    · have hnot_Q : ¬ ((2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2) +
          (2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2) < 2 ^ k) := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) :=
        (⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2, by omega⟩,
         ⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 1) := by
        simp only [childIdx, ab, hnot_Q, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact ⟨ab, Sum.inl 1, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 1) i⟩
    · have hnot_Q : ¬ ((2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2) +
          (2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2) < 2 ^ k) := by omega
      let ab : Fin (2 ^ k) × Fin (2 ^ k) :=
        (⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - a'.1) / 2, by omega⟩,
         ⟨2 ^ k - 1 - (2 * 2 ^ k - 1 - b'.1) / 2, by omega⟩)
      have heq_idx : (a', b') = childIdx ab (Sum.inl 0) := by
        simp only [childIdx, ab, hnot_Q, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact ⟨ab, Sum.inl 0, fun i ↦ heq_idx ▸ hchild_eq ab (Sum.inl 0) i⟩

/-- Exact denominator sequence $a_k$ ($a_1 = 1, a_2 = 3, a_3 = 11, a_4 = 43$) for the squared
maximum half-chord $S_k^2 = 1 / (4 a_k)$ of `geodesicOctahedron k` (`k ≥ 1`). -/
def octDenomA : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | j + 2 => 4 * octDenomA (j + 1) - 1

/-- Certified upper half-chord bound $S_k^{\mathrm{oct}}$ of `geodesicOctahedron k`
($S_0 = 1/\sqrt{2}$, $S_k = 1 / (2 \sqrt{a_k})$ for $k \ge 1$). -/
def octSMax : ℕ → ℝ
  | 0 => 1 / Real.sqrt 2
  | k + 1 => 1 / (2 * Real.sqrt (octDenomA (k + 1) : ℝ))

/-- Certified lower half-chord bound $s_k^{\mathrm{oct}}$ of `geodesicOctahedron k`. -/
def octSMin : ℕ → ℝ
  | 0 => 1 / Real.sqrt 2
  | 1 => Real.sqrt (2 - Real.sqrt 2) / 2
  | j + 2 =>
      let Sj := octSMax (j + 1)
      let sj := octSMin (j + 1)
      Real.sqrt ((sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4)

/-- Certified half-chord aspect ratio $\rho_k^{\mathrm{oct}} := S_k^{\mathrm{oct}} /
s_k^{\mathrm{oct}}$. -/
def octAspectRatio (k : ℕ) : ℝ :=
  octSMax k / octSMin k

-- tier: T2
private lemma octSMin_pos_and_le (k : ℕ) :
    0 < octSMin k ∧ octSMin k ≤ octSMax k ∧
    (1 ≤ k → 1 ≤ octDenomA k ∧ octSMax k ^ 2 = 1 / (4 * (octDenomA k : ℝ)) ∧
      octSMax k ≤ 1 / 2) := by
  have hsq2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_ge1 : ∀ m : ℕ, 1 ≤ octDenomA m :=
    fun m ↦ Nat.strongRecOn m fun m ih ↦ by
      rcases m with _ | _ | r
      · decide
      · decide
      · have h1 := ih (r + 1) (by omega)
        change 1 ≤ 4 * octDenomA (r + 1) - 1; omega
  have hSMax_sq : ∀ m : ℕ, 1 ≤ m →
      octSMax m ^ 2 = 1 / (4 * (octDenomA m : ℝ)) ∧ 0 < octSMax m ∧ octSMax m ≤ 1 / 2 := by
    intro m hm
    rcases m with _ | r
    · omega
    · have hd1 : (1 : ℝ) ≤ (octDenomA (r + 1) : ℝ) := by exact_mod_cast hden_ge1 (r + 1)
      have hpos : 0 < octSMax (r + 1) := by dsimp [octSMax]; positivity
      have hsq : octSMax (r + 1) ^ 2 = 1 / (4 * (octDenomA (r + 1) : ℝ)) := by
        dsimp [octSMax]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      have hle : octSMax (r + 1) ≤ 1 / 2 := by
        have hsq_le : octSMax (r + 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [hsq, div_le_iff₀ (by positivity)]
          linarith
        exact le_of_sq_le_sq hsq_le (by norm_num)
      exact ⟨hsq, hpos, hle⟩
  have hs1_sq : octSMin 1 ^ 2 = (2 - Real.sqrt 2) / 4 := by
    dsimp [octSMin]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hS1_sq : octSMax 1 ^ 2 = 1 / 4 := by rw [(hSMax_sq 1 le_rfl).1]; norm_num [octDenomA]
  have hS2_sq : octSMax 2 ^ 2 = 1 / 12 := by rw [(hSMax_sq 2 (by decide)).1]; norm_num [octDenomA]
  have hden_closed : ∀ m : ℕ, 3 * octDenomA (m + 1) = 2 * 4 ^ m + 1 := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      change 3 * (4 * octDenomA (m + 1) - 1) = 2 * 4 ^ (m + 1) + 1
      have : 1 ≤ octDenomA (m + 1) := hden_ge1 (m + 1)
      have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      omega
  have hind_s : ∀ m : ℕ,
      (1 ≤ m → (1 / 4 : ℝ) + 1 / (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) * octSMin (m + 1) ^ 2) ∧
      0 < octSMin (m + 1) ∧ octSMin (m + 1) ≤ octSMax (m + 1) := by
    intro m
    induction m with
    | zero =>
      have h2_gt : 0 < 2 - Real.sqrt 2 := by linarith
      have hpos : 0 < octSMin 1 := div_pos (Real.sqrt_pos.mpr h2_gt) two_pos
      have hhi : octSMin 1 ^ 2 ≤ octSMax 1 ^ 2 := by rw [hS1_sq, hs1_sq]; linarith
      exact ⟨fun h ↦ by omega, hpos, le_of_sq_le_sq hhi (hSMax_sq 1 le_rfl).2.1.le⟩
    | succ m ih =>
      rcases m with _ | r
      · obtain ⟨_, hpos1, hhi1⟩ := ih
        have hrad2_eq : octSMin 2 =
            Real.sqrt ((octSMin 1 ^ 2 -
              (octSMax 1 ^ 2 - octSMin 1 ^ 2) ^ 2 / (4 * (1 - octSMax 1 ^ 2))) / 4) := rfl
        have hrad2_lo : (356 : ℝ) / 10000 <
            (octSMin 1 ^ 2 -
              (octSMax 1 ^ 2 - octSMin 1 ^ 2) ^ 2 / (4 * (1 - octSMax 1 ^ 2))) / 4 := by
          rw [hS1_sq, hs1_sq]
          generalize hr2 : Real.sqrt 2 = r2 at hsq2_lo hsq2_hi ⊢
          nlinarith
        have hpos2 : 0 < octSMin 2 := by
          rw [hrad2_eq]; exact Real.sqrt_pos.mpr (by linarith)
        have hs2_sq : octSMin 2 ^ 2 =
            (octSMin 1 ^ 2 -
              (octSMax 1 ^ 2 - octSMin 1 ^ 2) ^ 2 / (4 * (1 - octSMax 1 ^ 2))) / 4 := by
          rw [hrad2_eq]; exact Real.sq_sqrt (by linarith)
        have hhi2 : octSMin 2 ^ 2 ≤ octSMax 2 ^ 2 := by
          rw [hs2_sq, hS2_sq, hS1_sq, hs1_sq]
          generalize hr2 : Real.sqrt 2 = r2 at hsq2_lo hsq2_hi ⊢
          nlinarith
        exact ⟨fun _ ↦ by linarith [hs2_sq, hrad2_lo], hpos2,
          le_of_sq_le_sq hhi2 (hSMax_sq 2 (by decide)).2.1.le⟩
      · obtain ⟨hlo_prev, hpos_m, hhi_m⟩ := ih
        have hlo_m := hlo_prev (by omega)
        obtain ⟨hSm_sq, hSm_pos, hSm_half⟩ := hSMax_sq (r + 2) (by omega)
        obtain ⟨hSn_sq, hSn_pos, _⟩ := hSMax_sq (r + 3) (by omega)
        have hden_eq : (octDenomA (r + 3) : ℝ) = 4 * (octDenomA (r + 2) : ℝ) - 1 := by
          have hd1 := hden_ge1 (r + 2)
          change ((4 * octDenomA (r + 2) - 1 : ℕ) : ℝ) = _
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hSn_rel : octSMax (r + 3) ^ 2 =
            octSMax (r + 2) ^ 2 / (4 * (1 - octSMax (r + 2) ^ 2)) := by
          rw [hSn_sq, hSm_sq, hden_eq]
          have hd1 : (1 : ℝ) ≤ (octDenomA (r + 2) : ℝ) := by exact_mod_cast hden_ge1 (r + 2)
          field_simp [(by linarith : (4 : ℝ) * (octDenomA (r + 2) : ℝ) ≠ 0),
            (by linarith : (4 : ℝ) * (4 * (octDenomA (r + 2) : ℝ) - 1) ≠ 0)]
        have hSm_pow : (4 : ℝ) ^ (r + 2) * octSMax (r + 2) ^ 2 ≤ 3 / 2 := by
          rw [hSm_sq]
          have hdc : (3 : ℝ) * (octDenomA (r + 2) : ℝ) = 2 * (4 : ℝ) ^ (r + 1) + 1 := by
            exact_mod_cast hden_closed (r + 1)
          have hp_pos : (0 : ℝ) < 4 * (octDenomA (r + 2) : ℝ) := by
            have : (1 : ℝ) ≤ (octDenomA (r + 2) : ℝ) := by exact_mod_cast hden_ge1 (r + 2)
            linarith
          rw [mul_one_div, div_le_div_iff₀ hp_pos (by norm_num)]
          have hp4 : (4 : ℝ) ^ (r + 2) = 4 * (4 : ℝ) ^ (r + 1) := by ring
          linarith
        have hsn_def_eq : octSMin (r + 3) =
            Real.sqrt ((octSMin (r + 2) ^ 2 -
              (octSMax (r + 2) ^ 2 - octSMin (r + 2) ^ 2) ^ 2 /
                (4 * (1 - octSMax (r + 2) ^ 2))) / 4) := rfl
        set P := (4 : ℝ) ^ (r + 1)
        have hP_pos : 0 < P := by positivity
        have hpow_r2 : (4 : ℝ) ^ (r + 2) = 4 * P := by dsimp [P]; ring
        have hpow_r3 : (4 : ℝ) ^ (r + 3) = 16 * P := by dsimp [P]; ring
        rw [hpow_r2] at hlo_m hSm_pow
        generalize hSj_g : octSMax (r + 2) = Sj at *
        generalize hsj_g : octSMin (r + 2) = sj at *
        generalize hSn_g : octSMax (r + 3) = Sn at *
        clear hSj_g hsj_g hSn_g hSm_sq hSn_sq hden_eq
        have hSj_sq_le : Sj ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ hSm_pos.le hSm_half 2; linarith
        have h4_1Sj : 3 ≤ 4 * (1 - Sj ^ 2) := by linarith
        have hd_nn : 0 ≤ Sj ^ 2 - sj ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hpos_m.le hhi_m 2)
        have hd_ub : (4 * P) * (Sj ^ 2 - sj ^ 2) ≤ 3 / 2 := by
          have : 0 ≤ (4 * P) * sj ^ 2 := by positivity
          nlinarith
        have htele : (4 * P) * ((Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) ≤
            1 / P - 1 / (4 * P) := by
          rw [show 1 / P - 1 / (4 * P) = 3 / (4 * P) by field_simp [hP_pos.ne']; ring]
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
          have hsq_b : ((4 * P) * (Sj ^ 2 - sj ^ 2)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd_ub 2
          nlinarith
        have hrad_scaled : (1 / 4 : ℝ) + 1 / (4 * P) ≤
            (16 * P) * ((sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4) := by
          have heq : (16 * P) * ((sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4) =
              (4 * P) * sj ^ 2 - (4 * P) * ((Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) := by ring
          rw [heq]
          linarith
        have hrad_pos : 0 < (sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4 := by
          by_contra hle; push Not at hle
          have : (16 * P) * ((sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
          have : 0 < 1 / (4 * P) := by positivity
          linarith
        have hsn_sq : octSMin (r + 3) ^ 2 =
            (sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4 := by
          rw [hsn_def_eq]; exact Real.sq_sqrt hrad_pos.le
        have hsn_pos : 0 < octSMin (r + 3) := by
          rw [hsn_def_eq]; exact Real.sqrt_pos.mpr hrad_pos
        have hsn_hi : octSMin (r + 3) ^ 2 ≤ Sn ^ 2 := by
          rw [hsn_sq, hSn_rel]
          have hnn : 0 ≤ (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2)) := by positivity
          have hle1 : sj ^ 2 / 4 ≤ Sj ^ 2 / 4 := by
            have := pow_le_pow_left₀ hpos_m.le hhi_m 2; linarith
          have hle2 : Sj ^ 2 / 4 ≤ Sj ^ 2 / (4 * (1 - Sj ^ 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg Sj) (by linarith) (by nlinarith [sq_nonneg Sj])
          linarith
        exact ⟨fun _ ↦ by rw [hpow_r3, hsn_sq, hpow_r2]; exact hrad_scaled, hsn_pos,
          le_of_sq_le_sq hsn_hi hSn_pos.le⟩
  refine ⟨?_, ?_, fun hk1 ↦ ⟨hden_ge1 k, (hSMax_sq k hk1).1, (hSMax_sq k hk1).2.2⟩⟩
  · rcases k with _ | m
    · dsimp [octSMin]; positivity
    · exact (hind_s m).2.1
  · rcases k with _ | m
    · exact le_rfl
    · exact (hind_s m).2.2

-- tier: T2
private lemma octSMin_step_lb (m : ℕ) {lo hi S_sq lo_next : ℝ}
    (hlo : lo < octSMin (m + 1) ^ 2) (hhi : octSMin (m + 1) ^ 2 ≤ hi)
    (hS : octSMax (m + 1) ^ 2 = S_sq) (hS1 : S_sq < 1) (hhiS : hi ≤ S_sq)
    (hcalc : lo_next ≤ (lo - (S_sq - lo) ^ 2 / (4 * (1 - S_sq))) / 4) :
    lo_next < octSMin (m + 2) ^ 2 := by
  have hpos := (octSMin_pos_and_le (m + 2)).1
  have hsn_eq : octSMin (m + 2) =
      Real.sqrt ((octSMin (m + 1) ^ 2 -
        (octSMax (m + 1) ^ 2 - octSMin (m + 1) ^ 2) ^ 2 /
          (4 * (1 - octSMax (m + 1) ^ 2))) / 4) := rfl
  rw [hsn_eq] at hpos ⊢
  have hrad := (Real.sqrt_pos.mp hpos).le
  rw [Real.sq_sqrt hrad, hS]
  generalize hs_val : octSMin (m + 1) ^ 2 = u at hlo hhi hrad ⊢
  have hsub1 : 0 ≤ S_sq - u := by linarith
  have hsub2 : S_sq - u < S_sq - lo := by linarith
  have hsq_lt : (S_sq - u) ^ 2 ≤ (S_sq - lo) ^ 2 := by nlinarith
  have hdiv_le : (S_sq - u) ^ 2 / (4 * (1 - S_sq)) ≤ (S_sq - lo) ^ 2 / (4 * (1 - S_sq)) :=
    div_le_div_of_nonneg_right hsq_lt (by linarith)
  linarith

-- tier: T2
private theorem octRec_bounds (k : ℕ) :
    0 < octSMin k ∧
    octSMin k ≤ octSMax k ∧
    octSMax k < 4 / 5 ∧
    (1 ≤ k → 1 ≤ octDenomA k ∧ octSMax k ^ 2 = 1 / (4 * (octDenomA k : ℝ)) ∧
      octSMax k ≤ 1 / 2) ∧
    (k = 3 → octDenomA k = 11 ∧ octAspectRatio k < 162 / 100) ∧
    (k = 4 → octDenomA k = 43 ∧ octAspectRatio k < 164 / 100) := by
  obtain ⟨hs_pos, hs_le, hS_ge1⟩ := octSMin_pos_and_le k
  have hsq2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hS_lt : octSMax k < 4 / 5 := by
    rcases k with _ | m
    · dsimp [octSMax]; rw [div_lt_iff₀ (by positivity)]; linarith
    · exact (hS_ge1 (by omega)).2.2.trans_lt (by norm_num)
  have hs1_sq : octSMin 1 ^ 2 = (2 - Real.sqrt 2) / 4 := by
    dsimp [octSMin]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hS1_sq : octSMax 1 ^ 2 = 1 / 4 := by
    rw [((octSMin_pos_and_le 1).2.2 le_rfl).2.1]; norm_num [octDenomA]
  have hS2_sq : octSMax 2 ^ 2 = 1 / 12 := by
    rw [((octSMin_pos_and_le 2).2.2 (by decide)).2.1]; norm_num [octDenomA]
  have hS3_sq : octSMax 3 ^ 2 = 1 / 44 := by
    rw [((octSMin_pos_and_le 3).2.2 (by decide)).2.1]; norm_num [octDenomA]
  have hS4_sq : octSMax 4 ^ 2 = 1 / 172 := by
    rw [((octSMin_pos_and_le 4).2.2 (by decide)).2.1]; norm_num [octDenomA]
  have hs1_lo : (1464 : ℝ) / 10000 < octSMin 1 ^ 2 := by rw [hs1_sq]; linarith
  have hs1_hi : octSMin 1 ^ 2 ≤ 1 / 4 := by rw [hs1_sq]; linarith
  have hs2_lo : (356 : ℝ) / 10000 < octSMin 2 ^ 2 :=
    octSMin_step_lb 0 hs1_lo hs1_hi hS1_sq (by norm_num) le_rfl (by norm_num)
  have hs2_hi : octSMin 2 ^ 2 ≤ 1 / 12 := by
    rw [← hS2_sq]; exact pow_le_pow_left₀ (octSMin_pos_and_le 2).1.le (octSMin_pos_and_le 2).2.1 2
  have hs3_lo : (874 : ℝ) / 100000 < octSMin 3 ^ 2 :=
    octSMin_step_lb 1 hs2_lo hs2_hi hS2_sq (by norm_num) le_rfl (by norm_num)
  have hs3_hi : octSMin 3 ^ 2 ≤ 1 / 44 := by
    rw [← hS3_sq]; exact pow_le_pow_left₀ (octSMin_pos_and_le 3).1.le (octSMin_pos_and_le 3).2.1 2
  have hs4_lo : (217 : ℝ) / 100000 < octSMin 4 ^ 2 :=
    octSMin_step_lb 2 hs3_lo hs3_hi hS3_sq (by norm_num) le_rfl (by norm_num)
  refine ⟨hs_pos, hs_le, hS_lt, hS_ge1, fun hk3 ↦ ?_, fun hk4 ↦ ?_⟩
  · subst hk3
    refine ⟨by decide, ?_⟩
    dsimp [octAspectRatio]
    rw [div_lt_iff₀ hs_pos]
    have hsq : octSMax 3 ^ 2 < ((162 / 100 : ℝ) * octSMin 3) ^ 2 := by
      rw [mul_pow, hS3_sq]
      generalize octSMin 3 ^ 2 = u3 at hs3_lo ⊢
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  · subst hk4
    refine ⟨by decide, ?_⟩
    dsimp [octAspectRatio]
    rw [div_lt_iff₀ hs_pos]
    have hsq : octSMax 4 ^ 2 < ((164 / 100 : ℝ) * octSMin 4) ^ 2 := by
      rw [mul_pow, hS4_sq]
      generalize octSMin 4 ^ 2 = u4 at hs4_lo ⊢
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

-- tier: T1
private theorem octScale_nonobtuse (P Q R : Euc 3) (cP cQ cR : ℝ)
    (hcP : 0 < cP) (hcQ : 0 < cQ) (hcR : 0 < cR)
    (hnP : ‖cP • P‖ = 1) (hnQ : ‖cQ • Q‖ = 1) (hnR : ‖cR • R‖ = 1)
    (hne : cP • P ≠ cQ • Q) (hne_PR : cP • P ≠ cR • R) (hne_QR : cQ • Q ≠ cR • R)
    (hPQ_nn : 0 ≤ ⟪P, Q⟫)
    (hnum : 0 ≤ ⟪P, Q⟫ * ⟪R, R⟫ - ⟪Q, R⟫ * ⟪R, P⟫) :
    0 ≤ ⟪cP • P, cQ • Q⟫ ∧ ⟪cP • P, cQ • Q⟫ < 1 ∧
    ⟪cQ • Q, cR • R⟫ * ⟪cR • R, cP • P⟫ ≤ ⟪cP • P, cQ • Q⟫ ∧
    0 < ⟪cP • P - cR • R, cQ • Q - cR • R⟫ := by
  have hRR : cR ^ 2 * ⟪R, R⟫ = 1 := by
    have h := real_inner_self_eq_norm_sq (cR • R)
    rw [hnR, one_pow, real_inner_smul_left, inner_smul_right] at h
    linarith
  have hin_nn : 0 ≤ ⟪cP • P, cQ • Q⟫ := by
    rw [real_inner_smul_left, inner_smul_right]; positivity
  have hin_lt1 : ⟪cP • P, cQ • Q⟫ < 1 := by
    have hsub_pos : 0 < ‖cP • P - cQ • Q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    rw [norm_sub_sq_real, hnP, hnQ] at hsub_pos
    linarith
  have hnonobt : ⟪cQ • Q, cR • R⟫ * ⟪cR • R, cP • P⟫ ≤ ⟪cP • P, cQ • Q⟫ := by
    rw [real_inner_smul_left, inner_smul_right, real_inner_smul_left, inner_smul_right,
      real_inner_smul_left, inner_smul_right]
    have hid : cP * (cQ * ⟪P, Q⟫) - (cQ * (cR * ⟪Q, R⟫)) * (cR * (cP * ⟪R, P⟫)) =
        cP * cQ * cR ^ 2 * (⟪P, Q⟫ * ⟪R, R⟫ - ⟪Q, R⟫ * ⟪R, P⟫) := by
      calc cP * (cQ * ⟪P, Q⟫) - (cQ * (cR * ⟪Q, R⟫)) * (cR * (cP * ⟪R, P⟫))
          = cP * cQ * ((cR ^ 2 * ⟪R, R⟫) * ⟪P, Q⟫ - cR ^ 2 * (⟪Q, R⟫ * ⟪R, P⟫)) := by
            rw [hRR, one_mul]; ring
        _ = cP * cQ * cR ^ 2 * (⟪P, Q⟫ * ⟪R, R⟫ - ⟪Q, R⟫ * ⟪R, P⟫) := by ring
    have hprod := mul_nonneg (by positivity : 0 ≤ cP * cQ * cR ^ 2) hnum
    linarith
  have hac_euc : 0 < ⟪cP • P - cR • R, cQ • Q - cR • R⟫ := by
    have h1 : ⟪cR • R, cP • P⟫ < 1 := by
      have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr hne_PR.symm)
      rw [norm_sub_sq_real, hnR, hnP] at hp; linarith
    have h2 : ⟪cQ • Q, cR • R⟫ < 1 := by
      have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr hne_QR)
      rw [norm_sub_sq_real, hnQ, hnR] at hp; linarith
    have hexp_sub : ⟪cP • P - cR • R, cQ • Q - cR • R⟫ =
        1 + ⟪cP • P, cQ • Q⟫ - ⟪cQ • Q, cR • R⟫ - ⟪cR • R, cP • P⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hnR, real_inner_comm (cQ • Q) (cR • R),
        real_inner_comm (cR • R) (cP • P)]
      ring
    rw [hexp_sub]
    exact v7_oct_acute_of_nonobtuse h2 h1 hnonobt
  exact ⟨hin_nn, hin_lt1, hnonobt, hac_euc⟩

-- tier: T2
private theorem octChord_step_vec (k : ℕ) (u v w : Euc 3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : 0 < ‖v + w‖) (hwu : 0 < ‖w + u‖) (huv : 0 < ‖u + v‖)
    (ha_lo : octSMin k ≤ ‖v - w‖ / 2) (ha_hi : ‖v - w‖ / 2 ≤ octSMax k)
    (hb_lo : octSMin k ≤ ‖w - u‖ / 2) (hb_hi : ‖w - u‖ / 2 ≤ octSMax k)
    (hc_lo : octSMin k ≤ ‖u - v‖ / 2) (hc_hi : ‖u - v‖ / 2 ≤ octSMax k) :
    (octSMin (k + 1) ≤ ‖v - SphericalTriMesh.unitMidpoint v w‖ / 2 ∧
      ‖v - SphericalTriMesh.unitMidpoint v w‖ / 2 ≤ octSMax (k + 1)) ∧
    (octSMin (k + 1) ≤ ‖w - SphericalTriMesh.unitMidpoint v w‖ / 2 ∧
      ‖w - SphericalTriMesh.unitMidpoint v w‖ / 2 ≤ octSMax (k + 1)) ∧
    (octSMin (k + 1) ≤
        ‖SphericalTriMesh.unitMidpoint v w - SphericalTriMesh.unitMidpoint w u‖ / 2 ∧
      ‖SphericalTriMesh.unitMidpoint v w - SphericalTriMesh.unitMidpoint w u‖ / 2 ≤
        octSMax (k + 1)) := by
  obtain ⟨hh1, hh2, hsa_id, hmid⟩ := unitMidpoint_halfChord_sq_formulas u v w hu hv hw hvw hwu
  obtain ⟨_, _, hsb_id, _⟩ := unitMidpoint_halfChord_sq_formulas v w u hv hw hu hwu huv
  set sa := ‖v - w‖ / 2; set ca := ‖v + w‖ / 2
  set sb := ‖w - u‖ / 2; set cb := ‖w + u‖ / 2; set sc := ‖u - v‖ / 2
  have hca_pos : 0 < ca := half_pos hvw
  have hcb_pos : 0 < cb := half_pos hwu
  have hnum_nn : 0 ≤ sc ^ 2 - (ca - cb) ^ 2 := by
    have hnonneg : 0 ≤ (‖SphericalTriMesh.unitMidpoint v w -
        SphericalTriMesh.unitMidpoint w u‖ / 2) ^ 2 := sq_nonneg _
    rw [hmid] at hnonneg
    have hden_pos : 0 < 4 * ca * cb := by positivity
    have hm := mul_nonneg hnonneg hden_pos.le
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at hm
  obtain ⟨hs_pos_k, hs_le_k, _, hS_ge1_k, _, _⟩ := octRec_bounds k
  obtain ⟨hs_pos_k1, hs_le_k1, _, hS_ge1_k1, _, _⟩ := octRec_bounds (k + 1)
  have hboth_sq :
      (octSMin (k + 1) ^ 2 ≤ sa ^ 2 / (2 * (1 + ca)) ∧
        sa ^ 2 / (2 * (1 + ca)) ≤ octSMax (k + 1) ^ 2) ∧
      (octSMin (k + 1) ^ 2 ≤ (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) ∧
        (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) ≤ octSMax (k + 1) ^ 2) := by
    rcases k with _ | m
    · have hsa0 : sa = 1 / Real.sqrt 2 := le_antisymm ha_hi ha_lo
      have hsb0 : sb = 1 / Real.sqrt 2 := le_antisymm hb_hi hb_lo
      have hsc0 : sc = 1 / Real.sqrt 2 := le_antisymm hc_hi hc_lo
      have hsa_sq : sa ^ 2 = 1 / 2 := by rw [hsa0, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have hsb_sq : sb ^ 2 = 1 / 2 := by rw [hsb0, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have hsc_sq : sc ^ 2 = 1 / 2 := by rw [hsc0, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have hca_sq : ca ^ 2 = 1 / 2 := by linarith [hsa_id]
      have hca_val : ca = 1 / Real.sqrt 2 := by
        have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
        exact (sq_eq_sq₀ hca_pos.le (by positivity)).mp (hca_sq.trans h1.symm)
      have hcb_val : cb = ca :=
        (sq_eq_sq₀ hcb_pos.le hca_pos.le).mp (by linarith [hsb_id, hsb_sq, hca_sq])
      have hs1_sq : octSMin 1 ^ 2 = (2 - Real.sqrt 2) / 4 := by
        have hlt2 : Real.sqrt 2 < 2 :=
          lt_of_pow_lt_pow_left₀ 2 zero_le_two (by rw [Real.sq_sqrt zero_le_two]; norm_num)
        dsimp [octSMin]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
      have hS1_sq : octSMax 1 ^ 2 = 1 / 4 := by
        rw [(hS_ge1_k1 le_rfl).2.1]; norm_num [octDenomA]
      have hhalf_eq : sa ^ 2 / (2 * (1 + ca)) = octSMin 1 ^ 2 := by
        rw [hsa_sq, hca_val, hs1_sq]
        have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        generalize hr2 : Real.sqrt 2 = r2 at hsq2_pos hsq2_2 ⊢
        field_simp [hsq2_pos.ne']
        nlinarith only [hsq2_2]
      have hmid_eq : (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) = octSMax 1 ^ 2 := by
        rw [hcb_val, sub_self, zero_pow two_ne_zero, sub_zero, hsc_sq, hS1_sq,
          show 4 * ca * ca = 4 * ca ^ 2 by ring, hca_sq]
        norm_num
      have hle1 : octSMin 1 ^ 2 ≤ octSMax 1 ^ 2 := pow_le_pow_left₀ hs_pos_k1.le hs_le_k1 2
      exact ⟨⟨hhalf_eq.symm.le, hhalf_eq.le.trans hle1⟩,
        ⟨hle1.trans hmid_eq.symm.le, hmid_eq.le⟩⟩
    · obtain ⟨hd1, hSm_sq, hSm_half⟩ := hS_ge1_k (Nat.le_add_left 1 m)
      obtain ⟨_, hSn_sq, _⟩ := hS_ge1_k1 (by omega)
      have hSn_rel : octSMax (m + 2) ^ 2 =
          octSMax (m + 1) ^ 2 / (4 * (1 - octSMax (m + 1) ^ 2)) := by
        rw [hSn_sq, hSm_sq]
        have hd1_r : (1 : ℝ) ≤ (octDenomA (m + 1) : ℝ) := by exact_mod_cast hd1
        have hden_eq : (octDenomA (m + 2) : ℝ) = 4 * (octDenomA (m + 1) : ℝ) - 1 := by
          change ((4 * octDenomA (m + 1) - 1 : ℕ) : ℝ) = _
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hden_eq]
        field_simp [(by linarith : (4 : ℝ) * (octDenomA (m + 1) : ℝ) ≠ 0),
          (by linarith : (4 : ℝ) * (4 * (octDenomA (m + 1) : ℝ) - 1) ≠ 0)]
      have hsn_rel : octSMin (m + 2) ^ 2 =
          (octSMin (m + 1) ^ 2 -
            (octSMax (m + 1) ^ 2 - octSMin (m + 1) ^ 2) ^ 2 /
              (4 * (1 - octSMax (m + 1) ^ 2))) / 4 := by
        have hp := hs_pos_k1
        dsimp [octSMin] at hp ⊢
        exact Real.sq_sqrt (Real.sqrt_pos.mp hp).le
      -- Generalize `Sj, sj, Sn, sn, sa, ca, sb, cb, sc` to plain `ℝ` variables so `nlinarith`
      -- never unfolds `octSMax`, `octSMin`, or `Euc 3` norms!
      generalize hSj_g : octSMax (m + 1) = Sj at *
      generalize hsj_g : octSMin (m + 1) = sj at *
      generalize hSn_g : octSMax (m + 2) = Sn at *
      generalize hsn_g : octSMin (m + 2) = sn at *
      clear hSj_g hsj_g hSn_g hsn_g hSm_sq hSn_sq hS_ge1_k hS_ge1_k1 hh1 hh2 hmid
      have h1_Sj : 0 < 1 - Sj ^ 2 := by
        have := pow_le_pow_left₀ (hs_pos_k.le.trans hs_le_k) hSm_half 2; linarith
      have hca_eq : ca = Real.sqrt (1 - sa ^ 2) :=
        (Real.sqrt_sq hca_pos.le).symm.trans (congrArg Real.sqrt hsa_id.symm)
      have hcb_eq : cb = Real.sqrt (1 - sb ^ 2) :=
        (Real.sqrt_sq hcb_pos.le).symm.trans (congrArg Real.sqrt hsb_id.symm)
      have hc_min_a : Real.sqrt (1 - Sj ^ 2) ≤ ca := by
        rw [hca_eq]
        exact Real.sqrt_le_sqrt
          (sub_le_sub_left (pow_le_pow_left₀ (hs_pos_k.le.trans ha_lo) ha_hi 2) 1)
      have hc_min_b : Real.sqrt (1 - Sj ^ 2) ≤ cb := by
        rw [hcb_eq]
        exact Real.sqrt_le_sqrt
          (sub_le_sub_left (pow_le_pow_left₀ (hs_pos_k.le.trans hb_lo) hb_hi 2) 1)
      have hc_le1_a : ca ≤ 1 := by
        rw [hca_eq]; exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg sa))
      have hc_le1_b : cb ≤ 1 := by
        rw [hcb_eq]; exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg sb))
      have hhalf_lb : sn ^ 2 ≤ sa ^ 2 / (2 * (1 + ca)) := by
        rw [hsn_rel]
        have hnn : 0 ≤ (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2)) := by positivity
        have h1 : (sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4 ≤ sj ^ 2 / 4 := by
          linarith
        have h2 : sj ^ 2 / 4 ≤ sa ^ 2 / (2 * (1 + ca)) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          have hsa_sq : sj ^ 2 ≤ sa ^ 2 := pow_le_pow_left₀ hs_pos_k.le ha_lo 2
          nlinarith
        exact h1.trans h2
      have hhalf_ub : sa ^ 2 / (2 * (1 + ca)) ≤ Sn ^ 2 := by
        rw [hSn_rel, div_le_div_iff₀ (by linarith) (by positivity)]
        set u_s := Real.sqrt (1 - Sj ^ 2)
        have hu_sq : u_s ^ 2 = 1 - Sj ^ 2 := Real.sq_sqrt h1_Sj.le
        have hu_le1 : u_s ≤ 1 := hc_min_a.trans hc_le1_a
        have hu_nn : 0 ≤ u_s := Real.sqrt_nonneg _
        have hden_in : 4 * (1 - Sj ^ 2) ≤ 2 * (1 + ca) := by
          have hfac : 2 * (1 + u_s) - 4 * u_s ^ 2 = 2 * (1 - u_s) * (1 + 2 * u_s) := by ring
          nlinarith only [hfac, hu_le1, hu_nn, hc_min_a, hu_sq]
        have hsa_sq : sa ^ 2 ≤ Sj ^ 2 := pow_le_pow_left₀ (hs_pos_k.le.trans ha_lo) ha_hi 2
        calc sa ^ 2 * (4 * (1 - Sj ^ 2))
            ≤ sa ^ 2 * (2 * (1 + ca)) := mul_le_mul_of_nonneg_left hden_in (sq_nonneg sa)
          _ ≤ Sj ^ 2 * (2 * (1 + ca)) := mul_le_mul_of_nonneg_right hsa_sq (by linarith)
      have hmid_ub : (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) ≤ Sn ^ 2 := by
        rw [hSn_rel, div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod_c : 1 - Sj ^ 2 ≤ ca * cb := by
          have hm := mul_le_mul hc_min_a hc_min_b (Real.sqrt_nonneg _) hca_pos.le
          rwa [Real.mul_self_sqrt h1_Sj.le] at hm
        have hnum_le : sc ^ 2 - (ca - cb) ^ 2 ≤ Sj ^ 2 := by
          have hsc_sq := pow_le_pow_left₀ (hs_pos_k.le.trans hc_lo) hc_hi 2
          linarith only [hsc_sq, sq_nonneg (ca - cb)]
        calc (sc ^ 2 - (ca - cb) ^ 2) * (4 * (1 - Sj ^ 2))
            ≤ (sc ^ 2 - (ca - cb) ^ 2) * (4 * ca * cb) :=
              mul_le_mul_of_nonneg_left (by linarith only [hprod_c]) hnum_nn
          _ ≤ Sj ^ 2 * (4 * ca * cb) := mul_le_mul_of_nonneg_right hnum_le (by positivity)
      have hmid_lb : sn ^ 2 ≤ (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) := by
        rw [hsn_rel]
        have hdiff_c : (ca - cb) ^ 2 ≤ (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2)) := by
          have hid : (ca - cb) * (ca + cb) = sb ^ 2 - sa ^ 2 := by
            linarith only [hsa_id, hsb_id, show (ca - cb) * (ca + cb) = ca ^ 2 - cb ^ 2 by ring]
          have habs : |sb ^ 2 - sa ^ 2| ≤ Sj ^ 2 - sj ^ 2 := by
            have ha1 := pow_le_pow_left₀ hs_pos_k.le ha_lo 2
            have ha2 := pow_le_pow_left₀ (hs_pos_k.le.trans ha_lo) ha_hi 2
            have hb1 := pow_le_pow_left₀ hs_pos_k.le hb_lo 2
            have hb2 := pow_le_pow_left₀ (hs_pos_k.le.trans hb_lo) hb_hi 2
            exact abs_le.mpr ⟨by linarith only [ha2, hb1], by linarith only [ha1, hb2]⟩
          have hsq_id : (ca - cb) ^ 2 * (ca + cb) ^ 2 = (sb ^ 2 - sa ^ 2) ^ 2 := by
            rw [← hid]; ring
          have hsum_sq : 4 * (1 - Sj ^ 2) ≤ (ca + cb) ^ 2 := by
            have h1 : (2 * Real.sqrt (1 - Sj ^ 2)) ^ 2 ≤ (ca + cb) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hc_min_a, hc_min_b]) 2
            rwa [mul_pow, Real.sq_sqrt h1_Sj.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
          have hrhs_sq : (sb ^ 2 - sa ^ 2) ^ 2 ≤ (Sj ^ 2 - sj ^ 2) ^ 2 := by
            rw [← sq_abs (sb ^ 2 - sa ^ 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [le_div_iff₀ (by positivity)]
          calc (ca - cb) ^ 2 * (4 * (1 - Sj ^ 2))
              ≤ (ca - cb) ^ 2 * (ca + cb) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
            _ = (sb ^ 2 - sa ^ 2) ^ 2 := hsq_id
            _ ≤ (Sj ^ 2 - sj ^ 2) ^ 2 := hrhs_sq
        have hsc_sq : sj ^ 2 ≤ sc ^ 2 := pow_le_pow_left₀ hs_pos_k.le hc_lo 2
        have h4_le : 4 * ca * cb ≤ 4 := by
          nlinarith only [hca_pos, hcb_pos, hc_le1_a, hc_le1_b]
        calc (sj ^ 2 - (Sj ^ 2 - sj ^ 2) ^ 2 / (4 * (1 - Sj ^ 2))) / 4
            ≤ (sc ^ 2 - (ca - cb) ^ 2) / 4 := by linarith only [hsc_sq, hdiff_c]
          _ ≤ (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) h4_le
      exact ⟨⟨hhalf_lb, hhalf_ub⟩, ⟨hmid_lb, hmid_ub⟩⟩
  have hsq_to_le : ∀ {d_val : ℝ}, 0 ≤ d_val →
      octSMin (k + 1) ^ 2 ≤ d_val ^ 2 → d_val ^ 2 ≤ octSMax (k + 1) ^ 2 →
      octSMin (k + 1) ≤ d_val ∧ d_val ≤ octSMax (k + 1) :=
    fun hd hlo hhi ↦ ⟨le_of_sq_le_sq hlo hd,
      le_of_sq_le_sq hhi (hs_pos_k1.le.trans hs_le_k1)⟩
  exact ⟨hsq_to_le (by positivity) (hh1 ▸ hboth_sq.1.1) (hh1 ▸ hboth_sq.1.2),
    hsq_to_le (by positivity) (hh2 ▸ hboth_sq.1.1) (hh2 ▸ hboth_sq.1.2),
    hsq_to_le (by positivity) (hmid ▸ hboth_sq.2.1) (hmid ▸ hboth_sq.2.2)⟩

-- tier: T2
private theorem octCorner_acuteness_step (k : ℕ) (U V W : Euc 3)
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hUV : 0 < ‖U + V‖) (hUW : 0 < ‖U + W‖)
    (hx0 : 0 ≤ ⟪V, W⟫) (hx1 : ⟪V, W⟫ < 1) (hxyz : ⟪W, U⟫ * ⟪U, V⟫ ≤ ⟪V, W⟫)
    (hy0 : 0 ≤ ⟪W, U⟫) (hy1 : ⟪W, U⟫ < 1) (hyzx : ⟪U, V⟫ * ⟪V, W⟫ ≤ ⟪W, U⟫)
    (hz0 : 0 ≤ ⟪U, V⟫) (hz1 : ⟪U, V⟫ < 1) (hzxy : ⟪V, W⟫ * ⟪W, U⟫ ≤ ⟪U, V⟫)
    (hc01 : octSMin (k + 1) ≤ ‖U - SphericalTriMesh.unitMidpoint U V‖ / 2 ∧
      ‖U - SphericalTriMesh.unitMidpoint U V‖ / 2 ≤ octSMax (k + 1))
    (hc02 : octSMin (k + 1) ≤ ‖U - SphericalTriMesh.unitMidpoint U W‖ / 2 ∧
      ‖U - SphericalTriMesh.unitMidpoint U W‖ / 2 ≤ octSMax (k + 1))
    (hc12 : octSMin (k + 1) ≤
        ‖SphericalTriMesh.unitMidpoint U V - SphericalTriMesh.unitMidpoint U W‖ / 2 ∧
      ‖SphericalTriMesh.unitMidpoint U V - SphericalTriMesh.unitMidpoint U W‖ / 2 ≤
        octSMax (k + 1))
    (i j r : Fin 3) (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j) :
    let P := ![U, SphericalTriMesh.unitMidpoint U V, SphericalTriMesh.unitMidpoint U W]
    0 ≤ ⟪P i, P j⟫ ∧ ⟪P i, P j⟫ < 1 ∧ ⟪P j, P r⟫ * ⟪P r, P i⟫ ≤ ⟪P i, P j⟫ ∧
    0 < ⟪P i - P r, P j - P r⟫ ∧
    octSMin (k + 1) ≤ ‖P i - P j‖ / 2 ∧ ‖P i - P j‖ / 2 ≤ octSMax (k + 1) := by
  let P0 := U
  let P1 := SphericalTriMesh.unitMidpoint U V
  let P2 := SphericalTriMesh.unitMidpoint U W
  have hpos_s1 := (octRec_bounds (k + 1)).1
  have hne_of_chord : ∀ a b : Euc 3, octSMin (k + 1) ≤ ‖a - b‖ / 2 → a ≠ b :=
    fun a b hle h ↦ by rw [h, sub_self, norm_zero, zero_div] at hle; linarith
  have hne01 : P0 ≠ P1 := hne_of_chord P0 P1 hc01.1
  have hne02 : P0 ≠ P2 := hne_of_chord P0 P2 hc02.1
  have hne12 : P1 ≠ P2 := hne_of_chord P1 P2 hc12.1
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV, one_pow]
  have hWW : ⟪W, W⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hW, one_pow]
  have hn1 : ‖(‖U + V‖)⁻¹ • (U + V)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hUV, inv_mul_cancel₀ hUV.ne']
  have hn2 : ‖(‖U + W‖)⁻¹ • (U + W)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hUW, inv_mul_cancel₀ hUW.ne']
  have h1U : (1 : ℝ) • U = U := one_smul ℝ U
  have h_U_UV : ⟪U, U + V⟫ = 1 + ⟪U, V⟫ := by rw [inner_add_right, hUU]
  have h_U_UW : ⟪U, U + W⟫ = 1 + ⟪W, U⟫ := by rw [inner_add_right, hUU, real_inner_comm W U]
  have h_UV_UV : ⟪U + V, U + V⟫ = 2 * (1 + ⟪U, V⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hUU, hVV, real_inner_comm U V]; ring
  have h_UW_UW : ⟪U + W, U + W⟫ = 2 * (1 + ⟪W, U⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hUU, hWW, real_inner_comm W U]; ring
  have h_UV_UW : ⟪U + V, U + W⟫ = 1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hUU, real_inner_comm W U,
      real_inner_comm U V]; ring
  let P : Fin 3 → Euc 3 := ![P0, P1, P2]
  have hsymm : ∀ (a b c : Fin 3),
      (0 ≤ ⟪P a, P b⟫ ∧ ⟪P a, P b⟫ < 1 ∧ ⟪P b, P c⟫ * ⟪P c, P a⟫ ≤ ⟪P a, P b⟫ ∧
       0 < ⟪P a - P c, P b - P c⟫ ∧
       octSMin (k + 1) ≤ ‖P a - P b‖ / 2 ∧ ‖P a - P b‖ / 2 ≤ octSMax (k + 1)) →
      (0 ≤ ⟪P b, P a⟫ ∧ ⟪P b, P a⟫ < 1 ∧ ⟪P a, P c⟫ * ⟪P c, P b⟫ ≤ ⟪P b, P a⟫ ∧
       0 < ⟪P b - P c, P a - P c⟫ ∧
       octSMin (k + 1) ≤ ‖P b - P a‖ / 2 ∧ ‖P b - P a‖ / 2 ≤ octSMax (k + 1)) := by
    intro a b c h
    rw [real_inner_comm (P a) (P b), real_inner_comm (P c) (P a),
      real_inner_comm (P b) (P c), mul_comm ⟪P c, P a⟫ _,
      real_inner_comm (P a - P c) _, norm_sub_rev (P b) _]
    exact h
  have hcase_r0 :
      0 ≤ ⟪P1, P2⟫ ∧ ⟪P1, P2⟫ < 1 ∧ ⟪P2, P0⟫ * ⟪P0, P1⟫ ≤ ⟪P1, P2⟫ ∧
      0 < ⟪P1 - P0, P2 - P0⟫ := by
    have hs := octScale_nonobtuse (U + V) (U + W) U (‖U + V‖)⁻¹ (‖U + W‖)⁻¹ 1
      (inv_pos.mpr hUV) (inv_pos.mpr hUW) one_pos hn1 hn2 (by rw [h1U]; exact hU)
      hne12 (by rw [h1U]; exact hne01.symm) (by rw [h1U]; exact hne02.symm)
      (by rw [h_UV_UW]; linarith only [hx0, hy0, hz0])
      (by rw [h_UV_UW, hUU, real_inner_comm U (U + W), h_U_UW, h_U_UV]; linarith only [hxyz])
    dsimp only [P0, P1, P2, SphericalTriMesh.unitMidpoint]
    rwa [h1U] at hs
  have hcase_r1 :
      0 ≤ ⟪P0, P2⟫ ∧ ⟪P0, P2⟫ < 1 ∧ ⟪P2, P1⟫ * ⟪P1, P0⟫ ≤ ⟪P0, P2⟫ ∧
      0 < ⟪P0 - P1, P2 - P1⟫ := by
    have hs := octScale_nonobtuse U (U + W) (U + V) 1 (‖U + W‖)⁻¹ (‖U + V‖)⁻¹
      one_pos (inv_pos.mpr hUW) (inv_pos.mpr hUV) (by rw [h1U]; exact hU) hn2 hn1
      (by rw [h1U]; exact hne02) (by rw [h1U]; exact hne01) hne12.symm
      (by rw [h_U_UW]; linarith only [hy0])
      (by
        rw [h_U_UW, h_UV_UV, real_inner_comm (U + V) (U + W), h_UV_UW,
          real_inner_comm U (U + V), h_U_UV]
        have hp := v7_oct_nonobtuse_corner_adj hx1 (by linarith only [hz0] : -1 < ⟪U, V⟫) hz1
          (by linarith only [hyzx] : ⟪V, W⟫ * ⟪U, V⟫ ≤ ⟪W, U⟫)
        have hid : (1 + ⟪W, U⟫) * (2 * (1 + ⟪U, V⟫)) -
            (1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫) * (1 + ⟪U, V⟫) =
            (1 + ⟪U, V⟫) * ((1 - ⟪V, W⟫) * (1 - ⟪U, V⟫) + (⟪W, U⟫ - ⟪V, W⟫ * ⟪U, V⟫)) := by ring
        linarith only [hp, hid])
    dsimp only [P0, P1, P2, SphericalTriMesh.unitMidpoint]
    rwa [h1U] at hs
  have hcase_r2 :
      0 ≤ ⟪P0, P1⟫ ∧ ⟪P0, P1⟫ < 1 ∧ ⟪P1, P2⟫ * ⟪P2, P0⟫ ≤ ⟪P0, P1⟫ ∧
      0 < ⟪P0 - P2, P1 - P2⟫ := by
    have hs := octScale_nonobtuse U (U + V) (U + W) 1 (‖U + V‖)⁻¹ (‖U + W‖)⁻¹
      one_pos (inv_pos.mpr hUV) (inv_pos.mpr hUW) (by rw [h1U]; exact hU) hn1 hn2
      (by rw [h1U]; exact hne01) (by rw [h1U]; exact hne02) hne12
      (by rw [h_U_UV]; linarith only [hz0])
      (by
        rw [h_U_UV, h_UW_UW, h_UV_UW, real_inner_comm U (U + W), h_U_UW]
        have hp := v7_oct_nonobtuse_corner_adj hx1 (by linarith only [hy0] : -1 < ⟪W, U⟫) hy1 hzxy
        have hid : (1 + ⟪U, V⟫) * (2 * (1 + ⟪W, U⟫)) -
            (1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫) * (1 + ⟪W, U⟫) =
            (1 + ⟪W, U⟫) * ((1 - ⟪V, W⟫) * (1 - ⟪W, U⟫) + (⟪U, V⟫ - ⟪V, W⟫ * ⟪W, U⟫)) := by ring
        linarith only [hp, hid])
    dsimp only [P0, P1, P2, SphericalTriMesh.unitMidpoint]
    rwa [h1U] at hs
  change 0 ≤ ⟪P i, P j⟫ ∧ ⟪P i, P j⟫ < 1 ∧ ⟪P j, P r⟫ * ⟪P r, P i⟫ ≤ ⟪P i, P j⟫ ∧
    0 < ⟪P i - P r, P j - P r⟫ ∧
    octSMin (k + 1) ≤ ‖P i - P j‖ / 2 ∧ ‖P i - P j‖ / 2 ≤ octSMax (k + 1)
  rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) r with rfl | rfl | rfl <;>
    rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) i with rfl | rfl | rfl <;>
    rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) j with rfl | rfl | rfl <;>
    try contradiction
  · exact ⟨hcase_r0.1, hcase_r0.2.1, hcase_r0.2.2.1, hcase_r0.2.2.2, hc12.1, hc12.2⟩
  · exact hsymm 1 2 0 ⟨hcase_r0.1, hcase_r0.2.1, hcase_r0.2.2.1, hcase_r0.2.2.2, hc12.1, hc12.2⟩
  · exact ⟨hcase_r1.1, hcase_r1.2.1, hcase_r1.2.2.1, hcase_r1.2.2.2, hc02.1, hc02.2⟩
  · exact hsymm 0 2 1 ⟨hcase_r1.1, hcase_r1.2.1, hcase_r1.2.2.1, hcase_r1.2.2.2, hc02.1, hc02.2⟩
  · exact ⟨hcase_r2.1, hcase_r2.2.1, hcase_r2.2.2.1, hcase_r2.2.2.2, hc01.1, hc01.2⟩
  · exact hsymm 0 1 2 ⟨hcase_r2.1, hcase_r2.2.1, hcase_r2.2.2.1, hcase_r2.2.2.2, hc01.1, hc01.2⟩

-- tier: T2
private theorem octCenter_acuteness_one (U V W : Euc 3)
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hUV : 0 < ‖U + V‖) (hUW : 0 < ‖U + W‖) (hVW : 0 < ‖V + W‖)
    (hx0 : 0 ≤ ⟪V, W⟫) (_hx1 : ⟪V, W⟫ < 1) (hxyz : ⟪W, U⟫ * ⟪U, V⟫ ≤ ⟪V, W⟫)
    (hy0 : 0 ≤ ⟪W, U⟫) (hy1 : ⟪W, U⟫ < 1)
    (hz0 : 0 ≤ ⟪U, V⟫) (hz1 : ⟪U, V⟫ < 1)
    (hne01 : SphericalTriMesh.unitMidpoint U V ≠ SphericalTriMesh.unitMidpoint U W)
    (hne02 : SphericalTriMesh.unitMidpoint U V ≠ SphericalTriMesh.unitMidpoint V W)
    (hne12 : SphericalTriMesh.unitMidpoint U W ≠ SphericalTriMesh.unitMidpoint V W) :
    let mUV := SphericalTriMesh.unitMidpoint U V
    let mUW := SphericalTriMesh.unitMidpoint U W
    let mVW := SphericalTriMesh.unitMidpoint V W
    0 ≤ ⟪mUV, mUW⟫ ∧ ⟪mUV, mUW⟫ < 1 ∧ ⟪mUW, mVW⟫ * ⟪mVW, mUV⟫ ≤ ⟪mUV, mUW⟫ ∧
    0 < ⟪mUV - mVW, mUW - mVW⟫ := by
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV, one_pow]
  have hWW : ⟪W, W⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hW, one_pow]
  have hnUV : ‖SphericalTriMesh.unitMidpoint U V‖ = 1 := by
    dsimp [SphericalTriMesh.unitMidpoint]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hUV, inv_mul_cancel₀ hUV.ne']
  have hnUW : ‖SphericalTriMesh.unitMidpoint U W‖ = 1 := by
    dsimp [SphericalTriMesh.unitMidpoint]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hUW, inv_mul_cancel₀ hUW.ne']
  have hnVW : ‖SphericalTriMesh.unitMidpoint V W‖ = 1 := by
    dsimp [SphericalTriMesh.unitMidpoint]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hVW, inv_mul_cancel₀ hVW.ne']
  have h_UV_UW : ⟪U + V, U + W⟫ = 1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hUU, real_inner_comm W U,
      real_inner_comm U V]; ring
  have h_UW_VW : ⟪U + W, V + W⟫ = 1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hWW, real_inner_comm W U,
      real_inner_comm V W]; ring
  have h_VW_UV : ⟪V + W, U + V⟫ = 1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hVV, real_inner_comm U V,
      real_inner_comm V W]; ring
  have h_VW_VW : ⟪V + W, V + W⟫ = 2 * (1 + ⟪V, W⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hVV, hWW, real_inner_comm V W]; ring
  exact octScale_nonobtuse (U + V) (U + W) (V + W) (‖U + V‖)⁻¹ (‖U + W‖)⁻¹ (‖V + W‖)⁻¹
    (inv_pos.mpr hUV) (inv_pos.mpr hUW) (inv_pos.mpr hVW) hnUV hnUW hnVW hne01 hne02 hne12
    (by rw [h_UV_UW]; linarith only [hx0, hy0, hz0])
    (by
      rw [h_UV_UW, h_VW_VW, h_UW_VW, h_VW_UV]
      have hp := v7_oct_nonobtuse_center hy0 hy1 hx0 hz0 hz1 hxyz
      have hid : (1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫) * (2 * (1 + ⟪V, W⟫)) -
          (1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫) * (1 + ⟪V, W⟫ + ⟪W, U⟫ + ⟪U, V⟫) =
          (1 + ⟪W, U⟫ + ⟪V, W⟫ + ⟪U, V⟫) *
            ((1 - ⟪W, U⟫) * (1 - ⟪U, V⟫) + (⟪V, W⟫ - ⟪W, U⟫ * ⟪U, V⟫)) := by ring
      linarith only [hp, hid])

-- tier: T2
private theorem octSubdiv_3pts_step (k : ℕ) (A B C : Euc 3)
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hAB_pos : 0 < ‖A + B‖) (hBC_pos : 0 < ‖B + C‖) (hCA_pos : 0 < ‖C + A‖)
    (hx0 : 0 ≤ ⟪B, C⟫) (hx1 : ⟪B, C⟫ < 1) (hxyz : ⟪C, A⟫ * ⟪A, B⟫ ≤ ⟪B, C⟫)
    (hy0 : 0 ≤ ⟪C, A⟫) (hy1 : ⟪C, A⟫ < 1) (hyzx : ⟪A, B⟫ * ⟪B, C⟫ ≤ ⟪C, A⟫)
    (hz0 : 0 ≤ ⟪A, B⟫) (hz1 : ⟪A, B⟫ < 1) (hzxy : ⟪B, C⟫ * ⟪C, A⟫ ≤ ⟪A, B⟫)
    (hsa_lo : octSMin k ≤ ‖B - C‖ / 2) (hsa_hi : ‖B - C‖ / 2 ≤ octSMax k)
    (hsb_lo : octSMin k ≤ ‖C - A‖ / 2) (hsb_hi : ‖C - A‖ / 2 ≤ octSMax k)
    (hsc_lo : octSMin k ≤ ‖A - B‖ / 2) (hsc_hi : ‖A - B‖ / 2 ≤ octSMax k)
    (ch : Fin 3 ⊕ Unit) (i j r : Fin 3) (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j) :
    let pi := sphSubChild ![A, B, C] ch i
    let pj := sphSubChild ![A, B, C] ch j
    let pr := sphSubChild ![A, B, C] ch r
    0 ≤ ⟪pi, pj⟫ ∧ ⟪pi, pj⟫ < 1 ∧ ⟪pj, pr⟫ * ⟪pr, pi⟫ ≤ ⟪pi, pj⟫ ∧
    0 < ⟪pi - pr, pj - pr⟫ ∧
    octSMin (k + 1) ≤ ‖pi - pj‖ / 2 ∧ ‖pi - pj‖ / 2 ≤ octSMax (k + 1) := by
  have hAC_pos : 0 < ‖A + C‖ := by rwa [add_comm]
  have hBA_pos : 0 < ‖B + A‖ := by rwa [add_comm]
  have hCB_pos : 0 < ‖C + B‖ := by rwa [add_comm]
  have hstep_A := octChord_step_vec k A B C hA hB hC hBC_pos hCA_pos hAB_pos
    hsa_lo hsa_hi hsb_lo hsb_hi hsc_lo hsc_hi
  have hstep_B := octChord_step_vec k B C A hB hC hA hCA_pos hAB_pos hBC_pos
    hsb_lo hsb_hi hsc_lo hsc_hi hsa_lo hsa_hi
  have hstep_C := octChord_step_vec k C A B hC hA hB hAB_pos hBC_pos hCA_pos
    hsc_lo hsc_hi hsa_lo hsa_hi hsb_lo hsb_hi
  set mAB := SphericalTriMesh.unitMidpoint A B
  set mBC := SphericalTriMesh.unitMidpoint B C
  set mCA := SphericalTriMesh.unitMidpoint C A
  have hmCA_sym : SphericalTriMesh.unitMidpoint A C = mCA := by
    dsimp [mCA, SphericalTriMesh.unitMidpoint]; rw [add_comm]
  have hmBA_sym : SphericalTriMesh.unitMidpoint B A = mAB := by
    dsimp [mAB, SphericalTriMesh.unitMidpoint]; rw [add_comm]
  have hmCB_sym : SphericalTriMesh.unitMidpoint C B = mBC := by
    dsimp [mBC, SphericalTriMesh.unitMidpoint]; rw [add_comm]
  have hpos_s1 := (octRec_bounds (k + 1)).1
  have hne_of_chord : ∀ a b : Euc 3, octSMin (k + 1) ≤ ‖a - b‖ / 2 → a ≠ b :=
    fun a b hle h ↦ by rw [h, sub_self, norm_zero, zero_div] at hle; linarith
  rcases ch with c | ⟨⟩
  · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c with rfl | rfl | rfl
    · dsimp [sphSubChild]
      exact octCorner_acuteness_step k A B C hA hB hC hAB_pos hAC_pos
        hx0 hx1 hxyz hy0 hy1 hyzx hz0 hz1 hzxy
        hstep_C.1 (by rw [hmCA_sym]; exact hstep_B.2.1)
        (by rw [hmCA_sym, norm_sub_rev]; exact hstep_B.2.2)
        i j r hir hjr hij
    · let σ : Fin 3 → Fin 3 := ![2, 0, 1]
      have hσ_inj : Function.Injective σ := by decide
      have hrew : ∀ s : Fin 3,
          sphSubChild ![A, B, C] (Sum.inl 1) s =
            ![B, SphericalTriMesh.unitMidpoint B C, SphericalTriMesh.unitMidpoint B A] (σ s) := by
        intro s; fin_cases s <;> dsimp [sphSubChild, σ]
        exact hmBA_sym.symm
      have hc := octCorner_acuteness_step k B C A hB hC hA hBC_pos hBA_pos
        hy0 hy1 hyzx hz0 hz1 hzxy hx0 hx1 hxyz
        hstep_A.1
        (by rw [hmBA_sym]; exact hstep_C.2.1)
        (by rw [hmBA_sym, norm_sub_rev]; exact hstep_C.2.2)
        (σ i) (σ j) (σ r) (hσ_inj.ne hir) (hσ_inj.ne hjr) (hσ_inj.ne hij)
      dsimp only at hc ⊢
      rwa [← hrew i, ← hrew j, ← hrew r] at hc
    · let σ : Fin 3 → Fin 3 := ![1, 2, 0]
      have hσ_inj : Function.Injective σ := by decide
      have hrew : ∀ s : Fin 3,
          sphSubChild ![A, B, C] (Sum.inl 2) s =
            ![C, SphericalTriMesh.unitMidpoint C A, SphericalTriMesh.unitMidpoint C B] (σ s) := by
        intro s; fin_cases s <;> dsimp [sphSubChild, σ]
        · exact hmCA_sym
        · exact hmCB_sym.symm
      have hc := octCorner_acuteness_step k C A B hC hA hB hCA_pos hCB_pos
        hz0 hz1 hzxy hx0 hx1 hxyz hy0 hy1 hyzx
        hstep_B.1
        (by rw [hmCB_sym]; exact hstep_A.2.1)
        (by rw [hmCB_sym, norm_sub_rev]; exact hstep_A.2.2)
        (σ i) (σ j) (σ r) (hσ_inj.ne hir) (hσ_inj.ne hjr) (hσ_inj.ne hij)
      dsimp only at hc ⊢
      rwa [← hrew i, ← hrew j, ← hrew r] at hc
  · dsimp [sphSubChild]
    rw [hmCA_sym]
    have hc01 : octSMin (k + 1) ≤ ‖mAB - mCA‖ / 2 ∧ ‖mAB - mCA‖ / 2 ≤ octSMax (k + 1) := by
      rw [norm_sub_rev]; exact hstep_B.2.2
    have hc02 : octSMin (k + 1) ≤ ‖mAB - mBC‖ / 2 ∧ ‖mAB - mBC‖ / 2 ≤ octSMax (k + 1) :=
      hstep_C.2.2
    have hc12 : octSMin (k + 1) ≤ ‖mCA - mBC‖ / 2 ∧ ‖mCA - mBC‖ / 2 ≤ octSMax (k + 1) := by
      rw [norm_sub_rev]; exact hstep_A.2.2
    have hr2 := octCenter_acuteness_one A B C hA hB hC hAB_pos hAC_pos hBC_pos
      hx0 hx1 hxyz hy0 hy1 hz0 hz1
      (by rw [hmCA_sym]; exact hne_of_chord mAB mCA hc01.1)
      (hne_of_chord mAB mBC hc02.1)
      (by rw [hmCA_sym]; exact hne_of_chord mCA mBC hc12.1)
    rw [hmCA_sym] at hr2
    have hr1 := octCenter_acuteness_one B A C hB hA hC hBA_pos hBC_pos hAC_pos
      (by rwa [real_inner_comm] : 0 ≤ ⟪A, C⟫)
      (by rwa [real_inner_comm] : ⟪A, C⟫ < 1)
      (by rw [real_inner_comm B C, real_inner_comm A B, real_inner_comm C A]; linarith only [hyzx])
      (by rwa [real_inner_comm] : 0 ≤ ⟪C, B⟫)
      (by rwa [real_inner_comm] : ⟪C, B⟫ < 1)
      (by rwa [real_inner_comm] : 0 ≤ ⟪B, A⟫)
      (by rwa [real_inner_comm] : ⟪B, A⟫ < 1)
      (by rw [hmBA_sym]; exact hne_of_chord mAB mBC hc02.1)
      (by rw [hmBA_sym, hmCA_sym]; exact hne_of_chord mAB mCA hc01.1)
      (by rw [hmCA_sym]; exact (hne_of_chord mCA mBC hc12.1).symm)
    rw [hmBA_sym, hmCA_sym] at hr1
    have hr0 := octCenter_acuteness_one C A B hC hA hB hCA_pos hCB_pos hAB_pos
      hz0 hz1 hzxy hx0 hx1 hy0 hy1
      (by rw [hmCB_sym]; exact hne_of_chord mCA mBC hc12.1)
      (hne_of_chord mAB mCA hc01.1).symm
      (by rw [hmCB_sym]; exact (hne_of_chord mAB mBC hc02.1).symm)
    rw [hmCB_sym] at hr0
    let Q : Fin 3 → Euc 3 := ![mAB, mCA, mBC]
    have hsymm_Q : ∀ (a b c : Fin 3),
        (0 ≤ ⟪Q a, Q b⟫ ∧ ⟪Q a, Q b⟫ < 1 ∧ ⟪Q b, Q c⟫ * ⟪Q c, Q a⟫ ≤ ⟪Q a, Q b⟫ ∧
         0 < ⟪Q a - Q c, Q b - Q c⟫ ∧
         octSMin (k + 1) ≤ ‖Q a - Q b‖ / 2 ∧ ‖Q a - Q b‖ / 2 ≤ octSMax (k + 1)) →
        (0 ≤ ⟪Q b, Q a⟫ ∧ ⟪Q b, Q a⟫ < 1 ∧ ⟪Q a, Q c⟫ * ⟪Q c, Q b⟫ ≤ ⟪Q b, Q a⟫ ∧
         0 < ⟪Q b - Q c, Q a - Q c⟫ ∧
         octSMin (k + 1) ≤ ‖Q b - Q a‖ / 2 ∧ ‖Q b - Q a‖ / 2 ≤ octSMax (k + 1)) := by
      intro a b c h
      rw [real_inner_comm (Q a) (Q b), real_inner_comm (Q c) (Q a),
        real_inner_comm (Q b) (Q c), mul_comm ⟪Q c, Q a⟫ _,
        real_inner_comm (Q a - Q c) _, norm_sub_rev (Q b) _]
      exact h
    change 0 ≤ ⟪Q i, Q j⟫ ∧ ⟪Q i, Q j⟫ < 1 ∧ ⟪Q j, Q r⟫ * ⟪Q r, Q i⟫ ≤ ⟪Q i, Q j⟫ ∧
      0 < ⟪Q i - Q r, Q j - Q r⟫ ∧
      octSMin (k + 1) ≤ ‖Q i - Q j‖ / 2 ∧ ‖Q i - Q j‖ / 2 ≤ octSMax (k + 1)
    rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) r with rfl | rfl | rfl <;>
      rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) j with rfl | rfl | rfl <;>
      try contradiction
    · exact ⟨hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hc12.1, hc12.2⟩
    · exact hsymm_Q 1 2 0 ⟨hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hc12.1, hc12.2⟩
    · exact ⟨hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2, hc02.1, hc02.2⟩
    · exact hsymm_Q 0 2 1 ⟨hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2, hc02.1, hc02.2⟩
    · exact ⟨hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2, hc01.1, hc01.2⟩
    · exact hsymm_Q 0 1 2 ⟨hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2, hc01.1, hc01.2⟩

-- tier: T2
private theorem octFan_step (P₁ P₂ : Fin 3 → Euc 3) (ch₁ ch₂ : Fin 3 ⊕ Unit)
    (hdet₁ : ⟪cross3 (P₁ 0) (P₁ 1), P₁ 2⟫ ≠ 0)
    (hdet₂ : ⟪cross3 (P₂ 0) (P₂ 1), P₂ 2⟫ ≠ 0)
    (hsum₁ : ∀ i j : Fin 3, 0 < ‖P₁ i + P₁ j‖)
    (hsum₂ : ∀ i j : Fin 3, 0 < ‖P₂ i + P₂ j‖)
    (hfan_P : ∀ {γ₁ γ₂ : Fin 3 → ℝ}, (∀ m, 0 ≤ γ₁ m) → (∀ m, 0 ≤ γ₂ m) →
      (∑ m, γ₁ m • P₁ m) = (∑ m, γ₂ m • P₂ m) →
      (∀ m, 0 < γ₁ m → ∃ r, P₂ r = P₁ m) ∧ (∀ r, 0 < γ₂ r → ∃ m, P₁ m = P₂ r))
    {α β : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (heq : (∑ m, α m • sphSubChild P₁ ch₁ m) = ∑ m, β m • sphSubChild P₂ ch₂ m)
    (i : Fin 3) (hi_pos : 0 < α i) :
    ∃ j : Fin 3, sphSubChild P₂ ch₂ j = sphSubChild P₁ ch₁ i := by
  have hexp_in : ∀ u v : Euc 3,
      ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := fun u v ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  let mkG : (Fin 3 → ℝ) → (Fin 3 ⊕ Unit) → (Fin 3 → ℝ) → Fin 3 → ℝ
    | b, Sum.inl ⟨0, _⟩, ξ, ⟨0, _⟩ => ξ 0 + ξ 1 * b 2 + ξ 2 * b 1
    | b, Sum.inl ⟨0, _⟩, ξ, ⟨1, _⟩ => ξ 1 * b 2
    | b, Sum.inl ⟨0, _⟩, ξ, ⟨2, _⟩ => ξ 2 * b 1
    | b, Sum.inl ⟨1, _⟩, ξ, ⟨0, _⟩ => ξ 0 * b 2
    | b, Sum.inl ⟨1, _⟩, ξ, ⟨1, _⟩ => ξ 1 + ξ 0 * b 2 + ξ 2 * b 0
    | b, Sum.inl ⟨1, _⟩, ξ, ⟨2, _⟩ => ξ 2 * b 0
    | b, Sum.inl ⟨2, _⟩, ξ, ⟨0, _⟩ => ξ 0 * b 1
    | b, Sum.inl ⟨2, _⟩, ξ, ⟨1, _⟩ => ξ 1 * b 0
    | b, Sum.inl ⟨2, _⟩, ξ, ⟨2, _⟩ => ξ 2 + ξ 0 * b 1 + ξ 1 * b 0
    | b, Sum.inr (), ξ, ⟨0, _⟩ => ξ 0 * b 2 + ξ 1 * b 1
    | b, Sum.inr (), ξ, ⟨1, _⟩ => ξ 0 * b 2 + ξ 2 * b 0
    | b, Sum.inr (), ξ, ⟨2, _⟩ => ξ 1 * b 1 + ξ 2 * b 0
  have hmkG_ineq : ∀ (b : Fin 3 → ℝ) (ch : Fin 3 ⊕ Unit) (ξ : Fin 3 → ℝ),
      (∀ m, 0 < b m) → (∀ m, 0 ≤ ξ m) →
      (∀ m, 0 ≤ mkG b ch ξ m) ∧
      (∀ c : Fin 3, ch ≠ Sum.inl c → 2 * mkG b ch ξ c ≤ ∑ m, mkG b ch ξ m) ∧
      (∀ s : Fin 3, ch = Sum.inl s → ∑ m, mkG b ch ξ m ≤ 2 * mkG b ch ξ s) := by
    intro b ch ξ hb hξ
    have hb0 := (hb 0).le; have hb1 := (hb 1).le; have hb2 := (hb 2).le
    have hξ0 := hξ 0; have hξ1 := hξ 1; have hξ2 := hξ 2
    refine ⟨?_, ?_, ?_⟩
    · rcases ch with c | ⟨⟩
      · fin_cases c <;> intro m <;> fin_cases m <;> dsimp [mkG] <;> positivity
      · intro m; fin_cases m <;> dsimp [mkG] <;> positivity
    · intro c hne; rw [Fin.sum_univ_three]
      rcases ch with c' | ⟨⟩
      · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c' with rfl | rfl | rfl <;>
          rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c with rfl | rfl | rfl <;>
          try exact (hne rfl).elim
        all_goals dsimp [mkG]; nlinarith
      · fin_cases c <;> (dsimp [mkG]; nlinarith)
    · rintro s rfl; rw [Fin.sum_univ_three]
      fin_cases s <;> (dsimp [mkG]; nlinarith)
  let eInv : (Fin 3 → Euc 3) → Fin 3 → ℝ := fun P ↦
    ![(‖P 1 + P 2‖)⁻¹, (‖P 0 + P 2‖)⁻¹, (‖P 0 + P 1‖)⁻¹]
  have hmkG_sum : ∀ (P : Fin 3 → Euc 3) (ch : Fin 3 ⊕ Unit) (ξ : Fin 3 → ℝ),
      (∑ m, ξ m • sphSubChild P ch m) = ∑ m, mkG (eInv P) ch ξ m • P m := by
    intro P ch ξ
    generalize heb : eInv P = b
    have hm01 : SphericalTriMesh.unitMidpoint (P 0) (P 1) = b 2 • P 0 + b 2 • P 1 := by
      rw [← heb]; simp [SphericalTriMesh.unitMidpoint, eInv, smul_add]
    have hm02 : SphericalTriMesh.unitMidpoint (P 0) (P 2) = b 1 • P 0 + b 1 • P 2 := by
      rw [← heb]; simp [SphericalTriMesh.unitMidpoint, eInv, smul_add]
    have hm12 : SphericalTriMesh.unitMidpoint (P 1) (P 2) = b 0 • P 1 + b 0 • P 2 := by
      rw [← heb]; simp [SphericalTriMesh.unitMidpoint, eInv, smul_add]
    rcases ch with c | ⟨⟩
    · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c with rfl | rfl | rfl <;>
        (rw [Fin.sum_univ_three, Fin.sum_univ_three];
         simp only [sphSubChild, mkG, hm01, hm02, hm12];
         dsimp; module)
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [sphSubChild, mkG, hm01, hm02, hm12]
      dsimp; module
  have hb1_pos : ∀ m, 0 < eInv P₁ m := fun m ↦ by
    fin_cases m <;> dsimp [eInv] <;> exact inv_pos.mpr (hsum₁ _ _)
  have hb2_pos : ∀ m, 0 < eInv P₂ m := fun m ↦ by
    fin_cases m <;> dsimp [eInv] <;> exact inv_pos.mpr (hsum₂ _ _)
  generalize hb1_def : eInv P₁ = b1 at hb1_pos
  generalize hb2_def : eInv P₂ = b2 at hb2_pos
  have h1_sum : (∑ m, α m • sphSubChild P₁ ch₁ m) = ∑ m, mkG b1 ch₁ α m • P₁ m :=
    hb1_def ▸ hmkG_sum P₁ ch₁ α
  have h2_sum : (∑ m, β m • sphSubChild P₂ ch₂ m) = ∑ m, mkG b2 ch₂ β m • P₂ m :=
    hb2_def ▸ hmkG_sum P₂ ch₂ β
  obtain ⟨hγ₁_nn, _, _⟩ := hmkG_ineq b1 ch₁ α hb1_pos hα
  obtain ⟨hγ₂_nn, hle_half_2, hge_half_2⟩ := hmkG_ineq b2 ch₂ β hb2_pos hβ
  generalize hγ₁_def : mkG b1 ch₁ α = γ₁ at h1_sum hγ₁_nn
  generalize hγ₂_def : mkG b2 ch₂ β = γ₂ at h2_sum hγ₂_nn hle_half_2 hge_half_2
  have hγ_comb : (∑ m, γ₁ m • P₁ m) = ∑ m, γ₂ m • P₂ m := h1_sum.symm.trans (heq.trans h2_sum)
  obtain ⟨hmap₁, hmap₂⟩ := hfan_P hγ₁_nn hγ₂_nn hγ_comb
  have hinj_of_det : ∀ {P : Fin 3 → Euc 3}, ⟪cross3 (P 0) (P 1), P 2⟫ ≠ 0 →
      Function.Injective P := fun {P} hd x y hxy ↦ by
    by_contra hne
    rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) x with rfl | rfl | rfl <;>
      rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) y with rfl | rfl | rfl <;>
      try exact (hne rfl).elim
    all_goals { apply hd; rw [hexp_in]; dsimp [cross3]; rw [hxy]; ring }
  have hinj₁ := hinj_of_det hdet₁
  have hinj₂ := hinj_of_det hdet₂
  have hγ_match :
      (∀ m₁ m₂ : Fin 3, P₁ m₁ = P₂ m₂ → γ₁ m₁ = γ₂ m₂) ∧
      (∑ m, γ₁ m) = (∑ m, γ₂ m) := by
    have hterm₁ : ∀ m₁ : Fin 3,
        γ₁ m₁ • P₁ m₁ =
          ∑ m₂ : Fin 3, (if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0) • P₂ m₂ := fun m₁ ↦ by
      rcases (hγ₁_nn m₁).eq_or_lt with h0 | hpos
      · simp [← h0]
      · obtain ⟨m₂, hm₂⟩ := hmap₁ m₁ hpos
        rw [Finset.sum_eq_single m₂]
        · simp [hm₂]
        · intro m₂' _ hne
          have hne_p : P₁ m₁ ≠ P₂ m₂' := fun h ↦ hne (hinj₂ (hm₂.trans h)).symm
          simp [hne_p]
        · intro h; exact (h (Finset.mem_univ m₂)).elim
    have hlhs_2 :
        (∑ m₁, γ₁ m₁ • P₁ m₁) =
          ∑ m₂, (∑ m₁, if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0) • P₂ m₂ := by
      simp_rw [hterm₁]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m₂ _ ↦ (Finset.sum_smul).symm
    have hcoeff : ∀ m₂ : Fin 3,
        (∑ m₁, if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0) = γ₂ m₂ := fun m₂ ↦ by
      set n_m := cross3 (P₂ (nextFin3 m₂)) (P₂ (prevFin3 m₂))
      have hn_ne : ⟪n_m, P₂ m₂⟫ ≠ 0 := by
        have hid := cross3_cramer_and_wallJump (P₂ 0) (P₂ 1) (P₂ 2) 0
        rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) m₂ with rfl | rfl | rfl
        · dsimp [n_m, nextFin3, prevFin3]; rw [hid.2.2.2.1]; exact hdet₂
        · dsimp [n_m, nextFin3, prevFin3]; rw [hid.2.2.2.2.1]; exact hdet₂
        · exact hdet₂
      have hn_zero : ∀ r : Fin 3, r ≠ m₂ → ⟪n_m, P₂ r⟫ = 0 := fun r hr ↦ by
        have hid := cross3_cramer_and_wallJump (P₂ (nextFin3 m₂)) (P₂ (prevFin3 m₂)) 0 0
        rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) m₂ with rfl | rfl | rfl <;>
          rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) r with rfl | rfl | rfl <;>
          try exact (hr rfl).elim
        all_goals { dsimp [nextFin3, prevFin3, n_m] at hid ⊢; first | exact hid.1 | exact hid.2.1 }
      have hl :
          ⟪n_m, ∑ r, (∑ m₁, if P₁ m₁ = P₂ r then γ₁ m₁ else 0) • P₂ r⟫ =
          (∑ m₁, if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0) * ⟪n_m, P₂ m₂⟫ := by
        rw [inner_sum]; simp_rw [inner_smul_right]
        exact Finset.sum_eq_single m₂ (fun r _ hr ↦ by rw [hn_zero r hr, mul_zero])
          (fun h ↦ (h (Finset.mem_univ m₂)).elim)
      have hr_eq : ⟪n_m, ∑ r, γ₂ r • P₂ r⟫ = γ₂ m₂ * ⟪n_m, P₂ m₂⟫ := by
        rw [inner_sum]; simp_rw [inner_smul_right]
        exact Finset.sum_eq_single m₂ (fun r _ hr ↦ by rw [hn_zero r hr, mul_zero])
          (fun h ↦ (h (Finset.mem_univ m₂)).elim)
      exact mul_right_cancel₀ hn_ne
        (hl.symm.trans ((congrArg (fun z ↦ ⟪n_m, z⟫) (hlhs_2.symm.trans hγ_comb)).trans hr_eq))
    refine ⟨fun m₁ m₂ hm ↦ ?_, ?_⟩
    · rw [← hcoeff m₂, Finset.sum_eq_single m₁]
      · simp [hm]
      · intro m₁' _ hne
        have hne_p : P₁ m₁' ≠ P₂ m₂ := fun h ↦ hne (hinj₁ (h.trans hm.symm))
        simp [hne_p]
      · intro h; exact (h (Finset.mem_univ m₁)).elim
    · calc ∑ m₁, γ₁ m₁
          = ∑ m₁, ∑ m₂, if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0 := by
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rcases (hγ₁_nn m₁).eq_or_lt with h0 | hpos
            · simp [← h0]
            · obtain ⟨m₂, hm₂⟩ := hmap₁ m₁ hpos
              rw [Finset.sum_eq_single m₂]
              · simp [hm₂]
              · intro m₂' _ hne
                have hne_p : P₁ m₁ ≠ P₂ m₂' := fun h ↦ hne (hinj₂ (hm₂.trans h)).symm
                simp [hne_p]
              · intro h; exact (h (Finset.mem_univ m₂)).elim
        _ = ∑ m₂, ∑ m₁, if P₁ m₁ = P₂ m₂ then γ₁ m₁ else 0 := Finset.sum_comm
        _ = ∑ m₂, γ₂ m₂ := Finset.sum_congr rfl fun m₂ _ ↦ hcoeff m₂
  have hcorner : ∀ c₁ : Fin 3,
      ch₁ = Sum.inl c₁ → 0 < γ₁ c₁ → ∑ m, γ₁ m < 2 * γ₁ c₁ →
      ∃ j : Fin 3, sphSubChild P₂ ch₂ j = P₁ c₁ := by
    intro c₁ _ hg_pos hstrict
    obtain ⟨c₂, hc₂⟩ := hmap₁ c₁ hg_pos
    have hch₂_eq : ch₂ = Sum.inl c₂ := by
      by_contra hne
      have hle := hle_half_2 c₂ hne
      have hgc := hγ_match.1 c₁ c₂ hc₂.symm
      linarith [hγ_match.2]
    subst hch₂_eq
    refine ⟨c₂, ?_⟩
    rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c₂ with rfl | rfl | rfl <;>
      exact hc₂
  have hmid_case : ∀ (u₁ v₁ s₁ : Fin 3),
      u₁ ≠ v₁ → s₁ ≠ u₁ → s₁ ≠ v₁ →
      0 < γ₁ u₁ → 0 < γ₁ v₁ → 2 * γ₁ s₁ < ∑ m, γ₁ m →
      ∃ j : Fin 3, sphSubChild P₂ ch₂ j = SphericalTriMesh.unitMidpoint (P₁ u₁) (P₁ v₁) := by
    intro u₁ v₁ s₁ huv₁ _ _ hgu hgv hstrict
    obtain ⟨u₂, hu₂⟩ := hmap₁ u₁ hgu
    obtain ⟨v₂, hv₂⟩ := hmap₁ v₁ hgv
    have huv₂ : u₂ ≠ v₂ := fun h ↦ huv₁ (hinj₁ (hu₂.symm.trans (h ▸ hv₂)))
    obtain ⟨s₂, hs₂_u, hs₂_v, hcov_s₂⟩ : ∃ s₂ : Fin 3, s₂ ≠ u₂ ∧ s₂ ≠ v₂ ∧
        ∀ r : Fin 3, r = u₂ ∨ r = v₂ ∨ r = s₂ :=
      (by decide : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧
        ∀ r : Fin 3, r = a ∨ r = b ∨ r = c) u₂ v₂ huv₂
    have hch₂_ne : ch₂ ≠ Sum.inl s₂ := by
      intro hch₂
      have hge2 := hge_half_2 s₂ hch₂
      have hpos_sum2 : 0 < ∑ m, γ₂ m := by
        rw [← hγ_match.2]
        exact Finset.sum_pos' (fun m _ ↦ hγ₁_nn m) ⟨u₁, Finset.mem_univ u₁, hgu⟩
      have hgs₂_pos : 0 < γ₂ s₂ := by linarith
      obtain ⟨m₁, hm₁⟩ := hmap₂ s₂ hgs₂_pos
      have hm₁_ne_u : m₁ ≠ u₁ := fun h ↦ hs₂_u (hinj₂ ((h ▸ hm₁).symm.trans hu₂.symm))
      have hm₁_ne_v : m₁ ≠ v₁ := fun h ↦ hs₂_v (hinj₂ ((h ▸ hm₁).symm.trans hv₂.symm))
      have hm₁_eq : m₁ = s₁ := by
        rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) u₁ with rfl | rfl | rfl <;>
          rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) v₁ with rfl | rfl | rfl <;>
          rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) s₁ with rfl | rfl | rfl <;>
          rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) m₁ with rfl | rfl | rfl <;>
          first | rfl | contradiction
      rw [hm₁_eq] at hm₁
      have hgs_eq := hγ_match.1 s₁ s₂ hm₁
      linarith [hγ_match.2]
    have hmid_eq : SphericalTriMesh.unitMidpoint (P₂ u₂) (P₂ v₂) =
        SphericalTriMesh.unitMidpoint (P₁ u₁) (P₁ v₁) := by rw [hu₂, hv₂]
    have hmid_symm2 : ∀ a b : Euc 3,
        SphericalTriMesh.unitMidpoint a b = SphericalTriMesh.unitMidpoint b a := fun a b ↦ by
      dsimp [SphericalTriMesh.unitMidpoint]; rw [add_comm]
    rcases ch₂ with c₂ | ⟨⟩
    · have hc₂_uv : c₂ = u₂ ∨ c₂ = v₂ := by
        rcases hcov_s₂ c₂ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hch₂_ne (h ▸ rfl)).elim
      rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) u₂ with rfl | rfl | rfl <;>
        rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) v₂ with rfl | rfl | rfl <;>
        (try contradiction) <;>
        rcases hc₂_uv with rfl | rfl
      all_goals {
        first
        | exact ⟨0, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
        | exact ⟨1, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
        | exact ⟨2, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
      }
    · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) u₂ with rfl | rfl | rfl <;>
        rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) v₂ with rfl | rfl | rfl <;>
        try exact (huv₂ rfl).elim
      all_goals {
        first
        | exact ⟨0, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
        | exact ⟨1, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
        | exact ⟨2, by
            dsimp [sphSubChild]; first | exact hmid_eq | (rw [hmid_symm2]; exact hmid_eq)⟩
      }
  have hb10 := hb1_pos 0; have hb11 := hb1_pos 1; have hb12 := hb1_pos 2
  have hnn00 := mul_nonneg (hα 0) hb10.le; have hnn01 := mul_nonneg (hα 0) hb11.le
  have hnn02 := mul_nonneg (hα 0) hb12.le; have hnn10 := mul_nonneg (hα 1) hb10.le
  have hnn11 := mul_nonneg (hα 1) hb11.le; have hnn12 := mul_nonneg (hα 1) hb12.le
  have hnn20 := mul_nonneg (hα 2) hb10.le; have hnn21 := mul_nonneg (hα 2) hb11.le
  have hnn22 := mul_nonneg (hα 2) hb12.le
  subst hγ₁_def
  rcases ch₁ with c₁ | ⟨⟩
  · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) c₁ with rfl | rfl | rfl <;>
      rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) i with rfl | rfl | rfl
    · exact hcorner 0 rfl (by dsimp [mkG]; linarith [hi_pos, hnn12, hnn21])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hi_pos])
    · exact hmid_case 0 1 2 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [hα 0, mul_pos hi_pos hb12, hnn21])
        (by dsimp [mkG]; exact mul_pos hi_pos hb12)
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 0, mul_pos hi_pos hb12])
    · exact hmid_case 0 2 1 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [hα 0, hnn12, mul_pos hi_pos hb11])
        (by dsimp [mkG]; exact mul_pos hi_pos hb11)
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 0, mul_pos hi_pos hb11])
    · exact hmid_case 0 1 2 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; exact mul_pos hi_pos hb12)
        (by dsimp [mkG]; linarith [hα 1, mul_pos hi_pos hb12, hnn20])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 1, mul_pos hi_pos hb12])
    · exact hcorner 1 rfl (by dsimp [mkG]; linarith [hi_pos, hnn02, hnn20])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hi_pos])
    · exact hmid_case 1 2 0 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [hα 1, hnn02, mul_pos hi_pos hb10])
        (by dsimp [mkG]; exact mul_pos hi_pos hb10)
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 1, mul_pos hi_pos hb10])
    · exact hmid_case 0 2 1 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; exact mul_pos hi_pos hb11)
        (by dsimp [mkG]; linarith [hα 2, mul_pos hi_pos hb11, hnn10])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 2, mul_pos hi_pos hb11])
    · exact hmid_case 1 2 0 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; exact mul_pos hi_pos hb10)
        (by dsimp [mkG]; linarith [hα 2, hnn01, mul_pos hi_pos hb10])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hα 2, mul_pos hi_pos hb10])
    · exact hcorner 2 rfl (by dsimp [mkG]; linarith [hi_pos, hnn01, hnn10])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [hi_pos])
  · rcases (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) i with rfl | rfl | rfl
    · exact hmid_case 0 1 2 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [mul_pos hi_pos hb12, hnn11])
        (by dsimp [mkG]; linarith [mul_pos hi_pos hb12, hnn20])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [mul_pos hi_pos hb12])
    · exact hmid_case 0 2 1 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [hnn02, mul_pos hi_pos hb11])
        (by dsimp [mkG]; linarith [mul_pos hi_pos hb11, hnn20])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [mul_pos hi_pos hb11])
    · exact hmid_case 1 2 0 (by decide) (by decide) (by decide)
        (by dsimp [mkG]; linarith [hnn02, mul_pos hi_pos hb10])
        (by dsimp [mkG]; linarith [hnn11, mul_pos hi_pos hb10])
        (by rw [Fin.sum_univ_three]; dsimp [mkG]; linarith [mul_pos hi_pos hb10])

-- tier: T2
private theorem octPosTri_inductive_props (k : ℕ) :
    (∀ ab : Fin (2 ^ k) × Fin (2 ^ k),
      ⟪cross3 (octPosTriVert k ab 0) (octPosTriVert k ab 1),
        octPosTriVert k ab 2⟫ ≠ 0) ∧
    (∀ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (i j r : Fin 3),
      i ≠ r → j ≠ r → i ≠ j →
      let pi := octPosTriVert k ab i
      let pj := octPosTriVert k ab j
      let pr := octPosTriVert k ab r
      0 ≤ ⟪pi, pj⟫ ∧ ⟪pi, pj⟫ < 1 ∧ ⟪pj, pr⟫ * ⟪pr, pi⟫ ≤ ⟪pi, pj⟫ ∧
      0 < ⟪pi - pr, pj - pr⟫ ∧
      octSMin k ≤ ‖pi - pj‖ / 2 ∧ ‖pi - pj‖ / 2 ≤ octSMax k) ∧
    (∀ x : Euc 3, (∀ r : Fin 3, 0 ≤ x r) →
      ∃ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (α : Fin 3 → ℝ),
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • octPosTriVert k ab i) ∧
    (∀ {ab₁ ab₂ : Fin (2 ^ k) × Fin (2 ^ k)} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • octPosTriVert k ab₁ i) =
        (∑ j : Fin 3, β j • octPosTriVert k ab₂ j) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, octPosTriVert k ab₂ j = octPosTriVert k ab₁ i) := by
  have hexp_in : ∀ u v : Euc 3,
      ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := fun u v ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hunit_pos : ∀ (m : ℕ) (ab : Fin (2 ^ m) × Fin (2 ^ m)) (i : Fin 3),
      ‖octPosTriVert m ab i‖ = 1 ∧ ∀ r : Fin 3, 0 ≤ (octPosTriVert m ab i) r := by
    intro m ab i
    have ha := ab.1.2; have hb := ab.2.2
    have hsum : (octUnsignedGrid (2 ^ m) ab i).1 + (octUnsignedGrid (2 ^ m) ab i).2.1 ≤ 2 ^ m := by
      dsimp [octUnsignedGrid, octUnsigned]
      split_ifs <;> (fin_cases i <;> dsimp <;> omega)
    obtain ⟨hn, hnn, _, _, _⟩ := octGridPos_norm_and_zeros m _ _ hsum
    exact ⟨hn, hnn⟩
  induction k with
  | zero =>
    have hab_eq : ∀ ab : Fin (2 ^ 0) × Fin (2 ^ 0), ab = (0, 0) := fun ⟨a, b⟩ ↦
      Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hvert0 : octPosTriVert 0 (0, 0) 0 = WithLp.toLp 2 ![1, 0, 0] ∧
        octPosTriVert 0 (0, 0) 1 = WithLp.toLp 2 ![0, 1, 0] ∧
        octPosTriVert 0 (0, 0) 2 = WithLp.toLp 2 ![0, 0, 1] := ⟨rfl, rfl, rfl⟩
    refine ⟨fun ab ↦ ?_, fun ab i j r hir hjr hij ↦ ?_, fun x hx ↦ ?_,
      fun {ab₁ ab₂ _ _} _ _ _ i _ ↦ ?_⟩
    · rw [hab_eq ab, hvert0.1, hvert0.2.1, hvert0.2.2, hexp_in]
      simp [cross3]
    · rw [hab_eq ab]
      have hin0 : ∀ a b : Fin 3, a ≠ b →
          ⟪octPosTriVert 0 (0, 0) a, octPosTriVert 0 (0, 0) b⟫ = 0 := by
        intro a b hab_ne
        fin_cases a <;> fin_cases b <;> try exact (hab_ne rfl).elim
        all_goals simp [hvert0.1, hvert0.2.1, hvert0.2.2, hexp_in]
      have hnorm0 : ∀ a : Fin 3, ‖octPosTriVert 0 (0, 0) a‖ = 1 :=
        fun a ↦ (hunit_pos 0 (0, 0) a).1
      have hdist0 : ‖octPosTriVert 0 (0, 0) i - octPosTriVert 0 (0, 0) j‖ / 2 =
          1 / Real.sqrt 2 := by
        have hsq : (‖octPosTriVert 0 (0, 0) i - octPosTriVert 0 (0, 0) j‖ / 2) ^ 2 =
            (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, div_pow, norm_sub_sq_real, hnorm0 i, hnorm0 j, hin0 i j hij,
            Real.sq_sqrt zero_le_two]
          norm_num
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      have hac : 0 < ⟪octPosTriVert 0 (0, 0) i - octPosTriVert 0 (0, 0) r,
          octPosTriVert 0 (0, 0) j - octPosTriVert 0 (0, 0) r⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hin0 i j hij, hin0 i r hir,
          hin0 r j hjr.symm, real_inner_self_eq_norm_sq, hnorm0 r]
        norm_num
      dsimp only
      rw [hin0 i j hij, hin0 j r hjr, hin0 r i hir.symm, hdist0]
      exact ⟨le_rfl, zero_lt_one, by norm_num, hac, le_rfl, le_rfl⟩
    · refine ⟨(0, 0), ![x 0, x 1, x 2], fun i ↦ by fin_cases i <;> exact hx _, ?_⟩
      rw [Fin.sum_univ_three, hvert0.1, hvert0.2.1, hvert0.2.2]
      ext r; fin_cases r <;> simp
    · rw [hab_eq ab₁, hab_eq ab₂]
      exact ⟨i, rfl⟩
  | succ k ih =>
    obtain ⟨hdet_k, hac_k, hcov_k, hfan_k⟩ := ih
    obtain ⟨hchild_of, hex_child⟩ := octPosTri_child_bijection k
    have hsum_pos_k : ∀ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (i j : Fin 3),
        0 < ‖octPosTriVert k ab i + octPosTriVert k ab j‖ := by
      intro ab i j
      obtain ⟨hni, hnni⟩ := hunit_pos k ab i
      obtain ⟨hnj, hnnj⟩ := hunit_pos k ab j
      have hin : 0 ≤ ⟪octPosTriVert k ab i, octPosTriVert k ab j⟫ := by
        rw [hexp_in]
        exact add_nonneg (add_nonneg (mul_nonneg (hnni 0) (hnnj 0)) (mul_nonneg (hnni 1) (hnnj 1)))
          (mul_nonneg (hnni 2) (hnnj 2))
      have hsq : ‖octPosTriVert k ab i + octPosTriVert k ab j‖ ^ 2 =
          2 + 2 * ⟪octPosTriVert k ab i, octPosTriVert k ab j⟫ := by
        rw [norm_add_sq_real, hni, hnj]; ring
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    -- 1. `det_ne_zero` at `k + 1`:
    have hdet_succ : ∀ ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)),
        ⟪cross3 (octPosTriVert (k + 1) ab' 0) (octPosTriVert (k + 1) ab' 1),
          octPosTriVert (k + 1) ab' 2⟫ ≠ 0 := by
      intro ab'
      obtain ⟨ab, ch, hch⟩ := hchild_of ab'
      rw [hch 0, hch 1, hch 2]
      set p0 := octPosTriVert k ab 0
      set p1 := octPosTriVert k ab 1
      set p2 := octPosTriVert k ab 2
      have hd_ne := hdet_k ab
      set c01 := (‖p0 + p1‖)⁻¹; set c02 := (‖p0 + p2‖)⁻¹; set c12 := (‖p1 + p2‖)⁻¹
      have hc01 : c01 ≠ 0 := inv_ne_zero (hsum_pos_k ab 0 1).ne'
      have hc02 : c02 ≠ 0 := inv_ne_zero (hsum_pos_k ab 0 2).ne'
      have hc12 : c12 ≠ 0 := inv_ne_zero (hsum_pos_k ab 1 2).ne'
      rcases ch with c | ⟨⟩
      · fin_cases c
        · dsimp [sphSubChild, SphericalTriMesh.unitMidpoint]
          have hid : ⟪cross3 p0 (c01 • (p0 + p1)), c02 • (p0 + p2)⟫ =
              c01 * c02 * ⟪cross3 p0 p1, p2⟫ := by
            rw [hexp_in, hexp_in]; simp [cross3, c01, c02]; ring
          rw [hid]; exact mul_ne_zero (mul_ne_zero hc01 hc02) hd_ne
        · dsimp [sphSubChild, SphericalTriMesh.unitMidpoint]
          have hid : ⟪cross3 (c01 • (p0 + p1)) p1, c12 • (p1 + p2)⟫ =
              c01 * c12 * ⟪cross3 p0 p1, p2⟫ := by
            rw [hexp_in, hexp_in]; simp [cross3, c01, c12]; ring
          rw [hid]; exact mul_ne_zero (mul_ne_zero hc01 hc12) hd_ne
        · dsimp [sphSubChild, SphericalTriMesh.unitMidpoint]
          have hid : ⟪cross3 (c02 • (p0 + p2)) (c12 • (p1 + p2)), p2⟫ =
              c02 * c12 * ⟪cross3 p0 p1, p2⟫ := by
            rw [hexp_in, hexp_in]; simp [cross3, c02, c12]; ring
          rw [hid]; exact mul_ne_zero (mul_ne_zero hc02 hc12) hd_ne
      · dsimp [sphSubChild, SphericalTriMesh.unitMidpoint]
        have hid : ⟪cross3 (c01 • (p0 + p1)) (c02 • (p0 + p2)), c12 • (p1 + p2)⟫ =
            -(2 * c01 * c02 * c12 * ⟪cross3 p0 p1, p2⟫) := by
          rw [hexp_in, hexp_in]; simp [cross3, c01, c02, c12]; ring
        rw [hid]
        exact neg_ne_zero.mpr (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc01) hc02) hc12) hd_ne)
    -- 2. Acuteness & half-chord step via `octSubdiv_3pts_step`:
    have hac_succ : ∀ (ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) (i j r : Fin 3),
        i ≠ r → j ≠ r → i ≠ j →
        let pi := octPosTriVert (k + 1) ab' i
        let pj := octPosTriVert (k + 1) ab' j
        let pr := octPosTriVert (k + 1) ab' r
        0 ≤ ⟪pi, pj⟫ ∧ ⟪pi, pj⟫ < 1 ∧ ⟪pj, pr⟫ * ⟪pr, pi⟫ ≤ ⟪pi, pj⟫ ∧
        0 < ⟪pi - pr, pj - pr⟫ ∧
        octSMin (k + 1) ≤ ‖pi - pj‖ / 2 ∧ ‖pi - pj‖ / 2 ≤ octSMax (k + 1) := by
      intro ab' i j r hir hjr hij
      obtain ⟨ab, ch, hch⟩ := hchild_of ab'
      have h120 := hac_k ab 1 2 0 (by decide) (by decide) (by decide)
      have h201 := hac_k ab 2 0 1 (by decide) (by decide) (by decide)
      have h012 := hac_k ab 0 1 2 (by decide) (by decide) (by decide)
      have hp_eq : octPosTriVert k ab =
          ![octPosTriVert k ab 0, octPosTriVert k ab 1, octPosTriVert k ab 2] := by
        ext s; fin_cases s <;> rfl
      have hres := octSubdiv_3pts_step k
        (octPosTriVert k ab 0) (octPosTriVert k ab 1) (octPosTriVert k ab 2)
        (hunit_pos k ab 0).1 (hunit_pos k ab 1).1 (hunit_pos k ab 2).1
        (hsum_pos_k ab 0 1) (hsum_pos_k ab 1 2) (hsum_pos_k ab 2 0)
        h120.1 h120.2.1 h120.2.2.1 h201.1 h201.2.1 h201.2.2.1 h012.1 h012.2.1 h012.2.2.1
        h120.2.2.2.2.1 h120.2.2.2.2.2 h201.2.2.2.2.1 h201.2.2.2.2.2 h012.2.2.2.2.1 h012.2.2.2.2.2
        ch i j r hir hjr hij
      dsimp only at hres ⊢
      rw [hch i, hch j, hch r, hp_eq]
      exact hres
    -- 3. `cone_cover_pos` at `k + 1`:
    have hcov_succ : ∀ x : Euc 3, (∀ r : Fin 3, 0 ≤ x r) →
        ∃ (ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))) (α' : Fin 3 → ℝ),
          (∀ i, 0 ≤ α' i) ∧ x = ∑ i : Fin 3, α' i • octPosTriVert (k + 1) ab' i := by
      intro x hx
      obtain ⟨ab, α, hα, rfl⟩ := hcov_k x hx
      set p0 := octPosTriVert k ab 0
      set p1 := octPosTriVert k ab 1
      set p2 := octPosTriVert k ab 2
      set c01 := ‖p0 + p1‖; set c02 := ‖p0 + p2‖; set c12 := ‖p1 + p2‖
      have hc01_pos : 0 < c01 := hsum_pos_k ab 0 1
      have hc02_pos : 0 < c02 := hsum_pos_k ab 0 2
      have hc12_pos : 0 < c12 := hsum_pos_k ab 1 2
      have hm01 : c01 • SphericalTriMesh.unitMidpoint p0 p1 = p0 + p1 := by
        dsimp [SphericalTriMesh.unitMidpoint, c01]
        rw [smul_smul, mul_inv_cancel₀ hc01_pos.ne', one_smul]
      have hm02 : c02 • SphericalTriMesh.unitMidpoint p0 p2 = p0 + p2 := by
        dsimp [SphericalTriMesh.unitMidpoint, c02]
        rw [smul_smul, mul_inv_cancel₀ hc02_pos.ne', one_smul]
      have hm12 : c12 • SphericalTriMesh.unitMidpoint p1 p2 = p1 + p2 := by
        dsimp [SphericalTriMesh.unitMidpoint, c12]
        rw [smul_smul, mul_inv_cancel₀ hc12_pos.ne', one_smul]
      by_cases h0 : α 1 + α 2 ≤ α 0
      · obtain ⟨ab', hab'⟩ := hex_child ab (Sum.inl 0)
        refine ⟨ab', ![α 0 - α 1 - α 2, α 1 * c01, α 2 * c02], fun i ↦ ?_, ?_⟩
        · fin_cases i <;> dsimp
          · linarith
          · exact mul_nonneg (hα 1) hc01_pos.le
          · exact mul_nonneg (hα 2) hc02_pos.le
        · rw [Fin.sum_univ_three, Fin.sum_univ_three, hab' 0, hab' 1, hab' 2]
          dsimp [sphSubChild]; rw [mul_smul, mul_smul, hm01, hm02]; dsimp [p0, p1, p2]; module
      · by_cases h1 : α 0 + α 2 ≤ α 1
        · obtain ⟨ab', hab'⟩ := hex_child ab (Sum.inl 1)
          refine ⟨ab', ![α 0 * c01, α 1 - α 0 - α 2, α 2 * c12], fun i ↦ ?_, ?_⟩
          · fin_cases i <;> dsimp
            · exact mul_nonneg (hα 0) hc01_pos.le
            · linarith
            · exact mul_nonneg (hα 2) hc12_pos.le
          · rw [Fin.sum_univ_three, Fin.sum_univ_three, hab' 0, hab' 1, hab' 2]
            dsimp [sphSubChild]; rw [mul_smul, mul_smul, hm01, hm12]; dsimp [p0, p1, p2]; module
        · by_cases h2 : α 0 + α 1 ≤ α 2
          · obtain ⟨ab', hab'⟩ := hex_child ab (Sum.inl 2)
            refine ⟨ab', ![α 0 * c02, α 1 * c12, α 2 - α 0 - α 1], fun i ↦ ?_, ?_⟩
            · fin_cases i <;> dsimp
              · exact mul_nonneg (hα 0) hc02_pos.le
              · exact mul_nonneg (hα 1) hc12_pos.le
              · linarith
            · rw [Fin.sum_univ_three, Fin.sum_univ_three, hab' 0, hab' 1, hab' 2]
              dsimp [sphSubChild]; rw [mul_smul, mul_smul, hm02, hm12]; dsimp [p0, p1, p2]; module
          · obtain ⟨ab', hab'⟩ := hex_child ab (Sum.inr ())
            refine ⟨ab',
              ![((α 0 + α 1 - α 2) / 2) * c01,
                ((α 0 + α 2 - α 1) / 2) * c02,
                ((α 1 + α 2 - α 0) / 2) * c12],
              fun i ↦ by
                fin_cases i <;> dsimp
                · exact mul_nonneg (by linarith) hc01_pos.le
                · exact mul_nonneg (by linarith) hc02_pos.le
                · exact mul_nonneg (by linarith) hc12_pos.le, ?_⟩
            rw [Fin.sum_univ_three, Fin.sum_univ_three, hab' 0, hab' 1, hab' 2]
            dsimp [sphSubChild]
            rw [mul_smul, mul_smul, mul_smul, hm01, hm02, hm12]
            dsimp [p0, p1, p2]; module
    -- 4. `fan_support_pos` at `k + 1` via `octFan_step`:
    have hfan_succ : ∀ {ab₁' ab₂' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))} {α β : Fin 3 → ℝ},
        (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
        (∑ i : Fin 3, α i • octPosTriVert (k + 1) ab₁' i) =
          (∑ j : Fin 3, β j • octPosTriVert (k + 1) ab₂' j) →
        ∀ i : Fin 3, 0 < α i →
          ∃ j : Fin 3, octPosTriVert (k + 1) ab₂' j = octPosTriVert (k + 1) ab₁' i := by
      intro ab₁' ab₂' α β hα hβ heq i hi_pos
      obtain ⟨ab₁, ch₁, hch₁⟩ := hchild_of ab₁'
      obtain ⟨ab₂, ch₂, hch₂⟩ := hchild_of ab₂'
      have hrewrite_1 : (∑ m, α m • octPosTriVert (k + 1) ab₁' m) =
          ∑ m, α m • sphSubChild (octPosTriVert k ab₁) ch₁ m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hch₁ m]
      have hrewrite_2 : (∑ m, β m • octPosTriVert (k + 1) ab₂' m) =
          ∑ m, β m • sphSubChild (octPosTriVert k ab₂) ch₂ m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hch₂ m]
      rw [hrewrite_1, hrewrite_2] at heq
      obtain ⟨j, hj⟩ := octFan_step (octPosTriVert k ab₁) (octPosTriVert k ab₂) ch₁ ch₂
        (hdet_k ab₁) (hdet_k ab₂) (hsum_pos_k ab₁) (hsum_pos_k ab₂)
        (fun hγ₁ hγ₂ hcomb ↦ ⟨hfan_k hγ₁ hγ₂ hcomb, hfan_k hγ₂ hγ₁ hcomb.symm⟩)
        hα hβ heq i hi_pos
      exact ⟨j, (hch₂ j).trans (hj.trans (hch₁ i).symm)⟩
    exact ⟨hdet_succ, hac_succ, hcov_succ, hfan_succ⟩

-- tier: T2
private theorem octGridPos_injective :
    ∀ (k i₁ j₁ i₂ j₂ : ℕ), i₁ + j₁ ≤ 2 ^ k → i₂ + j₂ ≤ 2 ^ k →
      octGridPos k i₁ j₁ = octGridPos k i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  intro k
  induction k with
  | zero =>
    intro i₁ j₁ i₂ j₂ h₁ h₂ heq
    obtain ⟨_, _, hz10, hz11, _⟩ := octGridPos_norm_and_zeros 0 i₁ j₁ h₁
    obtain ⟨_, _, hz20, hz21, _⟩ := octGridPos_norm_and_zeros 0 i₂ j₂ h₂
    have h0 : i₁ = 0 ↔ i₂ = 0 := by rw [← hz10, ← hz20, heq]
    have h1 : j₁ = 0 ↔ j₂ = 0 := by rw [← hz11, ← hz21, heq]
    omega
  | succ k ih =>
    obtain ⟨hdet_k, _, _, hfan_k⟩ := octPosTri_inductive_props k
    have hn_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hp_lt : ∀ {a b : Fin (2 ^ k)}, a.1 + b.1 < 2 ^ k →
        octPosTriVert k (a, b) 0 = octGridPos k (a.1 + 1) b.1 ∧
        octPosTriVert k (a, b) 1 = octGridPos k a.1 (b.1 + 1) ∧
        octPosTriVert k (a, b) 2 = octGridPos k a.1 b.1 := fun {a b} h ↦ by
      dsimp [octPosTriVert, octUnsignedGrid, octUnsigned]; simp [h]
    have hsum_pos : ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ + v₁ ≤ 2 ^ k → u₂ + v₂ ≤ 2 ^ k →
        0 < ‖octGridPos k u₁ v₁ + octGridPos k u₂ v₂‖ := by
      intro u₁ v₁ u₂ v₂ h1 h2
      obtain ⟨hn1, hnn1, _⟩ := octGridPos_norm_and_zeros k u₁ v₁ h1
      obtain ⟨hn2, hnn2, _⟩ := octGridPos_norm_and_zeros k u₂ v₂ h2
      have hin : 0 ≤ ⟪octGridPos k u₁ v₁, octGridPos k u₂ v₂⟫ := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        exact add_nonneg (add_nonneg (mul_nonneg (hnn2 0) (hnn1 0))
          (mul_nonneg (hnn2 1) (hnn1 1))) (mul_nonneg (hnn2 2) (hnn1 2))
      have hsq : ‖octGridPos k u₁ v₁ + octGridPos k u₂ v₂‖ ^ 2 =
          2 + 2 * ⟪octGridPos k u₁ v₁, octGridPos k u₂ v₂⟫ := by
        rw [norm_add_sq_real, hn1, hn2]; ring
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    -- Express every `(i, j)` with `i + j ≤ 2 ^ (k + 1)` as `c • P r₁ + c • P r₂`:
    have hex_rep : ∀ i j : ℕ, i + j ≤ 2 ^ (k + 1) →
        ∃ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (r₁ r₂ : Fin 3) (u₁ v₁ u₂ v₂ : ℕ) (c : ℝ),
          0 < c ∧ u₁ + v₁ ≤ 2 ^ k ∧ u₂ + v₂ ≤ 2 ^ k ∧ u₁ + u₂ = i ∧ v₁ + v₂ = j ∧
          octPosTriVert k ab r₁ = octGridPos k u₁ v₁ ∧
          octPosTriVert k ab r₂ = octGridPos k u₂ v₂ ∧
          octGridPos (k + 1) i j = c • octPosTriVert k ab r₁ + c • octPosTriVert k ab r₂ := by
      intro i j hij
      set a := i / 2
      set b := j / 2
      have hpar_i : i = 2 * a ∨ i = 2 * a + 1 := by omega
      have hpar_j : j = 2 * b ∨ j = 2 * b + 1 := by omega
      obtain ⟨he00, he10, he01, he11⟩ := octGridPos_succ_eval k a b
      rcases hpar_i with hi | hi <;> rcases hpar_j with hj | hj
      · have hab_le : a + b ≤ 2 ^ k := by omega
        by_cases hab_lt : a + b < 2 ^ k
        · let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, by omega⟩, ⟨b, by omega⟩)
          have hp := (hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)).2.2
          refine ⟨ab, 2, 2, a, b, a, b, 1 / 2, by norm_num, hab_le, hab_le,
            by omega, by omega, hp, hp, ?_⟩
          rw [hi, hj, he00, hp]; module
        · by_cases hb0 : b = 0
          · have ha_eq : a = 2 ^ k := by omega
            let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨2 ^ k - 1, by omega⟩, ⟨0, by omega⟩)
            have hp : octPosTriVert k ab 0 = octGridPos k a b := by
              have h := (hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)).1
              dsimp [ab] at h
              rwa [show 2 ^ k - 1 + 1 = a by omega, show (0 : ℕ) = b by omega] at h
            refine ⟨ab, 0, 0, a, b, a, b, 1 / 2, by norm_num, hab_le, hab_le,
              by omega, by omega, hp, hp, ?_⟩
            rw [hi, hj, he00, ← hp]; module
          · let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, by omega⟩, ⟨b - 1, by omega⟩)
            have hp : octPosTriVert k ab 1 = octGridPos k a b := by
              have h := (hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)).2.1
              dsimp [ab] at h
              rwa [show b - 1 + 1 = b by omega] at h
            refine ⟨ab, 1, 1, a, b, a, b, 1 / 2, by norm_num, hab_le, hab_le,
              by omega, by omega, hp, hp, ?_⟩
            rw [hi, hj, he00, ← hp]; module
      · have hab_lt : a + b < 2 ^ k := by omega
        let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, by omega⟩, ⟨b, by omega⟩)
        obtain ⟨_, hp1, hp2⟩ := hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)
        dsimp [ab] at hp1 hp2
        have hc : 0 < ‖octGridPos k a (b + 1) + octGridPos k a b‖⁻¹ :=
          inv_pos.mpr (hsum_pos a (b + 1) a b (by omega) (by omega))
        refine ⟨ab, 1, 2, a, b + 1, a, b, _, hc, by omega, by omega,
          by omega, by omega, hp1, hp2, ?_⟩
        rw [hi, hj, he01, hp1, hp2]; dsimp [SphericalTriMesh.unitMidpoint]; rw [smul_add]
      · have hab_lt : a + b < 2 ^ k := by omega
        let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, by omega⟩, ⟨b, by omega⟩)
        obtain ⟨hp0, _, hp2⟩ := hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)
        dsimp [ab] at hp0 hp2
        have hc : 0 < ‖octGridPos k (a + 1) b + octGridPos k a b‖⁻¹ :=
          inv_pos.mpr (hsum_pos (a + 1) b a b (by omega) (by omega))
        refine ⟨ab, 0, 2, a + 1, b, a, b, _, hc, by omega, by omega,
          by omega, by omega, hp0, hp2, ?_⟩
        rw [hi, hj, he10, hp0, hp2]; dsimp [SphericalTriMesh.unitMidpoint]; rw [smul_add]
      · have hab_lt : a + b < 2 ^ k := by omega
        let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, by omega⟩, ⟨b, by omega⟩)
        obtain ⟨hp0, hp1, _⟩ := hp_lt (a := ab.1) (b := ab.2) (by dsimp [ab]; omega)
        dsimp [ab] at hp0 hp1
        have hc : 0 < ‖octGridPos k (a + 1) b + octGridPos k a (b + 1)‖⁻¹ :=
          inv_pos.mpr (hsum_pos (a + 1) b a (b + 1) (by omega) (by omega))
        refine ⟨ab, 0, 1, a + 1, b, a, b + 1, _, hc, by omega, by omega,
          by omega, by omega, hp0, hp1, ?_⟩
        rw [hi, hj, he11, hp0, hp1]; dsimp [SphericalTriMesh.unitMidpoint]; rw [smul_add]
    -- Cramer positive-support matching between two parent triangles:
    have hmatch_pos : ∀ {ab ab' : Fin (2 ^ k) × Fin (2 ^ k)} {α β : Fin 3 → ℝ},
        (∀ r, 0 ≤ α r) → (∀ s, 0 ≤ β s) →
        (∑ r : Fin 3, α r • octPosTriVert k ab r) =
          (∑ s : Fin 3, β s • octPosTriVert k ab' s) →
        ∀ r : Fin 3, 0 < α r →
          ∃ s : Fin 3, 0 < β s ∧ octPosTriVert k ab' s = octPosTriVert k ab r := by
      intro ab ab' α β hα hβ heq r hr_pos
      set P := octPosTriVert k ab
      set Q := octPosTriVert k ab'
      have hQ_inj : Function.Injective Q := by
        intro s₁ s₂ hs
        by_contra hne
        have hd : ⟪cross3 (Q 0) (Q 1), Q 2⟫ ≠ 0 := hdet_k ab'
        have hc := cross3_cramer_and_wallJump (Q 0) (Q 1) (Q 2) 0
        have hself : ∀ v : Euc 3, cross3 v v = 0 := fun v ↦ by
          ext m; fin_cases m <;> simp [cross3] <;> ring
        fin_cases s₁ <;> fin_cases s₂ <;> dsimp at hne hs <;> try exact (hne rfl).elim
        · rw [hs, hself, inner_zero_left] at hd; exact hd rfl
        · rw [← hs, hc.1] at hd; exact hd rfl
        · rw [hs, hself, inner_zero_left] at hd; exact hd rfl
        · rw [← hs, hc.2.1] at hd; exact hd rfl
        · rw [hs, hc.1] at hd; exact hd rfl
        · rw [hs, hc.2.1] at hd; exact hd rfl
      have hterm : ∀ m : Fin 3, α m • P m =
          ∑ s : Fin 3, (if P m = Q s then α m else 0) • Q s := fun m ↦ by
        rcases (hα m).eq_or_lt with h0 | hm_pos
        · simp [← h0]
        · obtain ⟨s, hs⟩ := hfan_k hα hβ heq m hm_pos
          change Q s = P m at hs
          rw [Finset.sum_eq_single s]
          · simp only [hs.symm, ↓reduceIte]
          · intro s' _ hs'
            have hne_p : P m ≠ Q s' := fun h ↦ hs' (hQ_inj (h.symm.trans hs.symm))
            simp only [hne_p, ↓reduceIte, zero_smul]
          · intro h; exact (h (Finset.mem_univ s)).elim
      have hlhs : (∑ s : Fin 3, β s • Q s) =
          ∑ s : Fin 3, (∑ m : Fin 3, if P m = Q s then α m else 0) • Q s := by
        rw [← heq]; simp_rw [hterm]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_smul.symm
      obtain ⟨s, hs_eq⟩ := hfan_k hα hβ heq r hr_pos
      -- Extract `β s = ∑ m, if P m = Q s then α m else 0` via cross-product dual vector `n_s`:
      set n_s := cross3 (Q (nextFin3 s)) (Q (prevFin3 s))
      have hd_ne := hdet_k ab'
      have hn_next : ⟪n_s, Q (nextFin3 s)⟫ = 0 :=
        (cross3_cramer_and_wallJump (Q (nextFin3 s)) (Q (prevFin3 s)) 0 0).1
      have hn_prev : ⟪n_s, Q (prevFin3 s)⟫ = 0 :=
        (cross3_cramer_and_wallJump (Q (nextFin3 s)) (Q (prevFin3 s)) 0 0).2.1
      have hn_self : ⟪n_s, Q s⟫ = ⟪cross3 (Q 0) (Q 1), Q 2⟫ := by
        have hc := cross3_cramer_and_wallJump (Q 0) (Q 1) (Q 2) 0
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl
        · exact hc.2.2.2.1
        · exact hc.2.2.2.2.1
        · rfl
      have hproj : ∀ γ : Fin 3 → ℝ, ⟪n_s, ∑ j : Fin 3, γ j • Q j⟫ = γ s * ⟪n_s, Q s⟫ := fun γ ↦ by
        rw [Fin.sum_univ_three, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl <;>
          (dsimp [nextFin3, prevFin3] at hn_next hn_prev; rw [hn_next, hn_prev]; ring)
      have hβs_eq : β s = ∑ m : Fin 3, if P m = Q s then α m else 0 := by
        have h1 := congrArg (fun z ↦ ⟪n_s, z⟫) hlhs
        rw [hproj β, hproj _, hn_self] at h1
        exact mul_right_cancel₀ hd_ne h1
      have hβs_pos : 0 < β s := by
        rw [hβs_eq]
        have hs_pq : P r = Q s := hs_eq.symm
        have hpos_r : 0 < (if P r = Q s then α r else 0) := by
          simp only [hs_pq, ↓reduceIte]; exact hr_pos
        refine lt_of_lt_of_le hpos_r ?_
        exact Finset.single_le_sum (f := fun m : Fin 3 ↦ if P m = Q s then α m else 0)
          (fun m _ ↦ by split_ifs <;> linarith [hα m]) (Finset.mem_univ r)
      exact ⟨s, hβs_pos, hs_eq⟩
    intro i₁ j₁ i₂ j₂ h₁ h₂ heq
    obtain ⟨ab, r₁, r₂, u₁, v₁, u₂, v₂, c, hc, hu₁, hu₂, hiu, hjv, hPr1, hPr2, hrep1⟩ :=
      hex_rep i₁ j₁ h₁
    obtain ⟨ab', s₁, s₂, u₁', v₁', u₂', v₂', c', hc', hu₁', hu₂', hiu', hjv', hQs1, hQs2, hrep2⟩ :=
      hex_rep i₂ j₂ h₂
    let α : Fin 3 → ℝ := fun r ↦ (if r = r₁ then c else 0) + (if r = r₂ then c else 0)
    let β : Fin 3 → ℝ := fun s ↦ (if s = s₁ then c' else 0) + (if s = s₂ then c' else 0)
    have hα_nn : ∀ r, 0 ≤ α r := fun r ↦ by dsimp [α]; split_ifs <;> linarith
    have hβ_nn : ∀ s, 0 ≤ β s := fun s ↦ by dsimp [β]; split_ifs <;> linarith
    have hα_sum : (∑ r : Fin 3, α r • octPosTriVert k ab r) = octGridPos (k + 1) i₁ j₁ := by
      dsimp [α]; simp_rw [add_smul]; rw [Finset.sum_add_distrib, hrep1]
      congr 1
      · rw [Finset.sum_eq_single r₁
          (fun b _ hb ↦ by simp only [hb, ↓reduceIte, zero_smul])
          (fun h ↦ (h (Finset.mem_univ r₁)).elim)]
        simp only [↓reduceIte]
      · rw [Finset.sum_eq_single r₂
          (fun b _ hb ↦ by simp only [hb, ↓reduceIte, zero_smul])
          (fun h ↦ (h (Finset.mem_univ r₂)).elim)]
        simp only [↓reduceIte]
    have hβ_sum : (∑ s : Fin 3, β s • octPosTriVert k ab' s) = octGridPos (k + 1) i₂ j₂ := by
      dsimp [β]; simp_rw [add_smul]; rw [Finset.sum_add_distrib, hrep2]
      congr 1
      · rw [Finset.sum_eq_single s₁
          (fun b _ hb ↦ by simp only [hb, ↓reduceIte, zero_smul])
          (fun h ↦ (h (Finset.mem_univ s₁)).elim)]
        simp only [↓reduceIte]
      · rw [Finset.sum_eq_single s₂
          (fun b _ hb ↦ by simp only [hb, ↓reduceIte, zero_smul])
          (fun h ↦ (h (Finset.mem_univ s₂)).elim)]
        simp only [↓reduceIte]
    have hcomb : (∑ r : Fin 3, α r • octPosTriVert k ab r) =
        ∑ s : Fin 3, β s • octPosTriVert k ab' s := by
      rw [hα_sum, hβ_sum, heq]
    have hα_r1 : 0 < α r₁ := by dsimp [α]; simp only [↓reduceIte]; split_ifs <;> linarith
    have hα_r2 : 0 < α r₂ := by dsimp [α]; simp only [↓reduceIte]; split_ifs <;> linarith
    have hβ_s1 : 0 < β s₁ := by dsimp [β]; simp only [↓reduceIte]; split_ifs <;> linarith
    have hβ_s2 : 0 < β s₂ := by dsimp [β]; simp only [↓reduceIte]; split_ifs <;> linarith
    have hα_supp : ∀ r, 0 < α r → r = r₁ ∨ r = r₂ := fun r hr ↦ by
      by_contra hno; rw [not_or] at hno; dsimp [α] at hr; simp [hno.1, hno.2] at hr
    have hβ_supp : ∀ s, 0 < β s → s = s₁ ∨ s = s₂ := fun s hs ↦ by
      by_contra hno; rw [not_or] at hno; dsimp [β] at hs; simp [hno.1, hno.2] at hs
    obtain ⟨ja, hja_pos, hja_eq⟩ := hmatch_pos hα_nn hβ_nn hcomb r₁ hα_r1
    obtain ⟨jb, hjb_pos, hjb_eq⟩ := hmatch_pos hα_nn hβ_nn hcomb r₂ hα_r2
    obtain ⟨ia, hia_pos, hia_eq⟩ := hmatch_pos hβ_nn hα_nn hcomb.symm s₁ hβ_s1
    obtain ⟨ib, hib_pos, hib_eq⟩ := hmatch_pos hβ_nn hα_nn hcomb.symm s₂ hβ_s2
    -- Set equality `{octGridPos k u₁ v₁, octGridPos k u₂ v₂} = {octGridPos k u₁' v₁', ...}`:
    by_cases hsame : octGridPos k u₁ v₁ = octGridPos k u₂ v₂
    · have hp_same : octPosTriVert k ab r₁ = octPosTriVert k ab r₂ := by rw [hPr1, hPr2, hsame]
      have hq1_eq : octGridPos k u₁' v₁' = octGridPos k u₁ v₁ := by
        rw [← hQs1, ← hia_eq]
        rcases hα_supp ia hia_pos with rfl | rfl <;> [exact hPr1; exact hp_same.symm.trans hPr1]
      have hq2_eq : octGridPos k u₂' v₂' = octGridPos k u₂ v₂ := by
        rw [← hQs2, ← hib_eq, ← hsame]
        rcases hα_supp ib hib_pos with rfl | rfl <;> [exact hPr1; exact hp_same.symm.trans hPr1]
      obtain ⟨e1, f1⟩ := ih u₁' v₁' u₁ v₁ hu₁' hu₁ hq1_eq
      obtain ⟨e2, f2⟩ := ih u₂' v₂' u₂ v₂ hu₂' hu₂ hq2_eq
      omega
    · have hp1_in : octGridPos k u₁ v₁ = octGridPos k u₁' v₁' ∨
          octGridPos k u₁ v₁ = octGridPos k u₂' v₂' := by
        rcases hβ_supp ja hja_pos with rfl | rfl
        · exact Or.inl (hPr1.symm.trans (hja_eq.symm.trans hQs1))
        · exact Or.inr (hPr1.symm.trans (hja_eq.symm.trans hQs2))
      have hp2_in : octGridPos k u₂ v₂ = octGridPos k u₁' v₁' ∨
          octGridPos k u₂ v₂ = octGridPos k u₂' v₂' := by
        rcases hβ_supp jb hjb_pos with rfl | rfl
        · exact Or.inl (hPr2.symm.trans (hjb_eq.symm.trans hQs1))
        · exact Or.inr (hPr2.symm.trans (hjb_eq.symm.trans hQs2))
      rcases hp1_in with h11 | h12 <;> rcases hp2_in with h21 | h22
      · exact (hsame (h11.trans h21.symm)).elim
      · obtain ⟨e1, f1⟩ := ih u₁ v₁ u₁' v₁' hu₁ hu₁' h11
        obtain ⟨e2, f2⟩ := ih u₂ v₂ u₂' v₂' hu₂ hu₂' h22
        omega
      · obtain ⟨e1, f1⟩ := ih u₁ v₁ u₂' v₂' hu₁ hu₂' h12
        obtain ⟨e2, f2⟩ := ih u₂ v₂ u₁' v₁' hu₂ hu₁' h21
        omega
      · exact (hsame (h12.trans h22.symm)).elim

/-- Injectivity of the spherical vertex embedding `geodesicOctPos k` on `OctSubVert (2 ^ k)`. -/
-- tier: T2
theorem geodesicOctPos_injective (k : ℕ) :
    Function.Injective (geodesicOctPos k) := by
  intro q₁ q₂ heq
  have hsum : ∀ q : OctSubVert (2 ^ k), (octX q).natAbs + (octY q).natAbs ≤ 2 ^ k := fun q ↦ by
    have h := q.2
    change |octX q| + |octY q| + |octZ q| = ((2 ^ k : ℕ) : ℤ) at h
    have := Int.natCast_natAbs (octX q); have := Int.natCast_natAbs (octY q)
    have := abs_nonneg (octZ q); omega
  have habs_refl : ∀ (s : Bool × Bool × Bool) (p : Euc 3) (r : Fin 3),
      0 ≤ p r → |(octReflect s p) r| = p r := by
    intro s p r hpr
    have hs_abs : ∀ b : Bool, |octSgnR b| = 1 := fun b ↦ by cases b <;> simp [octSgnR]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl <;>
      (dsimp [octReflect]; rw [abs_mul, hs_abs _, one_mul, abs_of_nonneg hpr])
  obtain ⟨_, hnn1, hz10, hz11, hz12⟩ := octGridPos_norm_and_zeros k _ _ (hsum q₁)
  obtain ⟨_, hnn2, hz20, hz21, hz22⟩ := octGridPos_norm_and_zeros k _ _ (hsum q₂)
  have hgrid_eq : octGridPos k (octX q₁).natAbs (octY q₁).natAbs =
      octGridPos k (octX q₂).natAbs (octY q₂).natAbs := by
    ext r
    have h1 := habs_refl (decide (0 ≤ octX q₁), decide (0 ≤ octY q₁), decide (0 ≤ octZ q₁))
      (octGridPos k (octX q₁).natAbs (octY q₁).natAbs) r (hnn1 r)
    have h2 := habs_refl (decide (0 ≤ octX q₂), decide (0 ≤ octY q₂), decide (0 ≤ octZ q₂))
      (octGridPos k (octX q₂).natAbs (octY q₂).natAbs) r (hnn2 r)
    change |(geodesicOctPos k q₁) r| = _ at h1
    change |(geodesicOctPos k q₂) r| = _ at h2
    rw [← h1, ← h2, heq]
  obtain ⟨hx_abs, hy_abs⟩ := octGridPos_injective k _ _ _ _ (hsum q₁) (hsum q₂) hgrid_eq
  have hz_abs : (octZ q₁).natAbs = (octZ q₂).natAbs := by
    have h1 := q₁.2; have h2 := q₂.2
    change |octX q₁| + |octY q₁| + |octZ q₁| = ((2 ^ k : ℕ) : ℤ) at h1
    change |octX q₂| + |octY q₂| + |octZ q₂| = ((2 ^ k : ℕ) : ℤ) at h2
    have := Int.natCast_natAbs (octX q₁); have := Int.natCast_natAbs (octY q₁)
    have := Int.natCast_natAbs (octZ q₁); have := Int.natCast_natAbs (octX q₂)
    have := Int.natCast_natAbs (octY q₂); have := Int.natCast_natAbs (octZ q₂)
    omega
  have hcoord_eq : ∀ (a b : ℤ) (v : ℝ), 0 ≤ v → (v = 0 ↔ a.natAbs = 0) →
      a.natAbs = b.natAbs → octSgnR (decide (0 ≤ a)) * v = octSgnR (decide (0 ≤ b)) * v →
      a = b := by
    intro a b v _ hv0 habs hmul
    by_cases ha0 : a.natAbs = 0
    · have : a = 0 := Int.natAbs_eq_zero.mp ha0
      have : b = 0 := Int.natAbs_eq_zero.mp (habs ▸ ha0)
      omega
    · have hv_ne : v ≠ 0 := fun h ↦ ha0 (hv0.mp h)
      have hsgn := mul_right_cancel₀ hv_ne hmul
      by_cases ha_nn : 0 ≤ a <;> by_cases hb_nn : 0 ≤ b
      · have := Int.natAbs_of_nonneg ha_nn; have := Int.natAbs_of_nonneg hb_nn; omega
      · simp [ha_nn, hb_nn, octSgnR] at hsgn; norm_num at hsgn
      · simp [ha_nn, hb_nn, octSgnR] at hsgn; norm_num at hsgn
      · push Not at ha_nn hb_nn
        have : (-a).natAbs = a.natAbs := Int.natAbs_neg a
        have : (-b).natAbs = b.natAbs := Int.natAbs_neg b
        have := Int.natAbs_of_nonneg (by omega : 0 ≤ -a)
        have := Int.natAbs_of_nonneg (by omega : 0 ≤ -b)
        omega
  have hc0 := congrArg (fun p : Euc 3 ↦ p 0) heq
  have hc1 := congrArg (fun p : Euc 3 ↦ p 1) heq
  have hc2 := congrArg (fun p : Euc 3 ↦ p 2) heq
  dsimp only [geodesicOctPos, octReflect] at hc0 hc1 hc2
  rw [hgrid_eq] at hc0 hc1 hc2
  have hxeq : octX q₁ = octX q₂ :=
    hcoord_eq (octX q₁) (octX q₂) _ (hnn2 0) (hx_abs ▸ hz20) hx_abs hc0
  have hyeq : octY q₁ = octY q₂ :=
    hcoord_eq (octY q₁) (octY q₂) _ (hnn2 1) (hy_abs ▸ hz21) hy_abs hc1
  have hzeq : octZ q₁ = octZ q₂ := by
    refine hcoord_eq (octZ q₁) (octZ q₂) _ (hnn2 2) ?_ hz_abs hc2
    rw [hz22]
    have h2 := q₂.2
    change |octX q₂| + |octY q₂| + |octZ q₂| = ((2 ^ k : ℕ) : ℤ) at h2
    have := Int.natCast_natAbs (octX q₂); have := Int.natCast_natAbs (octY q₂)
    have := Int.natCast_natAbs (octZ q₂)
    omega
  dsimp [octX, octY, octZ, octCoord] at hxeq hyeq hzeq
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

/-- Positively oriented triangle vertex map on `OctSubVert (2 ^ k)` (`⟪p₀ × p₁, p₂⟫ > 0`). -/
def octOriTri (k : ℕ) (t : OctSubTri (2 ^ k)) : Fin 3 → OctSubVert (2 ^ k) :=
  let f := octTriAll (2 ^ k) (Nat.one_le_pow k 2 (by decide)) t
  if 0 < ⟪cross3 (geodesicOctPos k (f 0)) (geodesicOctPos k (f 1)), geodesicOctPos k (f 2)⟫ then
    f
  else
    fun i ↦ f (Equiv.swap (0 : Fin 3) 1 i)

/-- Outward affine face functional vector `faceNormalVec3 p₀ p₁ p₂` of `octOriTri k t`. -/
def geodesicOctNormal (k : ℕ) (t : OctSubTri (2 ^ k)) : Euc 3 :=
  faceNormalVec3 (geodesicOctPos k (octOriTri k t 0))
    (geodesicOctPos k (octOriTri k t 1)) (geodesicOctPos k (octOriTri k t 2))

/-- Certified inball support lower bound $c_k^{\mathrm{oct}} := \sqrt{1 - \frac{4}{3}(S_k)^2}$. -/
def octInballRadius (k : ℕ) : ℝ :=
  Real.sqrt (1 - 4 * octSMax k ^ 2 / 3)

-- tier: T2
theorem octOriTri_mesh_props (k : ℕ) :
    let n := 2 ^ k
    (∀ t : OctSubTri n,
      0 < ⟪cross3 (geodesicOctPos k (octOriTri k t 0)) (geodesicOctPos k (octOriTri k t 1)),
        geodesicOctPos k (octOriTri k t 2)⟫) ∧
    (∀ t : OctSubTri n, Function.Injective (octOriTri k t)) ∧
    (∀ {t₁ t₂ : OctSubTri n},
      (∀ i : Fin 3, ∃ j : Fin 3, octOriTri k t₂ j = octOriTri k t₁ i) → t₁ = t₂) ∧
    (∀ v : OctSubVert n, ∃ (t : OctSubTri n) (i : Fin 3), octOriTri k t i = v) ∧
    (∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
      ∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octOriTri k t' i' = octOriTri k t i ∧ octOriTri k t' j' = octOriTri k t j) ∧
    (∀ (t : OctSubTri n) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      let pi := geodesicOctPos k (octOriTri k t i)
      let pj := geodesicOctPos k (octOriTri k t j)
      let pr := geodesicOctPos k (octOriTri k t r)
      ⟪pi, pj⟫ < 1 ∧ ⟪pj, pr⟫ * ⟪pr, pi⟫ ≤ ⟪pi, pj⟫ ∧
      0 < ⟪pi - pr, pj - pr⟫ ∧
      octSMin k ≤ ‖pi - pj‖ / 2 ∧ ‖pi - pj‖ / 2 ≤ octSMax k) ∧
    (∀ x : Euc 3, ∃ (t : OctSubTri n) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t i)) ∧
    (∀ {t₁ t₂ : OctSubTri n} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t₁ i)) =
        (∑ j : Fin 3, β j • geodesicOctPos k (octOriTri k t₂ j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, octOriTri k t₂ j = octOriTri k t₁ i) ∧
    (∀ s₁ s₂ : OctSubTri n × Fin 3,
      octOriTri k s₁.1 (nextFin3 s₁.2) = octOriTri k s₂.1 (nextFin3 s₂.2) →
      octOriTri k s₁.1 (prevFin3 s₁.2) = octOriTri k s₂.1 (prevFin3 s₂.2) →
      s₁ = s₂) := by
  dsimp only
  set n := 2 ^ k
  have hn : 1 ≤ n := Nat.one_le_pow k 2 (by decide)
  obtain ⟨_, _, htri_inj, htri_set_inj, hvert_surj, hedge_twin⟩ := octSub_combinatorics_pow2 k
  obtain ⟨hpos_norm, hpos_tri⟩ := geodesicOctPos_norm_and_tri k
  obtain ⟨hdet_pos_oct, hac_pos_oct, hcov_pos_oct, hfan_pos_oct⟩ := octPosTri_inductive_props k
  -- Permutation equivalence `permOf t : Fin 3 ≃ Fin 3` relating `octOriTri` and `octTriAll`:
  let permOf (t : OctSubTri n) : Fin 3 ≃ Fin 3 :=
    if 0 < ⟪cross3 (geodesicOctPos k (octTriAll n hn t 0))
        (geodesicOctPos k (octTriAll n hn t 1)),
        geodesicOctPos k (octTriAll n hn t 2)⟫ then
      Equiv.refl (Fin 3)
    else
      Equiv.swap (0 : Fin 3) 1
  have hori_eq : ∀ (t : OctSubTri n) (i : Fin 3),
      octOriTri k t i = octTriAll n hn t (permOf t i) := by
    intro t i; dsimp [octOriTri, permOf]; split_ifs <;> rfl
  -- Determinant nonzero on `octTriAll`, hence strictly positive on `octOriTri`:
  have hdet_raw_ne : ∀ t : OctSubTri n,
      ⟪cross3 (geodesicOctPos k (octTriAll n hn t 0)) (geodesicOctPos k (octTriAll n hn t 1)),
        geodesicOctPos k (octTriAll n hn t 2)⟫ ≠ 0 := by
    intro t
    rw [hpos_tri t 0, hpos_tri t 1, hpos_tri t 2]
    change ⟪cross3 (octReflect t.1 (octPosTriVert k t.2 0))
        (octReflect t.1 (octPosTriVert k t.2 1)),
        octReflect t.1 (octPosTriVert k t.2 2)⟫ ≠ 0
    have hs_sq : ∀ b : Bool, octSgnR b * octSgnR b = 1 := fun b ↦ by cases b <;> simp [octSgnR]
    have hs_ne : ∀ b : Bool, octSgnR b ≠ 0 := fun b ↦ by cases b <;> simp [octSgnR]
    have hid : ∀ u v w : Euc 3,
        ⟪cross3 (octReflect t.1 u) (octReflect t.1 v), octReflect t.1 w⟫ =
          (octSgnR t.1.1 * octSgnR t.1.2.1 * octSgnR t.1.2.2) * ⟪cross3 u v, w⟫ := by
      intro u v w
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, cross3, octReflect]
      dsimp; ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_ne _) (hs_ne _)) (hs_ne _)) (hdet_pos_oct t.2)
  have hdet_pos : ∀ t : OctSubTri n,
      0 < ⟪cross3 (geodesicOctPos k (octOriTri k t 0)) (geodesicOctPos k (octOriTri k t 1)),
        geodesicOctPos k (octOriTri k t 2)⟫ := by
    intro t
    dsimp [octOriTri]
    split_ifs with hpos
    · exact hpos
    · have hne := hdet_raw_ne t
      have hlt : ⟪cross3 (geodesicOctPos k (octTriAll n hn t 0))
          (geodesicOctPos k (octTriAll n hn t 1)),
          geodesicOctPos k (octTriAll n hn t 2)⟫ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      have hanti := (cross3_cramer_and_wallJump
        (geodesicOctPos k (octTriAll n hn t 0))
        (geodesicOctPos k (octTriAll n hn t 1)) 0 0).2.2.1
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      change 0 < ⟪cross3 (geodesicOctPos k (octTriAll n hn t 1))
        (geodesicOctPos k (octTriAll n hn t 0)), geodesicOctPos k (octTriAll n hn t 2)⟫
      rw [hanti, inner_neg_left]
      linarith
  have hori_inj : ∀ t : OctSubTri n, Function.Injective (octOriTri k t) := fun t i j h ↦ by
    rw [hori_eq t i, hori_eq t j] at h
    exact (permOf t).injective (htri_inj t h)
  have hori_set_inj : ∀ {t₁ t₂ : OctSubTri n},
      (∀ i : Fin 3, ∃ j : Fin 3, octOriTri k t₂ j = octOriTri k t₁ i) → t₁ = t₂ := by
    intro t₁ t₂ h
    refine htri_set_inj fun i ↦ ?_
    obtain ⟨j, hj⟩ := h ((permOf t₁).symm i)
    rw [hori_eq t₂ j, hori_eq t₁ _, Equiv.apply_symm_apply] at hj
    exact ⟨permOf t₂ j, hj⟩
  have hori_surj : ∀ v : OctSubVert n, ∃ (t : OctSubTri n) (i : Fin 3), octOriTri k t i = v := by
    intro v
    obtain ⟨t, i, hi⟩ := hvert_surj v
    exact ⟨t, (permOf t).symm i, by rw [hori_eq, Equiv.apply_symm_apply, hi]⟩
  have hori_twin : ∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
      ∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octOriTri k t' i' = octOriTri k t i ∧ octOriTri k t' j' = octOriTri k t j := by
    intro t i j hij
    obtain ⟨t', a, b, hne, ha, hb⟩ := hedge_twin t (permOf t i) (permOf t j)
      ((permOf t).injective.ne hij)
    exact ⟨t', (permOf t').symm a, (permOf t').symm b, hne,
      by rw [hori_eq, hori_eq, Equiv.apply_symm_apply, ha],
      by rw [hori_eq, hori_eq, Equiv.apply_symm_apply, hb]⟩
  -- Acuteness & half-chord bounds via orthogonal invariance of `octReflect t.1`:
  have hori_ac : ∀ (t : OctSubTri n) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      let pi := geodesicOctPos k (octOriTri k t i)
      let pj := geodesicOctPos k (octOriTri k t j)
      let pr := geodesicOctPos k (octOriTri k t r)
      ⟪pi, pj⟫ < 1 ∧ ⟪pj, pr⟫ * ⟪pr, pi⟫ ≤ ⟪pi, pj⟫ ∧
      0 < ⟪pi - pr, pj - pr⟫ ∧
      octSMin k ≤ ‖pi - pj‖ / 2 ∧ ‖pi - pj‖ / 2 ≤ octSMax k := by
    intro t i j r hir hjr hij
    dsimp only
    rw [hori_eq t i, hori_eq t j, hori_eq t r,
      hpos_tri t (permOf t i), hpos_tri t (permOf t j), hpos_tri t (permOf t r)]
    set i' := permOf t i; set j' := permOf t j; set r' := permOf t r
    have hir' : i' ≠ r' := (permOf t).injective.ne hir
    have hjr' : j' ≠ r' := (permOf t).injective.ne hjr
    have hij' : i' ≠ j' := (permOf t).injective.ne hij
    obtain ⟨_, hlt1, hno, hac, hlo, hhi⟩ := hac_pos_oct t.2 i' j' r' hir' hjr' hij'
    set ui := octPosTriVert k t.2 i'
    set uj := octPosTriVert k t.2 j'
    set ur := octPosTriVert k t.2 r'
    change ⟪octReflect t.1 ui, octReflect t.1 uj⟫ < 1 ∧
      ⟪octReflect t.1 uj, octReflect t.1 ur⟫ * ⟪octReflect t.1 ur, octReflect t.1 ui⟫ ≤
        ⟪octReflect t.1 ui, octReflect t.1 uj⟫ ∧
      0 < ⟪octReflect t.1 ui - octReflect t.1 ur, octReflect t.1 uj - octReflect t.1 ur⟫ ∧
      octSMin k ≤ ‖octReflect t.1 ui - octReflect t.1 uj‖ / 2 ∧
      ‖octReflect t.1 ui - octReflect t.1 uj‖ / 2 ≤ octSMax k
    have hsub_r : ∀ a b : Euc 3, octReflect t.1 a - octReflect t.1 b = octReflect t.1 (a - b) := by
      intro a b
      have h1 := (octReflect_props t.1 a ((-1 : ℝ) • b)).2.2.2.1
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ b, ← neg_one_smul ℝ (octReflect t.1 b)]
      rw [h1, (octReflect_props t.1 b 0).2.2.2.2 (-1)]
    rw [(octReflect_props t.1 ui uj).2.1, (octReflect_props t.1 uj ur).2.1,
      (octReflect_props t.1 ur ui).2.1, hsub_r ui ur, hsub_r uj ur, hsub_r ui uj,
      (octReflect_props t.1 (ui - ur) (uj - ur)).2.1,
      (octReflect_props t.1 (ui - uj) 0).2.2.1]
    exact ⟨hlt1, hno, hac, hlo, hhi⟩
  -- Global `cone_cover`:
  have hori_cov : ∀ x : Euc 3, ∃ (t : OctSubTri n) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t i) := by
    intro x
    let s : Bool × Bool × Bool := (decide (0 ≤ x 0), decide (0 ≤ x 1), decide (0 ≤ x 2))
    have hy_nn : ∀ r : Fin 3, 0 ≤ (octReflect s x) r := by
      intro r
      rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl
      · dsimp [octReflect, s]
        by_cases h : 0 ≤ x 0
        · simp [h, octSgnR]
        · simp [h, octSgnR]; linarith
      · dsimp [octReflect, s]
        by_cases h : 0 ≤ x 1
        · simp [h, octSgnR]
        · simp [h, octSgnR]; linarith
      · dsimp [octReflect, s]
        by_cases h : 0 ≤ x 2
        · simp [h, octSgnR]
        · simp [h, octSgnR]; linarith
    obtain ⟨ab, α, hα, hy_eq⟩ := hcov_pos_oct (octReflect s x) hy_nn
    let t : OctSubTri n := (s, ab)
    refine ⟨t, fun i ↦ α (permOf t i), fun i ↦ hα _, ?_⟩
    have hx_inv : x = octReflect s (octReflect s x) := ((octReflect_props s x 0).1).symm
    have hrefl_sum : ∀ γ : Fin 3 → ℝ, ∀ f : Fin 3 → Euc 3,
        octReflect s (∑ i : Fin 3, γ i • f i) = ∑ i : Fin 3, γ i • octReflect s (f i) := by
      intro γ f
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        (octReflect_props s _ _).2.2.2.1, (octReflect_props s _ _).2.2.2.1,
        (octReflect_props s (f 0) 0).2.2.2.2, (octReflect_props s (f 1) 0).2.2.2.2,
        (octReflect_props s (f 2) 0).2.2.2.2]
    calc x = octReflect s (∑ j : Fin 3, α j • octPosTriVert k ab j) := by rw [← hy_eq]; exact hx_inv
      _ = ∑ j : Fin 3, α j • octReflect s (octPosTriVert k ab j) := hrefl_sum α _
      _ = ∑ i : Fin 3, α (permOf t i) • octReflect s (octPosTriVert k ab (permOf t i)) :=
          ((permOf t).sum_comp (fun j ↦ α j • octReflect s (octPosTriVert k ab j))).symm
      _ = ∑ i : Fin 3, α (permOf t i) • geodesicOctPos k (octOriTri k t i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hori_eq t i, hpos_tri t (permOf t i)]
          rfl
  -- Global `fan_support`:
  have hori_fan : ∀ {t₁ t₂ : OctSubTri n} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t₁ i)) =
        (∑ j : Fin 3, β j • geodesicOctPos k (octOriTri k t₂ j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, octOriTri k t₂ j = octOriTri k t₁ i := by
    intro t₁ t₂ α β hα hβ heq i hi_pos
    have hunit_nn : ∀ (ab : Fin (2 ^ k) × Fin (2 ^ k)) (m : Fin 3) (r : Fin 3),
        0 ≤ (octPosTriVert k ab m) r := by
      intro ab m r
      have ha := ab.1.2; have hb := ab.2.2
      have hle : (octUnsignedGrid n ab m).1 + (octUnsignedGrid n ab m).2.1 ≤ n := by
        dsimp [octUnsignedGrid, octUnsigned]; split_ifs <;> (fin_cases m <;> dsimp <;> omega)
      exact (octGridPos_norm_and_zeros k _ _ hle).2.1 r
    let α' : Fin 3 → ℝ := fun m ↦ α ((permOf t₁).symm m)
    let β' : Fin 3 → ℝ := fun m ↦ β ((permOf t₂).symm m)
    have hsum_refl : ∀ (t : OctSubTri n) (γ : Fin 3 → ℝ),
        (∑ m : Fin 3, γ m • geodesicOctPos k (octOriTri k t m)) =
          octReflect t.1 (∑ m : Fin 3, γ ((permOf t).symm m) • octPosTriVert k t.2 m) := by
      intro t γ
      have hrefl_sum : octReflect t.1
          (∑ m : Fin 3, γ ((permOf t).symm m) • octPosTriVert k t.2 m) =
          ∑ m : Fin 3, γ ((permOf t).symm m) • octReflect t.1 (octPosTriVert k t.2 m) := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three,
          (octReflect_props t.1 _ _).2.2.2.1, (octReflect_props t.1 _ _).2.2.2.1,
          (octReflect_props t.1 _ 0).2.2.2.2, (octReflect_props t.1 _ 0).2.2.2.2,
          (octReflect_props t.1 _ 0).2.2.2.2]
      rw [hrefl_sum, ← (permOf t).sum_comp
        (fun m ↦ γ ((permOf t).symm m) • octReflect t.1 (octPosTriVert k t.2 m))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Equiv.symm_apply_apply, hori_eq t m, hpos_tri t (permOf t m)]
      rfl
    set u_sum := ∑ m : Fin 3, α' m • octPosTriVert k t₁.2 m
    set w_sum := ∑ m : Fin 3, β' m • octPosTriVert k t₂.2 m
    have hu_nn : ∀ r : Fin 3, 0 ≤ u_sum r := fun r ↦ by
      dsimp [u_sum]; rw [Fin.sum_univ_three]
      exact add_nonneg (add_nonneg (mul_nonneg (hα _) (hunit_nn _ _ r))
        (mul_nonneg (hα _) (hunit_nn _ _ r))) (mul_nonneg (hα _) (hunit_nn _ _ r))
    have hw_nn : ∀ r : Fin 3, 0 ≤ w_sum r := fun r ↦ by
      dsimp [w_sum]; rw [Fin.sum_univ_three]
      exact add_nonneg (add_nonneg (mul_nonneg (hβ _) (hunit_nn _ _ r))
        (mul_nonneg (hβ _) (hunit_nn _ _ r))) (mul_nonneg (hβ _) (hunit_nn _ _ r))
    have hrefl_eq : octReflect t₁.1 u_sum = octReflect t₂.1 w_sum := by
      rwa [hsum_refl t₁ α, hsum_refl t₂ β] at heq
    have habs_refl : ∀ (s : Bool × Bool × Bool) (p : Euc 3) (r : Fin 3),
        0 ≤ p r → |(octReflect s p) r| = p r := by
      intro s p r hpr
      have hs_abs : ∀ b : Bool, |octSgnR b| = 1 := fun b ↦ by cases b <;> simp [octSgnR]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) r with rfl | rfl | rfl <;>
        (dsimp [octReflect]; rw [abs_mul, hs_abs _, one_mul, abs_of_nonneg hpr])
    have huw_eq : u_sum = w_sum := by
      ext r
      rw [← habs_refl t₁.1 u_sum r (hu_nn r), ← habs_refl t₂.1 w_sum r (hw_nn r), hrefl_eq]
    have hα'_pos : 0 < α' (permOf t₁ i) := by
      dsimp [α']; rw [Equiv.symm_apply_apply]; exact hi_pos
    obtain ⟨j', hj'_pos_eq⟩ := hfan_pos_oct (fun m ↦ hα _) (fun m ↦ hβ _) huw_eq
      (permOf t₁ i) hα'_pos
    refine ⟨(permOf t₂).symm j', geodesicOctPos_injective k ?_⟩
    rw [hori_eq t₂ _, Equiv.apply_symm_apply, hori_eq t₁ i, hpos_tri t₂ j', hpos_tri t₁ _]
    change octReflect t₂.1 (octPosTriVert k t₂.2 j') =
      octReflect t₁.1 (octPosTriVert k t₁.2 (permOf t₁ i))
    rw [hj'_pos_eq]
    ext r
    set vr := (octPosTriVert k t₁.2 (permOf t₁ i)) r
    by_cases hvr0 : vr = 0
    · fin_cases r <;> (dsimp [octReflect, vr] at hvr0 ⊢; rw [hvr0, mul_zero, mul_zero])
    · have hvr_pos : 0 < vr := lt_of_le_of_ne (hunit_nn _ _ r) (Ne.symm hvr0)
      have hus_pos : 0 < u_sum r := by
        have hle : α' (permOf t₁ i) * vr ≤ u_sum r := by
          have hval : u_sum r = ∑ m : Fin 3, α' m * (octPosTriVert k t₁.2 m) r := by
            dsimp [u_sum]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp
          rw [hval]
          exact Finset.single_le_sum (f := fun m : Fin 3 ↦ α' m * (octPosTriVert k t₁.2 m) r)
            (fun m _ ↦ mul_nonneg (hα _) (hunit_nn _ _ r)) (Finset.mem_univ (permOf t₁ i))
        exact (mul_pos hα'_pos hvr_pos).trans_le hle
      have hcr := congrArg (fun p : Euc 3 ↦ p r) hrefl_eq
      rw [← huw_eq] at hcr
      fin_cases r <;>
        (dsimp [octReflect] at hcr ⊢;
         have hsgn := mul_right_cancel₀ hus_pos.ne' hcr; rw [hsgn])
  -- Directed half-edge uniqueness (`edge_unique`) from `det_pos` + `fan_support`:
  have hori_edge_uniq : ∀ s₁ s₂ : OctSubTri n × Fin 3,
      octOriTri k s₁.1 (nextFin3 s₁.2) = octOriTri k s₂.1 (nextFin3 s₂.2) →
      octOriTri k s₁.1 (prevFin3 s₁.2) = octOriTri k s₂.1 (prevFin3 s₂.2) →
      s₁ = s₂ := by
    rintro ⟨t₁, a₁⟩ ⟨t₂, a₂⟩ hnext hprev
    have hcyc_pos : ∀ (t : OctSubTri n) (s : Fin 3),
        0 < ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))),
          geodesicOctPos k (octOriTri k t s)⟫ := fun t s ↦ by
      have h0 := hdet_pos t
      have hc := cross3_cramer_and_wallJump (geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 1)) (geodesicOctPos k (octOriTri k t 2)) 0
      fin_cases s
      · simpa [nextFin3, prevFin3] using hc.2.2.2.1.symm ▸ h0
      · simpa [nextFin3, prevFin3] using hc.2.2.2.2.1.symm ▸ h0
      · simpa [nextFin3, prevFin3] using h0
    set p := geodesicOctPos k (octOriTri k t₁ (nextFin3 a₁))
    set q := geodesicOctPos k (octOriTri k t₁ (prevFin3 a₁))
    set r₁ := geodesicOctPos k (octOriTri k t₁ a₁)
    set r₂ := geodesicOctPos k (octOriTri k t₂ a₂)
    have hd1 : 0 < ⟪cross3 p q, r₁⟫ := hcyc_pos t₁ a₁
    have hd2 : 0 < ⟪cross3 p q, r₂⟫ := by
      have h := hcyc_pos t₂ a₂
      rwa [← hnext, ← hprev] at h
    obtain ⟨hcramer, _⟩ := (cross3_cramer_and_wallJump p q r₁ r₂).2.2.2.2.2 hd1.ne'
    set c_p := ⟪cross3 q r₁, r₂⟫ / ⟪cross3 p q, r₁⟫
    set c_q := ⟪cross3 r₁ p, r₂⟫ / ⟪cross3 p q, r₁⟫
    set c_r := ⟪cross3 p q, r₂⟫ / ⟪cross3 p q, r₁⟫
    have hcr_pos : 0 < c_r := div_pos hd2 hd1
    set M0 : ℝ := |c_p| + |c_q| + 1
    have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
    have hMp_pos : 0 < M0 + c_p := by dsimp [M0]; linarith [neg_abs_le c_p, abs_nonneg c_q]
    have hMq_pos : 0 < M0 + c_q := by dsimp [M0]; linarith [neg_abs_le c_q, abs_nonneg c_p]
    let α : Fin 3 → ℝ := fun i ↦
      if i = nextFin3 a₁ then M0 + c_p else if i = prevFin3 a₁ then M0 + c_q else c_r
    let β : Fin 3 → ℝ := fun j ↦
      if j = nextFin3 a₂ then M0 else if j = prevFin3 a₂ then M0 else 1
    have hα_pos : ∀ i : Fin 3, 0 < α i := fun i ↦ by dsimp [α]; split_ifs <;> assumption
    have hβ_pos : ∀ j : Fin 3, 0 < β j := fun j ↦ by dsimp [β]; split_ifs <;> positivity
    have hsum1 : (∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t₁ i)) =
        (M0 + c_p) • p + (M0 + c_q) • q + c_r • r₁ := by
      rw [Fin.sum_univ_three]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a₁ with rfl | rfl | rfl
      · dsimp [α, nextFin3, prevFin3, p, q, r₁]; abel
      · dsimp [α, nextFin3, prevFin3, p, q, r₁]; abel
      · dsimp [α, nextFin3, prevFin3, p, q, r₁]
    have hsum2 : (∑ j : Fin 3, β j • geodesicOctPos k (octOriTri k t₂ j)) =
        M0 • p + M0 • q + (1 : ℝ) • r₂ := by
      rw [Fin.sum_univ_three]
      have hp2 : geodesicOctPos k (octOriTri k t₂ (nextFin3 a₂)) = p := congrArg _ hnext.symm
      have hq2 : geodesicOctPos k (octOriTri k t₂ (prevFin3 a₂)) = q := congrArg _ hprev.symm
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a₂ with rfl | rfl | rfl
      · dsimp [β, nextFin3, prevFin3, r₂] at hp2 hq2 ⊢; rw [hp2, hq2]; abel
      · dsimp [β, nextFin3, prevFin3, r₂] at hp2 hq2 ⊢; rw [hp2, hq2]; abel
      · dsimp [β, nextFin3, prevFin3, r₂] at hp2 hq2 ⊢; rw [hp2, hq2]
    have hcomb_eq : (∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t₁ i)) =
        ∑ j : Fin 3, β j • geodesicOctPos k (octOriTri k t₂ j) := by
      rw [hsum1, hsum2]; conv_rhs => rw [hcramer]
      dsimp [c_p, c_q, c_r]; module
    have ht_eq : t₁ = t₂ := hori_set_inj fun i ↦
      hori_fan (fun m ↦ (hα_pos m).le) (fun m ↦ (hβ_pos m).le) hcomb_eq i (hα_pos i)
    subst ht_eq
    have hn_eq : nextFin3 a₁ = nextFin3 a₂ := hori_inj t₁ hnext
    have hp_eq : prevFin3 a₁ = prevFin3 a₂ := hori_inj t₁ hprev
    have ha_eq : a₁ = a₂ := by
      revert hn_eq hp_eq; fin_cases a₁ <;> fin_cases a₂ <;> decide
    exact Prod.ext rfl ha_eq
  exact ⟨hdet_pos, hori_inj, hori_set_inj, hori_surj, hori_twin,
    hori_ac, hori_cov, hori_fan, hori_edge_uniq⟩

-- tier: T2
lemma octTwin_exists (k : ℕ) (s : OctSubTri (2 ^ k) × Fin 3) :
    ∃ s' : OctSubTri (2 ^ k) × Fin 3,
      s'.1 ≠ s.1 ∧
      octOriTri k s'.1 (nextFin3 s'.2) = octOriTri k s.1 (prevFin3 s.2) ∧
      octOriTri k s'.1 (prevFin3 s'.2) = octOriTri k s.1 (nextFin3 s.2) := by
  obtain ⟨_, hori_inj, _, _, hori_twin, _, _, _, hori_edge_uniq⟩ := octOriTri_mesh_props k
  have hnp : nextFin3 s.2 ≠ prevFin3 s.2 :=
    (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2
  obtain ⟨t', a, b, ht'_ne, ha, hb⟩ := hori_twin s.1 (nextFin3 s.2) (prevFin3 s.2) hnp
  have hab : a ≠ b := fun h ↦ hnp (hori_inj s.1 (ha.symm.trans (h ▸ hb)))
  obtain ⟨i', hor⟩ : ∃ i' : Fin 3,
      (a = nextFin3 i' ∧ b = prevFin3 i') ∨ (a = prevFin3 i' ∧ b = nextFin3 i') :=
    (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3,
      (x = nextFin3 z ∧ y = prevFin3 z) ∨ (x = prevFin3 z ∧ y = nextFin3 z)) a b hab
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (ht'_ne (congrArg Prod.fst (hori_edge_uniq (t', i') s ha hb))).elim
  · exact ⟨(t', i'), ht'_ne, hb, ha⟩

/-- Reverse-oriented half-edge twin involution on `OctSubTri (2 ^ k) × Fin 3`. -/
def octTwin (k : ℕ) (s : OctSubTri (2 ^ k) × Fin 3) : OctSubTri (2 ^ k) × Fin 3 :=
  Classical.choose (octTwin_exists k s)

-- tier: T1
lemma octTwin_props (k : ℕ) :
    Function.Involutive (octTwin k) ∧
    (∀ s, (octTwin k s).1 ≠ s.1) ∧
    (∀ s, octTwin k s ≠ s) ∧
    (∀ s, octOriTri k (octTwin k s).1 (nextFin3 (octTwin k s).2) =
      octOriTri k s.1 (prevFin3 s.2)) ∧
    (∀ s, octOriTri k (octTwin k s).1 (prevFin3 (octTwin k s).2) =
      octOriTri k s.1 (nextFin3 s.2)) := by
  have he_uniq := (octOriTri_mesh_props k).2.2.2.2.2.2.2.2
  have hspec := fun s ↦ Classical.choose_spec (octTwin_exists k s)
  refine ⟨fun s ↦ ?_, fun s ↦ (hspec s).1,
    fun s h ↦ (hspec s).1 (congrArg Prod.fst h),
    fun s ↦ (hspec s).2.1, fun s ↦ (hspec s).2.2⟩
  exact he_uniq (octTwin k (octTwin k s)) s
    ((hspec (octTwin k s)).2.1.trans (hspec s).2.2)
    ((hspec (octTwin k s)).2.2.trans (hspec s).2.1)

-- tier: T2
private theorem octMidpoint_le_of_local_midpoint_convex {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 1))
    (hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ → φ t ≤ (φ (t - h) + φ (t + h)) / 2) :
    φ (1 / 2) ≤ (φ 0 + φ 1) / 2 := by
  by_contra hlt
  push Not at hlt
  let ψ : ℝ → ℝ := fun t ↦ φ t - ((1 - t) * φ 0 + t * φ 1)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hψ_half : 0 < ψ (1 / 2) := by dsimp [ψ]; linarith
  set η := ψ (1 / 2)
  let f : ℝ → ℝ := fun t ↦ ψ t + η * t * (t - 1)
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    refine hcont.sub ?_ |>.add ?_
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    · exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num, by norm_num⟩ hf_cont
  have hf0 : f 0 = 0 := by simp [f, hψ0]
  have hf1 : f 1 = 0 := by simp [f, hψ1]
  have hf_half : (3 / 4 : ℝ) * η = f (1 / 2) := by dsimp [f, η]; ring
  have ht₀_val_pos : 0 < f t₀ := by
    have hle : f (1 / 2) ≤ f t₀ := ht₀_max ⟨by norm_num, by norm_num⟩
    linarith [hψ_half, hf_half]
  have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ by rw [h, hf0] at ht₀_val_pos; exact lt_irrefl 0 ht₀_val_pos
  have ht₀_ne1 : t₀ ≠ 1 := fun h ↦ by rw [h, hf1] at ht₀_val_pos; exact lt_irrefl 0 ht₀_val_pos
  have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  obtain ⟨δ, hδ_pos, hloc_t₀⟩ := hloc t₀ ht₀_Ioo
  set h := min (δ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
  have hh_pos : 0 < h :=
    lt_min (half_pos hδ_pos) (lt_min (half_pos ht₀_Ioo.1) (half_pos (sub_pos.mpr ht₀_Ioo.2)))
  have hh_lt_δ : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hh_le_t : h ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_1t : h ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmax_l : f (t₀ - h) ≤ f t₀ := ht₀_max ⟨by linarith [ht₀_Ioo.1], by linarith [ht₀_Ioo.2]⟩
  have hmax_r : f (t₀ + h) ≤ f t₀ := ht₀_max ⟨by linarith [ht₀_Ioo.1], by linarith [ht₀_Ioo.2]⟩
  have hφ_mid := hloc_t₀ h hh_pos hh_lt_δ
  have hψ_mid : ψ t₀ ≤ (ψ (t₀ - h) + ψ (t₀ + h)) / 2 := by dsimp only [ψ]; linarith
  have hf_strict : f t₀ < (f (t₀ - h) + f (t₀ + h)) / 2 := by
    have hquad : η * ((t₀ - h) * (t₀ - h - 1) + (t₀ + h) * (t₀ + h - 1)) / 2 -
        η * t₀ * (t₀ - 1) = η * h ^ 2 := by ring
    have hηh_pos : 0 < η * h ^ 2 := mul_pos hψ_half (sq_pos_of_pos hh_pos)
    dsimp only [f]; linarith [hψ_mid, hquad, hηh_pos]
  linarith

-- tier: T2
private theorem octExists_ortho_and_generic_dir {α : Type*} [Fintype α]
    (d : Euc 3) (p : α → Euc 3) :
    ∃ (u : α → Euc 3) (z : Euc 3),
      (∀ i, u i ≠ 0 ∧ ⟪u i, d⟫ = 0 ∧ ⟪u i, p i⟫ = 0) ∧
      (∀ i, ⟪u i, z⟫ ≠ 0) := by
  have hex_ortho : ∀ q : Euc 3, ∃ w : Euc 3, w ≠ 0 ∧ ⟪w, d⟫ = 0 ∧ ⟪w, q⟫ = 0 := fun q ↦ by
    let S : Submodule ℝ (Euc 3) := Submodule.span ℝ ({d, q} : Set (Euc 3))
    have hfin_S : Module.finrank ℝ S ≤ 2 :=
      (finrank_span_le_card ({d, q} : Set (Euc 3))).trans
        (by simpa using Finset.card_insert_le d {q})
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at hsum
    have hpos_orth : 0 < Module.finrank ℝ Sᗮ := by omega
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos_orth
    obtain ⟨⟨w, hw_mem⟩, hw_ne_sub⟩ := exists_ne (0 : Sᗮ)
    have hmem_iff := (S.mem_orthogonal' w).mp hw_mem
    exact ⟨w, fun h ↦ hw_ne_sub (Subtype.ext h),
      hmem_iff d (Submodule.subset_span (by simp)),
      hmem_iff q (Submodule.subset_span (by simp))⟩
  choose u hu using fun i ↦ hex_ortho (p i)
  have hex_z : ∀ s : Finset α, ∃ z : Euc 3, ∀ i ∈ s, ⟪u i, z⟫ ≠ 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨z₀, hz₀⟩ := ih
      by_cases ha0 : ⟪u a, z₀⟫ = 0
      · have hua_pos : 0 < ⟪u a, u a⟫ := real_inner_self_pos.mpr (hu a).1
        let M_b : ℝ := ∑ i ∈ s, |⟪u i, u a⟫| / |⟪u i, z₀⟫|
        have hM_nn : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ by positivity
        set t : ℝ := (M_b + 1)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (by linarith)
        refine ⟨z₀ + t • u a, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [inner_add_right, ha0, zero_add, inner_smul_right]
          exact mul_ne_zero ht_pos.ne' hua_pos.ne'
        · have hzi_pos : 0 < |⟪u i, z₀⟫| := abs_pos.mpr (hz₀ i his)
          have hrat_le : |⟪u i, u a⟫| / |⟪u i, z₀⟫| ≤ M_b :=
            Finset.single_le_sum (f := fun j ↦ |⟪u j, u a⟫| / |⟪u j, z₀⟫|)
              (fun _ _ ↦ by positivity) his
          have hmul_lt : t * |⟪u i, u a⟫| < |⟪u i, z₀⟫| := by
            have h1 : |⟪u i, u a⟫| ≤ M_b * |⟪u i, z₀⟫| := (div_le_iff₀ hzi_pos).mp hrat_le
            have h2 : M_b * |⟪u i, z₀⟫| < (M_b + 1) * |⟪u i, z₀⟫| := by nlinarith
            exact (inv_mul_lt_iff₀ (by linarith)).mpr (h1.trans_lt h2)
          intro hzero
          rw [inner_add_right, inner_smul_right] at hzero
          have habs_eq : |⟪u i, z₀⟫| = t * |⟪u i, u a⟫| := by
            have hneg : ⟪u i, z₀⟫ = -(t * ⟪u i, u a⟫) := by linarith
            rw [hneg, abs_neg, abs_mul, abs_of_pos ht_pos]
          linarith
      · exact ⟨z₀, fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact ha0
          · exact hz₀ i his⟩
  obtain ⟨z, hz⟩ := hex_z Finset.univ
  exact ⟨u, z, hu, fun i ↦ hz i (Finset.mem_univ i)⟩

-- tier: T2
private theorem octNormal_inball_and_cross (k : ℕ) :
    let n := 2 ^ k
    0 < octInballRadius k ∧ octInballRadius k ≤ 1 ∧
    (∀ (t : OctSubTri n) (i : Fin 3),
      ⟪geodesicOctNormal k t, geodesicOctPos k (octOriTri k t i)⟫ = 1) ∧
    (∀ t : OctSubTri n,
      eucCross3 (geodesicOctPos k (octOriTri k t 1) - geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 2) - geodesicOctPos k (octOriTri k t 0)) ≠ 0) ∧
    (∀ t : OctSubTri n, octInballRadius k ≤ ‖geodesicOctNormal k t‖⁻¹) := by
  dsimp only
  set n := 2 ^ k
  obtain ⟨hdet_pos, _, _, _, _, hori_ac, _, _, _⟩ := octOriTri_mesh_props k
  have hpos_norm := (geodesicOctPos_norm_and_tri k).1
  obtain ⟨hs_pos, hs_le, hS_lt45, _⟩ := octRec_bounds k
  have hS_nn : 0 ≤ octSMax k := hs_pos.le.trans hs_le
  have hS_sq_lt : octSMax k ^ 2 < 16 / 25 := by
    have := pow_lt_pow_left₀ hS_lt45 hS_nn (by decide : 2 ≠ 0); linarith
  have hinball_pos : 0 < octInballRadius k := by
    dsimp [octInballRadius]; exact Real.sqrt_pos.mpr (by linarith)
  have hinball_le1 : octInballRadius k ≤ 1 := by
    dsimp [octInballRadius]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (octSMax k)])
  have hin_on_tri : ∀ (t : OctSubTri n) (i : Fin 3),
      ⟪geodesicOctNormal k t, geodesicOctPos k (octOriTri k t i)⟫ = 1 := by
    intro t i
    obtain ⟨_, hw0, hw1, hw2, _⟩ := (cross3_cramer_and_wallJump
      (geodesicOctPos k (octOriTri k t 0)) (geodesicOctPos k (octOriTri k t 1))
      (geodesicOctPos k (octOriTri k t 2)) 0).2.2.2.2.2 (hdet_pos t).ne'
    fin_cases i <;> [exact hw0; exact hw1; exact hw2]
  have hcross_diff : ∀ p q r : Euc 3,
      cross3 p q + cross3 q r + cross3 r p = cross3 (q - p) (r - p) := by
    intro p q r; ext m; fin_cases m <;> simp [cross3] <;> ring
  have hcross_ne : ∀ t : OctSubTri n,
      eucCross3 (geodesicOctPos k (octOriTri k t 1) - geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 2) - geodesicOctPos k (octOriTri k t 0)) ≠ 0 := by
    intro t h0
    have heuc : ∀ u v : Euc 3, eucCross3 u v = cross3 u v := fun u v ↦ by
      ext m; fin_cases m <;> rfl
    rw [heuc] at h0
    set p0 := geodesicOctPos k (octOriTri k t 0)
    set p1 := geodesicOctPos k (octOriTri k t 1)
    set p2 := geodesicOctPos k (octOriTri k t 2)
    have hid : ⟪cross3 (p1 - p0) (p2 - p0), p0⟫ = ⟪cross3 p0 p1, p2⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, cross3]; dsimp; ring
    rw [h0, inner_zero_left] at hid
    exact (hdet_pos t).ne hid
  refine ⟨hinball_pos, hinball_le1, hin_on_tri, hcross_ne, fun t ↦ ?_⟩
  set p0 := geodesicOctPos k (octOriTri k t 0)
  set p1 := geodesicOctPos k (octOriTri k t 1)
  set p2 := geodesicOctPos k (octOriTri k t 2)
  have hp0 : ‖p0‖ = 1 := hpos_norm (octOriTri k t 0)
  have hp1 : ‖p1‖ = 1 := hpos_norm (octOriTri k t 1)
  have hp2 : ‖p2‖ = 1 := hpos_norm (octOriTri k t 2)
  have hdet : 0 < ⟪cross3 p0 p1, p2⟫ := hdet_pos t
  set w := cross3 (p1 - p0) (p2 - p0)
  have hw_ne : w ≠ 0 := by
    have heuc : eucCross3 (p1 - p0) (p2 - p0) = w := by ext m; fin_cases m <;> rfl
    exact heuc ▸ hcross_ne t
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hnorm_N : ‖geodesicOctNormal k t‖ = ⟪cross3 p0 p1, p2⟫⁻¹ * ‖w‖ := by
    dsimp [geodesicOctNormal, faceNormalVec3]
    rw [hcross_diff p0 p1 p2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdet)]
  have hinv_N : ‖geodesicOctNormal k t‖⁻¹ = ⟪cross3 p0 p1, p2⟫ / ‖w‖ := by
    rw [hnorm_N, mul_inv, inv_inv, div_eq_mul_inv]
  set s0 := ‖p1 - p2‖ ^ 2; set s1 := ‖p2 - p0‖ ^ 2; set s2 := ‖p0 - p1‖ ^ 2
  set x := ⟪p1, p2⟫; set y := ⟪p2, p0⟫; set z := ⟪p0, p1⟫
  have hs0_eq : s0 = 2 - 2 * x := by dsimp only [s0, x]; rw [norm_sub_sq_real, hp1, hp2]; ring
  have hs1_eq : s1 = 2 - 2 * y := by dsimp only [s1, y]; rw [norm_sub_sq_real, hp2, hp0]; ring
  have hs2_eq : s2 = 2 - 2 * z := by dsimp only [s2, z]; rw [norm_sub_sq_real, hp0, hp1]; ring
  have hexp : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hn_sq : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hexp]; ring
  have hlagr : ‖w‖ ^ 2 = ‖p1 - p0‖ ^ 2 * ‖p2 - p0‖ ^ 2 - ⟪p1 - p0, p2 - p0⟫ ^ 2 := by
    rw [hn_sq w, hn_sq (p1 - p0), hn_sq (p2 - p0), hexp (p1 - p0) (p2 - p0)]
    dsimp [w, cross3]; ring
  have harea4 : 4 * ‖w‖ ^ 2 =
      2 * s0 * s1 + 2 * s1 * s2 + 2 * s2 * s0 - s0 ^ 2 - s1 ^ 2 - s2 ^ 2 := by
    have hin_diff : ⟪p1 - p0, p2 - p0⟫ = (s2 + s1 - s0) / 2 := by
      rw [hs0_eq, hs1_eq, hs2_eq]
      dsimp only [x, y, z]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hp0,
        real_inner_comm p1 p0, real_inner_comm p2 p0]
      ring
    rw [hlagr, norm_sub_rev p1 p0, hin_diff]
    change 4 * (s2 * s1 - _) = _; ring
  have hgram_all : ⟪cross3 p0 p1, p2⟫ ^ 2 =
      ‖p0‖ ^ 2 * ‖p1‖ ^ 2 * ‖p2‖ ^ 2 + 2 * z * x * y -
        ‖p0‖ ^ 2 * x ^ 2 - ‖p1‖ ^ 2 * y ^ 2 - ‖p2‖ ^ 2 * z ^ 2 := by
    dsimp [x, y, z]
    rw [hexp (cross3 p0 p1) p2, hexp p1 p2, hexp p2 p0, hexp p0 p1, hn_sq p0, hn_sq p1, hn_sq p2]
    dsimp [cross3]; ring
  have hgram : ‖w‖ ^ 2 - ⟪cross3 p0 p1, p2⟫ ^ 2 = s0 * s1 * s2 / 4 := by
    have h1 : 4 * (‖w‖ ^ 2 - ⟪cross3 p0 p1, p2⟫ ^ 2) = s0 * s1 * s2 := by
      have hw4 := harea4
      rw [hgram_all, hp0, hp1, hp2]
      rw [hs0_eq, hs1_eq, hs2_eq] at hw4 ⊢
      linarith only [hw4, show 2 * (2 - 2 * x) * (2 - 2 * y) + 2 * (2 - 2 * y) * (2 - 2 * z) +
          2 * (2 - 2 * z) * (2 - 2 * x) - (2 - 2 * x) ^ 2 - (2 - 2 * y) ^ 2 - (2 - 2 * z) ^ 2 -
          4 * (1 ^ 2 * 1 ^ 2 * 1 ^ 2 + 2 * z * x * y - 1 ^ 2 * x ^ 2 - 1 ^ 2 * y ^ 2 -
            1 ^ 2 * z ^ 2) = (2 - 2 * x) * (2 - 2 * y) * (2 - 2 * z) by ring]
    linarith only [h1]
  have hac0 := hori_ac t 1 2 0 (by decide) (by decide) (by decide)
  have hac1 := hori_ac t 2 0 1 (by decide) (by decide) (by decide)
  have hac2 := hori_ac t 0 1 2 (by decide) (by decide) (by decide)
  have hac0_pos : 0 < ⟪p1 - p0, p2 - p0⟫ := hac0.2.2.1
  have hac1_pos : 0 < ⟪p2 - p1, p0 - p1⟫ := hac1.2.2.1
  have hac2_pos : 0 < ⟪p0 - p2, p1 - p2⟫ := hac2.2.2.1
  have htri0 : s0 ≤ s1 + s2 := by
    have h := norm_sub_sq_real (p1 - p0) (p2 - p0)
    rw [show (p1 - p0) - (p2 - p0) = p1 - p2 by abel, norm_sub_rev p1 p0] at h
    dsimp only [s0, s1, s2]; linarith only [h, hac0_pos]
  have htri1 : s1 ≤ s2 + s0 := by
    have h := norm_sub_sq_real (p2 - p1) (p0 - p1)
    rw [show (p2 - p1) - (p0 - p1) = p2 - p0 by abel, norm_sub_rev p2 p1] at h
    dsimp only [s0, s1, s2]; linarith only [h, hac1_pos]
  have htri2 : s2 ≤ s0 + s1 := by
    have h := norm_sub_sq_real (p0 - p2) (p1 - p2)
    rw [show (p0 - p2) - (p1 - p2) = p0 - p1 by abel, norm_sub_rev p0 p2] at h
    dsimp only [s0, s1, s2]; linarith only [h, hac2_pos]
  have hub0 : s0 ≤ 4 * octSMax k ^ 2 := by
    have hle : ‖p1 - p2‖ ≤ 2 * octSMax k := by
      have h := hac0.2.2.2.2; change _ ≤ _ at h; linarith only [h]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [s0]; linarith only [hsq, show (2 * octSMax k) ^ 2 = 4 * octSMax k ^ 2 by ring]
  have hub1 : s1 ≤ 4 * octSMax k ^ 2 := by
    have hle : ‖p2 - p0‖ ≤ 2 * octSMax k := by
      have h := hac1.2.2.2.2; change _ ≤ _ at h; linarith only [h]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [s1]; linarith only [hsq, show (2 * octSMax k) ^ 2 = 4 * octSMax k ^ 2 by ring]
  have hub2 : s2 ≤ 4 * octSMax k ^ 2 := by
    have hle : ‖p0 - p1‖ ≤ 2 * octSMax k := by
      have h := hac2.2.2.2.2; change _ ≤ _ at h; linarith only [h]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [s2]; linarith only [hsq, show (2 * octSMax k) ^ 2 = 4 * octSMax k ^ 2 by ring]
  have h3_ineq : (3 - 4 * octSMax k ^ 2) * ‖w‖ ^ 2 ≤ 3 * ⟪cross3 p0 p1, p2⟫ ^ 2 := by
    set D2 := ⟪cross3 p0 p1, p2⟫ ^ 2
    set W2 := ‖w‖ ^ 2
    have hW2_nn : 0 ≤ W2 := sq_nonneg ‖w‖
    change (3 - 4 * octSMax k ^ 2) * W2 ≤ 3 * D2
    by_cases h01 : s0 ≤ s1 <;> by_cases h12 : s1 ≤ s2
    · have h := @v7_acute_circumradius_gram_ineq s0 s1 s2 D2 W2 (h01.trans h12) h12 htri2
        hgram harea4
      nlinarith only [h, hub2, hW2_nn]
    · by_cases h02 : s2 ≤ s1
      · have h := @v7_acute_circumradius_gram_ineq s2 s0 s1 D2 W2 h02 h01 htri1
          (by linarith only [hgram, show s2 * s0 * s1 = s0 * s1 * s2 by ring])
          (by linarith only [harea4])
        nlinarith only [h, hub1, hW2_nn]
      · linarith only [h12, h02]
    · by_cases h02 : s0 ≤ s2
      · have h := @v7_acute_circumradius_gram_ineq s0 s1 s2 D2 W2 h02 (by linarith only [h12]) htri2
          hgram harea4
        nlinarith only [h, hub2, hW2_nn]
      · have h := @v7_acute_circumradius_gram_ineq s1 s2 s0 D2 W2 (by linarith only [h01])
          (by linarith only [h02]) htri0
          (by linarith only [hgram, show s1 * s2 * s0 = s0 * s1 * s2 by ring])
          (by linarith only [harea4])
        nlinarith only [h, hub0, hW2_nn]
    · have h := @v7_acute_circumradius_gram_ineq s1 s2 s0 D2 W2 (by linarith only [h01])
        (by linarith only [h01, h12]) htri0
        (by linarith only [hgram, show s1 * s2 * s0 = s0 * s1 * s2 by ring])
        (by linarith only [harea4])
      nlinarith only [h, hub0, hW2_nn]
  rw [hinv_N]
  have hsq_le : octInballRadius k ^ 2 ≤ (⟪cross3 p0 p1, p2⟫ / ‖w‖) ^ 2 := by
    dsimp [octInballRadius]
    rw [Real.sq_sqrt (by linarith only [hS_sq_lt]), div_pow, le_div_iff₀ (sq_pos_of_pos hw_pos)]
    linarith only [h3_ineq]
  exact le_of_sq_le_sq hsq_le (div_nonneg hdet.le hw_pos.le)

-- tier: T2
theorem octNormal_props_and_strict_wall (k : ℕ) :
    let n := 2 ^ k
    0 < octInballRadius k ∧ octInballRadius k ≤ 1 ∧
    (∀ (t : OctSubTri n) (i : Fin 3),
      ⟪geodesicOctNormal k t, geodesicOctPos k (octOriTri k t i)⟫ = 1) ∧
    (∀ (t : OctSubTri n) (v : OctSubVert n),
      (∀ i : Fin 3, octOriTri k t i ≠ v) → ⟪geodesicOctNormal k t, geodesicOctPos k v⟫ < 1) ∧
    (∀ t : OctSubTri n,
      eucCross3 (geodesicOctPos k (octOriTri k t 1) - geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 2) - geodesicOctPos k (octOriTri k t 0)) ≠ 0) ∧
    (∀ t : OctSubTri n, octInballRadius k ≤ ‖geodesicOctNormal k t‖⁻¹) := by
  dsimp only
  set n := 2 ^ k
  obtain ⟨hinball_pos, hinball_le1, hin_on_tri, hcross_ne, hinball_supp⟩ :=
    octNormal_inball_and_cross k
  obtain ⟨hdet_pos, hori_inj, _, hori_surj, _, hori_ac, hori_cov, hori_fan, hori_edge_uniq⟩ :=
    octOriTri_mesh_props k
  obtain ⟨htwin_inv, _, _, htwin_src, htwin_dst⟩ := octTwin_props k
  have hpos_norm := (geodesicOctPos_norm_and_tri k).1
  let octCone (t : OctSubTri n) : Set (Euc 3) :=
    {x : Euc 3 | ∀ s : Fin 3,
      0 ≤ ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
        (geodesicOctPos k (octOriTri k t (prevFin3 s))), x⟫}
  let octGauge (x : Euc 3) : ℝ :=
    ⟪geodesicOctNormal k (Classical.choose (hori_cov x)), x⟫
  have hcyc_pos : ∀ (t : OctSubTri n) (s : Fin 3),
      0 < ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
        (geodesicOctPos k (octOriTri k t (prevFin3 s))),
        geodesicOctPos k (octOriTri k t s)⟫ := fun t s ↦ by
    have h0 := hdet_pos t
    have hc := cross3_cramer_and_wallJump (geodesicOctPos k (octOriTri k t 0))
      (geodesicOctPos k (octOriTri k t 1)) (geodesicOctPos k (octOriTri k t 2)) 0
    fin_cases s
    · simpa [nextFin3, prevFin3] using hc.2.2.2.1.symm ▸ h0
    · simpa [nextFin3, prevFin3] using hc.2.2.2.2.1.symm ▸ h0
    · simpa [nextFin3, prevFin3] using h0
  have hcramer_tri : ∀ (t : OctSubTri n) (x : Euc 3),
      let det := ⟪cross3 (geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 1)), geodesicOctPos k (octOriTri k t 2)⟫
      let coord : Fin 3 → ℝ := fun s ↦
        ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))), x⟫ / det
      x = (∑ s : Fin 3, coord s • geodesicOctPos k (octOriTri k t s)) ∧
      ⟪geodesicOctNormal k t, x⟫ = ∑ s : Fin 3, coord s ∧
      (∀ β : Fin 3 → ℝ, x = (∑ s : Fin 3, β s • geodesicOctPos k (octOriTri k t s)) →
        (∀ s, β s = coord s) ∧ ⟪geodesicOctNormal k t, x⟫ = ∑ s : Fin 3, β s) := by
    intro t x
    set p0 := geodesicOctPos k (octOriTri k t 0)
    set p1 := geodesicOctPos k (octOriTri k t 1)
    set p2 := geodesicOctPos k (octOriTri k t 2)
    have hd_pos := hdet_pos t
    obtain ⟨hx_exp, _, _, _, hw_lin, _⟩ :=
      (cross3_cramer_and_wallJump p0 p1 p2 x).2.2.2.2.2 hd_pos.ne'
    have hx_sum : x = ∑ s : Fin 3,
        (⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))), x⟫ /
          ⟪cross3 p0 p1, p2⟫) • geodesicOctPos k (octOriTri k t s) := by
      rw [Fin.sum_univ_three]
      simpa only [nextFin3, prevFin3, p0, p1, p2, add_assoc] using hx_exp
    have hw_sum : ⟪geodesicOctNormal k t, x⟫ = ∑ s : Fin 3,
        ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))), x⟫ / ⟪cross3 p0 p1, p2⟫ := by
      conv_lhs => rw [hx_exp]
      dsimp only [geodesicOctNormal]; rw [hw_lin, Fin.sum_univ_three]
      dsimp only [nextFin3, prevFin3]
    refine ⟨hx_sum, hw_sum, fun β hβ ↦ ?_⟩
    have hcoord_eq : ∀ s : Fin 3, β s =
        ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))), x⟫ / ⟪cross3 p0 p1, p2⟫ := fun s ↦ by
      set n_s := cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
        (geodesicOctPos k (octOriTri k t (prevFin3 s)))
      have hn_next : ⟪n_s, geodesicOctPos k (octOriTri k t (nextFin3 s))⟫ = 0 :=
        (cross3_cramer_and_wallJump _ _ (geodesicOctPos k (octOriTri k t s)) x).1
      have hn_prev : ⟪n_s, geodesicOctPos k (octOriTri k t (prevFin3 s))⟫ = 0 :=
        (cross3_cramer_and_wallJump _ _ (geodesicOctPos k (octOriTri k t s)) x).2.1
      have hn_self : ⟪n_s, geodesicOctPos k (octOriTri k t s)⟫ = ⟪cross3 p0 p1, p2⟫ := by
        obtain ⟨_, _, _, h4, h5, _⟩ := cross3_cramer_and_wallJump p0 p1 p2 x
        rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) s with rfl | rfl | rfl
        · exact h4
        · exact h5
        · rfl
      have hin_x : ⟪n_s, x⟫ = β s * ⟪cross3 p0 p1, p2⟫ := by
        rw [hβ, Fin.sum_univ_three, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) s with rfl | rfl | rfl <;>
          (dsimp [nextFin3, prevFin3] at hn_next hn_prev; rw [hn_self, hn_next, hn_prev]; ring)
      rw [hin_x, mul_div_cancel_right₀ _ hd_pos.ne']
    exact ⟨hcoord_eq, hw_sum.trans (Finset.sum_congr rfl fun s _ ↦ (hcoord_eq s).symm)⟩
  have hcone_iff : ∀ (t : OctSubTri n) (x : Euc 3),
      x ∈ octCone t ↔ ∃ α : Fin 3 → ℝ,
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • geodesicOctPos k (octOriTri k t i) := by
    intro t x
    have hd_pos := hdet_pos t
    obtain ⟨hx_sum, _, huniq⟩ := hcramer_tri t x
    refine ⟨fun hx ↦ ⟨_, fun s ↦ div_nonneg (hx s) hd_pos.le, hx_sum⟩, ?_⟩
    rintro ⟨α, hα, hx_eq⟩ s
    have hnn : 0 ≤ α s := hα s
    rw [(huniq α hx_eq).1 s, div_nonneg_iff] at hnn
    exact (hnn.resolve_right fun h ↦ not_le_of_gt hd_pos h.2).1
  have hcomb_normal_eq : ∀ {t₁ t₂ : OctSubTri n} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i, α i • geodesicOctPos k (octOriTri k t₁ i)) =
        (∑ j, β j • geodesicOctPos k (octOriTri k t₂ j)) →
      (∑ i, α i) = (∑ j, β j) := by
    intro t₁ t₂ α β hα hβ heq
    have hmap := hori_fan hα hβ heq
    have hterm : ∀ i : Fin 3, α i • geodesicOctPos k (octOriTri k t₁ i) =
        ∑ j : Fin 3, (if octOriTri k t₁ i = octOriTri k t₂ j then α i else 0) •
          geodesicOctPos k (octOriTri k t₂ j) := fun i ↦ by
      rcases (hα i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · obtain ⟨j, hj⟩ := hmap i hpos
        rw [Finset.sum_eq_single j]
        · simp only [hj.symm, ↓reduceIte]
        · intro j' _ hne
          have hne_v : octOriTri k t₁ i ≠ octOriTri k t₂ j' :=
            fun h ↦ hne (hori_inj t₂ (h.symm.trans hj.symm))
          simp only [hne_v, ↓reduceIte, zero_smul]
        · intro h; exact (h (Finset.mem_univ j)).elim
    have hlhs : (∑ j, β j • geodesicOctPos k (octOriTri k t₂ j)) =
        ∑ j, (∑ i, if octOriTri k t₁ i = octOriTri k t₂ j then α i else 0) •
          geodesicOctPos k (octOriTri k t₂ j) := by
      rw [← heq]; simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    obtain ⟨_, _, huniq₂⟩ := hcramer_tri t₂ (∑ j, β j • geodesicOctPos k (octOriTri k t₂ j))
    have hcoeff : ∀ j : Fin 3,
        (∑ i, if octOriTri k t₁ i = octOriTri k t₂ j then α i else 0) = β j :=
      fun j ↦ ((huniq₂ _ hlhs).1 j).trans ((huniq₂ β rfl).1 j).symm
    calc ∑ i, α i
        = ∑ i, ∑ j, if octOriTri k t₁ i = octOriTri k t₂ j then α i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases (hα i).eq_or_lt with h0 | hpos
          · simp [← h0]
          · obtain ⟨j, hj⟩ := hmap i hpos
            rw [Finset.sum_eq_single j]
            · simp only [hj.symm, ↓reduceIte]
            · intro j' _ hne
              have hne_v : octOriTri k t₁ i ≠ octOriTri k t₂ j' :=
                fun h ↦ hne (hori_inj t₂ (h.symm.trans hj.symm))
              simp only [hne_v, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ j)).elim
      _ = ∑ j, ∑ i, if octOriTri k t₁ i = octOriTri k t₂ j then α i else 0 := Finset.sum_comm
      _ = ∑ j, β j := Finset.sum_congr rfl fun j _ ↦ hcoeff j
  have hgauge_on_cone : ∀ (t : OctSubTri n) (x : Euc 3),
      x ∈ octCone t → octGauge x = ⟪geodesicOctNormal k t, x⟫ := by
    intro t x hx
    obtain ⟨β, hβ, hx_β⟩ := (hcone_iff t x).mp hx
    set t₀ := Classical.choose (hori_cov x)
    obtain ⟨α, hα, hx_α⟩ := Classical.choose_spec (hori_cov x)
    exact ((hcramer_tri t₀ x).2.2 α hx_α).2.trans
      ((hcomb_normal_eq hα hβ (hx_α.symm.trans hx_β)).trans ((hcramer_tri t x).2.2 β hx_β).2.symm)
  have hisClosed_cone : ∀ t : OctSubTri n, IsClosed (octCone t) := fun t ↦ by
    dsimp [octCone]; rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦
      isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hcone_univ : (⋃ t : OctSubTri n, octCone t) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, α, hα, hx⟩ := hori_cov x
    exact ⟨t, (hcone_iff t x).mpr ⟨α, hα, hx⟩⟩
  have hcont_gauge : Continuous octGauge := by
    rw [continuous_iff_isClosed]; intro C hC
    have hpre_eq : octGauge ⁻¹' C =
        ⋃ t : OctSubTri n, octCone t ∩ ((fun x : Euc 3 ↦ ⟪geodesicOctNormal k t, x⟫) ⁻¹' C) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hxC ↦ ?_, fun ⟨t, hxt, hxtC⟩ ↦ by rwa [hgauge_on_cone t x hxt]⟩
      obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ x)
      exact ⟨t, hxt, (hgauge_on_cone t x hxt) ▸ hxC⟩
    rw [hpre_eq]
    exact isClosed_iUnion_of_finite fun t ↦
      (hisClosed_cone t).inter (hC.preimage (continuous_const.inner continuous_id))
  have hgauge_vert : ∀ v : OctSubVert n, octGauge (geodesicOctPos k v) = 1 := fun v ↦ by
    obtain ⟨t, i, rfl⟩ := hori_surj v
    let α : Fin 3 → ℝ := fun j ↦ if j = i then 1 else 0
    have hsum : (∑ j : Fin 3, α j • geodesicOctPos k (octOriTri k t j)) =
        geodesicOctPos k (octOriTri k t i) := by
      rw [Finset.sum_eq_single i]; · simp [α]
      · intro j _ hji; simp [α, hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hmem : geodesicOctPos k (octOriTri k t i) ∈ octCone t :=
      (hcone_iff t _).mpr ⟨α, fun j ↦ by dsimp [α]; split_ifs <;> norm_num, hsum.symm⟩
    rw [hgauge_on_cone t _ hmem, ((hcramer_tri t _).2.2 α hsum.symm).2]; simp [α]
  have hgauge_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ x : Euc 3, octGauge (c • x) = c * octGauge x := by
    intro c hc x
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ x)
    have hcx : c • x ∈ octCone t := fun s ↦ by rw [inner_smul_right]; exact mul_nonneg hc (hxt s)
    rw [hgauge_on_cone t (c • x) hcx, hgauge_on_cone t x hxt, inner_smul_right]
  have hwall_lt : ∀ s : OctSubTri n × Fin 3,
      ⟪geodesicOctNormal k s.1,
        geodesicOctPos k (octOriTri k (octTwin k s).1 (octTwin k s).2)⟫ < 1 := by
    rintro ⟨t, s⟩
    set v_opp := geodesicOctPos k (octOriTri k (octTwin k (t, s)).1 (octTwin k (t, s)).2)
    set p_n := geodesicOctPos k (octOriTri k t (nextFin3 s))
    set p_p := geodesicOctPos k (octOriTri k t (prevFin3 s))
    set p_s := geodesicOctPos k (octOriTri k t s)
    have hdet_s : 0 < ⟪cross3 p_n p_p, p_s⟫ := hcyc_pos t s
    have hopp_neg : ⟪cross3 p_n p_p, v_opp⟫ < 0 := by
      have hpos_tw := hcyc_pos (octTwin k (t, s)).1 (octTwin k (t, s)).2
      rw [htwin_src (t, s), htwin_dst (t, s)] at hpos_tw
      have hanti := (cross3_cramer_and_wallJump p_n p_p 0 0).2.2.1
      dsimp [p_n, p_p] at hanti ⊢; rw [hanti, inner_neg_left] at hpos_tw; linarith
    have hac_t : 0 < ⟪p_n - p_s, p_p - p_s⟫ :=
      (hori_ac t (nextFin3 s) (prevFin3 s) s
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) s)
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) s)
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s)).2.2.1
    have hac_opp : 0 < ⟪p_n - v_opp, p_p - v_opp⟫ := by
      have hp_n_eq : p_n = geodesicOctPos k
          (octOriTri k (octTwin k (t, s)).1 (prevFin3 (octTwin k (t, s)).2)) :=
        congrArg (geodesicOctPos k) (htwin_dst (t, s)).symm
      have hp_p_eq : p_p = geodesicOctPos k
          (octOriTri k (octTwin k (t, s)).1 (nextFin3 (octTwin k (t, s)).2)) :=
        congrArg (geodesicOctPos k) (htwin_src (t, s)).symm
      rw [hp_n_eq, hp_p_eq]
      exact (hori_ac (octTwin k (t, s)).1 _ _ (octTwin k (t, s)).2
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) _)
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) _)
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ nextFin3 x) _)).2.2.1
    have hlt_cyc := ((cross3_cramer_and_wallJump p_n p_p p_s v_opp).2.2.2.2.2 hdet_s.ne').2.2.2.2.2
      (hpos_norm _) (hpos_norm _) (hpos_norm _) (hpos_norm _) hdet_s hopp_neg hac_t hac_opp
    have hw_eq : faceNormalVec3 p_n p_p p_s = geodesicOctNormal k t := by
      apply ext_inner_right ℝ; intro z
      obtain ⟨hz_exp, _, _, _, hw_lin_t, _⟩ :=
        (cross3_cramer_and_wallJump (geodesicOctPos k (octOriTri k t 0))
          (geodesicOctPos k (octOriTri k t 1)) (geodesicOctPos k (octOriTri k t 2)) z).2.2.2.2.2
          (hdet_pos t).ne'
      obtain ⟨_, hw_n, hw_p, hw_s, _, _⟩ :=
        (cross3_cramer_and_wallJump p_n p_p p_s z).2.2.2.2.2 hdet_s.ne'
      conv_lhs => rw [hz_exp]
      conv_rhs => rw [hz_exp]
      dsimp only [geodesicOctNormal]
      rw [hw_lin_t, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl <;>
        (dsimp [p_n, p_p, p_s, nextFin3, prevFin3] at hw_n hw_p hw_s ⊢;
         rw [hw_n, hw_p, hw_s]; ring)
    rwa [← hw_eq]
  have htwo_verts_tri : ∀ (t : OctSubTri n) (s : Fin 3) (t'' : OctSubTri n),
      (∃ j₁, octOriTri k t'' j₁ = octOriTri k t (nextFin3 s)) →
      (∃ j₂, octOriTri k t'' j₂ = octOriTri k t (prevFin3 s)) →
      t'' = t ∨ t'' = (octTwin k (t, s)).1 := by
    rintro t s t'' ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hnp : nextFin3 s ≠ prevFin3 s := (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hnp (hori_inj t (hj₁.symm.trans (h ▸ hj₂)))
    obtain ⟨s'', hor⟩ : ∃ s'' : Fin 3,
        (j₁ = nextFin3 s'' ∧ j₂ = prevFin3 s'') ∨ (j₁ = prevFin3 s'' ∧ j₂ = nextFin3 s'') :=
      (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s'' : Fin 3,
        (x = nextFin3 s'' ∧ y = prevFin3 s'') ∨ (x = prevFin3 s'' ∧ y = nextFin3 s''))
        j₁ j₂ hj_ne
    rcases hor with ⟨hn_s, hp_s⟩ | ⟨hn_s, hp_s⟩
    · exact Or.inl (congrArg Prod.fst (hori_edge_uniq (t'', s'') (t, s)
        (hn_s ▸ hj₁) (hp_s ▸ hj₂)))
    · refine Or.inr (congrArg Prod.fst (hori_edge_uniq (t'', s'') (octTwin k (t, s)) ?_ ?_))
      · rw [htwin_src]; exact hp_s ▸ hj₂
      · rw [htwin_dst]; exact hn_s ▸ hj₁
  have hmax_adj : ∀ (s : OctSubTri n × Fin 3) (z : Euc 3),
      z ∈ octCone s.1 ∪ octCone (octTwin k s).1 →
      octGauge z = max ⟪geodesicOctNormal k s.1, z⟫ ⟪geodesicOctNormal k (octTwin k s).1, z⟫ := by
    intro s z hz
    have hdom : ∀ (u : OctSubTri n × Fin 3) (w : Euc 3),
        w ∈ octCone u.1 →
          ⟪geodesicOctNormal k (octTwin k u).1, w⟫ ≤ ⟪geodesicOctNormal k u.1, w⟫ := by
      rintro ⟨t, a⟩ w hw
      obtain ⟨α, hα, rfl⟩ := (hcone_iff t w).mp hw
      rw [((hcramer_tri t _).2.2 α rfl).2, inner_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [inner_smul_right]
      have hle1 : ⟪geodesicOctNormal k (octTwin k (t, a)).1,
          geodesicOctPos k (octOriTri k t i)⟫ ≤ 1 := by
        by_cases hia : i = a
        · subst hia
          have hlt := hwall_lt (octTwin k (t, i)); rw [htwin_inv] at hlt; exact hlt.le
        · rcases (by decide : ∀ x y : Fin 3, x ≠ y → x = nextFin3 y ∨ x = prevFin3 y) i a hia with
            rfl | rfl
          · rw [← htwin_dst (t, a), hin_on_tri]
          · rw [← htwin_src (t, a), hin_on_tri]
      exact mul_le_of_le_one_right (hα i) hle1
    rcases hz with hz1 | hz2
    · rw [hgauge_on_cone s.1 z hz1, max_eq_left (hdom s z hz1)]
    · have h := hdom (octTwin k s) z hz2; rw [htwin_inv s] at h
      rw [hgauge_on_cone (octTwin k s).1 z hz2, max_eq_right h]
  have hloc_convex : ∀ y : Euc 3,
      (∀ (v : OctSubVert n) (c : ℝ), y ≠ c • geodesicOctPos k v) →
      ∃ r : ℝ, 0 < r ∧ ∀ z₁ ∈ Metric.ball y r, ∀ z₂ ∈ Metric.ball y r,
        octGauge ((1 / 2 : ℝ) • (z₁ + z₂)) ≤ (octGauge z₁ + octGauge z₂) / 2 := by
    intro y hy_noline
    obtain ⟨t, α, hα, hy_eq⟩ := hori_cov y
    by_cases hall_pos : ∀ i : Fin 3, 0 < α i
    · let U : Set (Euc 3) := {z : Euc 3 | ∀ s : Fin 3,
        0 < ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
          (geodesicOctPos k (octOriTri k t (prevFin3 s))), z⟫}
      have hU_open : IsOpen U := by
        dsimp only [U]; rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun s ↦
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have hy_U : y ∈ U := fun s ↦ by
        have hpos := hall_pos s
        rw [((hcramer_tri t y).2.2 α hy_eq).1 s] at hpos
        exact ((div_pos_iff.mp hpos).resolve_right
          fun h ↦ not_le_of_gt (hdet_pos t) h.2.le).1
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hy_U
      refine ⟨r, hr_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hmid_b : (1 / 2 : ℝ) • (z₁ + z₂) ∈ Metric.ball y r := by
        rw [smul_add]; exact (convex_ball y r) hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      rw [hgauge_on_cone t _ (fun s ↦ (hball hmid_b s).le),
        hgauge_on_cone t z₁ (fun s ↦ (hball hz₁ s).le),
        hgauge_on_cone t z₂ (fun s ↦ (hball hz₂ s).le), inner_smul_right, inner_add_right]
      ring_nf; exact le_rfl
    · push Not at hall_pos
      obtain ⟨s, hs_le⟩ := hall_pos
      have hs0 : α s = 0 := le_antisymm hs_le (hα s)
      have hnp_pos : 0 < α (nextFin3 s) ∧ 0 < α (prevFin3 s) := by
        refine ⟨?_, ?_⟩ <;> by_contra hle
        · have hn0 : α (nextFin3 s) = 0 := le_antisymm (not_lt.mp hle) (hα _)
          have hy_s : y = α (prevFin3 s) • geodesicOctPos k (octOriTri k t (prevFin3 s)) := by
            rw [hy_eq, Fin.sum_univ_three]
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl <;>
              (dsimp [nextFin3, prevFin3] at hn0 ⊢; simp [hs0, hn0])
          exact hy_noline _ _ hy_s
        · have hp0 : α (prevFin3 s) = 0 := le_antisymm (not_lt.mp hle) (hα _)
          have hy_s : y = α (nextFin3 s) • geodesicOctPos k (octOriTri k t (nextFin3 s)) := by
            rw [hy_eq, Fin.sum_univ_three]
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl <;>
              (dsimp [nextFin3, prevFin3] at hp0 ⊢; simp [hs0, hp0])
          exact hy_noline _ _ hy_s
      set t' := (octTwin k (t, s)).1
      let K_bad : Set (Euc 3) := ⋃ t'' ∈ (Finset.univ.filter fun u : OctSubTri n ↦ u ≠ t ∧ u ≠ t'),
        octCone t''
      have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun u _ ↦ hisClosed_cone u
      have hy_not_bad : y ∉ K_bad := by
        intro hy_mem
        obtain ⟨t'', ht''_f, hy_c⟩ := Set.mem_iUnion₂.mp hy_mem
        obtain ⟨β, hβ, hy_β⟩ := (hcone_iff t'' y).mp hy_c
        have hmap := hori_fan hα hβ (hy_eq.symm.trans hy_β)
        have hne_pair := (Finset.mem_filter.mp ht''_f).2
        rcases htwo_verts_tri t s t'' (hmap _ hnp_pos.1) (hmap _ hnp_pos.2) with rfl | rfl
        · exact hne_pair.1 rfl
        · exact hne_pair.2 rfl
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl y hy_not_bad
      have hsub_u : ∀ z ∈ Metric.ball y r, z ∈ octCone t ∪ octCone t' := fun z hz ↦ by
        obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ z)
        by_cases hut : u = t; · exact Or.inl (hut ▸ hzu)
        by_cases hut' : u = t'; · exact Or.inr (hut' ▸ hzu)
        exact (hball hz (Set.mem_iUnion₂.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hut, hut'⟩, hzu⟩)).elim
      refine ⟨r, hr_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hmid_b : (1 / 2 : ℝ) • (z₁ + z₂) ∈ Metric.ball y r := by
        rw [smul_add]; exact (convex_ball y r) hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      rw [hmax_adj (t, s) _ (hsub_u _ hmid_b), hmax_adj (t, s) z₁ (hsub_u z₁ hz₁),
        hmax_adj (t, s) z₂ (hsub_u z₂ hz₂)]
      refine max_le ?_ ?_
      · rw [inner_smul_right, inner_add_right]
        linarith [le_max_left ⟪geodesicOctNormal k t, z₁⟫ ⟪geodesicOctNormal k t', z₁⟫,
          le_max_left ⟪geodesicOctNormal k t, z₂⟫ ⟪geodesicOctNormal k t', z₂⟫]
      · rw [inner_smul_right, inner_add_right]
        linarith [le_max_right ⟪geodesicOctNormal k t, z₁⟫ ⟪geodesicOctNormal k t', z₁⟫,
          le_max_right ⟪geodesicOctNormal k t, z₂⟫ ⟪geodesicOctNormal k t', z₂⟫]
  have hmid_global : ∀ x y : Euc 3,
      octGauge ((1 / 2 : ℝ) • (x + y)) ≤ (octGauge x + octGauge y) / 2 := by
    intro x y
    set d := y - x
    obtain ⟨u, z, hu_ortho, huz_ne⟩ := octExists_ortho_and_generic_dir d (geodesicOctPos k)
    set K_b : ℝ := ∑ v ∈ Finset.univ.filter (fun v : OctSubVert n ↦ ⟪u v, x⟫ ≠ 0),
      |⟪u v, z⟫| / |⟪u v, x⟫|
    have hK_nn : 0 ≤ K_b := Finset.sum_nonneg fun _ _ ↦ by positivity
    let εseq : ℕ → ℝ := fun m ↦ (K_b + 1 + (m : ℝ))⁻¹
    have hε_pos : ∀ m : ℕ, 0 < εseq m := fun m ↦ inv_pos.mpr (by positivity)
    have hε_tend : Tendsto εseq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_left _ (K_b + 1) tendsto_natCast_atTop_atTop)
    have hseg_avoid : ∀ (m : ℕ) (t_p : ℝ) (v : OctSubVert n) (c : ℝ),
        (x + εseq m • z) + t_p • d ≠ c • geodesicOctPos k v := by
      intro m t_p v c heq
      have hin := congrArg (fun w : Euc 3 ↦ ⟪u v, w⟫) heq
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        (hu_ortho v).2.1, (hu_ortho v).2.2, mul_zero, add_zero, mul_zero] at hin
      by_cases hux0 : ⟪u v, x⟫ = 0
      · rw [hux0, zero_add] at hin; exact mul_ne_zero (hε_pos m).ne' (huz_ne v) hin
      · have hle_K : |⟪u v, z⟫| / |⟪u v, x⟫| ≤ K_b :=
          Finset.single_le_sum (f := fun w ↦ |⟪u w, z⟫| / |⟪u w, x⟫|)
            (fun _ _ ↦ by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hux0⟩)
        have hux_pos : 0 < |⟪u v, x⟫| := abs_pos.mpr hux0
        have hmul_le : |⟪u v, z⟫| ≤ K_b * |⟪u v, x⟫| := (div_le_iff₀ hux_pos).mp hle_K
        have hlt_abs : εseq m * |⟪u v, z⟫| < |⟪u v, x⟫| := by
          dsimp only [εseq]; rw [inv_mul_lt_iff₀ (by positivity)]
          have hn0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact hmul_le.trans_lt (by nlinarith only [hux_pos, hn0])
        have habs_eq : |⟪u v, x⟫| = εseq m * |⟪u v, z⟫| := by
          have hneg : ⟪u v, x⟫ = -(εseq m * ⟪u v, z⟫) := by linarith
          rw [hneg, abs_neg, abs_mul, abs_of_pos (hε_pos m)]
        linarith
    have hε_ineq : ∀ m : ℕ,
        octGauge ((1 / 2 : ℝ) • ((x + εseq m • z) + (y + εseq m • z))) ≤
          (octGauge (x + εseq m • z) + octGauge (y + εseq m • z)) / 2 := by
      intro m
      set x_m := x + εseq m • z; set y_m := y + εseq m • z
      let φ : ℝ → ℝ := fun t_p ↦ octGauge (x_m + t_p • d)
      have hφ_cont : Continuous φ :=
        hcont_gauge.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hφ_loc : ∀ t_p ∈ Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
          ∀ h : ℝ, 0 < h → h < δ → φ t_p ≤ (φ (t_p - h) + φ (t_p + h)) / 2 := by
        intro t_p _
        obtain ⟨r, hr_pos, hball_conv⟩ := hloc_convex (x_m + t_p • d) (hseg_avoid m t_p)
        set δ := r / (‖d‖ + 1)
        refine ⟨δ, div_pos hr_pos (by positivity), fun h hh_pos hh_lt ↦ ?_⟩
        have hhd_lt : h * ‖d‖ < r := by
          have h1 : h * (‖d‖ + 1) < r := (lt_div_iff₀ (by positivity)).mp hh_lt
          nlinarith only [h1, hh_pos, norm_nonneg d]
        have hm_b : x_m + (t_p - h) • d ∈ Metric.ball (x_m + t_p • d) r := by
          rw [Metric.mem_ball, dist_eq_norm,
            show (x_m + (t_p - h) • d) - (x_m + t_p • d) = (-h) • d by module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos]
          exact hhd_lt
        have hp_b : x_m + (t_p + h) • d ∈ Metric.ball (x_m + t_p • d) r := by
          rw [Metric.mem_ball, dist_eq_norm,
            show (x_m + (t_p + h) • d) - (x_m + t_p • d) = h • d by module,
            norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
          exact hhd_lt
        have hineq := hball_conv _ hm_b _ hp_b
        rwa [show (1 / 2 : ℝ) • ((x_m + (t_p - h) • d) + (x_m + (t_p + h) • d)) =
          x_m + t_p • d by module] at hineq
      have hres := octMidpoint_le_of_local_midpoint_convex hφ_cont.continuousOn hφ_loc
      dsimp only [φ] at hres
      rwa [show x_m + (0 : ℝ) • d = x_m by simp,
        show x_m + (1 : ℝ) • d = y_m by dsimp [x_m, y_m, d]; module,
        show x_m + (1 / 2 : ℝ) • d = (1 / 2 : ℝ) • (x_m + y_m) by dsimp [x_m, y_m, d]; module]
        at hres
    have htend_x : Tendsto (fun m ↦ x + εseq m • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_tend.smul_const z)
    have htend_y : Tendsto (fun m ↦ y + εseq m • z) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (hε_tend.smul_const z)
    exact le_of_tendsto_of_tendsto
      (hcont_gauge.continuousAt.tendsto.comp ((htend_x.add htend_y).const_smul (1 / 2 : ℝ)))
      (((hcont_gauge.continuousAt.tendsto.comp htend_x).add
        (hcont_gauge.continuousAt.tendsto.comp htend_y)).div_const 2)
      (Filter.Eventually.of_forall hε_ineq)
  have hsublin : ∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      octGauge (a • x + b • y) ≤ a * octGauge x + b * octGauge y := by
    intro x y a b ha hb
    calc octGauge (a • x + b • y)
        = octGauge ((2 : ℝ) • ((1 / 2 : ℝ) • (a • x + b • y))) :=
          congrArg _ (by module)
      _ = 2 * octGauge ((1 / 2 : ℝ) • (a • x + b • y)) := hgauge_smul zero_le_two _
      _ ≤ 2 * ((octGauge (a • x) + octGauge (b • y)) / 2) :=
          mul_le_mul_of_nonneg_left (hmid_global (a • x) (b • y)) zero_le_two
      _ = a * octGauge x + b * octGauge y := by rw [hgauge_smul ha x, hgauge_smul hb y]; ring
  have hnormal_le_gauge : ∀ (t : OctSubTri n) (x : Euc 3),
      ⟪geodesicOctNormal k t, x⟫ ≤ octGauge x := by
    intro t x
    let x₀ : Euc 3 := ∑ i : Fin 3, (1 : ℝ) • geodesicOctPos k (octOriTri k t i)
    let U : Set (Euc 3) := {z : Euc 3 | ∀ s : Fin 3,
      0 < ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
        (geodesicOctPos k (octOriTri k t (prevFin3 s))), z⟫}
    have hU_open : IsOpen U := by
      dsimp only [U]; rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun s ↦
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hx₀_U : x₀ ∈ U := fun s ↦ by
      have h1_pos : (0 : ℝ) < 1 := one_pos
      rw [((hcramer_tri t x₀).2.2 (fun _ ↦ 1) rfl).1 s] at h1_pos
      exact ((div_pos_iff.mp h1_pos).resolve_right fun h ↦ not_le_of_gt (hdet_pos t) h.2.le).1
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
    set δ := min (1 / 2) (r / (2 * (‖x - x₀‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hz_ball : (1 - δ) • x₀ + δ • x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - δ) • x₀ + δ • x) - x₀ = δ • (x - x₀) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have h1 : δ * ‖x - x₀‖ ≤ (r / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      have h2 : (r / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) = r / 2 := by
        field_simp [(show 0 < ‖x - x₀‖ + 1 by positivity).ne']
      linarith
    have hconv_ineq := hsublin x₀ x (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le
    rw [hgauge_on_cone t _ (fun s ↦ (hball hz_ball s).le), inner_add_right, inner_smul_right,
      inner_smul_right, hgauge_on_cone t x₀ (fun s ↦ (hx₀_U s).le)] at hconv_ineq
    exact le_of_mul_le_mul_left
      (by linarith : δ * ⟪geodesicOctNormal k t, x⟫ ≤ δ * octGauge x) hδ_pos
  refine ⟨hinball_pos, hinball_le1, hin_on_tri, fun t v hv_not ↦ ?_, hcross_ne, hinball_supp⟩
  have hle1 : ⟪geodesicOctNormal k t, geodesicOctPos k v⟫ ≤ 1 :=
    (hnormal_le_gauge t (geodesicOctPos k v)).trans_eq (hgauge_vert v)
  refine lt_of_le_of_ne hle1 fun heq1 ↦ ?_
  obtain ⟨hxv_sum, _, _⟩ := hcramer_tri t (geodesicOctPos k v)
  set c : Fin 3 → ℝ := fun s ↦
    ⟪cross3 (geodesicOctPos k (octOriTri k t (nextFin3 s)))
      (geodesicOctPos k (octOriTri k t (prevFin3 s))), geodesicOctPos k v⟫ /
      ⟪cross3 (geodesicOctPos k (octOriTri k t 0))
        (geodesicOctPos k (octOriTri k t 1)), geodesicOctPos k (octOriTri k t 2)⟫
  have hex_neg : ∃ s₀ : Fin 3, c s₀ < 0 := by
    by_contra hall_nn; push Not at hall_nn
    obtain ⟨t_v, i_v, hv_eq⟩ := hori_surj v
    let β_v : Fin 3 → ℝ := fun j ↦ if j = i_v then 1 else 0
    have hβ_sum : (∑ j, β_v j • geodesicOctPos k (octOriTri k t_v j)) = geodesicOctPos k v := by
      rw [Finset.sum_eq_single i_v]; · simp [β_v, hv_eq]
      · intro j _ hne; simp [β_v, hne]
      · intro h; exact (h (Finset.mem_univ i_v)).elim
    obtain ⟨j_t, hj_t⟩ := hori_fan (fun j ↦ by dsimp [β_v]; split_ifs <;> norm_num) hall_nn
      (hβ_sum.trans hxv_sum) i_v (by simp [β_v])
    exact hv_not j_t (hj_t.trans hv_eq)
  obtain ⟨s₀, hcs₀_neg⟩ := hex_neg
  let a : Fin 3 → ℝ := fun i ↦ if i = s₀ then 1 else 1 + 2 * |c i| / (-c s₀)
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by
    dsimp [a]; split_ifs; · exact one_pos
    · have : 0 < -c s₀ := neg_pos.mpr hcs₀_neg; positivity
  let x₀' : Euc 3 := ∑ i : Fin 3, a i • geodesicOctPos k (octOriTri k t i)
  set lam₀ : ℝ := 1 / (1 - c s₀)
  have h1mc_pos : 1 < 1 - c s₀ := by linarith
  have hlam₀_pos : 0 < lam₀ := div_pos one_pos (by linarith)
  have hlam₀_lt1 : lam₀ < 1 := (div_lt_one (by linarith)).mpr h1mc_pos
  let b : Fin 3 → ℝ := fun i ↦ (1 - lam₀) * a i + lam₀ * c i
  have hbs₀ : b s₀ = 0 := by
    dsimp [b, a, lam₀]; simp only [↓reduceIte]; field_simp [(show 1 - c s₀ ≠ 0 by linarith)]; ring
  set z₀ : Euc 3 := (1 - lam₀) • x₀' + lam₀ • geodesicOctPos k v
  have hz₀_sum : z₀ = ∑ i : Fin 3, b i • geodesicOctPos k (octOriTri k t i) := by
    dsimp only [z₀, x₀', b]; conv_lhs => rw [hxv_sum]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, ← add_smul]
  set t' := (octTwin k (t, s₀)).1
  have hlt_x₀' : ⟪geodesicOctNormal k t', x₀'⟫ < ⟪geodesicOctNormal k t, x₀'⟫ := by
    dsimp only [x₀']
    rw [inner_sum, inner_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
    · rw [inner_smul_right, inner_smul_right, hin_on_tri t i]
      exact mul_le_mul_of_nonneg_left
        ((hnormal_le_gauge t' _).trans_eq (hgauge_vert _)) (ha_pos i).le
    · rw [inner_smul_right, inner_smul_right, hin_on_tri t s₀]
      have heq_opp : octOriTri k t s₀ =
          octOriTri k (octTwin k (t', (octTwin k (t, s₀)).2)).1
            (octTwin k (t', (octTwin k (t, s₀)).2)).2 := by
        have hinv := htwin_inv (t, s₀)
        dsimp [t'] at hinv ⊢; rw [hinv]
      rw [heq_opp]
      exact mul_lt_mul_of_pos_left (hwall_lt (t', (octTwin k (t, s₀)).2)) (ha_pos s₀)
  have hin_z₀ : ⟪geodesicOctNormal k t', z₀⟫ = ⟪geodesicOctNormal k t, z₀⟫ := by
    rw [hz₀_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = s₀
    · subst hi; simp [hbs₀]
    · rw [inner_smul_right, inner_smul_right, hin_on_tri t i]
      rcases (by decide : ∀ x y : Fin 3, x ≠ y → x = nextFin3 y ∨ x = prevFin3 y) i s₀ hi with
        rfl | rfl
      · rw [← htwin_dst (t, s₀), hin_on_tri]
      · rw [← htwin_src (t, s₀), hin_on_tri]
  have hin_v_gt1 : 1 < ⟪geodesicOctNormal k t', geodesicOctPos k v⟫ := by
    have h1 : (1 - lam₀) * ⟪geodesicOctNormal k t', x₀'⟫ +
        lam₀ * ⟪geodesicOctNormal k t', geodesicOctPos k v⟫ =
        (1 - lam₀) * ⟪geodesicOctNormal k t, x₀'⟫ + lam₀ * 1 := by
      have h := hin_z₀
      dsimp only [z₀] at h
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, heq1] at h
      exact h
    have h2 : (1 - lam₀) * ⟪geodesicOctNormal k t', x₀'⟫ <
        (1 - lam₀) * ⟪geodesicOctNormal k t, x₀'⟫ :=
      mul_lt_mul_of_pos_left hlt_x₀' (sub_pos.mpr hlam₀_lt1)
    nlinarith
  have hle_v : ⟪geodesicOctNormal k t', geodesicOctPos k v⟫ ≤ 1 :=
    (hnormal_le_gauge t' _).trans_eq (hgauge_vert v)
  linarith

-- tier: T2
lemma octAxes_and_interior (k : ℕ) :
    let n := 2 ^ k
    let vXp : OctSubVert n := mkOctVert n (n : ℤ) 0 0 (by simp)
    let vXm : OctSubVert n := mkOctVert n (-(n : ℤ)) 0 0 (by simp)
    geodesicOctPos k vXp = WithLp.toLp 2 ![1, 0, 0] ∧
    geodesicOctPos k vXm = -WithLp.toLp 2 ![1, 0, 0] ∧
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range (geodesicOctPos k))) := by
  dsimp only
  have haxes_grid : ∀ m : ℕ,
      octGridPos m (2 ^ m) 0 = WithLp.toLp 2 ![1, 0, 0] ∧
      octGridPos m 0 (2 ^ m) = WithLp.toLp 2 ![0, 1, 0] ∧
      octGridPos m 0 0 = WithLp.toLp 2 ![0, 0, 1] := by
    intro m; induction m with
    | zero => simp [octGridPos]
    | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [hp]
        change octGridPos (m + 1) (2 * 2 ^ m) (2 * 0) = _
        rw [(octGridPos_succ_eval m (2 ^ m) 0).1]; exact ih.1
      · conv_lhs => rw [hp]
        change octGridPos (m + 1) (2 * 0) (2 * 2 ^ m) = _
        rw [(octGridPos_succ_eval m 0 (2 ^ m)).1]; exact ih.2.1
      · change octGridPos (m + 1) (2 * 0) (2 * 0) = _
        rw [(octGridPos_succ_eval m 0 0).1]; exact ih.2.2
  obtain ⟨hax0, hax1, hax2⟩ := haxes_grid k
  set n := 2 ^ k
  have hn_ne0 : n ≠ 0 := by positivity
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne0
  let vXp : OctSubVert n := mkOctVert n (n : ℤ) 0 0 (by simp)
  let vXm : OctSubVert n := mkOctVert n (-(n : ℤ)) 0 0 (by simp)
  let vYp : OctSubVert n := mkOctVert n 0 (n : ℤ) 0 (by simp)
  let vYm : OctSubVert n := mkOctVert n 0 (-(n : ℤ)) 0 (by simp)
  let vZp : OctSubVert n := mkOctVert n 0 0 (n : ℤ) (by simp)
  let vZm : OctSubVert n := mkOctVert n 0 0 (-(n : ℤ)) (by simp)
  have eval_mk : ∀ (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)),
      geodesicOctPos k (mkOctVert n x y z h) =
        octReflect (decide (0 ≤ x), decide (0 ≤ y), decide (0 ≤ z))
          (octGridPos k x.natAbs y.natAbs) := by
    intro x y z h
    obtain ⟨hx, hy, hz⟩ := octXYZ_mkOctVert_local n x y z h
    simp only [geodesicOctPos, hx, hy, hz]
  have hnat_neg : (-(n : ℤ)).natAbs = n := by simp
  have hneg : ¬ (0 ≤ -(n : ℤ)) := by omega
  have hdec_neg : decide (0 ≤ -(n : ℤ)) = false := decide_eq_false hneg
  have hdec_pos : decide (0 ≤ (n : ℤ)) = true := decide_eq_true hn_pos.le
  have hdec_0 : decide (0 ≤ (0 : ℤ)) = true := rfl
  have hXp : geodesicOctPos k vXp = WithLp.toLp 2 ![1, 0, 0] := by
    rw [eval_mk, Int.natAbs_natCast, Int.natAbs_zero, hdec_pos, hdec_0, hax0]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  have hXm : geodesicOctPos k vXm = -WithLp.toLp 2 ![1, 0, 0] := by
    rw [eval_mk, hnat_neg, Int.natAbs_zero, hdec_neg, hdec_0, hax0]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  have hYp : geodesicOctPos k vYp = WithLp.toLp 2 ![0, 1, 0] := by
    rw [eval_mk, Int.natAbs_zero, Int.natAbs_natCast, hdec_pos, hdec_0, hax1]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  have hYm : geodesicOctPos k vYm = -WithLp.toLp 2 ![0, 1, 0] := by
    rw [eval_mk, Int.natAbs_zero, hnat_neg, hdec_neg, hdec_0, hax1]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  have hZp : geodesicOctPos k vZp = WithLp.toLp 2 ![0, 0, 1] := by
    rw [eval_mk, Int.natAbs_zero, hdec_pos, hdec_0, hax2]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  have hZm : geodesicOctPos k vZm = -WithLp.toLp 2 ![0, 0, 1] := by
    rw [eval_mk, Int.natAbs_zero, hdec_0, hdec_neg, hax2]
    ext r; rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl <;>
      simp [octReflect, octSgnR]
  refine ⟨hXp, hXm, mem_interior.mpr ⟨Metric.ball 0 (1 / 3), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx_abs : ∀ r : Fin 3, |x r| < 1 / 3 := fun r ↦
    (Real.norm_eq_abs (x r) ▸ PiLp.norm_apply_le x r).trans_lt hx
  have hx0 := hx_abs 0; have hx1 := hx_abs 1; have hx2 := hx_abs 2
  set rem : ℝ := 1 - |x 0| - |x 1| - |x 2|
  have hrem_pos : 0 < rem := by dsimp [rem]; linarith
  let pts : Fin 6 → Euc 3 :=
    ![geodesicOctPos k vXp, geodesicOctPos k vXm,
      geodesicOctPos k vYp, geodesicOctPos k vYm,
      geodesicOctPos k vZp, geodesicOctPos k vZm]
  let w : Fin 6 → ℝ :=
    ![max (x 0) 0 + rem / 6, max (-x 0) 0 + rem / 6,
      max (x 1) 0 + rem / 6, max (-x 1) 0 + rem / 6,
      max (x 2) 0 + rem / 6, max (-x 2) 0 + rem / 6]
  have hw_nn : ∀ m ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ w m := fun m _ ↦ by
    dsimp only [w]
    fin_cases m <;> dsimp
    · linarith [le_max_right (x 0) 0]
    · linarith [le_max_right (-x 0) 0]
    · linarith [le_max_right (x 1) 0]
    · linarith [le_max_right (-x 1) 0]
    · linarith [le_max_right (x 2) 0]
    · linarith [le_max_right (-x 2) 0]
  have hmax_add : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| ∧ max t 0 - max (-t) 0 = t := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (by linarith), abs_of_nonneg ht]; exact ⟨by ring, by ring⟩
    · rw [max_eq_right ht.le, max_eq_left (by linarith), abs_of_neg ht]; exact ⟨by ring, by ring⟩
  have hw_sum : ∑ m : Fin 6, w m = 1 := by
    rw [Fin.sum_univ_six]; dsimp [w]
    linarith [(hmax_add (x 0)).1, (hmax_add (x 1)).1, (hmax_add (x 2)).1]
  have hx_eq : ∑ m : Fin 6, w m • pts m = x := by
    rw [Fin.sum_univ_six]; dsimp [pts, w]
    rw [hXp, hXm, hYp, hYm, hZp, hZm]
    ext r
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) r with rfl | rfl | rfl
    · simp; linarith [(hmax_add (x 0)).2]
    · simp; linarith [(hmax_add (x 1)).2]
    · simp; linarith [(hmax_add (x 2)).2]
  rw [← hx_eq]
  exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun m _ ↦ by
    fin_cases m <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩

/-- Streamlined closed triangulation specification of the $k$-th dyadic geodesic octahedron. -/
def octClosedTriData (k : ℕ) : ClosedTriData3 (OctSubVert (2 ^ k)) (OctSubTri (2 ^ k)) where
  vert_nonempty := ⟨mkOctVert (2 ^ k) ((2 ^ k : ℕ) : ℤ) 0 0 (by simp)⟩
  tri_nonempty :=
    ⟨((true, true, true), (⟨0, Nat.pos_of_ne_zero (by positivity)⟩,
      ⟨0, Nat.pos_of_ne_zero (by positivity)⟩))⟩
  pos := geodesicOctPos k
  pos_inj := geodesicOctPos_injective k
  tri := octOriTri k
  tri_inj := (octOriTri_mesh_props k).2.1
  tri_set_inj := (octOriTri_mesh_props k).2.2.1
  vert_surj := (octOriTri_mesh_props k).2.2.2.1
  normal := geodesicOctNormal k
  zero_mem_interior := (octAxes_and_interior k).2.2
  inner_on_tri := (octNormal_props_and_strict_wall k).2.2.1
  inner_lt_off_tri := (octNormal_props_and_strict_wall k).2.2.2.1
  cross_ne_zero := (octNormal_props_and_strict_wall k).2.2.2.2.1
  edge_twin_ne := (octOriTri_mesh_props k).2.2.2.2.1

/-- **Dyadic Geodesic Octahedron (`geodesicOctahedron k`, $O_k$)** in $\mathbb{R}^3$, constructed
by $k$ rounds of spherical midpoint subdivision from the regular octahedron
$\operatorname{conv}(\{\pm e_1, \pm e_2, \pm e_3\})$ (`AlexandrovSpectralPolytopes-V7-2026.tex`
Appendix A & Table 2, `ALERT-5`). -/
def geodesicOctahedron (k : ℕ) : ConvexPolytope 3 :=
  (octClosedTriData k).toSupportTriData3.toPolytope

/-- **Lemma `lem_geodesic_octahedron_acuteness` (`ALERT-5`, Appendix A & Table 2)**:
for every $k \in \mathbb{N}$, `P := geodesicOctahedron k : ConvexPolytope 3` satisfies:
1. `(0 : Euc 3) ∈ interior P.carrier`, `P.carrier ⊆ closedBall 0 1`, and `IsSimplicialPolytope P`;
2. $|V(O_k)| = 4 \cdot 4^k + 2$, $|\mathcal{F}(O_k)| = 8 \cdot 4^k$, and
   $|E(O_k)| = 12 \cdot 4^k$;
3. $2 s_k^{\mathrm{oct}} \le \ell_{\min}(O_k) \le \ell_{\max}(O_k) \le 2 S_k^{\mathrm{oct}}$ and
   $\ell_{\max}(O_k) / \ell_{\min}(O_k) \le \rho_k^{\mathrm{oct}}$;
4. every interior angle $\theta$ of every triangular facet $F \in \mathcal{F}(O_k)$ is **strictly
   acute** ($0 < \cos \theta$ and $\theta < \pi / 2$), even as the pole-corner angles converge to
   $\pi / 2$ from below (`cos θ_corner = sin^2(π / 2^{k+2}) > 0`);
5. `octInballRadius k ≤ minInscribedSupport P _ h0`,
   `octInballRadius k * Real.pi ≤ vertexBoundaryDiam P _`, and
   `boundaryVoronoiRadius P _ ≤ 2 * octSMax k / Real.sqrt 3`. -/
-- tier: T2
theorem lem_geodesic_octahedron_acuteness (k : ℕ) :
    let P := geodesicOctahedron k
    ∃ h0 : (0 : Euc 3) ∈ interior P.carrier,
      P.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 ∧
      IsSimplicialPolytope P ∧
      Fintype.card P.Vertex = 4 * 4 ^ k + 2 ∧
      Fintype.card P.Facet = 8 * 4 ^ k ∧
      P.oneSkeleton.edgeFinset.card = 12 * 4 ^ k ∧
      2 * octSMin k ≤ minEdgeLength P ∧
      maxEdgeLength P ≤ 2 * octSMax k ∧
      maxEdgeLength P / minEdgeLength P ≤ octAspectRatio k ∧
      (∀ (F : P.Facet) {u v w : P.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ w → v ≠ w → u ≠ v →
        0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
      octInballRadius k ≤ minInscribedSupport P (by decide) h0 ∧
      octInballRadius k * Real.pi ≤ vertexBoundaryDiam P (by decide) ∧
      boundaryVoronoiRadius P (by decide) ≤ 2 * octSMax k / Real.sqrt 3 := by
  dsimp only [geodesicOctahedron]
  let D := (octClosedTriData k).toSupportTriData3
  set P := D.toPolytope
  obtain ⟨h0_int, hcard_V_raw, hcard_F_raw, hSimp, eV, eF, heV_val, heF_verts, hadj_iff⟩ :=
    D.facets_and_skeleton
  change ∀ v, (eV v).1 = geodesicOctPos k v at heV_val
  change ∀ t, (eF t).vertices = Finset.univ.image (fun i ↦ eV (octOriTri k t i)) at heF_verts
  change ∀ u v, P.oneSkeleton.Adj (eV u) (eV v) ↔
    ∃ t i j, i ≠ j ∧ octOriTri k t i = u ∧ octOriTri k t j = v at hadj_iff
  obtain ⟨hcard_subV, hcard_subT, _⟩ := octSub_combinatorics_pow2 k
  obtain ⟨_, hori_inj, _, _, _, hori_ac, _, _, hori_edge_uniq⟩ := octOriTri_mesh_props k
  obtain ⟨htwin_inv, _, htwin_ne, htwin_src, htwin_dst⟩ := octTwin_props k
  obtain ⟨hinball_pos, _, hin_on_tri, _, _, hinball_supp⟩ := octNormal_props_and_strict_wall k
  have hpos_norm := (geodesicOctPos_norm_and_tri k).1
  have hcard_V : Fintype.card P.Vertex = 4 * 4 ^ k + 2 := hcard_V_raw.trans hcard_subV
  have hcard_F : Fintype.card P.Facet = 8 * 4 ^ k := hcard_F_raw.trans hcard_subT
  -- 1. `P.carrier ⊆ closedBall 0 1`:
  have hsub_ball1 : P.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 := by
    rw [P.carrier_eq_convexHull]
    refine convexHull_min (fun _ hx ↦ ?_) (convex_closedBall 0 1)
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hpos_norm v).le
  -- 2. Double-counting undirected edges `2 * |E| = 3 * |F| = 24 * 4^k`:
  have hcard_E : P.oneSkeleton.edgeFinset.card = 12 * 4 ^ k := by
    classical
    let sideEdge : OctSubTri (2 ^ k) × Fin 3 → Sym2 P.Vertex := fun s ↦
      s(eV (octOriTri k s.1 (nextFin3 s.2)), eV (octOriTri k s.1 (prevFin3 s.2)))
    have hside_mem : ∀ s, sideEdge s ∈ P.oneSkeleton.edgeFinset := fun s ↦ by
      dsimp only [sideEdge]
      rw [P.oneSkeleton.mem_edgeFinset, P.oneSkeleton.mem_edgeSet]
      exact (hadj_iff _ _).mpr
        ⟨s.1, nextFin3 s.2, prevFin3 s.2,
          (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2, rfl, rfl⟩
    have hfiber_card : ∀ e ∈ P.oneSkeleton.edgeFinset,
        (Finset.univ.filter (fun s : OctSubTri (2 ^ k) × Fin 3 ↦ sideEdge s = e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ w₁ w₂ =>
        rw [P.oneSkeleton.mem_edgeFinset, P.oneSkeleton.mem_edgeSet] at he
        obtain ⟨u₁, rfl⟩ := eV.surjective w₁
        obtain ⟨u₂, rfl⟩ := eV.surjective w₂
        obtain ⟨t₀, i₀, j₀, hij₀, rfl, rfl⟩ := (hadj_iff _ _).mp he
        obtain ⟨a₀, hor₀⟩ : ∃ a₀ : Fin 3,
            (i₀ = nextFin3 a₀ ∧ j₀ = prevFin3 a₀) ∨ (i₀ = prevFin3 a₀ ∧ j₀ = nextFin3 a₀) :=
          (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3,
            (x = nextFin3 z ∧ y = prevFin3 z) ∨ (x = prevFin3 z ∧ y = nextFin3 z)) i₀ j₀ hij₀
        let s₀ : OctSubTri (2 ^ k) × Fin 3 :=
          if i₀ = nextFin3 a₀ ∧ j₀ = prevFin3 a₀ then (t₀, a₀) else octTwin k (t₀, a₀)
        have hs₀_edge : sideEdge s₀ = s(eV (octOriTri k t₀ i₀), eV (octOriTri k t₀ j₀)) := by
          dsimp only [s₀, sideEdge]
          split_ifs with h1
          · dsimp only; rw [h1.1, h1.2]
          · have h2 := hor₀.resolve_left h1
            rw [htwin_src, htwin_dst]; dsimp only; rw [h2.1, h2.2]
        have hfilter_eq : Finset.univ.filter
            (fun s : OctSubTri (2 ^ k) × Fin 3 ↦
              sideEdge s = s(eV (octOriTri k t₀ i₀), eV (octOriTri k t₀ j₀))) =
            {s₀, octTwin k s₀} := by
          ext s
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ← hs₀_edge]
          simp only [Finset.mem_univ, true_and, sideEdge, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (hori_edge_uniq s s₀ (eV.injective h1) (eV.injective h2))
            · refine Or.inr (hori_edge_uniq s (octTwin k s₀) ?_ ?_)
              · rw [htwin_src]; exact eV.injective h1
              · rw [htwin_dst]; exact eV.injective h2
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨congrArg eV (htwin_src s₀), congrArg eV (htwin_dst s₀)⟩
        rw [hfilter_eq, Finset.card_pair (htwin_ne s₀).symm]
    have hsum_fib := Finset.card_eq_sum_card_fiberwise
      (f := sideEdge) (s := Finset.univ) (t := P.oneSkeleton.edgeFinset)
      (fun s _ ↦ hside_mem s)
    rw [Finset.sum_congr rfl (fun e he ↦ hfiber_card e he), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_prod, hcard_subT, Fintype.card_fin] at hsum_fib
    omega
  -- 3. Edge-length bounds & aspect ratio:
  have hmin_edge : 2 * octSMin k ≤ minEdgeLength P := by
    have hne := polytopeDirectedEdges_nonempty P (by decide)
    rw [minEdgeLength, dite_eq_left hne, Finset.le_inf'_iff]
    rintro ⟨w₁, w₂⟩ hp
    obtain ⟨u₁, rfl⟩ := eV.surjective w₁
    obtain ⟨u₂, rfl⟩ := eV.surjective w₂
    obtain ⟨t, i, j, hij, rfl, rfl⟩ :=
      (hadj_iff _ _).mp ((mem_polytopeDirectedEdges_iff P _).mp hp)
    obtain ⟨r, hir, hjr⟩ : ∃ r : Fin 3, i ≠ r ∧ j ≠ r :=
      (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z) i j hij
    have hlo : octSMin k ≤
        ‖geodesicOctPos k (octOriTri k t i) - geodesicOctPos k (octOriTri k t j)‖ / 2 :=
      (hori_ac t i j r hir hjr hij).2.2.2.1
    change 2 * octSMin k ≤ ‖(eV _).1 - (eV _).1‖
    rw [heV_val, heV_val]; linarith
  have hmax_edge : maxEdgeLength P ≤ 2 * octSMax k := by
    have hne := polytopeDirectedEdges_nonempty P (by decide)
    rw [maxEdgeLength, dite_eq_left hne, Finset.sup'_le_iff]
    rintro ⟨w₁, w₂⟩ hp
    obtain ⟨u₁, rfl⟩ := eV.surjective w₁
    obtain ⟨u₂, rfl⟩ := eV.surjective w₂
    obtain ⟨t, i, j, hij, rfl, rfl⟩ :=
      (hadj_iff _ _).mp ((mem_polytopeDirectedEdges_iff P _).mp hp)
    obtain ⟨r, hir, hjr⟩ : ∃ r : Fin 3, i ≠ r ∧ j ≠ r :=
      (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z) i j hij
    have hhi :
        ‖geodesicOctPos k (octOriTri k t i) - geodesicOctPos k (octOriTri k t j)‖ / 2 ≤
          octSMax k :=
      (hori_ac t i j r hir hjr hij).2.2.2.2
    change ‖(eV _).1 - (eV _).1‖ ≤ 2 * octSMax k
    rw [heV_val, heV_val]; linarith
  have hs_pos := (octRec_bounds k).1
  have hmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P (by decide)
  have hrat_le : maxEdgeLength P / minEdgeLength P ≤ octAspectRatio k := by
    calc maxEdgeLength P / minEdgeLength P
        ≤ (2 * octSMax k) / minEdgeLength P := div_le_div_of_nonneg_right hmax_edge hmin_pos.le
      _ ≤ (2 * octSMax k) / (2 * octSMin k) :=
          div_le_div_of_nonneg_left
            (hmin_pos.le.trans ((minEdgeLength_le_maxEdgeLength P (by decide)).trans hmax_edge))
            (by positivity) hmin_edge
      _ = octAspectRatio k := by dsimp [octAspectRatio]; field_simp [hs_pos.ne']
  -- 4. Strict Euclidean acuteness on every facet `F : P.Facet`:
  have hfacet_acute : ∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2 := by
    intro F u v w hu hv hw huw hvw huv
    obtain ⟨t, rfl⟩ := eF.surjective F
    rw [heF_verts t] at hu hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    have hir : i ≠ r := fun h ↦ huw (congrArg (fun m ↦ eV (octOriTri k t m)) h)
    have hjr : j ≠ r := fun h ↦ hvw (congrArg (fun m ↦ eV (octOriTri k t m)) h)
    have hij : i ≠ j := fun h ↦ huv (congrArg (fun m ↦ eV (octOriTri k t m)) h)
    have hin_pos := (hori_ac t i j r hir hjr hij).2.2.1
    rw [heV_val, heV_val, heV_val]
    set ue := geodesicOctPos k (octOriTri k t i) - geodesicOctPos k (octOriTri k t r)
    set ve := geodesicOctPos k (octOriTri k t j) - geodesicOctPos k (octOriTri k t r)
    have hue_pos : 0 < ‖ue‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      ((geodesicOctPos_injective k).ne ((hori_inj t).ne hir)))
    have hve_pos : 0 < ‖ve‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      ((geodesicOctPos_injective k).ne ((hori_inj t).ne hjr)))
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle ue ve) :=
      pos_of_mul_pos_left
        (hin_pos.trans_eq (InnerProductGeometry.cos_angle_mul_norm_mul_norm ue ve).symm)
        (mul_pos hue_pos hve_pos).le
    refine ⟨hcos_pos, ?_⟩
    by_contra hge; push Not at hge
    have hnp := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((InnerProductGeometry.angle_le_pi ue ve).trans (by linarith [Real.pi_pos]))
    linarith
  -- 5. Support height, antipodal vertex diameter, & Voronoi Jung bound:
  have hsupp_P : octInballRadius k ≤ minInscribedSupport P (by decide) h0_int := by
    rw [minInscribedSupport, Finset.le_inf'_iff]
    intro F _
    obtain ⟨t, rfl⟩ := eF.surjective F
    obtain ⟨hwF, hsF_pos, hFeq, _⟩ := inscribedFacetNormal_props P h0_int (eF t)
    set wF := inscribedFacetNormal P h0_int (eF t)
    set sF := inscribedFacetSupport P h0_int (eF t)
    have hwt_eq : sF⁻¹ • wF = geodesicOctNormal k t := by
      have h_on_i : ∀ i : Fin 3, ⟪sF⁻¹ • wF, geodesicOctPos k (octOriTri k t i)⟫ =
          ⟪geodesicOctNormal k t, geodesicOctPos k (octOriTri k t i)⟫ := fun i ↦ by
        have hp_mem : geodesicOctPos k (octOriTri k t i) ∈ (eF t).carrier := by
          rw [← heV_val]
          refine ((eF t).mem_vertices_iff (eV (octOriTri k t i))).mp ?_
          rw [heF_verts t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [real_inner_smul_left, hFeq _ hp_mem, inv_mul_cancel₀ hsF_pos.ne', hin_on_tri t i]
      apply ext_inner_right ℝ; intro z
      obtain ⟨hz_exp, _⟩ := (cross3_cramer_and_wallJump
        (geodesicOctPos k (octOriTri k t 0)) (geodesicOctPos k (octOriTri k t 1))
        (geodesicOctPos k (octOriTri k t 2)) z).2.2.2.2.2 ((octOriTri_mesh_props k).1 t).ne'
      conv_lhs => rw [hz_exp]
      conv_rhs => rw [hz_exp]
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right]
      simp only [inner_smul_right, h_on_i 0, h_on_i 1, h_on_i 2]
    have hnorm_eq : ‖geodesicOctNormal k t‖ = sF⁻¹ := by
      rw [← hwt_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsF_pos), hwF, mul_one]
    rw [show sF = ‖geodesicOctNormal k t‖⁻¹ by rw [hnorm_eq, inv_inv]]
    exact hinball_supp t
  obtain ⟨hXp, hXm, _⟩ := octAxes_and_interior k
  let u_p : P.Vertex := eV (mkOctVert (2 ^ k) ((2 ^ k : ℕ) : ℤ) 0 0 (by simp))
  let u_m : P.Vertex := eV (mkOctVert (2 ^ k) (-((2 ^ k : ℕ) : ℤ)) 0 0 (by simp))
  have hup_val : u_p.1 = WithLp.toLp 2 ![1, 0, 0] := (heV_val _).trans hXp
  have hum_val : u_m.1 = -WithLp.toLp 2 ![1, 0, 0] := (heV_val _).trans hXm
  have hv_norm_P : ∀ u : P.Vertex, ‖u.1‖ = 1 := fun u ↦ by
    obtain ⟨v, rfl⟩ := eV.surjective u; rw [heV_val]; exact hpos_norm v
  have hbi := (inscribed_originRadialProj_biLipschitz P (by decide) h0_int hsub_ball1
    (vertexBoundaryPoint P (by decide) u_p) (vertexBoundaryPoint P (by decide) u_m)).1
  set projS := originRadialHomeomorph P (by decide) h0_int
  have hdist_pi : dist (projS (vertexBoundaryPoint P (by decide) u_p))
      (projS (vertexBoundaryPoint P (by decide) u_m)) = Real.pi := by
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have hp_val := originRadialHomeomorph_val P (by decide) h0_int
      (vertexBoundaryPoint P (by decide) u_p)
    have hm_val := originRadialHomeomorph_val P (by decide) h0_int
      (vertexBoundaryPoint P (by decide) u_m)
    let hiso := eucSuccEquiv 3 (by decide)
    have hang : InnerProductGeometry.angle
        ((projS (vertexBoundaryPoint P (by decide) u_p)).val - 0)
        ((projS (vertexBoundaryPoint P (by decide) u_m)).val - 0) =
        InnerProductGeometry.angle (‖u_p.1‖⁻¹ • u_p.1) (‖u_m.1‖⁻¹ • u_m.1) := by
      calc InnerProductGeometry.angle
            ((projS (vertexBoundaryPoint P (by decide) u_p)).val - 0)
            ((projS (vertexBoundaryPoint P (by decide) u_m)).val - 0)
          = InnerProductGeometry.angle
              (hiso (projS (vertexBoundaryPoint P (by decide) u_p)).val)
              (hiso (projS (vertexBoundaryPoint P (by decide) u_m)).val) := by
            simp [InnerProductGeometry.angle, hiso.inner_map_map, hiso.norm_map]
        _ = _ := by rw [hp_val, hm_val]; rfl
    have he0_ne : (WithLp.toLp 2 ![1, 0, 0] : Euc 3) ≠ 0 := by
      intro h; have := congrArg (fun p : Euc 3 ↦ p 0) h; simp at this
    rw [hang, hv_norm_P u_p, hv_norm_P u_m, inv_one, one_smul, one_smul, hup_val, hum_val,
      InnerProductGeometry.angle_self_neg_of_ne_zero he0_ne]
  have hd_le_diam : dist (vertexBoundaryPoint P (by decide) u_p)
      (vertexBoundaryPoint P (by decide) u_m) ≤ vertexBoundaryDiam P (by decide) :=
    Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (subset_univ _))
      ⟨u_p, rfl⟩ ⟨u_m, rfl⟩
  have hdiam_ge : octInballRadius k * Real.pi ≤ vertexBoundaryDiam P (by decide) := by
    calc octInballRadius k * Real.pi
        ≤ minInscribedSupport P (by decide) h0_int * Real.pi :=
          mul_le_mul_of_nonneg_right hsupp_P Real.pi_pos.le
      _ = minInscribedSupport P (by decide) h0_int *
            dist (projS (vertexBoundaryPoint P (by decide) u_p))
              (projS (vertexBoundaryPoint P (by decide) u_m)) := by rw [hdist_pi]
      _ ≤ dist (vertexBoundaryPoint P (by decide) u_p)
            (vertexBoundaryPoint P (by decide) u_m) := hbi
      _ ≤ vertexBoundaryDiam P (by decide) := hd_le_diam
  have hR_ub : boundaryVoronoiRadius P (by decide) ≤ 2 * octSMax k / Real.sqrt 3 :=
    (lem_jung_voronoi_radius_dim3 P hSimp).trans
      (div_le_div_of_nonneg_right hmax_edge (Real.sqrt_nonneg 3))
  exact ⟨h0_int, hsub_ball1, hSimp, hcard_V, hcard_F, hcard_E, hmin_edge, hmax_edge, hrat_le,
    hfacet_acute, hsupp_P, hdiam_ge, hR_ub⟩

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3 (geodesicOctahedron k)` structure on the
boundary of every dyadic geodesic octahedron (`ALERT-5`: strictly acute for all $k \in \mathbb{N}$).
-/
noncomputable def geodesicOctahedron_delaunay3 (k : ℕ) :
    IntrinsicDelaunay3 (geodesicOctahedron k) := by
  have hac_facet := (Classical.choose_spec (lem_geodesic_octahedron_acuteness k)).2.2.2.2.2.2.2.2.1
  dsimp only [geodesicOctahedron] at hac_facet ⊢
  let D := (octClosedTriData k).toSupportTriData3
  set P := D.toPolytope
  let PT := canonicalPullingTriangulation P (by decide : 3 ≤ 3)
  let T := PT.toIntrinsicDeltaComplex
  let hstr := D.facets_and_skeleton
  let eV : OctSubVert (2 ^ k) ≃ P.Vertex := Classical.choose hstr.2.2.2.2
  let eFacet : OctSubTri (2 ^ k) ≃ P.Facet :=
    Classical.choose (Classical.choose_spec hstr.2.2.2.2)
  have heF_spec := Classical.choose_spec (Classical.choose_spec hstr.2.2.2.2)
  have heV_val : ∀ v, (eV v).1 = geodesicOctPos k v := heF_spec.1
  have heF_verts : ∀ t,
      (eFacet t).vertices = Finset.univ.image (fun r : Fin 3 ↦ eV (octOriTri k t r)) :=
    heF_spec.2.1
  have hSimp : IsSimplicialPolytope P := hstr.2.2.2.1
  obtain ⟨htwin_inv, _, htwin_ne, htwin_src, htwin_dst⟩ := octTwin_props k
  have hcellFacet_bij : Function.Bijective PT.cellFacet := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun F ↦ ?_⟩
    · have hcard := PT.simplicial_card_cell_per_facet hSimp (PT.cellFacet c₂)
      exact Finset.card_le_one_iff.mp hcard.le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        ((PT.simplicial_card_cell_per_facet hSimp F).symm ▸ one_pos)
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  let eCell : T.Cell ≃ OctSubTri (2 ^ k) :=
    (Equiv.ofBijective PT.cellFacet hcellFacet_bij).trans eFacet.symm
  have hex_idx : ∀ (c : T.Cell) (i : Fin 3),
      ∃ r : Fin 3, eV (octOriTri k (eCell c) r) = T.cellVertex c i := fun c i ↦ by
    have hmem : T.cellVertex c i ∈ (eFacet (eCell c)).vertices := by
      rw [show eFacet (eCell c) = PT.cellFacet c from eFacet.apply_symm_apply _]
      exact PT.cellVertex_mem_facet c i
    rw [heF_verts (eCell c)] at hmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    exact ⟨r, hr⟩
  let toMeshIdx : T.Cell → Fin 3 → Fin 3 := fun c i ↦ Classical.choose (hex_idx c i)
  have htoMeshIdx_spec : ∀ (c : T.Cell) (i : Fin 3),
      eV (octOriTri k (eCell c) (toMeshIdx c i)) = T.cellVertex c i :=
    fun c i ↦ Classical.choose_spec (hex_idx c i)
  have htoMeshIdx_inj : ∀ c : T.Cell, Function.Injective (toMeshIdx c) := fun c i j hij ↦
    PT.cellVertex_injective c
      ((htoMeshIdx_spec c i).symm.trans ((congrArg _ (congrArg _ hij)).trans (htoMeshIdx_spec c j)))
  let eIdx : T.Cell → (Fin 3 ≃ Fin 3) := fun c ↦
    Equiv.ofBijective (toMeshIdx c) (Finite.injective_iff_bijective.mp (htoMeshIdx_inj c))
  let eSide : T.Cell × Fin 3 ≃ OctSubTri (2 ^ k) × Fin 3 :=
    { toFun := fun s ↦ (eCell s.1, eIdx s.1 s.2)
      invFun := fun u ↦ (eCell.symm u.1, (eIdx (eCell.symm u.1)).symm u.2)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  let twinT : T.Cell × Fin 3 → T.Cell × Fin 3 := fun s ↦ eSide.symm (octTwin k (eSide s))
  have htwinT_inv : Function.Involutive twinT := fun s ↦ by
    dsimp only [twinT]; rw [Equiv.apply_symm_apply, htwin_inv, Equiv.symm_apply_apply]
  have htwinT_ne : ∀ s : T.Cell × Fin 3, twinT s ≠ s := fun s h ↦ by
    have h1 := congrArg eSide h; dsimp only [twinT] at h1; rw [Equiv.apply_symm_apply] at h1
    exact htwin_ne (eSide s) h1
  have htwinT_end : ∀ s : T.Cell × Fin 3,
      let u₁ := T.cellVertex s.1 (triangleSideIdx1 s.2)
      let v₁ := T.cellVertex s.1 (triangleSideIdx2 s.2)
      let u₂ := T.cellVertex (twinT s).1 (triangleSideIdx1 (twinT s).2)
      let v₂ := T.cellVertex (twinT s).1 (triangleSideIdx2 (twinT s).2)
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
    intro s
    have hpair_eq : ∀ (e : Fin 3 ≃ Fin 3) (a : Fin 3),
        (e (triangleSideIdx1 a) = nextFin3 (e a) ∧ e (triangleSideIdx2 a) = prevFin3 (e a)) ∨
        (e (triangleSideIdx1 a) = prevFin3 (e a) ∧ e (triangleSideIdx2 a) = nextFin3 (e a)) := by
      intro e a
      exact (by decide : ∀ x y z : Fin 3, x ≠ z → y ≠ z → x ≠ y →
          (x = nextFin3 z ∧ y = prevFin3 z) ∨ (x = prevFin3 z ∧ y = nextFin3 z))
        _ _ _ (e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ x) a))
        (e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx2 x ≠ x) a))
        (e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x) a))
    have hval_v : ∀ (c : T.Cell) (i : Fin 3),
        T.cellVertex c i = eV (octOriTri k (eCell c) (eIdx c i)) :=
      fun c i ↦ (htoMeshIdx_spec c i).symm
    set ms := eSide s
    have htw_eCell : eCell (twinT s).1 = (octTwin k ms).1 := eCell.apply_symm_apply (octTwin k ms).1
    have htw_eIdx : eIdx (twinT s).1 (twinT s).2 = (octTwin k ms).2 :=
      (eIdx _).apply_symm_apply (octTwin k ms).2
    have hsrc_m := congrArg eV (htwin_src ms)
    have hdst_m := congrArg eV (htwin_dst ms)
    rcases hpair_eq (eIdx s.1) s.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hpair_eq (eIdx (twinT s).1) (twinT s).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inr ⟨by rw [hval_v, hval_v, h1a, h2b, htw_eCell, htw_eIdx, hdst_m]; rfl,
        by rw [hval_v, hval_v, h1b, h2a, htw_eCell, htw_eIdx, hsrc_m]; rfl⟩
    · exact Or.inl ⟨by rw [hval_v, hval_v, h1a, h2a, htw_eCell, htw_eIdx, hdst_m]; rfl,
        by rw [hval_v, hval_v, h1b, h2b, htw_eCell, htw_eIdx, hsrc_m]; rfl⟩
    · exact Or.inl ⟨by rw [hval_v, hval_v, h1a, h2a, htw_eCell, htw_eIdx, hsrc_m]; rfl,
        by rw [hval_v, hval_v, h1b, h2b, htw_eCell, htw_eIdx, hdst_m]; rfl⟩
    · exact Or.inr ⟨by rw [hval_v, hval_v, h1a, h2b, htw_eCell, htw_eIdx, hsrc_m]; rfl,
        by rw [hval_v, hval_v, h1b, h2a, htw_eCell, htw_eIdx, hdst_m]; rfl⟩
  have hside_acute : ∀ s : T.Cell × Fin 3, sideOppositeAngle T s < Real.pi / 2 := fun s ↦ by
    set c := s.1; set k_i := s.2
    set i₁ := triangleSideIdx1 k_i; set i₂ := triangleSideIdx2 k_i
    have hnorm_eq : ∀ a b : Fin 3,
        ‖(T.simplex c).vertex a - (T.simplex c).vertex b‖ =
          ‖(T.cellVertex c a).1 - (T.cellVertex c b).1‖ := fun a b ↦ by
      let bp_a : BoundaryPoint P :=
        vertexBoundaryPoint P (Nat.le_trans (by decide : 1 ≤ 3) T.three_le_dim) (T.cellVertex c a)
      let bp_b : BoundaryPoint P :=
        vertexBoundaryPoint P (Nat.le_trans (by decide : 1 ≤ 3) T.three_le_dim) (T.cellVertex c b)
      have hma : bp_a.val ∈ (PT.cellFacet c).carrier :=
        ((PT.cellFacet c).mem_vertices_iff _).mp (PT.cellVertex_mem_facet c a)
      have hmb : bp_b.val ∈ (PT.cellFacet c).carrier :=
        ((PT.cellFacet c).mem_vertices_iff _).mp (PT.cellVertex_mem_facet c b)
      have hd1 := dist_pullingCellChart_eq_norm_of_model_mem_facet P (by decide : 3 ≤ 3) c
        (modelToFacet_mem_facet_of_mem_carrier P (by decide : 3 ≤ 3) c
          ((T.simplex c).vertex_mem_carrier a))
        (modelToFacet_mem_facet_of_mem_carrier P (by decide : 3 ≤ 3) c
          ((T.simplex c).vertex_mem_carrier b))
      have hd2 : dist bp_a bp_b = ‖bp_a.val - bp_b.val‖ :=
        facet_segment_boundaryDist_eq_norm P (by decide : 2 ≤ 3) (PT.cellFacet c) hma hmb
      change dist (T.chart c ((T.simplex c).vertex a)) (T.chart c ((T.simplex c).vertex b)) = _
        at hd1
      rw [T.chart_vertex c a, T.chart_vertex c b] at hd1
      exact hd1.symm.trans hd2
    have hne : i₁ ≠ i₂ ∧ i₁ ≠ k_i ∧ i₂ ≠ k_i :=
      (by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x ∧
        triangleSideIdx1 x ≠ x ∧ triangleSideIdx2 x ≠ x) k_i
    have hu_ne : T.cellVertex c i₁ ≠ T.cellVertex c k_i := (PT.cellVertex_injective c).ne hne.2.1
    have hv_ne : T.cellVertex c i₂ ≠ T.cellVertex c k_i := (PT.cellVertex_injective c).ne hne.2.2
    have huv_ne : T.cellVertex c i₁ ≠ T.cellVertex c i₂ := (PT.cellVertex_injective c).ne hne.1
    obtain ⟨hcos_gt, _⟩ := hac_facet (PT.cellFacet c)
      (PT.cellVertex_mem_facet c i₁) (PT.cellVertex_mem_facet c i₂)
      (PT.cellVertex_mem_facet c k_i) hu_ne hv_ne huv_ne
    set u_s := (T.simplex c).vertex i₁ - (T.simplex c).vertex k_i
    set v_s := (T.simplex c).vertex i₂ - (T.simplex c).vertex k_i
    set u_e := (T.cellVertex c i₁).1 - (T.cellVertex c k_i).1
    set v_e := (T.cellVertex c i₂).1 - (T.cellVertex c k_i).1
    have hnu : ‖u_s‖ = ‖u_e‖ := hnorm_eq i₁ k_i
    have hnv : ‖v_s‖ = ‖v_e‖ := hnorm_eq i₂ k_i
    have hnuv : ‖u_s - v_s‖ = ‖u_e - v_e‖ := by
      rw [show u_s - v_s = (T.simplex c).vertex i₁ - (T.simplex c).vertex i₂ by
            dsimp [u_s, v_s]; abel,
        show u_e - v_e = (T.cellVertex c i₁).1 - (T.cellVertex c i₂).1 by
            dsimp [u_e, v_e]; abel]
      exact hnorm_eq i₁ i₂
    have hin_eq : ⟪u_s, v_s⟫ = ⟪u_e, v_e⟫ := by
      have h1 := norm_sub_sq_real u_s v_s; have h2 := norm_sub_sq_real u_e v_e
      rw [hnu, hnv, hnuv] at h1; linarith
    have hue_pos : 0 < ‖u_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hu_ne))
    have hve_pos : 0 < ‖v_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hv_ne))
    have hin_pos : 0 < ⟪u_s, v_s⟫ := by
      rw [hin_eq, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u_e v_e]
      exact mul_pos hcos_gt (mul_pos hue_pos hve_pos)
    have hcos_s_pos : 0 < Real.cos (InnerProductGeometry.angle u_s v_s) := by
      have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm u_s v_s
      rw [hnu, hnv] at hprod
      exact pos_of_mul_pos_left (hin_pos.trans_eq hprod.symm) (mul_pos hue_pos hve_pos).le
    change InnerProductGeometry.angle u_s v_s < Real.pi / 2
    by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((InnerProductGeometry.angle_le_pi u_s v_s).trans (by linarith [Real.pi_pos]))]
  exact
    { toIntrinsicDeltaComplex := T
      twin := twinT
      twin_involutive := htwinT_inv
      twin_ne_self := htwinT_ne
      twin_endpoints := htwinT_end
      delaunay_angle_sum_le_pi := fun s ↦ by linarith [hside_acute s, hside_acute (twinT s)] }

/-- Exact combinatorial $1$-skeleton diameter $\Delta(O_k) = 2^{k+1}$ for every $k \in \mathbb{N}$.
-/
-- tier: T2
theorem geodesicOctahedron_combDiam (k : ℕ) :
    (geodesicOctahedron k).combDiam = 2 ^ (k + 1) := by
  dsimp only [geodesicOctahedron]
  set n := 2 ^ k
  have hn : 1 ≤ n := Nat.one_le_pow k 2 (by decide)
  have h2n : 2 * n = 2 ^ (k + 1) := by dsimp [n]; ring
  let D := (octClosedTriData k).toSupportTriData3
  set P := D.toPolytope
  obtain ⟨_, _, _, _, eV, _, _, _, hadj_iff⟩ := D.facets_and_skeleton
  change ∀ u v : OctSubVert n, P.oneSkeleton.Adj (eV u) (eV v) ↔
    ∃ (t : OctSubTri n) (i j : Fin 3), i ≠ j ∧ octOriTri k t i = u ∧ octOriTri k t j = v at hadj_iff
  have hadj_raw : ∀ u v : OctSubVert n, P.oneSkeleton.Adj (eV u) (eV v) ↔
      ∃ (t : OctSubTri n) (i j : Fin 3),
        i ≠ j ∧ octTriAll n hn t i = u ∧ octTriAll n hn t j = v := by
    intro u v
    rw [hadj_iff]
    let permOf (t : OctSubTri n) : Fin 3 ≃ Fin 3 :=
      if 0 < ⟪cross3 (geodesicOctPos k (octTriAll n hn t 0))
          (geodesicOctPos k (octTriAll n hn t 1)),
          geodesicOctPos k (octTriAll n hn t 2)⟫ then Equiv.refl _ else Equiv.swap 0 1
    have hori_eq : ∀ t i, octOriTri k t i = octTriAll n hn t (permOf t i) := fun t i ↦ by
      dsimp [octOriTri, permOf]; split_ifs <;> rfl
    constructor
    · rintro ⟨t, i, j, hij, hi, hj⟩
      rw [hori_eq] at hi hj
      exact ⟨t, permOf t i, permOf t j, (permOf t).injective.ne hij, hi, hj⟩
    · rintro ⟨t, i, j, hij, hi, hj⟩
      refine ⟨t, (permOf t).symm i, (permOf t).symm j, (permOf t).symm.injective.ne hij, ?_, ?_⟩
      · rw [hori_eq, Equiv.apply_symm_apply, hi]
      · rw [hori_eq, Equiv.apply_symm_apply, hj]
  -- 1. Every edge changes `octX` by at most `1`:
  have hedge_dx : ∀ {u v : OctSubVert n}, P.oneSkeleton.Adj (eV u) (eV v) →
      |octX u - octX v| ≤ 1 := by
    intro u v hadj
    obtain ⟨t, i, j, _, rfl, rfl⟩ := (hadj_raw u v).mp hadj
    have hxi := (octTriAll_xyz hn t i).1
    have hxj := (octTriAll_xyz hn t j).1
    have ha := t.2.1.2; have hb := t.2.2.2
    have hdu : ((octUnsigned n t i).1 : ℤ) - ((octUnsigned n t j).1 : ℤ) ≤ 1 ∧
        ((octUnsigned n t j).1 : ℤ) - ((octUnsigned n t i).1 : ℤ) ≤ 1 := by
      dsimp [octUnsigned]; split_ifs <;> (fin_cases i <;> fin_cases j <;> dsimp <;> omega)
    rw [hxi, hxj]
    cases t.1.1 <;> (simp; rw [abs_le]; omega)
  have hwalk_dx : ∀ {w₁ w₂ : P.Vertex} (p : P.oneSkeleton.Walk w₁ w₂),
      |octX (eV.symm w₁) - octX (eV.symm w₂)| ≤ (p.length : ℤ) := by
    intro w₁ w₂ p
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      have hab : |octX (eV.symm a) - octX (eV.symm b)| ≤ 1 :=
        hedge_dx (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have htri := abs_add_le (octX (eV.symm a) - octX (eV.symm b))
        (octX (eV.symm b) - octX (eV.symm c))
      rw [sub_add_sub_cancel] at htri
      omega
  -- 2. Every `u` with `octX u < n` has a neighbor `u'` with `octX u' = octX u + 1`:
  have hvert_ext : ∀ u₁ u₂ : OctSubVert n,
      octX u₁ = octX u₂ → octY u₁ = octY u₂ → octZ u₁ = octZ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hx hy hz
    dsimp [octX, octY, octZ, octCoord] at hx hy hz
    exact Subtype.ext (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  have hsgn_abs : ∀ (z : ℤ) (m : ℕ), z.natAbs = m →
      (if decide (0 ≤ z) = true then (m : ℤ) else -(m : ℤ)) = z := by
    intro z m hm
    by_cases hz : 0 ≤ z
    · simp only [hz, decide_true, ↓reduceIte]
      have := Int.natAbs_of_nonneg hz; omega
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hneg : 0 ≤ -z := by omega
      have h1 : (-z).natAbs = z.natAbs := Int.natAbs_neg z
      have h2 := Int.natAbs_of_nonneg hneg
      omega
  have hstep_up : ∀ u : OctSubVert n, octX u < (n : ℤ) →
      ∃ u' : OctSubVert n, P.oneSkeleton.Adj (eV u) (eV u') ∧ octX u' = octX u + 1 := by
    intro u hlt
    have hnat_sum : (octX u).natAbs + (octY u).natAbs + (octZ u).natAbs = n := by
      have h := u.2
      change |octX u| + |octY u| + |octZ u| = (n : ℤ) at h
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
      exact_mod_cast h
    by_cases hx_nn : 0 ≤ octX u
    · have hxu_nat : octX u = ((octX u).natAbs : ℤ) := (Int.natAbs_of_nonneg hx_nn).symm
      have hxa_lt : (octX u).natAbs < n := by omega
      by_cases hy0 : (octY u).natAbs = 0
      · have hlt_ab : (octX u).natAbs + 0 < n := by omega
        let t : OctSubTri n :=
          ((true, true, decide (0 ≤ octZ u)),
           (⟨(octX u).natAbs, hxa_lt⟩, ⟨0, by omega⟩))
        have hu_eq : octTriAll n hn t 2 = u := by
          obtain ⟨hx2, hy2, hz2⟩ := octTriAll_xyz hn t 2
          refine hvert_ext _ _ ?_ ?_ ?_
          · rw [hx2]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
          · rw [hy2]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp
            exact_mod_cast (Int.natAbs_eq_zero.mp hy0).symm
          · rw [hz2]
            refine hsgn_abs (octZ u) (octUnsigned n t 2).2.2 ?_
            dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
        refine ⟨octTriAll n hn t 0, (hadj_raw _ _).mpr ⟨t, 2, 0, by decide, hu_eq, rfl⟩, ?_⟩
        rw [(octTriAll_xyz hn t 0).1]
        dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
      · have hlt_ab : (octX u).natAbs + ((octY u).natAbs - 1) < n := by omega
        let t : OctSubTri n :=
          ((true, decide (0 ≤ octY u), decide (0 ≤ octZ u)),
           (⟨(octX u).natAbs, hxa_lt⟩, ⟨(octY u).natAbs - 1, by omega⟩))
        have hu_eq : octTriAll n hn t 1 = u := by
          obtain ⟨hx1, hy1, hz1⟩ := octTriAll_xyz hn t 1
          refine hvert_ext _ _ ?_ ?_ ?_
          · rw [hx1]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
          · rw [hy1]
            refine hsgn_abs (octY u) (octUnsigned n t 1).2.1 ?_
            dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
          · rw [hz1]
            refine hsgn_abs (octZ u) (octUnsigned n t 1).2.2 ?_
            dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
        refine ⟨octTriAll n hn t 0, (hadj_raw _ _).mpr ⟨t, 1, 0, by decide, hu_eq, rfl⟩, ?_⟩
        rw [(octTriAll_xyz hn t 0).1]
        dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
    · push Not at hx_nn
      have hxu_neg : octX u = -((octX u).natAbs : ℤ) := by
        have h1 : (-octX u).natAbs = (octX u).natAbs := Int.natAbs_neg _
        have h2 := Int.natAbs_of_nonneg (by omega : 0 ≤ -octX u)
        omega
      have hxa_pos : 1 ≤ (octX u).natAbs := by omega
      have hlt_ab : ((octX u).natAbs - 1) + (octY u).natAbs < n := by omega
      let t : OctSubTri n :=
        ((false, decide (0 ≤ octY u), decide (0 ≤ octZ u)),
         (⟨(octX u).natAbs - 1, by omega⟩, ⟨(octY u).natAbs, by omega⟩))
      have hu_eq : octTriAll n hn t 0 = u := by
        obtain ⟨hx0, hy0, hz0⟩ := octTriAll_xyz hn t 0
        refine hvert_ext _ _ ?_ ?_ ?_
        · rw [hx0]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
        · rw [hy0]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp
          exact hsgn_abs (octY u) _ rfl
        · rw [hz0]; dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp
          refine hsgn_abs (octZ u) _ ?_; omega
      refine ⟨octTriAll n hn t 2, (hadj_raw _ _).mpr ⟨t, 0, 2, by decide, hu_eq, rfl⟩, ?_⟩
      rw [(octTriAll_xyz hn t 2).1]
      dsimp only [t, octUnsigned]; simp only [hlt_ab, ↓reduceIte]; dsimp; omega
  -- Symmetrically, reflection `(x, y, z) ↦ (-x, y, z)` preserves adjacency:
  let negXVert : OctSubVert n → OctSubVert n := fun u ↦
    mkOctVert n (-octX u) (octY u) (octZ u) (by
      have h := u.2; change |octX u| + |octY u| + |octZ u| = (n : ℤ) at h
      rwa [abs_neg])
  have hnegX_xyz : ∀ u, octX (negXVert u) = -octX u ∧
      octY (negXVert u) = octY u ∧ octZ (negXVert u) = octZ u :=
    fun u ↦ octXYZ_mkOctVert_local n (-octX u) (octY u) (octZ u) _
  have hnegX_x : ∀ u, octX (negXVert u) = -octX u := fun u ↦ (hnegX_xyz u).1
  have hnegX_inv : ∀ u, negXVert (negXVert u) = u := fun u ↦ by
    obtain ⟨hx1, hy1, hz1⟩ := hnegX_xyz (negXVert u)
    obtain ⟨hx2, hy2, hz2⟩ := hnegX_xyz u
    exact hvert_ext _ _ (by omega) (hy1.trans hy2) (hz1.trans hz2)
  have hnegX_adj : ∀ {u v : OctSubVert n}, P.oneSkeleton.Adj (eV u) (eV v) →
      P.oneSkeleton.Adj (eV (negXVert u)) (eV (negXVert v)) := by
    intro u v hadj
    obtain ⟨t, i, j, hij, rfl, rfl⟩ := (hadj_raw u v).mp hadj
    let t' : OctSubTri n := ((!t.1.1, t.1.2.1, t.1.2.2), t.2)
    have hneg_tri : ∀ m : Fin 3, octTriAll n hn t' m = negXVert (octTriAll n hn t m) := fun m ↦ by
      obtain ⟨hx1, hy1, hz1⟩ := octTriAll_xyz hn t' m
      obtain ⟨hx2, hy2, hz2⟩ := octTriAll_xyz hn t m
      obtain ⟨hx3, hy3, hz3⟩ := hnegX_xyz (octTriAll n hn t m)
      have hu_eq : octUnsigned n t' m = octUnsigned n t m := rfl
      refine hvert_ext _ _ ?_ ?_ ?_
      · rw [hx1, hx3, hx2, hu_eq]
        have hb_eq : t'.1.1 = !t.1.1 := rfl
        rw [hb_eq]
        cases t.1.1 <;> simp
      · rw [hy1, hy3, hy2]; rfl
      · rw [hz1, hz3, hz2]; rfl
    exact (hadj_raw _ _).mpr ⟨t', i, j, hij, hneg_tri i, hneg_tri j⟩
  let vXp : OctSubVert n := mkOctVert n (n : ℤ) 0 0 (by simp)
  let vXm : OctSubVert n := mkOctVert n (-(n : ℤ)) 0 0 (by simp)
  obtain ⟨hvXp_x, hvXp_y, hvXp_z⟩ := octXYZ_mkOctVert_local n (n : ℤ) 0 0 (by simp)
  obtain ⟨hvXm_x, hvXm_y, hvXm_z⟩ := octXYZ_mkOctVert_local n (-(n : ℤ)) 0 0 (by simp)
  change octX vXp = (n : ℤ) at hvXp_x; change octY vXp = 0 at hvXp_y; change octZ vXp = 0 at hvXp_z
  change octX vXm = -(n : ℤ) at hvXm_x; change octY vXm = 0 at hvXm_y; change octZ vXm = 0 at hvXm_z
  have hx_le_n : ∀ u : OctSubVert n, |octX u| ≤ (n : ℤ) := fun u ↦ by
    have h := u.2; change |octX u| + |octY u| + |octZ u| = (n : ℤ) at h
    have := abs_nonneg (octY u); have := abs_nonneg (octZ u); omega
  have hconn := P.oneSkeleton_connected
  have hdist_Xp : ∀ (m : ℕ) (u : OctSubVert n), (n : ℤ) - octX u = (m : ℤ) →
      P.oneSkeleton.dist (eV u) (eV vXp) ≤ m := by
    intro m; induction m with
    | zero =>
      intro u hm
      have hx_eq : octX u = (n : ℤ) := by omega
      have hu_eq : u = vXp := by
        have h := u.2; change |octX u| + |octY u| + |octZ u| = (n : ℤ) at h
        rw [hx_eq, abs_of_nonneg (by positivity)] at h
        have := abs_nonneg (octY u); have := abs_nonneg (octZ u)
        have hy0 : octY u = 0 := abs_eq_zero.mp (by omega)
        have hz0 : octZ u = 0 := abs_eq_zero.mp (by omega)
        exact hvert_ext _ _ (hx_eq.trans hvXp_x.symm) (hy0.trans hvXp_y.symm)
          (hz0.trans hvXp_z.symm)
      rw [hu_eq, SimpleGraph.dist_self]
    | succ m ih =>
      intro u hm
      obtain ⟨u', hadj, hx'⟩ := hstep_up u (by omega)
      calc P.oneSkeleton.dist (eV u) (eV vXp)
          ≤ P.oneSkeleton.dist (eV u) (eV u') + P.oneSkeleton.dist (eV u') (eV vXp) :=
            hconn.dist_triangle
        _ ≤ 1 + m := Nat.add_le_add (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
            (ih u' (by omega))
        _ = m + 1 := Nat.add_comm 1 m
  have hdist_Xm : ∀ u : OctSubVert n,
      (P.oneSkeleton.dist (eV u) (eV vXm) : ℤ) ≤ (n : ℤ) + octX u := by
    intro u
    have hm_nn : 0 ≤ (n : ℤ) + octX u := by linarith [neg_abs_le (octX u), hx_le_n u]
    have hneg_vXp : negXVert vXp = vXm := by
      obtain ⟨hx1, hy1, hz1⟩ := hnegX_xyz vXp
      exact hvert_ext _ _ (by omega) (by omega) (by omega)
    obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist (eV (negXVert u)) (eV vXp)
    have hmap_walk : ∀ {a b : P.Vertex} (p : P.oneSkeleton.Walk a b),
        ∃ q : P.oneSkeleton.Walk (eV (negXVert (eV.symm a))) (eV (negXVert (eV.symm b))),
          q.length = p.length := by
      intro a b p; induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hadj r ihr =>
        obtain ⟨q', hq'⟩ := ihr
        have hadj' : P.oneSkeleton.Adj (eV (eV.symm x)) (eV (eV.symm y)) := by
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ⟨.cons (hnegX_adj hadj') q', congrArg (· + 1) hq'⟩
    obtain ⟨q, hq_len⟩ := hmap_walk w
    have hle1 : P.oneSkeleton.dist (eV u) (eV vXm) ≤ w.length := by
      have hd := SimpleGraph.dist_le q
      simpa only [Equiv.symm_apply_apply, hnegX_inv, hneg_vXp, hq_len] using hd
    have hle2 : w.length ≤ ((n : ℤ) + octX u).toNat := by
      rw [hw_len]
      refine hdist_Xp _ (negXVert u) ?_
      rw [hnegX_x]; omega
    have : (P.oneSkeleton.dist (eV u) (eV vXm) : ℤ) ≤ (((n : ℤ) + octX u).toNat : ℤ) := by
      exact_mod_cast hle1.trans hle2
    omega
  have hdist_Xp_Z : ∀ u : OctSubVert n,
      (P.oneSkeleton.dist (eV u) (eV vXp) : ℤ) ≤ (n : ℤ) - octX u := by
    intro u
    have hm_nn : 0 ≤ (n : ℤ) - octX u := by linarith [le_abs_self (octX u), hx_le_n u]
    have hle := hdist_Xp ((n : ℤ) - octX u).toNat u (by omega)
    have : (P.oneSkeleton.dist (eV u) (eV vXp) : ℤ) ≤ (((n : ℤ) - octX u).toNat : ℤ) := by
      exact_mod_cast hle
    omega
  have hediam : P.oneSkeleton.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  rw [← h2n, ConvexPolytope.combDiam]
  apply le_antisymm
  · obtain ⟨w₁, w₂, hw_diam⟩ := P.oneSkeleton.exists_dist_eq_diam
    rw [← hw_diam]
    obtain ⟨u, rfl⟩ := eV.surjective w₁
    obtain ⟨v, rfl⟩ := eV.surjective w₂
    by_cases hsum_nn : 0 ≤ octX u + octX v
    · have htri : (P.oneSkeleton.dist (eV u) (eV v) : ℤ) ≤
          (P.oneSkeleton.dist (eV u) (eV vXp) : ℤ) + (P.oneSkeleton.dist (eV v) (eV vXp) : ℤ) := by
        rw [SimpleGraph.dist_comm (u := eV v) (v := eV vXp)]
        exact_mod_cast (hconn.dist_triangle :
          P.oneSkeleton.dist (eV u) (eV v) ≤
            P.oneSkeleton.dist (eV u) (eV vXp) + P.oneSkeleton.dist (eV vXp) (eV v))
      have h1 := hdist_Xp_Z u; have h2 := hdist_Xp_Z v
      omega
    · have htri : (P.oneSkeleton.dist (eV u) (eV v) : ℤ) ≤
          (P.oneSkeleton.dist (eV u) (eV vXm) : ℤ) + (P.oneSkeleton.dist (eV v) (eV vXm) : ℤ) := by
        rw [SimpleGraph.dist_comm (u := eV v) (v := eV vXm)]
        exact_mod_cast (hconn.dist_triangle :
          P.oneSkeleton.dist (eV u) (eV v) ≤
            P.oneSkeleton.dist (eV u) (eV vXm) + P.oneSkeleton.dist (eV vXm) (eV v))
      have h1 := hdist_Xm u; have h2 := hdist_Xm v
      omega
  · obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist (eV vXm) (eV vXp)
    have hdx := hwalk_dx p
    simp only [Equiv.symm_apply_apply, hvXm_x, hvXp_x] at hdx
    have habs_2n : |-(n : ℤ) - (n : ℤ)| = 2 * (n : ℤ) := by
      have : -(n : ℤ) - (n : ℤ) = -(2 * (n : ℤ)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs_2n, hp_len] at hdx
    have h2n_le : 2 * n ≤ P.oneSkeleton.dist (eV vXm) (eV vXp) := by exact_mod_cast hdx
    exact h2n_le.trans (SimpleGraph.dist_le_diam hediam)

/-- **Certified Non-Vacuous $K = 0$ Benchmarks on `geodesicOctahedron 3` ($O_3$) and
`geodesicOctahedron 4` ($O_4$)** (`AlexandrovSpectralPolytopes-V7-2026.tex` Table 2 & Appendix A):
- $O_3$: $N_V = 258$, $|E| = 768$, $n_F = 512$, $\Delta = 16$, and
  `roughScaleRatioWeak (geodesicOctahedron 3) < 1 / 4` (Weak calibrated non-vacuity);
- $O_4$: $N_V = 1026$, $|E| = 3072$, $n_F = 2048$, $\Delta = 32$,
  `roughScaleRatioWeak (geodesicOctahedron 4) < uniformTwoPointThreshold` (`= (√2 - 1) / 2`), and
  `roughScaleRatioStrong (geodesicOctahedron 4) < 1 / 2` (Weak + Strong `†` non-vacuity). -/
-- tier: T2
theorem geodesicOctahedron_calibrated_benchmarks :
    (Fintype.card (geodesicOctahedron 3).Vertex = 258 ∧
      (geodesicOctahedron 3).oneSkeleton.edgeFinset.card = 768 ∧
      Fintype.card (geodesicOctahedron 3).Facet = 512 ∧
      (geodesicOctahedron 3).combDiam = 16 ∧
      roughScaleRatioWeak (geodesicOctahedron 3) (by decide) < 1 / 4) ∧
    (Fintype.card (geodesicOctahedron 4).Vertex = 1026 ∧
      (geodesicOctahedron 4).oneSkeleton.edgeFinset.card = 3072 ∧
      Fintype.card (geodesicOctahedron 4).Facet = 2048 ∧
      (geodesicOctahedron 4).combDiam = 32 ∧
      roughScaleRatioWeak (geodesicOctahedron 4) (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong (geodesicOctahedron 4) (by decide) < 1 / 2) := by
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hratio_ub : ∀ k : ℕ, 1 ≤ k →
      let P := geodesicOctahedron k
      boundaryVoronoiRadius P (by decide) / vertexBoundaryDiam P (by decide) ≤
        1 / (Real.sqrt (3 * (octDenomA k : ℝ) - 1) * Real.pi) := by
    intro k hk1
    dsimp only
    set P := geodesicOctahedron k
    obtain ⟨h0, _, _, _, _, _, _, _, _, _, _, hdiam_ge, hR_ub⟩ :=
      lem_geodesic_octahedron_acuteness k
    obtain ⟨hd_ge1, hS_sq, _⟩ := (octRec_bounds k).2.2.2.1 hk1
    have hd_real : (1 : ℝ) ≤ (octDenomA k : ℝ) := by exact_mod_cast hd_ge1
    have h3a_pos : (0 : ℝ) < 3 * (octDenomA k : ℝ) - 1 := by linarith
    have hc_pos : 0 < octInballRadius k := (octNormal_props_and_strict_wall k).1
    have hS_pos : 0 < octSMax k := (octRec_bounds k).1.trans_le (octRec_bounds k).2.1
    have hR_nn : 0 ≤ boundaryVoronoiRadius P (by decide) :=
      boundaryVoronoiRadius_nonneg P (by decide)
    have hquot_eq : (2 * octSMax k / Real.sqrt 3) / (octInballRadius k * Real.pi) =
        1 / (Real.sqrt (3 * (octDenomA k : ℝ) - 1) * Real.pi) := by
      have hrad_nn : 0 ≤ 1 - 4 * octSMax k ^ 2 / 3 := by
        rw [hS_sq]; field_simp [(by linarith : (octDenomA k : ℝ) ≠ 0)]; linarith
      have hsq_eq : ((2 * octSMax k / Real.sqrt 3) / octInballRadius k) ^ 2 =
          (1 / Real.sqrt (3 * (octDenomA k : ℝ) - 1)) ^ 2 := by
        dsimp [octInballRadius]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn,
          hS_sq, div_pow, one_pow, Real.sq_sqrt h3a_pos.le]
        field_simp [(by linarith : (octDenomA k : ℝ) ≠ 0), h3a_pos.ne']
        ring
      have hpos_eq : (2 * octSMax k / Real.sqrt 3) / octInballRadius k =
          1 / Real.sqrt (3 * (octDenomA k : ℝ) - 1) :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
      calc (2 * octSMax k / Real.sqrt 3) / (octInballRadius k * Real.pi)
          = ((2 * octSMax k / Real.sqrt 3) / octInballRadius k) / Real.pi :=
            div_mul_eq_div_div _ _ _
        _ = 1 / (Real.sqrt (3 * (octDenomA k : ℝ) - 1) * Real.pi) := by
            rw [hpos_eq, div_div]
    calc boundaryVoronoiRadius P (by decide) / vertexBoundaryDiam P (by decide)
        ≤ boundaryVoronoiRadius P (by decide) / (octInballRadius k * Real.pi) :=
          div_le_div_of_nonneg_left hR_nn (mul_pos hc_pos Real.pi_pos) hdiam_ge
      _ ≤ (2 * octSMax k / Real.sqrt 3) / (octInballRadius k * Real.pi) :=
          div_le_div_of_nonneg_right hR_ub (mul_pos hc_pos Real.pi_pos).le
      _ = 1 / (Real.sqrt (3 * (octDenomA k : ℝ) - 1) * Real.pi) := hquot_eq
  obtain ⟨_, _, _, hV3, hF3, hE3, _⟩ := lem_geodesic_octahedron_acuteness 3
  obtain ⟨_, _, _, hV4, hF4, hE4, _⟩ := lem_geodesic_octahedron_acuteness 4
  have hub3 := hratio_ub 3 (by decide)
  have hub4 := hratio_ub 4 (by decide)
  have hd3 : (octDenomA 3 : ℝ) = 11 := by exact_mod_cast ((octRec_bounds 3).2.2.2.2.1 rfl).1
  have hd4 : (octDenomA 4 : ℝ) = 43 := by exact_mod_cast ((octRec_bounds 4).2.2.2.2.2 rfl).1
  rw [hd3, show (3 : ℝ) * 11 - 1 = 32 by norm_num] at hub3
  rw [hd4, show (3 : ℝ) * 43 - 1 = 128 by norm_num] at hub4
  have hsq32_gt : (28 / 5 : ℝ) < Real.sqrt 32 := by
    have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  have hsq128_gt : (56 / 5 : ℝ) < Real.sqrt 128 := by
    have h128 : Real.sqrt 128 = 8 * Real.sqrt 2 := by
      rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  have hweak3 : roughScaleRatioWeak (geodesicOctahedron 3) (by decide) < 1 / 4 := by
    unfold roughScaleRatioWeak
    rw [mul_div_assoc]
    have hden_gt : (16 : ℝ) < Real.sqrt 32 * Real.pi := by nlinarith
    have hlt : 4 * (1 / (Real.sqrt 32 * Real.pi)) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_left hub3 (by norm_num)).trans_lt hlt
  have hden4_gt : (32 : ℝ) < Real.sqrt 128 * Real.pi := by nlinarith
  have hweak4 : roughScaleRatioWeak (geodesicOctahedron 4) (by decide) <
      uniformTwoPointThreshold := by
    unfold roughScaleRatioWeak uniformTwoPointThreshold
    rw [mul_div_assoc]
    have h1 : 4 * (1 / (Real.sqrt 128 * Real.pi)) < 1 / 8 := by
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : (1 / 8 : ℝ) < (Real.sqrt 2 - 1) / 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hub4 (by norm_num)).trans_lt (h1.trans h2)
  have hstrong4 : roughScaleRatioStrong (geodesicOctahedron 4) (by decide) < 1 / 2 := by
    unfold roughScaleRatioStrong
    rw [mul_div_assoc, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (div_nonneg
      (boundaryVoronoiRadius_nonneg _ (by decide)) Metric.diam_nonneg)) ?_
    have hlt : 8 * (1 / (Real.sqrt 128 * Real.pi)) < (1 / 2 : ℝ) ^ 2 := by
      rw [mul_one_div, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
        div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left hub4 (by norm_num)).trans_lt hlt
  have h4_3 : (4 : ℕ) ^ 3 = (2 ^ 3) ^ 2 := by norm_num
  have h4_4 : (4 : ℕ) ^ 4 = (2 ^ 4) ^ 2 := by norm_num
  rw [h4_3] at hV3 hF3 hE3
  rw [h4_4] at hV4 hF4 hE4
  exact ⟨⟨hV3.trans v7_octahedron_counts_3.1, hE3.trans v7_octahedron_counts_3.2.1,
      hF3.trans v7_octahedron_counts_3.2.2.1,
      (geodesicOctahedron_combDiam 3).trans v7_octahedron_counts_3.2.2.2, hweak3⟩,
    ⟨hV4.trans v7_octahedron_counts_4.1, hE4.trans v7_octahedron_counts_4.2.1,
      hF4.trans v7_octahedron_counts_4.2.2.1,
      (geodesicOctahedron_combDiam 4).trans v7_octahedron_counts_4.2.2.2, hweak4, hstrong4⟩⟩

/-- Explicit interior-origin witness `(0 : Euc 3) ∈ interior (geodesicOctahedron k).carrier`. -/
-- tier: T1
theorem geodesicOctahedron_zero_mem_interior (k : ℕ) :
    (0 : Euc 3) ∈ interior (geodesicOctahedron k).carrier :=
  (lem_geodesic_octahedron_acuteness k).choose

/-- **Positive Graph Rough-`CD` Non-Vacuity on `geodesicOctahedron k` (`O_3, O_4`)**
(`cor_graph_multiplicative_rough_cd_v7` Part 3, `AlexandrovSpectralPolytopes-V7-2026.tex`
L2060–2065 & `benchmarks_v7.json` where `ς_{∂O_3} ≈ 1.394 < 3 / 2` and `ς_{∂O_4} ≈ 1.409 < 2`). -/
-- tier: T2
theorem geodesicOctahedron_pos_graph_nonvacuity (k : ℕ) :
    let P_k := geodesicOctahedron k
    let c_k := octInballRadius k
    let h0 := geodesicOctahedron_zero_mem_interior k
    0 < c_k ∧
    c_k ≤ 1 ∧
    Metric.closedBall (0 : Euc 3) c_k ⊆ P_k.carrier ∧
    P_k.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 ∧
    posGraphLambdaScale P_k c_k 1 *
        posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos ≤
      4 * octAspectRatio k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) ∧
    (k = 3 →
      4 * octAspectRatio 3 ^ 2 / (Real.sqrt 3 * octInballRadius 3 ^ 4) < 13 / 2 ∧
      (boundaryStretchFactor (geodesicOctahedron 3) ≤ 3 / 2 →
        posGraphLambdaScale (geodesicOctahedron 3) (octInballRadius 3) 1 *
            posGraphWeakScale (geodesicOctahedron 3) (by decide)
              (geodesicOctahedron_zero_mem_interior 3) (octInballRadius 3) 1 one_pos <
          ((geodesicOctahedron 3).combDiam : ℝ))) ∧
    (k = 4 →
      4 * octAspectRatio 4 ^ 2 / (Real.sqrt 3 * octInballRadius 4 ^ 4) < 13 / 2 ∧
      (boundaryStretchFactor (geodesicOctahedron 4) ≤ 2 →
        posGraphLambdaScale (geodesicOctahedron 4) (octInballRadius 4) 1 *
            posGraphWeakScale (geodesicOctahedron 4) (by decide)
              (geodesicOctahedron_zero_mem_interior 4) (octInballRadius 4) 1 one_pos <
          ((geodesicOctahedron 4).combDiam : ℝ))) := by
  dsimp only
  set P_k := geodesicOctahedron k
  set c_k := octInballRadius k
  set h0 := geodesicOctahedron_zero_mem_interior k
  obtain ⟨hsub1, _, _, _, _, hmin_e, _, hrat_le, _, hsupp_in, _, hR_bd⟩ :=
    (lem_geodesic_octahedron_acuteness k).choose_spec
  obtain ⟨hs_pos, hs_le_S, _, _, _, _⟩ := octRec_bounds k
  have hS_pos : 0 < octSMax k := hs_pos.trans_le hs_le_S
  have hrat_nn : 0 ≤ octAspectRatio k := div_nonneg hS_pos.le hs_pos.le
  have hRS_pos : 0 < sphericalVoronoiRadius P_k (by decide) h0 one_pos :=
    sphericalVoronoiRadius_pos P_k (by decide) h0 one_pos
  have hc_pos : 0 < c_k := (octNormal_props_and_strict_wall k).1
  have hc_le1 : c_k ≤ 1 := by
    dsimp [c_k, octInballRadius]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (octSMax k)])
  have hin_sub : Metric.closedBall (0 : Euc 3) c_k ⊆ P_k.carrier :=
    (Metric.closedBall_subset_closedBall hsupp_in).trans
      (closedBall_minInscribedSupport_subset P_k (by decide) h0).1
  have hlmin_pos : 0 < minEdgeLength P_k := minEdgeLength_pos P_k (by decide)
  have hRS_le : sphericalVoronoiRadius P_k (by decide) h0 one_pos ≤
      2 * octSMax k / (Real.sqrt 3 * c_k) := by
    have h1 := sphericalVoronoiRadius_le_boundaryVoronoiRadius_div P_k (by decide) h0 hc_pos
      hc_le1 hin_sub hsub1 one_pos
    calc sphericalVoronoiRadius P_k (by decide) h0 one_pos
        ≤ (1 / c_k) * (2 * octSMax k / Real.sqrt 3) :=
          h1.trans (mul_le_mul_of_nonneg_left hR_bd (by positivity))
      _ = 2 * octSMax k / (Real.sqrt 3 * c_k) := by ring
  have hRS_div_lmin : sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k ≤
      octAspectRatio k / (Real.sqrt 3 * c_k) := by
    calc sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k
        ≤ (2 * octSMax k / (Real.sqrt 3 * c_k)) / minEdgeLength P_k :=
          div_le_div_of_nonneg_right hRS_le hlmin_pos.le
      _ ≤ (2 * octSMax k / (Real.sqrt 3 * c_k)) / (2 * octSMin k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmin_e
      _ = octAspectRatio k / (Real.sqrt 3 * c_k) := by
          dsimp [octAspectRatio]
          field_simp [hs_pos.ne', hc_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hς_nn : 0 ≤ boundaryStretchFactor P_k :=
    zero_le_one.trans (one_le_boundaryStretchFactor P_k (by decide))
  have hprod_le : posGraphLambdaScale P_k c_k 1 *
      posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos ≤
      4 * octAspectRatio k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) := by
    unfold posGraphLambdaScale posGraphWeakScale
    have hΛ_le : maxEdgeLength P_k / minEdgeLength P_k * boundaryStretchFactor P_k *
        (1 / c_k) ^ 2 ≤ octAspectRatio k * boundaryStretchFactor P_k * (1 / c_k) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat_le hς_nn) (by positivity)
    have hh_le : 4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
        sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k ≤
        4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
          (octAspectRatio k / (Real.sqrt 3 * c_k)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRS_div_lmin (by positivity)
    calc (maxEdgeLength P_k / minEdgeLength P_k * boundaryStretchFactor P_k * (1 / c_k) ^ 2) *
          (4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
            sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k)
        ≤ (octAspectRatio k * boundaryStretchFactor P_k * (1 / c_k) ^ 2) *
            (4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
              (octAspectRatio k / (Real.sqrt 3 * c_k))) :=
          mul_le_mul hΛ_le hh_le (by positivity)
            (mul_nonneg (mul_nonneg (div_nonneg (hs_pos.trans_le hs_le_S).le hs_pos.le) hς_nn)
              (by positivity))
      _ = 4 * octAspectRatio k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) := by
          field_simp [hc_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hsq3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hc_pos, hc_le1, hin_sub, hsub1, hprod_le, fun hk3 ↦ ?_, fun hk4 ↦ ?_⟩
  · subst hk3
    have hd3 : (octDenomA 3 : ℝ) = 11 := by exact_mod_cast ((octRec_bounds 3).2.2.2.2.1 rfl).1
    have hS3_sq : octSMax 3 ^ 2 = 1 / 44 := by
      rw [((octRec_bounds 3).2.2.2.1 (by decide)).2.1, hd3]; norm_num
    have hc3_sq : c_k ^ 2 = 32 / 33 := by
      dsimp [c_k, octInballRadius]
      rw [Real.sq_sqrt (by rw [hS3_sq]; norm_num), hS3_sq]; norm_num
    have hc3_4 : c_k ^ 4 = 1024 / 1089 := by
      calc c_k ^ 4 = (c_k ^ 2) ^ 2 := by ring
        _ = 1024 / 1089 := by rw [hc3_sq]; norm_num
    have hrat3 : octAspectRatio 3 < 162 / 100 := ((octRec_bounds 3).2.2.2.2.1 rfl).2
    have hrat3_sq : octAspectRatio 3 ^ 2 < (162 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hrat3 hrat_nn (by decide : 2 ≠ 0)
    have hden3 : (173 / 100 : ℝ) * (1024 / 1089) < Real.sqrt 3 * c_k ^ 4 := by
      rw [← hc3_4]
      exact mul_lt_mul_of_pos_right hsq3 (pow_pos hc_pos 4)
    have hcoef3 : 4 * octAspectRatio 3 ^ 2 / (Real.sqrt 3 * c_k ^ 4) < 13 / 2 := by
      rw [div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hc_pos 4))]
      have hnum : 4 * (162 / 100 : ℝ) ^ 2 < (13 / 2) * ((173 / 100) * (1024 / 1089)) := by norm_num
      linarith
    refine ⟨hcoef3, fun hς_le ↦ ?_⟩
    have hς_sq : boundaryStretchFactor P_k ^ 2 ≤ 9 / 4 := by
      have := pow_le_pow_left₀ hς_nn hς_le 2; linarith
    have hcomb3 : (P_k.combDiam : ℝ) = 16 := by
      exact_mod_cast geodesicOctahedron_calibrated_benchmarks.1.2.2.2.1
    have hrew : 4 * octAspectRatio 3 ^ 2 * boundaryStretchFactor P_k ^ 2 /
        (Real.sqrt 3 * c_k ^ 4) =
        (4 * octAspectRatio 3 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
          boundaryStretchFactor P_k ^ 2 := by ring
    have hmul : (4 * octAspectRatio 3 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
        boundaryStretchFactor P_k ^ 2 < (13 / 2 : ℝ) * (9 / 4) := by
      have hς_pos : 0 < boundaryStretchFactor P_k ^ 2 :=
        sq_pos_of_pos (zero_lt_one.trans_le (one_le_boundaryStretchFactor P_k (by decide)))
      calc (4 * octAspectRatio 3 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) * boundaryStretchFactor P_k ^ 2
          < (13 / 2 : ℝ) * boundaryStretchFactor P_k ^ 2 := mul_lt_mul_of_pos_right hcoef3 hς_pos
        _ ≤ (13 / 2 : ℝ) * (9 / 4) := by linarith
    linarith [hprod_le, hrew, hcomb3]
  · subst hk4
    have hd4 : (octDenomA 4 : ℝ) = 43 := by exact_mod_cast ((octRec_bounds 4).2.2.2.2.2 rfl).1
    have hS4_sq : octSMax 4 ^ 2 = 1 / 172 := by
      rw [((octRec_bounds 4).2.2.2.1 (by decide)).2.1, hd4]; norm_num
    have hc4_sq : c_k ^ 2 = 128 / 129 := by
      dsimp [c_k, octInballRadius]
      rw [Real.sq_sqrt (by rw [hS4_sq]; norm_num), hS4_sq]; norm_num
    have hc4_4 : c_k ^ 4 = 16384 / 16641 := by
      calc c_k ^ 4 = (c_k ^ 2) ^ 2 := by ring
        _ = 16384 / 16641 := by rw [hc4_sq]; norm_num
    have hrat4 : octAspectRatio 4 < 164 / 100 := ((octRec_bounds 4).2.2.2.2.2 rfl).2
    have hrat4_sq : octAspectRatio 4 ^ 2 < (164 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hrat4 hrat_nn (by decide : 2 ≠ 0)
    have hden4 : (173 / 100 : ℝ) * (16384 / 16641) < Real.sqrt 3 * c_k ^ 4 := by
      rw [← hc4_4]
      exact mul_lt_mul_of_pos_right hsq3 (pow_pos hc_pos 4)
    have hcoef4 : 4 * octAspectRatio 4 ^ 2 / (Real.sqrt 3 * c_k ^ 4) < 13 / 2 := by
      rw [div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hc_pos 4))]
      have hnum : 4 * (164 / 100 : ℝ) ^ 2 < (13 / 2) * ((173 / 100) * (16384 / 16641)) := by
        norm_num
      linarith
    refine ⟨hcoef4, fun hς_le ↦ ?_⟩
    have hς_sq : boundaryStretchFactor P_k ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ hς_nn hς_le 2; linarith
    have hcomb4 : (P_k.combDiam : ℝ) = 32 := by
      exact_mod_cast geodesicOctahedron_calibrated_benchmarks.2.2.2.2.1
    have hrew : 4 * octAspectRatio 4 ^ 2 * boundaryStretchFactor P_k ^ 2 /
        (Real.sqrt 3 * c_k ^ 4) =
        (4 * octAspectRatio 4 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
          boundaryStretchFactor P_k ^ 2 := by ring
    have hmul : (4 * octAspectRatio 4 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
        boundaryStretchFactor P_k ^ 2 < (13 / 2 : ℝ) * 4 := by
      have hς_pos : 0 < boundaryStretchFactor P_k ^ 2 :=
        sq_pos_of_pos (zero_lt_one.trans_le (one_le_boundaryStretchFactor P_k (by decide)))
      calc (4 * octAspectRatio 4 ^ 2 / (Real.sqrt 3 * c_k ^ 4)) * boundaryStretchFactor P_k ^ 2
          < (13 / 2 : ℝ) * boundaryStretchFactor P_k ^ 2 := mul_lt_mul_of_pos_right hcoef4 hς_pos
        _ ≤ (13 / 2 : ℝ) * 4 := by linarith
    linarith [hprod_le, hrew, hcomb4]

end GeodesicOctahedron

/-! ### 3. 3D & 4D Prolate-Spheroid Hulls `prolateSpheroidHex3` & `prolateSpheroidIco4`
(`E_3(a, L)`, `E_4(a, L)`, `ALERT-6`) -/

section ProlateSpheroidBenchmarks

/-- Embeds a horizontal cross-section vector `u : Euc m` and vertical height `w : ℝ` into
`Euc (m + 1)`. -/
def prolateSliceEmbed {m : ℕ} (u : Euc m) (w : ℝ) : Euc (m + 1) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp w)

/-- Extracts the first `m` horizontal coordinates of `x : Euc (m + 1)`. -/
def prolateSliceHead {m : ℕ} (x : Euc (m + 1)) : Euc m :=
  WithLp.toLp 2 (fun i : Fin m ↦ x.ofLp (Fin.castSucc i))

/-- Extracts the last (`(m + 1)`-th) vertical coordinate of `x : Euc (m + 1)`. -/
def prolateSliceHeight {m : ℕ} (x : Euc (m + 1)) : ℝ :=
  x.ofLp (Fin.last m)

-- tier: T1
lemma prolateSlice_props {m : ℕ} :
    (∀ (u : Euc m) (w : ℝ), prolateSliceHead (prolateSliceEmbed u w) = u) ∧
    (∀ (u : Euc m) (w : ℝ), prolateSliceHeight (prolateSliceEmbed u w) = w) ∧
    (∀ x : Euc (m + 1), prolateSliceEmbed (prolateSliceHead x) (prolateSliceHeight x) = x) ∧
    (∀ (u₁ u₂ : Euc m) (w₁ w₂ : ℝ),
      prolateSliceEmbed u₁ w₁ + prolateSliceEmbed u₂ w₂ =
        prolateSliceEmbed (u₁ + u₂) (w₁ + w₂)) ∧
    (∀ (u₁ u₂ : Euc m) (w₁ w₂ : ℝ),
      prolateSliceEmbed u₁ w₁ - prolateSliceEmbed u₂ w₂ =
        prolateSliceEmbed (u₁ - u₂) (w₁ - w₂)) ∧
    (∀ (c : ℝ) (u : Euc m) (w : ℝ),
      c • prolateSliceEmbed u w = prolateSliceEmbed (c • u) (c * w)) ∧
    (∀ x y : Euc (m + 1),
      ⟪x, y⟫ = ⟪prolateSliceHead x, prolateSliceHead y⟫ +
        prolateSliceHeight x * prolateSliceHeight y) ∧
    (∀ x : Euc (m + 1),
      ‖x‖ ^ 2 = ‖prolateSliceHead x‖ ^ 2 + prolateSliceHeight x ^ 2) := by
  have hhead : ∀ (u : Euc m) (w : ℝ), prolateSliceHead (prolateSliceEmbed u w) = u := by
    intro u w; ext i; simp [prolateSliceHead, prolateSliceEmbed, Fin.snoc_castSucc]
  have hheight : ∀ (u : Euc m) (w : ℝ), prolateSliceHeight (prolateSliceEmbed u w) = w := by
    intro u w; simp [prolateSliceHeight, prolateSliceEmbed, Fin.snoc_last]
  have heta : ∀ x : Euc (m + 1),
      prolateSliceEmbed (prolateSliceHead x) (prolateSliceHeight x) = x := by
    intro x; ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [prolateSliceEmbed, prolateSliceHead, Fin.snoc_castSucc]
    · simp [prolateSliceEmbed, prolateSliceHeight, Fin.snoc_last]
  have hadd : ∀ (u₁ u₂ : Euc m) (w₁ w₂ : ℝ),
      prolateSliceEmbed u₁ w₁ + prolateSliceEmbed u₂ w₂ =
        prolateSliceEmbed (u₁ + u₂) (w₁ + w₂) := by
    intro u₁ u₂ w₁ w₂; ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
      simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
  have hsub : ∀ (u₁ u₂ : Euc m) (w₁ w₂ : ℝ),
      prolateSliceEmbed u₁ w₁ - prolateSliceEmbed u₂ w₂ =
        prolateSliceEmbed (u₁ - u₂) (w₁ - w₂) := by
    intro u₁ u₂ w₁ w₂; ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
      simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
  have hsmul : ∀ (c : ℝ) (u : Euc m) (w : ℝ),
      c • prolateSliceEmbed u w = prolateSliceEmbed (c • u) (c * w) := by
    intro c u w; ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
      simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
  have hinner : ∀ x y : Euc (m + 1),
      ⟪x, y⟫ = ⟪prolateSliceHead x, prolateSliceHead y⟫ +
        prolateSliceHeight x * prolateSliceHeight y := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin m, inner ℝ (x.ofLp i.castSucc) (y.ofLp i.castSucc)) =
        ∑ i : Fin m, inner ℝ ((prolateSliceHead x).ofLp i) ((prolateSliceHead y).ofLp i) := rfl
    have hlast : inner ℝ (x.ofLp (Fin.last m)) (y.ofLp (Fin.last m)) =
        prolateSliceHeight x * prolateSliceHeight y := by
      change y.ofLp (Fin.last m) * x.ofLp (Fin.last m) = _
      exact mul_comm _ _
    rw [hsum, hlast]
  have hnorm : ∀ x : Euc (m + 1),
      ‖x‖ ^ 2 = ‖prolateSliceHead x‖ ^ 2 + prolateSliceHeight x ^ 2 := by
    intro x
    calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
      _ = ⟪prolateSliceHead x, prolateSliceHead x⟫ +
            prolateSliceHeight x * prolateSliceHeight x := hinner x x
      _ = ‖prolateSliceHead x‖ ^ 2 + prolateSliceHeight x ^ 2 := by
            rw [real_inner_self_eq_norm_sq]; ring
  exact ⟨hhead, hheight, heta, hadd, hsub, hsmul, hinner, hnorm⟩

/-- Prolate ellipsoid quadratic form $\sum_{i < m} x_i^2 + (x_m / a)^2$ on `Euc (m + 1)`. -/
def prolateQuad {m : ℕ} (a : ℝ) (x : Euc (m + 1)) : ℝ :=
  ‖prolateSliceHead x‖ ^ 2 + (prolateSliceHeight x / a) ^ 2

/-- Outward ellipsoid gradient `(2 x_0, ..., 2 x_{m-1}, 2 x_m / a^2)` on `Euc (m + 1)`. -/
def prolateGrad {m : ℕ} (a : ℝ) (x : Euc (m + 1)) : Euc (m + 1) :=
  prolateSliceEmbed ((2 : ℝ) • prolateSliceHead x) (2 * prolateSliceHeight x / a ^ 2)

-- tier: T1
lemma prolateQuad_props {m : ℕ} {a : ℝ} (ha : 0 < a) :
    (∀ x : Euc (m + 1), 0 ≤ prolateQuad a x) ∧
    (∀ x : Euc (m + 1), prolateQuad a x = 0 ↔ x = 0) ∧
    (∀ (c : ℝ) (x : Euc (m + 1)), prolateQuad a (c • x) = c ^ 2 * prolateQuad a x) ∧
    (∀ x y : Euc (m + 1),
      prolateQuad a x + prolateQuad a y - ⟪prolateGrad a x, y⟫ = prolateQuad a (x - y)) ∧
    (∀ (x w : Euc (m + 1)) (t : ℝ),
      prolateQuad a (x + t • w) =
        prolateQuad a x + t * ⟪prolateGrad a x, w⟫ + t ^ 2 * prolateQuad a w) ∧
    Convex ℝ {x : Euc (m + 1) | prolateQuad a x ≤ 1} := by
  obtain ⟨hhead, hheight, heta, hadd, hsub, hsmul, hinner, _⟩ := @prolateSlice_props m
  have hhead_lin : ∀ (c₁ c₂ : ℝ) (x y : Euc (m + 1)),
      prolateSliceHead (c₁ • x + c₂ • y) =
        c₁ • prolateSliceHead x + c₂ • prolateSliceHead y := by
    intro c₁ c₂ x y
    conv_lhs => rw [← heta x, ← heta y, hsmul, hsmul, hadd, hhead]
  have hheight_lin : ∀ (c₁ c₂ : ℝ) (x y : Euc (m + 1)),
      prolateSliceHeight (c₁ • x + c₂ • y) =
        c₁ * prolateSliceHeight x + c₂ * prolateSliceHeight y := by
    intro c₁ c₂ x y
    conv_lhs => rw [← heta x, ← heta y, hsmul, hsmul, hadd, hheight]
  have hnn : ∀ x : Euc (m + 1), 0 ≤ prolateQuad a x := fun x ↦ by
    dsimp [prolateQuad]; positivity
  have hzero : ∀ x : Euc (m + 1), prolateQuad a x = 0 ↔ x = 0 := fun x ↦ by
    constructor
    · intro h0
      dsimp [prolateQuad] at h0
      have hu0 : ‖prolateSliceHead x‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (prolateSliceHeight x / a)]) (sq_nonneg _)
      have hw0 : (prolateSliceHeight x / a) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖prolateSliceHead x‖]) (sq_nonneg _)
      have hu : prolateSliceHead x = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hu0)
      have hw : prolateSliceHeight x = 0 :=
        (div_eq_zero_iff.mp (eq_zero_of_pow_eq_zero hw0)).resolve_right ha.ne'
      rw [← heta x, hu, hw]
      ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
        simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
    · rintro rfl
      have h0e : (0 : Euc (m + 1)) = prolateSliceEmbed 0 0 := by
        ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
          simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
      rw [h0e]; dsimp [prolateQuad]; rw [hhead, hheight]; simp
  have hsmul_q : ∀ (c : ℝ) (x : Euc (m + 1)),
      prolateQuad a (c • x) = c ^ 2 * prolateQuad a x := fun c x ↦ by
    conv_lhs => rw [← heta x, hsmul]
    dsimp [prolateQuad]
    rw [hhead, hheight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [ha.ne']
  have hgrad_diff : ∀ x y : Euc (m + 1),
      prolateQuad a x + prolateQuad a y - ⟪prolateGrad a x, y⟫ = prolateQuad a (x - y) := by
    intro x y
    have hxy : x - y = prolateSliceEmbed (prolateSliceHead x - prolateSliceHead y)
        (prolateSliceHeight x - prolateSliceHeight y) := by
      conv_lhs => rw [← heta x, ← heta y, hsub]
    dsimp [prolateQuad, prolateGrad]
    rw [hinner, hhead, hheight, real_inner_smul_left, hxy, hhead, hheight, norm_sub_sq_real]
    field_simp [ha.ne']; ring
  have hquad_exp : ∀ (x w : Euc (m + 1)) (t : ℝ),
      prolateQuad a (x + t • w) =
        prolateQuad a x + t * ⟪prolateGrad a x, w⟫ + t ^ 2 * prolateQuad a w := by
    intro x w t
    have h1 : x + t • w = (1 : ℝ) • x + t • w := by simp
    dsimp [prolateQuad, prolateGrad]
    rw [h1, hhead_lin, hheight_lin, one_smul, one_mul, hinner, hhead, hheight,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, inner_smul_right]
    field_simp [ha.ne']; ring
  have hconv : Convex ℝ {x : Euc (m + 1) | prolateQuad a x ≤ 1} := by
    intro x hx y hy α β hα hβ hαβ
    show prolateQuad a (α • x + β • y) ≤ 1
    dsimp [prolateQuad]
    rw [hhead_lin, hheight_lin]
    have hu_sq : ‖α • prolateSliceHead x + β • prolateSliceHead y‖ ^ 2 ≤
        α * ‖prolateSliceHead x‖ ^ 2 + β * ‖prolateSliceHead y‖ ^ 2 := by
      have hid : α * ‖prolateSliceHead x‖ ^ 2 + β * ‖prolateSliceHead y‖ ^ 2 -
          ‖α • prolateSliceHead x + β • prolateSliceHead y‖ ^ 2 =
            α * β * ‖prolateSliceHead x - prolateSliceHead y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right]
        have hβ_eq : β = 1 - α := by linarith
        rw [hβ_eq]; ring
      have hnn_u :=
        mul_nonneg (mul_nonneg hα hβ) (sq_nonneg ‖prolateSliceHead x - prolateSliceHead y‖)
      linarith
    have hw_sq : ((α * prolateSliceHeight x + β * prolateSliceHeight y) / a) ^ 2 ≤
        α * (prolateSliceHeight x / a) ^ 2 + β * (prolateSliceHeight y / a) ^ 2 := by
      have hdiv : (α * prolateSliceHeight x + β * prolateSliceHeight y) / a =
          α * (prolateSliceHeight x / a) + β * (prolateSliceHeight y / a) := by ring
      rw [hdiv]
      have hid : α * (prolateSliceHeight x / a) ^ 2 + β * (prolateSliceHeight y / a) ^ 2 -
          (α * (prolateSliceHeight x / a) + β * (prolateSliceHeight y / a)) ^ 2 =
            α * β * (prolateSliceHeight x / a - prolateSliceHeight y / a) ^ 2 := by
        have hβ_eq : β = 1 - α := by linarith
        rw [hβ_eq]; ring
      have hnn_w := mul_nonneg (mul_nonneg hα hβ)
        (sq_nonneg (prolateSliceHeight x / a - prolateSliceHeight y / a))
      linarith
    have hx' : ‖prolateSliceHead x‖ ^ 2 + (prolateSliceHeight x / a) ^ 2 ≤ 1 := hx
    have hy' : ‖prolateSliceHead y‖ ^ 2 + (prolateSliceHeight y / a) ^ 2 ≤ 1 := hy
    have hx_m := mul_le_of_le_one_right hα hx'
    have hy_m := mul_le_of_le_one_right hβ hy'
    linarith
  exact ⟨hnn, hzero, hsmul_q, hgrad_diff, hquad_exp, hconv⟩

/-- Ring height $z_\ell = -a + \frac{2a(\ell + 1)}{L + 1}$ (`ℓ : Fin L`). -/
def prolateRingHeight (a : ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  -a + 2 * a * ((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1)

/-- Ring cross-section radius $r_\ell = \sqrt{1 - (z_\ell / a)^2}$ (`ℓ : Fin L`). -/
def prolateRingRadius (a : ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  Real.sqrt (1 - (prolateRingHeight a L ℓ / a) ^ 2)

/-- Generating vertex map of a prolate-spheroid hull: north/south poles `(0, ±a)` together with
`L` horizontal rings `r_ℓ • sliceUnit ℓ j` at heights `z_ℓ`. -/
def prolatePos {m : ℕ} {J : Type*} (a : ℝ) (L : ℕ) (sliceUnit : Fin L → J → Euc m) :
    Bool ⊕ (Fin L × J) → Euc (m + 1)
  | Sum.inl true => prolateSliceEmbed 0 a
  | Sum.inl false => prolateSliceEmbed 0 (-a)
  | Sum.inr (ℓ, j) =>
      prolateSliceEmbed (prolateRingRadius a L ℓ • sliceUnit ℓ j) (prolateRingHeight a L ℓ)

-- tier: T2
lemma prolateRing_bounds {a : ℝ} {L : ℕ} (ha : 0 < a) (ℓ : Fin L) :
    -a < prolateRingHeight a L ℓ ∧
    prolateRingHeight a L ℓ < a ∧
    0 < prolateRingRadius a L ℓ ∧
    prolateRingRadius a L ℓ ≤ 1 ∧
    prolateRingRadius a L ℓ ^ 2 + (prolateRingHeight a L ℓ / a) ^ 2 = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hℓ_lt : ((ℓ.1 : ℝ) + 1) < (L : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right ℓ.2 1
  have hfrac_pos : 0 < ((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1) := div_pos (by positivity) hL_pos
  have hfrac_lt1 : ((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1) < 1 := (div_lt_one hL_pos).mpr hℓ_lt
  have hz_gt : -a < prolateRingHeight a L ℓ := by
    dsimp [prolateRingHeight]
    rw [show 2 * a * ((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1) =
      2 * a * (((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1)) by ring]
    nlinarith
  have hz_lt : prolateRingHeight a L ℓ < a := by
    dsimp [prolateRingHeight]
    rw [show 2 * a * ((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1) =
      2 * a * (((ℓ.1 : ℝ) + 1) / ((L : ℝ) + 1)) by ring]
    nlinarith
  have hdiv_sq_lt1 : (prolateRingHeight a L ℓ / a) ^ 2 < 1 := by
    have habs : |prolateRingHeight a L ℓ / a| < 1 := by
      rw [abs_div, abs_of_pos ha, div_lt_one ha]
      exact abs_lt.mpr ⟨hz_gt, hz_lt⟩
    simpa [sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg _) (by decide : 2 ≠ 0)
  have hrad_pos : 0 < prolateRingRadius a L ℓ :=
    Real.sqrt_pos.mpr (by linarith)
  have hrad_le1 : prolateRingRadius a L ℓ ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (prolateRingHeight a L ℓ / a)])
  have hrad_sq : prolateRingRadius a L ℓ ^ 2 + (prolateRingHeight a L ℓ / a) ^ 2 = 1 := by
    dsimp [prolateRingRadius]
    rw [Real.sq_sqrt (by linarith)]
    ring
  exact ⟨hz_gt, hz_lt, hrad_pos, hrad_le1, hrad_sq⟩

-- tier: T2
lemma prolatePos_hull_props {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {a : ℝ} {L : ℕ} (ha : 1 ≤ a) (hL : 1 ≤ L) (sliceUnit : Fin L → J → Euc m)
    (hunit : ∀ ℓ j, ‖sliceUnit ℓ j‖ = 1)
    (hinj_slice : ∀ ℓ, Function.Injective (sliceUnit ℓ))
    (hball0 : ∃ r₀ > 0, Metric.closedBall (0 : Euc m) r₀ ⊆
      convexHull ℝ (Set.range (sliceUnit ⟨0, hL⟩))) :
    (∀ idx, prolateQuad a (prolatePos a L sliceUnit idx) = 1) ∧
    Function.Injective (prolatePos a L sliceUnit) ∧
    (0 : Euc (m + 1)) ∈ interior (convexHull ℝ (Set.range (prolatePos a L sliceUnit))) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨hhead, hheight, heta, hadd, _, hsmul, _, hnorm_sq⟩ := @prolateSlice_props m
  have hquad_eq1 : ∀ idx, prolateQuad a (prolatePos a L sliceUnit idx) = 1 := by
    rintro (b | ⟨ℓ, j⟩)
    · cases b <;>
        (dsimp [prolatePos, prolateQuad];
         rw [hhead, hheight, norm_zero]; field_simp [ha_pos.ne']; ring)
    · obtain ⟨_, _, _, _, hsq⟩ := prolateRing_bounds ha_pos ℓ
      dsimp [prolatePos, prolateQuad]
      rw [hhead, hheight, norm_smul, Real.norm_eq_abs, hunit ℓ j, mul_one, sq_abs]
      exact hsq
  have hinj : Function.Injective (prolatePos a L sliceUnit) := by
    intro idx₁ idx₂ heq
    have hh_eq := congrArg prolateSliceHeight heq
    rcases idx₁ with b₁ | ⟨ℓ₁, j₁⟩ <;> rcases idx₂ with b₂ | ⟨ℓ₂, j₂⟩
    · cases b₁ <;> cases b₂
      · rfl
      · dsimp [prolatePos] at hh_eq; rw [hheight, hheight] at hh_eq; linarith
      · dsimp [prolatePos] at hh_eq; rw [hheight, hheight] at hh_eq; linarith
      · rfl
    · obtain ⟨hz_gt, hz_lt, _, _, _⟩ := prolateRing_bounds ha_pos ℓ₂
      cases b₁ <;> (dsimp [prolatePos] at hh_eq; rw [hheight, hheight] at hh_eq; linarith)
    · obtain ⟨hz_gt, hz_lt, _, _, _⟩ := prolateRing_bounds ha_pos ℓ₁
      cases b₂ <;> (dsimp [prolatePos] at hh_eq; rw [hheight, hheight] at hh_eq; linarith)
    · dsimp [prolatePos] at hh_eq
      rw [hheight, hheight] at hh_eq
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hℓ_eq_real : (ℓ₁.1 : ℝ) = (ℓ₂.1 : ℝ) := by
        dsimp [prolateRingHeight] at hh_eq
        have hmul := congrArg (· * ((L : ℝ) + 1)) hh_eq
        field_simp [hL1.ne'] at hmul
        nlinarith
      have hℓ_eq : ℓ₁ = ℓ₂ := Fin.ext (Nat.cast_injective hℓ_eq_real)
      subst hℓ_eq
      have hu_eq := congrArg prolateSliceHead heq
      dsimp [prolatePos] at hu_eq
      rw [hhead, hhead] at hu_eq
      have hr_pos : 0 < prolateRingRadius a L ℓ₁ := (prolateRing_bounds ha_pos ℓ₁).2.2.1
      have hs_eq : sliceUnit ℓ₁ j₁ = sliceUnit ℓ₁ j₂ := by
        have h1 := congrArg ((prolateRingRadius a L ℓ₁)⁻¹ • ·) hu_eq
        rwa [inv_smul_smul₀ hr_pos.ne', inv_smul_smul₀ hr_pos.ne'] at h1
      exact congrArg (fun j ↦ Sum.inr (ℓ₁, j)) (hinj_slice ℓ₁ hs_eq)
  -- Origin interiority via ring `0` + north/south poles:
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hball0
  let ℓ₀ : Fin L := ⟨0, hL⟩
  obtain ⟨hz₀_gt, hz₀_lt, hr_ring_pos, _, _⟩ := prolateRing_bounds ha_pos ℓ₀
  set z₀ := prolateRingHeight a L ℓ₀
  set r_ring := prolateRingRadius a L ℓ₀
  set δ_z : ℝ := (a - |z₀|) / 2
  have hδz_pos : 0 < δ_z := by
    dsimp [δ_z]; linarith [abs_lt.mpr ⟨hz₀_gt, hz₀_lt⟩]
  set δ : ℝ := min (r_ring * r₀ / 2) δ_z
  have hδ_pos : 0 < δ := lt_min (by positivity) hδz_pos
  have hball_in : Metric.ball (0 : Euc (m + 1)) δ ⊆
      convexHull ℝ (Set.range (prolatePos a L sliceUnit)) := by
    intro x hx
    have hx_norm : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx_sq := hnorm_sq x
    have hu_le : ‖prolateSliceHead x‖ ≤ r_ring * r₀ / 2 := by
      have hsq_u : ‖prolateSliceHead x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hx_sq]; linarith [sq_nonneg (prolateSliceHeight x)]
      have h1 : ‖prolateSliceHead x‖ ≤ ‖x‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_u
      exact h1.trans (hx_norm.le.trans (min_le_left _ _))
    have hw_le : |prolateSliceHeight x| ≤ δ_z := by
      have h1 : |prolateSliceHeight x| ≤ ‖x‖ := by
        have hsq : |prolateSliceHeight x| ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [sq_abs, hx_sq]; linarith [sq_nonneg ‖prolateSliceHead x‖]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
      exact h1.trans (hx_norm.le.trans (min_le_right _ _))
    set u := prolateSliceHead x
    set w := prolateSliceHeight x
    let u' : Euc m := (2 / r_ring) • u
    have hu'_mem : u' ∈ convexHull ℝ (Set.range (sliceUnit ℓ₀)) := by
      refine hr₀_sub ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc (2 / r_ring) * ‖u‖
          ≤ (2 / r_ring) * (r_ring * r₀ / 2) :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = r₀ := by field_simp [hr_ring_pos.ne']
    -- Push `u'` into `convexHull ℝ (Set.range (prolatePos ...))` on ring `ℓ₀`:
    have hring_mem : prolateSliceEmbed (r_ring • u') z₀ ∈
        convexHull ℝ (Set.range (prolatePos a L sliceUnit)) := by
      classical
      rw [convexHull_eq] at hu'_mem
      obtain ⟨ι, s, wt, q, hwt₀, hwt₁, hq_mem, hu'_cm⟩ := hu'_mem
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt₁] at hu'_cm
      have hlin_sum : ∀ (f : ι → Euc m) (t : Finset ι),
          prolateSliceEmbed (r_ring • ∑ i ∈ t, wt i • f i) ((∑ i ∈ t, wt i) * z₀) =
            ∑ i ∈ t, wt i • prolateSliceEmbed (r_ring • f i) z₀ := by
        intro f t
        induction t using Finset.induction_on with
        | empty =>
          ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;>
            simp [prolateSliceEmbed, Fin.snoc_castSucc, Fin.snoc_last]
        | @insert i₀ t' hi₀ ih =>
          rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, Finset.sum_insert hi₀,
            smul_add, add_mul, ← hadd, ih, hsmul, smul_comm r_ring (wt i₀)]
      rw [← hu'_cm, ← one_mul z₀, ← hwt₁, hlin_sum q s]
      refine (convex_convexHull ℝ (Set.range (prolatePos a L sliceUnit))).sum_mem
        hwt₀ hwt₁ fun i hi ↦ ?_
      obtain ⟨j, hj⟩ := hq_mem i hi
      rw [← hj]
      exact subset_convexHull ℝ (Set.range (prolatePos a L sliceUnit)) ⟨Sum.inr (ℓ₀, j), rfl⟩
    set c_p : ℝ := 1 / 4 + (w - z₀ / 2) / (2 * a)
    set c_m : ℝ := 1 / 4 - (w - z₀ / 2) / (2 * a)
    have hdiff_abs : |w - z₀ / 2| ≤ a / 2 := by
      have htri : |w - z₀ / 2| ≤ |w| + |z₀| / 2 := by
        calc |w - z₀ / 2| = |w + (-z₀ / 2)| := by ring_nf
          _ ≤ |w| + |-z₀ / 2| := abs_add_le _ _
          _ = |w| + |z₀| / 2 := by rw [abs_div, abs_neg, abs_two]
      dsimp [δ_z] at hw_le
      linarith
    have h2a_pos : 0 < 2 * a := by linarith
    have hdiv_le : |(w - z₀ / 2) / (2 * a)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos h2a_pos]
      exact (div_le_div_iff₀ h2a_pos (by norm_num)).mpr (by linarith)
    have hcp_nn : 0 ≤ c_p := by dsimp [c_p]; linarith [(abs_le.mp hdiv_le).1]
    have hcm_nn : 0 ≤ c_m := by dsimp [c_m]; linarith [(abs_le.mp hdiv_le).2]
    have hcomb_eq : x =
        c_p • prolatePos a L sliceUnit (Sum.inl true) +
          c_m • prolatePos a L sliceUnit (Sum.inl false) +
          (1 / 2 : ℝ) • prolateSliceEmbed (r_ring • u') z₀ := by
      dsimp [prolatePos, u']
      rw [smul_smul, mul_div_cancel₀ _ hr_ring_pos.ne', hsmul, hsmul, hsmul, hadd, hadd]
      have hu_comb : c_p • (0 : Euc m) + c_m • (0 : Euc m) + (1 / 2 : ℝ) • ((2 : ℝ) • u) = u := by
        simp [smul_smul]
      have hw_comb : c_p * a + c_m * (-a) + 1 / 2 * z₀ = w := by
        dsimp [c_p, c_m]; field_simp [ha_pos.ne']; ring
      rw [hu_comb, hw_comb]
      exact (heta x).symm
    rw [hcomb_eq]
    let f_idx : Fin 3 → Euc (m + 1)
      | 0 => prolatePos a L sliceUnit (Sum.inl true)
      | 1 => prolatePos a L sliceUnit (Sum.inl false)
      | 2 => prolateSliceEmbed (r_ring • u') z₀
    let f_wt : Fin 3 → ℝ
      | 0 => c_p
      | 1 => c_m
      | 2 => 1 / 2
    have hsum_f : ∑ i : Fin 3, f_wt i • f_idx i =
        c_p • prolatePos a L sliceUnit (Sum.inl true) +
          c_m • prolatePos a L sliceUnit (Sum.inl false) +
          (1 / 2 : ℝ) • prolateSliceEmbed (r_ring • u') z₀ := by
      rw [Fin.sum_univ_three]
    rw [← hsum_f]
    refine (convex_convexHull ℝ (Set.range (prolatePos a L sliceUnit))).sum_mem
      (fun i _ ↦ ?_) ?_ (fun i _ ↦ ?_)
    · fin_cases i
      · exact hcp_nn
      · exact hcm_nn
      · norm_num
    · rw [Fin.sum_univ_three]; dsimp [f_wt, c_p, c_m]; ring
    · fin_cases i
      · exact subset_convexHull ℝ (Set.range (prolatePos a L sliceUnit)) ⟨Sum.inl true, rfl⟩
      · exact subset_convexHull ℝ (Set.range (prolatePos a L sliceUnit)) ⟨Sum.inl false, rfl⟩
      · exact hring_mem
  exact ⟨hquad_eq1, hinj, mem_interior.mpr ⟨_, hball_in, Metric.isOpen_ball,
    Metric.mem_ball_self hδ_pos⟩⟩

/-- Polymorphic prolate-spheroid convex `(m + 1)`-polytope constructed from cross-section unit
points `sliceUnit : Fin L → J → Euc m`. -/
def mkProlatePolytope {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) (sliceUnit : Fin L → J → Euc m)
    (hunit : ∀ ℓ j, ‖sliceUnit ℓ j‖ = 1)
    (hinj_slice : ∀ ℓ, Function.Injective (sliceUnit ℓ))
    (hball0 : ∃ r₀ > 0, Metric.closedBall (0 : Euc m) r₀ ⊆
      convexHull ℝ (Set.range (sliceUnit ⟨0, hL⟩))) :
    ConvexPolytope (m + 1) :=
  let pts : Finset (Euc (m + 1)) := Finset.univ.image (prolatePos a L sliceUnit)
  have hpts : (↑pts : Set (Euc (m + 1))) = Set.range (prolatePos a L sliceUnit) := by simp [pts]
  { carrier := convexHull ℝ (↑pts : Set (Euc (m + 1)))
    pts := pts
    carrier_eq_convexHull := rfl
    interior_nonempty := ⟨0, by
      rw [hpts]
      exact (prolatePos_hull_props ha hL sliceUnit hunit hinj_slice hball0).2.2⟩ }

-- tier: T2
lemma mkProlatePolytope_structure {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) (sliceUnit : Fin L → J → Euc m)
    (hunit : ∀ ℓ j, ‖sliceUnit ℓ j‖ = 1)
    (hinj_slice : ∀ ℓ, Function.Injective (sliceUnit ℓ))
    (hball0 : ∃ r₀ > 0, Metric.closedBall (0 : Euc m) r₀ ⊆
      convexHull ℝ (Set.range (sliceUnit ⟨0, hL⟩))) :
    let P := mkProlatePolytope a L ha hL sliceUnit hunit hinj_slice hball0
    (0 : Euc (m + 1)) ∈ interior P.carrier ∧
    P.carrier ⊆ {x : Euc (m + 1) | prolateQuad a x ≤ 1} ∧
    P.vertices = Set.range (prolatePos a L sliceUnit) ∧
    Fintype.card P.Vertex = Fintype.card J * L + 2 ∧
    2 * a ≤ vertexBoundaryDiam P (Nat.le_add_left 1 m) := by
  dsimp only
  set P := mkProlatePolytope a L ha hL sliceUnit hunit hinj_slice hball0
  have ha_pos : 0 < a := by linarith
  obtain ⟨hquad_eq1, hinj, h0_int_raw⟩ :=
    prolatePos_hull_props ha hL sliceUnit hunit hinj_slice hball0
  obtain ⟨hnn_q, hzero_q, _, hgrad_diff, _, hconv_q⟩ := @prolateQuad_props m a ha_pos
  have hpts_eq : (↑P.pts : Set (Euc (m + 1))) = Set.range (prolatePos a L sliceUnit) := by
    change (↑(Finset.univ.image (prolatePos a L sliceUnit)) : Set (Euc (m + 1))) = _; simp
  have hP_conv : P.carrier = convexHull ℝ (Set.range (prolatePos a L sliceUnit)) := by
    rw [P.carrier_eq_convexHull, hpts_eq]
  have h0_int : (0 : Euc (m + 1)) ∈ interior P.carrier := hP_conv ▸ h0_int_raw
  have hsub_q : P.carrier ⊆ {x : Euc (m + 1) | prolateQuad a x ≤ 1} := by
    rw [hP_conv]
    refine convexHull_min ?_ hconv_q
    rintro _ ⟨idx, rfl⟩
    exact (hquad_eq1 idx).le
  -- Strict ellipsoid-normal exposure `P.vertices = Set.range (prolatePos ...)`:
  have hverts_eq : P.vertices = Set.range (prolatePos a L sliceUnit) := by
    apply Subset.antisymm
    · rw [ConvexPolytope.vertices, P.carrier_eq_convexHull]
      exact extremePoints_convexHull_subset.trans hpts_eq.subset
    · rintro _ ⟨idx, rfl⟩
      set x₀ := prolatePos a L sliceUnit idx
      have hx₀_q : prolateQuad a x₀ = 1 := hquad_eq1 idx
      have hx₀_in : x₀ ∈ P.carrier := by
        rw [hP_conv]
        exact subset_convexHull ℝ (Set.range (prolatePos a L sliceUnit)) ⟨idx, rfl⟩
      rw [ConvexPolytope.vertices, mem_extremePoints_iff_left]
      refine ⟨hx₀_in, fun u hu v hv hx_seg ↦ ?_⟩
      obtain ⟨α, β, hα, hβ, hαβ, huv_eq⟩ := hx_seg
      have hu_q : prolateQuad a u ≤ 1 := hsub_q hu
      have hv_q : prolateQuad a v ≤ 1 := hsub_q hv
      have hgrad_le2 : ∀ z : Euc (m + 1), prolateQuad a z ≤ 1 → ⟪prolateGrad a x₀, z⟫ ≤ 2 := by
        intro z hz
        have hdiff := hgrad_diff x₀ z
        have hnn_xz := hnn_q (x₀ - z)
        linarith
      have hgrad_x₀ : ⟪prolateGrad a x₀, x₀⟫ = 2 := by
        have hdiff := hgrad_diff x₀ x₀
        rw [sub_self, (hzero_q 0).mpr rfl] at hdiff
        linarith
      have hcomb_in : ⟪prolateGrad a x₀, x₀⟫ =
          α * ⟪prolateGrad a x₀, u⟫ + β * ⟪prolateGrad a x₀, v⟫ := by
        rw [← huv_eq, inner_add_right, inner_smul_right, inner_smul_right]
      have hu_le2 := hgrad_le2 u hu_q
      have hv_le2 := hgrad_le2 v hv_q
      have hu_eq2 : ⟪prolateGrad a x₀, u⟫ = 2 := by nlinarith
      have hqu_diff : prolateQuad a (x₀ - u) ≤ 0 := by
        have hdiff := hgrad_diff x₀ u
        linarith
      have hqu_zero : prolateQuad a (x₀ - u) = 0 := le_antisymm hqu_diff (hnn_q _)
      have hsub0 : x₀ - u = 0 := (hzero_q (x₀ - u)).mp hqu_zero
      exact (sub_eq_zero.mp hsub0).symm
  let eVert : (Bool ⊕ (Fin L × J)) ≃ P.Vertex :=
    { toFun := fun idx ↦ ⟨prolatePos a L sliceUnit idx, by rw [hverts_eq]; exact ⟨idx, rfl⟩⟩
      invFun := fun v ↦ Classical.choose (by
        have hv : v.1 ∈ Set.range (prolatePos a L sliceUnit) := hverts_eq ▸ v.2
        exact hv)
      left_inv := fun idx ↦ hinj (Classical.choose_spec (by
        have hv : prolatePos a L sliceUnit idx ∈ Set.range (prolatePos a L sliceUnit) := ⟨idx, rfl⟩
        exact hv))
      right_inv := fun v ↦ Subtype.ext (Classical.choose_spec (by
        have hv : v.1 ∈ Set.range (prolatePos a L sliceUnit) := hverts_eq ▸ v.2
        exact hv)) }
  have hcard_V : Fintype.card P.Vertex = Fintype.card J * L + 2 := by
    rw [← Fintype.card_congr eVert, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin]
    ring
  -- Pole-to-pole intrinsic vertex diameter `2 * a ≤ vertexBoundaryDiam P _`:
  let hd1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  let v_p : P.Vertex := eVert (Sum.inl true)
  let v_m : P.Vertex := eVert (Sum.inl false)
  have hpole_norm : ‖v_p.1 - v_m.1‖ = 2 * a := by
    obtain ⟨hhead, hheight, _, _, hsub, _, _, hnorm_sq⟩ := @prolateSlice_props m
    have hdiff : v_p.1 - v_m.1 = prolateSliceEmbed 0 (2 * a) := by
      change prolateSliceEmbed 0 a - prolateSliceEmbed 0 (-a) = _
      rw [hsub, sub_self, sub_neg_eq_add, two_mul]
    have hsq : ‖v_p.1 - v_m.1‖ ^ 2 = (2 * a) ^ 2 := by
      rw [hdiff, hnorm_sq, hhead, hheight, norm_zero, zero_pow two_ne_zero, zero_add]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdiam_ge : 2 * a ≤ vertexBoundaryDiam P hd1 := by
    have hbdd : Bornology.IsBounded (vertexBoundarySet P hd1) :=
      BoundedSpace.bounded_univ.subset (subset_univ _)
    calc 2 * a = ‖(vertexBoundaryPoint P hd1 v_p).val - (vertexBoundaryPoint P hd1 v_m).val‖ :=
          hpole_norm.symm
      _ ≤ dist (vertexBoundaryPoint P hd1 v_p) (vertexBoundaryPoint P hd1 v_m) :=
          BoundaryPoint.dist_le_boundaryDist _ _
      _ ≤ vertexBoundaryDiam P hd1 :=
          Metric.dist_le_diam_of_mem hbdd ⟨v_p, rfl⟩ ⟨v_m, rfl⟩
  exact ⟨h0_int, hsub_q, hverts_eq, hcard_V, hdiam_ge⟩

/-- Nearest-point Euclidean metric projection onto `P.carrier`. -/
def projCarrier {d : ℕ} (P : ConvexPolytope d) (y : Euc d) : Euc d :=
  let f : Euc d → ℝ := fun z ↦ ‖y - z‖
  have hf : ContinuousOn f P.carrier := (continuous_const.sub continuous_id).norm.continuousOn
  Classical.choose (P.isCompact.exists_isMinOn P.nonempty hf)

-- tier: T2
lemma projCarrier_props {d : ℕ} (P : ConvexPolytope d) :
    (∀ y, projCarrier P y ∈ P.carrier) ∧
    (∀ y, ∀ z ∈ P.carrier, ‖y - projCarrier P y‖ ≤ ‖y - z‖) ∧
    (∀ y, ∀ z ∈ P.carrier, ⟪y - projCarrier P y, z - projCarrier P y⟫ ≤ 0) ∧
    (∀ y p, p ∈ P.carrier → (∀ z ∈ P.carrier, ⟪y - p, z - p⟫ ≤ 0) → projCarrier P y = p) ∧
    (∀ y₁ y₂, ‖projCarrier P y₁ - projCarrier P y₂‖ ≤ ‖y₁ - y₂‖) := by
  have hspec : ∀ y, projCarrier P y ∈ P.carrier ∧
      ∀ z ∈ P.carrier, ‖y - projCarrier P y‖ ≤ ‖y - z‖ := by
    intro y
    let f : Euc d → ℝ := fun z ↦ ‖y - z‖
    have hf : ContinuousOn f P.carrier := (continuous_const.sub continuous_id).norm.continuousOn
    have h := Classical.choose_spec (P.isCompact.exists_isMinOn P.nonempty hf)
    exact ⟨h.1, fun z hz ↦ isMinOn_iff.mp h.2 z hz⟩
  have hmem : ∀ y, projCarrier P y ∈ P.carrier := fun y ↦ (hspec y).1
  have hmin : ∀ y, ∀ z ∈ P.carrier, ‖y - projCarrier P y‖ ≤ ‖y - z‖ := fun y ↦ (hspec y).2
  have hobtuse : ∀ y, ∀ z ∈ P.carrier, ⟪y - projCarrier P y, z - projCarrier P y⟫ ≤ 0 := by
    intro y z hz
    set p := projCarrier P y
    set v := y - p
    set w := z - p
    by_contra hpos
    push Not at hpos
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    set t : ℝ := min 1 (⟪v, w⟫ / ‖w‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hw_sq_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ⟪v, w⟫ / ‖w‖ ^ 2 := min_le_right _ _
    have htw_le : t * ‖w‖ ^ 2 ≤ ⟪v, w⟫ := (le_div_iff₀ hw_sq_pos).mp ht_le_div
    let q : Euc d := (1 - t) • p + t • z
    have hq_mem : q ∈ P.carrier :=
      P.convex (hmem y) hz (by linarith) ht_pos.le (by ring)
    have hmin_q := pow_le_pow_left₀ (norm_nonneg _) (hmin y q hq_mem) 2
    have hyq_sq : ‖y - q‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * ⟪v, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
      have hsub_q : y - q = v - t • w := by dsimp [q, v, w]; module
      rw [hsub_q, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, inner_smul_right]
      ring
    have ht2 : t ^ 2 * ‖w‖ ^ 2 ≤ t * ⟪v, w⟫ := by
      calc t ^ 2 * ‖w‖ ^ 2 = t * (t * ‖w‖ ^ 2) := by ring
        _ ≤ t * ⟪v, w⟫ := mul_le_mul_of_nonneg_left htw_le ht_pos.le
    change ‖v‖ ^ 2 ≤ ‖y - q‖ ^ 2 at hmin_q
    nlinarith
  have huniq : ∀ y p, p ∈ P.carrier →
      (∀ z ∈ P.carrier, ⟪y - p, z - p⟫ ≤ 0) → projCarrier P y = p := by
    intro y p hp hp_ob
    set q := projCarrier P y
    have h1 := hp_ob q (hmem y)
    have h2 := hobtuse y p hp
    have hnorm_le0 : ‖p - q‖ ^ 2 ≤ 0 := by
      have hid : ‖p - q‖ ^ 2 = ⟪y - p, q - p⟫ + ⟪y - q, p - q⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        have hneg_qp : ⟪y - p, p - q⟫ = -⟪y - p, q - p⟫ := by
          rw [show p - q = -(q - p) by abel, inner_neg_right]
        have hy_diff : (y - q) - (y - p) = p - q := by abel
        calc ⟪p - q, p - q⟫ = ⟪(y - q) - (y - p), p - q⟫ := by rw [hy_diff]
          _ = ⟪y - q, p - q⟫ - ⟪y - p, p - q⟫ := inner_sub_left _ _ _
          _ = ⟪y - p, q - p⟫ + ⟪y - q, p - q⟫ := by rw [hneg_qp]; ring
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (eq_zero_of_pow_eq_zero (le_antisymm hnorm_le0 (sq_nonneg _))))).symm
  have hlip : ∀ y₁ y₂, ‖projCarrier P y₁ - projCarrier P y₂‖ ≤ ‖y₁ - y₂‖ := by
    intro y₁ y₂
    set p₁ := projCarrier P y₁
    set p₂ := projCarrier P y₂
    have h1 := hobtuse y₁ p₂ (hmem y₂)
    have h2 := hobtuse y₂ p₁ (hmem y₁)
    have hin_le : ‖p₁ - p₂‖ ^ 2 ≤ ⟪y₁ - y₂, p₁ - p₂⟫ := by
      have hid : ⟪y₁ - y₂, p₁ - p₂⟫ - ‖p₁ - p₂‖ ^ 2 =
          -(⟪y₁ - p₁, p₂ - p₁⟫ + ⟪y₂ - p₂, p₁ - p₂⟫) := by
        rw [← real_inner_self_eq_norm_sq]
        have hsplit : y₁ - y₂ = (y₁ - p₁) - (y₂ - p₂) + (p₁ - p₂) := by abel
        have hneg : p₁ - p₂ = -(p₂ - p₁) := by abel
        calc ⟪y₁ - y₂, p₁ - p₂⟫ - ⟪p₁ - p₂, p₁ - p₂⟫
            = ⟪(y₁ - p₁) - (y₂ - p₂) + (p₁ - p₂), p₁ - p₂⟫ - ⟪p₁ - p₂, p₁ - p₂⟫ := by
              rw [hsplit]
          _ = ⟪y₁ - p₁, p₁ - p₂⟫ - ⟪y₂ - p₂, p₁ - p₂⟫ := by
              rw [inner_add_left, inner_sub_left]; ring
          _ = -(⟪y₁ - p₁, p₂ - p₁⟫ + ⟪y₂ - p₂, p₁ - p₂⟫) := by
              rw [hneg, inner_neg_right, inner_neg_right]; ring
      linarith
    have hcs := real_inner_le_norm (y₁ - y₂) (p₁ - p₂)
    have hmul : ‖p₁ - p₂‖ * ‖p₁ - p₂‖ ≤ ‖y₁ - y₂‖ * ‖p₁ - p₂‖ := by linarith [sq (‖p₁ - p₂‖)]
    rcases (norm_nonneg (p₁ - p₂)).eq_or_lt with h0 | hpos
    · linarith [norm_nonneg (y₁ - y₂)]
    · exact le_of_mul_le_mul_right hmul hpos
  exact ⟨hmem, hmin, hobtuse, huniq, hlip⟩

def prolateClamp01 (s : ℝ) : ℝ :=
  max 0 (min 1 s)

-- tier: T1
lemma prolateClamp01_props :
    prolateClamp01 0 = 0 ∧ prolateClamp01 1 = 1 ∧
    (∀ s, prolateClamp01 s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s t, |prolateClamp01 s - prolateClamp01 t| ≤ |s - t|) := by
  refine ⟨by simp [prolateClamp01], by simp [prolateClamp01],
    fun s ↦ ⟨le_max_left _ _, ?_⟩, fun s t ↦ ?_⟩
  · exact max_le zero_le_one (min_le_left _ _)
  · dsimp [prolateClamp01]
    rcases le_total s 0 with hs0 | hs0 <;> rcases le_total t 0 with ht0 | ht0
    · rw [min_eq_right (hs0.trans zero_le_one), max_eq_left hs0,
        min_eq_right (ht0.trans zero_le_one), max_eq_left ht0, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right (hs0.trans zero_le_one), max_eq_left hs0]
      rcases le_total 1 t with ht1 | ht1
      · rw [min_eq_left ht1, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ht1, max_eq_right ht0, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right (ht0.trans zero_le_one), max_eq_left ht0]
      rcases le_total 1 s with hs1 | hs1
      · rw [min_eq_left hs1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hs1, max_eq_right hs0, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
    · rcases le_total 1 s with hs1 | hs1 <;> rcases le_total 1 t with ht1 | ht1
      · rw [min_eq_left hs1, max_eq_right zero_le_one, min_eq_left ht1,
          max_eq_right zero_le_one, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left hs1, max_eq_right zero_le_one, min_eq_right ht1, max_eq_right ht0,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hs1, max_eq_right hs0, min_eq_left ht1, max_eq_right zero_le_one,
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hs1, max_eq_right hs0, min_eq_right ht1, max_eq_right ht0]

-- tier: T2
lemma prolate_proj_frontier_and_curve_dist {m : ℕ} (hm : 1 ≤ m)
    {P : ConvexPolytope (m + 1)} {a : ℝ} (ha : 1 ≤ a)
    (h0 : (0 : Euc (m + 1)) ∈ interior P.carrier)
    (hsub_q : P.carrier ⊆ {z : Euc (m + 1) | prolateQuad a z ≤ 1}) :
    (∀ y : Euc (m + 1), 1 ≤ prolateQuad a y → projCarrier P y ∈ frontier P.carrier) ∧
    (∀ x : BoundaryPoint P, ∃ y : Euc (m + 1),
      prolateQuad a y = 1 ∧ projCarrier P y = x.val) ∧
    (∀ (γ_euc : ℝ → Euc (m + 1)) (K : ℝ),
      0 ≤ K →
      (∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ prolateQuad a (γ_euc s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_euc s - γ_euc t‖ ≤ K * |s - t|) →
      ∀ (h0_f : projCarrier P (γ_euc 0) ∈ frontier P.carrier)
        (h1_f : projCarrier P (γ_euc 1) ∈ frontier P.carrier),
        dist (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 0), h0_f⟩)
          (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 1), h1_f⟩) ≤ K) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨hnn_q, hzero_q, hsmul_q, _, hquad_exp, _⟩ := @prolateQuad_props m a ha_pos
  obtain ⟨hmem_p, hmin_p, _, huniq_p, hlip_p⟩ := projCarrier_props P
  have hfront : ∀ y : Euc (m + 1), 1 ≤ prolateQuad a y → projCarrier P y ∈ frontier P.carrier := by
    intro y hy_ge1
    set p := projCarrier P y
    rw [frontier, P.isClosed.closure_eq]
    refine ⟨hmem_p y, fun hp_int ↦ ?_⟩
    obtain ⟨r, hr_pos, hball_r⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    by_cases hyp : y = p
    · rw [← hyp] at hball_r
      have hy_ne0 : y ≠ 0 := fun h0 ↦ by rw [h0, (hzero_q 0).mpr rfl] at hy_ge1; linarith
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne0
      set ε : ℝ := r / (2 * ‖y‖)
      have hε_pos : 0 < ε := by positivity
      let z : Euc (m + 1) := (1 + ε) • y
      have hz_ball : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, show z - y = ε • y by dsimp [z]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        dsimp [ε]; field_simp [hy_pos.ne']; linarith
      have hz_q_le1 : prolateQuad a z ≤ 1 := hsub_q (hball_r hz_ball)
      have hz_q_gt1 : 1 < prolateQuad a z := by
        dsimp [z]; rw [hsmul_q]
        have h1e : 1 < (1 + ε) ^ 2 := by nlinarith
        nlinarith
      linarith
    · have hyp_pos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
      set t : ℝ := min (1 / 2) (r / (2 * ‖y - p‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_r : t ≤ r / (2 * ‖y - p‖) := min_le_right _ _
      let z : Euc (m + 1) := p + t • (y - p)
      have hz_ball : z ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm, show z - p = t • (y - p) by dsimp [z]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have h1 : t * (2 * ‖y - p‖) ≤ r := (le_div_iff₀ (by positivity)).mp ht_le_r
        linarith
      have hmin_z := hmin_p y z (hball_r hz_ball)
      have hyz : y - z = (1 - t) • (y - p) := by dsimp [z]; module
      rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hmin_z
      nlinarith
  have hlift : ∀ x : BoundaryPoint P, ∃ y : Euc (m + 1),
      prolateQuad a y = 1 ∧ projCarrier P y = x.val := by
    intro x
    obtain ⟨F, _, hxF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ x.2)
    obtain ⟨hw_norm, _, hFeq, hPle⟩ := inscribedFacetNormal_props P h0 F
    set w := inscribedFacetNormal P h0 F
    have hw_ne0 : w ≠ 0 := fun h0_w ↦ by rw [h0_w, norm_zero] at hw_norm; norm_num at hw_norm
    have hA_pos : 0 < prolateQuad a w :=
      lt_of_le_of_ne (hnn_q w) (Ne.symm fun h0_q ↦ hw_ne0 ((hzero_q w).mp h0_q))
    set A := prolateQuad a w
    set B := ⟪prolateGrad a x.val, w⟫ / 2
    set C := prolateQuad a x.val
    have hx_mem : x.val ∈ P.carrier := P.isClosed.frontier_subset x.2
    have hC_le1 : C ≤ 1 := hsub_q hx_mem
    have hdisc_nn : 0 ≤ B ^ 2 + A * (1 - C) := by nlinarith [sq_nonneg B]
    set t : ℝ := (-B + Real.sqrt (B ^ 2 + A * (1 - C))) / A
    have ht_nn : 0 ≤ t := by
      have hB_le : B ≤ Real.sqrt (B ^ 2 + A * (1 - C)) := by
        calc B ≤ |B| := le_abs_self B
          _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
          _ ≤ Real.sqrt (B ^ 2 + A * (1 - C)) := Real.sqrt_le_sqrt (by nlinarith)
      exact div_nonneg (by linarith) hA_pos.le
    let y : Euc (m + 1) := x.val + t • w
    have hy_q : prolateQuad a y = 1 := by
      dsimp [y]
      rw [hquad_exp]
      have hAt : A * t + B = Real.sqrt (B ^ 2 + A * (1 - C)) := by
        dsimp [t]; field_simp [hA_pos.ne']; ring
      have hsq_At : (A * t + B) ^ 2 = B ^ 2 + A * (1 - C) := by
        rw [hAt, Real.sq_sqrt hdisc_nn]
      have hmul_A : A * (C + t * (2 * B) + t ^ 2 * A - 1) = 0 := by linarith
      have h2B : ⟪prolateGrad a x.val, w⟫ = 2 * B := by dsimp [B]; ring
      change C + t * ⟪prolateGrad a x.val, w⟫ + t ^ 2 * A = 1
      rw [h2B]
      have hzero_fac := (mul_eq_zero.mp hmul_A).resolve_left hA_pos.ne'
      linarith
    have hy_proj : projCarrier P y = x.val := by
      refine huniq_p y x.val hx_mem fun z hz ↦ ?_
      have hyx : y - x.val = t • w := by dsimp [y]; abel
      rw [hyx, real_inner_smul_left, inner_sub_right]
      have hz_le : ⟪w, z⟫ ≤ ⟪w, x.val⟫ := (hPle z hz).trans_eq (hFeq x.val hxF).symm
      exact mul_nonpos_of_nonneg_of_nonpos ht_nn (by linarith)
    exact ⟨y, hy_q, hy_proj⟩
  have hcurve : ∀ (γ_euc : ℝ → Euc (m + 1)) (K : ℝ),
      0 ≤ K →
      (∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ prolateQuad a (γ_euc s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_euc s - γ_euc t‖ ≤ K * |s - t|) →
      ∀ (h0_f : projCarrier P (γ_euc 0) ∈ frontier P.carrier)
        (h1_f : projCarrier P (γ_euc 1) ∈ frontier P.carrier),
        dist (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 0), h0_f⟩)
          (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 1), h1_f⟩) ≤ K := by
    intro γ_euc K hK0 hγ_q hγ_lip h0_f h1_f
    obtain ⟨hc0, hc1, hc_mem, hc_lip⟩ := prolateClamp01_props
    let γ : ℝ → ↥(frontier P.carrier) := fun s ↦
      ⟨projCarrier P (γ_euc (prolateClamp01 s)), hfront _ (hγ_q _ (hc_mem s))⟩
    have hγ_lip_f : LipschitzWith K.toNNReal γ := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [Real.coe_toNNReal K hK0, Subtype.dist_eq, dist_eq_norm, Real.dist_eq]
      calc ‖projCarrier P (γ_euc (prolateClamp01 s)) -
            projCarrier P (γ_euc (prolateClamp01 t))‖
          ≤ ‖γ_euc (prolateClamp01 s) - γ_euc (prolateClamp01 t)‖ := hlip_p _ _
        _ ≤ K * |prolateClamp01 s - prolateClamp01 t| := hγ_lip _ (hc_mem s) _ (hc_mem t)
        _ ≤ K * |s - t| := mul_le_mul_of_nonneg_left (hc_lip s t) hK0
    have htf0 : (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 0), h0_f⟩).toFrontier = γ 0 := by
      apply Subtype.ext; dsimp [γ]; rw [hc0]
    have htf1 : (BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 1), h1_f⟩).toFrontier = γ 1 := by
      apply Subtype.ext; dsimp [γ]; rw [hc1]
    have hvar : TauCeti.intrinsicEDist (γ 0) (γ 1) ≤ ENNReal.ofReal K := by
      calc TauCeti.intrinsicEDist (γ 0) (γ 1)
          ≤ eVariationOn γ (Icc 0 1) :=
            TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one
              hγ_lip_f.continuous.continuousOn
        _ ≤ (K.toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
            hγ_lip_f.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
        _ = ENNReal.ofReal K := by
            rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
    have hd2 : 2 ≤ m + 1 := by omega
    rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd2, htf0, htf1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq (ENNReal.toReal_ofReal hK0)
  exact ⟨hfront, hlift, hcurve⟩

-- tier: T1
lemma prolate_polar_cap_lip_alg {a r s t R_cov sgn : ℝ}
    (ha_pos : 0 < a) (hr0 : 0 ≤ r) (hsgn_abs : |sgn| = 1)
    (hr_sq1 : r ^ 2 ≤ 1 / 12) (hr_sq2 : a * (2 * r ^ 2) ≤ 4 / 3)
    (h1mr_ge : (23 / 24 : ℝ) ^ 2 ≤ 1 - r ^ 2)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hcap_bd : (1 / 12 : ℝ) + (16 / 23 : ℝ) ^ 2 ≤ R_cov ^ 2) :
    ((1 - s) * r - (1 - t) * r) ^ 2 +
      (sgn * a * Real.sqrt (1 - ((1 - s) * r) ^ 2) -
        sgn * a * Real.sqrt (1 - ((1 - t) * r) ^ 2)) ^ 2 ≤
      (R_cov * |s - t|) ^ 2 := by
  set α := (1 - s) * r
  set β := (1 - t) * r
  have hα0 : 0 ≤ α := mul_nonneg (by linarith [hs.2]) hr0
  have hβ0 : 0 ≤ β := mul_nonneg (by linarith [ht.2]) hr0
  have hα_le : α ≤ r := mul_le_of_le_one_left hr0 (by linarith [hs.1])
  have hβ_le : β ≤ r := mul_le_of_le_one_left hr0 (by linarith [ht.1])
  have h1mα : (23 / 24 : ℝ) ^ 2 ≤ 1 - α ^ 2 := by
    have := pow_le_pow_left₀ hα0 hα_le 2
    linarith
  have h1mβ : (23 / 24 : ℝ) ^ 2 ≤ 1 - β ^ 2 := by
    have := pow_le_pow_left₀ hβ0 hβ_le 2
    linarith
  have hsqα_ge : (23 / 24 : ℝ) ≤ Real.sqrt (1 - α ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 24)]
    exact Real.sqrt_le_sqrt h1mα
  have hsqβ_ge : (23 / 24 : ℝ) ≤ Real.sqrt (1 - β ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 24)]
    exact Real.sqrt_le_sqrt h1mβ
  have hdiff_αβ : |α - β| = r * |s - t| := by
    have : α - β = -(r * (s - t)) := by dsimp [α, β]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hr0]
  set Sα := Real.sqrt (1 - α ^ 2)
  set Sβ := Real.sqrt (1 - β ^ 2)
  have hSα_sq : Sα ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
  have hSβ_sq : Sβ ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hprod_id : (Sα - Sβ) * (Sα + Sβ) = (β - α) * (α + β) := by
    calc (Sα - Sβ) * (Sα + Sβ) = Sα ^ 2 - Sβ ^ 2 := by ring
      _ = (1 - α ^ 2) - (1 - β ^ 2) := by rw [hSα_sq, hSβ_sq]
      _ = (β - α) * (α + β) := by ring
  have hvert_le : |sgn * a * Sα - sgn * a * Sβ| ≤ (16 / 23 : ℝ) * |s - t| := by
    have hsum_ge : (23 / 12 : ℝ) ≤ Sα + Sβ := by linarith
    have hsum_pos : 0 < Sα + Sβ := by linarith
    have hlhs_eq : |sgn * a * Sα - sgn * a * Sβ| = a * |Sα - Sβ| := by
      rw [show sgn * a * Sα - sgn * a * Sβ = sgn * a * (Sα - Sβ) by ring,
        abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos ha_pos]
    rw [hlhs_eq]
    have hprod_abs : |Sα - Sβ| * (Sα + Sβ) = |α - β| * (α + β) := by
      calc |Sα - Sβ| * (Sα + Sβ)
          = |Sα - Sβ| * |Sα + Sβ| := by rw [abs_of_pos hsum_pos]
        _ = |(Sα - Sβ) * (Sα + Sβ)| := (abs_mul _ _).symm
        _ = |(β - α) * (α + β)| := by rw [hprod_id]
        _ = |α - β| * (α + β) := by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg hα0 hβ0)]
    have hmul_sum : a * |Sα - Sβ| * (23 / 12) ≤ (4 / 3 : ℝ) * |s - t| := by
      calc a * |Sα - Sβ| * (23 / 12)
          ≤ a * |Sα - Sβ| * (Sα + Sβ) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ = a * (|Sα - Sβ| * (Sα + Sβ)) := by ring
        _ = a * (|α - β| * (α + β)) := by rw [hprod_abs]
        _ ≤ a * ((r * |s - t|) * (2 * r)) := by
            rw [hdiff_αβ]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ha_pos.le
        _ = a * (2 * r ^ 2) * |s - t| := by ring
        _ ≤ (4 / 3 : ℝ) * |s - t| :=
            mul_le_mul_of_nonneg_right hr_sq2 (abs_nonneg _)
    linarith
  have h1 : (α - β) ^ 2 ≤ (1 / 12 : ℝ) * |s - t| ^ 2 := by
    rw [← sq_abs (α - β), hdiff_αβ, mul_pow]
    exact mul_le_mul_of_nonneg_right hr_sq1 (sq_nonneg _)
  have h2 : (sgn * a * Sα - sgn * a * Sβ) ^ 2 ≤ (16 / 23 : ℝ) ^ 2 * |s - t| ^ 2 := by
    rw [← sq_abs (sgn * a * Sα - sgn * a * Sβ)]
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hvert_le 2
  rw [mul_pow]
  have h3 := mul_le_mul_of_nonneg_right hcap_bd (sq_nonneg |s - t|)
  linarith

-- tier: T2
lemma prolate_mid_band_curve_props {m : ℕ} {a r w z_ℓ c₀ R_cov : ℝ} {u v_u : Euc m}
    (ha8 : 8 ≤ a) (hr0 : 0 ≤ r) (hrw_sq : r ^ 2 + (w / a) ^ 2 = 1)
    (hw_abs : |w| ≤ a - 1 / 3) (hzℓ_abs : |z_ℓ| ≤ a - 1 / 3)
    (hw_zℓ_le : |w - z_ℓ| ≤ 1 / 3)
    (hc₀_pos : 0 < c₀) (hR_nn : 0 ≤ R_cov)
    (hu_unit : ‖u‖ = 1) (hvu_unit : ‖v_u‖ = 1) (hj_in : c₀ ≤ ⟪u, v_u⟫)
    (hmid_bd : (4 / 27 : ℝ) ^ 2 + 4 * (1 - c₀) / (1 + c₀) + 1 / 9 ≤ R_cov ^ 2) :
    ∃ γ_euc : ℝ → Euc (m + 1),
      γ_euc 0 = prolateSliceEmbed (r • u) w ∧
      γ_euc 1 = prolateSliceEmbed (Real.sqrt (1 - (z_ℓ / a) ^ 2) • v_u) z_ℓ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, prolateQuad a (γ_euc s) = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_euc s - γ_euc t‖ ≤ R_cov * |s - t|) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨hhead, hheight, _, _, hsub_sl, _, _, hnorm_sl⟩ := @prolateSlice_props m
  let p_chord : ℝ → Euc m := fun s ↦ (1 - s) • u + s • v_u
  have hp_norm_sq : ∀ s ∈ Icc (0 : ℝ) 1, (1 + c₀) / 2 ≤ ‖p_chord s‖ ^ 2 := by
    intro s hs
    dsimp [p_chord]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu_unit, hvu_unit, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, inner_smul_right]
    have hs1ms_nn : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
    have hs1ms_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s - 1)]
    have h1mc0 : 0 ≤ 1 - c₀ := by
      have hcs := real_inner_le_norm u v_u
      rw [hu_unit, hvu_unit, mul_one] at hcs
      linarith
    have hsc_in : c₀ * (s * (1 - s)) ≤ s * (1 - s) * ⟪u, v_u⟫ := by
      have := mul_le_mul_of_nonneg_left hj_in hs1ms_nn
      linarith
    have h4 : 2 * s * (1 - s) * (1 - c₀) ≤ (1 - c₀) / 2 := by
      have := mul_le_mul_of_nonneg_right hs1ms_le h1mc0
      linarith
    linarith
  let u_arc : ℝ → Euc m := fun s ↦ ‖p_chord s‖⁻¹ • p_chord s
  have hu_arc_unit : ∀ s ∈ Icc (0 : ℝ) 1, ‖u_arc s‖ = 1 := by
    intro s hs
    have hp_pos : 0 < ‖p_chord s‖ := by
      by_contra hle
      have h0 : ‖p_chord s‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have hsq := hp_norm_sq s hs
      rw [h0, zero_pow two_ne_zero] at hsq
      linarith
    dsimp [u_arc]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
  have hu_arc_lip_sq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u_arc s - u_arc t‖ ^ 2 ≤ (4 * (1 - c₀) / (1 + c₀)) * (s - t) ^ 2 := by
    intro s hs t ht
    set r₁ := ‖p_chord s‖
    set r₂ := ‖p_chord t‖
    have hr₁_sq : (1 + c₀) / 2 ≤ r₁ ^ 2 := hp_norm_sq s hs
    have hr₂_sq : (1 + c₀) / 2 ≤ r₂ ^ 2 := hp_norm_sq t ht
    have hr₁_pos : 0 < r₁ := by
      by_contra hle
      have h0 : r₁ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_pow two_ne_zero] at hr₁_sq; linarith
    have hr₂_pos : 0 < r₂ := by
      by_contra hle
      have h0 : r₂ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_pow two_ne_zero] at hr₂_sq; linarith
    have hu_s := hu_arc_unit s hs
    have hu_t := hu_arc_unit t ht
    have hps_eq : p_chord s = r₁ • u_arc s := by
      dsimp [u_arc, r₁]; rw [smul_inv_smul₀ hr₁_pos.ne']
    have hpt_eq : p_chord t = r₂ • u_arc t := by
      dsimp [u_arc, r₂]; rw [smul_inv_smul₀ hr₂_pos.ne']
    have hpolar : ‖p_chord s - p_chord t‖ ^ 2 =
        (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u_arc s - u_arc t‖ ^ 2 := by
      conv_lhs => rw [hps_eq, hpt_eq]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul r₁ (u_arc s), norm_smul r₂ (u_arc t),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁_pos, abs_of_pos hr₂_pos,
        hu_s, hu_t, mul_one, mul_one, real_inner_smul_left, inner_smul_right]
      ring
    have hprod_ge : (1 + c₀) / 2 ≤ r₁ * r₂ := by
      have hsq_p : ((1 + c₀) / 2) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
        rw [sq ((1 + c₀) / 2), mul_pow]
        exact mul_le_mul hr₁_sq hr₂_sq (by positivity) (by positivity)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_p
    have hp_diff : ‖p_chord s - p_chord t‖ ^ 2 ≤ 2 * (1 - c₀) * (s - t) ^ 2 := by
      have hsub : p_chord s - p_chord t = (t - s) • (u - v_u) := by
        dsimp [p_chord]; module
      have huv_sq : ‖u - v_u‖ ^ 2 ≤ 2 * (1 - c₀) := by
        rw [norm_sub_sq_real, hu_unit, hvu_unit]; linarith
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hts : (t - s) ^ 2 = (s - t) ^ 2 := by ring
      rw [hts, mul_comm]
      exact mul_le_mul_of_nonneg_right huv_sq (sq_nonneg _)
    have hmul_le : ((1 + c₀) / 2) * ‖u_arc s - u_arc t‖ ^ 2 ≤
        2 * (1 - c₀) * (s - t) ^ 2 := by
      calc ((1 + c₀) / 2) * ‖u_arc s - u_arc t‖ ^ 2
          ≤ r₁ * r₂ * ‖u_arc s - u_arc t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
        _ ≤ ‖p_chord s - p_chord t‖ ^ 2 := by linarith [sq_nonneg (r₁ - r₂)]
        _ ≤ 2 * (1 - c₀) * (s - t) ^ 2 := hp_diff
    have hdiv : 4 * (1 - c₀) / (1 + c₀) * (s - t) ^ 2 =
        (2 * (1 - c₀) * (s - t) ^ 2) / ((1 + c₀) / 2) := by
      field_simp [(by positivity : (1 + c₀) ≠ 0)]; ring
    rw [hdiv, le_div_iff₀ (by positivity)]
    linarith
  let w_fn : ℝ → ℝ := fun s ↦ (1 - s) * w + s * z_ℓ
  let r_fn : ℝ → ℝ := fun s ↦ Real.sqrt (1 - (w_fn s / a) ^ 2)
  let γ_euc : ℝ → Euc (m + 1) := fun s ↦ prolateSliceEmbed (r_fn s • u_arc s) (w_fn s)
  have hw_fn_abs : ∀ s ∈ Icc (0 : ℝ) 1, |w_fn s| ≤ a - 1 / 3 := by
    intro s hs
    dsimp [w_fn]
    calc |(1 - s) * w + s * z_ℓ|
        ≤ |(1 - s) * w| + |s * z_ℓ| := abs_add_le _ _
      _ = (1 - s) * |w| + s * |z_ℓ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * (a - 1 / 3) + s * (a - 1 / 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hw_abs (by linarith [hs.2]))
            (mul_le_mul_of_nonneg_left hzℓ_abs hs.1)
      _ = a - 1 / 3 := by ring
  have har_ge : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ r_fn s ∧ r_fn s ≤ 1 ∧ (9 / 4 : ℝ) ≤ a * r_fn s ∧
        (a * r_fn s) ^ 2 = a ^ 2 - w_fn s ^ 2 := by
    intro s hs
    have hws := hw_fn_abs s hs
    have hdiff_ge : (9 / 4 : ℝ) ^ 2 ≤ a ^ 2 - w_fn s ^ 2 := by
      have hsq : w_fn s ^ 2 ≤ (a - 1 / 3) ^ 2 := by
        rw [← sq_abs (w_fn s)]; exact pow_le_pow_left₀ (abs_nonneg _) hws 2
      have hsub_id : a ^ 2 - (a - 1 / 3) ^ 2 = (2 / 3 : ℝ) * a - 1 / 9 := by ring
      linarith
    have h1mw_nn : 0 ≤ 1 - (w_fn s / a) ^ 2 := by
      have : 1 - (w_fn s / a) ^ 2 = (a ^ 2 - w_fn s ^ 2) / a ^ 2 := by field_simp [ha_pos.ne']
      rw [this]; exact div_nonneg (by linarith) (sq_nonneg a)
    have har_sq : (a * r_fn s) ^ 2 = a ^ 2 - w_fn s ^ 2 := by
      dsimp [r_fn]
      rw [mul_pow, Real.sq_sqrt h1mw_nn]
      field_simp [ha_pos.ne']
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [sq_nonneg (w_fn s / a)]),
      (sq_le_sq₀ (by norm_num) (mul_nonneg ha_pos.le (Real.sqrt_nonneg _))).mp
        (har_sq ▸ hdiff_ge), har_sq⟩
  refine ⟨γ_euc, ?_, ?_, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
  · dsimp [γ_euc, w_fn, r_fn, u_arc, p_chord]
    simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, hu_unit, inv_one]
    have hr_eq : Real.sqrt (1 - (w / a) ^ 2) = r := by
      rw [show 1 - (w / a) ^ 2 = r ^ 2 by linarith, Real.sqrt_sq hr0]
    rw [hr_eq]
  · dsimp [γ_euc, w_fn, r_fn, u_arc, p_chord]
    simp [hvu_unit]
  · have hws := hw_fn_abs s hs
    have h1mw_nn : 0 ≤ 1 - (w_fn s / a) ^ 2 := by
      have hsq : w_fn s ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs (w_fn s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hws.trans (by linarith)) 2
      have : 1 - (w_fn s / a) ^ 2 = (a ^ 2 - w_fn s ^ 2) / a ^ 2 := by field_simp [ha_pos.ne']
      rw [this]; exact div_nonneg (by linarith) (sq_nonneg a)
    dsimp [prolateQuad, γ_euc]
    rw [hhead, hheight, norm_smul, Real.norm_eq_abs, hu_arc_unit s hs, mul_one, sq_abs]
    dsimp [r_fn]
    rw [Real.sq_sqrt h1mw_nn]
    ring
  · obtain ⟨hrs_nn, hrs_le1, hars_ge, hRs_sq⟩ := har_ge s hs
    obtain ⟨hrt_nn, hrt_le1, hart_ge, hRt_sq⟩ := har_ge t ht
    have hw_diff : |w_fn s - w_fn t| ≤ (1 / 3 : ℝ) * |s - t| := by
      have hid : w_fn s - w_fn t = -(w - z_ℓ) * (s - t) := by dsimp [w_fn]; ring
      rw [hid, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right hw_zℓ_le (abs_nonneg _)
    have hr_diff : |r_fn s - r_fn t| ≤ (4 / 27 : ℝ) * |s - t| := by
      set Rs := a * r_fn s
      set Rt := a * r_fn t
      have hprod : (Rs - Rt) * (Rs + Rt) = (w_fn t - w_fn s) * (w_fn s + w_fn t) := by
        calc (Rs - Rt) * (Rs + Rt) = Rs ^ 2 - Rt ^ 2 := by ring
          _ = (a ^ 2 - w_fn s ^ 2) - (a ^ 2 - w_fn t ^ 2) := by rw [hRs_sq, hRt_sq]
          _ = (w_fn t - w_fn s) * (w_fn s + w_fn t) := by ring
      have hw_sum_le : |w_fn s + w_fn t| ≤ 2 * a := by
        calc |w_fn s + w_fn t| ≤ |w_fn s| + |w_fn t| := abs_add_le _ _
          _ ≤ (a - 1 / 3) + (a - 1 / 3) := add_le_add (hw_fn_abs s hs) (hw_fn_abs t ht)
          _ ≤ 2 * a := by linarith
      have hprod_abs : |Rs - Rt| * (Rs + Rt) = |w_fn s - w_fn t| * |w_fn s + w_fn t| := by
        calc |Rs - Rt| * (Rs + Rt)
            = |Rs - Rt| * |Rs + Rt| := by rw [abs_of_pos (by linarith : 0 < Rs + Rt)]
          _ = |(Rs - Rt) * (Rs + Rt)| := (abs_mul _ _).symm
          _ = |(w_fn t - w_fn s) * (w_fn s + w_fn t)| := by rw [hprod]
          _ = |w_fn s - w_fn t| * |w_fn s + w_fn t| := by rw [abs_mul, abs_sub_comm]
      have hmul_sum : a * |r_fn s - r_fn t| * (9 / 2) ≤ (2 / 3 : ℝ) * a * |s - t| := by
        calc a * |r_fn s - r_fn t| * (9 / 2)
            = |Rs - Rt| * (9 / 2) := by
              dsimp [Rs, Rt]; rw [← mul_sub, abs_mul, abs_of_pos ha_pos]
          _ ≤ |Rs - Rt| * (Rs + Rt) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = |w_fn s - w_fn t| * |w_fn s + w_fn t| := hprod_abs
          _ ≤ ((1 / 3 : ℝ) * |s - t|) * (2 * a) :=
              mul_le_mul hw_diff hw_sum_le (abs_nonneg _) (by positivity)
          _ = (2 / 3 : ℝ) * a * |s - t| := by ring
      have hcancel : |r_fn s - r_fn t| * (9 / 2) ≤ (2 / 3 : ℝ) * |s - t| :=
        le_of_mul_le_mul_left (by linarith) ha_pos
      linarith
    have hhead_sq : ‖r_fn s • u_arc s - r_fn t • u_arc t‖ ^ 2 ≤
        (r_fn s - r_fn t) ^ 2 + ‖u_arc s - u_arc t‖ ^ 2 := by
      have hid : ‖r_fn s • u_arc s - r_fn t • u_arc t‖ ^ 2 =
          (r_fn s - r_fn t) ^ 2 + r_fn s * r_fn t * ‖u_arc s - u_arc t‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real,
          norm_smul (r_fn s) (u_arc s), norm_smul (r_fn t) (u_arc t),
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrs_nn, abs_of_nonneg hrt_nn,
          hu_arc_unit s hs, hu_arc_unit t ht, mul_one, mul_one,
          real_inner_smul_left, inner_smul_right]
        ring
      rw [hid]
      have hprod_le1 : r_fn s * r_fn t ≤ 1 :=
        (mul_le_mul hrs_le1 hrt_le1 hrt_nn zero_le_one).trans_eq (one_mul 1)
      exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) hprod_le1)
    have htot_sq : ‖γ_euc s - γ_euc t‖ ^ 2 ≤ (R_cov * |s - t|) ^ 2 := by
      dsimp [γ_euc]
      rw [hsub_sl, hnorm_sl, hhead, hheight, mul_pow]
      have h1 : (r_fn s - r_fn t) ^ 2 ≤ (4 / 27 : ℝ) ^ 2 * |s - t| ^ 2 := by
        rw [← sq_abs (r_fn s - r_fn t)]
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hr_diff 2
      have h2 : ‖u_arc s - u_arc t‖ ^ 2 ≤ (4 * (1 - c₀) / (1 + c₀)) * |s - t| ^ 2 := by
        rw [sq_abs]; exact hu_arc_lip_sq s hs t ht
      have h3 : (w_fn s - w_fn t) ^ 2 ≤ (1 / 9 : ℝ) * |s - t| ^ 2 := by
        calc (w_fn s - w_fn t) ^ 2 = |w_fn s - w_fn t| ^ 2 := (sq_abs _).symm
          _ ≤ ((1 / 3 : ℝ) * |s - t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_diff 2
          _ = (1 / 9 : ℝ) * |s - t| ^ 2 := by ring
      have h4 := mul_le_mul_of_nonneg_right hmid_bd (sq_nonneg |s - t|)
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htot_sq

-- tier: T2
lemma prolate_boundaryVoronoiRadius_le {m : ℕ} (hm : 1 ≤ m)
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {a : ℝ} {L q : ℕ} (hq : 4 ≤ q) (ha_eq : a = 2 * (q : ℝ)) (hL_eq : L = 6 * q - 1)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (sliceUnit : Fin L → J → Euc m)
    (hunit : ∀ ℓ j, ‖sliceUnit ℓ j‖ = 1)
    (hinj_slice : ∀ ℓ, Function.Injective (sliceUnit ℓ))
    (hball0 : ∃ r₀ > 0, Metric.closedBall (0 : Euc m) r₀ ⊆
      convexHull ℝ (Set.range (sliceUnit ⟨0, hL⟩)))
    {c₀ R_cov : ℝ} (hc₀_pos : 0 < c₀) (_hc₀_le1 : c₀ ≤ 1) (hR_nn : 0 ≤ R_cov)
    (hcov_slice : ∀ (ℓ : Fin L) (u : Euc m), ‖u‖ = 1 →
      ∃ j : J, c₀ ≤ ⟪u, sliceUnit ℓ j⟫)
    (hcap_bd : (1 / 12 : ℝ) + (16 / 23 : ℝ) ^ 2 ≤ R_cov ^ 2)
    (hmid_bd : (4 / 27 : ℝ) ^ 2 + 4 * (1 - c₀) / (1 + c₀) + 1 / 9 ≤ R_cov ^ 2) :
    boundaryVoronoiRadius (mkProlatePolytope a L ha hL sliceUnit hunit hinj_slice hball0)
      (Nat.le_add_left 1 m) ≤ R_cov := by
  have hq_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha8 : (8 : ℝ) ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  set P := mkProlatePolytope a L ha hL sliceUnit hunit hinj_slice hball0
  obtain ⟨h0_int, hsub_q, hverts_eq, _, _⟩ :=
    mkProlatePolytope_structure a L ha hL sliceUnit hunit hinj_slice hball0
  obtain ⟨hfront, hlift, hcurve⟩ := prolate_proj_frontier_and_curve_dist hm ha h0_int hsub_q
  obtain ⟨_, _, _, huniq_p, _⟩ := projCarrier_props P
  obtain ⟨hhead, hheight, heta, _, hsub_sl, _, _, hnorm_sl⟩ := @prolateSlice_props m
  let hd1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  -- Helper: convert any ellipsoid curve connecting `y` to `prolatePos idx` into a vertex bound:
  have hdist_from_curve : ∀ (x : BoundaryPoint P) (y : Euc (m + 1))
      (idx : Bool ⊕ (Fin L × J)) (γ_euc : ℝ → Euc (m + 1)),
      projCarrier P y = x.val →
      γ_euc 0 = y →
      γ_euc 1 = prolatePos a L sliceUnit idx →
      (∀ s ∈ Icc (0 : ℝ) 1, prolateQuad a (γ_euc s) = 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_euc s - γ_euc t‖ ≤ R_cov * |s - t|) →
      ∃ v : P.Vertex, dist (vertexBoundaryPoint P hd1 v) x ≤ R_cov := by
    intro x y idx γ_euc hy_x hγ0 hγ1 hγ_q hγ_lip
    let v : P.Vertex := ⟨prolatePos a L sliceUnit idx, by rw [hverts_eq]; exact ⟨idx, rfl⟩⟩
    have hv_in : v.1 ∈ P.carrier := v.2.1
    have hv_proj : projCarrier P v.1 = v.1 :=
      huniq_p v.1 v.1 hv_in fun z _ ↦ by simp
    have h0_f : projCarrier P (γ_euc 0) ∈ frontier P.carrier := by
      rw [hγ0, hy_x]; exact x.2
    have h1_f : projCarrier P (γ_euc 1) ∈ frontier P.carrier := by
      rw [hγ1]; exact hfront _ (by rw [← hγ1]; exact (hγ_q 1 ⟨zero_le_one, le_rfl⟩).ge)
    have hbd := hcurve γ_euc R_cov hR_nn (fun s hs ↦ (hγ_q s hs).ge) hγ_lip h0_f h1_f
    have hbp0 : BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 0), h0_f⟩ = x := by
      apply BoundaryPoint.ext; change projCarrier P (γ_euc 0) = x.val; rw [hγ0, hy_x]
    have hbp1 : BoundaryPoint.ofFrontier ⟨projCarrier P (γ_euc 1), h1_f⟩ =
        vertexBoundaryPoint P hd1 v := by
      apply BoundaryPoint.ext; change projCarrier P (γ_euc 1) = v.1; rw [hγ1]; exact hv_proj
    rw [hbp0, hbp1, dist_comm] at hbd
    exact ⟨v, hbd⟩
  -- Polar cap helper (`sgn = 1` for north pole `true`, `sgn = -1` for south pole `false`):
  have hpolar_cap : ∀ (b : Bool) (u : Euc m) (r w : ℝ),
      ‖u‖ = 1 → 0 ≤ r → r ^ 2 + (w / a) ^ 2 = 1 →
      w = (if b then 1 else -1) * a * Real.sqrt (1 - r ^ 2) →
      a - 1 / 3 ≤ |w| →
      let γ_euc : ℝ → Euc (m + 1) := fun s ↦
        prolateSliceEmbed (((1 - s) * r) • u)
          ((if b then 1 else -1) * a * Real.sqrt (1 - ((1 - s) * r) ^ 2))
      γ_euc 0 = prolateSliceEmbed (r • u) w ∧
      γ_euc 1 = prolatePos a L sliceUnit (Sum.inl b) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, prolateQuad a (γ_euc s) = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_euc s - γ_euc t‖ ≤ R_cov * |s - t|) := by
    intro b u r w hu hr0 hrw_sq hw_eq hw_ge
    dsimp only
    let sgn : ℝ := if b then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; cases b <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases b <;> norm_num
    have hr_sq_le : r ^ 2 ≤ 1 / 12 ∧ a * (2 * r ^ 2) ≤ 4 / 3 := by
      have hr2 : r ^ 2 = (a ^ 2 - w ^ 2) / a ^ 2 := by
        have h1 : 1 - (w / a) ^ 2 = (a ^ 2 - w ^ 2) / a ^ 2 := by field_simp [ha_pos.ne']
        linarith
      have hw2_ge : (a - 1 / 3) ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs w]
        exact pow_le_pow_left₀ (by linarith) hw_ge 2
      have hnum_le : a ^ 2 - w ^ 2 ≤ 2 * a / 3 - 1 / 9 := by nlinarith
      constructor
      · rw [hr2, div_le_iff₀ (sq_pos_of_pos ha_pos)]
        nlinarith
      · rw [hr2]
        have hrew : a * (2 * ((a ^ 2 - w ^ 2) / a ^ 2)) = 2 * (a ^ 2 - w ^ 2) / a := by
          field_simp [ha_pos.ne']
        rw [hrew, div_le_iff₀ ha_pos]
        nlinarith
    have h1mr_ge : (23 / 24 : ℝ) ^ 2 ≤ 1 - r ^ 2 := by
      have h1 : 1 - 1 / (3 * a) ≥ 23 / 24 := by
        have : 1 / (3 * a) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have h2 : ((a - 1 / 3) / a) ^ 2 ≤ (w / a) ^ 2 := by
        rw [div_pow, div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
        rw [← sq_abs w]
        exact pow_le_pow_left₀ (by linarith) hw_ge 2
      have h3 : (a - 1 / 3) / a = 1 - 1 / (3 * a) := by field_simp [ha_pos.ne']
      rw [h3] at h2
      have h4 : (23 / 24 : ℝ) ^ 2 ≤ (1 - 1 / (3 * a)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1 2
      linarith
    refine ⟨?_, ?_, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
    · rw [sub_zero, one_mul, ← hw_eq]
    · cases b <;> simp [prolatePos]
    · have h1ms_nn : 0 ≤ (1 - s) * r := mul_nonneg (by linarith [hs.2]) hr0
      have h1ms_le : ((1 - s) * r) ^ 2 ≤ r ^ 2 := by
        have hle : (1 - s) * r ≤ r := mul_le_of_le_one_left hr0 (by linarith [hs.1])
        exact pow_le_pow_left₀ h1ms_nn hle 2
      dsimp [prolateQuad]
      rw [hhead, hheight, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
      have hdiv : (if b then 1 else -1) * a * Real.sqrt (1 - ((1 - s) * r) ^ 2) / a =
          sgn * Real.sqrt (1 - ((1 - s) * r) ^ 2) := by dsimp [sgn]; field_simp [ha_pos.ne']
      rw [hdiv, mul_pow, mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (by linarith [hr_sq_le.1])]
      ring
    · have hnorm_diff_sq :
          ‖prolateSliceEmbed (((1 - s) * r) • u)
              ((if b then 1 else -1) * a * Real.sqrt (1 - ((1 - s) * r) ^ 2)) -
            prolateSliceEmbed (((1 - t) * r) • u)
              ((if b then 1 else -1) * a * Real.sqrt (1 - ((1 - t) * r) ^ 2))‖ ^ 2 ≤
            (R_cov * |s - t|) ^ 2 := by
        rw [hsub_sl, hnorm_sl, hhead, hheight, ← sub_smul, norm_smul, Real.norm_eq_abs, hu,
          mul_one, sq_abs]
        exact prolate_polar_cap_lip_alg ha_pos hr0 hsgn_abs hr_sq_le.1 hr_sq_le.2
          h1mr_ge hs ht hcap_bd
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_diff_sq
  -- Now prove `boundaryVoronoiRadius P hd1 ≤ R_cov` via `boundaryVoronoiRadius_le_of_forall`:
  refine boundaryVoronoiRadius_le_of_forall P hd1 fun x ↦ ?_
  obtain ⟨y, hy_q, hy_x⟩ := hlift x
  set u_raw := prolateSliceHead y
  set w := prolateSliceHeight y
  set r := ‖u_raw‖
  have hrw_sq : r ^ 2 + (w / a) ^ 2 = 1 := hy_q
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let u₀ : Euc m := sliceUnit ⟨0, hL⟩ j₀
  have hu₀ : ‖u₀‖ = 1 := hunit ⟨0, hL⟩ j₀
  let u : Euc m := if r = 0 then u₀ else r⁻¹ • u_raw
  have hu_unit : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with hr0
    · exact hu₀
    · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hy_eq : y = prolateSliceEmbed (r • u) w := by
    have hru : r • u = u_raw := by
      dsimp [u]; split_ifs with hr0
      · have hu_zero : u_raw = 0 := norm_eq_zero.mp hr0
        rw [hr0, hu_zero, zero_smul]
      · exact smul_inv_smul₀ hr0 u_raw
    rw [hru]; exact (heta y).symm
  -- Split into north cap (`a - 1/3 ≤ w`), south cap, or middle (`|w| ≤ a - 1/3`):
  by_cases hw_top : a - 1 / 3 ≤ w
  · have hw_pos : 0 < w := by linarith
    have hw_eq : w = (if true then 1 else -1) * a * Real.sqrt (1 - r ^ 2) := by
      simp only [↓reduceIte, one_mul]
      have h1mr : 1 - r ^ 2 = (w / a) ^ 2 := by linarith
      rw [h1mr, Real.sqrt_sq (div_nonneg hw_pos.le ha_pos.le), mul_div_cancel₀ _ ha_pos.ne']
    obtain ⟨h0_c, h1_c, hq_c, hlip_c⟩ := hpolar_cap true u r w hu_unit (norm_nonneg _) hrw_sq
      hw_eq (by rw [abs_of_pos hw_pos]; exact hw_top)
    exact hdist_from_curve x y (Sum.inl true) _ hy_x (h0_c.trans hy_eq.symm) h1_c hq_c hlip_c
  · by_cases hw_bot : w ≤ -(a - 1 / 3)
    · have hw_neg : w < 0 := by linarith
      have hw_eq : w = (if false then 1 else -1) * a * Real.sqrt (1 - r ^ 2) := by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1mr : 1 - r ^ 2 = ((-w) / a) ^ 2 := by
          have : ((-w) / a) ^ 2 = (w / a) ^ 2 := by ring
          linarith
        rw [h1mr, Real.sqrt_sq (div_nonneg (by linarith) ha_pos.le)]
        field_simp [ha_pos.ne']
      obtain ⟨h0_c, h1_c, hq_c, hlip_c⟩ := hpolar_cap false u r w hu_unit (norm_nonneg _) hrw_sq
        hw_eq (by rw [abs_of_neg hw_neg]; linarith)
      exact hdist_from_curve x y (Sum.inl false) _ hy_x (h0_c.trans hy_eq.symm) h1_c hq_c hlip_c
    · -- Middle band `-(a - 1 / 3) < w < a - 1 / 3`:
      push Not at hw_top hw_bot
      have hw_abs : |w| ≤ a - 1 / 3 := abs_le.mpr ⟨hw_bot.le, hw_top.le⟩
      -- Choose nearest slice index `ℓ : Fin L` with `|w - z_ℓ| ≤ 1 / 3` and `|z_ℓ| ≤ a - 2 / 3`:
      set n₀ : ℤ := Int.floor ((3 / 2 : ℝ) * w + 1 / 2)
      set M_q : ℤ := 3 * (q : ℤ) - 1
      set k_cl : ℤ := min (max n₀ (-M_q)) M_q
      have hMq_nn : 0 ≤ M_q := by dsimp [M_q]; omega
      have hk_lo : -M_q ≤ k_cl := le_min (le_max_right _ _) (by linarith)
      have hk_hi : k_cl ≤ M_q := min_le_right _ _
      set ℓ_nat : ℕ := (k_cl + M_q).toNat
      have hℓ_lt : ℓ_nat < L := by
        rw [hL_eq]; dsimp [ℓ_nat]
        have hsum_nn : 0 ≤ k_cl + M_q := by linarith
        have hsum_lt : k_cl + M_q < (6 * q - 1 : ℤ) := by dsimp [M_q]; omega
        omega
      let ℓ : Fin L := ⟨ℓ_nat, hℓ_lt⟩
      have hzℓ_eq : prolateRingHeight a L ℓ = (2 / 3 : ℝ) * (k_cl : ℝ) := by
        dsimp [prolateRingHeight, ℓ, ℓ_nat]
        rw [ha_eq, hL_eq]
        have hcast_ℓ : ((k_cl + M_q).toNat : ℝ) = (k_cl : ℝ) + (M_q : ℝ) := by
          have hnn : 0 ≤ k_cl + M_q := by linarith
          exact_mod_cast Int.toNat_of_nonneg hnn
        have hcast_L : ((6 * q - 1 : ℕ) : ℝ) + 1 = 6 * (q : ℝ) := by
          have h1 : 1 ≤ 6 * q := by omega
          rw [Nat.cast_sub h1]; push_cast; ring
        have hcast_M : (M_q : ℝ) = 3 * (q : ℝ) - 1 := by dsimp [M_q]; push_cast; ring
        rw [hcast_ℓ, hcast_L, hcast_M]
        have hq_ne : (6 * (q : ℝ)) ≠ 0 := by linarith
        field_simp [hq_ne]; ring
      have hzℓ_abs : |prolateRingHeight a L ℓ| ≤ a - 1 / 3 := by
        rw [hzℓ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        have hk_abs : |(k_cl : ℝ)| ≤ (M_q : ℝ) := by
          exact_mod_cast abs_le.mpr ⟨hk_lo, hk_hi⟩
        have hcast_M : (M_q : ℝ) = 3 * (q : ℝ) - 1 := by dsimp [M_q]; push_cast; ring
        linarith
      have hw_zℓ_le : |w - prolateRingHeight a L ℓ| ≤ 1 / 3 := by
        rw [hzℓ_eq]
        have hn₀_lo : (n₀ : ℝ) ≤ (3 / 2 : ℝ) * w + 1 / 2 := Int.floor_le _
        have hn₀_hi : (3 / 2 : ℝ) * w + 1 / 2 < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
        have hw_lo_q : -(3 * (q : ℝ) - 1 / 2) ≤ (3 / 2 : ℝ) * w := by linarith
        have hw_hi_q : (3 / 2 : ℝ) * w ≤ 3 * (q : ℝ) - 1 / 2 := by linarith
        have hn₀_ge_M : -M_q ≤ n₀ := by
          have hlt : ((-M_q : ℤ) - 1 : ℝ) < (n₀ : ℝ) := by
            have hcast_M : ((-M_q : ℤ) : ℝ) = -(3 * (q : ℝ) - 1) := by
              dsimp [M_q]; push_cast; ring
            rw [hcast_M]; linarith
          have hlt_z : -M_q - 1 < n₀ := by exact_mod_cast hlt
          omega
        have hmax_eq : max n₀ (-M_q) = n₀ := max_eq_left hn₀_ge_M
        have hscaled : |(3 / 2 : ℝ) * w - (k_cl : ℝ)| ≤ 1 / 2 := by
          dsimp [k_cl]; rw [hmax_eq]
          rcases le_total n₀ M_q with hle | hge
          · rw [min_eq_left hle]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · rw [min_eq_right hge]
            have hlt_ge : M_q < n₀ ∨ M_q = n₀ := lt_or_eq_of_le hge
            rcases hlt_ge with hstrict | heq_M
            · have hn_ge_3q : 3 * (q : ℤ) ≤ n₀ := by dsimp [M_q] at hstrict; omega
              have hn_real : 3 * (q : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn_ge_3q
              have hcast_M : (M_q : ℝ) = 3 * (q : ℝ) - 1 := by dsimp [M_q]; push_cast; ring
              rw [hcast_M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · rw [heq_M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hrew : w - (2 / 3 : ℝ) * (k_cl : ℝ) =
            (2 / 3 : ℝ) * ((3 / 2 : ℝ) * w - (k_cl : ℝ)) := by ring
        rw [hrew, abs_mul, abs_of_pos (by norm_num)]
        linarith
      -- Pick slice vertex `j : J` with `c₀ ≤ ⟪u, sliceUnit ℓ j⟫`:
      obtain ⟨j, hj_in⟩ := hcov_slice ℓ u hu_unit
      obtain ⟨γ_euc, hγ0, hγ1, hγ_q, hγ_lip⟩ :=
        prolate_mid_band_curve_props ha8 (norm_nonneg _) hrw_sq hw_abs hzℓ_abs hw_zℓ_le
          hc₀_pos hR_nn hu_unit (hunit ℓ j) hj_in hmid_bd
      exact hdist_from_curve x y (Sum.inr (ℓ, j)) γ_euc hy_x (hγ0.trans hy_eq.symm) hγ1 hγ_q hγ_lip

/-- Azimuthal angle $\varphi_\ell(j) = \frac{\pi}{6}(\ell \bmod 2) + \frac{2\pi j}{6}$ on the
`ℓ`-th hexagonal ring of `prolateSpheroidHex3`. -/
def hexSliceAngle (ℓ : ℕ) (j : Fin 6) : ℝ :=
  (Real.pi / 6) * ((ℓ % 2 : ℕ) : ℝ) + 2 * Real.pi * (j.1 : ℝ) / 6

/-- Unit cross-section vertices on `S^1 ⊂ Euc 2` for `prolateSpheroidHex3`. -/
def hexSliceUnit (L : ℕ) (ℓ : Fin L) (j : Fin 6) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos (hexSliceAngle ℓ.1 j), Real.sin (hexSliceAngle ℓ.1 j)]

def hexStandardPair : Fin 6 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1 / 2, Real.sqrt 3 / 2)
  | 2 => (-(1 / 2), Real.sqrt 3 / 2)
  | 3 => (-1, 0)
  | 4 => (-(1 / 2), -(Real.sqrt 3 / 2))
  | 5 => (1 / 2, -(Real.sqrt 3 / 2))

-- tier: T2
lemma hexSliceUnit_props (L : ℕ) (hL : 1 ≤ L) :
    (∀ (ℓ : Fin L) (j : Fin 6), ‖hexSliceUnit L ℓ j‖ = 1) ∧
    (∀ ℓ : Fin L, Function.Injective (hexSliceUnit L ℓ)) ∧
    (Metric.closedBall (0 : Euc 2) (1 / 4) ⊆
      convexHull ℝ (Set.range (hexSliceUnit L ⟨0, hL⟩))) ∧
    (∀ (ℓ : Fin L) (u : Euc 2), ‖u‖ = 1 →
      ∃ j : Fin 6, (17 / 20 : ℝ) ≤ ⟪u, hexSliceUnit L ℓ j⟫) := by
  have hsq3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbase_pair : ∀ j : Fin 6,
      Real.cos (2 * Real.pi * (j.1 : ℝ) / 6) = (hexStandardPair j).1 ∧
      Real.sin (2 * Real.pi * (j.1 : ℝ) / 6) = (hexStandardPair j).2 := by
    intro j
    fin_cases j
    · simp [hexStandardPair]
    · dsimp only; rw [Nat.cast_one]
      change Real.cos (2 * Real.pi * 1 / 6) = 1 / 2 ∧
        Real.sin (2 * Real.pi * 1 / 6) = Real.sqrt 3 / 2
      have harg : 2 * Real.pi * 1 / 6 = Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_div_three, Real.sin_pi_div_three]; exact ⟨rfl, rfl⟩
    · change Real.cos (2 * Real.pi * 2 / 6) = -(1 / 2) ∧
        Real.sin (2 * Real.pi * 2 / 6) = Real.sqrt 3 / 2
      have harg : 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      exact ⟨rfl, rfl⟩
    · change Real.cos (2 * Real.pi * 3 / 6) = -1 ∧ Real.sin (2 * Real.pi * 3 / 6) = 0
      have harg : 2 * Real.pi * 3 / 6 = Real.pi := by ring
      rw [harg, Real.cos_pi, Real.sin_pi]; exact ⟨rfl, rfl⟩
    · change Real.cos (2 * Real.pi * 4 / 6) = -(1 / 2) ∧
        Real.sin (2 * Real.pi * 4 / 6) = -(Real.sqrt 3 / 2)
      have harg : 2 * Real.pi * 4 / 6 = Real.pi + Real.pi / 3 := by ring
      rw [harg, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      constructor <;> ring
    · change Real.cos (2 * Real.pi * 5 / 6) = 1 / 2 ∧
        Real.sin (2 * Real.pi * 5 / 6) = -(Real.sqrt 3 / 2)
      have harg : 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      constructor <;> ring
  have hunit : ∀ (ℓ : Fin L) (j : Fin 6), ‖hexSliceUnit L ℓ j‖ = 1 := by
    intro ℓ j
    have hsq : ‖hexSliceUnit L ℓ j‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      change Real.cos (hexSliceAngle ℓ.1 j) * Real.cos (hexSliceAngle ℓ.1 j) +
        Real.sin (hexSliceAngle ℓ.1 j) * Real.sin (hexSliceAngle ℓ.1 j) = 1 ^ 2
      linarith [Real.sin_sq_add_cos_sq (hexSliceAngle ℓ.1 j)]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  -- Rotation identity relating `hexSliceUnit L ℓ j` to `hexStandardPair j`:
  have hrot_inner : ∀ (ℓ : Fin L) (u : Euc 2) (j : Fin 6),
      let θ₀ := (Real.pi / 6) * ((ℓ.1 % 2 : ℕ) : ℝ)
      ⟪u, hexSliceUnit L ℓ j⟫ =
        (hexStandardPair j).1 * (Real.cos θ₀ * u.ofLp 0 + Real.sin θ₀ * u.ofLp 1) +
          (hexStandardPair j).2 * (-Real.sin θ₀ * u.ofLp 0 + Real.cos θ₀ * u.ofLp 1) := by
    intro ℓ u j
    dsimp only
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change Real.cos (hexSliceAngle ℓ.1 j) * u.ofLp 0 +
      Real.sin (hexSliceAngle ℓ.1 j) * u.ofLp 1 = _
    dsimp [hexSliceAngle]
    rw [Real.cos_add, Real.sin_add, (hbase_pair j).1, (hbase_pair j).2]
    ring
  have hinj : ∀ ℓ : Fin L, Function.Injective (hexSliceUnit L ℓ) := by
    intro ℓ j₁ j₂ heq
    let θ₀ : ℝ := (Real.pi / 6) * ((ℓ.1 % 2 : ℕ) : ℝ)
    let e₀ : Euc 2 := WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀]
    let e₁ : Euc 2 := WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀]
    have he₀_eval : ∀ j : Fin 6, ⟪e₀, hexSliceUnit L ℓ j⟫ = (hexStandardPair j).1 := by
      intro j
      have h := hrot_inner ℓ e₀ j
      dsimp only at h
      have he00 : e₀.ofLp 0 = Real.cos θ₀ := rfl
      have he01 : e₀.ofLp 1 = Real.sin θ₀ := rfl
      rw [he00, he01] at h
      change ⟪e₀, hexSliceUnit L ℓ j⟫ =
        (hexStandardPair j).1 * (Real.cos θ₀ * Real.cos θ₀ + Real.sin θ₀ * Real.sin θ₀) +
          (hexStandardPair j).2 * (-Real.sin θ₀ * Real.cos θ₀ + Real.cos θ₀ * Real.sin θ₀) at h
      rw [h]
      linear_combination (hexStandardPair j).1 * Real.sin_sq_add_cos_sq θ₀
    have he₁_eval : ∀ j : Fin 6, ⟪e₁, hexSliceUnit L ℓ j⟫ = (hexStandardPair j).2 := by
      intro j
      have h := hrot_inner ℓ e₁ j
      dsimp only at h
      have he10 : e₁.ofLp 0 = -Real.sin θ₀ := rfl
      have he11 : e₁.ofLp 1 = Real.cos θ₀ := rfl
      rw [he10, he11] at h
      change ⟪e₁, hexSliceUnit L ℓ j⟫ =
        (hexStandardPair j).1 * (Real.cos θ₀ * -Real.sin θ₀ + Real.sin θ₀ * Real.cos θ₀) +
          (hexStandardPair j).2 * (-Real.sin θ₀ * -Real.sin θ₀ + Real.cos θ₀ * Real.cos θ₀) at h
      rw [h]
      linear_combination (hexStandardPair j).2 * Real.sin_sq_add_cos_sq θ₀
    have hc_eq : (hexStandardPair j₁).1 = (hexStandardPair j₂).1 := by
      rw [← he₀_eval j₁, ← he₀_eval j₂, heq]
    have hs_eq : (hexStandardPair j₁).2 = (hexStandardPair j₂).2 := by
      rw [← he₁_eval j₁, ← he₁_eval j₂, heq]
    fin_cases j₁ <;> fin_cases j₂
    all_goals
      first
      | rfl
      | (exfalso; dsimp [hexStandardPair] at hc_eq hs_eq; linarith)
  -- Ball inclusion at `ℓ = 0`:
  have hball0 : Metric.closedBall (0 : Euc 2) (1 / 4) ⊆
      convexHull ℝ (Set.range (hexSliceUnit L ⟨0, hL⟩)) := by
    let ℓ₀ : Fin L := ⟨0, hL⟩
    set S₀ := Set.range (hexSliceUnit L ℓ₀)
    have hh_eval : ∀ j : Fin 6, hexSliceUnit L ℓ₀ j =
        WithLp.toLp 2 ![(hexStandardPair j).1, (hexStandardPair j).2] := by
      intro j
      have hc := (hbase_pair j).1
      have hs := (hbase_pair j).2
      ext i; fin_cases i <;> simp [hexSliceUnit, hexSliceAngle, ℓ₀, hc, hs]
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hx0_abs : |x.ofLp 0| ≤ 1 / 4 := by
      have : |x.ofLp 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (x.ofLp 1), norm_nonneg x]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp this
    have hx1_abs : |x.ofLp 1| ≤ 1 / 4 := by
      have : |x.ofLp 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (x.ofLp 0), norm_nonneg x]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp this
    have hym_pos : WithLp.toLp 2 ![0, Real.sqrt 3 / 2] ∈ convexHull ℝ S₀ := by
      have hmid : WithLp.toLp 2 ![(0 : ℝ), Real.sqrt 3 / 2] =
          (1 / 2 : ℝ) • hexSliceUnit L ℓ₀ 1 + (1 / 2 : ℝ) • hexSliceUnit L ℓ₀ 2 := by
        rw [hh_eval 1, hh_eval 2]; dsimp [hexStandardPair]
        ext i; (fin_cases i <;> simp); ring
      rw [hmid]
      exact convex_convexHull ℝ S₀ (subset_convexHull ℝ S₀ ⟨1, rfl⟩)
        (subset_convexHull ℝ S₀ ⟨2, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    have hym_neg : WithLp.toLp 2 ![0, -(Real.sqrt 3 / 2)] ∈ convexHull ℝ S₀ := by
      have hmid : WithLp.toLp 2 ![(0 : ℝ), -(Real.sqrt 3 / 2)] =
          (1 / 2 : ℝ) • hexSliceUnit L ℓ₀ 4 + (1 / 2 : ℝ) • hexSliceUnit L ℓ₀ 5 := by
        rw [hh_eval 4, hh_eval 5]; dsimp [hexStandardPair]
        ext i; (fin_cases i <;> simp); ring
      rw [hmid]
      exact convex_convexHull ℝ S₀ (subset_convexHull ℝ S₀ ⟨4, rfl⟩)
        (subset_convexHull ℝ S₀ ⟨5, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    have hxp_mem : WithLp.toLp 2 ![2 * x.ofLp 0, 0] ∈ convexHull ℝ S₀ := by
      set α := (1 + 2 * x.ofLp 0) / 2
      have hα0 : 0 ≤ α := by dsimp [α]; linarith [(abs_le.mp hx0_abs).1]
      have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith [(abs_le.mp hx0_abs).2]
      have heq : WithLp.toLp 2 ![2 * x.ofLp 0, (0 : ℝ)] =
          α • hexSliceUnit L ℓ₀ 0 + (1 - α) • hexSliceUnit L ℓ₀ 3 := by
        rw [hh_eval 0, hh_eval 3]; dsimp [hexStandardPair]
        ext i; (fin_cases i <;> simp [α]); ring
      rw [heq]
      exact convex_convexHull ℝ S₀ (subset_convexHull ℝ S₀ ⟨0, rfl⟩)
        (subset_convexHull ℝ S₀ ⟨3, rfl⟩) hα0 hα1 (by ring)
    have hyp_mem : WithLp.toLp 2 ![0, 2 * x.ofLp 1] ∈ convexHull ℝ S₀ := by
      set β := (1 + 4 * x.ofLp 1 / Real.sqrt 3) / 2
      have hsq3_pos : 0 < Real.sqrt 3 := by linarith
      have hdiv_le : |4 * x.ofLp 1 / Real.sqrt 3| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hsq3_pos,
          div_le_one hsq3_pos]
        linarith
      have hβ0 : 0 ≤ β := by dsimp [β]; linarith [(abs_le.mp hdiv_le).1]
      have hβ1 : 0 ≤ 1 - β := by dsimp [β]; linarith [(abs_le.mp hdiv_le).2]
      have heq : WithLp.toLp 2 ![(0 : ℝ), 2 * x.ofLp 1] =
          β • WithLp.toLp 2 ![0, Real.sqrt 3 / 2] +
            (1 - β) • WithLp.toLp 2 ![0, -(Real.sqrt 3 / 2)] := by
        ext i; fin_cases i
        · simp
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change 2 * x.ofLp 1 = β * (Real.sqrt 3 / 2) + (1 - β) * -(Real.sqrt 3 / 2)
          dsimp [β]; field_simp [hsq3_pos.ne']; ring
      rw [heq]
      exact convex_convexHull ℝ S₀ hym_pos hym_neg hβ0 hβ1 (by ring)
    have hx_mid : x =
        (1 / 2 : ℝ) • WithLp.toLp 2 ![2 * x.ofLp 0, 0] +
          (1 / 2 : ℝ) • WithLp.toLp 2 ![0, 2 * x.ofLp 1] := by
      ext i; fin_cases i <;> simp
    rw [hx_mid]
    exact convex_convexHull ℝ S₀ hxp_mem hyp_mem (by norm_num) (by norm_num) (by norm_num)
  -- Spherical dot-product covering `∃ j : Fin 6, 17 / 20 ≤ ⟪u, hexSliceUnit L ℓ j⟫`:
  have hcov : ∀ (ℓ : Fin L) (u : Euc 2), ‖u‖ = 1 →
      ∃ j : Fin 6, (17 / 20 : ℝ) ≤ ⟪u, hexSliceUnit L ℓ j⟫ := by
    intro ℓ u hu
    set θ₀ := (Real.pi / 6) * ((ℓ.1 % 2 : ℕ) : ℝ)
    set ux := Real.cos θ₀ * u.ofLp 0 + Real.sin θ₀ * u.ofLp 1
    set uy := -Real.sin θ₀ * u.ofLp 0 + Real.cos θ₀ * u.ofLp 1
    have hu'_sq : ux ^ 2 + uy ^ 2 = 1 := by
      have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
        have h1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial]
          ring
        rw [h1, hu, one_pow]
      have hsc := Real.sin_sq_add_cos_sq θ₀
      dsimp [ux, uy]
      calc (Real.cos θ₀ * u.ofLp 0 + Real.sin θ₀ * u.ofLp 1) ^ 2 +
            (-Real.sin θ₀ * u.ofLp 0 + Real.cos θ₀ * u.ofLp 1) ^ 2
          = (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by ring
        _ = 1 := by rw [hsc, hu_sq, mul_one]
    by_cases hx_big : Real.sqrt 3 / 2 ≤ |ux|
    · rcases le_total 0 ux with hx0 | hx0
      · refine ⟨0, ?_⟩
        rw [hrot_inner ℓ u 0]; dsimp [hexStandardPair]
        rw [abs_of_nonneg hx0] at hx_big; linarith
      · refine ⟨3, ?_⟩
        rw [hrot_inner ℓ u 3]; dsimp [hexStandardPair]
        rw [abs_of_nonpos hx0] at hx_big; linarith
    · push Not at hx_big
      have hcomb_ge : Real.sqrt 3 / 2 ≤ (1 / 2 : ℝ) * |ux| + (Real.sqrt 3 / 2) * |uy| := by
        set ax := |ux|
        set ay := |uy|
        have hax_nn : 0 ≤ ax := abs_nonneg _
        have hay_nn : 0 ≤ ay := abs_nonneg _
        have hsum_sq : ax ^ 2 + ay ^ 2 = 1 := by dsimp [ax, ay]; rw [sq_abs, sq_abs, hu'_sq]
        have hax_sq : ax ^ 2 ≤ 3 / 4 := by
          have := pow_le_pow_left₀ hax_nn hx_big.le 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at this; linarith
        have hay_ge : ax ≤ Real.sqrt 3 * ay := by
          have h3ay : ax ^ 2 ≤ (Real.sqrt 3 * ay) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
          exact (sq_le_sq₀ hax_nn (by positivity)).mp h3ay
        have hsq_ge : (Real.sqrt 3 / 2) ^ 2 ≤ ((1 / 2 : ℝ) * ax + (Real.sqrt 3 / 2) * ay) ^ 2 := by
          have hid : ((1 / 2 : ℝ) * ax + (Real.sqrt 3 / 2) * ay) ^ 2 -
              (3 / 4 : ℝ) * (ax ^ 2 + ay ^ 2) =
                (ax / 2) * (Real.sqrt 3 * ay - ax) := by
            have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            nlinarith
          have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [hsum_sq, mul_one] at hid
          rw [h3]
          have hnn_rhs : 0 ≤ (ax / 2) * (Real.sqrt 3 * ay - ax) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_ge
      rcases le_total 0 ux with hx0 | hx0 <;> rcases le_total 0 uy with hy0 | hy0
      · refine ⟨1, ?_⟩
        rw [hrot_inner ℓ u 1]; dsimp [hexStandardPair]
        rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hcomb_ge; linarith
      · refine ⟨5, ?_⟩
        rw [hrot_inner ℓ u 5]; dsimp [hexStandardPair]
        rw [abs_of_nonneg hx0, abs_of_nonpos hy0] at hcomb_ge; linarith
      · refine ⟨2, ?_⟩
        rw [hrot_inner ℓ u 2]; dsimp [hexStandardPair]
        rw [abs_of_nonpos hx0, abs_of_nonneg hy0] at hcomb_ge; linarith
      · refine ⟨4, ?_⟩
        rw [hrot_inner ℓ u 4]; dsimp [hexStandardPair]
        rw [abs_of_nonpos hx0, abs_of_nonpos hy0] at hcomb_ge; linarith
  exact ⟨hunit, hinj, hball0, hcov⟩

/-- **3D Prolate-Spheroid Hexagonal Hull `prolateSpheroidHex3 a L ha hL`** (`E_3(a, L)` on
$x^2 + y^2 + (z / a)^2 = 1$, `AlexandrovSpectralPolytopes-V7-2026.tex` Appendix A & Table 2). -/
def prolateSpheroidHex3 (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) : ConvexPolytope 3 :=
  mkProlatePolytope a L ha hL (hexSliceUnit L)
    (hexSliceUnit_props L hL).1 (hexSliceUnit_props L hL).2.1
    ⟨1 / 4, by norm_num, (hexSliceUnit_props L hL).2.2.1⟩

/-- Exact vertex exposure (`V(conv(X)) = X`), cardinality $N_V = 6 L + 2$, and pole-to-pole
intrinsic vertex diameter lower bound $D_V \ge 2 a$ for `prolateSpheroidHex3`. -/
-- tier: T2
theorem prolateSpheroidHex3_structure (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) :
    let P := prolateSpheroidHex3 a L ha hL
    (0 : Euc 3) ∈ interior P.carrier ∧
    P.vertices = Set.range (prolatePos a L (hexSliceUnit L)) ∧
    Fintype.card P.Vertex = 6 * L + 2 ∧
    2 * a ≤ vertexBoundaryDiam P (by decide) := by
  dsimp only [prolateSpheroidHex3]
  obtain ⟨h0, _, hverts, hcard, hdiam⟩ :=
    mkProlatePolytope_structure a L ha hL (hexSliceUnit L)
      (hexSliceUnit_props L hL).1 (hexSliceUnit_props L hL).2.1
      ⟨1 / 4, by norm_num, (hexSliceUnit_props L hL).2.2.1⟩
  rw [Fintype.card_fin] at hcard
  exact ⟨h0, hverts, hcard, hdiam⟩

/-- **Certified Non-Vacuous $K = 0$ Benchmarks on `prolateSpheroidHex3`**
(`E_3(8, 23)` Weak `†` and `E_3(20, 59)` Weak+Strong `†`, V7 Table 2 & `benchmarks_v7.json`). -/
-- tier: T2
theorem prolateSpheroidHex3_calibrated_benchmarks :
    let P₁ := prolateSpheroidHex3 8 23 (by norm_num) (by decide)
    let P₂ := prolateSpheroidHex3 20 59 (by norm_num) (by decide)
    (Fintype.card P₁.Vertex = 140 ∧
      16 ≤ vertexBoundaryDiam P₁ (by decide) ∧
      boundaryVoronoiRadius P₁ (by decide) ≤ 4 / 5 ∧
      roughScaleRatioWeak P₁ (by decide) < uniformTwoPointThreshold) ∧
    (Fintype.card P₂.Vertex = 356 ∧
      40 ≤ vertexBoundaryDiam P₂ (by decide) ∧
      boundaryVoronoiRadius P₂ (by decide) ≤ 4 / 5 ∧
      roughScaleRatioWeak P₂ (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong P₂ (by decide) < 1 / 2) := by
  dsimp only
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR₁ : boundaryVoronoiRadius (prolateSpheroidHex3 8 23 (by norm_num) (by decide))
      (by decide) ≤ 4 / 5 :=
    prolate_boundaryVoronoiRadius_le (by decide : 1 ≤ 2) (q := 4) (by decide)
      (by norm_num) rfl (by norm_num) (by decide) (hexSliceUnit 23)
      (hexSliceUnit_props 23 (by decide)).1 (hexSliceUnit_props 23 (by decide)).2.1
      ⟨1 / 4, by norm_num, (hexSliceUnit_props 23 (by decide)).2.2.1⟩
      (c₀ := 17 / 20) (R_cov := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (hexSliceUnit_props 23 (by decide)).2.2.2 (by norm_num) (by norm_num)
  have hR₂ : boundaryVoronoiRadius (prolateSpheroidHex3 20 59 (by norm_num) (by decide))
      (by decide) ≤ 4 / 5 :=
    prolate_boundaryVoronoiRadius_le (by decide : 1 ≤ 2) (q := 10) (by decide)
      (by norm_num) rfl (by norm_num) (by decide) (hexSliceUnit 59)
      (hexSliceUnit_props 59 (by decide)).1 (hexSliceUnit_props 59 (by decide)).2.1
      ⟨1 / 4, by norm_num, (hexSliceUnit_props 59 (by decide)).2.2.1⟩
      (c₀ := 17 / 20) (R_cov := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (hexSliceUnit_props 59 (by decide)).2.2.2 (by norm_num) (by norm_num)
  obtain ⟨_, _, hc₁, hd₁⟩ := prolateSpheroidHex3_structure 8 23 (by norm_num) (by decide)
  obtain ⟨_, _, hc₂, hd₂⟩ := prolateSpheroidHex3_structure 20 59 (by norm_num) (by decide)
  have hd₁_16 : (16 : ℝ) ≤ vertexBoundaryDiam
      (prolateSpheroidHex3 8 23 (by norm_num) (by decide)) (by decide) := by linarith
  have hd₂_40 : (40 : ℝ) ≤ vertexBoundaryDiam
      (prolateSpheroidHex3 20 59 (by norm_num) (by decide)) (by decide) := by linarith
  have halg₁ := (v7_prolate_thresholds_alg
    (boundaryVoronoiRadius_nonneg _ (by decide)) (by linarith) hsq2_gt).1 hR₁ hd₁_16
  have halg₂ := (v7_prolate_thresholds_alg
    (boundaryVoronoiRadius_nonneg _ (by decide)) (by linarith) hsq2_gt).2.1 hR₂ hd₂_40
  have hstrong₂ : roughScaleRatioStrong
      (prolateSpheroidHex3 20 59 (by norm_num) (by decide)) (by decide) < 1 / 2 := by
    unfold roughScaleRatioStrong
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num)
      (boundaryVoronoiRadius_nonneg _ (by decide))) (by linarith)) ?_
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact halg₂.2
  exact ⟨⟨hc₁.trans v7_prolate3_counts.1, hd₁_16, hR₁, halg₁⟩,
    ⟨hc₂.trans v7_prolate3_counts.2, hd₂_40, hR₂, halg₂.1, hstrong₂⟩⟩

-- tier: T1
lemma qRotSO3_pow_ortho (k : ℕ) :
    (qRotSO3 ^ k)ᵀ * (qRotSO3 ^ k) = 1 ∧
    (qRotSO3 ^ k) * (qRotSO3 ^ k)ᵀ = 1 ∧
    Matrix.det (qRotSO3 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, hdet⟩ := ih
    rw [pow_succ, Matrix.transpose_mul, Matrix.det_mul, hdet, qRotSO3_det, one_mul]
    refine ⟨?_, ?_, rfl⟩
    · calc qRotSO3ᵀ * (qRotSO3 ^ n)ᵀ * (qRotSO3 ^ n * qRotSO3)
          = qRotSO3ᵀ * ((qRotSO3 ^ n)ᵀ * (qRotSO3 ^ n)) * qRotSO3 := by simp [Matrix.mul_assoc]
        _ = qRotSO3ᵀ * qRotSO3 := by rw [h1, Matrix.mul_one]
        _ = 1 := qRotSO3_transpose_mul_self
    · calc qRotSO3 ^ n * qRotSO3 * (qRotSO3ᵀ * (qRotSO3 ^ n)ᵀ)
          = qRotSO3 ^ n * (qRotSO3 * qRotSO3ᵀ) * (qRotSO3 ^ n)ᵀ := by simp [Matrix.mul_assoc]
        _ = (qRotSO3 ^ n) * (qRotSO3 ^ n)ᵀ := by rw [qRotSO3_mul_transpose_self, Matrix.mul_one]
        _ = 1 := h2

/-- Rational-$SO(3)$-rotated base icosahedron cross-section vertices
`(qRotSO3 ^ ℓ) V(I_0) ⊂ S^2 ⊂ Euc 3` for `prolateSpheroidIco4`. -/
def icoRotSliceUnit (L : ℕ) (ℓ : Fin L) (j : (icosahedronMesh 0).Vert) : Euc 3 :=
  WithLp.toLp 2 ((qRotSO3 ^ ℓ.1).mulVec ((icosahedronMesh 0).pos j).ofLp)

-- tier: T2
lemma icoRotSliceUnit_props (L : ℕ) (hL : 1 ≤ L) :
    (∀ (ℓ : Fin L) (j : (icosahedronMesh 0).Vert), ‖icoRotSliceUnit L ℓ j‖ = 1) ∧
    (∀ ℓ : Fin L, Function.Injective (icoRotSliceUnit L ℓ)) ∧
    (Metric.closedBall (0 : Euc 3) (icoInballRadius 0) ⊆
      convexHull ℝ (Set.range (icoRotSliceUnit L ⟨0, hL⟩))) ∧
    (∀ (ℓ : Fin L) (u : Euc 3), ‖u‖ = 1 →
      ∃ j : (icosahedronMesh 0).Vert, (79 / 100 : ℝ) ≤ ⟪u, icoRotSliceUnit L ℓ j⟫) := by
  have hortho_inner : ∀ (k : ℕ) (x y : Euc 3),
      ⟪WithLp.toLp 2 ((qRotSO3 ^ k).mulVec x.ofLp),
        WithLp.toLp 2 ((qRotSO3 ^ k).mulVec y.ofLp)⟫ = ⟪x, y⟫ := by
    intro k x y
    obtain ⟨hTM, _, _⟩ := qRotSO3_pow_ortho k
    set M := qRotSO3 ^ k
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change ∑ i : Fin 3, M.mulVec y.ofLp i * M.mulVec x.ofLp i = ∑ i : Fin 3, y.ofLp i * x.ofLp i
    have hdot : (∑ i : Fin 3, M.mulVec y.ofLp i * M.mulVec x.ofLp i) =
        dotProduct y.ofLp ((Mᵀ * M).mulVec x.ofLp) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Fin.sum_univ_three]
      ring
    rw [hdot, hTM, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]
  have hortho_norm : ∀ (k : ℕ) (x : Euc 3),
      ‖WithLp.toLp 2 ((qRotSO3 ^ k).mulVec x.ofLp)‖ = ‖x‖ := by
    intro k x
    have hsq : ‖WithLp.toLp 2 ((qRotSO3 ^ k).mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hortho_inner, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hunit : ∀ (ℓ : Fin L) (j : (icosahedronMesh 0).Vert), ‖icoRotSliceUnit L ℓ j‖ = 1 := by
    intro ℓ j; dsimp [icoRotSliceUnit]; rw [hortho_norm]; exact (icosahedronMesh 0).pos_norm j
  have hinj : ∀ ℓ : Fin L, Function.Injective (icoRotSliceUnit L ℓ) := by
    intro ℓ j₁ j₂ heq
    obtain ⟨hTM, _, _⟩ := qRotSO3_pow_ortho ℓ.1
    have h1 := congrArg (fun z : Euc 3 ↦ (qRotSO3 ^ ℓ.1)ᵀ.mulVec z.ofLp) heq
    dsimp [icoRotSliceUnit] at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTM, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact (icosahedronMesh 0).pos_injective (WithLp.ofLp_injective 2 h1)
  have hball0 : Metric.closedBall (0 : Euc 3) (icoInballRadius 0) ⊆
      convexHull ℝ (Set.range (icoRotSliceUnit L ⟨0, hL⟩)) := by
    have hrange_eq : Set.range (icoRotSliceUnit L ⟨0, hL⟩) = Set.range (icosahedronMesh 0).pos := by
      ext x; simp [icoRotSliceUnit]
    rw [hrange_eq]
    have hP0_conv : (geodesicIcosahedron 0).carrier =
        convexHull ℝ (Set.range (icosahedronMesh 0).pos) := by
      rw [(geodesicIcosahedron 0).carrier_eq_convexHull]
      have hpts0 : (↑(geodesicIcosahedron 0).pts : Set (Euc 3)) =
          Set.range (icosahedronMesh 0).pos := by
        change (↑(Finset.univ.image (icosahedronMesh 0).pos) : Set (Euc 3)) = _; simp
      rw [hpts0]
    rw [← hP0_conv]
    exact (geodesicIcosahedron_pos_graph_nonvacuity 0).2.2.1
  -- Base icosahedron `S^2` covering cosine `icoInballRadius 0 ≥ 79 / 100`:
  have hc0_ge : (79 / 100 : ℝ) ≤ icoInballRadius 0 := by
    have hsq5_gt : (11 / 5 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq5_lt3 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hS0_sq : icoSMax 0 ^ 2 = (5 - Real.sqrt 5) / 10 := by
      dsimp [icoSMax]; exact Real.sq_sqrt (by linarith)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 79 / 100), icoInballRadius]
    refine Real.sqrt_le_sqrt ?_
    rw [hS0_sq]; linarith
  have hcov : ∀ (ℓ : Fin L) (u : Euc 3), ‖u‖ = 1 →
      ∃ j : (icosahedronMesh 0).Vert, (79 / 100 : ℝ) ≤ ⟪u, icoRotSliceUnit L ℓ j⟫ := by
    intro ℓ u hu
    obtain ⟨_, hMT, _⟩ := qRotSO3_pow_ortho ℓ.1
    let u₀ : Euc 3 := WithLp.toLp 2 ((qRotSO3 ^ ℓ.1)ᵀ.mulVec u.ofLp)
    have hu_eq : WithLp.toLp 2 ((qRotSO3 ^ ℓ.1).mulVec u₀.ofLp) = u := by
      apply WithLp.ofLp_injective 2
      dsimp [u₀]
      rw [Matrix.mulVec_mulVec, hMT, Matrix.one_mulVec]
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [← hortho_norm ℓ.1 u₀, hu_eq, hu]
    set M₀ := icosahedronMesh 0
    obtain ⟨hac_all, hsupp_all⟩ := icosahedronMesh_acute_and_support 0
    have hac_in : ∀ (t : M₀.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
        0 < ⟪M₀.pos (M₀.triVert t i) - M₀.pos (M₀.triVert t r),
            M₀.pos (M₀.triVert t j) - M₀.pos (M₀.triVert t r)⟫ :=
      fun t i j r hir hjr hij ↦ (hac_all t i j r hir hjr hij).2.1
    obtain ⟨hcramer, _, _, _, _, _, _, _⟩ := M₀.meshGauge_cramer_and_basic hac_in
    obtain ⟨t, α, hα, hu₀_sum⟩ := M₀.cone_cover u₀
    obtain ⟨hwt_pos, hck_le, _⟩ := hsupp_all t
    have hck_pos : 0 < icoInballRadius 0 := (geodesicIcosahedron_pos_graph_nonvacuity 0).1
    have hwt_le : ‖M₀.triNormal t‖ ≤ (icoInballRadius 0)⁻¹ :=
      (le_inv_comm₀ hck_pos hwt_pos).mp hck_le
    have hsum_α_le : ∑ i : Fin 3, α i ≤ (icoInballRadius 0)⁻¹ := by
      have hsum_eq : ∑ i : Fin 3, α i = ⟪M₀.triNormal t, u₀⟫ :=
        ((hcramer t u₀).2.2 α hu₀_sum).2.symm
      calc ∑ i : Fin 3, α i = ⟪M₀.triNormal t, u₀⟫ := hsum_eq
        _ ≤ ‖M₀.triNormal t‖ * ‖u₀‖ := real_inner_le_norm _ _
        _ = ‖M₀.triNormal t‖ := by rw [hu₀_norm, mul_one]
        _ ≤ (icoInballRadius 0)⁻¹ := hwt_le
    have hsum_in_eq1 : ∑ i : Fin 3, α i * ⟪u₀, M₀.pos (M₀.triVert t i)⟫ = 1 := by
      have h1 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
      calc ∑ i : Fin 3, α i * ⟪u₀, M₀.pos (M₀.triVert t i)⟫
          = ⟪u₀, ∑ i : Fin 3, α i • M₀.pos (M₀.triVert t i)⟫ := by
            rw [inner_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (inner_smul_right _ _ _).symm
        _ = ⟪u₀, u₀⟫ := congrArg (inner ℝ u₀) hu₀_sum.symm
        _ = 1 := h1
    obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i ↦ ⟪u₀, M₀.pos (M₀.triVert t i)⟫) Finset.univ_nonempty
    set m_val := ⟪u₀, M₀.pos (M₀.triVert t i_max)⟫
    have hm_pos : 0 < m_val := by
      by_contra hle0; push Not at hle0
      have hsum_le0 : ∑ i : Fin 3, α i * ⟪u₀, M₀.pos (M₀.triVert t i)⟫ ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hα i) ((hi_max i (Finset.mem_univ i)).trans hle0)
      linarith
    have h1_le_mul : 1 ≤ (icoInballRadius 0)⁻¹ * m_val := by
      calc (1 : ℝ) = ∑ i : Fin 3, α i * ⟪u₀, M₀.pos (M₀.triVert t i)⟫ := hsum_in_eq1.symm
        _ ≤ ∑ i : Fin 3, α i * m_val := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hi_max i (Finset.mem_univ i)) (hα i)
        _ = (∑ i : Fin 3, α i) * m_val := (Finset.sum_mul _ _ _).symm
        _ ≤ (icoInballRadius 0)⁻¹ * m_val := mul_le_mul_of_nonneg_right hsum_α_le hm_pos.le
    have hm_ge_c0 : icoInballRadius 0 ≤ m_val := by
      have := mul_le_mul_of_nonneg_left h1_le_mul hck_pos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hck_pos.ne', one_mul] at this
    refine ⟨M₀.triVert t i_max, hc0_ge.trans (hm_ge_c0.trans_eq ?_)⟩
    dsimp [m_val, icoRotSliceUnit]
    rw [← hortho_inner ℓ.1 u₀ (M₀.pos (M₀.triVert t i_max)), hu_eq]
  exact ⟨hunit, hinj, hball0, hcov⟩

/-- **4D Rational-$SO(3)$ Prolate-Spheroid Icosahedral Hull `prolateSpheroidIco4 a L ha hL`**
(`E_4(a, L)` on $x_1^2 + x_2^2 + x_3^2 + (x_4 / a)^2 = 1$, V7 Appendix A & Table 3). -/
def prolateSpheroidIco4 (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) : ConvexPolytope 4 :=
  mkProlatePolytope a L ha hL (icoRotSliceUnit L)
    (icoRotSliceUnit_props L hL).1 (icoRotSliceUnit_props L hL).2.1
    ⟨icoInballRadius 0, (geodesicIcosahedron_pos_graph_nonvacuity 0).1,
      (icoRotSliceUnit_props L hL).2.2.1⟩

/-- Exact vertex exposure (`V(conv(X)) = X`), cardinality $N_V = 12 L + 2$, and pole-to-pole
intrinsic vertex diameter lower bound $D_V \ge 2 a$ for `prolateSpheroidIco4`. -/
-- tier: T2
theorem prolateSpheroidIco4_structure (a : ℝ) (L : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) :
    let P := prolateSpheroidIco4 a L ha hL
    (0 : Euc 4) ∈ interior P.carrier ∧
    P.vertices = Set.range (prolatePos a L (icoRotSliceUnit L)) ∧
    Fintype.card P.Vertex = 12 * L + 2 ∧
    2 * a ≤ vertexBoundaryDiam P (by decide) := by
  dsimp only [prolateSpheroidIco4]
  obtain ⟨h0, _, hverts, hcard, hdiam⟩ :=
    mkProlatePolytope_structure a L ha hL (icoRotSliceUnit L)
      (icoRotSliceUnit_props L hL).1 (icoRotSliceUnit_props L hL).2.1
      ⟨icoInballRadius 0, (geodesicIcosahedron_pos_graph_nonvacuity 0).1,
        (icoRotSliceUnit_props L hL).2.2.1⟩
  rw [(icosahedronMesh_counts_and_antipodal 0).1] at hcard
  exact ⟨h0, hverts, hcard, hdiam⟩

/-- **First Concrete 4D Non-Vacuous $K = 0$ Rough-Curvature Witnesses in Lean 4**:
certified benchmarks on `prolateSpheroidIco4` (`E_4(10, 29)` Weak `†` and `E_4(24, 71)`
Weak+Strong `†`, resolving `ALERT-6` with `boundaryVoronoiRadius ≤ 19 / 20 = 0.95`,
`AlexandrovSpectralPolytopes-V7-2026.tex` Table 3 & `benchmarks_v7.json`). -/
-- tier: T2
theorem prolateSpheroidIco4_calibrated_benchmarks :
    let P₁ := prolateSpheroidIco4 10 29 (by norm_num) (by decide)
    let P₂ := prolateSpheroidIco4 24 71 (by norm_num) (by decide)
    (Fintype.card P₁.Vertex = 350 ∧
      20 ≤ vertexBoundaryDiam P₁ (by decide) ∧
      boundaryVoronoiRadius P₁ (by decide) ≤ 19 / 20 ∧
      roughScaleRatioWeak P₁ (by decide) < uniformTwoPointThreshold) ∧
    (Fintype.card P₂.Vertex = 854 ∧
      48 ≤ vertexBoundaryDiam P₂ (by decide) ∧
      boundaryVoronoiRadius P₂ (by decide) ≤ 19 / 20 ∧
      roughScaleRatioWeak P₂ (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong P₂ (by decide) < 1 / 2) := by
  dsimp only
  have : Nonempty (icosahedronMesh 0).Vert :=
    Fintype.card_pos_iff.mp (by rw [(icosahedronMesh_counts_and_antipodal 0).1]; decide)
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR₁ : boundaryVoronoiRadius (prolateSpheroidIco4 10 29 (by norm_num) (by decide))
      (by decide) ≤ 19 / 20 :=
    prolate_boundaryVoronoiRadius_le (by decide : 1 ≤ 3) (q := 5) (by decide)
      (by norm_num) rfl (by norm_num) (by decide) (icoRotSliceUnit 29)
      (icoRotSliceUnit_props 29 (by decide)).1 (icoRotSliceUnit_props 29 (by decide)).2.1
      ⟨icoInballRadius 0, (geodesicIcosahedron_pos_graph_nonvacuity 0).1,
        (icoRotSliceUnit_props 29 (by decide)).2.2.1⟩
      (c₀ := 79 / 100) (R_cov := 19 / 20) (by norm_num) (by norm_num) (by norm_num)
      (icoRotSliceUnit_props 29 (by decide)).2.2.2 (by norm_num) (by norm_num)
  have hR₂ : boundaryVoronoiRadius (prolateSpheroidIco4 24 71 (by norm_num) (by decide))
      (by decide) ≤ 19 / 20 :=
    prolate_boundaryVoronoiRadius_le (by decide : 1 ≤ 3) (q := 12) (by decide)
      (by norm_num) rfl (by norm_num) (by decide) (icoRotSliceUnit 71)
      (icoRotSliceUnit_props 71 (by decide)).1 (icoRotSliceUnit_props 71 (by decide)).2.1
      ⟨icoInballRadius 0, (geodesicIcosahedron_pos_graph_nonvacuity 0).1,
        (icoRotSliceUnit_props 71 (by decide)).2.2.1⟩
      (c₀ := 79 / 100) (R_cov := 19 / 20) (by norm_num) (by norm_num) (by norm_num)
      (icoRotSliceUnit_props 71 (by decide)).2.2.2 (by norm_num) (by norm_num)
  obtain ⟨_, _, hc₁, hd₁⟩ := prolateSpheroidIco4_structure 10 29 (by norm_num) (by decide)
  obtain ⟨_, _, hc₂, hd₂⟩ := prolateSpheroidIco4_structure 24 71 (by norm_num) (by decide)
  have hd₁_20 : (20 : ℝ) ≤ vertexBoundaryDiam
      (prolateSpheroidIco4 10 29 (by norm_num) (by decide)) (by decide) := by linarith
  have hd₂_48 : (48 : ℝ) ≤ vertexBoundaryDiam
      (prolateSpheroidIco4 24 71 (by norm_num) (by decide)) (by decide) := by linarith
  have halg₁ := (v7_prolate_thresholds_alg
    (boundaryVoronoiRadius_nonneg _ (by decide)) (by linarith) hsq2_gt).2.2.1 hR₁ hd₁_20
  have halg₂ := (v7_prolate_thresholds_alg
    (boundaryVoronoiRadius_nonneg _ (by decide)) (by linarith) hsq2_gt).2.2.2 hR₂ hd₂_48
  have hstrong₂ : roughScaleRatioStrong
      (prolateSpheroidIco4 24 71 (by norm_num) (by decide)) (by decide) < 1 / 2 := by
    unfold roughScaleRatioStrong
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num)
      (boundaryVoronoiRadius_nonneg _ (by decide))) (by linarith)) ?_
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact halg₂.2
  exact ⟨⟨hc₁.trans v7_prolate4_counts.1, hd₁_20, hR₁, halg₁⟩,
    ⟨hc₂.trans v7_prolate4_counts.2, hd₂_48, hR₂, halg₂.1, hstrong₂⟩⟩

end ProlateSpheroidBenchmarks

end RoughRicciPolytopes

end
