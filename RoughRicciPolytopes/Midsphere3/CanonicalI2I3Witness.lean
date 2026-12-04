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

public import RoughRicciPolytopes.Midsphere3.KrawczykIntervalCert
public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles
public import RoughRicciPolytopes.Midsphere3.MidsphereConsequences
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Krawczyk-Certified Canonical Realizations $P_{\mathrm{can}}(I_2)$ and $P_{\mathrm{can}}(I_3)$

This file formalizes Proposition `prop:canonical-I2-I3-interval`, Table 2
(`tab:canonical-ico-summary`), Remark `rem:icosahedron-conformal-cone`, and the concrete
Corollary 17 (`cor_pos_roughBS_consequences`) instantiations for the $162$-vertex canonical
polyhedron $P_{\mathrm{can}}(I_2)$ and the $642$-vertex canonical polyhedron
$P_{\mathrm{can}}(I_3)$:

1. **Exact $I_h$ Symmetry Group (`Fin 120`) in $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$**:
   explicit orthogonal generators `SX, C3, R2` acting as `LinearIsometryEquiv ℝ (Euc 3) (Euc 3)`,
   word decomposition of length $\le 7$, exact antipodal word `[1, 0, 1, 0, 1, 0] ↦ -I`, and
   exact matrix-representation soundness checked in Lean's kernel.
2. **Generic $I_h$-Equivariant Canonical Midsphere & Delaunay Builder**:
   lifts a Krawczyk-certified root `xStar` of the reduced quartic edge-tangency system together
   with kernel-checked combinatorial and $32$-bit dyadic geometric certificates to:
   - `ClosedTriData3` and `ConvexPolytope 3` (`N_V`, `|E|`, `n_F`, `IsSimplicialPolytope`),
   - `CanonicalMidsphere3` (`c = 0`, `r_mid = 1`, `HasEdgeSegmentTangency`, antipodal centroid
     balance $\sum_e p_e = 0$),
   - strict facet acuteness and Bobenko–Springborn `IntrinsicDelaunay3`,
   - spherical Voronoi covering radius bounds (`maxVoronoiRadius C / C.r_mid < π / 8` for `I_2`,
     `< π / 32 < π / 8` for `I_3`), and
   - exact orbit reductions for $R_{\mathrm{can}}, t_{\min}, t_{\max}, \tau$, and maximum facet
     angle ($\cos \theta$ and degrees via alternating cosine Taylor bounds).
3. **Concrete Certified Inhabitants & Headline Theorems**:
   - `canonicalIcosahedronI2`, `canonicalIcosahedronI2_midsphere`,
     `canonicalIcosahedronI2_hasEdgeSegmentTangency`, `canonicalIcosahedronI2_delaunay3`;
   - `canonicalIcosahedronI3`, `canonicalIcosahedronI3_midsphere`,
     `canonicalIcosahedronI3_hasEdgeSegmentTangency`, `canonicalIcosahedronI3_delaunay3`;
   - `prop_canonical_I2_I3_interval`, `rem_icosahedron_conformal_cone`,
     `canonicalIcosahedronI2_pos_roughBS_consequences`, and
     `canonicalIcosahedronI3_pos_roughBS_consequences`.
-/

open scoped BigOperators RealInnerProductSpace Sym2
open Set Metric Filter Topology AffineSubspace

namespace RoughRicciPolytopes

/-! ### 1. Tracked Arithmetic Helpers (`tier: T0`) -/

-- tier: T0
theorem ico_I2_euler : (162 : ℤ) - 480 + 320 = 2 := by
  norm_num

-- tier: T0
theorem ico_I3_euler : (642 : ℤ) - 1920 + 1280 = 2 := by
  norm_num

-- tier: T0
theorem rem18_two_fifth_pow_bounds :
    (1148 / 1000 : ℝ) ^ 5 < 2 ∧ 2 < (1150 / 1000 : ℝ) ^ 5 := by
  norm_num

/-! ### 2. Balanced Kernel Lookup Tree, `Mat3Q5`, & Alternating Cosine Taylor Bounds -/

/-- Balanced binary lookup tree giving $O(\log n)$ C++-primitive `Nat` comparison indexing inside
Lean's kernel without `native_decide`. -/
inductive LookupTree (α : Type) where
  | lf (v : α)
  | nd (mid : Nat) (l r : LookupTree α)

/-- $O(\log n)$ index lookup into `LookupTree`. -/
def LookupTree.get {α : Type} : LookupTree α → Nat → α
  | .lf v, _ => v
  | .nd m l r, i => if i < m then l.get i else r.get i

/-- Packed $3 \times 3$ matrix over `Q5` (tuple layout avoids `Fin` allocation in kernel). -/
abbrev Mat3Q5 := (Q5 × Q5 × Q5) × (Q5 × Q5 × Q5) × (Q5 × Q5 × Q5)

/-- Explicit `Fin 3 → Q5` vector constructor. -/
def vec3Q5 (a b c : Q5) : Fin 3 → Q5
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Explicit `Fin 3 → ℤ` vector constructor. -/
def vec3Z (a b c : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Entry `(i, j)` of `M : Mat3Q5`. -/
def mat3Q5Entry (M : Mat3Q5) (i j : Fin 3) : Q5 :=
  let row := match i.1 with | 0 => M.1 | 1 => M.2.1 | _ => M.2.2
  match j.1 with | 0 => row.1 | 1 => row.2.1 | _ => row.2.2

/-- Exact `Q5` identity matrix `I_3`. -/
def mat3Q5Id : Mat3Q5 :=
  (((4, 0), (0, 0), (0, 0)), ((0, 0), (4, 0), (0, 0)), ((0, 0), (0, 0), (4, 0)))

/-- Exact `Q5` generator matrices `SX`, `C3`, `R2` for the icosahedral group $I_h$. -/
def ihGenMat (k : Fin 3) : Mat3Q5 :=
  match k.1 with
  | 0 => (((-4, 0), (0, 0), (0, 0)), ((0, 0), (4, 0), (0, 0)), ((0, 0), (0, 0), (4, 0)))
  | 1 => (((0, 0), (4, 0), (0, 0)), ((0, 0), (0, 0), (4, 0)), ((4, 0), (0, 0), (0, 0)))
  | _ => (((-2, 0), (-1, 1), (1, 1)), ((-1, 1), (-1, -1), (2, 0)), ((1, 1), (2, 0), (-1, 1)))

/-- Unscaled dot product of two `Q5` triples in $\frac{1}{16}\mathbb{Z}[\sqrt{5}]$. -/
def q5Dot3Raw (u0 u1 u2 v0 v1 v2 : Q5) : ℤ × ℤ :=
  (u0.1 * v0.1 + 5 * u0.2 * v0.2 + u1.1 * v1.1 + 5 * u1.2 * v1.2 +
      u2.1 * v2.1 + 5 * u2.2 * v2.2,
    u0.1 * v0.2 + u0.2 * v0.1 + u1.1 * v1.2 + u1.2 * v1.1 +
      u2.1 * v2.2 + u2.2 * v2.1)

/-- Check that `q5Dot3Raw` is divisible by `4` in both $\mathbb{Z}[\sqrt{5}]$ components. -/
def q5Div4Ok (ab : ℤ × ℤ) : Bool :=
  ab.1 % 4 == 0 && ab.2 % 4 == 0

/-- Exact division by `4` in $\mathbb{Z}[\sqrt{5}]$. -/
def q5Div4 (ab : ℤ × ℤ) : Q5 :=
  (ab.1 / 4, ab.2 / 4)

/-- Matrix-vector product `M * v` in `Q5^3` (assuming divisibility by `4`). -/
def mat3Q5MulVec (M : Mat3Q5) (v : Fin 3 → Q5) : Fin 3 → Q5 :=
  vec3Q5
    (q5Div4 (q5Dot3Raw M.1.1 M.1.2.1 M.1.2.2 (v 0) (v 1) (v 2)))
    (q5Div4 (q5Dot3Raw M.2.1.1 M.2.1.2.1 M.2.1.2.2 (v 0) (v 1) (v 2)))
    (q5Div4 (q5Dot3Raw M.2.2.1 M.2.2.2.1 M.2.2.2.2 (v 0) (v 1) (v 2)))

/-- Divisibility check for `mat3Q5MulVec M v`. -/
def mat3Q5MulVecOk (M : Mat3Q5) (v : Fin 3 → Q5) : Bool :=
  q5Div4Ok (q5Dot3Raw M.1.1 M.1.2.1 M.1.2.2 (v 0) (v 1) (v 2)) &&
  q5Div4Ok (q5Dot3Raw M.2.1.1 M.2.1.2.1 M.2.1.2.2 (v 0) (v 1) (v 2)) &&
  q5Div4Ok (q5Dot3Raw M.2.2.1 M.2.2.2.1 M.2.2.2.2 (v 0) (v 1) (v 2))

/-- Matrix product `A * B` in `Mat3Q5` (assuming divisibility by `4`). -/
def mat3Q5Mul (A B : Mat3Q5) : Mat3Q5 :=
  let c0 := (B.1.1, B.2.1.1, B.2.2.1)
  let c1 := (B.1.2.1, B.2.1.2.1, B.2.2.2.1)
  let c2 := (B.1.2.2, B.2.1.2.2, B.2.2.2.2)
  let row (r : Q5 × Q5 × Q5) : Q5 × Q5 × Q5 :=
    (q5Div4 (q5Dot3Raw r.1 r.2.1 r.2.2 c0.1 c0.2.1 c0.2.2),
     q5Div4 (q5Dot3Raw r.1 r.2.1 r.2.2 c1.1 c1.2.1 c1.2.2),
     q5Div4 (q5Dot3Raw r.1 r.2.1 r.2.2 c2.1 c2.2.1 c2.2.2))
  (row A.1, row A.2.1, row A.2.2)

/-- Divisibility check for `mat3Q5Mul A B`. -/
def mat3Q5MulOk (A B : Mat3Q5) : Bool :=
  let c0 := (B.1.1, B.2.1.1, B.2.2.1)
  let c1 := (B.1.2.1, B.2.1.2.1, B.2.2.2.1)
  let c2 := (B.1.2.2, B.2.1.2.2, B.2.2.2.2)
  let rowOk (r : Q5 × Q5 × Q5) : Bool :=
    q5Div4Ok (q5Dot3Raw r.1 r.2.1 r.2.2 c0.1 c0.2.1 c0.2.2) &&
    q5Div4Ok (q5Dot3Raw r.1 r.2.1 r.2.2 c1.1 c1.2.1 c1.2.2) &&
    q5Div4Ok (q5Dot3Raw r.1 r.2.1 r.2.2 c2.1 c2.2.1 c2.2.2)
  rowOk A.1 && rowOk A.2.1 && rowOk A.2.2

/-- Product of `ihGenMat` along a left-word `w : List (Fin 3)`. -/
def ihWordMat : List (Fin 3) → Mat3Q5
  | [] => mat3Q5Id
  | k :: rest => mat3Q5Mul (ihGenMat k) (ihWordMat rest)

/-- Divisibility soundness check along a left-word `w : List (Fin 3)`. -/
def ihWordMatOk : List (Fin 3) → Bool
  | [] => true
  | k :: rest => ihWordMatOk rest && mat3Q5MulOk (ihGenMat k) (ihWordMat rest)

/-- Explicit `Fin 3 → ℝ` vector constructor matching both numerals and `⟨k, _⟩`. -/
def vec3R (a b c : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Real `Euc 3` vector from `Fin 3 → ℝ`. -/
noncomputable def toEuc3 (v : Fin 3 → ℝ) : Euc 3 :=
  WithLp.toLp 2 v

/-- Real `Fin 3 → ℝ` coordinates from `Euc 3`. -/
def ofEuc3 (v : Euc 3) : Fin 3 → ℝ :=
  fun c ↦ v.ofLp c

/-- Real action of `M : Mat3Q5` on `Euc 3`. -/
noncomputable def mat3Q5Real (M : Mat3Q5) (v : Euc 3) : Euc 3 :=
  toEuc3 (vec3R
    (q5Real M.1.1 * v.ofLp 0 + q5Real M.1.2.1 * v.ofLp 1 + q5Real M.1.2.2 * v.ofLp 2)
    (q5Real M.2.1.1 * v.ofLp 0 + q5Real M.2.1.2.1 * v.ofLp 1 + q5Real M.2.1.2.2 * v.ofLp 2)
    (q5Real M.2.2.1 * v.ofLp 0 + q5Real M.2.2.2.1 * v.ofLp 1 + q5Real M.2.2.2.2 * v.ofLp 2))

/-- Real action of `Mᵀ` on `Euc 3`. -/
noncomputable def mat3Q5TransReal (M : Mat3Q5) (v : Euc 3) : Euc 3 :=
  toEuc3 (vec3R
    (q5Real M.1.1 * v.ofLp 0 + q5Real M.2.1.1 * v.ofLp 1 + q5Real M.2.2.1 * v.ofLp 2)
    (q5Real M.1.2.1 * v.ofLp 0 + q5Real M.2.1.2.1 * v.ofLp 1 + q5Real M.2.2.2.1 * v.ofLp 2)
    (q5Real M.1.2.2 * v.ofLp 0 + q5Real M.2.1.2.2 * v.ofLp 1 + q5Real M.2.2.2.2 * v.ofLp 2))

-- tier: T1
theorem toEuc3_ofLp (v : Fin 3 → ℝ) (c : Fin 3) : (toEuc3 v).ofLp c = v c :=
  rfl

-- tier: T1
theorem inner_toEuc3 (u v : Fin 3 → ℝ) :
    ⟪toEuc3 u, toEuc3 v⟫ = dot3R u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    toEuc3_ofLp, dot3R]
  ring

-- tier: T1
theorem norm_sq_toEuc3 (u : Fin 3 → ℝ) :
    ‖toEuc3 u‖ ^ 2 = dot3R u u := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuc3]

-- tier: T1
theorem inner_eq_dot3R (u v : Euc 3) :
    ⟪u, v⟫ = dot3R (ofEuc3 u) (ofEuc3 v) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    ofEuc3, dot3R]
  ring

-- tier: T1
theorem norm_sq_eq_dot3R (u : Euc 3) :
    ‖u‖ ^ 2 = dot3R (ofEuc3 u) (ofEuc3 u) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot3R]

-- tier: T1
theorem inner_mat3Q5Real_eq_trans (M : Mat3Q5) (u v : Euc 3) :
    ⟪u, mat3Q5Real M v⟫ = ⟪mat3Q5TransReal M u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    mat3Q5Real, mat3Q5TransReal, toEuc3_ofLp, vec3R]
  ring

-- tier: T1
theorem q5Real_dot3Raw (u0 u1 u2 v0 v1 v2 : Q5)
    (hok : q5Div4Ok (q5Dot3Raw u0 u1 u2 v0 v1 v2) = true) :
    q5Real (q5Div4 (q5Dot3Raw u0 u1 u2 v0 v1 v2)) =
      q5Real u0 * q5Real v0 + q5Real u1 * q5Real v1 + q5Real u2 * q5Real v2 := by
  simp only [q5Div4Ok, Bool.and_eq_true, beq_iff_eq] at hok
  set ab := q5Dot3Raw u0 u1 u2 v0 v1 v2
  have h1 : (ab.1 / 4 : ℤ) * 4 = ab.1 := by omega
  have h2 : (ab.2 / 4 : ℤ) * 4 = ab.2 := by omega
  have h1R : ((ab.1 / 4 : ℤ) : ℝ) * 4 = (ab.1 : ℝ) := by exact_mod_cast h1
  have h2R : ((ab.2 / 4 : ℤ) : ℝ) * 4 = (ab.2 : ℝ) := by exact_mod_cast h2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [q5Real, q5Div4]
  have hlhs : (((ab.1 / 4 : ℤ) : ℝ) + ((ab.2 / 4 : ℤ) : ℝ) * Real.sqrt 5) / 4 =
      ((ab.1 : ℝ) + (ab.2 : ℝ) * Real.sqrt 5) / 16 := by
    rw [← h1R, ← h2R]; ring
  rw [hlhs]
  dsimp only [ab, q5Dot3Raw]
  push_cast
  ring_nf
  rw [hsq5]
  ring

-- tier: T1
theorem mat3Q5Real_mul (A B : Mat3Q5) (hok : mat3Q5MulOk A B = true) (v : Euc 3) :
    mat3Q5Real (mat3Q5Mul A B) v = mat3Q5Real A (mat3Q5Real B v) := by
  simp only [mat3Q5MulOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h00, h01⟩, h02⟩, ⟨⟨h10, h11⟩, h12⟩⟩, ⟨⟨h20, h21⟩, h22⟩⟩ := hok
  ext c
  fin_cases c
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5Mul]
    rw [q5Real_dot3Raw _ _ _ _ _ _ h00, q5Real_dot3Raw _ _ _ _ _ _ h01,
      q5Real_dot3Raw _ _ _ _ _ _ h02]
    ring
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5Mul]
    rw [q5Real_dot3Raw _ _ _ _ _ _ h10, q5Real_dot3Raw _ _ _ _ _ _ h11,
      q5Real_dot3Raw _ _ _ _ _ _ h12]
    ring
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5Mul]
    rw [q5Real_dot3Raw _ _ _ _ _ _ h20, q5Real_dot3Raw _ _ _ _ _ _ h21,
      q5Real_dot3Raw _ _ _ _ _ _ h22]
    ring

-- tier: T1
theorem mat3Q5Real_mulVec (M : Mat3Q5) (u : Fin 3 → Q5) (hok : mat3Q5MulVecOk M u = true) :
    mat3Q5Real M (toEuc3 fun c ↦ q5Real (u c)) =
      toEuc3 fun c ↦ q5Real (mat3Q5MulVec M u c) := by
  simp only [mat3Q5MulVecOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h0, h1⟩, h2⟩ := hok
  ext c
  fin_cases c
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5MulVec, vec3Q5]
    exact (q5Real_dot3Raw _ _ _ _ _ _ h0).symm
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5MulVec, vec3Q5]
    exact (q5Real_dot3Raw _ _ _ _ _ _ h1).symm
  · simp only [mat3Q5Real, toEuc3_ofLp, vec3R, mat3Q5MulVec, vec3Q5]
    exact (q5Real_dot3Raw _ _ _ _ _ _ h2).symm

-- tier: T1
theorem mat3Q5Real_id (v : Euc 3) : mat3Q5Real mat3Q5Id v = v := by
  ext c
  fin_cases c <;> (simp only [mat3Q5Real, mat3Q5Id, toEuc3_ofLp, vec3R, q5Real]; push_cast; ring)

/-- Exact real orthogonal linear maps for the three $I_h$ generators `SX`, `C3`, `R2`. -/
noncomputable def ihGenLinear (k : Fin 3) : Euc 3 →ₗ[ℝ] Euc 3 where
  toFun v := mat3Q5Real (ihGenMat k) v
  map_add' x y := by
    ext c; fin_cases c <;> (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.add_apply]; ring)
  map_smul' a x := by
    ext c; fin_cases c <;>
      (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring)

-- tier: T1
theorem ihGenLinear_norm (k : Fin 3) (v : Euc 3) : ‖ihGenLinear k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_dot3R, norm_sq_eq_dot3R]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases k
  · simp only [ihGenLinear, LinearMap.coe_mk, AddHom.coe_mk, dot3R, ofEuc3, mat3Q5Real,
      toEuc3_ofLp, vec3R, ihGenMat, q5Real]
    push_cast; ring
  · simp only [ihGenLinear, LinearMap.coe_mk, AddHom.coe_mk, dot3R, ofEuc3, mat3Q5Real,
      toEuc3_ofLp, vec3R, ihGenMat, q5Real]
    push_cast; ring
  · simp only [ihGenLinear, LinearMap.coe_mk, AddHom.coe_mk, dot3R, ofEuc3, mat3Q5Real,
      toEuc3_ofLp, vec3R, ihGenMat, q5Real]
    push_cast; ring_nf; rw [hsq5]; ring

/-- Exact `Q5` inverse generator matrices (`SX⁻¹ = SX`, `C3⁻¹ = C3²`, `R2⁻¹ = R2`). -/
def ihGenInvMat : Fin 3 → Mat3Q5
  | ⟨0, _⟩ => ihGenMat 0
  | ⟨1, _⟩ => mat3Q5Mul (ihGenMat 1) (ihGenMat 1)
  | ⟨2, _⟩ => ihGenMat 2

/-- Inverse linear maps of the three $I_h$ generators. -/
noncomputable def ihGenInvLinear (k : Fin 3) : Euc 3 →ₗ[ℝ] Euc 3 where
  toFun v := mat3Q5Real (ihGenInvMat k) v
  map_add' x y := by
    ext c; fin_cases c <;> (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.add_apply]; ring)
  map_smul' a x := by
    ext c; fin_cases c <;>
      (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring)

-- tier: T1
theorem ihGenMat_inv_check : ∀ k : Fin 3,
    mat3Q5MulOk (ihGenMat k) (ihGenInvMat k) = true ∧
    mat3Q5Mul (ihGenMat k) (ihGenInvMat k) = mat3Q5Id ∧
    mat3Q5MulOk (ihGenInvMat k) (ihGenMat k) = true ∧
    mat3Q5Mul (ihGenInvMat k) (ihGenMat k) = mat3Q5Id := by
  intro k; fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact linear isometry equivalences `ihGenReal : Fin 3 → Euc 3 ≃ₗᵢ[ℝ] Euc 3` for `SX, C3, R2`. -/
noncomputable def ihGenReal (k : Fin 3) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (ihGenLinear k) (ihGenInvLinear k)
    (by
      ext v c
      have h := ihGenMat_inv_check k
      change (mat3Q5Real (ihGenMat k) (mat3Q5Real (ihGenInvMat k) v)).ofLp c = v.ofLp c
      rw [← mat3Q5Real_mul _ _ h.1, h.2.1, mat3Q5Real_id])
    (by
      ext v c
      have h := ihGenMat_inv_check k
      change (mat3Q5Real (ihGenInvMat k) (mat3Q5Real (ihGenMat k) v)).ofLp c = v.ofLp c
      rw [← mat3Q5Real_mul _ _ h.2.2.1, h.2.2.2, mat3Q5Real_id])
  norm_map' := ihGenLinear_norm k

-- tier: T1
theorem ihGenReal_apply (k : Fin 3) (v : Euc 3) :
    ihGenReal k v = mat3Q5Real (ihGenMat k) v :=
  rfl

/-- Left-word composition of $I_h$ orthogonal isometries. -/
noncomputable def ihActWord : List (Fin 3) → Euc 3 ≃ₗᵢ[ℝ] Euc 3
  | [] => LinearIsometryEquiv.refl ℝ (Euc 3)
  | k :: rest => (ihActWord rest).trans (ihGenReal k)

-- tier: T1
theorem ihActWord_cons (k : Fin 3) (rest : List (Fin 3)) (v : Euc 3) :
    ihActWord (k :: rest) v = ihGenReal k (ihActWord rest v) :=
  rfl

-- tier: T1
theorem ihActWord_eq_mat3Q5Real (w : List (Fin 3)) (hok : ihWordMatOk w = true) (v : Euc 3) :
    ihActWord w v = mat3Q5Real (ihWordMat w) v := by
  induction w with
  | nil => exact (mat3Q5Real_id v).symm
  | cons k rest ih =>
    simp only [ihWordMatOk, Bool.and_eq_true] at hok
    rw [ihActWord_cons, ih hok.1, ihGenReal_apply]
    exact (mat3Q5Real_mul (ihGenMat k) (ihWordMat rest) hok.2 v).symm

/-- Exact $6$-letter antipodal word `(C3 ∘ SX)^3 = -I` in $I_h$. -/
def ihWordNeg : List (Fin 3) := [1, 0, 1, 0, 1, 0]

/-- Exact `Q5` matrix `-I_3`. -/
def mat3Q5NegId : Mat3Q5 :=
  (((-4, 0), (0, 0), (0, 0)), ((0, 0), (-4, 0), (0, 0)), ((0, 0), (0, 0), (-4, 0)))

-- tier: T1
theorem ihActWord_neg (v : Euc 3) : ihActWord ihWordNeg v = -v := by
  have hok : ihWordMatOk ihWordNeg = true := by decide
  have hmat : ihWordMat ihWordNeg = mat3Q5NegId := by decide
  rw [ihActWord_eq_mat3Q5Real ihWordNeg hok v, hmat]
  ext c
  fin_cases c <;>
    (simp only [mat3Q5Real, mat3Q5NegId, toEuc3_ofLp, vec3R, q5Real, PiLp.neg_apply];
      push_cast; ring)

/-- Norm squared of `eucCross3` satisfies Lagrange's identity `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
-- tier: T1
theorem norm_sq_eucCross3 (u v : Euc 3) :
    ‖eucCross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_eq_dot3R, norm_sq_eq_dot3R, norm_sq_eq_dot3R, inner_eq_dot3R]
  simp only [dot3R, ofEuc3, eucCross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

-- tier: T1
/-- Any linear isometry `g : Euc 3 ≃ₗᵢ[ℝ] Euc 3` preserves `eucCross3 u v ≠ 0`. -/
theorem eucCross3_ne_zero_of_isometry (g : Euc 3 ≃ₗᵢ[ℝ] Euc 3) {u v : Euc 3}
    (hne : eucCross3 u v ≠ 0) : eucCross3 (g u) (g v) ≠ 0 := by
  intro h0
  have hsq : ‖eucCross3 (g u) (g v)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_eucCross3, g.norm_map, g.norm_map, g.inner_map_map, ← norm_sq_eucCross3] at hsq
  exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Scalar triple product identities
`⟪(u1 - u0) × (u2 - u0), u_k⟫ = ⟪(u1 - u0) × (u2 - u0), u0⟫`. -/
-- tier: T1
theorem inner_eucCross3_sub_vertices (u0 u1 u2 : Euc 3) :
    ⟪eucCross3 (u1 - u0) (u2 - u0), u1⟫ = ⟪eucCross3 (u1 - u0) (u2 - u0), u0⟫ ∧
    ⟪eucCross3 (u1 - u0) (u2 - u0), u2⟫ = ⟪eucCross3 (u1 - u0) (u2 - u0), u0⟫ := by
  constructor <;>
    (simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      eucCross3, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
      ring)

-- tier: T1
/-- Alternating cosine Taylor partial sum `∑_{k=0}^{m} (-1)^k x^{2k} / (2k)!`. -/
noncomputable def cosTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Alternating sine Taylor partial sum `∑_{k=0}^{m} (-1)^k x^{2k+1} / (2k+1)!`. -/
noncomputable def sinTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

-- tier: T1
/-- Derivatives of `cosTaylor` and `sinTaylor` step down by one degree. -/
theorem hasDerivAt_cosTaylor_sinTaylor (m : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor m) (cosTaylor m x) x ∧
    HasDerivAt (cosTaylor (m + 1)) (-sinTaylor m x) x := by
  have hsin : HasDerivAt (sinTaylor m) (cosTaylor m x) x := by
    unfold sinTaylor cosTaylor
    have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1))
      (A := fun k y ↦ (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (A' := fun k ↦ (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      (x := x) fun k _ ↦ by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x := by
          simpa using hasDerivAt_pow (2 * k + 1) x
        have h1 := (hp.const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial (2 * k + 1) : ℝ)
        convert h1 using 1
        have hfac : (Nat.factorial (2 * k + 1) : ℝ) =
            ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hnz1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnz2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp [hnz1, hnz2]
    simpa using hsum
  have hcos : HasDerivAt (cosTaylor (m + 1)) (-sinTaylor m x) x := by
    have hsplit : cosTaylor (m + 1) = fun y ↦ 1 +
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * y ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ) := by
      funext y
      unfold cosTaylor
      rw [Finset.sum_range_succ']
      simp [Nat.mul_add, add_comm]
    rw [hsplit]
    have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1))
      (A := fun k y ↦ (-1 : ℝ) ^ (k + 1) * y ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ))
      (A' := fun k ↦ -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)))
      (x := x) fun k _ ↦ by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ (2 * k + 2))
            ((2 * k + 2 : ℕ) * x ^ (2 * k + 1)) x := by
          simpa using hasDerivAt_pow (2 * k + 2) x
        have h1 := (hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (Nat.factorial (2 * k + 2) : ℝ)
        convert h1 using 1
        have hfac : (Nat.factorial (2 * k + 2) : ℝ) =
            ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hnz1 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnz2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
        rw [hfac, pow_succ]; field_simp [hnz1, hnz2]; ring
    have h0 := (hasDerivAt_const x (1 : ℝ)).add hsum
    convert h0 using 1
    simp [sinTaylor, Finset.sum_neg_distrib]
  exact ⟨hsin, hcos⟩

-- tier: T1
/-- Universal alternating Taylor envelope for `Real.cos` and `Real.sin` on `[0, ∞)`:
for every `n : ℕ` and `0 ≤ x`,
`cosTaylor (2 * n + 1) x ≤ Real.cos x ≤ cosTaylor (2 * n) x` and
`sinTaylor (2 * n + 1) x ≤ Real.sin x ≤ sinTaylor (2 * n) x`. -/
theorem cos_sin_taylor_bounds (n : ℕ) :
    ∀ {x : ℝ}, 0 ≤ x →
      (cosTaylor (2 * n + 1) x ≤ Real.cos x ∧ Real.cos x ≤ cosTaylor (2 * n) x) ∧
      (sinTaylor (2 * n + 1) x ≤ Real.sin x ∧ Real.sin x ≤ sinTaylor (2 * n) x) := by
  have hmono_nonneg : ∀ {f f' : ℝ → ℝ}, (∀ y, HasDerivAt f (f' y) y) →
      (∀ y, 0 ≤ y → 0 ≤ f' y) → f 0 = 0 → ∀ {x : ℝ}, 0 ≤ x → 0 ≤ f x := by
    intro f f' hfd hnn hf0 x hx
    have hmon : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hfd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hfd y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by rw [(hfd y).deriv]; exact hnn y (interior_subset hy))
    simpa [hf0] using hmon (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  have hcos0 : ∀ m : ℕ, cosTaylor m 0 = 1 := fun m ↦ by
    unfold cosTaylor; rw [Finset.sum_range_succ']; simp
  have hsin0 : ∀ m : ℕ, sinTaylor m 0 = 0 := fun m ↦ by
    unfold sinTaylor; exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hstep_sin_le : ∀ {m : ℕ}, (∀ y, 0 ≤ y → Real.cos y ≤ cosTaylor m y) →
      ∀ y, 0 ≤ y → Real.sin y ≤ sinTaylor m y := fun {m} h y hy ↦ by
    have hnn := hmono_nonneg (f := fun z ↦ sinTaylor m z - Real.sin z)
      (f' := fun z ↦ cosTaylor m z - Real.cos z)
      (fun z ↦ (hasDerivAt_cosTaylor_sinTaylor m z).1.sub (Real.hasDerivAt_sin z))
      (fun z hz ↦ sub_nonneg.mpr (h z hz)) (by simp [hsin0]) hy
    linarith
  have hstep_le_sin : ∀ {m : ℕ}, (∀ y, 0 ≤ y → cosTaylor m y ≤ Real.cos y) →
      ∀ y, 0 ≤ y → sinTaylor m y ≤ Real.sin y := fun {m} h y hy ↦ by
    have hnn := hmono_nonneg (f := fun z ↦ Real.sin z - sinTaylor m z)
      (f' := fun z ↦ Real.cos z - cosTaylor m z)
      (fun z ↦ (Real.hasDerivAt_sin z).sub (hasDerivAt_cosTaylor_sinTaylor m z).1)
      (fun z hz ↦ sub_nonneg.mpr (h z hz)) (by simp [hsin0]) hy
    linarith
  have hstep_le_cos : ∀ {m : ℕ}, (∀ y, 0 ≤ y → Real.sin y ≤ sinTaylor m y) →
      ∀ y, 0 ≤ y → cosTaylor (m + 1) y ≤ Real.cos y := fun {m} h y hy ↦ by
    have hnn := hmono_nonneg (f := fun z ↦ Real.cos z - cosTaylor (m + 1) z)
      (f' := fun z ↦ -Real.sin z - (-sinTaylor m z))
      (fun z ↦ (Real.hasDerivAt_cos z).sub (hasDerivAt_cosTaylor_sinTaylor m z).2)
      (fun z hz ↦ by linarith [h z hz]) (by simp [hcos0]) hy
    linarith
  have hstep_cos_le : ∀ {m : ℕ}, (∀ y, 0 ≤ y → sinTaylor m y ≤ Real.sin y) →
      ∀ y, 0 ≤ y → Real.cos y ≤ cosTaylor (m + 1) y := fun {m} h y hy ↦ by
    have hnn := hmono_nonneg (f := fun z ↦ cosTaylor (m + 1) z - Real.cos z)
      (f' := fun z ↦ -sinTaylor m z - (-Real.sin z))
      (fun z ↦ (hasDerivAt_cosTaylor_sinTaylor m z).2.sub (Real.hasDerivAt_cos z))
      (fun z hz ↦ by linarith [h z hz]) (by simp [hcos0]) hy
    linarith
  induction n with
  | zero =>
    have hc0 : ∀ y, 0 ≤ y → Real.cos y ≤ cosTaylor 0 y := fun y _ ↦ by
      simpa [cosTaylor] using Real.cos_le_one y
    have hs0 := hstep_sin_le hc0
    have hc1 := hstep_le_cos hs0
    have hs1 := hstep_le_sin hc1
    intro x hx
    exact ⟨⟨hc1 x hx, hc0 x hx⟩, ⟨hs1 x hx, hs0 x hx⟩⟩
  | succ k ih =>
    have hc_even := hstep_cos_le (fun y hy ↦ (ih hy).2.1)
    have hs_even := hstep_sin_le hc_even
    have hc_odd := hstep_le_cos hs_even
    have hs_odd := hstep_le_sin hc_odd
    intro x hx
    exact ⟨⟨hc_odd x hx, hc_even x hx⟩, ⟨hs_odd x hx, hs_even x hx⟩⟩

-- tier: T1
/-- Explicit `cos (π / 8) < 95 / 100` and `cos (π / 32) < 9955 / 10000` from `cos_sin_taylor_bounds`
and `Real.pi_gt_d20` / `Real.pi_lt_d20`. -/
theorem cos_pi_div_8_and_32_lt :
    Real.cos (Real.pi / 8) < 95 / 100 ∧
    Real.cos (Real.pi / 32) < 9955 / 10000 := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  constructor
  · have h2 := (cos_sin_taylor_bounds 1 (by positivity : (0 : ℝ) ≤ Real.pi / 8)).1.2
    have hpoly : cosTaylor 2 (Real.pi / 8) =
        1 - (Real.pi / 8) ^ 2 / 2 + (Real.pi / 8) ^ 4 / 24 := by
      simp [cosTaylor, Finset.sum_range_succ, Nat.factorial]; ring
    rw [hpoly] at h2
    have hsq_lo : (3.1415926535 / 8 : ℝ) ^ 2 < (Real.pi / 8) ^ 2 := by nlinarith
    have h4_hi : (Real.pi / 8) ^ 4 < (3.1415926536 / 8 : ℝ) ^ 4 := by
      have hsq_hi : (Real.pi / 8) ^ 2 < (3.1415926536 / 8 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  · have h2 := (cos_sin_taylor_bounds 1 (by positivity : (0 : ℝ) ≤ Real.pi / 32)).1.2
    have hpoly : cosTaylor 2 (Real.pi / 32) =
        1 - (Real.pi / 32) ^ 2 / 2 + (Real.pi / 32) ^ 4 / 24 := by
      simp [cosTaylor, Finset.sum_range_succ, Nat.factorial]; ring
    rw [hpoly] at h2
    have hsq_lo : (3.1415926535 / 32 : ℝ) ^ 2 < (Real.pi / 32) ^ 2 := by nlinarith
    have h4_hi : (Real.pi / 32) ^ 4 < (3.1415926536 / 32 : ℝ) ^ 4 := by
      have hsq_hi : (Real.pi / 32) ^ 2 < (3.1415926536 / 32 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith

/-! ### 3. Generic $I_h$-Equivariant Canonical Polytope, Midsphere, & Delaunay Engine -/

/-- Exact $S_3$ permutation on `Fin 3` indexed by `0..5`. -/
def permFin3 (code : Nat) (r : Fin 3) : Fin 3 :=
  match code, r.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, _ => 1
  | 3, 0 => 0 | 3, 1 => 2 | 3, _ => 1
  | 4, 0 => 2 | 4, 1 => 1 | 4, _ => 0
  | _, 0 => 1 | _, 1 => 0 | _, _ => 2

-- tier: T1
theorem permFin3_bijective (code : Nat) : Function.Bijective (permFin3 (code % 6)) := by
  have h6 : code % 6 < 6 := Nat.mod_lt _ (by decide)
  set c := code % 6
  have : ∀ k : Fin 6, Function.Bijective (permFin3 k.1) := by
    intro k
    refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
    · revert a b h; fin_cases k <;> decide
    · revert y; fin_cases k <;> decide
  exact this ⟨c, h6⟩

/-- Strictly sort three natural numbers `(a, b, c)` into ascending order. -/
def sort3Nat (a b c : Nat) : Nat × Nat × Nat :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

/-- Strict lexicographic comparison on `Nat × Nat × Nat`. -/
def lt3Nat (p q : Nat × Nat × Nat) : Bool :=
  (p.1 < q.1) || (p.1 == q.1 && (p.2.1 < q.2.1 || (p.2.1 == q.2.1 && p.2.2 < q.2.2)))

-- tier: T1
theorem lt3Nat_trans {a b c : Nat × Nat × Nat} (h1 : lt3Nat a b = true)
    (h2 : lt3Nat b c = true) : lt3Nat a c = true := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp only [lt3Nat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

-- tier: T1
theorem lt3Nat_irrefl (a : Nat × Nat × Nat) : lt3Nat a a = false := by
  rcases a with ⟨a1, a2, a3⟩
  simp [lt3Nat]

-- tier: T1
theorem sort3Nat_eq_of_same_set {a0 a1 a2 b0 b1 b2 : Nat}
    (ha01 : a0 ≠ a1) (ha12 : a1 ≠ a2) (ha20 : a2 ≠ a0)
    (hb01 : b0 ≠ b1) (hb12 : b1 ≠ b2) (hb20 : b2 ≠ b0)
    (h0 : a0 = b0 ∨ a0 = b1 ∨ a0 = b2)
    (h1 : a1 = b0 ∨ a1 = b1 ∨ a1 = b2)
    (h2 : a2 = b0 ∨ a2 = b1 ∨ a2 = b2) :
    sort3Nat a0 a1 a2 = sort3Nat b0 b1 b2 := by
  have hswap01 : ∀ x y z : Nat, sort3Nat y x z = sort3Nat x y z := fun x y z ↦ by
    unfold sort3Nat
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [min_def, max_def]; split_ifs <;> omega)
  have hswap12 : ∀ x y z : Nat, sort3Nat x z y = sort3Nat x y z := fun x y z ↦ by
    unfold sort3Nat
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [min_def, max_def]; split_ifs <;> omega)
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl
  all_goals
    first
      | contradiction
      | rfl
      | exact hswap01 _ _ _
      | exact hswap12 _ _ _
      | exact (hswap01 _ _ _).trans (hswap12 _ _ _)
      | exact (hswap12 _ _ _).trans (hswap01 _ _ _)
      | exact ((hswap01 _ _ _).trans (hswap12 _ _ _)).trans (hswap01 _ _ _)

-- tier: T1
/-- $O(n)$ strict monotonicity on `Fin n` implies injectivity. -/
theorem injective_of_strict_chain {n : ℕ} (f : Fin n → Nat × Nat × Nat)
    (hchain : ∀ i : Fin (n - 1),
      lt3Nat (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) = true) :
    Function.Injective f := by
  have hlt : ∀ (a b : ℕ) (hab : a < b) (hb : b < n),
      lt3Nat (f ⟨a, lt_trans hab hb⟩) (f ⟨b, hb⟩) = true := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases hak : a = k
      · subst hak
        exact hchain ⟨a, by omega⟩
      · have hprev := ih (by omega) (by omega)
        have hstep := hchain ⟨k, by omega⟩
        exact lt3Nat_trans hprev hstep
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
  · have := hlt x.1 y.1 h1 y.2
    rw [Fin.eta, Fin.eta, hxy, lt3Nat_irrefl] at this
    exact Bool.false_ne_true this
  · have := hlt y.1 x.1 h2 x.2
    rw [Fin.eta, Fin.eta, hxy, lt3Nat_irrefl] at this
    exact Bool.false_ne_true this

-- tier: T1
/-- Universal unit-sphere interior tangency lemma from the quartic equation `F_e(va, vb) = 0` and
strict interior condition `⟪va, vb⟫ < min(‖va‖², ‖vb‖²)`. -/
theorem edgeFoot_unitSphere_of_quartic {va vb : Euc 3}
    (hF : ‖va‖ ^ 2 * ‖vb‖ ^ 2 - ⟪va, vb⟫ ^ 2 - ‖vb - va‖ ^ 2 = 0)
    (hA : ⟪va, vb⟫ < ‖va‖ ^ 2) (hB : ⟪va, vb⟫ < ‖vb‖ ^ 2) :
    1 < ‖va‖ ∧ 1 < ‖vb‖ ∧ va ≠ vb ∧
    edgeFoot va vb ∈ Metric.sphere (0 : Euc 3) 1 ∧
    edgeFoot va vb ∈ openSegment ℝ va vb ∧
    edgeFoot va vb ∈ affineSpan ℝ ({va, vb} : Set (Euc 3)) ∧
    ⟪edgeFoot va vb - 0, vb - va⟫ = 0 := by
  set A := ‖va‖ ^ 2
  set B := ‖vb‖ ^ 2
  set C := ⟪va, vb⟫
  set D := ‖vb - va‖ ^ 2
  have hD_eq : D = A + B - 2 * C := by
    dsimp [D, A, B, C]; rw [norm_sub_sq_real, real_inner_comm]; ring
  have hD_pos : 0 < D := by linarith
  have hAB : A * B - C ^ 2 = D := by linarith
  have hA_gt1 : 1 < A := by
    have hid := krawczyk_edge_norm_gt_one_alg A B C
    have hAC : 0 < (A - C) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hB_gt1 : 1 < B := by
    have hid := krawczyk_edge_norm_gt_one_alg B A C
    have hBC : 0 < (B - C) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hna_gt1 : 1 < ‖va‖ :=
    (sq_lt_sq₀ zero_le_one (norm_nonneg va)).mp (by dsimp [A] at hA_gt1; nlinarith)
  have hnb_gt1 : 1 < ‖vb‖ :=
    (sq_lt_sq₀ zero_le_one (norm_nonneg vb)).mp (by dsimp [B] at hB_gt1; nlinarith)
  have hne : va ≠ vb := fun h ↦ by
    dsimp only [D] at hD_pos
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero] at hD_pos
    exact lt_irrefl 0 hD_pos
  have hin_diff : ⟪va, vb - va⟫ = C - A := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  set t : ℝ := (A - C) / D
  have ht_pos : 0 < t := div_pos (by linarith) hD_pos
  have h1mt_pos : 0 < 1 - t := by
    have : 1 - t = (B - C) / D := by
      dsimp [t]; field_simp [hD_pos.ne']; linarith
    rw [this]; exact div_pos (by linarith) hD_pos
  have hfoot_eq : edgeFoot va vb = (1 - t) • va + t • vb := by
    simp only [edgeFoot, hne, ↓reduceIte]
    have hcoeff : ⟪va, vb - va⟫ / ‖vb - va‖ ^ 2 = -t := by
      dsimp [t, D]; rw [hin_diff]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, smul_sub, sub_smul, one_smul]
    abel
  have hopen : edgeFoot va vb ∈ openSegment ℝ va vb := by
    rw [hfoot_eq]
    exact ⟨1 - t, t, h1mt_pos, ht_pos, by ring, rfl⟩
  have hnorm_sq : ‖edgeFoot va vb‖ ^ 2 = 1 := by
    rw [hfoot_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos h1mt_pos, abs_of_pos ht_pos, real_inner_smul_left, inner_smul_right]
    have hnum := krawczyk_edge_foot_num_alg A B C
    have h1mt : 1 - t = (B - C) / D := by dsimp [t]; field_simp [hD_pos.ne']; linarith
    rw [h1mt]
    dsimp [t, A, B, C]
    field_simp [hD_pos.ne']
    have hnum_sq : (B - C) ^ 2 * A + 2 * (B - C) * (A - C) * C + (A - C) ^ 2 * B =
        D * (A * B - C ^ 2) := by
      rw [hD_eq]; ring
    nlinarith [hnum, hnum_sq, hAB]
  have hnorm1 : ‖edgeFoot va vb‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)
  obtain ⟨haff, horth⟩ := (edgeFoot_props va vb).2.2 hne
  refine ⟨hna_gt1, hnb_gt1, hne, ?_, hopen, haff, by simpa [sub_zero] using horth⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact hnorm1

-- tier: T1
/-- Origin interior criterion from `6` axis vertices `(±c, 0, 0), (0, ±c, 0), (0, 0, ±c)` (`c > 0`)
lying in `Set.range pos`. -/
theorem zero_mem_interior_convexHull_of_axes {Vert : Type} (pos : Vert → Euc 3) {c : ℝ}
    (hc : 0 < c)
    (hxp : ∃ v, pos v = toEuc3 (vec3R c 0 0)) (hxm : ∃ v, pos v = toEuc3 (vec3R (-c) 0 0))
    (hyp : ∃ v, pos v = toEuc3 (vec3R 0 c 0)) (hym : ∃ v, pos v = toEuc3 (vec3R 0 (-c) 0))
    (hzp : ∃ v, pos v = toEuc3 (vec3R 0 0 c)) (hzm : ∃ v, pos v = toEuc3 (vec3R 0 0 (-c))) :
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range pos)) := by
  let U : Set (Euc 3) :=
    {x | |x.ofLp 0| < c / 3 ∧ |x.ofLp 1| < c / 3 ∧ |x.ofLp 2| < c / 3}
  have hcoord : ∀ k : Fin 3, Continuous fun x : Euc 3 ↦ |x.ofLp k| :=
    fun k ↦ continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k)
  have hU_open : IsOpen U :=
    (isOpen_lt (hcoord 0) continuous_const).inter
      ((isOpen_lt (hcoord 1) continuous_const).inter (isOpen_lt (hcoord 2) continuous_const))
  have h0_mem : (0 : Euc 3) ∈ U := by
    dsimp [U]; simp only [abs_zero]; refine ⟨by linarith, by linarith, by linarith⟩
  have hU_sub : U ⊆ convexHull ℝ (Set.range pos) := by
    intro x ⟨hx0, hx1, hx2⟩
    obtain ⟨v0, hv0⟩ := hxp; obtain ⟨v1, hv1⟩ := hxm
    obtain ⟨v2, hv2⟩ := hyp; obtain ⟨v3, hv3⟩ := hym
    obtain ⟨v4, hv4⟩ := hzp; obtain ⟨v5, hv5⟩ := hzm
    let p : Fin 6 → Euc 3 := ![pos v0, pos v1, pos v2, pos v3, pos v4, pos v5]
    have hp_mem : ∀ i : Fin 6, p i ∈ convexHull ℝ (Set.range pos) := fun i ↦ by
      fin_cases i <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩
    let a0 := max (x.ofLp 0 / c) 0; let b0 := max (-x.ofLp 0 / c) 0
    let a1 := max (x.ofLp 1 / c) 0; let b1 := max (-x.ofLp 1 / c) 0
    let a2 := max (x.ofLp 2 / c) 0; let b2 := max (-x.ofLp 2 / c) 0
    have hsplit : ∀ t : ℝ, max (t / c) 0 - max (-t / c) 0 = t / c ∧
        max (t / c) 0 + max (-t / c) 0 = |t| / c := fun t ↦ by
      rcases le_total 0 t with ht | ht
      · have h1 : 0 ≤ t / c := div_nonneg ht hc.le
        have h2 : -t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hc.le
        rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg ht]; constructor <;> ring
      · have h1 : t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hc.le
        have h2 : 0 ≤ -t / c := div_nonneg (neg_nonneg.mpr ht) hc.le
        rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos ht]; constructor <;> ring
    have hsum_ab : a0 + b0 + (a1 + b1) + (a2 + b2) < 1 := by
      rw [(hsplit (x.ofLp 0)).2, (hsplit (x.ofLp 1)).2, (hsplit (x.ofLp 2)).2]
      have h0 : |x.ofLp 0| / c < 1 / 3 := (div_lt_iff₀ hc).mpr (by linarith)
      have h1 : |x.ofLp 1| / c < 1 / 3 := (div_lt_iff₀ hc).mpr (by linarith)
      have h2 : |x.ofLp 2| / c < 1 / 3 := (div_lt_iff₀ hc).mpr (by linarith)
      linarith
    let rem := 1 - (a0 + b0 + a1 + b1 + a2 + b2)
    have hrem_nn : 0 ≤ rem / 2 := by dsimp [rem]; linarith
    let w : Fin 6 → ℝ := ![a0 + rem / 2, b0 + rem / 2, a1, b1, a2, b2]
    have hw_nn : ∀ i : Fin 6, 0 ≤ w i := fun i ↦ by
      fin_cases i
      · exact add_nonneg (le_max_right _ _) hrem_nn
      · exact add_nonneg (le_max_right _ _) hrem_nn
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact le_max_right _ _
    have hw_sum : ∑ i : Fin 6, w i = 1 := by
      simp only [Fin.sum_univ_six, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        rem]
      ring
    have hx_eq : ∑ i : Fin 6, w i • p i = x := by
      ext k
      fin_cases k
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p,
          hv0, hv1, hv2, hv3, hv4, hv5, toEuc3_ofLp, vec3R, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have h := (hsplit (x.ofLp 0)).1
        have hmul : (a0 - b0) * c = x.ofLp 0 := by rw [h]; exact div_mul_cancel₀ _ hc.ne'
        change _ = x.ofLp 0; linarith
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p,
          hv0, hv1, hv2, hv3, hv4, hv5, toEuc3_ofLp, vec3R, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have h := (hsplit (x.ofLp 1)).1
        have hmul : (a1 - b1) * c = x.ofLp 1 := by rw [h]; exact div_mul_cancel₀ _ hc.ne'
        change _ = x.ofLp 1; linarith
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p,
          hv0, hv1, hv2, hv3, hv4, hv5, toEuc3_ofLp, vec3R, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have h := (hsplit (x.ofLp 2)).1
        have hmul : (a2 - b2) * c = x.ofLp 2 := by rw [h]; exact div_mul_cancel₀ _ hc.ne'
        change _ = x.ofLp 2; linarith
    rw [← hx_eq]
    exact (convex_convexHull ℝ (Set.range pos)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      (fun i _ ↦ hp_mem i)
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0_mem⟩

-- tier: T1
/-- Universal double-counting edge cardinality `2 * |E| = 3 * |F|` for any `SupportTriData3`. -/
theorem SupportTriData3.two_mul_edgeFinset_card {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri) :
    2 * D.toPolytope.oneSkeleton.edgeFinset.card = 3 * Fintype.card Tri := by
  classical
  set P := D.toPolytope
  obtain ⟨_, _, hcard_F, _, eV, eF, _, heF_verts, hadj_iff⟩ := D.facets_and_skeleton
  let inc : P.Facet → Sym2 P.Vertex → Prop := fun F e ↦ ∀ v ∈ e, v ∈ F.vertices
  have hsum_e : ∑ e ∈ P.oneSkeleton.edgeFinset,
      (P.facets.filter (fun F ↦ inc F e)).card = 2 * P.oneSkeleton.edgeFinset.card := by
    have heach2 : ∀ e ∈ P.oneSkeleton.edgeFinset,
        (P.facets.filter (fun F ↦ inc F e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : P.oneSkeleton.Adj a b := P.oneSkeleton.mem_edgeFinset.mp he
        have heq_f : P.facets.filter (fun F ↦ inc F s(a, b)) =
            P.facets.filter (fun F ↦ a ∈ F.vertices ∧ b ∈ F.vertices) := by
          ext F; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hF, h⟩ ↦ ⟨hF, h a (Sym2.mem_iff.mpr (Or.inl rfl)),
            h b (Sym2.mem_iff.mpr (Or.inr rfl))⟩,
            fun ⟨hF, ha, hb⟩ ↦ ⟨hF, fun v hv ↦
              (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩⟩
        rw [heq_f]
        exact dim3_edge_incident_facets_card P hadj
    rw [Finset.sum_congr rfl heach2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_F : ∑ F ∈ P.facets,
      (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card = 3 * Fintype.card Tri := by
    have heach3 : ∀ F : P.Facet,
        (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card = 3 := fun F ↦ by
      obtain ⟨t, rfl⟩ := eF.surjective F
      set v0 := eV (D.tri t 0); set v1 := eV (D.tri t 1); set v2 := eV (D.tri t 2)
      have h01 : v0 ≠ v1 := eV.injective.ne ((D.tri_inj t).ne (by decide))
      have h12 : v1 ≠ v2 := eV.injective.ne ((D.tri_inj t).ne (by decide))
      have h20 : v2 ≠ v0 := eV.injective.ne ((D.tri_inj t).ne (by decide))
      have hfv : (eF t).vertices = {v0, v1, v2} := by
        rw [heF_verts t]; ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v0, v1, v2]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have hf_eq : P.oneSkeleton.edgeFinset.filter (fun e ↦ inc (eF t) e) =
          {s(v0, v1), s(v1, v2), s(v2, v0)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hab, hinc⟩
            have ha := hinc a (Sym2.mem_iff.mpr (Or.inl rfl))
            have hb := hinc b (Sym2.mem_iff.mpr (Or.inr rfl))
            rw [hfv] at ha hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            have hne : a ≠ b := (P.oneSkeleton.mem_edgeSet.mp hab).ne
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact Or.inl Sym2.eq_swap
            · exact (hne rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact (hne rfl).elim
          · rintro (h | h | h) <;>
            · rw [h]
              refine ⟨(hadj_iff _ _).mpr ?_, fun v hv ↦ ?_⟩
              · first
                | exact ⟨t, 0, 1, by decide, rfl, rfl⟩
                | exact ⟨t, 1, 2, by decide, rfl, rfl⟩
                | exact ⟨t, 2, 0, by decide, rfl, rfl⟩
              · rw [hfv]; simp only [Sym2.mem_iff] at hv
                rcases hv with rfl | rfl <;> simp
      rw [hf_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h01.symm, h12, h20]
      · simp [h01, h01.symm, h12, h20.symm]
    have hcard_p : P.facets.card = Fintype.card Tri := by
      have : P.facets = Finset.univ := rfl
      rw [this, Finset.card_univ, hcard_F]
    rw [Finset.sum_congr rfl (fun F _ ↦ heach3 F), Finset.sum_const, smul_eq_mul, hcard_p,
      mul_comm]
  have hdouble : ∑ F ∈ P.facets, (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card =
      ∑ e ∈ P.oneSkeleton.edgeFinset, (P.facets.filter (fun F ↦ inc F e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  linarith

-- tier: T2
/-- Universal Bobenko–Springborn `IntrinsicDelaunay3` builder from any strictly acute
`SupportTriData3` with a fixed-point-free edge-matching involution `twin`. -/
noncomputable def SupportTriData3.toIntrinsicDelaunay3 {Vert Tri : Type}
    [Fintype Vert] [DecidableEq Vert] [Fintype Tri] [DecidableEq Tri]
    (D : SupportTriData3 Vert Tri)
    (twin : Tri × Fin 3 → Tri × Fin 3)
    (htwin_inv : Function.Involutive twin)
    (htwin_ne : ∀ s, twin s ≠ s)
    (htwin_src : ∀ s, D.tri (twin s).1 (nextFin3 (twin s).2) = D.tri s.1 (prevFin3 s.2))
    (htwin_dst : ∀ s, D.tri (twin s).1 (prevFin3 (twin s).2) = D.tri s.1 (nextFin3 s.2))
    (hAcute : ∀ (F : D.toPolytope.Facet) {u v w : D.toPolytope.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1))) :
    IntrinsicDelaunay3 D.toPolytope := by
  let P := D.toPolytope
  let PT := canonicalPullingTriangulation P (by decide : 3 ≤ 3)
  let T := PT.toIntrinsicDeltaComplex
  let hFS := D.facets_and_skeleton
  have hSimp : IsSimplicialPolytope P := hFS.2.2.2.1
  let eV : Vert ≃ P.Vertex := Classical.choose hFS.2.2.2.2
  let eF : Tri ≃ P.Facet := Classical.choose (Classical.choose_spec hFS.2.2.2.2)
  have heF := (Classical.choose_spec (Classical.choose_spec hFS.2.2.2.2)).2.1
  have hcellFacet_bij : Function.Bijective PT.cellFacet := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun F ↦ ?_⟩
    · have hcard := PT.simplicial_card_cell_per_facet hSimp (PT.cellFacet c₂)
      exact Finset.card_le_one_iff.mp hcard.le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
    · have hcard := PT.simplicial_card_cell_per_facet hSimp F
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard.symm ▸ one_pos)
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  let eCell : T.Cell ≃ Tri := (Equiv.ofBijective PT.cellFacet hcellFacet_bij).trans eF.symm
  have heCell_facet : ∀ c : T.Cell, eF (eCell c) = PT.cellFacet c :=
    fun c ↦ eF.apply_symm_apply (PT.cellFacet c)
  have hex_idx : ∀ (c : T.Cell) (i : Fin 3),
      ∃ r : Fin 3, eV (D.tri (eCell c) r) = T.cellVertex c i := fun c i ↦ by
    have hmem : T.cellVertex c i ∈ (eF (eCell c)).vertices := by
      rw [heCell_facet c]; exact PT.cellVertex_mem_facet c i
    rw [heF (eCell c)] at hmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    exact ⟨r, hr⟩
  let toIdx : T.Cell → Fin 3 → Fin 3 := fun c i ↦ Classical.choose (hex_idx c i)
  have htoIdx_spec : ∀ (c : T.Cell) (i : Fin 3),
      eV (D.tri (eCell c) (toIdx c i)) = T.cellVertex c i :=
    fun c i ↦ Classical.choose_spec (hex_idx c i)
  have htoIdx_inj : ∀ c : T.Cell, Function.Injective (toIdx c) := fun c i j hij ↦ by
    have hval : T.cellVertex c i = T.cellVertex c j := by
      rw [← htoIdx_spec c i, hij, htoIdx_spec c j]
    exact PT.cellVertex_injective c hval
  let eIdx : T.Cell → (Fin 3 ≃ Fin 3) := fun c ↦
    Equiv.ofBijective (toIdx c) ((Finite.injective_iff_bijective).mp (htoIdx_inj c))
  let eSide : T.Cell × Fin 3 ≃ Tri × Fin 3 :=
    { toFun := fun s ↦ (eCell s.1, eIdx s.1 s.2)
      invFun := fun u ↦ (eCell.symm u.1, (eIdx (eCell.symm u.1)).symm u.2)
      left_inv := fun s ↦ by simp
      right_inv := fun u ↦ by simp }
  let twinT : T.Cell × Fin 3 → T.Cell × Fin 3 := fun s ↦ eSide.symm (twin (eSide s))
  have htwinT_inv : Function.Involutive twinT := fun s ↦ by
    dsimp only [twinT]; rw [Equiv.apply_symm_apply, htwin_inv, Equiv.symm_apply_apply]
  have htwinT_ne : ∀ s : T.Cell × Fin 3, twinT s ≠ s := fun s h ↦ by
    have h1 := congrArg eSide h; dsimp only [twinT] at h1
    rw [Equiv.apply_symm_apply] at h1; exact htwin_ne (eSide s) h1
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
      have h1 : e (triangleSideIdx1 a) ≠ e a :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ x) a)
      have h2 : e (triangleSideIdx2 a) ≠ e a :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx2 x ≠ x) a)
      have h12 : e (triangleSideIdx1 a) ≠ e (triangleSideIdx2 a) :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x) a)
      exact (by decide : ∀ x y z : Fin 3, x ≠ z → y ≠ z → x ≠ y →
        (x = nextFin3 z ∧ y = prevFin3 z) ∨ (x = prevFin3 z ∧ y = nextFin3 z))
        _ _ _ h1 h2 h12
    have hval : ∀ (c : T.Cell) (i : Fin 3),
        T.cellVertex c i = eV (D.tri (eCell c) (eIdx c i)) := fun c i ↦ (htoIdx_spec c i).symm
    set ms := eSide s
    have htw_c : eCell (twinT s).1 = (twin ms).1 := eCell.apply_symm_apply (twin ms).1
    have htw_i : eIdx (twinT s).1 (twinT s).2 = (twin ms).2 :=
      (eIdx _).apply_symm_apply (twin ms).2
    have hsrc : eV (D.tri (twin ms).1 (nextFin3 (twin ms).2)) =
        eV (D.tri ms.1 (prevFin3 ms.2)) := congrArg eV (htwin_src ms)
    have hdst : eV (D.tri (twin ms).1 (prevFin3 (twin ms).2)) =
        eV (D.tri ms.1 (nextFin3 ms.2)) := congrArg eV (htwin_dst ms)
    rcases hpair_eq (eIdx s.1) s.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hpair_eq (eIdx (twinT s).1) (twinT s).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inr ⟨by rw [hval, hval, h1a, h2b, htw_c, htw_i, hdst]; rfl,
        by rw [hval, hval, h1b, h2a, htw_c, htw_i, hsrc]; rfl⟩
    · exact Or.inl ⟨by rw [hval, hval, h1a, h2a, htw_c, htw_i, hdst]; rfl,
        by rw [hval, hval, h1b, h2b, htw_c, htw_i, hsrc]; rfl⟩
    · exact Or.inl ⟨by rw [hval, hval, h1a, h2a, htw_c, htw_i, hsrc]; rfl,
        by rw [hval, hval, h1b, h2b, htw_c, htw_i, hdst]; rfl⟩
    · exact Or.inr ⟨by rw [hval, hval, h1a, h2b, htw_c, htw_i, hsrc]; rfl,
        by rw [hval, hval, h1b, h2a, htw_c, htw_i, hdst]; rfl⟩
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
      change dist (T.chart c ((T.simplex c).vertex a))
        (T.chart c ((T.simplex c).vertex b)) = _ at hd1
      rw [T.chart_vertex c a, T.chart_vertex c b] at hd1
      exact hd1.symm.trans hd2
    have hne : i₁ ≠ i₂ ∧ i₁ ≠ k_i ∧ i₂ ≠ k_i :=
      (by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x ∧
        triangleSideIdx1 x ≠ x ∧ triangleSideIdx2 x ≠ x) k_i
    have hu_ne : T.cellVertex c i₁ ≠ T.cellVertex c k_i := (PT.cellVertex_injective c).ne hne.2.1
    have hv_ne : T.cellVertex c i₂ ≠ T.cellVertex c k_i := (PT.cellVertex_injective c).ne hne.2.2
    have huv_ne : T.cellVertex c i₁ ≠ T.cellVertex c i₂ := (PT.cellVertex_injective c).ne hne.1
    have hcos_gt := hAcute (PT.cellFacet c) (PT.cellVertex_mem_facet c i₁)
      (PT.cellVertex_mem_facet c i₂) (PT.cellVertex_mem_facet c k_i) hu_ne hv_ne huv_ne
    set u_s := (T.simplex c).vertex i₁ - (T.simplex c).vertex k_i
    set v_s := (T.simplex c).vertex i₂ - (T.simplex c).vertex k_i
    set u_e := (T.cellVertex c i₁).1 - (T.cellVertex c k_i).1
    set v_e := (T.cellVertex c i₂).1 - (T.cellVertex c k_i).1
    have hnu : ‖u_s‖ = ‖u_e‖ := hnorm_eq i₁ k_i
    have hnv : ‖v_s‖ = ‖v_e‖ := hnorm_eq i₂ k_i
    have hnuv : ‖u_s - v_s‖ = ‖u_e - v_e‖ := by
      rw [show u_s - v_s = (T.simplex c).vertex i₁ - (T.simplex c).vertex i₂ by
            dsimp [u_s, v_s]; abel,
        show u_e - v_e = (T.cellVertex c i₁).1 - (T.cellVertex c i₂).1 by dsimp [u_e, v_e]; abel]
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
    have hnp := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos]))
    linarith
  exact
    { toIntrinsicDeltaComplex := T
      twin := twinT
      twin_involutive := htwinT_inv
      twin_ne_self := htwinT_ne
      twin_endpoints := htwinT_end
      delaunay_angle_sum_le_pi := fun s ↦ by
        linarith [hside_acute s, hside_acute (twinT s)] }

-- tier: T1
/-- Universal antipodal centroid balancing on any centrally symmetric `ConvexPolytope 3` using
`edgeFoot`. -/
theorem centroid_balanced_of_antipodal {P : ConvexPolytope 3}
    (hcent : ∀ x : Euc 3, x ∈ P.carrier ↔ -x ∈ P.carrier) :
    let tanPt : Sym2 P.Vertex → Euc 3 :=
      Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
    ∑ e ∈ P.oneSkeleton.edgeFinset, (tanPt e - (0 : Euc 3)) = 0 := by
  dsimp only
  set tanPt : Sym2 P.Vertex → Euc 3 :=
    Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
  let negLie : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  have hneg_car : (negLie.toAffineIsometryEquiv : Euc 3 → Euc 3) '' P.carrier = P.carrier := by
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hcent y).mp hy
    · intro hx; exact ⟨-x, (hcent x).mp hx, neg_neg x⟩
  let g_neg : PolytopeSymmetry P := ⟨negLie.toAffineIsometryEquiv, hneg_car⟩
  let φ : Equiv.Perm P.Vertex := g_neg.toPerm
  have hφ_val : ∀ u : P.Vertex, (φ u).1 = -u.1 := fun _ ↦ rfl
  have hφ_edge_mem : ∀ e ∈ P.oneSkeleton.edgeFinset, e.map φ ∈ P.oneSkeleton.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact (g_neg.toPerm_adj_iff a b).mpr he
  have hφ_inv : ∀ u : P.Vertex, φ (φ u) = u := fun u ↦
    Subtype.ext (by rw [hφ_val, hφ_val, neg_neg])
  have hφ_edge_inv : ∀ e : Sym2 P.Vertex, (e.map φ).map φ = e := fun e ↦ by
    induction e using Sym2.ind with | _ a b => simp [hφ_inv]
  have htan_neg : ∀ e : Sym2 P.Vertex, tanPt (e.map φ) = -tanPt e := fun e ↦ by
    induction e using Sym2.ind with
    | _ a b => change edgeFoot (-a.1) (-b.1) = -edgeFoot a.1 b.1; exact (edgeFoot_props a.1 b.1).2.1
  set S_sum := ∑ e ∈ P.oneSkeleton.edgeFinset, tanPt e
  have hsum_neg : S_sum = -S_sum := by
    have hbij : (∑ e ∈ P.oneSkeleton.edgeFinset, tanPt e) =
        ∑ e ∈ P.oneSkeleton.edgeFinset, tanPt (e.map φ) := by
      refine Finset.sum_bij (fun e _ ↦ e.map φ) hφ_edge_mem
        (fun e₁ _ e₂ _ h ↦ by
          have h1 := congrArg (Sym2.map φ) h; rwa [hφ_edge_inv, hφ_edge_inv] at h1)
        (fun e he ↦ ⟨e.map φ, hφ_edge_mem e he, hφ_edge_inv e⟩)
        (fun e _ ↦ by rw [hφ_edge_inv])
    dsimp [S_sum]; conv_lhs => rw [hbij]
    rw [Finset.sum_congr rfl fun e _ ↦ htan_neg e, Finset.sum_neg_distrib]
  have hS0 : S_sum = 0 := by
    ext k
    have hk := congrArg (fun x : Euc 3 ↦ x.ofLp k) hsum_neg
    simp only [PiLp.neg_apply] at hk
    change S_sum.ofLp k = 0; linarith
  simpa [sub_zero] using hS0

/-! ### 4. Packed `Vec3DI` Dyadic Geometry Checkers & Box Transfer -/

/-- Packed $3$-vector of dyadic intervals (zero `Fin` allocation inside kernel `decide`). -/
abbrev Vec3DI := DI × DI × DI

/-- Membership of `v : Euc 3` in `a : Vec3DI` at precision `p`. -/
def Vec3DI.Mem (p : ℕ) (v : Euc 3) (a : Vec3DI) : Prop :=
  DI.Mem p (v.ofLp 0) a.1 ∧ DI.Mem p (v.ofLp 1) a.2.1 ∧ DI.Mem p (v.ofLp 2) a.2.2

/-- Componentwise inclusion check `a ⊆ b`. -/
def Vec3DI.subset (a b : Vec3DI) : Bool :=
  a.1.subset b.1 && a.2.1.subset b.2.1 && a.2.2.subset b.2.2

/-- Componentwise subtraction `a - b`. -/
def Vec3DI.sub (a b : Vec3DI) : Vec3DI :=
  (DI.sub a.1 b.1, DI.sub a.2.1 b.2.1, DI.sub a.2.2 b.2.2)

/-- Dot product `a · b` at scale `scale = 2^p`. -/
def Vec3DI.dot (scale : ℤ) (a b : Vec3DI) : DI :=
  DI.add (DI.add (DI.mulS scale a.1 b.1) (DI.mulS scale a.2.1 b.2.1))
    (DI.mulS scale a.2.2 b.2.2)

/-- Cross product `a × b` at scale `scale = 2^p`. -/
def Vec3DI.cross (scale : ℤ) (a b : Vec3DI) : Vec3DI :=
  (DI.sub (DI.mulS scale a.2.1 b.2.2) (DI.mulS scale a.2.2 b.2.1),
   DI.sub (DI.mulS scale a.2.2 b.1) (DI.mulS scale a.1 b.2.2),
   DI.sub (DI.mulS scale a.1 b.2.1) (DI.mulS scale a.2.1 b.1))

/-- Convert `Fin 3 → DI` to `Vec3DI`. -/
def Vec3DI.ofFn (f : Fin 3 → DI) : Vec3DI :=
  (f 0, f 1, f 2)

/-- Dyadic matrix-vector product `M * u` for `M : Mat3Q5` and `u : Vec3DI`. -/
def mat3Q5MulVecDI (scale : ℤ) (s5 : DI) (M : Mat3Q5) (u : Vec3DI) : Vec3DI :=
  let row (r : Q5 × Q5 × Q5) : DI :=
    DI.add (DI.add (DI.mulS scale (DI.ofQ5S scale s5 r.1) u.1)
      (DI.mulS scale (DI.ofQ5S scale s5 r.2.1) u.2.1))
      (DI.mulS scale (DI.ofQ5S scale s5 r.2.2) u.2.2)
  (row M.1, row M.2.1, row M.2.2)

-- tier: T1
theorem Vec3DI.mem_of_subset {p : ℕ} {v : Euc 3} {a b : Vec3DI}
    (ha : Vec3DI.Mem p v a) (hs : a.subset b = true) : Vec3DI.Mem p v b := by
  simp only [Vec3DI.subset, Bool.and_eq_true] at hs
  exact ⟨DI.mem_of_subset ha.1 hs.1.1, DI.mem_of_subset ha.2.1 hs.1.2,
    DI.mem_of_subset ha.2.2 hs.2⟩

-- tier: T1
theorem Vec3DI.mem_sub {p : ℕ} {u v : Euc 3} {a b : Vec3DI}
    (hu : Vec3DI.Mem p u a) (hv : Vec3DI.Mem p v b) :
    Vec3DI.Mem p (u - v) (a.sub b) :=
  ⟨DI.mem_sub hu.1 hv.1, DI.mem_sub hu.2.1 hv.2.1, DI.mem_sub hu.2.2 hv.2.2⟩

-- tier: T1
theorem Vec3DI.mem_dot {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {u v : Euc 3} {a b : Vec3DI} (hu : Vec3DI.Mem p u a) (hv : Vec3DI.Mem p v b) :
    DI.Mem p ⟪u, v⟫ (Vec3DI.dot scale a b) := by
  rw [inner_eq_dot3R]
  exact DI.mem_add (DI.mem_add (DI.mem_mulS hscale hu.1 hv.1)
    (DI.mem_mulS hscale hu.2.1 hv.2.1)) (DI.mem_mulS hscale hu.2.2 hv.2.2)

-- tier: T1
theorem Vec3DI.mem_cross {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {u v : Euc 3} {a b : Vec3DI} (hu : Vec3DI.Mem p u a) (hv : Vec3DI.Mem p v b) :
    Vec3DI.Mem p (eucCross3 u v) (Vec3DI.cross scale a b) :=
  ⟨DI.mem_sub (DI.mem_mulS hscale hu.2.1 hv.2.2) (DI.mem_mulS hscale hu.2.2 hv.2.1),
   DI.mem_sub (DI.mem_mulS hscale hu.2.2 hv.1) (DI.mem_mulS hscale hu.1 hv.2.2),
   DI.mem_sub (DI.mem_mulS hscale hu.1 hv.2.1) (DI.mem_mulS hscale hu.2.1 hv.1)⟩

-- tier: T1
theorem Vec3DI.mem_mat3Q5Mul {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5) (M : Mat3Q5)
    {u : Euc 3} {a : Vec3DI} (hu : Vec3DI.Mem p u a) :
    Vec3DI.Mem p (mat3Q5Real M u) (mat3Q5MulVecDI scale s5 M a) :=
  ⟨DI.mem_add (DI.mem_add (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.1.1) hu.1)
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.1.2.1) hu.2.1))
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.1.2.2) hu.2.2),
   DI.mem_add (DI.mem_add (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.1.1) hu.1)
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.1.2.1) hu.2.1))
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.1.2.2) hu.2.2),
   DI.mem_add (DI.mem_add (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.2.1) hu.1)
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.2.2.1) hu.2.1))
      (DI.mem_mulS hscale (DI.mem_ofQ5S hscale hs5 M.2.2.2.2) hu.2.2)⟩

-- tier: T1
theorem Vec3DI.mem_evalVecSpec {d p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {s5 : DI} (hs5 : DI.Mem p (Real.sqrt 5) s5) (vs : VecSpec d)
    {xR : Fin d → ℝ} {xI : Fin d → DI} (hx : ∀ q, DI.Mem p (xR q) (xI q)) :
    Vec3DI.Mem p (toEuc3 (evalVecReal vs xR)) (Vec3DI.ofFn (evalVecDI scale s5 vs xI)) :=
  ⟨mem_evalVecDI hscale hs5 vs hx 0, mem_evalVecDI hscale hs5 vs hx 1,
    mem_evalVecDI hscale hs5 vs hx 2⟩

/-- Box enclosure of `xStar ∈ closedBall xHat (1 / rDen)` truncated to precision `pOut ≤ pRes`
with `2^pOut ≤ rDen`. -/
def boxDI {d : ℕ} (pRes pOut : ℕ) (xHatInt : Fin d → ℤ) (q : Fin d) : DI :=
  DI.widen (DI.reprec pRes pOut (DI.point (xHatInt q))) 1

-- tier: T1
theorem mem_boxDI_of_closedBall {d pRes pOut : ℕ} {rDen : ℤ}
    (hr : (2 : ℤ) ^ pOut ≤ rDen)
    (xHatInt : Fin d → ℤ) {xStar : Fin d → ℝ}
    (hx : xStar ∈ Metric.closedBall (fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) (1 / (rDen : ℝ)))
    (q : Fin d) :
    DI.Mem pOut (xStar q) (boxDI pRes pOut xHatInt q) := by
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ pOut := krawczyk_pow_two_pos pOut
  have hrR : (2 : ℝ) ^ pOut ≤ (rDen : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (rDen : ℝ) := lt_of_lt_of_le hp_pos hrR
  have hdist : |xStar q - (xHatInt q : ℝ) / (2 : ℝ) ^ pRes| ≤ 1 / (rDen : ℝ) :=
    (mem_closedBall_pi_iff (one_div_pos.mpr hr_pos).le).mp hx q
  have hmul : |xStar q - (xHatInt q : ℝ) / (2 : ℝ) ^ pRes| * (2 : ℝ) ^ pOut ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hdist hp_pos.le
    have h2 : 1 / (rDen : ℝ) * (2 : ℝ) ^ pOut ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hr_pos]; exact hrR
    exact h1.trans h2
  have hbase := DI.mem_reprec (pTo := pOut) (DI.mem_point pRes (xHatInt q))
  rcases hbase with ⟨hb1, hb2⟩
  refine ⟨?_, ?_⟩ <;> simp only [boxDI, DI.widen, Int.cast_sub, Int.cast_add, Int.cast_one]
  · have : (xStar q - (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) * (2 : ℝ) ^ pOut ≥ -1 := by
      have := (abs_le.mp (by rwa [← abs_of_pos hp_pos, ← abs_mul] at hmul)).1
      linarith
    linarith
  · have : (xStar q - (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) * (2 : ℝ) ^ pOut ≤ 1 := by
      have := (abs_le.mp (by rwa [← abs_of_pos hp_pos, ← abs_mul] at hmul)).2
      linarith
    linarith

/-- Strict positivity of a real number from a positive lower endpoint of its `DI` enclosure. -/
-- tier: T1
theorem pos_of_DI_lo_pos {p : ℕ} {x : ℝ} {a : DI} (ha : DI.Mem p x a) (hlo : 0 < a.lo) :
    0 < x := by
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := krawczyk_pow_two_pos p
  have hloR : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hlo
  nlinarith [ha.1]

/-- Apply a `Mat3Q5` matrix to every basis column of a `VecSpec d`. -/
def applyMatSpec {d : ℕ} (M : Mat3Q5) (vs : VecSpec d) : VecSpec d :=
  vs.map fun p ↦ (p.1, mat3Q5MulVec M p.2)

/-- Check `mat3Q5MulVecOk` on every basis column of `vs : VecSpec d`. -/
def applyMatSpecOk {d : ℕ} (M : Mat3Q5) (vs : VecSpec d) : Bool :=
  vs.all fun p ↦ mat3Q5MulVecOk M p.2

-- tier: T1
theorem mat3Q5Real_evalVecReal {d : ℕ} (M : Mat3Q5) (vs : VecSpec d)
    (hok : applyMatSpecOk M vs = true) (x : Fin d → ℝ) :
    mat3Q5Real M (toEuc3 (evalVecReal vs x)) = toEuc3 (evalVecReal (applyMatSpec M vs) x) := by
  induction vs with
  | nil =>
    ext c; fin_cases c <;>
      (simp only [applyMatSpec, List.map_nil, evalVecReal, List.sum_nil, mat3Q5Real,
        toEuc3_ofLp, vec3R]; ring)
  | cons p rest ih =>
    simp only [applyMatSpecOk, List.all_cons, Bool.and_eq_true] at hok
    have hcol := mat3Q5Real_mulVec M p.2 hok.1
    have hrest := ih hok.2
    ext c
    have hc_col := congrArg (fun v : Euc 3 ↦ v.ofLp c) hcol
    have hc_rest := congrArg (fun v : Euc 3 ↦ v.ofLp c) hrest
    have hadd : ∀ u v : Euc 3,
        mat3Q5Real M (u + v) = mat3Q5Real M u + mat3Q5Real M v := fun u v ↦ by
      ext k; fin_cases k <;> (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.add_apply]; ring)
    have hsmul : ∀ (a : ℝ) (u : Euc 3), mat3Q5Real M (a • u) = a • mat3Q5Real M u := fun a u ↦ by
      ext k; fin_cases k <;>
        (simp only [mat3Q5Real, toEuc3_ofLp, vec3R, PiLp.smul_apply, smul_eq_mul]; ring)
    have hsplit : toEuc3 (evalVecReal (p :: rest) x) =
        x p.1 • toEuc3 (fun k ↦ q5Real (p.2 k)) + toEuc3 (evalVecReal rest x) := by
      ext k; simp [toEuc3_ofLp, evalVecReal]
    have hsplit2 : toEuc3 (evalVecReal (applyMatSpec M (p :: rest)) x) =
        x p.1 • toEuc3 (fun k ↦ q5Real (mat3Q5MulVec M p.2 k)) +
          toEuc3 (evalVecReal (applyMatSpec M rest) x) := by
      ext k; simp [applyMatSpec, toEuc3_ofLp, evalVecReal]
    rw [hsplit, hadd, hsmul, hcol, hrest, ← hsplit2]

/-- The six unit coordinate-axis vectors `(±1,0,0), (0,±1,0), (0,0,±1)` in `Q5^3`. -/
def axisQ5 : Fin 6 → Fin 3 → Q5
  | ⟨0, _⟩ => vec3Q5 (4, 0) (0, 0) (0, 0)
  | ⟨1, _⟩ => vec3Q5 (-4, 0) (0, 0) (0, 0)
  | ⟨2, _⟩ => vec3Q5 (0, 0) (4, 0) (0, 0)
  | ⟨3, _⟩ => vec3Q5 (0, 0) (-4, 0) (0, 0)
  | ⟨4, _⟩ => vec3Q5 (0, 0) (0, 0) (4, 0)
  | ⟨5, _⟩ => vec3Q5 (0, 0) (0, 0) (-4, 0)

/-- Action of a left-word `w : List (Fin 3)` via `genActV : Fin 3 → Fin nV → Fin nV`. -/
def actWordV {nV : ℕ} (genActV : Fin 3 → Fin nV → Fin nV) : List (Fin 3) → Fin nV → Fin nV
  | [], v => v
  | k :: rest, v => genActV k (actWordV genActV rest v)

/-- Inverse of a generator `k : Fin 3` acting on vertices
(`SX⁻¹ = SX`, `C3⁻¹ = C3²`, `R2⁻¹ = R2`). -/
def genActVInv {nV : ℕ} (genActV : Fin 3 → Fin nV → Fin nV) (k : Fin 3) (v : Fin nV) : Fin nV :=
  match k.1 with
  | 0 => genActV 0 v
  | 1 => genActV 1 (genActV 1 v)
  | _ => genActV 2 v

/-- Inverse action of a left-word `w : List (Fin 3)` on vertices. -/
def actWordVInv {nV : ℕ} (genActV : Fin 3 → Fin nV → Fin nV) : List (Fin 3) → Fin nV → Fin nV
  | [], v => v
  | k :: rest, v => actWordVInv genActV rest (genActVInv genActV k v)

-- tier: T1
theorem actWordV_inv_laws {nV : ℕ} (genActV : Fin 3 → Fin nV → Fin nV)
    (h0 : ∀ v, genActV 0 (genActV 0 v) = v)
    (h1 : ∀ v, genActV 1 (genActV 1 (genActV 1 v)) = v)
    (h2 : ∀ v, genActV 2 (genActV 2 v) = v) (w : List (Fin 3)) (v : Fin nV) :
    actWordV genActV w (actWordVInv genActV w v) = v ∧
    actWordVInv genActV w (actWordV genActV w v) = v := by
  have hgen : ∀ (k : Fin 3) (u : Fin nV),
      genActV k (genActVInv genActV k u) = u ∧ genActVInv genActV k (genActV k u) = u := by
    intro k u; fin_cases k
    · exact ⟨h0 u, h0 u⟩
    · exact ⟨h1 u, h1 u⟩
    · exact ⟨h2 u, h2 u⟩
  induction w generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons k rest ih =>
    constructor
    · simp only [actWordV, actWordVInv, (ih _).1, (hgen k v).1]
    · simp only [actWordV, actWordVInv, (hgen k _).2, (ih v).2]

/-! ### 5. Exact $I_h$ Group, $P_{\mathrm{can}}(I_2)$, and $P_{\mathrm{can}}(I_3)$ Data Tables -/

-- AUTO-GENERATED EXACT DATA TABLES FOR I_h, P_can(I_2), AND P_can(I_3)

def s5Res : DI :=
  ⟨3426764204591434408933963570123078461109591128531694670,
  3426764204591434408933963570123078461109591128531694671⟩
def s5Jac : DI :=
  ⟨760894503979744209794847347199792877672, 760894503979744209794847347199792877673⟩
def s5Hes : DI :=
  ⟨37514995, 37514996⟩
def s5Geo : DI :=
  ⟨9603838834, 9603838835⟩
def s5Tab : DI :=
  ⟨41248173712355948587, 41248173712355948588⟩

def ihWordTree : LookupTree (List (Fin 3)) :=
  .nd 60 (.nd 30 (.nd 15 (.nd 7 (.nd 3 (.nd 1 (.lf []) (.nd 2 (.lf [0]) (.lf [1]))) (.nd 5 (.nd 4
  (.lf [2]) (.lf [1, 0])) (.nd 6 (.lf [2, 0]) (.lf [0, 1])))) (.nd 11 (.nd 9 (.nd 8 (.lf [1, 1])
  (.lf [2, 1])) (.nd 10 (.lf [0, 2]) (.lf [1, 2]))) (.nd 13 (.nd 12 (.lf [0, 1, 0]) (.lf [1, 1,
  0])) (.nd 14 (.lf [2, 1, 0]) (.lf [0, 2, 0]))))) (.nd 22 (.nd 18 (.nd 16 (.lf [1, 2, 0]) (.nd 17
  (.lf [1, 0, 1]) (.lf [2, 0, 1]))) (.nd 20 (.nd 19 (.lf [0, 1, 1]) (.lf [2, 1, 1])) (.nd 21 (.lf
  [0, 2, 1]) (.lf [1, 2, 1])))) (.nd 26 (.nd 24 (.nd 23 (.lf [1, 0, 2]) (.lf [2, 0, 2])) (.nd 25
  (.lf [0, 1, 2]) (.lf [1, 1, 2]))) (.nd 28 (.nd 27 (.lf [2, 1, 2]) (.lf [1, 0, 1, 0])) (.nd 29
  (.lf [2, 0, 1, 0]) (.lf [0, 1, 1, 0])))))) (.nd 45 (.nd 37 (.nd 33 (.nd 31 (.lf [0, 2, 1, 0])
  (.nd 32 (.lf [1, 2, 1, 0]) (.lf [1, 0, 2, 0]))) (.nd 35 (.nd 34 (.lf [2, 0, 2, 0]) (.lf [1, 1,
  2, 0])) (.nd 36 (.lf [2, 1, 2, 0]) (.lf [0, 1, 0, 1])))) (.nd 41 (.nd 39 (.nd 38 (.lf [1, 1, 0,
  1]) (.lf [2, 1, 0, 1])) (.nd 40 (.lf [0, 2, 0, 1]) (.lf [1, 0, 1, 1]))) (.nd 43 (.nd 42 (.lf [2,
  0, 1, 1]) (.lf [1, 2, 1, 1])) (.nd 44 (.lf [1, 0, 2, 1]) (.lf [2, 0, 2, 1]))))) (.nd 52 (.nd 48
  (.nd 46 (.lf [0, 1, 2, 1]) (.nd 47 (.lf [1, 1, 2, 1]) (.lf [2, 1, 2, 1]))) (.nd 50 (.nd 49 (.lf
  [0, 1, 0, 2]) (.lf [2, 1, 0, 2])) (.nd 51 (.lf [0, 2, 0, 2]) (.lf [1, 2, 0, 2])))) (.nd 56 (.nd
  54 (.nd 53 (.lf [0, 1, 1, 2]) (.lf [2, 1, 1, 2])) (.nd 55 (.lf [1, 2, 1, 2]) (.lf [0, 1, 0, 1,
  0]))) (.nd 58 (.nd 57 (.lf [1, 1, 0, 1, 0]) (.lf [2, 1, 0, 1, 0])) (.nd 59 (.lf [0, 2, 0, 1, 0])
  (.lf [1, 0, 1, 1, 0]))))))) (.nd 90 (.nd 75 (.nd 67 (.nd 63 (.nd 61 (.lf [2, 0, 1, 1, 0]) (.nd
  62 (.lf [1, 0, 2, 1, 0]) (.lf [0, 1, 2, 1, 0]))) (.nd 65 (.nd 64 (.lf [1, 1, 2, 1, 0]) (.lf [2,
  1, 2, 1, 0])) (.nd 66 (.lf [0, 1, 0, 2, 0]) (.lf [2, 1, 0, 2, 0])))) (.nd 71 (.nd 69 (.nd 68
  (.lf [0, 2, 0, 2, 0]) (.lf [1, 2, 0, 2, 0])) (.nd 70 (.lf [0, 1, 1, 2, 0]) (.lf [2, 1, 1, 2,
  0]))) (.nd 73 (.nd 72 (.lf [1, 2, 1, 2, 0]) (.lf [1, 0, 1, 0, 1])) (.nd 74 (.lf [2, 0, 1, 0, 1])
  (.lf [1, 2, 1, 0, 1]))))) (.nd 82 (.nd 78 (.nd 76 (.lf [1, 0, 2, 0, 1]) (.nd 77 (.lf [2, 0, 2,
  0, 1]) (.lf [1, 1, 0, 1, 1]))) (.nd 80 (.nd 79 (.lf [2, 1, 0, 1, 1]) (.lf [0, 2, 0, 1, 1])) (.nd
  81 (.lf [0, 1, 2, 1, 1]) (.lf [1, 1, 2, 1, 1])))) (.nd 86 (.nd 84 (.nd 83 (.lf [0, 1, 0, 2, 1])
  (.lf [2, 1, 0, 2, 1])) (.nd 85 (.lf [0, 2, 0, 2, 1]) (.lf [1, 2, 0, 2, 1]))) (.nd 88 (.nd 87
  (.lf [0, 1, 1, 2, 1]) (.lf [2, 1, 1, 2, 1])) (.nd 89 (.lf [1, 2, 1, 2, 1]) (.lf [1, 0, 1, 0,
  2])))))) (.nd 105 (.nd 97 (.nd 93 (.nd 91 (.lf [2, 0, 1, 0, 2]) (.nd 92 (.lf [0, 2, 1, 0, 2])
  (.lf [1, 0, 2, 0, 2]))) (.nd 95 (.nd 94 (.lf [2, 1, 2, 0, 2]) (.lf [1, 0, 1, 1, 2])) (.nd 96
  (.lf [2, 0, 1, 1, 2]) (.lf [0, 1, 2, 1, 2])))) (.nd 101 (.nd 99 (.nd 98 (.lf [2, 1, 2, 1, 2])
  (.lf [1, 0, 1, 0, 1, 0])) (.nd 100 (.lf [2, 0, 1, 0, 1, 0]) (.lf [1, 0, 2, 0, 1, 0]))) (.nd 103
  (.nd 102 (.lf [1, 1, 0, 1, 1, 0]) (.lf [2, 1, 0, 1, 1, 0])) (.nd 104 (.lf [0, 2, 0, 1, 1, 0])
  (.lf [0, 1, 1, 2, 1, 0]))))) (.nd 112 (.nd 108 (.nd 106 (.lf [2, 1, 1, 2, 1, 0]) (.nd 107 (.lf
  [1, 2, 1, 2, 1, 0]) (.lf [2, 0, 1, 0, 2, 0]))) (.nd 110 (.nd 109 (.lf [1, 0, 2, 0, 2, 0]) (.lf
  [1, 0, 1, 1, 2, 0])) (.nd 111 (.lf [0, 1, 2, 1, 2, 0]) (.lf [2, 1, 2, 1, 2, 0])))) (.nd 116 (.nd
  114 (.nd 113 (.lf [1, 1, 0, 1, 0, 1]) (.lf [0, 1, 2, 1, 0, 1])) (.nd 115 (.lf [2, 1, 0, 2, 0,
  1]) (.lf [0, 2, 0, 2, 0, 1]))) (.nd 118 (.nd 117 (.lf [1, 0, 2, 0, 1, 1]) (.lf [1, 0, 1, 1, 2,
  1])) (.nd 119 (.lf [2, 0, 1, 1, 2, 1]) (.lf [1, 1, 0, 1, 0, 1, 0])))))))

def ihGenMulTree : LookupTree Nat :=
  .nd 60 (.nd 30 (.nd 15 (.nd 7 (.nd 3 (.nd 1 (.lf 14643) (.nd 2 (.lf 485) (.lf 87248))) (.nd 5
  (.nd 4 (.lf 130800) (.lf 159853)) (.nd 6 (.lf 203401) (.lf 30737)))) (.nd 11 (.nd 9 (.nd 8 (.lf
  259219) (.lf 290522)) (.nd 10 (.lf 45863) (.lf 348626))) (.nd 13 (.nd 12 (.lf 60868) (.lf
  417744)) (.nd 14 (.lf 435724) (.lf 75873))))) (.nd 22 (.nd 18 (.nd 16 (.lf 277715) (.nd 17 (.lf
  522878) (.lf 562686))) (.nd 20 (.nd 19 (.lf 105641) (.lf 221047)) (.nd 21 (.lf 120404) (.lf
  653567)))) (.nd 26 (.nd 24 (.nd 23 (.lf 693289) (.lf 726129)) (.nd 25 (.lf 149292) (.lf
  749213))) (.nd 28 (.nd 27 (.lf 553690) (.lf 798777)) (.nd 29 (.lf 836891) (.lf 179940)))))) (.nd
  45 (.nd 37 (.nd 33 (.nd 31 (.lf 194562) (.nd 32 (.lf 900424) (.lf 939426))) (.nd 35 (.nd 34 (.lf
  972974) (.lf 994270)) (.nd 36 (.lf 829335) (.lf 239113)))) (.nd 41 (.nd 39 (.nd 38 (.lf 807165)
  (.lf 383296)) (.nd 40 (.lf 253876) (.lf 858918))) (.nd 43 (.nd 42 (.lf 1140018) (.lf 1161750))
  (.nd 44 (.lf 1185803) (.lf 1219820))))) (.nd 52 (.nd 48 (.nd 46 (.lf 306637) (.nd 47 (.lf
  1239447) (.lf 1133781))) (.nd 50 (.nd 49 (.lf 327570) (.lf 1320742)) (.nd 51 (.lf 342312) (.lf
  772893)))) (.nd 56 (.nd 54 (.nd 53 (.lf 371375) (.lf 742705)) (.nd 55 (.lf 1389937) (.lf
  400659))) (.nd 58 (.nd 57 (.lf 534182) (.lf 513147)) (.nd 59 (.lf 415274) (.lf 588222)))))))
  (.nd 90 (.nd 75 (.nd 67 (.nd 63 (.nd 61 (.lf 1486829) (.nd 62 (.lf 1346489) (.lf 449576))) (.nd
  65 (.nd 64 (.lf 1499265) (.lf 1481551)) (.nd 66 (.lf 470867) (.lf 1380512)))) (.nd 71 (.nd 69
  (.nd 68 (.lf 488258) (.lf 1018162)) (.nd 70 (.lf 502771) (.lf 985474))) (.nd 73 (.nd 72 (.lf
  1589511) (.lf 1424690)) (.nd 74 (.lf 1559916) (.lf 1638658))))) (.nd 82 (.nd 78 (.nd 76 (.lf
  1362474) (.nd 77 (.lf 1666959) (.lf 1615040))) (.nd 80 (.nd 79 (.lf 689200) (.lf 604412)) (.nd
  81 (.lf 607637) (.lf 1514390)))) (.nd 86 (.nd 84 (.nd 83 (.lf 630908) (.lf 1308643)) (.nd 85
  (.lf 637661) (.lf 1255776))) (.nd 88 (.nd 87 (.lf 676558) (.lf 1229806)) (.nd 89 (.lf 1612069)
  (.lf 1551301)))))) (.nd 105 (.nd 97 (.nd 93 (.nd 91 (.lf 1201248) (.nd 92 (.lf 712509) (.lf
  1436479))) (.nd 95 (.nd 94 (.lf 891771) (.lf 1088506)) (.nd 96 (.lf 955012) (.lf 788845)))) (.nd
  101 (.nd 99 (.nd 98 (.lf 1539654) (.lf 1051147)) (.nd 100 (.lf 1331815) (.lf 1581597))) (.nd 103
  (.nd 102 (.lf 1717164) (.lf 931139)) (.nd 104 (.lf 878268) (.lf 920996))))) (.nd 112 (.nd 108
  (.nd 106 (.lf 1174263) (.nd 107 (.lf 1410694) (.lf 1289705))) (.nd 110 (.nd 109 (.lf 1064143)
  (.lf 1446448)) (.nd 111 (.lf 1032321) (.lf 1278791)))) (.nd 116 (.nd 114 (.nd 113 (.lf 1113233)
  (.lf 1071352)) (.nd 115 (.lf 1707195) (.lf 1102199))) (.nd 118 (.nd 117 (.lf 1697144) (.lf
  1676380)) (.nd 119 (.lf 1651046) (.lf 1461115)))))))

def ihInvTree : LookupTree Nat :=
  .nd 60 (.nd 30 (.nd 15 (.nd 7 (.nd 3 (.nd 1 (.lf 0) (.nd 2 (.lf 1) (.lf 7))) (.nd 5 (.nd 4 (.lf
  3) (.lf 18)) (.nd 6 (.lf 9) (.lf 12)))) (.nd 11 (.nd 9 (.nd 8 (.lf 2) (.lf 25)) (.nd 10 (.lf 5)
  (.lf 19))) (.nd 13 (.nd 12 (.lf 29) (.lf 6)) (.nd 14 (.lf 52) (.lf 14))))) (.nd 22 (.nd 18 (.nd
  16 (.lf 15) (.nd 17 (.lf 77) (.lf 17))) (.nd 20 (.nd 19 (.lf 4) (.lf 10)) (.nd 21 (.lf 34) (.lf
  81)))) (.nd 26 (.nd 24 (.nd 23 (.lf 41) (.lf 23)) (.nd 25 (.lf 24) (.lf 8))) (.nd 28 (.nd 27
  (.lf 53) (.lf 112)) (.nd 29 (.lf 39) (.lf 11)))))) (.nd 45 (.nd 37 (.nd 33 (.nd 31 (.lf 69) (.nd
  32 (.lf 105) (.lf 79))) (.nd 35 (.nd 34 (.lf 50) (.lf 20)) (.nd 36 (.lf 51) (.lf 101)))) (.nd 41
  (.nd 39 (.nd 38 (.lf 37) (.lf 70)) (.nd 40 (.lf 28) (.lf 40))) (.nd 43 (.nd 42 (.lf 22) (.lf
  42)) (.nd 44 (.lf 43) (.lf 80))))) (.nd 52 (.nd 48 (.nd 46 (.lf 85) (.nd 47 (.lf 46) (.lf 109)))
  (.nd 50 (.nd 49 (.lf 60) (.lf 95)) (.nd 51 (.lf 33) (.lf 35)))) (.nd 56 (.nd 54 (.nd 53 (.lf 13)
  (.lf 26)) (.nd 55 (.lf 110) (.lf 119))) (.nd 58 (.nd 57 (.lf 56) (.lf 68)) (.nd 59 (.lf 58) (.lf
  59))))))) (.nd 90 (.nd 75 (.nd 67 (.nd 63 (.nd 61 (.lf 48) (.nd 62 (.lf 82) (.lf 87))) (.nd 65
  (.nd 64 (.lf 86) (.lf 100)) (.nd 66 (.lf 103) (.lf 66)))) (.nd 71 (.nd 69 (.nd 68 (.lf 67) (.lf
  57)) (.nd 70 (.lf 30) (.lf 38))) (.nd 73 (.nd 72 (.lf 71) (.lf 72)) (.nd 74 (.lf 73) (.lf
  83))))) (.nd 82 (.nd 78 (.nd 76 (.lf 102) (.nd 77 (.lf 90) (.lf 16))) (.nd 80 (.nd 79 (.lf 94)
  (.lf 32)) (.nd 81 (.lf 44) (.lf 21)))) (.nd 86 (.nd 84 (.nd 83 (.lf 61) (.lf 74)) (.nd 85 (.lf
  84) (.lf 45))) (.nd 88 (.nd 87 (.lf 63) (.lf 62)) (.nd 89 (.lf 97) (.lf 113)))))) (.nd 105 (.nd
  97 (.nd 93 (.nd 91 (.lf 76) (.nd 92 (.lf 91) (.lf 92))) (.nd 95 (.nd 94 (.lf 93) (.lf 78)) (.nd
  96 (.lf 49) (.lf 96)))) (.nd 101 (.nd 99 (.nd 98 (.lf 88) (.lf 98)) (.nd 100 (.lf 108) (.lf
  64))) (.nd 103 (.nd 102 (.lf 36) (.lf 75)) (.nd 104 (.lf 65) (.lf 104))))) (.nd 112 (.nd 108
  (.nd 106 (.lf 31) (.nd 107 (.lf 106) (.lf 115))) (.nd 110 (.nd 109 (.lf 99) (.lf 47)) (.nd 111
  (.lf 54) (.lf 111)))) (.nd 116 (.nd 114 (.nd 113 (.lf 27) (.lf 89)) (.nd 115 (.lf 114) (.lf
  107))) (.nd 118 (.nd 117 (.lf 116) (.lf 118)) (.nd 119 (.lf 117) (.lf 55)))))))

def ihMatTree : LookupTree Mat3Q5 :=
  .nd 60 (.nd 30 (.nd 15 (.nd 7 (.nd 3 (.nd 1 (.lf
  (((4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)),((0,0),(0,0),(4,0)))) (.nd 2 (.lf
  (((-4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)),((0,0),(0,0),(4,0)))) (.lf
  (((0,0),(4,0),(0,0)),((0,0),(0,0),(4,0)),((4,0),(0,0),(0,0)))))) (.nd 5 (.nd 4 (.lf
  (((-2,0),(-1,1),(1,1)),((-1,1),(-1,-1),(2,0)),((1,1),(2,0),(-1,1)))) (.lf
  (((0,0),(4,0),(0,0)),((0,0),(0,0),(4,0)),((-4,0),(0,0),(0,0))))) (.nd 6 (.lf
  (((2,0),(-1,1),(1,1)),((1,-1),(-1,-1),(2,0)),((-1,-1),(2,0),(-1,1)))) (.lf
  (((0,0),(-4,0),(0,0)),((0,0),(0,0),(4,0)),((4,0),(0,0),(0,0))))))) (.nd 11 (.nd 9 (.nd 8 (.lf
  (((0,0),(0,0),(4,0)),((4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)))) (.lf
  (((1,1),(-2,0),(-1,1)),((2,0),(-1,1),(-1,-1)),((-1,1),(1,1),(2,0))))) (.nd 10 (.lf
  (((2,0),(1,-1),(-1,-1)),((-1,1),(-1,-1),(2,0)),((1,1),(2,0),(-1,1)))) (.lf
  (((-1,1),(-1,-1),(2,0)),((1,1),(2,0),(-1,1)),((-2,0),(-1,1),(1,1)))))) (.nd 13 (.nd 12 (.lf
  (((0,0),(-4,0),(0,0)),((0,0),(0,0),(4,0)),((-4,0),(0,0),(0,0)))) (.lf
  (((0,0),(0,0),(4,0)),((-4,0),(0,0),(0,0)),((0,0),(4,0),(0,0))))) (.nd 14 (.lf
  (((-1,-1),(-2,0),(-1,1)),((-2,0),(-1,1),(-1,-1)),((1,-1),(1,1),(2,0)))) (.lf
  (((-2,0),(1,-1),(-1,-1)),((1,-1),(-1,-1),(2,0)),((-1,-1),(2,0),(-1,1)))))))) (.nd 22 (.nd 18
  (.nd 16 (.lf (((1,-1),(-1,-1),(2,0)),((-1,-1),(2,0),(-1,1)),((2,0),(-1,1),(1,1)))) (.nd 17 (.lf
  (((0,0),(0,0),(4,0)),((4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)))) (.lf
  (((1,1),(2,0),(-1,1)),((2,0),(1,-1),(-1,-1)),((-1,1),(-1,-1),(2,0)))))) (.nd 20 (.nd 19 (.lf
  (((0,0),(0,0),(-4,0)),((4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)))) (.lf
  (((-1,1),(1,1),(-2,0)),((-1,-1),(2,0),(-1,1)),((2,0),(-1,1),(1,1))))) (.nd 21 (.lf
  (((-1,-1),(2,0),(1,-1)),((2,0),(-1,1),(-1,-1)),((-1,1),(1,1),(2,0)))) (.lf
  (((2,0),(-1,1),(-1,-1)),((-1,1),(1,1),(2,0)),((1,1),(-2,0),(-1,1))))))) (.nd 26 (.nd 24 (.nd 23
  (.lf (((-1,1),(-1,-1),(2,0)),((1,1),(2,0),(-1,1)),((2,0),(1,-1),(-1,-1)))) (.lf
  (((2,0),(-1,1),(1,1)),((-1,1),(1,1),(-2,0)),((1,1),(-2,0),(1,-1))))) (.nd 25 (.lf
  (((1,-1),(1,1),(-2,0)),((1,1),(2,0),(-1,1)),((-2,0),(-1,1),(1,1)))) (.lf
  (((1,1),(2,0),(-1,1)),((-2,0),(-1,1),(1,1)),((-1,1),(-1,-1),(2,0)))))) (.nd 28 (.nd 27 (.lf
  (((1,-1),(1,1),(2,0)),((-1,-1),(-2,0),(-1,1)),((2,0),(1,-1),(1,1)))) (.lf
  (((0,0),(0,0),(4,0)),((-4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0))))) (.nd 29 (.lf
  (((-1,-1),(2,0),(-1,1)),((-2,0),(1,-1),(-1,-1)),((1,-1),(-1,-1),(2,0)))) (.lf
  (((0,0),(0,0),(-4,0)),((-4,0),(0,0),(0,0)),((0,0),(4,0),(0,0))))))))) (.nd 45 (.nd 37 (.nd 33
  (.nd 31 (.lf (((1,1),(2,0),(1,-1)),((-2,0),(-1,1),(-1,-1)),((1,-1),(1,1),(2,0)))) (.nd 32 (.lf
  (((-2,0),(-1,1),(-1,-1)),((1,-1),(1,1),(2,0)),((-1,-1),(-2,0),(-1,1)))) (.lf
  (((1,-1),(-1,-1),(2,0)),((-1,-1),(2,0),(-1,1)),((-2,0),(1,-1),(-1,-1)))))) (.nd 35 (.nd 34 (.lf
  (((-2,0),(-1,1),(1,1)),((1,-1),(1,1),(-2,0)),((-1,-1),(-2,0),(1,-1)))) (.lf
  (((-1,-1),(2,0),(-1,1)),((2,0),(-1,1),(1,1)),((1,-1),(-1,-1),(2,0))))) (.nd 36 (.lf
  (((-1,1),(1,1),(2,0)),((1,1),(-2,0),(-1,1)),((-2,0),(1,-1),(1,1)))) (.lf
  (((0,0),(0,0),(-4,0)),((4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0))))))) (.nd 41 (.nd 39 (.nd 38 (.lf
  (((4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)),((0,0),(0,0),(4,0)))) (.lf
  (((-1,1),(-1,-1),(-2,0)),((-1,-1),(-2,0),(-1,1)),((2,0),(1,-1),(1,1))))) (.nd 40 (.lf
  (((-1,-1),(-2,0),(1,-1)),((2,0),(1,-1),(-1,-1)),((-1,1),(-1,-1),(2,0)))) (.lf
  (((4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)),((0,0),(0,0),(-4,0)))))) (.nd 43 (.nd 42 (.lf
  (((-1,1),(1,1),(2,0)),((-1,-1),(2,0),(1,-1)),((2,0),(-1,1),(-1,-1)))) (.lf
  (((-1,-1),(2,0),(-1,1)),((2,0),(-1,1),(1,1)),((-1,1),(1,1),(-2,0))))) (.nd 44 (.lf
  (((2,0),(-1,1),(-1,-1)),((-1,1),(1,1),(2,0)),((-1,-1),(2,0),(1,-1)))) (.lf
  (((1,1),(2,0),(-1,1)),((-2,0),(-1,1),(1,1)),((1,-1),(1,1),(-2,0)))))))) (.nd 52 (.nd 48 (.nd 46
  (.lf (((-2,0),(1,-1),(1,1)),((-1,1),(1,1),(2,0)),((1,1),(-2,0),(-1,1)))) (.nd 47 (.lf
  (((-1,1),(1,1),(2,0)),((1,1),(-2,0),(-1,1)),((2,0),(-1,1),(-1,-1)))) (.lf
  (((2,0),(1,-1),(1,1)),((-1,1),(-1,-1),(-2,0)),((1,1),(2,0),(1,-1)))))) (.nd 50 (.nd 49 (.lf
  (((1,-1),(1,1),(-2,0)),((1,1),(2,0),(-1,1)),((2,0),(1,-1),(-1,-1)))) (.lf
  (((2,0),(-1,1),(-1,-1)),((1,-1),(-1,-1),(-2,0)),((1,1),(-2,0),(-1,1))))) (.nd 51 (.lf
  (((-2,0),(1,-1),(-1,-1)),((-1,1),(1,1),(-2,0)),((1,1),(-2,0),(1,-1)))) (.lf
  (((-1,1),(1,1),(-2,0)),((1,1),(-2,0),(1,-1)),((2,0),(-1,1),(1,1))))))) (.nd 56 (.nd 54 (.nd 53
  (.lf (((-1,-1),(-2,0),(1,-1)),((-2,0),(-1,1),(1,1)),((-1,1),(-1,-1),(2,0)))) (.lf
  (((1,-1),(-1,-1),(2,0)),((1,1),(-2,0),(1,-1)),((2,0),(-1,1),(1,1))))) (.nd 55 (.lf
  (((-1,-1),(-2,0),(-1,1)),((2,0),(1,-1),(1,1)),((1,-1),(1,1),(2,0)))) (.lf
  (((0,0),(0,0),(-4,0)),((-4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)))))) (.nd 58 (.nd 57 (.lf
  (((-4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)),((0,0),(0,0),(4,0)))) (.lf
  (((1,-1),(-1,-1),(-2,0)),((1,1),(-2,0),(-1,1)),((-2,0),(1,-1),(1,1))))) (.nd 59 (.lf
  (((1,1),(-2,0),(1,-1)),((-2,0),(1,-1),(-1,-1)),((1,-1),(-1,-1),(2,0)))) (.lf
  (((-4,0),(0,0),(0,0)),((0,0),(4,0),(0,0)),((0,0),(0,0),(-4,0)))))))))) (.nd 90 (.nd 75 (.nd 67
  (.nd 63 (.nd 61 (.lf (((1,-1),(1,1),(2,0)),((1,1),(2,0),(1,-1)),((-2,0),(-1,1),(-1,-1)))) (.nd
  62 (.lf (((-2,0),(-1,1),(-1,-1)),((1,-1),(1,1),(2,0)),((1,1),(2,0),(1,-1)))) (.lf
  (((2,0),(1,-1),(1,1)),((1,-1),(1,1),(2,0)),((-1,-1),(-2,0),(-1,1)))))) (.nd 65 (.nd 64 (.lf
  (((1,-1),(1,1),(2,0)),((-1,-1),(-2,0),(-1,1)),((-2,0),(-1,1),(-1,-1)))) (.lf
  (((-2,0),(1,-1),(1,1)),((1,-1),(-1,-1),(-2,0)),((-1,-1),(2,0),(1,-1))))) (.nd 66 (.lf
  (((-1,1),(1,1),(-2,0)),((-1,-1),(2,0),(-1,1)),((-2,0),(1,-1),(-1,-1)))) (.lf
  (((-2,0),(-1,1),(-1,-1)),((-1,1),(-1,-1),(-2,0)),((-1,-1),(-2,0),(-1,1))))))) (.nd 71 (.nd 69
  (.nd 68 (.lf (((2,0),(1,-1),(-1,-1)),((1,-1),(1,1),(-2,0)),((-1,-1),(-2,0),(1,-1)))) (.lf
  (((1,-1),(1,1),(-2,0)),((-1,-1),(-2,0),(1,-1)),((-2,0),(-1,1),(1,1))))) (.nd 70 (.lf
  (((1,1),(-2,0),(1,-1)),((2,0),(-1,1),(1,1)),((1,-1),(-1,-1),(2,0)))) (.lf
  (((-1,1),(-1,-1),(2,0)),((-1,-1),(-2,0),(1,-1)),((-2,0),(-1,1),(1,1)))))) (.nd 73 (.nd 72 (.lf
  (((1,1),(-2,0),(-1,1)),((-2,0),(1,-1),(1,1)),((-1,1),(1,1),(2,0)))) (.lf
  (((4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)),((0,0),(0,0),(-4,0))))) (.nd 74 (.lf
  (((-1,1),(-1,-1),(2,0)),((-1,-1),(-2,0),(1,-1)),((2,0),(1,-1),(-1,-1)))) (.lf
  (((-1,-1),(-2,0),(-1,1)),((2,0),(1,-1),(1,1)),((-1,1),(-1,-1),(-2,0)))))))) (.nd 82 (.nd 78 (.nd
  76 (.lf (((2,0),(1,-1),(-1,-1)),((-1,1),(-1,-1),(2,0)),((-1,-1),(-2,0),(1,-1)))) (.nd 77 (.lf
  (((1,1),(-2,0),(-1,1)),((-2,0),(1,-1),(1,1)),((1,-1),(-1,-1),(-2,0)))) (.lf
  (((0,0),(4,0),(0,0)),((0,0),(0,0),(-4,0)),((4,0),(0,0),(0,0)))))) (.nd 80 (.nd 79 (.lf
  (((-2,0),(-1,1),(-1,-1)),((-1,1),(-1,-1),(-2,0)),((1,1),(2,0),(1,-1)))) (.lf
  (((1,-1),(-1,-1),(-2,0)),((-1,-1),(2,0),(1,-1)),((2,0),(-1,1),(-1,-1))))) (.nd 81 (.lf
  (((1,1),(-2,0),(1,-1)),((2,0),(-1,1),(1,1)),((-1,1),(1,1),(-2,0)))) (.lf
  (((2,0),(-1,1),(1,1)),((-1,1),(1,1),(-2,0)),((-1,-1),(2,0),(-1,1))))))) (.nd 86 (.nd 84 (.nd 83
  (.lf (((-2,0),(1,-1),(1,1)),((-1,1),(1,1),(2,0)),((-1,-1),(2,0),(1,-1)))) (.lf
  (((-1,-1),(2,0),(-1,1)),((-2,0),(1,-1),(-1,-1)),((-1,1),(1,1),(-2,0))))) (.nd 85 (.lf
  (((-1,-1),(-2,0),(1,-1)),((-2,0),(-1,1),(1,1)),((1,-1),(1,1),(-2,0)))) (.lf
  (((-2,0),(-1,1),(1,1)),((1,-1),(1,1),(-2,0)),((1,1),(2,0),(-1,1)))))) (.nd 88 (.nd 87 (.lf
  (((1,-1),(-1,-1),(-2,0)),((1,1),(-2,0),(-1,1)),((2,0),(-1,1),(-1,-1)))) (.lf
  (((2,0),(1,-1),(-1,-1)),((1,-1),(1,1),(-2,0)),((1,1),(2,0),(-1,1))))) (.nd 89 (.lf
  (((-1,1),(-1,-1),(-2,0)),((1,1),(2,0),(1,-1)),((2,0),(1,-1),(1,1)))) (.lf
  (((1,1),(2,0),(-1,1)),((2,0),(1,-1),(-1,-1)),((1,-1),(1,1),(-2,0))))))))) (.nd 105 (.nd 97 (.nd
  93 (.nd 91 (.lf (((1,1),(-2,0),(1,-1)),((-2,0),(1,-1),(-1,-1)),((-1,1),(1,1),(-2,0)))) (.nd 92
  (.lf (((-2,0),(1,-1),(1,1)),((1,-1),(-1,-1),(-2,0)),((1,1),(-2,0),(-1,1)))) (.lf
  (((-1,1),(1,1),(-2,0)),((1,1),(-2,0),(1,-1)),((-2,0),(1,-1),(-1,-1)))))) (.nd 95 (.nd 94 (.lf
  (((2,0),(1,-1),(1,1)),((1,-1),(1,1),(2,0)),((1,1),(2,0),(1,-1)))) (.lf
  (((-2,0),(-1,1),(1,1)),((-1,1),(-1,-1),(2,0)),((-1,-1),(-2,0),(1,-1))))) (.nd 96 (.lf
  (((2,0),(1,-1),(1,1)),((-1,1),(-1,-1),(-2,0)),((-1,-1),(-2,0),(-1,1)))) (.lf
  (((1,1),(2,0),(1,-1)),((2,0),(1,-1),(1,1)),((1,-1),(1,1),(2,0))))))) (.nd 101 (.nd 99 (.nd 98
  (.lf (((-1,1),(1,1),(2,0)),((-1,-1),(2,0),(1,-1)),((-2,0),(1,-1),(1,1)))) (.lf
  (((-4,0),(0,0),(0,0)),((0,0),(-4,0),(0,0)),((0,0),(0,0),(-4,0))))) (.nd 100 (.lf
  (((1,-1),(-1,-1),(2,0)),((1,1),(-2,0),(1,-1)),((-2,0),(1,-1),(-1,-1)))) (.lf
  (((-2,0),(1,-1),(-1,-1)),((1,-1),(-1,-1),(2,0)),((1,1),(-2,0),(1,-1)))))) (.nd 103 (.nd 102 (.lf
  (((0,0),(4,0),(0,0)),((0,0),(0,0),(-4,0)),((-4,0),(0,0),(0,0)))) (.lf
  (((2,0),(-1,1),(-1,-1)),((1,-1),(-1,-1),(-2,0)),((-1,-1),(2,0),(1,-1))))) (.nd 104 (.lf
  (((-1,1),(-1,-1),(-2,0)),((1,1),(2,0),(1,-1)),((-2,0),(-1,1),(-1,-1)))) (.lf
  (((-1,1),(-1,-1),(-2,0)),((-1,-1),(-2,0),(-1,1)),((-2,0),(-1,1),(-1,-1)))))))) (.nd 112 (.nd 108
  (.nd 106 (.lf (((-2,0),(1,-1),(-1,-1)),((-1,1),(1,1),(-2,0)),((-1,-1),(2,0),(-1,1)))) (.nd 107
  (.lf (((1,-1),(-1,-1),(-2,0)),((-1,-1),(2,0),(1,-1)),((-2,0),(1,-1),(1,1)))) (.lf
  (((-1,-1),(-2,0),(1,-1)),((2,0),(1,-1),(-1,-1)),((1,-1),(1,1),(-2,0)))))) (.nd 110 (.nd 109 (.lf
  (((1,-1),(1,1),(-2,0)),((-1,-1),(-2,0),(1,-1)),((2,0),(1,-1),(-1,-1)))) (.lf
  (((2,0),(-1,1),(1,1)),((1,-1),(-1,-1),(2,0)),((1,1),(-2,0),(1,-1))))) (.nd 111 (.lf
  (((-1,-1),(2,0),(1,-1)),((-2,0),(1,-1),(1,1)),((-1,1),(1,1),(2,0)))) (.lf
  (((1,-1),(1,1),(2,0)),((1,1),(2,0),(1,-1)),((2,0),(1,-1),(1,1))))))) (.nd 116 (.nd 114 (.nd 113
  (.lf (((0,0),(-4,0),(0,0)),((0,0),(0,0),(-4,0)),((4,0),(0,0),(0,0)))) (.lf
  (((1,1),(2,0),(1,-1)),((2,0),(1,-1),(1,1)),((-1,1),(-1,-1),(-2,0))))) (.nd 115 (.lf
  (((-1,-1),(-2,0),(-1,1)),((-2,0),(-1,1),(-1,-1)),((-1,1),(-1,-1),(-2,0)))) (.lf
  (((-1,-1),(2,0),(1,-1)),((-2,0),(1,-1),(1,1)),((1,-1),(-1,-1),(-2,0)))))) (.nd 118 (.nd 117 (.lf
  (((-1,-1),(2,0),(1,-1)),((2,0),(-1,1),(-1,-1)),((1,-1),(-1,-1),(-2,0)))) (.lf
  (((1,1),(-2,0),(-1,1)),((2,0),(-1,1),(-1,-1)),((1,-1),(-1,-1),(-2,0))))) (.nd 119 (.lf
  (((1,1),(2,0),(1,-1)),((-2,0),(-1,1),(-1,-1)),((-1,1),(-1,-1),(-2,0)))) (.lf
  (((0,0),(-4,0),(0,0)),((0,0),(0,0),(-4,0)),((-4,0),(0,0),(0,0))))))))))

/-! ### Exact Data Tables for `I2` (`N_V=162`, `n_F=320`, `d=6`) -/

def i2VOrbGrpTree_c0 : LookupTree Nat :=
  .nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 8)) (.nd 3 (.lf 22) (.nd 4 (.lf 72)
  (.lf 2)))) (.nd 7 (.nd 6 (.lf 6) (.lf 17)) (.nd 8 (.lf 39) (.nd 9 (.lf 3) (.lf 9))))) (.nd 15
  (.nd 12 (.nd 11 (.lf 16) (.lf 36)) (.nd 13 (.lf 120) (.nd 14 (.lf 173) (.lf 130)))) (.nd 17 (.nd
  16 (.lf 139) (.lf 171)) (.nd 18 (.lf 145) (.nd 19 (.lf 122) (.lf 172)))))) (.nd 30 (.nd 25 (.nd
  22 (.nd 21 (.lf 123) (.lf 129)) (.nd 23 (.lf 140) (.nd 24 (.lf 197) (.lf 128)))) (.nd 27 (.nd 26
  (.lf 201) (.lf 169)) (.nd 28 (.lf 142) (.nd 29 (.lf 161) (.lf 160))))) (.nd 35 (.nd 32 (.nd 31
  (.lf 199) (.lf 168)) (.nd 33 (.lf 200) (.nd 34 (.lf 162) (.lf 202)))) (.nd 37 (.nd 36 (.lf 163)
  (.lf 203)) (.nd 38 (.lf 210) (.nd 39 (.lf 143) (.lf 170))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42
  (.nd 41 (.lf 127) (.lf 138)) (.nd 43 (.lf 240) (.nd 44 (.lf 456) (.lf 250)))) (.nd 47 (.nd 46
  (.lf 293) (.lf 380)) (.nd 48 (.lf 277) (.nd 49 (.lf 266) (.lf 367))))) (.nd 55 (.nd 52 (.nd 51
  (.lf 337) (.lf 259)) (.nd 53 (.lf 414) (.nd 54 (.lf 328) (.lf 378)))) (.nd 57 (.nd 56 (.lf 278)
  (.lf 368)) (.nd 58 (.lf 291) (.nd 59 (.lf 294) (.lf 360)))))) (.nd 70 (.nd 65 (.nd 62 (.nd 61
  (.lf 336) (.lf 242)) (.nd 63 (.lf 442) (.nd 64 (.lf 265) (.lf 292)))) (.nd 67 (.nd 66 (.lf 403)
  (.lf 246)) (.nd 68 (.lf 379) (.nd 69 (.lf 243) (.lf 441))))) (.nd 75 (.nd 72 (.nd 71 (.lf 402)
  (.lf 285)) (.nd 73 (.lf 370) (.nd 74 (.lf 261) (.lf 440)))) (.nd 78 (.nd 76 (.lf 447) (.nd 77
  (.lf 249) (.lf 260))) (.nd 79 (.lf 397) (.nd 80 (.lf 248) (.lf 352)))))))
def i2VOrbGrpTree_c1 : LookupTree Nat :=
  .nd 121 (.nd 101 (.nd 91 (.nd 86 (.nd 83 (.nd 82 (.lf 438) (.lf 279)) (.nd 84 (.lf 257) (.nd 85
  (.lf 407) (.lf 317)))) (.nd 88 (.nd 87 (.lf 411) (.lf 331)) (.nd 89 (.lf 443) (.nd 90 (.lf 363)
  (.lf 321))))) (.nd 96 (.nd 93 (.nd 92 (.lf 413) (.lf 327)) (.nd 94 (.lf 369) (.nd 95 (.lf 450)
  (.lf 289)))) (.nd 98 (.nd 97 (.lf 262) (.lf 473)) (.nd 99 (.lf 280) (.nd 100 (.lf 281) (.lf
  376)))))) (.nd 111 (.nd 106 (.nd 103 (.nd 102 (.lf 286) (.lf 312)) (.nd 104 (.lf 476) (.nd 105
  (.lf 313) (.lf 434)))) (.nd 108 (.nd 107 (.lf 288) (.lf 332)) (.nd 109 (.lf 474) (.nd 110 (.lf
  326) (.lf 396))))) (.nd 116 (.nd 113 (.nd 112 (.lf 319) (.lf 353)) (.nd 114 (.lf 400) (.nd 115
  (.lf 314) (.lf 381)))) (.nd 118 (.nd 117 (.lf 320) (.lf 282)) (.nd 119 (.lf 405) (.nd 120 (.lf
  408) (.lf 322))))))) (.nd 141 (.nd 131 (.nd 126 (.nd 123 (.nd 122 (.lf 385) (.lf 383)) (.nd 124
  (.lf 334) (.nd 125 (.lf 382) (.lf 315)))) (.nd 128 (.nd 127 (.lf 410) (.lf 412)) (.nd 129 (.lf
  283) (.nd 130 (.lf 354) (.lf 432))))) (.nd 136 (.nd 133 (.nd 132 (.lf 356) (.lf 451)) (.nd 134
  (.lf 323) (.nd 135 (.lf 330) (.lf 409)))) (.nd 138 (.nd 137 (.lf 452) (.lf 263)) (.nd 139 (.lf
  454) (.nd 140 (.lf 377) (.lf 287)))))) (.nd 151 (.nd 146 (.nd 143 (.nd 142 (.lf 433) (.lf 318))
  (.nd 144 (.lf 399) (.nd 145 (.lf 435) (.lf 290)))) (.nd 148 (.nd 147 (.lf 362) (.lf 247)) (.nd
  149 (.lf 457) (.nd 150 (.lf 401) (.lf 256))))) (.nd 156 (.nd 153 (.nd 152 (.lf 366) (.lf 276))
  (.nd 154 (.lf 439) (.nd 155 (.lf 448) (.lf 258)))) (.nd 159 (.nd 157 (.lf 437) (.nd 158 (.lf
  406) (.lf 386))) (.nd 160 (.lf 472) (.nd 161 (.lf 398) (.lf 446)))))))
def i2VOrbGrpTree : LookupTree Nat :=
  .nd 81 i2VOrbGrpTree_c0 i2VOrbGrpTree_c1

def i2GenActVTree_c0 : LookupTree Nat :=
  .nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 4104) (.lf 1053700)) (.nd 3 (.lf 2103303) (.nd
  4 (.lf 3152907) (.lf 5251073)))) (.nd 7 (.nd 6 (.lf 4204550) (.lf 7349253)) (.nd 8 (.lf 6302722)
  (.nd 9 (.lf 9437184) (.lf 8390666))))) (.nd 15 (.nd 12 (.nd 11 (.lf 11535369) (.lf 10488835))
  (.nd 13 (.lf 12601364) (.nd 14 (.lf 16796689) (.lf 15746062)))) (.nd 17 (.nd 16 (.lf 14713896)
  (.lf 13664290)) (.nd 18 (.lf 19943437) (.nd 19 (.lf 18915352) (.lf 17860633)))))) (.nd 30 (.nd
  25 (.nd 22 (.nd 21 (.lf 22034444) (.lf 20999206)) (.nd 23 (.lf 25201697) (.nd 24 (.lf 24159264)
  (.lf 23090194)))) (.nd 27 (.nd 26 (.lf 27278355) (.lf 26246171)) (.nd 28 (.lf 32530458) (.nd 29
  (.lf 31479849) (.lf 30432295))))) (.nd 35 (.nd 32 (.nd 31 (.lf 29398046) (.lf 28348453)) (.nd 33
  (.lf 34641943) (.nd 34 (.lf 33580054) (.lf 36713488)))) (.nd 37 (.nd 36 (.lf 35680292) (.lf
  38823971)) (.nd 38 (.lf 37788703) (.nd 39 (.lf 40910869) (.lf 39876637))))))) (.nd 60 (.nd 50
  (.nd 45 (.nd 42 (.nd 41 (.lf 43003919) (.lf 41972764)) (.nd 43 (.lf 44102724) (.nd 44 (.lf
  54589509) (.lf 53541936)))) (.nd 47 (.nd 46 (.lf 59834431) (.lf 58786886)) (.nd 48 (.lf
  49350727) (.nd 49 (.lf 57731116) (.lf 56683587))))) (.nd 55 (.nd 52 (.nd 51 (.lf 55636026) (.lf
  46257299)) (.nd 53 (.lf 45209748) (.nd 54 (.lf 52543611) (.lf 51496085)))) (.nd 57 (.nd 56 (.lf
  50448534) (.lf 48352402)) (.nd 58 (.lf 47304824) (.nd 59 (.lf 62987314) (.lf 62015577)))))) (.nd
  70 (.nd 65 (.nd 62 (.nd 61 (.lf 60940378) (.lf 69356623)) (.nd 63 (.lf 68309078) (.nd 64 (.lf
  67178541) (.lf 66186327)))) (.nd 67 (.nd 66 (.lf 65164376) (.lf 64116819)) (.nd 68 (.lf
  75569201) (.nd 69 (.lf 79736874) (.lf 78711851))))) (.nd 75 (.nd 72 (.nd 71 (.lf 77665326) (.lf
  76595247)) (.nd 73 (.lf 70378654) (.nd 74 (.lf 74552460) (.lf 73525404)))) (.nd 78 (.nd 76 (.lf
  72473757) (.nd 77 (.lf 71401609) (.lf 82968693))) (.nd 79 (.lf 81943670) (.nd 80 (.lf 80815165)
  (.lf 89284720)))))))
def i2GenActVTree_c1 : LookupTree Nat :=
  .nd 121 (.nd 101 (.nd 91 (.nd 86 (.nd 83 (.nd 82 (.lf 88237169) (.lf 87159922)) (.nd 84 (.lf
  86061122) (.nd 85 (.lf 85092467) (.lf 84044916)))) (.nd 88 (.nd 87 (.lf 95496254) (.lf
  99671104)) (.nd 89 (.lf 98643009) (.nd 90 (.lf 97591355) (.lf 96521276))))) (.nd 96 (.nd 93 (.nd
  92 (.lf 90307705) (.lf 94480485)) (.nd 94 (.lf 93450362) (.nd 95 (.lf 92403831) (.lf
  91337824)))) (.nd 98 (.nd 97 (.lf 111234143) (.lf 110186655)) (.nd 99 (.lf 102847630) (.nd 100
  (.lf 116470939) (.lf 115423392)))))) (.nd 111 (.nd 106 (.nd 103 (.nd 102 (.lf 114375772) (.lf
  107036817)) (.nd 104 (.lf 113329313) (.nd 105 (.lf 112281752) (.lf 101847183)))) (.nd 108 (.nd
  107 (.lf 100799622) (.lf 109189231)) (.nd 109 (.lf 108141712) (.nd 110 (.lf 106038403) (.lf
  104990861))))) (.nd 116 (.nd 113 (.nd 112 (.lf 103943275) (.lf 119681104)) (.nd 114 (.lf
  118648913) (.nd 115 (.lf 117529682) (.lf 123892820)))) (.nd 118 (.nd 117 (.lf 122823765) (.lf
  121727053)) (.nd 119 (.lf 120748110) (.nd 120 (.lf 130113630) (.lf 134268985))))))) (.nd 141
  (.nd 131 (.nd 126 (.nd 123 (.nd 122 (.lf 133260379) (.lf 132208733)) (.nd 124 (.lf 131118133)
  (.nd 125 (.lf 124923015) (.lf 129081473)))) (.nd 128 (.nd 127 (.lf 128065666) (.lf 127019140))
  (.nd 129 (.lf 125930629) (.nd 130 (.lf 137460861) (.lf 136477822))))) (.nd 136 (.nd 133 (.nd 132
  (.lf 135411821) (.lf 141721727)) (.nd 134 (.lf 140603520) (.nd 135 (.lf 139609194) (.lf
  138577020)))) (.nd 138 (.nd 137 (.lf 147945625) (.lf 152101964)) (.nd 139 (.lf 151088282) (.nd
  140 (.lf 150041751) (.lf 148952137)))))) (.nd 151 (.nd 146 (.nd 143 (.nd 142 (.lf 142752878)
  (.lf 146914402)) (.nd 144 (.lf 145899625) (.nd 145 (.lf 144847980) (.lf 143764582)))) (.nd 148
  (.nd 147 (.lf 158385208) (.lf 162572339)) (.nd 149 (.lf 161524788) (.nd 150 (.lf 160479286) (.lf
  159431735))))) (.nd 156 (.nd 153 (.nd 152 (.lf 153194635) (.lf 157390952)) (.nd 154 (.lf
  156343432) (.nd 155 (.lf 155288714) (.lf 154241123)))) (.nd 159 (.nd 157 (.lf 166778954) (.nd
  158 (.lf 168878155) (.lf 167825480))) (.nd 160 (.lf 163690593) (.nd 161 (.lf 165782628) (.lf
  164737127)))))))
def i2GenActVTree : LookupTree Nat :=
  .nd 81 i2GenActVTree_c0 i2GenActVTree_c1

def i2TriTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 43052) (.lf 52266)) (.nd 3 (.lf 45114)
  (.nd 4 (.lf 61491) (.lf 59452)))) (.nd 7 (.nd 6 (.lf 1094703) (.lf 1129517)) (.nd 8 (.lf
  1096761) (.nd 9 (.lf 1107021) (.lf 1127503))))) (.nd 15 (.nd 12 (.nd 11 (.lf 2195554) (.lf
  2213984)) (.nd 13 (.lf 2197610) (.nd 14 (.lf 2205808) (.lf 2211954)))) (.nd 17 (.nd 16 (.lf
  3250280) (.lf 3255398)) (.nd 18 (.lf 3252353) (.nd 19 (.lf 3279979) (.lf 3277955)))))) (.nd 30
  (.nd 25 (.nd 22 (.nd 21 (.lf 4256831) (.lf 4314173)) (.nd 23 (.lf 4258887) (.nd 24 (.lf 4267128)
  (.lf 4317301)))) (.nd 27 (.nd 26 (.lf 5308482) (.lf 5317696)) (.nd 28 (.lf 5310580) (.nd 29 (.lf
  5374025) (.lf 5361792))))) (.nd 35 (.nd 32 (.nd 31 (.lf 6376533) (.lf 6380627)) (.nd 33 (.lf
  6378629) (.nd 34 (.lf 6434903) (.lf 6427788)))) (.nd 37 (.nd 36 (.lf 7422034) (.lf 7477328))
  (.nd 38 (.lf 7424095) (.nd 39 (.lf 7437454) (.lf 7485574))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42
  (.nd 41 (.lf 8437810) (.lf 8458288)) (.nd 43 (.lf 8439898) (.nd 44 (.lf 8539204) (.lf
  8480915)))) (.nd 47 (.nd 46 (.lf 9491511) (.lf 9531445)) (.nd 48 (.lf 9493580) (.nd 49 (.lf
  9515163) (.lf 9595996))))) (.nd 55 (.nd 52 (.nd 51 (.lf 10587237) (.lf 10626147)) (.nd 53 (.lf
  10589307) (.nd 54 (.lf 10611862) (.lf 10639497)))) (.nd 57 (.nd 56 (.lf 11646063) (.lf
  11662445)) (.nd 58 (.lf 11648145) (.nd 59 (.lf 11690109) (.lf 11682968)))))) (.nd 70 (.nd 65
  (.nd 62 (.nd 61 (.lf 12626986) (.lf 12625972)) (.nd 63 (.lf 12630059) (.nd 64 (.lf 12631086)
  (.lf 12640303)))) (.nd 67 (.nd 66 (.lf 12636216) (.lf 13678637)) (.nd 68 (.lf 13677654) (.nd 69
  (.lf 13681710) (.lf 13682737))))) (.nd 75 (.nd 72 (.nd 71 (.lf 13722674) (.lf 13719641)) (.nd 73
  (.lf 14725163) (.nd 74 (.lf 14724145) (.lf 14748716)))) (.nd 77 (.nd 76 (.lf 14730288) (.lf
  14729285)) (.nd 78 (.lf 14750787) (.nd 79 (.lf 15781939) (.lf 15780936)))))))) (.nd 120 (.nd 100
  (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 15783988) (.lf 15785014)) (.nd 83 (.lf 15805495) (.nd 84
  (.lf 15802443) (.lf 16832565)))) (.nd 87 (.nd 86 (.lf 16831581) (.lf 16834614)) (.nd 88 (.lf
  16835640) (.nd 89 (.lf 16870457) (.lf 16872539))))) (.nd 95 (.nd 92 (.nd 91 (.lf 17886266) (.lf
  17885251)) (.nd 93 (.lf 17889339) (.nd 94 (.lf 17890366) (.lf 17897535)))) (.nd 97 (.nd 96 (.lf
  17894470) (.lf 18937917)) (.nd 98 (.lf 18936950) (.nd 99 (.lf 18940990) (.lf 18942017)))))) (.nd
  110 (.nd 105 (.nd 102 (.nd 101 (.lf 18992194) (.lf 18995315)) (.nd 103 (.lf 19984443) (.nd 104
  (.lf 19983425) (.lf 19996732)))) (.nd 107 (.nd 106 (.lf 19989568) (.lf 19988554)) (.nd 108 (.lf
  19998792) (.nd 109 (.lf 21042244) (.lf 21041300))))) (.nd 115 (.nd 112 (.nd 111 (.lf 21043269)
  (.lf 21044294)) (.nd 113 (.lf 21121095) (.nd 114 (.lf 21123218) (.lf 22095945)))) (.nd 117 (.nd
  116 (.lf 22094999) (.lf 22096970)) (.nd 118 (.lf 22097995) (.nd 119 (.lf 22177868) (.lf
  22174874))))))) (.nd 140 (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 23148621) (.lf 23147611)) (.nd
  123 (.lf 23151694) (.nd 124 (.lf 23152721) (.lf 23165010)))) (.nd 127 (.nd 126 (.lf 23161950)
  (.lf 24200272)) (.nd 128 (.lf 24199303) (.nd 129 (.lf 24203345) (.lf 24204372))))) (.nd 135 (.nd
  132 (.nd 131 (.lf 24252501) (.lf 24255620)) (.nd 133 (.lf 25246798) (.nd 134 (.lf 25245780) (.lf
  25253967)))) (.nd 137 (.nd 136 (.lf 25251923) (.lf 25250904)) (.nd 138 (.lf 25256022) (.nd 139
  (.lf 26304599) (.lf 26303644)))))) (.nd 150 (.nd 145 (.nd 142 (.nd 141 (.lf 26305624) (.lf
  26306649)) (.nd 143 (.lf 26376282) (.nd 144 (.lf 26374302) (.lf 27358300)))) (.nd 147 (.nd 146
  (.lf 27357344) (.lf 27359325)) (.nd 148 (.lf 27360350) (.nd 149 (.lf 27425887) (.lf
  27426975))))) (.nd 155 (.nd 152 (.nd 151 (.lf 28410976) (.lf 28409975)) (.nd 153 (.lf 28414049)
  (.nd 154 (.lf 28415076) (.lf 28436581)))) (.nd 157 (.nd 156 (.lf 28433530) (.lf 29462627)) (.nd
  158 (.lf 29461642) (.nd 159 (.lf 29465700) (.lf 29466727))))))))
def i2TriTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 29499496) (.lf 29501576))
  (.nd 163 (.lf 30509153) (.nd 164 (.lf 30508135) (.lf 30516322)))) (.nd 167 (.nd 166 (.lf
  30514278) (.lf 30513260)) (.nd 168 (.lf 30519401) (.nd 169 (.lf 31567979) (.lf 31566989)))))
  (.nd 175 (.nd 172 (.nd 171 (.lf 31570028) (.lf 31571054)) (.nd 173 (.lf 31604847) (.nd 174 (.lf
  31601808) (.lf 32614505)))) (.nd 177 (.nd 176 (.lf 32613486) (.lf 32632938)) (.nd 178 (.lf
  32618605) (.nd 179 (.lf 32617598) (.lf 32635004)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf
  33670256) (.lf 33669244)) (.nd 183 (.lf 33672305) (.nd 184 (.lf 33673331) (.lf 33684596)))) (.nd
  187 (.nd 186 (.lf 33681535) (.lf 34719857)) (.nd 188 (.lf 34718838) (.nd 189 (.lf 34724978) (.lf
  34723957))))) (.nd 195 (.nd 192 (.nd 191 (.lf 34722937) (.lf 34727031)) (.nd 193 (.lf 35775608)
  (.nd 194 (.lf 35774610) (.lf 35776633)))) (.nd 197 (.nd 196 (.lf 35777658) (.lf 35804283)) (.nd
  198 (.lf 35801237) (.nd 199 (.lf 36829309) (.lf 36828313))))))) (.nd 220 (.nd 210 (.nd 205 (.nd
  202 (.nd 201 (.lf 36830334) (.lf 36831359)) (.nd 203 (.lf 36854912) (.nd 204 (.lf 36856983) (.lf
  37881985)))) (.nd 207 (.nd 206 (.lf 37880968) (.lf 37884034)) (.nd 208 (.lf 37885060) (.nd 209
  (.lf 37891205) (.lf 37888139))))) (.nd 215 (.nd 212 (.nd 211 (.lf 38931586) (.lf 38930567)) (.nd
  213 (.lf 38941827) (.nd 214 (.lf 38935686) (.lf 38934671)))) (.nd 217 (.nd 216 (.lf 38943885)
  (.lf 39987337)) (.nd 218 (.lf 39986333) (.nd 219 (.lf 39988362) (.lf 39989387)))))) (.nd 230
  (.nd 225 (.nd 222 (.nd 221 (.lf 40005772) (.lf 40006812)) (.nd 223 (.lf 41041038) (.nd 224 (.lf
  41040031) (.lf 41042063)))) (.nd 227 (.nd 226 (.lf 41043088) (.lf 41059473)) (.nd 228 (.lf
  41057441) (.nd 229 (.lf 42094739) (.lf 42093726))))) (.nd 235 (.nd 232 (.nd 231 (.lf 42095764)
  (.lf 42096789)) (.nd 233 (.lf 42103958) (.nd 234 (.lf 42104989) (.lf 43148440)))) (.nd 237 (.nd
  236 (.lf 43147425) (.lf 43149465)) (.nd 238 (.lf 43150490) (.nd 239 (.lf 43155611) (.lf
  43156640)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf 44084268) (.lf
  53530666)) (.nd 243 (.lf 48284715) (.nd 244 (.lf 46206010) (.lf 47233071)))) (.nd 247 (.nd 246
  (.lf 82925613) (.lf 49340473)) (.nd 248 (.lf 50381874) (.nd 249 (.lf 71373872) (.lf
  52520026))))) (.nd 255 (.nd 252 (.nd 251 (.lf 62988339) (.lf 56680500)) (.nd 253 (.lf 55629879)
  (.nd 254 (.lf 96564277) (.lf 57748556)))) (.nd 257 (.nd 256 (.lf 59862093) (.lf 60877884)) (.nd
  258 (.lf 65078331) (.nd 259 (.lf 64026687) (.lf 122804285)))))) (.nd 270 (.nd 265 (.nd 262 (.nd
  261 (.lf 66132039) (.lf 67175490)) (.nd 263 (.lf 76621888) (.nd 264 (.lf 69323892) (.lf
  72423491)))) (.nd 267 (.nd 266 (.lf 154292292) (.lf 74598520)) (.nd 268 (.lf 77671496) (.nd 269
  (.lf 134372425) (.lf 79849627))))) (.nd 275 (.nd 272 (.nd 271 (.lf 80820303) (.lf 85020750))
  (.nd 273 (.lf 83969106) (.nd 274 (.lf 140647504) (.lf 86079583)))) (.nd 277 (.nd 276 (.lf
  87117909) (.lf 91316307)) (.nd 278 (.lf 89264261) (.nd 279 (.lf 92365910) (.lf 146960471)))))))
  (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf 94533779) (.lf 97613915)) (.nd 283 (.lf
  162693212) (.nd 284 (.lf 99777678) (.lf 100762722)))) (.nd 287 (.nd 286 (.lf 119659616) (.lf
  104963169)) (.nd 288 (.lf 102868074) (.nd 289 (.lf 103911525) (.lf 143796323))))) (.nd 295 (.nd
  292 (.nd 291 (.lf 106031227) (.lf 107060328)) (.nd 293 (.lf 112308326) (.nd 294 (.lf 109191297)
  (.lf 113358953)))) (.nd 297 (.nd 296 (.lf 111276144) (.lf 137507947)) (.nd 298 (.lf 114407535)
  (.nd 299 (.lf 131201133) (.lf 116539537)))))) (.nd 310 (.nd 305 (.nd 302 (.nd 301 (.lf
  117556338) (.lf 120707185)) (.nd 303 (.lf 121764992) (.nd 304 (.lf 125953141) (.lf 127002743))))
  (.nd 307 (.nd 306 (.lf 129127574) (.lf 132250748)) (.nd 308 (.lf 159540349) (.nd 309 (.lf
  135399555) (.lf 138550402))))) (.nd 315 (.nd 312 (.nd 311 (.lf 139603084) (.lf 149044358)) (.nd
  313 (.lf 144845960) (.nd 314 (.lf 157447305) (.lf 150093965)))) (.nd 317 (.nd 316 (.lf
  152208536) (.lf 155341970)) (.nd 318 (.lf 160589975) (.nd 319 (.lf 164788380) (.lf
  167937183))))))))
def i2TriTree : LookupTree Nat :=
  .nd 160 i2TriTree_c0 i2TriTree_c1

def i2TwinTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 12096405508) (.lf 12146712586)) (.nd 3
  (.lf 12247425025) (.nd 4 (.lf 12599709709) (.lf 12901724167)))) (.nd 7 (.nd 6 (.lf 12297793555)
  (.lf 12348100636)) (.nd 8 (.lf 12398469136) (.nd 9 (.lf 12851466262) (.lf 13606404121))))) (.nd
  15 (.nd 12 (.nd 11 (.lf 14311120930) (.lf 14361428011)) (.nd 13 (.lf 14462128159) (.nd 14 (.lf
  14864793637) (.lf 15116415016)))) (.nd 17 (.nd 16 (.lf 14663503921) (.lf 14713810999)) (.nd 18
  (.lf 14764191790) (.nd 19 (.lf 14915149882) (.lf 15519154228)))))) (.nd 30 (.nd 25 (.nd 22 (.nd
  21 (.lf 13002620992) (.lf 13052928073)) (.nd 23 (.lf 13103296573) (.nd 24 (.lf 13405298755) (.lf
  15267532870)))) (.nd 27 (.nd 26 (.lf 13153677391) (.lf 13203984469)) (.nd 28 (.lf 13254365260)
  (.nd 29 (.lf 13505986648) (.lf 15217287250))))) (.nd 35 (.nd 32 (.nd 31 (.lf 13858381918) (.lf
  13908688996)) (.nd 33 (.lf 13959069787) (.nd 34 (.lf 14059696231) (.lf 15620001889)))) (.nd 37
  (.nd 36 (.lf 13707448429) (.lf 13757755510)) (.nd 38 (.lf 13808124010) (.nd 39 (.lf 14261121136)
  (.lf 15670370419))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 12449218684) (.lf
  12499525762)) (.nd 43 (.lf 12549906553) (.nd 44 (.lf 13355176069) (.lf 14110175359)))) (.nd 47
  (.nd 46 (.lf 12700938379) (.lf 12751245460)) (.nd 48 (.lf 12801613960) (.nd 49 (.lf 13556600974)
  (.lf 14210875537))))) (.nd 55 (.nd 52 (.nd 51 (.lf 14512939162) (.lf 14563246243)) (.nd 53 (.lf
  14613614743) (.nd 54 (.lf 15368601757) (.lf 15771218080)))) (.nd 57 (.nd 56 (.lf 14965985449)
  (.lf 15016292527)) (.nd 58 (.lf 15066673318) (.nd 59 (.lf 15469289650) (.lf 15871967404))))))
  (.nd 70 (.nd 65 (.nd 62 (.nd 61 (.lf 12113907899) (.lf 12130734261)) (.nd 63 (.lf 12197781694)
  (.nd 64 (.lf 12281692353) (.lf 12415922372)))) (.nd 67 (.nd 66 (.lf 12634038456) (.lf
  12315308237)) (.nd 68 (.lf 12332134599) (.nd 69 (.lf 12214632656) (.lf 12432761043))))) (.nd 75
  (.nd 72 (.nd 71 (.lf 12566991062) (.lf 13993066698)) (.nd 73 (.lf 12080500959) (.nd 74 (.lf
  12181188825) (.lf 12265038056)))) (.nd 77 (.nd 76 (.lf 12466413788) (.lf 12483203298)) (.nd 78
  (.lf 13305250021) (.nd 79 (.lf 12164460785) (.lf 12583940331)))))))) (.nd 120 (.nd 100 (.nd 90
  (.nd 85 (.nd 82 (.nd 81 (.lf 12650987764) (.lf 12684566775)) (.nd 83 (.lf 12818796794) (.nd 84
  (.lf 13439566062) (.lf 12718182659)))) (.nd 87 (.nd 86 (.lf 12735009021) (.lf 12667838726)) (.nd
  88 (.lf 12382650633) (.nd 89 (.lf 12869202188) (.lf 14161060096))))) (.nd 95 (.nd 92 (.nd 91
  (.lf 12919582997) (.lf 12231766287)) (.nd 93 (.lf 12953125144) (.nd 94 (.lf 12986704155) (.lf
  13120934174)))) (.nd 97 (.nd 96 (.lf 13288718610) (.lf 13020320039)) (.nd 98 (.lf 13037146401)
  (.nd 99 (.lf 12969976106) (.lf 13137772845)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf
  13272002864) (.lf 15184617764)) (.nd 103 (.lf 12886176057) (.nd 104 (.lf 12936532275) (.lf
  12617728322)))) (.nd 107 (.nd 106 (.lf 13171425590) (.lf 13188215100)) (.nd 108 (.lf
  13456613695) (.nd 109 (.lf 12517151051) (.lf 13339283781))))) (.nd 115 (.nd 112 (.nd 111 (.lf
  13322445134) (.lf 13087588689)) (.nd 113 (.lf 13423145300) (.nd 114 (.lf 15922962760) (.lf
  13221867869)))) (.nd 117 (.nd 116 (.lf 13490352471) (.lf 13473513824)) (.nd 118 (.lf
  12785672547) (.nd 119 (.lf 13574213990) (.lf 15956590938))))))) (.nd 140 (.nd 130 (.nd 125 (.nd
  122 (.nd 121 (.lf 13624594799) (.lf 12836114793)) (.nd 123 (.lf 13658136946) (.nd 124 (.lf
  13691715957) (.lf 13825945976)))) (.nd 127 (.nd 126 (.lf 14144725356) (.lf 13725331841)) (.nd
  128 (.lf 13742158203) (.nd 129 (.lf 13674987908) (.lf 13842784647))))) (.nd 135 (.nd 132 (.nd
  131 (.lf 13977014666) (.lf 15587639678)) (.nd 133 (.lf 13591187859) (.nd 134 (.lf 13641544077)
  (.lf 12366438812)))) (.nd 137 (.nd 136 (.lf 13876437392) (.lf 13893226902)) (.nd 138 (.lf
  14010630553) (.nd 139 (.lf 13926805925) (.lf 14044295583)))))) (.nd 150 (.nd 145 (.nd 142 (.nd
  141 (.lf 14027456936) (.lf 12534309291)) (.nd 143 (.lf 14128157102) (.nd 144 (.lf 16007217570)
  (.lf 12769251767)))) (.nd 147 (.nd 146 (.lf 14195364273) (.lf 14178525626)) (.nd 148 (.lf
  13792674237) (.nd 149 (.lf 14279225792) (.lf 16074400180))))) (.nd 155 (.nd 152 (.nd 151 (.lf
  14329606601) (.lf 14346432963)) (.nd 153 (.lf 14413480396) (.nd 154 (.lf 14497391055) (.lf
  14631621074)))) (.nd 157 (.nd 156 (.lf 15302721990) (.lf 14531006939)) (.nd 158 (.lf
  14547833301) (.nd 159 (.lf 14430331358) (.lf 14648459745))))))))
def i2TwinTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 14782689764) (.lf
  15722226136)) (.nd 163 (.lf 14296199661) (.nd 164 (.lf 14396887527) (.lf 14480736758)))) (.nd
  167 (.nd 166 (.lf 14682112490) (.lf 14698902000)) (.nd 168 (.lf 14816305651) (.nd 169 (.lf
  14732481023) (.lf 14900302329))))) (.nd 175 (.nd 172 (.nd 171 (.lf 14833132034) (.lf
  14950597125)) (.nd 173 (.lf 15084827144) (.nd 174 (.lf 15806259708) (.lf 14447342097)))) (.nd
  177 (.nd 176 (.lf 14799688203) (.lf 14883537434)) (.nd 178 (.lf 14984249870) (.nd 179 (.lf
  15001039380) (.lf 15420432919)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf 15135281699) (.lf
  14850118173)) (.nd 183 (.lf 15168823846) (.nd 184 (.lf 13239468585) (.lf 15235969580)))) (.nd
  187 (.nd 186 (.lf 15403754016) (.lf 15101801013)) (.nd 188 (.lf 15152157231) (.nd 189 (.lf
  14380368446) (.lf 13071794738))))) (.nd 195 (.nd 192 (.nd 191 (.lf 15252845112) (.lf
  15319917115)) (.nd 193 (.lf 15286424135) (.nd 194 (.lf 13390647873) (.lf 15336743498)))) (.nd
  197 (.nd 196 (.lf 14598570573) (.lf 15387112016)) (.nd 198 (.lf 15907217988) (.nd 199 (.lf
  15034839641) (.lf 15454319187))))))) (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf
  15437480540) (.lf 15202624095)) (.nd 203 (.lf 13524914786) (.nd 204 (.lf 15974400598) (.lf
  15538229867)))) (.nd 207 (.nd 206 (.lf 14749749861) (.lf 15571772014)) (.nd 208 (.lf
  13944406641) (.nd 209 (.lf 15638917748) (.lf 15706038888))))) (.nd 215 (.nd 212 (.nd 211 (.lf
  15504749181) (.lf 15555105399)) (.nd 213 (.lf 14934311558) (.nd 214 (.lf 13776732794) (.lf
  15655793280)))) (.nd 217 (.nd 216 (.lf 15823528579) (.lf 14582076047)) (.nd 218 (.lf
  15756530313) (.nd 219 (.lf 15739691666) (.lf 15605498517)))))) (.nd 230 (.nd 225 (.nd 222 (.nd
  221 (.lf 14078784152) (.lf 16024953484)) (.nd 223 (.lf 15689446049) (.nd 224 (.lf 14246654619)
  (.lf 15840428708)))) (.nd 227 (.nd 226 (.lf 15051924135) (.lf 15890797226)) (.nd 228 (.lf
  16058581662) (.nd 229 (.lf 13374263987) (.lf 14095733421))))) (.nd 235 (.nd 232 (.nd 231 (.lf
  15941165750) (.lf 15353987769)) (.nd 233 (.lf 15790207676) (.nd 234 (.lf 16041878192) (.lf
  15488266949)))) (.nd 237 (.nd 236 (.lf 15857414847) (.lf 15991571144)) (.nd 238 (.lf
  13542122187) (.nd 239 (.lf 14230000334) (.lf 16092283586)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd
  245 (.nd 242 (.nd 241 (.lf 3623878836) (.lf 3070243050)) (.nd 243 (.lf 3674972364) (.nd 244 (.lf
  4580204766) (.lf 3170955462)))) (.nd 247 (.nd 246 (.lf 3372294546) (.lf 4378939584)) (.nd 248
  (.lf 3473375457) (.nd 249 (.lf 3825709380) (.lf 7097278674))))) (.nd 255 (.nd 252 (.nd 251 (.lf
  3976237368) (.lf 3272540418)) (.nd 253 (.lf 4077416700) (.nd 254 (.lf 4278755760) (.lf
  5889380598)))) (.nd 257 (.nd 256 (.lf 6090227976) (.lf 5133877518)) (.nd 258 (.lf 5185290534)
  (.nd 259 (.lf 4681089312) (.lf 4882428471)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261 (.lf
  5587083546) (.lf 4983140667)) (.nd 263 (.lf 5335474518) (.nd 264 (.lf 9211023660) (.lf
  4782453066)))) (.nd 267 (.nd 266 (.lf 5486678700) (.lf 9714291024)) (.nd 268 (.lf 4178841948)
  (.nd 269 (.lf 5788484190) (.lf 11929190754))))) (.nd 275 (.nd 272 (.nd 271 (.lf 6643888488) (.lf
  6695608704)) (.nd 273 (.lf 6191223162) (.nd 274 (.lf 6392562303) (.lf 7399207284)))) (.nd 277
  (.nd 276 (.lf 6493151637) (.lf 6845485470)) (.nd 278 (.lf 10419044742) (.nd 279 (.lf 3575230884)
  (.lf 6996505236))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf 11526488490) (.lf
  6292550070)) (.nd 283 (.lf 7298691786) (.nd 284 (.lf 11224424892) (.lf 8153850306)))) (.nd 287
  (.nd 286 (.lf 7600214580) (.lf 8205926874)) (.nd 288 (.lf 8757854700) (.nd 289 (.lf 7701357012)
  (.lf 7902696072))))) (.nd 295 (.nd 292 (.nd 291 (.lf 9815310798) (.lf 8002916847)) (.nd 293 (.lf
  8355250680) (.nd 294 (.lf 10318197216) (.lf 8810091006)))) (.nd 297 (.nd 296 (.lf 9110188560)
  (.lf 8506270332)) (.nd 298 (.lf 8607388179) (.nd 299 (.lf 8959722066) (.lf 11325321732))))))
  (.nd 310 (.nd 305 (.nd 302 (.nd 301 (.lf 9361859100) (.lf 9414254895)) (.nd 303 (.lf
  10117018152) (.nd 304 (.lf 9563308608) (.lf 7803753030)))) (.nd 307 (.nd 306 (.lf 11627262540)
  (.lf 9313555032)) (.nd 308 (.lf 10016711358) (.nd 309 (.lf 10569880164) (.lf 10622509449)))))
  (.nd 315 (.nd 312 (.nd 311 (.lf 11023049328) (.lf 10771452570)) (.nd 313 (.lf 10521293454) (.nd
  314 (.lf 10922631864) (.lf 8710017696)))) (.nd 317 (.nd 316 (.lf 11828662950) (.lf 9916723890))
  (.nd 318 (.lf 5991961284) (.nd 319 (.lf 7200142011) (.lf 11427115725))))))))
def i2TwinTree : LookupTree Nat :=
  .nd 160 i2TwinTree_c0 i2TwinTree_c1

def i2VertFaceTree_c0 : LookupTree Nat :=
  .nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 15)) (.nd 3 (.lf 30) (.nd 4 (.lf 45)
  (.lf 60)))) (.nd 7 (.nd 6 (.lf 75) (.lf 90)) (.nd 8 (.lf 105) (.nd 9 (.lf 120) (.lf 135)))))
  (.nd 15 (.nd 12 (.nd 11 (.lf 150) (.lf 165)) (.nd 13 (.lf 180) (.nd 14 (.lf 198) (.lf 216))))
  (.nd 17 (.nd 16 (.lf 234) (.lf 252)) (.nd 18 (.lf 270) (.nd 19 (.lf 288) (.lf 306)))))) (.nd 30
  (.nd 25 (.nd 22 (.nd 21 (.lf 324) (.lf 342)) (.nd 23 (.lf 360) (.nd 24 (.lf 378) (.lf 396))))
  (.nd 27 (.nd 26 (.lf 414) (.lf 432)) (.nd 28 (.lf 450) (.nd 29 (.lf 468) (.lf 486))))) (.nd 35
  (.nd 32 (.nd 31 (.lf 504) (.lf 522)) (.nd 33 (.lf 540) (.nd 34 (.lf 558) (.lf 576)))) (.nd 37
  (.nd 36 (.lf 594) (.lf 612)) (.nd 38 (.lf 630) (.nd 39 (.lf 648) (.lf 666))))))) (.nd 60 (.nd 50
  (.nd 45 (.nd 42 (.nd 41 (.lf 684) (.lf 702)) (.nd 43 (.lf 1) (.nd 44 (.lf 181) (.lf 2)))) (.nd
  47 (.nd 46 (.lf 16) (.lf 187)) (.nd 48 (.lf 17) (.nd 49 (.lf 121) (.lf 205))))) (.nd 55 (.nd 52
  (.nd 51 (.lf 122) (.lf 4)) (.nd 53 (.lf 185) (.nd 54 (.lf 136) (.lf 241)))) (.nd 57 (.nd 56 (.lf
  137) (.lf 193)) (.nd 58 (.lf 23) (.nd 59 (.lf 8) (.lf 271)))))) (.nd 70 (.nd 65 (.nd 62 (.nd 61
  (.lf 10) (.lf 61)) (.nd 63 (.lf 277) (.nd 64 (.lf 62) (.lf 76)))) (.nd 67 (.nd 66 (.lf 295) (.lf
  77)) (.nd 68 (.lf 223) (.nd 69 (.lf 124) (.lf 230))))) (.nd 75 (.nd 72 (.nd 71 (.lf 283) (.lf
  68)) (.nd 73 (.lf 239) (.nd 74 (.lf 79) (.lf 320)))) (.nd 78 (.nd 76 (.lf 247) (.nd 77 (.lf 143)
  (.lf 26))) (.nd 79 (.lf 361) (.nd 80 (.lf 19) (.lf 106)))))))
def i2VertFaceTree_c1 : LookupTree Nat :=
  .nd 121 (.nd 101 (.nd 91 (.nd 86 (.nd 83 (.nd 82 (.lf 367) (.lf 107)) (.nd 84 (.lf 91) (.nd 85
  (.lf 385) (.lf 92)))) (.nd 88 (.nd 87 (.lf 203) (.lf 94)) (.nd 89 (.lf 410) (.nd 90 (.lf 211)
  (.lf 128))))) (.nd 96 (.nd 93 (.nd 92 (.lf 265) (.lf 139)) (.nd 94 (.lf 257) (.nd 95 (.lf 373)
  (.lf 113)))) (.nd 98 (.nd 97 (.lf 31) (.lf 451)) (.nd 99 (.lf 32) (.nd 100 (.lf 151) (.lf
  457)))))) (.nd 111 (.nd 106 (.nd 103 (.nd 102 (.lf 152) (.lf 46)) (.nd 104 (.lf 475) (.nd 105
  (.lf 47) (.lf 493)))) (.nd 108 (.nd 107 (.lf 38) (.lf 49)) (.nd 109 (.lf 500) (.nd 110 (.lf 166)
  (.lf 511))))) (.nd 116 (.nd 113 (.nd 112 (.lf 167) (.lf 41)) (.nd 114 (.lf 541) (.nd 115 (.lf
  34) (.lf 301)))) (.nd 118 (.nd 117 (.lf 83) (.lf 64)) (.nd 119 (.lf 293) (.nd 120 (.lf 455) (.lf
  71))))))) (.nd 141 (.nd 131 (.nd 126 (.nd 123 (.nd 122 (.lf 572) (.lf 463)) (.nd 124 (.lf 158)
  (.nd 125 (.lf 529) (.lf 169)))) (.nd 128 (.nd 127 (.lf 536) (.lf 553)) (.nd 129 (.lf 85) (.nd
  130 (.lf 53) (.lf 613))))) (.nd 136 (.nd 133 (.nd 132 (.lf 55) (.lf 391)) (.nd 134 (.lf 98) (.nd
  135 (.lf 109) (.lf 383)))) (.nd 138 (.nd 137 (.lf 481) (.lf 154)) (.nd 139 (.lf 473) (.nd 140
  (.lf 625) (.lf 100)))))) (.nd 151 (.nd 146 (.nd 143 (.nd 142 (.lf 509) (.lf 116)) (.nd 144 (.lf
  644) (.nd 145 (.lf 517) (.lf 173)))) (.nd 148 (.nd 147 (.lf 337) (.lf 130)) (.nd 149 (.lf 329)
  (.nd 150 (.lf 589) (.lf 161))))) (.nd 156 (.nd 153 (.nd 152 (.lf 347) (.lf 175)) (.nd 154 (.lf
  599) (.nd 155 (.lf 355) (.lf 146)))) (.nd 159 (.nd 157 (.lf 419) (.nd 158 (.lf 653) (.lf 427)))
  (.nd 160 (.lf 445) (.nd 161 (.lf 437) (.lf 679)))))))
def i2VertFaceTree : LookupTree Nat :=
  .nd 81 i2VertFaceTree_c0 i2VertFaceTree_c1

def i2FaceOrbTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 9)) (.nd 3 (.lf 60) (.nd 4 (.lf
  147) (.lf 324)))) (.nd 7 (.nd 6 (.lf 225) (.lf 48)) (.nd 8 (.lf 309) (.nd 9 (.lf 123) (.lf
  81))))) (.nd 15 (.nd 12 (.nd 11 (.lf 192) (.lf 135)) (.nd 13 (.lf 354) (.nd 14 (.lf 288) (.lf
  447)))) (.nd 17 (.nd 16 (.lf 432) (.lf 552)) (.nd 18 (.lf 438) (.nd 19 (.lf 651) (.lf 684))))))
  (.nd 30 (.nd 25 (.nd 22 (.nd 21 (.lf 12) (.lf 27)) (.nd 23 (.lf 150) (.nd 24 (.lf 372) (.lf
  267)))) (.nd 27 (.nd 26 (.lf 39) (.lf 126)) (.nd 28 (.lf 66) (.nd 29 (.lf 189) (.lf 261)))))
  (.nd 35 (.nd 32 (.nd 31 (.lf 168) (.lf 105)) (.nd 33 (.lf 501) (.nd 34 (.lf 282) (.lf 387))))
  (.nd 37 (.nd 36 (.lf 351) (.lf 540)) (.nd 38 (.lf 234) (.nd 39 (.lf 396) (.lf 612))))))) (.nd 60
  (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 156) (.lf 18)) (.nd 43 (.lf 513) (.nd 44 (.lf 33) (.lf
  75)))) (.nd 47 (.nd 46 (.lf 231) (.lf 522)) (.nd 48 (.lf 57) (.nd 49 (.lf 84) (.lf 174))))) (.nd
  55 (.nd 52 (.nd 51 (.lf 360) (.lf 198)) (.nd 53 (.lf 276) (.nd 54 (.lf 99) (.lf 141)))) (.nd 57
  (.nd 56 (.lf 621) (.lf 450)) (.nd 58 (.lf 405) (.nd 59 (.lf 216) (.lf 300)))))) (.nd 70 (.nd 65
  (.nd 62 (.nd 61 (.lf 720) (.lf 729)) (.nd 63 (.lf 1440) (.nd 64 (.lf 945) (.lf 1056)))) (.nd 67
  (.nd 66 (.lf 1449) (.lf 1038)) (.nd 68 (.lf 1143) (.nd 69 (.lf 1758) (.lf 1389))))) (.nd 75 (.nd
  72 (.nd 71 (.lf 1302) (.lf 1863)) (.nd 73 (.lf 813) (.nd 74 (.lf 1533) (.lf 780)))) (.nd 77 (.nd
  76 (.lf 876) (.lf 933)) (.nd 78 (.lf 1500) (.nd 79 (.lf 834) (.lf 867)))))))) (.nd 120 (.nd 100
  (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 1554) (.lf 951)) (.nd 83 (.lf 1062) (.nd 84 (.lf 1587) (.lf
  1248)))) (.nd 87 (.nd 86 (.lf 1359) (.lf 1749)) (.nd 88 (.lf 1029) (.nd 89 (.lf 1128) (.lf
  1848))))) (.nd 95 (.nd 92 (.nd 91 (.lf 1044) (.lf 1149)) (.nd 93 (.lf 1647) (.nd 94 (.lf 927)
  (.lf 870)))) (.nd 97 (.nd 96 (.lf 1590) (.lf 732)) (.nd 98 (.lf 747) (.nd 99 (.lf 1452) (.lf
  759)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf 786) (.lf 1467)) (.nd 103 (.lf 1299) (.nd 104
  (.lf 1854) (.lf 1380)))) (.nd 107 (.nd 106 (.lf 1134) (.lf 1035)) (.nd 108 (.lf 1755) (.nd 109
  (.lf 738) (.lf 753))))) (.nd 115 (.nd 112 (.nd 111 (.lf 1458) (.lf 993)) (.nd 113 (.lf 1092)
  (.nd 114 (.lf 1473) (.lf 846)))) (.nd 117 (.nd 116 (.lf 909) (.lf 1497)) (.nd 118 (.lf 777) (.nd
  119 (.lf 804) (.lf 1524))))))) (.nd 140 (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 900) (.lf 843))
  (.nd 123 (.lf 1620) (.nd 124 (.lf 1071) (.lf 954)))) (.nd 127 (.nd 126 (.lf 1563) (.lf 1392))
  (.nd 128 (.lf 1437) (.nd 129 (.lf 1905) (.lf 1185))))) (.nd 135 (.nd 132 (.nd 131 (.lf 1326)
  (.lf 2046)) (.nd 133 (.lf 801) (.nd 134 (.lf 1521) (.lf 768)))) (.nd 137 (.nd 136 (.lf 888) (.lf
  825)) (.nd 138 (.lf 1488) (.nd 139 (.lf 1266) (.lf 1293)))))) (.nd 150 (.nd 145 (.nd 142 (.nd
  141 (.lf 1953) (.lf 1233)) (.nd 143 (.lf 1206) (.nd 144 (.lf 1926) (.lf 1242)))) (.nd 147 (.nd
  146 (.lf 1353) (.lf 1737)) (.nd 148 (.lf 1017) (.nd 149 (.lf 1116) (.lf 1836))))) (.nd 155 (.nd
  152 (.nd 151 (.lf 912) (.lf 855)) (.nd 153 (.lf 1632) (.nd 154 (.lf 1101) (.lf 996)))) (.nd 157
  (.nd 156 (.lf 1575) (.lf 1080)) (.nd 158 (.lf 969) (.nd 159 (.lf 1800) (.lf 1317))))))))
def i2FaceOrbTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 1158) (.lf 1689)) (.nd 163
  (.lf 963) (.nd 164 (.lf 1683) (.lf 1074)))) (.nd 167 (.nd 166 (.lf 1152) (.lf 1311)) (.nd 168
  (.lf 1794) (.nd 169 (.lf 1272) (.lf 1371))))) (.nd 175 (.nd 172 (.nd 171 (.lf 1992) (.lf 1341))
  (.nd 173 (.lf 1194) (.nd 174 (.lf 1914) (.lf 1113)))) (.nd 177 (.nd 176 (.lf 1833) (.lf 1008))
  (.nd 178 (.lf 1344) (.nd 179 (.lf 1239) (.lf 1728)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf
  1398) (.lf 1413)) (.nd 183 (.lf 1923) (.nd 184 (.lf 1203) (.lf 1224)))) (.nd 187 (.nd 186 (.lf
  1944) (.lf 1167)) (.nd 188 (.lf 1692) (.nd 189 (.lf 1176) (.lf 972))))) (.nd 195 (.nd 192 (.nd
  191 (.lf 987) (.lf 1707)) (.nd 193 (.lf 1212) (.nd 194 (.lf 1281) (.lf 1932)))) (.nd 197 (.nd
  196 (.lf 1287) (.lf 1374)) (.nd 198 (.lf 2001) (.nd 199 (.lf 1170) (.lf 1323))))))) (.nd 220
  (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf 1701) (.lf 981)) (.nd 203 (.lf 1086) (.nd 204 (.lf
  1806) (.lf 1404)))) (.nd 207 (.nd 206 (.lf 1425) (.lf 1941)) (.nd 208 (.lf 1221) (.nd 209 (.lf
  1254) (.lf 1974))))) (.nd 215 (.nd 212 (.nd 211 (.lf 1431) (.lf 1980)) (.nd 213 (.lf 1416) (.nd
  214 (.lf 1260) (.lf 1365)))) (.nd 217 (.nd 216 (.lf 2085) (.lf 918)) (.nd 218 (.lf 861) (.nd 219
  (.lf 1638) (.lf 1107)))))) (.nd 230 (.nd 225 (.nd 222 (.nd 221 (.lf 1002) (.lf 1581)) (.nd 223
  (.lf 1332) (.nd 224 (.lf 1191) (.lf 1845)))) (.nd 227 (.nd 226 (.lf 1125) (.lf 1020)) (.nd 228
  (.lf 1740) (.nd 229 (.lf 762) (.lf 795))))) (.nd 235 (.nd 232 (.nd 231 (.lf 1482) (.lf 819))
  (.nd 233 (.lf 882) (.nd 234 (.lf 1515) (.lf 936)))) (.nd 237 (.nd 236 (.lf 1053) (.lf 1551))
  (.nd 238 (.lf 831) (.nd 239 (.lf 894) (.lf 1614)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd
  242 (.nd 241 (.lf 2160) (.lf 2170)) (.nd 243 (.lf 2880) (.nd 244 (.lf 2220) (.lf 2386)))) (.nd
  247 (.nd 246 (.lf 2208) (.lf 2470)) (.nd 248 (.lf 2316) (.nd 249 (.lf 2178) (.lf 2674))))) (.nd
  255 (.nd 252 (.nd 251 (.lf 2308) (.lf 2891)) (.nd 253 (.lf 2392) (.nd 254 (.lf 2682) (.lf
  2218)))) (.nd 257 (.nd 256 (.lf 2284) (.lf 2484)) (.nd 258 (.lf 2894) (.nd 259 (.lf 2172) (.lf
  2188)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261 (.lf 2310) (.lf 2200)) (.nd 263 (.lf 2286) (.nd
  264 (.lf 2226) (.lf 2900)))) (.nd 267 (.nd 266 (.lf 2194) (.lf 2532)) (.nd 268 (.lf 2937) (.nd
  269 (.lf 2350) (.lf 2244))))) (.nd 275 (.nd 272 (.nd 271 (.lf 2242) (.lf 2963)) (.nd 273 (.lf
  2512) (.nd 274 (.lf 2700) (.lf 2394)))) (.nd 277 (.nd 276 (.lf 2328) (.lf 2266)) (.nd 278 (.lf
  2662) (.nd 279 (.lf 2928) (.lf 2442))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf
  2236) (.lf 3005)) (.nd 283 (.lf 2334) (.nd 284 (.lf 2556) (.lf 2352)))) (.nd 287 (.nd 286 (.lf
  2296) (.lf 3072)) (.nd 288 (.lf 2514) (.nd 289 (.lf 2520) (.lf 2358))))) (.nd 295 (.nd 292 (.nd
  291 (.lf 2436) (.lf 2592)) (.nd 293 (.lf 2712) (.nd 294 (.lf 2598) (.lf 3234)))) (.nd 297 (.nd
  296 (.lf 2448) (.lf 2812)) (.nd 298 (.lf 2782) (.nd 299 (.lf 2610) (.lf 2566)))))) (.nd 310 (.nd
  305 (.nd 302 (.nd 301 (.lf 2608) (.lf 2907)) (.nd 303 (.lf 2422) (.nd 304 (.lf 2428) (.lf
  3017)))) (.nd 307 (.nd 306 (.lf 2260) (.lf 3141)) (.nd 308 (.lf 2376) (.nd 309 (.lf 2844) (.lf
  3382))))) (.nd 315 (.nd 312 (.nd 311 (.lf 2548) (.lf 2772)) (.nd 313 (.lf 3080) (.nd 314 (.lf
  2302) (.lf 3285)))) (.nd 317 (.nd 316 (.lf 2460) (.lf 2914)) (.nd 318 (.lf 2965) (.nd 319 (.lf
  2955) (.lf 3056))))))))
def i2FaceOrbTree : LookupTree Nat :=
  .nd 160 i2FaceOrbTree_c0 i2FaceOrbTree_c1

def i2FaceRep (o : Fin 5) : Fin 320 :=
  match o.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨60, by decide⟩
  | 2 => ⟨62, by decide⟩
  | 3 => ⟨240, by decide⟩
  | _ => ⟨242, by decide⟩

def i2AxisVert (k : Fin 6) : Fin 162 :=
  match k.1 with
  | 0 => ⟨40, by decide⟩
  | 1 => ⟨41, by decide⟩
  | 2 => ⟨18, by decide⟩
  | 3 => ⟨23, by decide⟩
  | 4 => ⟨12, by decide⟩
  | _ => ⟨29, by decide⟩

def i2FaceEdgeMap (o : Fin 5) (s : Fin 3) : Fin 6 × Fin 120 × Bool :=
  match o.1, s.1 with
  | 0, 0 => (⟨4, by decide⟩, ⟨0, by decide⟩, false)
  | 0, 1 => (⟨0, by decide⟩, ⟨10, by decide⟩, true)
  | 0, 2 => (⟨0, by decide⟩, ⟨0, by decide⟩, false)
  | 1, 0 => (⟨3, by decide⟩, ⟨0, by decide⟩, true)
  | 1, 1 => (⟨1, by decide⟩, ⟨0, by decide⟩, true)
  | 1, 2 => (⟨2, by decide⟩, ⟨0, by decide⟩, false)
  | 2, 0 => (⟨5, by decide⟩, ⟨0, by decide⟩, true)
  | 2, 1 => (⟨2, by decide⟩, ⟨0, by decide⟩, true)
  | 2, 2 => (⟨2, by decide⟩, ⟨37, by decide⟩, false)
  | 3, 0 => (⟨3, by decide⟩, ⟨15, by decide⟩, true)
  | 3, 1 => (⟨4, by decide⟩, ⟨0, by decide⟩, true)
  | 3, 2 => (⟨3, by decide⟩, ⟨0, by decide⟩, false)
  | 4, 0 => (⟨5, by decide⟩, ⟨15, by decide⟩, true)
  | 4, 1 => (⟨5, by decide⟩, ⟨0, by decide⟩, false)
  | _, _ => (⟨5, by decide⟩, ⟨53, by decide⟩, false)

def i2OrbSpec (o : Fin 4) : VecSpec 6 :=
  match o.1 with
  | 0 =>
      [(⟨0, by decide⟩, vec3Q5 (0, 0) (2, 0) (1, 1))]
  | 1 =>
      [(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))]
  | 2 =>
      [(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | _ =>
      [(⟨4, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨5, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]

def i2EdgeRep (e : Fin 6) : Fin 162 × Fin 162 :=
  match e.1 with
  | 0 => (⟨0, by decide⟩, ⟨42, by decide⟩)
  | 1 => (⟨12, by decide⟩, ⟨42, by decide⟩)
  | 2 => (⟨12, by decide⟩, ⟨43, by decide⟩)
  | 3 => (⟨42, by decide⟩, ⟨43, by decide⟩)
  | 4 => (⟨42, by decide⟩, ⟨44, by decide⟩)
  | _ => (⟨43, by decide⟩, ⟨46, by decide⟩)

def i2EdgeSpecs (e : Fin 6) : EdgeSpec 6 :=
  match e.1 with
  | 0 =>
      ([(⟨0, by decide⟩, vec3Q5 (0, 0) (2, 0) (1, 1))],
       [(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 1 =>
      ([(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 2 =>
      ([(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
       0))])
  | 3 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
       0))])
  | 4 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨2, by decide⟩, vec3Q5 (-1, -1) (2, 0) (-1, 1)), (⟨3, by decide⟩, vec3Q5 (2, 0) (-1, 1)
       (1, 1))])
  | _ =>
      ([(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
      0))],
       [(⟨4, by decide⟩, vec3Q5 (2, 0) (-1, 1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (-1, -1)
       (2, 0))])

def i2ZHatInt (o : Fin 5) : Fin 3 → ℤ :=
  match o.1 with
  | 0 => vec3Z (5920) (27114) (59370)
  | 1 => vec3Z (6064) (9856) (64506)
  | 2 => vec3Z (11841) (0) (64457)
  | 3 => vec3Z (11288) (19725) (61469)
  | _ => vec3Z (23385) (0) (61222)

def i2XHatTree : LookupTree ℤ :=
  .nd 3 (.nd 1 (.lf 1620149449952549778790628253541531257803221876668142454) (.nd 2 (.lf
  1551605358881244899805225160715459069148784472777438858) (.lf
  462553300319850214475689275120875755397611531438165041))) (.nd 4 (.lf
  1478330476647627290622941645589060885453758520881069992) (.nd 5 (.lf
  1325575167286397643679782867674028491399290690658088334) (.lf
  806438896249167012007828795710687038607990587593425971)))

def i2AMatTree : LookupTree ℤ :=
  .nd 18 (.nd 9 (.nd 4 (.nd 2 (.nd 1 (.lf 4854277611723649865251701799618434021141) (.lf
  533967757790068552765213120024487955995)) (.nd 3 (.lf
  (-478425198532183215153972569262804503430)) (.lf 271942180709443958571072325278692212966))) (.nd
  6 (.nd 5 (.lf (-1925391153927344687814433350389631601819)) (.lf
  117342066714942324954367534026967180150)) (.nd 7 (.lf 0) (.nd 8 (.lf
  954310604545045410139476514191019826599) (.lf 2576560452014932165159561043896631436215))))) (.nd
  13 (.nd 11 (.nd 10 (.lf (-1464545492587630727460580316167173089298)) (.lf
  285217462743254662862627089476427782962)) (.nd 12 (.lf
  (-631946079309783818635070611902223242171)) (.lf 0))) (.nd 15 (.nd 14 (.lf
  (-10686256210029823644906464338326170743387)) (.lf 9574687187122863865958939640326996426808))
  (.nd 16 (.lf (-5442358222905792287676718117173730369190)) (.nd 17 (.lf
  9604322428196299013049780329221438167559) (.lf (-2348357875239501736619803184973641874869)))))))
  (.nd 27 (.nd 22 (.nd 20 (.nd 19 (.lf 0) (.lf 4364606436846552516028832057512463631380)) (.nd 21
  (.lf (-3910606343921079817119043355207449693257)) (.lf
  2222831950166492661365411895564828524292))) (.nd 24 (.nd 23 (.lf
  (-1786449527841903791654404090810097692843)) (.lf 959143941230753760917607594321876463660)) (.nd
  25 (.lf 0) (.nd 26 (.lf 2746402871043330282500917047072145342889) (.lf
  (-2460725988899215587287766982689479329389)))))) (.nd 31 (.nd 29 (.nd 28 (.lf
  (-4214803782395126736621543711253481203530)) (.lf 820825059282671204725953641175732911384)) (.nd
  30 (.lf 4584106207725041144014370727970183397101) (.lf 0))) (.nd 33 (.nd 32 (.lf
  (-6305818175245331685159713817021378782291)) (.lf 5649896025343327845747985680172360595056))
  (.nd 34 (.lf 9677307934805403003493152249755993585830) (.nd 35 (.lf
  (-1884637404109323431155615093167175004005)) (.lf
  (-6268070996137933282590743908954111158188)))))))

def i2FTab (k : Fin 6) : DI :=
  match k.1 with
  | 0 =>
    ⟨(-10), 9⟩
  | 1 =>
    ⟨(-4), 5⟩
  | 2 =>
    ⟨(-13), 14⟩
  | 3 =>
    ⟨(-17), 17⟩
  | 4 =>
    ⟨(-19), 17⟩
  | _ =>
    ⟨(-28), 28⟩

def i2JTab_e0 (j : Fin 6) : DI :=
  match j.1 with
  | 0 =>
    ⟨23853619116810442995474922343766304086, 23853619116810442995474922343766304128⟩
  | 2 =>
    ⟨7784152889451069275851480876810492844, 7784152889451069275851480876810492866⟩
  | 3 =>
    ⟨16140375921416255944789942637422715786, 16140375921416255944789942637422715832⟩
  | _ => DI.zero
def i2JTab_e1 (j : Fin 6) : DI :=
  match j.1 with
  | 1 =>
    ⟨30232955502931338680823573054065676782, 30232955502931338680823573054065676806⟩
  | 2 =>
    ⟨5154881608852779140263791910577559948, 5154881608852779140263791910577559956⟩
  | 3 =>
    ⟨32540584552983635361248955287293586588, 32540584552983635361248955287293586612⟩
  | _ => DI.zero
def i2JTab_e2 (j : Fin 6) : DI :=
  match j.1 with
  | 1 =>
    ⟨33742836938345772059768620041009551460, 33742836938345772059768620041009551514⟩
  | 4 =>
    ⟨28763707050497533197519024989894498258, 28763707050497533197519024989894498302⟩
  | 5 =>
    ⟨17634170801112121942662729187188109808, 17634170801112121942662729187188109849⟩
  | _ => DI.zero
def i2JTab_e3 (j : Fin 6) : DI :=
  match j.1 with
  | 2 =>
    ⟨7670356395727883314357516011190716758, 7670356395727883314357516011190716792⟩
  | 3 =>
    ⟨31759691613576900734890118264962249414, 31759691613576900734890118264962249472⟩
  | 4 =>
    ⟨23656565410384297979559832056668122294, 23656565410384297979559832056668122349⟩
  | 5 =>
    ⟨19287206919705095385108834146854008619, 19287206919705095385108834146854008674⟩
  | _ => DI.zero
def i2JTab_e4 (j : Fin 6) : DI :=
  match j.1 with
  | 2 =>
    ⟨22138292798311049258771043228580344287, 22138292798311049258771043228580344360⟩
  | 3 =>
    ⟨54203161801304769289122152120230430146, 54203161801304769289122152120230430257⟩
  | _ => DI.zero
def i2JTab_e5 (j : Fin 6) : DI :=
  match j.1 with
  | 4 =>
    ⟨62450444887444423493290383999282183710, 62450444887444423493290383999282183882⟩
  | 5 =>
    ⟨27199338193752751597518294805065154594, 27199338193752751597518294805065154752⟩
  | _ => DI.zero
def i2JTabTree : LookupTree (Fin 6 → DI) :=
  .nd 3 (.nd 1 (.lf i2JTab_e0) (.nd 2 (.lf i2JTab_e1) (.lf i2JTab_e2))) (.nd 4 (.lf i2JTab_e3)
  (.nd 5 (.lf i2JTab_e4) (.lf i2JTab_e5)))
def i2JTab (k j : Fin 6) : DI := (i2JTabTree.get k.1) j

def i2HTab_e0 (j q : Fin 6) : DI :=
  match j.1 with
  | 0 =>
    match q.1 with
    | 0 => ⟨(-28447356), (-28447324)⟩
    | 2 => ⟨3108428, 3108450⟩
    | 3 => ⟨35593850, 35593896⟩
    | _ => DI.zero
  | 2 =>
    match q.1 with
    | 0 => ⟨3108428, 3108450⟩
    | 2 => ⟨(-9008660), (-9008642)⟩
    | 3 => ⟨(-15170130), (-15170124)⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 0 => ⟨35593850, 35593896⟩
    | 2 => ⟨(-15170130), (-15170124)⟩
    | 3 => ⟨(-24178790), (-24178766)⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTab_e1 (j q : Fin 6) : DI :=
  match j.1 with
  | 1 =>
    match q.1 with
    | 1 => ⟨(-30497584), (-30497568)⟩
    | 2 => ⟨20508050, 20508058⟩
    | 3 => ⟨33554422, 33554444⟩
    | _ => DI.zero
  | 2 =>
    match q.1 with
    | 1 => ⟨20508050, 20508058⟩
    | 2 => ⟨842044, 842050⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 1 => ⟨33554422, 33554444⟩
    | 3 => ⟨(-33554438), (-33554426)⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTab_e2 (j q : Fin 6) : DI :=
  match j.1 with
  | 1 =>
    match q.1 with
    | 1 => ⟨(-30268324), (-30268288)⟩
    | 4 => ⟨32988024, 32988092⟩
    | 5 => ⟨19819692, 19819746⟩
    | _ => DI.zero
  | 4 =>
    match q.1 with
    | 1 => ⟨32988024, 32988092⟩
    | 4 => ⟨(-21670756), (-21670724)⟩
    | 5 => ⟨(-13913680), (-13913654)⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 1 => ⟨19819692, 19819746⟩
    | 4 => ⟨(-13913680), (-13913654)⟩
    | 5 => ⟨(-7757086), (-7757060)⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTab_e3 (j q : Fin 6) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-12), 14⟩
    | 3 => ⟨(-5118874), (-5118862)⟩
    | 4 => ⟨13625756, 13625792⟩
    | 5 => ⟨7429694, 7429738⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-5118874), (-5118862)⟩
    | 3 => ⟨(-30268324), (-30268288)⟩
    | 4 => ⟨34427532, 34427602⟩
    | 5 => ⟨10984232, 10984290⟩
    | _ => DI.zero
  | 4 =>
    match q.1 with
    | 2 => ⟨13625756, 13625792⟩
    | 3 => ⟨34427532, 34427602⟩
    | 4 => ⟨(-15116832), (-15116796)⟩
    | 5 => ⟨(-16751238), (-16751208)⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 2 => ⟨7429694, 7429738⟩
    | 3 => ⟨10984232, 10984290⟩
    | 4 => ⟨(-16751238), (-16751208)⟩
    | 5 => ⟨(-16983928), (-16983892)⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTab_e4 (j q : Fin 6) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-12651716), (-12651598)⟩
    | 3 => ⟨(-13124962), (-13124830)⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-13124962), (-13124830)⟩
    | 3 => ⟨25073606, 25073814⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTab_e5 (j q : Fin 6) : DI :=
  match j.1 with
  | 4 =>
    match q.1 with
    | 4 => ⟨(-20975152), (-20974748)⟩
    | 5 => ⟨27056356, 27056640⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 4 => ⟨27056356, 27056640⟩
    | 5 => ⟨28555068, 28555308⟩
    | _ => DI.zero
  | _ => DI.zero
def i2HTabTree : LookupTree (Fin 6 → Fin 6 → DI) :=
  .nd 3 (.nd 1 (.lf i2HTab_e0) (.nd 2 (.lf i2HTab_e1) (.lf i2HTab_e2))) (.nd 4 (.lf i2HTab_e3)
  (.nd 5 (.lf i2HTab_e4) (.lf i2HTab_e5)))
def i2HTab (k j q : Fin 6) : DI := (i2HTabTree.get k.1) j q

def i2VertGeoTree_c0 : LookupTree Vec3DI :=
  .nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf (⟨0, 0⟩,⟨2270312935, 2270312937⟩,⟨3673443493,
  3673443498⟩)) (.lf (⟨(-3), 2⟩,⟨(-2270312939), (-2270312932)⟩,⟨3673443492, 3673443498⟩))) (.nd 3
  (.lf (⟨(-3), 3⟩,⟨2270312933, 2270312938⟩,⟨(-3673443499), (-3673443492)⟩)) (.nd 4 (.lf (⟨0,
  0⟩,⟨(-2270312937), (-2270312935)⟩,⟨(-3673443498), (-3673443493)⟩)) (.lf (⟨2270312935,
  2270312937⟩,⟨3673443493, 3673443498⟩,⟨0, 0⟩))))) (.nd 7 (.nd 6 (.lf (⟨(-2270312937),
  (-2270312935)⟩,⟨3673443493, 3673443498⟩,⟨0, 0⟩)) (.lf (⟨2270312933, 2270312938⟩,⟨(-3673443499),
  (-3673443492)⟩,⟨(-3), 3⟩))) (.nd 8 (.lf (⟨(-2270312938), (-2270312933)⟩,⟨(-3673443499),
  (-3673443492)⟩,⟨(-3), 3⟩)) (.nd 9 (.lf (⟨3673443492, 3673443499⟩,⟨(-3), 3⟩,⟨2270312933,
  2270312938⟩)) (.lf (⟨(-3673443499), (-3673443492)⟩,⟨(-3), 3⟩,⟨2270312933, 2270312938⟩)))))) (.nd
  15 (.nd 12 (.nd 11 (.lf (⟨3673443493, 3673443498⟩,⟨0, 0⟩,⟨(-2270312937), (-2270312935)⟩)) (.lf
  (⟨(-3673443498), (-3673443493)⟩,⟨0, 0⟩,⟨(-2270312937), (-2270312935)⟩))) (.nd 13 (.lf (⟨0,
  0⟩,⟨0, 0⟩,⟨4348524412, 4348524415⟩)) (.nd 14 (.lf (⟨2174262206, 2174262208⟩,⟨(-1343767945),
  (-1343767943)⟩,⟨3518030149, 3518030153⟩)) (.lf (⟨2174262206, 2174262208⟩,⟨1343767943,
  1343767945⟩,⟨3518030149, 3518030153⟩))))) (.nd 17 (.nd 16 (.lf (⟨(-2174262208),
  (-2174262206)⟩,⟨1343767943, 1343767945⟩,⟨3518030149, 3518030153⟩)) (.lf (⟨(-2174262208),
  (-2174262206)⟩,⟨(-1343767945), (-1343767943)⟩,⟨3518030149, 3518030153⟩))) (.nd 18 (.lf
  (⟨1343767943, 1343767945⟩,⟨3518030149, 3518030153⟩,⟨2174262206, 2174262208⟩)) (.nd 19 (.lf (⟨0,
  0⟩,⟨4348524412, 4348524415⟩,⟨0, 0⟩)) (.lf (⟨(-1343767945), (-1343767943)⟩,⟨3518030149,
  3518030153⟩,⟨2174262206, 2174262208⟩))))))) (.nd 30 (.nd 25 (.nd 22 (.nd 21 (.lf (⟨3518030149,
  3518030153⟩,⟨2174262206, 2174262208⟩,⟨1343767943, 1343767945⟩)) (.lf (⟨(-3518030153),
  (-3518030149)⟩,⟨2174262206, 2174262208⟩,⟨1343767943, 1343767945⟩))) (.nd 23 (.lf
  (⟨(-1343767945), (-1343767943)⟩,⟨(-3518030153), (-3518030149)⟩,⟨2174262206, 2174262208⟩)) (.nd
  24 (.lf (⟨0, 0⟩,⟨(-4348524415), (-4348524412)⟩,⟨0, 0⟩)) (.lf (⟨1343767943,
  1343767945⟩,⟨(-3518030153), (-3518030149)⟩,⟨2174262206, 2174262208⟩))))) (.nd 27 (.nd 26 (.lf
  (⟨3518030149, 3518030153⟩,⟨(-2174262208), (-2174262206)⟩,⟨1343767943, 1343767945⟩)) (.lf
  (⟨(-3518030153), (-3518030149)⟩,⟨(-2174262208), (-2174262206)⟩,⟨1343767943, 1343767945⟩))) (.nd
  28 (.lf (⟨2174262206, 2174262208⟩,⟨1343767943, 1343767945⟩,⟨(-3518030153), (-3518030149)⟩)) (.nd
  29 (.lf (⟨2174262206, 2174262208⟩,⟨(-1343767945), (-1343767943)⟩,⟨(-3518030153),
  (-3518030149)⟩)) (.lf (⟨0, 0⟩,⟨0, 0⟩,⟨(-4348524415), (-4348524412)⟩)))))) (.nd 35 (.nd 32 (.nd
  31 (.lf (⟨(-2174262208), (-2174262206)⟩,⟨(-1343767945), (-1343767943)⟩,⟨(-3518030153),
  (-3518030149)⟩)) (.lf (⟨(-2174262208), (-2174262206)⟩,⟨1343767943, 1343767945⟩,⟨(-3518030153),
  (-3518030149)⟩))) (.nd 33 (.lf (⟨(-1343767945), (-1343767943)⟩,⟨3518030149,
  3518030153⟩,⟨(-2174262208), (-2174262206)⟩)) (.nd 34 (.lf (⟨1343767943, 1343767945⟩,⟨3518030149,
  3518030153⟩,⟨(-2174262208), (-2174262206)⟩)) (.lf (⟨3518030149, 3518030153⟩,⟨2174262206,
  2174262208⟩,⟨(-1343767945), (-1343767943)⟩))))) (.nd 37 (.nd 36 (.lf (⟨(-3518030153),
  (-3518030149)⟩,⟨2174262206, 2174262208⟩,⟨(-1343767945), (-1343767943)⟩)) (.lf (⟨1343767943,
  1343767945⟩,⟨(-3518030153), (-3518030149)⟩,⟨(-2174262208), (-2174262206)⟩))) (.nd 38 (.lf
  (⟨(-1343767945), (-1343767943)⟩,⟨(-3518030153), (-3518030149)⟩,⟨(-2174262208), (-2174262206)⟩))
  (.nd 39 (.lf (⟨3518030149, 3518030153⟩,⟨(-2174262208), (-2174262206)⟩,⟨(-1343767945),
  (-1343767943)⟩)) (.lf (⟨(-3518030153), (-3518030149)⟩,⟨(-2174262208),
  (-2174262206)⟩,⟨(-1343767945), (-1343767943)⟩)))))))
def i2VertGeoTree_c1 : LookupTree Vec3DI :=
  .nd 60 (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf (⟨4348524412, 4348524415⟩,⟨0, 0⟩,⟨0, 0⟩)) (.lf
  (⟨(-4348524415), (-4348524412)⟩,⟨0, 0⟩,⟨0, 0⟩))) (.nd 43 (.lf (⟨0, 0⟩,⟨1296350457,
  1296350460⟩,⟨4143164452, 4143164455⟩)) (.nd 44 (.lf (⟨1159109974, 1159109978⟩,⟨680463575,
  680463582⟩,⟨4135602509, 4135602515⟩)) (.lf (⟨1022812673, 1022812678⟩,⟨1928483453,
  1928483458⟩,⟨3752484772, 3752484778⟩))))) (.nd 47 (.nd 46 (.lf (⟨1022812673,
  1022812678⟩,⟨(-1928483458), (-1928483453)⟩,⟨3752484772, 3752484778⟩)) (.lf (⟨1159109974,
  1159109978⟩,⟨(-680463582), (-680463575)⟩,⟨4135602509, 4135602515⟩))) (.nd 48 (.lf (⟨0,
  0⟩,⟨(-1296350460), (-1296350457)⟩,⟨4143164452, 4143164455⟩)) (.nd 49 (.lf (⟨3120351776,
  3120351781⟩,⟨632132995, 632133000⟩,⟨2951296128, 2951296134⟩)) (.lf (⟨2260123172, 2260123175⟩,⟨0,
  0⟩,⟨3715052891, 3715052894⟩)))))) (.nd 55 (.nd 52 (.nd 51 (.lf (⟨3120351776,
  3120351781⟩,⟨(-632133000), (-632132995)⟩,⟨2951296128, 2951296134⟩)) (.lf (⟨(-1022812678),
  (-1022812673)⟩,⟨1928483453, 1928483458⟩,⟨3752484772, 3752484778⟩))) (.nd 53 (.lf
  (⟨(-1159109978), (-1159109974)⟩,⟨680463575, 680463582⟩,⟨4135602509, 4135602515⟩)) (.nd 54 (.lf
  (⟨(-3120351781), (-3120351776)⟩,⟨(-632133000), (-632132995)⟩,⟨2951296128, 2951296134⟩)) (.lf
  (⟨(-2260123175), (-2260123172)⟩,⟨0, 0⟩,⟨3715052891, 3715052894⟩))))) (.nd 57 (.nd 56 (.lf
  (⟨(-3120351781), (-3120351776)⟩,⟨632132995, 632133000⟩,⟨2951296128, 2951296134⟩)) (.lf
  (⟨(-1159109978), (-1159109974)⟩,⟨(-680463582), (-680463575)⟩,⟨4135602509, 4135602515⟩))) (.nd 58
  (.lf (⟨(-1022812678), (-1022812673)⟩,⟨(-1928483458), (-1928483453)⟩,⟨3752484772, 3752484778⟩))
  (.nd 59 (.lf (⟨632132995, 632133000⟩,⟨2951296128, 2951296134⟩,⟨3120351776, 3120351781⟩)) (.lf
  (⟨0, 0⟩,⟨3715052891, 3715052894⟩,⟨2260123172, 2260123175⟩))))))) (.nd 70 (.nd 65 (.nd 62 (.nd 61
  (.lf (⟨(-632133000), (-632132995)⟩,⟨2951296128, 2951296134⟩,⟨3120351776, 3120351781⟩)) (.lf
  (⟨1296350457, 1296350460⟩,⟨4143164452, 4143164455⟩,⟨0, 0⟩))) (.nd 63 (.lf (⟨680463575,
  680463582⟩,⟨4135602509, 4135602515⟩,⟨1159109974, 1159109978⟩)) (.nd 64 (.lf (⟨1928483453,
  1928483458⟩,⟨3752484772, 3752484778⟩,⟨1022812673, 1022812678⟩)) (.lf (⟨(-1928483458),
  (-1928483453)⟩,⟨3752484772, 3752484778⟩,⟨1022812673, 1022812678⟩))))) (.nd 67 (.nd 66 (.lf
  (⟨(-680463582), (-680463575)⟩,⟨4135602509, 4135602515⟩,⟨1159109974, 1159109978⟩)) (.lf
  (⟨(-1296350460), (-1296350457)⟩,⟨4143164452, 4143164455⟩,⟨0, 0⟩))) (.nd 68 (.lf (⟨1875479335,
  1875479341⟩,⟨2555942914, 2555942918⟩,⟨2976492532, 2976492539⟩)) (.nd 69 (.lf (⟨3752484772,
  3752484778⟩,⟨1022812673, 1022812678⟩,⟨1928483453, 1928483458⟩)) (.lf (⟨2976492532,
  2976492539⟩,⟨1875479335, 1875479341⟩,⟨2555942914, 2555942918⟩)))))) (.nd 75 (.nd 72 (.nd 71 (.lf
  (⟨2555942914, 2555942918⟩,⟨2976492532, 2976492539⟩,⟨1875479335, 1875479341⟩)) (.lf (⟨2951296128,
  2951296134⟩,⟨3120351776, 3120351781⟩,⟨632132995, 632133000⟩))) (.nd 73 (.lf (⟨(-1875479341),
  (-1875479335)⟩,⟨2555942914, 2555942918⟩,⟨2976492532, 2976492539⟩)) (.nd 74 (.lf (⟨(-2951296134),
  (-2951296128)⟩,⟨3120351776, 3120351781⟩,⟨632132995, 632133000⟩)) (.lf (⟨(-2555942918),
  (-2555942914)⟩,⟨2976492532, 2976492539⟩,⟨1875479335, 1875479341⟩))))) (.nd 78 (.nd 76 (.lf
  (⟨(-2976492539), (-2976492532)⟩,⟨1875479335, 1875479341⟩,⟨2555942914, 2555942918⟩)) (.nd 77 (.lf
  (⟨(-3752484778), (-3752484772)⟩,⟨1022812673, 1022812678⟩,⟨1928483453, 1928483458⟩)) (.lf
  (⟨(-632133000), (-632132995)⟩,⟨(-2951296134), (-2951296128)⟩,⟨3120351776, 3120351781⟩)))) (.nd
  79 (.lf (⟨0, 0⟩,⟨(-3715052894), (-3715052891)⟩,⟨2260123172, 2260123175⟩)) (.nd 80 (.lf
  (⟨632132995, 632133000⟩,⟨(-2951296134), (-2951296128)⟩,⟨3120351776, 3120351781⟩)) (.lf
  (⟨(-1296350460), (-1296350457)⟩,⟨(-4143164455), (-4143164452)⟩,⟨0, 0⟩)))))))
def i2VertGeoTree_c2 : LookupTree Vec3DI :=
  .nd 101 (.nd 91 (.nd 86 (.nd 83 (.nd 82 (.lf (⟨(-680463582), (-680463575)⟩,⟨(-4135602515),
  (-4135602509)⟩,⟨1159109974, 1159109978⟩)) (.lf (⟨(-1928483458), (-1928483453)⟩,⟨(-3752484778),
  (-3752484772)⟩,⟨1022812673, 1022812678⟩))) (.nd 84 (.lf (⟨1928483453,
  1928483458⟩,⟨(-3752484778), (-3752484772)⟩,⟨1022812673, 1022812678⟩)) (.nd 85 (.lf (⟨680463575,
  680463582⟩,⟨(-4135602515), (-4135602509)⟩,⟨1159109974, 1159109978⟩)) (.lf (⟨1296350457,
  1296350460⟩,⟨(-4143164455), (-4143164452)⟩,⟨0, 0⟩))))) (.nd 88 (.nd 87 (.lf (⟨1875479335,
  1875479341⟩,⟨(-2555942918), (-2555942914)⟩,⟨2976492532, 2976492539⟩)) (.lf (⟨2951296128,
  2951296134⟩,⟨(-3120351781), (-3120351776)⟩,⟨632132995, 632133000⟩))) (.nd 89 (.lf (⟨2555942914,
  2555942918⟩,⟨(-2976492539), (-2976492532)⟩,⟨1875479335, 1875479341⟩)) (.nd 90 (.lf (⟨2976492532,
  2976492539⟩,⟨(-1875479341), (-1875479335)⟩,⟨2555942914, 2555942918⟩)) (.lf (⟨3752484772,
  3752484778⟩,⟨(-1022812678), (-1022812673)⟩,⟨1928483453, 1928483458⟩)))))) (.nd 96 (.nd 93 (.nd
  92 (.lf (⟨(-1875479341), (-1875479335)⟩,⟨(-2555942918), (-2555942914)⟩,⟨2976492532,
  2976492539⟩)) (.lf (⟨(-3752484778), (-3752484772)⟩,⟨(-1022812678), (-1022812673)⟩,⟨1928483453,
  1928483458⟩))) (.nd 94 (.lf (⟨(-2976492539), (-2976492532)⟩,⟨(-1875479341),
  (-1875479335)⟩,⟨2555942914, 2555942918⟩)) (.nd 95 (.lf (⟨(-2555942918),
  (-2555942914)⟩,⟨(-2976492539), (-2976492532)⟩,⟨1875479335, 1875479341⟩)) (.lf (⟨(-2951296134),
  (-2951296128)⟩,⟨(-3120351781), (-3120351776)⟩,⟨632132995, 632133000⟩))))) (.nd 98 (.nd 97 (.lf
  (⟨1022812673, 1022812678⟩,⟨1928483453, 1928483458⟩,⟨(-3752484778), (-3752484772)⟩)) (.lf
  (⟨1159109974, 1159109978⟩,⟨680463575, 680463582⟩,⟨(-4135602515), (-4135602509)⟩))) (.nd 99 (.lf
  (⟨0, 0⟩,⟨1296350457, 1296350460⟩,⟨(-4143164455), (-4143164452)⟩)) (.nd 100 (.lf (⟨3120351776,
  3120351781⟩,⟨(-632133000), (-632132995)⟩,⟨(-2951296134), (-2951296128)⟩)) (.lf (⟨2260123172,
  2260123175⟩,⟨0, 0⟩,⟨(-3715052894), (-3715052891)⟩))))))) (.nd 111 (.nd 106 (.nd 103 (.nd 102
  (.lf (⟨3120351776, 3120351781⟩,⟨632132995, 632133000⟩,⟨(-2951296134), (-2951296128)⟩)) (.lf (⟨0,
  0⟩,⟨(-1296350460), (-1296350457)⟩,⟨(-4143164455), (-4143164452)⟩))) (.nd 104 (.lf (⟨1159109974,
  1159109978⟩,⟨(-680463582), (-680463575)⟩,⟨(-4135602515), (-4135602509)⟩)) (.nd 105 (.lf
  (⟨1022812673, 1022812678⟩,⟨(-1928483458), (-1928483453)⟩,⟨(-3752484778), (-3752484772)⟩)) (.lf
  (⟨(-1159109978), (-1159109974)⟩,⟨680463575, 680463582⟩,⟨(-4135602515), (-4135602509)⟩))))) (.nd
  108 (.nd 107 (.lf (⟨(-1022812678), (-1022812673)⟩,⟨1928483453, 1928483458⟩,⟨(-3752484778),
  (-3752484772)⟩)) (.lf (⟨(-1022812678), (-1022812673)⟩,⟨(-1928483458),
  (-1928483453)⟩,⟨(-3752484778), (-3752484772)⟩))) (.nd 109 (.lf (⟨(-1159109978),
  (-1159109974)⟩,⟨(-680463582), (-680463575)⟩,⟨(-4135602515), (-4135602509)⟩)) (.nd 110 (.lf
  (⟨(-3120351781), (-3120351776)⟩,⟨632132995, 632133000⟩,⟨(-2951296134), (-2951296128)⟩)) (.lf
  (⟨(-2260123175), (-2260123172)⟩,⟨0, 0⟩,⟨(-3715052894), (-3715052891)⟩)))))) (.nd 116 (.nd 113
  (.nd 112 (.lf (⟨(-3120351781), (-3120351776)⟩,⟨(-632133000), (-632132995)⟩,⟨(-2951296134),
  (-2951296128)⟩)) (.lf (⟨(-632133000), (-632132995)⟩,⟨2951296128, 2951296134⟩,⟨(-3120351781),
  (-3120351776)⟩))) (.nd 114 (.lf (⟨0, 0⟩,⟨3715052891, 3715052894⟩,⟨(-2260123175),
  (-2260123172)⟩)) (.nd 115 (.lf (⟨632132995, 632133000⟩,⟨2951296128, 2951296134⟩,⟨(-3120351781),
  (-3120351776)⟩)) (.lf (⟨(-680463582), (-680463575)⟩,⟨4135602509, 4135602515⟩,⟨(-1159109978),
  (-1159109974)⟩))))) (.nd 118 (.nd 117 (.lf (⟨(-1928483458), (-1928483453)⟩,⟨3752484772,
  3752484778⟩,⟨(-1022812678), (-1022812673)⟩)) (.lf (⟨1928483453, 1928483458⟩,⟨3752484772,
  3752484778⟩,⟨(-1022812678), (-1022812673)⟩))) (.nd 119 (.lf (⟨680463575, 680463582⟩,⟨4135602509,
  4135602515⟩,⟨(-1159109978), (-1159109974)⟩)) (.nd 120 (.lf (⟨1875479335,
  1875479341⟩,⟨2555942914, 2555942918⟩,⟨(-2976492539), (-2976492532)⟩)) (.lf (⟨2951296128,
  2951296134⟩,⟨3120351776, 3120351781⟩,⟨(-632133000), (-632132995)⟩)))))))
def i2VertGeoTree_c3 : LookupTree Vec3DI :=
  .nd 141 (.nd 131 (.nd 126 (.nd 123 (.nd 122 (.lf (⟨2555942914, 2555942918⟩,⟨2976492532,
  2976492539⟩,⟨(-1875479341), (-1875479335)⟩)) (.lf (⟨2976492532, 2976492539⟩,⟨1875479335,
  1875479341⟩,⟨(-2555942918), (-2555942914)⟩))) (.nd 124 (.lf (⟨3752484772,
  3752484778⟩,⟨1022812673, 1022812678⟩,⟨(-1928483458), (-1928483453)⟩)) (.nd 125 (.lf
  (⟨(-1875479341), (-1875479335)⟩,⟨2555942914, 2555942918⟩,⟨(-2976492539), (-2976492532)⟩)) (.lf
  (⟨(-3752484778), (-3752484772)⟩,⟨1022812673, 1022812678⟩,⟨(-1928483458), (-1928483453)⟩)))))
  (.nd 128 (.nd 127 (.lf (⟨(-2976492539), (-2976492532)⟩,⟨1875479335, 1875479341⟩,⟨(-2555942918),
  (-2555942914)⟩)) (.lf (⟨(-2555942918), (-2555942914)⟩,⟨2976492532, 2976492539⟩,⟨(-1875479341),
  (-1875479335)⟩))) (.nd 129 (.lf (⟨(-2951296134), (-2951296128)⟩,⟨3120351776,
  3120351781⟩,⟨(-632133000), (-632132995)⟩)) (.nd 130 (.lf (⟨632132995, 632133000⟩,⟨(-2951296134),
  (-2951296128)⟩,⟨(-3120351781), (-3120351776)⟩)) (.lf (⟨0, 0⟩,⟨(-3715052894),
  (-3715052891)⟩,⟨(-2260123175), (-2260123172)⟩)))))) (.nd 136 (.nd 133 (.nd 132 (.lf
  (⟨(-632133000), (-632132995)⟩,⟨(-2951296134), (-2951296128)⟩,⟨(-3120351781), (-3120351776)⟩))
  (.lf (⟨680463575, 680463582⟩,⟨(-4135602515), (-4135602509)⟩,⟨(-1159109978), (-1159109974)⟩)))
  (.nd 134 (.lf (⟨1928483453, 1928483458⟩,⟨(-3752484778), (-3752484772)⟩,⟨(-1022812678),
  (-1022812673)⟩)) (.nd 135 (.lf (⟨(-1928483458), (-1928483453)⟩,⟨(-3752484778),
  (-3752484772)⟩,⟨(-1022812678), (-1022812673)⟩)) (.lf (⟨(-680463582),
  (-680463575)⟩,⟨(-4135602515), (-4135602509)⟩,⟨(-1159109978), (-1159109974)⟩))))) (.nd 138 (.nd
  137 (.lf (⟨1875479335, 1875479341⟩,⟨(-2555942918), (-2555942914)⟩,⟨(-2976492539),
  (-2976492532)⟩)) (.lf (⟨3752484772, 3752484778⟩,⟨(-1022812678), (-1022812673)⟩,⟨(-1928483458),
  (-1928483453)⟩))) (.nd 139 (.lf (⟨2976492532, 2976492539⟩,⟨(-1875479341),
  (-1875479335)⟩,⟨(-2555942918), (-2555942914)⟩)) (.nd 140 (.lf (⟨2555942914,
  2555942918⟩,⟨(-2976492539), (-2976492532)⟩,⟨(-1875479341), (-1875479335)⟩)) (.lf (⟨2951296128,
  2951296134⟩,⟨(-3120351781), (-3120351776)⟩,⟨(-632133000), (-632132995)⟩))))))) (.nd 151 (.nd 146
  (.nd 143 (.nd 142 (.lf (⟨(-1875479341), (-1875479335)⟩,⟨(-2555942918),
  (-2555942914)⟩,⟨(-2976492539), (-2976492532)⟩)) (.lf (⟨(-2951296134),
  (-2951296128)⟩,⟨(-3120351781), (-3120351776)⟩,⟨(-632133000), (-632132995)⟩))) (.nd 144 (.lf
  (⟨(-2555942918), (-2555942914)⟩,⟨(-2976492539), (-2976492532)⟩,⟨(-1875479341), (-1875479335)⟩))
  (.nd 145 (.lf (⟨(-2976492539), (-2976492532)⟩,⟨(-1875479341), (-1875479335)⟩,⟨(-2555942918),
  (-2555942914)⟩)) (.lf (⟨(-3752484778), (-3752484772)⟩,⟨(-1022812678),
  (-1022812673)⟩,⟨(-1928483458), (-1928483453)⟩))))) (.nd 148 (.nd 147 (.lf (⟨3715052891,
  3715052894⟩,⟨2260123172, 2260123175⟩,⟨0, 0⟩)) (.lf (⟨4143164452, 4143164455⟩,⟨0, 0⟩,⟨1296350457,
  1296350460⟩))) (.nd 149 (.lf (⟨4135602509, 4135602515⟩,⟨1159109974, 1159109978⟩,⟨680463575,
  680463582⟩)) (.nd 150 (.lf (⟨4135602509, 4135602515⟩,⟨1159109974, 1159109978⟩,⟨(-680463582),
  (-680463575)⟩)) (.lf (⟨4143164452, 4143164455⟩,⟨0, 0⟩,⟨(-1296350460), (-1296350457)⟩)))))) (.nd
  156 (.nd 153 (.nd 152 (.lf (⟨(-3715052894), (-3715052891)⟩,⟨2260123172, 2260123175⟩,⟨0, 0⟩))
  (.lf (⟨(-4143164455), (-4143164452)⟩,⟨0, 0⟩,⟨(-1296350460), (-1296350457)⟩))) (.nd 154 (.lf
  (⟨(-4135602515), (-4135602509)⟩,⟨1159109974, 1159109978⟩,⟨(-680463582), (-680463575)⟩)) (.nd 155
  (.lf (⟨(-4135602515), (-4135602509)⟩,⟨1159109974, 1159109978⟩,⟨680463575, 680463582⟩)) (.lf
  (⟨(-4143164455), (-4143164452)⟩,⟨0, 0⟩,⟨1296350457, 1296350460⟩))))) (.nd 159 (.nd 157 (.lf
  (⟨3715052891, 3715052894⟩,⟨(-2260123175), (-2260123172)⟩,⟨0, 0⟩)) (.nd 158 (.lf (⟨4135602509,
  4135602515⟩,⟨(-1159109978), (-1159109974)⟩,⟨(-680463582), (-680463575)⟩)) (.lf (⟨4135602509,
  4135602515⟩,⟨(-1159109978), (-1159109974)⟩,⟨680463575, 680463582⟩)))) (.nd 160 (.lf
  (⟨(-3715052894), (-3715052891)⟩,⟨(-2260123175), (-2260123172)⟩,⟨0, 0⟩)) (.nd 161 (.lf
  (⟨(-4135602515), (-4135602509)⟩,⟨(-1159109978), (-1159109974)⟩,⟨680463575, 680463582⟩)) (.lf
  (⟨(-4135602515), (-4135602509)⟩,⟨(-1159109978), (-1159109974)⟩,⟨(-680463582),
  (-680463575)⟩)))))))
def i2VertGeoTree : LookupTree Vec3DI :=
  .nd 81 (.nd 40 i2VertGeoTree_c0 i2VertGeoTree_c1) (.nd 121 i2VertGeoTree_c2 i2VertGeoTree_c3)

def i2FaceNormGeo (o : Fin 5) : Vec3DI × DI :=
  match o.1 with
  | 0 =>
    ((⟨19460269, 19460274⟩,⟨111860349, 111860353⟩,⟨231941501, 231941504⟩), ⟨257506498, 257506506⟩)
  | 1 =>
    ((⟨31730490, 31730496⟩,⟨55421789, 55421792⟩,⟨349854292, 349854295⟩), ⟨354216883, 354216887⟩)
  | 2 =>
    ((⟨67467612, 67467618⟩,⟨(-3), 3⟩,⟨367282012, 367282018⟩), ⟨371861922, 371861929⟩)
  | 3 =>
    ((⟨57135390, 57135395⟩,⟨103634375, 103634382⟩,⟨317266340, 317266348⟩), ⟨337332740, 337332753⟩)
  | _ =>
    ((⟨133257681, 133257688⟩,⟨(-3), 3⟩,⟨348873143, 348873152⟩), ⟨371891293, 371891309⟩)

/-! ### Exact Data Tables for `I3` (`N_V=642`, `n_F=1280`, `d=20`) -/

def i3VOrbGrpTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 8)) (.nd 3 (.lf 22) (.nd 4 (.lf
  72) (.lf 2)))) (.nd 7 (.nd 6 (.lf 6) (.lf 17)) (.nd 8 (.lf 39) (.nd 9 (.lf 3) (.lf 9))))) (.nd
  15 (.nd 12 (.nd 11 (.lf 16) (.lf 36)) (.nd 13 (.lf 120) (.nd 14 (.lf 173) (.lf 130)))) (.nd 17
  (.nd 16 (.lf 139) (.lf 171)) (.nd 18 (.lf 145) (.nd 19 (.lf 122) (.lf 172)))))) (.nd 30 (.nd 25
  (.nd 22 (.nd 21 (.lf 123) (.lf 129)) (.nd 23 (.lf 140) (.nd 24 (.lf 197) (.lf 128)))) (.nd 27
  (.nd 26 (.lf 201) (.lf 169)) (.nd 28 (.lf 142) (.nd 29 (.lf 161) (.lf 160))))) (.nd 35 (.nd 32
  (.nd 31 (.lf 199) (.lf 168)) (.nd 33 (.lf 200) (.nd 34 (.lf 162) (.lf 202)))) (.nd 37 (.nd 36
  (.lf 163) (.lf 203)) (.nd 38 (.lf 210) (.nd 39 (.lf 143) (.lf 170))))))) (.nd 60 (.nd 50 (.nd 45
  (.nd 42 (.nd 41 (.lf 127) (.lf 138)) (.nd 43 (.lf 240) (.nd 44 (.lf 456) (.lf 250)))) (.nd 47
  (.nd 46 (.lf 293) (.lf 380)) (.nd 48 (.lf 277) (.nd 49 (.lf 266) (.lf 367))))) (.nd 55 (.nd 52
  (.nd 51 (.lf 337) (.lf 259)) (.nd 53 (.lf 414) (.nd 54 (.lf 328) (.lf 378)))) (.nd 57 (.nd 56
  (.lf 278) (.lf 368)) (.nd 58 (.lf 291) (.nd 59 (.lf 294) (.lf 360)))))) (.nd 70 (.nd 65 (.nd 62
  (.nd 61 (.lf 336) (.lf 242)) (.nd 63 (.lf 442) (.nd 64 (.lf 265) (.lf 292)))) (.nd 67 (.nd 66
  (.lf 403) (.lf 246)) (.nd 68 (.lf 379) (.nd 69 (.lf 243) (.lf 441))))) (.nd 75 (.nd 72 (.nd 71
  (.lf 402) (.lf 285)) (.nd 73 (.lf 370) (.nd 74 (.lf 261) (.lf 440)))) (.nd 77 (.nd 76 (.lf 447)
  (.lf 249)) (.nd 78 (.lf 260) (.nd 79 (.lf 397) (.lf 248)))))))) (.nd 120 (.nd 100 (.nd 90 (.nd
  85 (.nd 82 (.nd 81 (.lf 352) (.lf 438)) (.nd 83 (.lf 279) (.nd 84 (.lf 257) (.lf 407)))) (.nd 87
  (.nd 86 (.lf 317) (.lf 411)) (.nd 88 (.lf 331) (.nd 89 (.lf 443) (.lf 363))))) (.nd 95 (.nd 92
  (.nd 91 (.lf 321) (.lf 413)) (.nd 93 (.lf 327) (.nd 94 (.lf 369) (.lf 450)))) (.nd 97 (.nd 96
  (.lf 289) (.lf 262)) (.nd 98 (.lf 473) (.nd 99 (.lf 280) (.lf 281)))))) (.nd 110 (.nd 105 (.nd
  102 (.nd 101 (.lf 376) (.lf 286)) (.nd 103 (.lf 312) (.nd 104 (.lf 476) (.lf 313)))) (.nd 107
  (.nd 106 (.lf 434) (.lf 288)) (.nd 108 (.lf 332) (.nd 109 (.lf 474) (.lf 326))))) (.nd 115 (.nd
  112 (.nd 111 (.lf 396) (.lf 319)) (.nd 113 (.lf 353) (.nd 114 (.lf 400) (.lf 314)))) (.nd 117
  (.nd 116 (.lf 381) (.lf 320)) (.nd 118 (.lf 282) (.nd 119 (.lf 405) (.lf 408))))))) (.nd 140
  (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 322) (.lf 385)) (.nd 123 (.lf 383) (.nd 124 (.lf 334)
  (.lf 382)))) (.nd 127 (.nd 126 (.lf 315) (.lf 410)) (.nd 128 (.lf 412) (.nd 129 (.lf 283) (.lf
  354))))) (.nd 135 (.nd 132 (.nd 131 (.lf 432) (.lf 356)) (.nd 133 (.lf 451) (.nd 134 (.lf 323)
  (.lf 330)))) (.nd 137 (.nd 136 (.lf 409) (.lf 452)) (.nd 138 (.lf 263) (.nd 139 (.lf 454) (.lf
  377)))))) (.nd 150 (.nd 145 (.nd 142 (.nd 141 (.lf 287) (.lf 433)) (.nd 143 (.lf 318) (.nd 144
  (.lf 399) (.lf 435)))) (.nd 147 (.nd 146 (.lf 290) (.lf 362)) (.nd 148 (.lf 247) (.nd 149 (.lf
  457) (.lf 401))))) (.nd 155 (.nd 152 (.nd 151 (.lf 256) (.lf 366)) (.nd 153 (.lf 276) (.nd 154
  (.lf 439) (.lf 448)))) (.nd 157 (.nd 156 (.lf 258) (.lf 437)) (.nd 158 (.lf 406) (.nd 159 (.lf
  386) (.lf 472))))))))
def i3VOrbGrpTree_c1 : LookupTree Nat :=
  .nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 398) (.lf 446)) (.nd 163 (.lf 480)
  (.nd 164 (.lf 696) (.lf 490)))) (.nd 167 (.nd 166 (.lf 720) (.lf 840)) (.nd 168 (.lf 960) (.nd
  169 (.lf 970) (.lf 855))))) (.nd 175 (.nd 172 (.nd 171 (.lf 735) (.lf 533)) (.nd 173 (.lf 620)
  (.nd 174 (.lf 517) (.lf 773)))) (.nd 177 (.nd 176 (.lf 893) (.lf 1013)) (.nd 178 (.lf 997) (.nd
  179 (.lf 877) (.lf 757)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf 506) (.lf 607)) (.nd 183
  (.lf 577) (.nd 184 (.lf 746) (.lf 866)))) (.nd 187 (.nd 186 (.lf 986) (.lf 1057)) (.nd 188 (.lf
  951) (.nd 189 (.lf 831) (.lf 1087))))) (.nd 195 (.nd 192 (.nd 191 (.lf 1176) (.lf 1100)) (.nd
  193 (.lf 499) (.nd 194 (.lf 654) (.lf 739)))) (.nd 197 (.nd 196 (.lf 859) (.lf 979)) (.nd 198
  (.lf 841) (.nd 199 (.lf 721) (.lf 568))))))) (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf
  618) (.lf 518)) (.nd 203 (.lf 808) (.nd 204 (.lf 928) (.lf 1048)))) (.nd 207 (.nd 206 (.lf 998)
  (.lf 878)) (.nd 208 (.lf 758) (.nd 209 (.lf 608) (.lf 531))))) (.nd 215 (.nd 212 (.nd 211 (.lf
  776) (.lf 896)) (.nd 213 (.lf 1011) (.nd 214 (.lf 891) (.lf 771)))) (.nd 217 (.nd 216 (.lf 1088)
  (.lf 1134)) (.nd 218 (.lf 1098) (.nd 219 (.lf 534) (.lf 600)))))) (.nd 230 (.nd 225 (.nd 222
  (.nd 221 (.lf 576) (.lf 774)) (.nd 223 (.lf 894) (.nd 224 (.lf 1014) (.lf 1056)))) (.nd 227 (.nd
  226 (.lf 936) (.lf 816)) (.nd 228 (.lf 482) (.nd 229 (.lf 682) (.lf 505))))) (.nd 235 (.nd 232
  (.nd 231 (.lf 722) (.lf 842)) (.nd 233 (.lf 962) (.nd 234 (.lf 985) (.lf 874)))) (.nd 237 (.nd
  236 (.lf 754) (.lf 532)) (.nd 238 (.lf 643) (.nd 239 (.lf 486) (.lf 789)))))))
def i3VOrbGrpTree_c2 : LookupTree Nat :=
  .nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf 909) (.lf 1012)) (.nd 243 (.lf 966)
  (.nd 244 (.lf 846) (.lf 726)))) (.nd 247 (.nd 246 (.lf 1123) (.lf 1080)) (.nd 248 (.lf 1162)
  (.nd 249 (.lf 619) (.lf 730))))) (.nd 255 (.nd 252 (.nd 251 (.lf 850) (.lf 911)) (.nd 253 (.lf
  791) (.nd 254 (.lf 483) (.lf 681)))) (.nd 257 (.nd 256 (.lf 723) (.lf 843)) (.nd 258 (.lf 963)
  (.nd 259 (.lf 875) (.lf 755)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261 (.lf 642) (.lf 525)) (.nd
  263 (.lf 745) (.nd 264 (.lf 865) (.lf 1005)))) (.nd 267 (.nd 266 (.lf 885) (.lf 765)) (.nd 268
  (.lf 1122) (.nd 269 (.lf 1099) (.lf 1161))))) (.nd 275 (.nd 272 (.nd 271 (.lf 610) (.lf 830))
  (.nd 273 (.lf 950) (.nd 274 (.lf 864) (.lf 744)))) (.nd 277 (.nd 276 (.lf 501) (.lf 680)) (.nd
  278 (.lf 741) (.nd 279 (.lf 861) (.lf 981))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281
  (.lf 892) (.lf 772)) (.nd 283 (.lf 687) (.nd 284 (.lf 489) (.lf 777)))) (.nd 287 (.nd 286 (.lf
  897) (.lf 969)) (.nd 288 (.lf 849) (.nd 289 (.lf 729) (.lf 1167))))) (.nd 295 (.nd 292 (.nd 291
  (.lf 1090) (.lf 1160)) (.nd 293 (.lf 500) (.nd 294 (.lf 637) (.lf 488)))) (.nd 297 (.nd 296 (.lf
  750) (.lf 870)) (.nd 298 (.lf 980) (.nd 299 (.lf 968) (.lf 853)))))) (.nd 310 (.nd 305 (.nd 302
  (.nd 301 (.lf 733) (.lf 592)) (.nd 303 (.lf 678) (.nd 304 (.lf 519) (.lf 832)))) (.nd 307 (.nd
  306 (.lf 952) (.lf 1072)) (.nd 308 (.lf 999) (.nd 309 (.lf 898) (.lf 778))))) (.nd 315 (.nd 312
  (.nd 311 (.lf 497) (.lf 647)) (.nd 313 (.lf 557) (.nd 314 (.lf 748) (.lf 868)))) (.nd 318 (.nd
  316 (.lf 977) (.nd 317 (.lf 1037) (.lf 917))) (.nd 319 (.lf 797) (.nd 320 (.lf 1127) (.lf
  1117)))))))
def i3VOrbGrpTree_c3 : LookupTree Nat :=
  .nd 401 (.nd 361 (.nd 341 (.nd 331 (.nd 326 (.nd 323 (.nd 322 (.lf 1158) (.lf 651)) (.nd 324
  (.lf 728) (.nd 325 (.lf 848) (.lf 910)))) (.nd 328 (.nd 327 (.lf 790) (.lf 571)) (.nd 329 (.lf
  683) (.nd 330 (.lf 811) (.lf 931))))) (.nd 336 (.nd 333 (.nd 332 (.lf 1051) (.lf 857)) (.nd 334
  (.lf 737) (.nd 335 (.lf 603) (.lf 561)))) (.nd 338 (.nd 337 (.lf 817) (.lf 937)) (.nd 339 (.lf
  1041) (.nd 340 (.lf 925) (.lf 805)))))) (.nd 351 (.nd 346 (.nd 343 (.nd 342 (.lf 1083) (.lf
  1131)) (.nd 344 (.lf 1163) (.nd 345 (.lf 653) (.lf 788)))) (.nd 348 (.nd 347 (.lf 908) (.lf
  860)) (.nd 349 (.lf 740) (.nd 350 (.lf 567) (.lf 609))))) (.nd 356 (.nd 353 (.nd 352 (.lf 807)
  (.lf 927)) (.nd 354 (.lf 1047) (.nd 355 (.lf 946) (.lf 826)))) (.nd 358 (.nd 357 (.lf 690) (.lf
  529)) (.nd 359 (.lf 759) (.nd 360 (.lf 879) (.lf 1009))))))) (.nd 381 (.nd 371 (.nd 366 (.nd 363
  (.nd 362 (.lf 889) (.lf 769)) (.nd 364 (.lf 1170) (.nd 365 (.lf 1133) (.lf 1089)))) (.nd 368
  (.nd 367 (.lf 502) (.lf 713)) (.nd 369 (.lf 520) (.nd 370 (.lf 752) (.lf 872))))) (.nd 376 (.nd
  373 (.nd 372 (.lf 982) (.lf 1000)) (.nd 374 (.lf 880) (.nd 375 (.lf 760) (.lf 521)))) (.nd 378
  (.nd 377 (.lf 616) (.lf 526)) (.nd 379 (.lf 780) (.nd 380 (.lf 900) (.lf 1001)))))) (.nd 391
  (.nd 386 (.nd 383 (.nd 382 (.lf 1006) (.lf 903)) (.nd 384 (.lf 783) (.nd 385 (.lf 552) (.lf
  716)))) (.nd 388 (.nd 387 (.lf 553) (.lf 792)) (.nd 389 (.lf 912) (.nd 390 (.lf 1032) (.lf
  1033))))) (.nd 396 (.nd 393 (.nd 392 (.lf 939) (.lf 819)) (.nd 394 (.lf 1196) (.nd 395 (.lf
  1193) (.lf 1096)))) (.nd 398 (.nd 397 (.lf 674) (.lf 528)) (.nd 399 (.lf 779) (.nd 400 (.lf 899)
  (.lf 1008)))))))) (.nd 441 (.nd 421 (.nd 411 (.nd 406 (.nd 403 (.nd 402 (.lf 905) (.lf 785))
  (.nd 404 (.lf 572) (.nd 405 (.lf 714) (.lf 812)))) (.nd 408 (.nd 407 (.lf 932) (.lf 1052)) (.nd
  409 (.lf 938) (.nd 410 (.lf 818) (.lf 566))))) (.nd 416 (.nd 413 (.nd 412 (.lf 636) (.lf 559))
  (.nd 414 (.lf 824) (.nd 415 (.lf 944) (.lf 1046)))) (.nd 418 (.nd 417 (.lf 1039) (.lf 943)) (.nd
  419 (.lf 823) (.nd 420 (.lf 1116) (.lf 1154)))))) (.nd 431 (.nd 426 (.nd 423 (.nd 422 (.lf 1194)
  (.lf 593)) (.nd 424 (.lf 640) (.nd 425 (.lf 554) (.lf 833)))) (.nd 428 (.nd 427 (.lf 953) (.lf
  1073)) (.nd 429 (.lf 1034) (.nd 430 (.lf 914) (.lf 794))))) (.nd 436 (.nd 433 (.nd 432 (.lf 621)
  (.lf 560)) (.nd 434 (.lf 731) (.nd 435 (.lf 851) (.lf 1040)))) (.nd 438 (.nd 437 (.lf 920) (.lf
  800)) (.nd 439 (.lf 522) (.nd 440 (.lf 645) (.lf 762))))))) (.nd 461 (.nd 451 (.nd 446 (.nd 443
  (.nd 442 (.lf 882) (.lf 1002)) (.nd 444 (.lf 844) (.nd 445 (.lf 724) (.lf 1125)))) (.nd 448 (.nd
  447 (.lf 1120) (.lf 1101)) (.nd 449 (.lf 648) (.nd 450 (.lf 796) (.lf 916))))) (.nd 456 (.nd 453
  (.nd 452 (.lf 862) (.lf 742)) (.nd 454 (.lf 562) (.nd 455 (.lf 625) (.lf 802)))) (.nd 458 (.nd
  457 (.lf 922) (.lf 1042)) (.nd 459 (.lf 884) (.nd 460 (.lf 764) (.lf 623)))))) (.nd 471 (.nd 466
  (.nd 463 (.nd 462 (.lf 574) (.lf 766)) (.nd 464 (.lf 886) (.nd 465 (.lf 1054) (.lf 934)))) (.nd
  468 (.nd 467 (.lf 814) (.lf 1103)) (.nd 469 (.lf 1128) (.nd 470 (.lf 1105) (.lf 622))))) (.nd
  476 (.nd 473 (.nd 472 (.lf 768) (.lf 888)) (.nd 474 (.lf 955) (.nd 475 (.lf 835) (.lf 555))))
  (.nd 478 (.nd 477 (.lf 650) (.lf 795)) (.nd 479 (.lf 915) (.nd 480 (.lf 1035) (.lf 926))))))))
def i3VOrbGrpTree_c4 : LookupTree Nat :=
  .nd 521 (.nd 501 (.nd 491 (.nd 486 (.nd 483 (.nd 482 (.lf 806) (.lf 652)) (.nd 484 (.lf 523)
  (.nd 485 (.lf 804) (.lf 924)))) (.nd 488 (.nd 487 (.lf 1003) (.lf 883)) (.nd 489 (.lf 763) (.nd
  490 (.lf 1132) (.lf 1102))))) (.nd 496 (.nd 493 (.nd 492 (.lf 1130) (.lf 594)) (.nd 494 (.lf
  672) (.nd 495 (.lf 596) (.lf 834)))) (.nd 498 (.nd 497 (.lf 954) (.lf 1074)) (.nd 499 (.lf 1076)
  (.nd 500 (.lf 958) (.lf 838)))))) (.nd 511 (.nd 506 (.nd 503 (.nd 502 (.lf 691) (.lf 563)) (.nd
  504 (.lf 821) (.nd 505 (.lf 941) (.lf 1043)))) (.nd 508 (.nd 507 (.lf 923) (.lf 803)) (.nd 509
  (.lf 570) (.nd 510 (.lf 649) (.lf 810))))) (.nd 516 (.nd 513 (.nd 512 (.lf 930) (.lf 1050)) (.nd
  514 (.lf 959) (.nd 515 (.lf 839) (.lf 1129)))) (.nd 518 (.nd 517 (.lf 1152) (.lf 1171)) (.nd 519
  (.lf 692) (.nd 520 (.lf 793) (.lf 913))))))) (.nd 541 (.nd 531 (.nd 526 (.nd 523 (.nd 522 (.lf
  957) (.lf 837)) (.nd 524 (.lf 503) (.nd 525 (.lf 694) (.lf 753)))) (.nd 528 (.nd 527 (.lf 873)
  (.lf 983)) (.nd 529 (.lf 881) (.nd 530 (.lf 761) (.lf 617))))) (.nd 536 (.nd 533 (.nd 532 (.lf
  527) (.lf 809)) (.nd 534 (.lf 929) (.nd 535 (.lf 1007) (.lf 904)))) (.nd 538 (.nd 537 (.lf 784)
  (.lf 1097)) (.nd 539 (.lf 1172) (.nd 540 (.lf 1174) (.lf 673)))))) (.nd 551 (.nd 546 (.nd 543
  (.nd 542 (.lf 836) (.lf 956)) (.nd 544 (.lf 948) (.nd 545 (.lf 828) (.lf 558)))) (.nd 548 (.nd
  547 (.lf 639) (.lf 822)) (.nd 549 (.lf 942) (.nd 550 (.lf 1038) (.lf 947))))) (.nd 556 (.nd 553
  (.nd 552 (.lf 827) (.lf 675)) (.nd 554 (.lf 530) (.nd 555 (.lf 799) (.lf 919)))) (.nd 558 (.nd
  557 (.lf 1010) (.lf 907)) (.nd 559 (.lf 787) (.nd 560 (.lf 1155) (.lf 1153)))))))
def i3VOrbGrpTree_c5 : LookupTree Nat :=
  .nd 601 (.nd 581 (.nd 571 (.nd 566 (.nd 563 (.nd 562 (.lf 1119) (.lf 602)) (.nd 564 (.lf 782)
  (.nd 565 (.lf 902) (.lf 933)))) (.nd 568 (.nd 567 (.lf 813) (.lf 487)) (.nd 569 (.lf 697) (.nd
  570 (.lf 727) (.lf 847))))) (.nd 576 (.nd 573 (.nd 572 (.lf 967) (.lf 845)) (.nd 574 (.lf 725)
  (.nd 575 (.lf 641) (.lf 496)))) (.nd 578 (.nd 577 (.lf 829) (.lf 949)) (.nd 579 (.lf 976) (.nd
  580 (.lf 856) (.lf 736)))))) (.nd 591 (.nd 586 (.nd 583 (.nd 582 (.lf 1121) (.lf 1082)) (.nd 584
  (.lf 1177) (.nd 585 (.lf 606) (.lf 781)))) (.nd 588 (.nd 587 (.lf 901) (.lf 871)) (.nd 589 (.lf
  751) (.nd 590 (.lf 516) (.lf 679))))) (.nd 596 (.nd 593 (.nd 592 (.lf 756) (.lf 876)) (.nd 594
  (.lf 996) (.nd 595 (.lf 940) (.lf 820)))) (.nd 598 (.nd 597 (.lf 688) (.lf 498)) (.nd 599 (.lf
  734) (.nd 600 (.lf 854) (.lf 978))))))) (.nd 621 (.nd 611 (.nd 606 (.nd 603 (.nd 602 (.lf 858)
  (.lf 738)) (.nd 604 (.lf 1168) (.nd 605 (.lf 1086) (.lf 1159)))) (.nd 608 (.nd 607 (.lf 677)
  (.lf 767)) (.nd 609 (.lf 887) (.nd 610 (.lf 935) (.lf 815))))) (.nd 616 (.nd 613 (.nd 612 (.lf
  646) (.lf 747)) (.nd 614 (.lf 867) (.nd 615 (.lf 863) (.lf 743)))) (.nd 618 (.nd 617 (.lf 626)
  (.lf 801)) (.nd 619 (.lf 921) (.nd 620 (.lf 852) (.lf 732)))))) (.nd 631 (.nd 626 (.nd 623 (.nd
  622 (.lf 1106) (.lf 1157)) (.nd 624 (.lf 1126) (.nd 625 (.lf 712) (.lf 786)))) (.nd 628 (.nd 627
  (.lf 906) (.lf 918)) (.nd 629 (.lf 798) (.nd 630 (.lf 638) (.lf 749))))) (.nd 636 (.nd 633 (.nd
  632 (.lf 869) (.lf 945)) (.nd 634 (.lf 825) (.nd 635 (.lf 686) (.lf 770)))) (.nd 639 (.nd 637
  (.lf 890) (.nd 638 (.lf 895) (.lf 775))) (.nd 640 (.lf 1166) (.nd 641 (.lf 1192) (.lf
  1118)))))))
def i3VOrbGrpTree : LookupTree Nat :=
  .nd 321 (.nd 160 i3VOrbGrpTree_c0 (.nd 240 i3VOrbGrpTree_c1 i3VOrbGrpTree_c2)) (.nd 481
  i3VOrbGrpTree_c3 (.nd 561 i3VOrbGrpTree_c4 i3VOrbGrpTree_c5))

def i3GenActVTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 4104) (.lf 1053700)) (.nd 3 (.lf
  2103303) (.nd 4 (.lf 3152907) (.lf 5251073)))) (.nd 7 (.nd 6 (.lf 4204550) (.lf 7349253)) (.nd 8
  (.lf 6302722) (.nd 9 (.lf 9437184) (.lf 8390666))))) (.nd 15 (.nd 12 (.nd 11 (.lf 11535369) (.lf
  10488835)) (.nd 13 (.lf 12601364) (.nd 14 (.lf 16796689) (.lf 15746062)))) (.nd 17 (.nd 16 (.lf
  14713896) (.lf 13664290)) (.nd 18 (.lf 19943437) (.nd 19 (.lf 18915352) (.lf 17860633)))))) (.nd
  30 (.nd 25 (.nd 22 (.nd 21 (.lf 22034444) (.lf 20999206)) (.nd 23 (.lf 25201697) (.nd 24 (.lf
  24159264) (.lf 23090194)))) (.nd 27 (.nd 26 (.lf 27278355) (.lf 26246171)) (.nd 28 (.lf
  32530458) (.nd 29 (.lf 31479849) (.lf 30432295))))) (.nd 35 (.nd 32 (.nd 31 (.lf 29398046) (.lf
  28348453)) (.nd 33 (.lf 34641943) (.nd 34 (.lf 33580054) (.lf 36713488)))) (.nd 37 (.nd 36 (.lf
  35680292) (.lf 38823971)) (.nd 38 (.lf 37788703) (.nd 39 (.lf 40910869) (.lf 39876637)))))))
  (.nd 60 (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 43003919) (.lf 41972764)) (.nd 43 (.lf 44102724)
  (.nd 44 (.lf 54589509) (.lf 53541936)))) (.nd 47 (.nd 46 (.lf 59834431) (.lf 58786886)) (.nd 48
  (.lf 49350727) (.nd 49 (.lf 57731116) (.lf 56683587))))) (.nd 55 (.nd 52 (.nd 51 (.lf 55636026)
  (.lf 46257299)) (.nd 53 (.lf 45209748) (.nd 54 (.lf 52543611) (.lf 51496085)))) (.nd 57 (.nd 56
  (.lf 50448534) (.lf 48352402)) (.nd 58 (.lf 47304824) (.nd 59 (.lf 62987314) (.lf 62015577))))))
  (.nd 70 (.nd 65 (.nd 62 (.nd 61 (.lf 60940378) (.lf 69356623)) (.nd 63 (.lf 68309078) (.nd 64
  (.lf 67178541) (.lf 66186327)))) (.nd 67 (.nd 66 (.lf 65164376) (.lf 64116819)) (.nd 68 (.lf
  75569201) (.nd 69 (.lf 79736874) (.lf 78711851))))) (.nd 75 (.nd 72 (.nd 71 (.lf 77665326) (.lf
  76595247)) (.nd 73 (.lf 70378654) (.nd 74 (.lf 74552460) (.lf 73525404)))) (.nd 77 (.nd 76 (.lf
  72473757) (.lf 71401609)) (.nd 78 (.lf 82968693) (.nd 79 (.lf 81943670) (.lf 80815165))))))))
  (.nd 120 (.nd 100 (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 89284720) (.lf 88237169)) (.nd 83 (.lf
  87159922) (.nd 84 (.lf 86061122) (.lf 85092467)))) (.nd 87 (.nd 86 (.lf 84044916) (.lf
  95496254)) (.nd 88 (.lf 99671104) (.nd 89 (.lf 98643009) (.lf 97591355))))) (.nd 95 (.nd 92 (.nd
  91 (.lf 96521276) (.lf 90307705)) (.nd 93 (.lf 94480485) (.nd 94 (.lf 93450362) (.lf
  92403831)))) (.nd 97 (.nd 96 (.lf 91337824) (.lf 111234143)) (.nd 98 (.lf 110186655) (.nd 99
  (.lf 102847630) (.lf 116470939)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf 115423392) (.lf
  114375772)) (.nd 103 (.lf 107036817) (.nd 104 (.lf 113329313) (.lf 112281752)))) (.nd 107 (.nd
  106 (.lf 101847183) (.lf 100799622)) (.nd 108 (.lf 109189231) (.nd 109 (.lf 108141712) (.lf
  106038403))))) (.nd 115 (.nd 112 (.nd 111 (.lf 104990861) (.lf 103943275)) (.nd 113 (.lf
  119681104) (.nd 114 (.lf 118648913) (.lf 117529682)))) (.nd 117 (.nd 116 (.lf 123892820) (.lf
  122823765)) (.nd 118 (.lf 121727053) (.nd 119 (.lf 120748110) (.lf 130113630))))))) (.nd 140
  (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 134268985) (.lf 133260379)) (.nd 123 (.lf 132208733)
  (.nd 124 (.lf 131118133) (.lf 124923015)))) (.nd 127 (.nd 126 (.lf 129081473) (.lf 128065666))
  (.nd 128 (.lf 127019140) (.nd 129 (.lf 125930629) (.lf 137460861))))) (.nd 135 (.nd 132 (.nd 131
  (.lf 136477822) (.lf 135411821)) (.nd 133 (.lf 141721727) (.nd 134 (.lf 140603520) (.lf
  139609194)))) (.nd 137 (.nd 136 (.lf 138577020) (.lf 147945625)) (.nd 138 (.lf 152101964) (.nd
  139 (.lf 151088282) (.lf 150041751)))))) (.nd 150 (.nd 145 (.nd 142 (.nd 141 (.lf 148952137)
  (.lf 142752878)) (.nd 143 (.lf 146914402) (.nd 144 (.lf 145899625) (.lf 144847980)))) (.nd 147
  (.nd 146 (.lf 143764582) (.lf 158385208)) (.nd 148 (.lf 162572339) (.nd 149 (.lf 161524788) (.lf
  160479286))))) (.nd 155 (.nd 152 (.nd 151 (.lf 159431735) (.lf 153194635)) (.nd 153 (.lf
  157390952) (.nd 154 (.lf 156343432) (.lf 155288714)))) (.nd 157 (.nd 156 (.lf 154241123) (.lf
  166778954)) (.nd 158 (.lf 168878155) (.nd 159 (.lf 167825480) (.lf 163690593))))))))
def i3GenActVTree_c1 : LookupTree Nat :=
  .nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 165782628) (.lf 164737127)) (.nd 163
  (.lf 170102013) (.nd 164 (.lf 202608894) (.lf 201561268)))) (.nd 167 (.nd 166 (.lf 207853823)
  (.lf 206806272)) (.nd 168 (.lf 175350017) (.nd 169 (.lf 205759673) (.lf 204712194))))) (.nd 175
  (.nd 172 (.nd 171 (.lf 203664643) (.lf 219394277)) (.nd 173 (.lf 218346756) (.nd 174 (.lf
  181647621) (.lf 224640262)))) (.nd 177 (.nd 176 (.lf 223592711) (.lf 222545129)) (.nd 178 (.lf
  185846024) (.nd 179 (.lf 221498633) (.lf 220451082)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181
  (.lf 210987172) (.lf 209939704)) (.nd 183 (.lf 208892122) (.nd 184 (.lf 217281785) (.lf
  216234234)))) (.nd 187 (.nd 186 (.lf 215186600) (.lf 214139103)) (.nd 188 (.lf 213091579) (.nd
  189 (.lf 212044028) (.lf 227793164))))) (.nd 195 (.nd 192 (.nd 191 (.lf 226745613) (.lf
  225694987)) (.nd 193 (.lf 172415543) (.nd 194 (.lf 171367992) (.lf 178709049)))) (.nd 197 (.nd
  196 (.lf 177661498) (.lf 176613947)) (.nd 198 (.lf 174517820) (.nd 199 (.lf 173470269) (.lf
  191273421))))))) (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf 190225982) (.lf 189178431))
  (.nd 203 (.lf 197568064) (.nd 204 (.lf 196520513) (.lf 195472848)))) (.nd 207 (.nd 206 (.lf
  194425410) (.lf 193377859)) (.nd 208 (.lf 192330308) (.nd 209 (.lf 180796978) (.lf
  179749317))))) (.nd 215 (.nd 212 (.nd 211 (.lf 188139059) (.lf 187091508)) (.nd 213 (.lf
  184995273) (.nd 214 (.lf 183947829) (.lf 182900278)))) (.nd 217 (.nd 216 (.lf 200736326) (.lf
  199685703)) (.nd 218 (.lf 198638149) (.nd 219 (.lf 230954166) (.lf 230213966)))))) (.nd 230 (.nd
  225 (.nd 222 (.nd 221 (.lf 229053775) (.lf 237555024)) (.nd 223 (.lf 236507473) (.nd 224 (.lf
  235151546) (.lf 234300754)))) (.nd 227 (.nd 226 (.lf 233362771) (.lf 232315220)) (.nd 228 (.lf
  250141990) (.nd 229 (.lf 249094466) (.lf 247723179))))) (.nd 235 (.nd 232 (.nd 231 (.lf
  256435523) (.lf 255387972)) (.nd 233 (.lf 254340394) (.nd 234 (.lf 252970160) (.lf 252244293))))
  (.nd 237 (.nd 236 (.lf 251196742) (.lf 240596295)) (.nd 238 (.lf 239663432) (.nd 239 (.lf
  238615862) (.lf 247005513)))))))
def i3GenActVTree_c2 : LookupTree Nat :=
  .nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf 245957962) (.lf 244793675)) (.nd 243
  (.lf 243861819) (.nd 244 (.lf 242814284) (.lf 241766733)))) (.nd 247 (.nd 246 (.lf 259593559)
  (.lf 258546005)) (.nd 248 (.lf 257498454) (.nd 249 (.lf 283381941) (.lf 287578295))))) (.nd 255
  (.nd 252 (.nd 251 (.lf 286530744) (.lf 285484219)) (.nd 253 (.lf 284436668) (.nd 254 (.lf
  296915106) (.lf 295952547)))) (.nd 257 (.nd 256 (.lf 302245029) (.lf 301197478)) (.nd 258 (.lf
  300064935) (.nd 259 (.lf 299101353) (.lf 298053802)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261
  (.lf 289667244) (.lf 288542893)) (.nd 263 (.lf 294911150) (.nd 264 (.lf 293863599) (.lf
  292742321)))) (.nd 267 (.nd 266 (.lf 291768498) (.lf 290720947)) (.nd 268 (.lf 305411263) (.nd
  269 (.lf 304360637) (.lf 303313086))))) (.nd 275 (.nd 272 (.nd 271 (.lf 260512360) (.lf
  264707689)) (.nd 273 (.lf 263660138) (.nd 274 (.lf 262613611) (.lf 261566060)))) (.nd 277 (.nd
  276 (.lf 274064915) (.lf 273101406)) (.nd 278 (.lf 279394911) (.nd 279 (.lf 278347360) (.lf
  277214742))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf 276252257) (.lf 275204706))
  (.nd 283 (.lf 266797667) (.nd 284 (.lf 265665035) (.lf 272041572)))) (.nd 287 (.nd 286 (.lf
  270994021) (.lf 269864463)) (.nd 288 (.lf 268897894) (.nd 289 (.lf 267850343) (.lf
  282546799))))) (.nd 295 (.nd 292 (.nd 291 (.lf 281499245) (.lf 280448622)) (.nd 293 (.lf
  308776374) (.nd 294 (.lf 307831223) (.lf 306466019)))) (.nd 297 (.nd 296 (.lf 315172280) (.lf
  314124729)) (.nd 298 (.lf 312973754) (.nd 299 (.lf 311713000) (.lf 310980027)))))) (.nd 310 (.nd
  305 (.nd 302 (.nd 301 (.lf 309932476) (.lf 327759270)) (.nd 303 (.lf 326711719) (.nd 304 (.lf
  325545384) (.lf 334052777)))) (.nd 307 (.nd 306 (.lf 333005226) (.lf 331957675)) (.nd 308 (.lf
  330792364) (.nd 309 (.lf 329861549) (.lf 328813998))))) (.nd 315 (.nd 312 (.nd 311 (.lf
  318008558) (.lf 317280687)) (.nd 313 (.lf 316233136) (.nd 314 (.lf 324622769) (.lf 323575218))))
  (.nd 318 (.nd 316 (.lf 322205938) (.nd 317 (.lf 321479091) (.lf 320431540))) (.nd 319 (.lf
  319383989) (.nd 320 (.lf 337210815) (.lf 336163261)))))))
def i3GenActVTree_c3 : LookupTree Nat :=
  .nd 401 (.nd 361 (.nd 341 (.nd 331 (.nd 326 (.nd 323 (.nd 322 (.lf 335115710) (.lf 360992996))
  (.nd 324 (.lf 365188326) (.nd 325 (.lf 364140775) (.lf 363094250)))) (.nd 328 (.nd 327 (.lf
  362046699) (.lf 374547692)) (.nd 329 (.lf 373582061) (.nd 330 (.lf 379875567) (.lf
  378828016))))) (.nd 336 (.nd 333 (.nd 332 (.lf 377697521) (.lf 376732915)) (.nd 334 (.lf
  375685364) (.nd 335 (.lf 367278299) (.lf 366149852)))) (.nd 338 (.nd 337 (.lf 372522205) (.lf
  371474654)) (.nd 339 (.lf 370348256) (.nd 340 (.lf 369378529) (.lf 368330978)))))) (.nd 351 (.nd
  346 (.nd 343 (.nd 342 (.lf 383027446) (.lf 381979895)) (.nd 344 (.lf 380929269) (.nd 345 (.lf
  338135494) (.lf 342331847)))) (.nd 348 (.nd 347 (.lf 341284296) (.lf 340237770)) (.nd 349 (.lf
  339190219) (.nd 350 (.lf 351679865) (.lf 350706124))))) (.nd 356 (.nd 353 (.nd 352 (.lf
  356998606) (.lf 355951055)) (.nd 354 (.lf 354828669) (.nd 355 (.lf 353854929) (.lf 352807378))))
  (.nd 358 (.nd 357 (.lf 344420800) (.lf 343304558)) (.nd 359 (.lf 349664705) (.nd 360 (.lf
  348617154) (.lf 347503987))))))) (.nd 381 (.nd 371 (.nd 366 (.nd 363 (.nd 362 (.lf 346522051)
  (.lf 345474500)) (.nd 364 (.lf 360164820) (.nd 365 (.lf 359114197) (.lf 358066643)))) (.nd 368
  (.nd 367 (.lf 416602469) (.lf 415555184)) (.nd 369 (.lf 386196001) (.nd 370 (.lf 421848689) (.lf
  420801138))))) (.nd 376 (.nd 373 (.nd 372 (.lf 419753320) (.lf 390394405)) (.nd 374 (.lf
  418707059) (.nd 375 (.lf 417659508) (.lf 432312917)))) (.nd 378 (.nd 377 (.lf 431265397) (.lf
  430217565)) (.nd 379 (.lf 438607478) (.nd 380 (.lf 437559927) (.lf 436512344)))))) (.nd 391 (.nd
  386 (.nd 383 (.nd 382 (.lf 435464545) (.lf 434417272)) (.nd 384 (.lf 433369721) (.nd 385 (.lf
  402961961) (.lf 423934586)))) (.nd 388 (.nd 387 (.lf 422886989) (.lf 429179515)) (.nd 389 (.lf
  428131964) (.nd 390 (.lf 408209964) (.lf 427085393))))) (.nd 396 (.nd 393 (.nd 392 (.lf
  426037885) (.lf 424990334)) (.nd 394 (.lf 441779839) (.nd 395 (.lf 440729216) (.lf 439681665))))
  (.nd 398 (.nd 397 (.lf 385340962) (.lf 384293372)) (.nd 399 (.lf 392683043) (.nd 400 (.lf
  391635492) (.lf 389539328)))))))) (.nd 441 (.nd 421 (.nd 411 (.nd 406 (.nd 403 (.nd 402 (.lf
  388491814) (.lf 387444263)) (.nd 404 (.lf 405270940) (.nd 405 (.lf 404223528) (.lf 411564586))))
  (.nd 408 (.nd 407 (.lf 410517035) (.lf 409469344)) (.nd 409 (.lf 407373357) (.nd 410 (.lf
  406325806) (.lf 395817454))))) (.nd 416 (.nd 413 (.nd 412 (.lf 394769948) (.lf 393722259)) (.nd
  414 (.lf 402112029) (.nd 415 (.lf 401064478) (.lf 400016882)))) (.nd 418 (.nd 417 (.lf
  398969239) (.lf 397921823)) (.nd 419 (.lf 396874272) (.nd 420 (.lf 414716464) (.lf
  413668913)))))) (.nd 431 (.nd 426 (.nd 423 (.nd 422 (.lf 412618287) (.lf 445140269)) (.nd 424
  (.lf 444168494) (.nd 425 (.lf 442834223) (.lf 451509552)))) (.nd 428 (.nd 427 (.lf 450462001)
  (.lf 449337650)) (.nd 429 (.lf 448081203) (.nd 430 (.lf 447317300) (.lf 446269749))))) (.nd 436
  (.nd 433 (.nd 432 (.lf 460950839) (.lf 459812152)) (.nd 434 (.lf 466194745) (.nd 435 (.lf
  465147194) (.lf 464010556)))) (.nd 438 (.nd 437 (.lf 463051069) (.lf 462003518)) (.nd 439 (.lf
  453328164) (.nd 440 (.lf 452567333) (.lf 458859815))))))) (.nd 461 (.nd 451 (.nd 446 (.nd 443
  (.nd 442 (.lf 457812264) (.lf 456476969)) (.nd 444 (.lf 455716139) (.nd 445 (.lf 454668588) (.lf
  469349696)))) (.nd 448 (.nd 447 (.lf 468302145) (.lf 467254591)) (.nd 449 (.lf 493166948) (.nd
  450 (.lf 497362278) (.lf 496314727))))) (.nd 456 (.nd 453 (.nd 452 (.lf 495268201) (.lf
  494220650)) (.nd 454 (.lf 506648785) (.nd 455 (.lf 505755992) (.lf 512049497)))) (.nd 458 (.nd
  457 (.lf 511001946) (.lf 509798612)) (.nd 459 (.lf 508906843) (.nd 460 (.lf 507859292) (.lf
  499452254)))))) (.nd 471 (.nd 466 (.nd 463 (.nd 462 (.lf 498248903) (.lf 504696159)) (.nd 464
  (.lf 503648608) (.nd 465 (.lf 502448332) (.lf 501552482)))) (.nd 468 (.nd 467 (.lf 500504931)
  (.lf 515201389)) (.nd 469 (.lf 514153835) (.nd 470 (.lf 513103212) (.lf 470305277))))) (.nd 476
  (.nd 473 (.nd 472 (.lf 474501630) (.lf 473454079)) (.nd 474 (.lf 472407553) (.nd 475 (.lf
  471360002) (.lf 483789292)))) (.nd 478 (.nd 477 (.lf 482875885) (.lf 489168367)) (.nd 479 (.lf
  488120816) (.nd 480 (.lf 486939121) (.lf 486024691))))))))
def i3GenActVTree_c4 : LookupTree Nat :=
  .nd 521 (.nd 501 (.nd 491 (.nd 486 (.nd 483 (.nd 482 (.lf 484977140) (.lf 476590581)) (.nd 484
  (.lf 475389430) (.nd 485 (.lf 481834487) (.lf 480786936)))) (.nd 488 (.nd 487 (.lf 479588857)
  (.lf 478691834)) (.nd 489 (.lf 477644283) (.nd 490 (.lf 492334597) (.lf 491283971))))) (.nd 496
  (.nd 493 (.nd 492 (.lf 490236420) (.lf 518362587)) (.nd 494 (.lf 517587420) (.nd 495 (.lf
  516457882) (.lf 524928477)))) (.nd 498 (.nd 497 (.lf 523880926) (.lf 522559967)) (.nd 499 (.lf
  521704863) (.nd 500 (.lf 520736224) (.lf 519688673)))))) (.nd 511 (.nd 506 (.nd 503 (.nd 502
  (.lf 534369762) (.lf 533034467)) (.nd 504 (.lf 539613668) (.nd 505 (.lf 538566117) (.lf
  537232870)))) (.nd 508 (.nd 507 (.lf 536469991) (.lf 535422440)) (.nd 509 (.lf 526951821) (.nd
  510 (.lf 525986262) (.lf 532278743))))) (.nd 516 (.nd 513 (.nd 512 (.lf 531231192) (.lf
  530100624)) (.nd 514 (.lf 529135065) (.nd 515 (.lf 528087514) (.lf 542768618)))) (.nd 518 (.nd
  517 (.lf 541721067) (.lf 540673513)) (.nd 519 (.lf 566596174) (.nd 520 (.lf 570792527) (.lf
  569744976))))))) (.nd 541 (.nd 531 (.nd 526 (.nd 523 (.nd 522 (.lf 568698450) (.lf 567650899))
  (.nd 524 (.lf 580076827) (.nd 525 (.lf 579166804) (.lf 585459286)))) (.nd 528 (.nd 527 (.lf
  584411735) (.lf 583225630)) (.nd 529 (.lf 582315609) (.nd 530 (.lf 581268058) (.lf
  572881480))))) (.nd 536 (.nd 533 (.nd 532 (.lf 571677971) (.lf 578125385)) (.nd 534 (.lf
  577077834) (.nd 535 (.lf 575877399) (.lf 574982731)))) (.nd 538 (.nd 537 (.lf 573935180) (.lf
  588625500)) (.nd 539 (.lf 587574877) (.nd 540 (.lf 586527323) (.lf 543721883)))))) (.nd 551 (.nd
  546 (.nd 543 (.nd 542 (.lf 547917213) (.lf 546869662)) (.nd 544 (.lf 545823137) (.nd 545 (.lf
  544775586) (.lf 557216112)))) (.nd 548 (.nd 547 (.lf 556310924) (.lf 562604430)) (.nd 549 (.lf
  561556879) (.nd 550 (.lf 560365940) (.lf 559461777))))) (.nd 556 (.nd 553 (.nd 552 (.lf
  558414226) (.lf 550007188)) (.nd 554 (.lf 548818304) (.nd 555 (.lf 555251093) (.lf 554203542))))
  (.nd 558 (.nd 557 (.lf 553016709) (.lf 552107416)) (.nd 559 (.lf 551059865) (.nd 560 (.lf
  565756325) (.lf 564708771)))))))
def i3GenActVTree_c5 : LookupTree Nat :=
  .nd 601 (.nd 581 (.nd 571 (.nd 566 (.nd 563 (.nd 562 (.lf 563658148) (.lf 612553936)) (.nd 564
  (.lf 616750290) (.nd 565 (.lf 615702739) (.lf 614657237)))) (.nd 568 (.nd 567 (.lf 613609686)
  (.lf 626165952)) (.nd 569 (.lf 625118401) (.nd 570 (.lf 631411906) (.lf 630364355))))) (.nd 576
  (.nd 573 (.nd 572 (.lf 629316804) (.lf 628270277)) (.nd 574 (.lf 627222726) (.nd 575 (.lf
  618836168) (.lf 617788617)))) (.nd 578 (.nd 577 (.lf 624081098) (.lf 623033547)) (.nd 579 (.lf
  621987021) (.nd 580 (.lf 620939470) (.lf 619891919)))))) (.nd 591 (.nd 586 (.nd 583 (.nd 582
  (.lf 634584281) (.lf 633533655)) (.nd 584 (.lf 632486104) (.nd 585 (.lf 589685266) (.lf
  593881620)))) (.nd 588 (.nd 587 (.lf 592834069) (.lf 591788567)) (.nd 589 (.lf 590741016) (.nd
  590 (.lf 603324802) (.lf 602277382))))) (.nd 596 (.nd 593 (.nd 592 (.lf 608570887) (.lf
  607523336)) (.nd 594 (.lf 606475654) (.nd 595 (.lf 605429257) (.lf 604381706)))) (.nd 598 (.nd
  597 (.lf 595967500) (.lf 594919799)) (.nd 599 (.lf 601212429) (.nd 600 (.lf 600164878) (.lf
  599118204))))))) (.nd 621 (.nd 611 (.nd 606 (.nd 603 (.nd 602 (.lf 598070800) (.lf 597023249))
  (.nd 604 (.lf 611723803) (.nd 605 (.lf 610676249) (.lf 609625626)))) (.nd 608 (.nd 607 (.lf
  654516500) (.lf 658712853)) (.nd 609 (.lf 657665302) (.nd 610 (.lf 656619800) (.lf
  655572249))))) (.nd 616 (.nd 613 (.nd 612 (.lf 665010458) (.lf 669206812)) (.nd 614 (.lf
  668159261) (.nd 615 (.lf 667112735) (.lf 666065184)))) (.nd 618 (.nd 617 (.lf 659752206) (.lf
  663947535)) (.nd 619 (.lf 662899984) (.nd 620 (.lf 661853457) (.lf 660805906)))))) (.nd 631 (.nd
  626 (.nd 623 (.nd 622 (.lf 672358690) (.lf 671311139)) (.nd 624 (.lf 670260513) (.nd 625 (.lf
  635858287) (.lf 640054641)))) (.nd 628 (.nd 627 (.lf 639007090) (.lf 637961589)) (.nd 629 (.lf
  636914038) (.nd 630 (.lf 646328696) (.lf 650525050))))) (.nd 636 (.nd 633 (.nd 632 (.lf
  649477499) (.lf 648430974)) (.nd 634 (.lf 647383423) (.nd 635 (.lf 641094017) (.lf 645289347))))
  (.nd 639 (.nd 637 (.lf 644241796) (.nd 638 (.lf 643195271) (.lf 642147720))) (.nd 640 (.lf
  653694345) (.nd 641 (.lf 652643722) (.lf 651596171)))))))
def i3GenActVTree : LookupTree Nat :=
  .nd 321 (.nd 160 i3GenActVTree_c0 (.nd 240 i3GenActVTree_c1 i3GenActVTree_c2)) (.nd 481
  i3GenActVTree_c3 (.nd 561 i3GenActVTree_c4 i3GenActVTree_c5))

def i3TriTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 166052) (.lf 196770)) (.nd 3 (.lf
  168154) (.nd 4 (.lf 225472) (.lf 223452)))) (.nd 7 (.nd 6 (.lf 1223853) (.lf 1349803)) (.nd 8
  (.lf 1225937) (.nd 9 (.lf 1262884) (.lf 1347878))))) (.nd 15 (.nd 12 (.nd 11 (.lf 2472304) (.lf
  2531694)) (.nd 13 (.lf 2474381) (.nd 14 (.lf 2504102) (.lf 2529704)))) (.nd 17 (.nd 16 (.lf
  3539330) (.lf 3558784)) (.nd 18 (.lf 3541484) (.nd 19 (.lf 3651987) (.lf 3650030)))))) (.nd 30
  (.nd 25 (.nd 22 (.nd 21 (.lf 4426981) (.lf 4643043)) (.nd 23 (.lf 4429061) (.nd 24 (.lf 4462021)
  (.lf 4658614)))) (.nd 27 (.nd 26 (.lf 5484782) (.lf 5524716)) (.nd 28 (.lf 5487024) (.nd 29 (.lf
  5737747) (.lf 5685731))))) (.nd 35 (.nd 32 (.nd 31 (.lf 6609208) (.lf 6626614)) (.nd 33 (.lf
  6611446) (.nd 34 (.lf 6835527) (.lf 6806035)))) (.nd 37 (.nd 36 (.lf 7648559) (.lf 7860525))
  (.nd 38 (.lf 7650661) (.nd 39 (.lf 7706145) (.lf 7898620))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42
  (.nd 41 (.lf 8573110) (.lf 8647860)) (.nd 43 (.lf 8575311) (.nd 44 (.lf 8969469) (.lf
  8732215)))) (.nd 47 (.nd 46 (.lf 9641161) (.lf 9794759)) (.nd 48 (.lf 9643291) (.nd 49 (.lf
  9727573) (.lf 10048861))))) (.nd 55 (.nd 52 (.nd 51 (.lf 10870137) (.lf 11021687)) (.nd 53 (.lf
  10872269) (.nd 54 (.lf 10958399) (.lf 11075083)))) (.nd 57 (.nd 56 (.lf 11954588) (.lf
  12021146)) (.nd 58 (.lf 11956777) (.nd 59 (.lf 12137947) (.lf 12101197)))))) (.nd 70 (.nd 65
  (.nd 62 (.nd 61 (.lf 12752039) (.lf 12766373)) (.nd 63 (.lf 12754118) (.nd 64 (.lf 12764339)
  (.lf 12798129)))) (.nd 67 (.nd 66 (.lf 12785874) (.lf 13809840)) (.nd 68 (.lf 13824174) (.nd 69
  (.lf 13812038) (.lf 13822140))))) (.nd 75 (.nd 72 (.nd 71 (.lf 13975738) (.lf 13965648)) (.nd 73
  (.lf 14852266) (.nd 74 (.lf 14935208) (.lf 14854327)))) (.nd 77 (.nd 76 (.lf 14867641) (.lf
  14869763)) (.nd 78 (.lf 14945529) (.nd 79 (.lf 15927492) (.lf 15940802)))))))) (.nd 120 (.nd 100
  (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 15929618) (.lf 15938767)) (.nd 83 (.lf 16019661) (.nd 84
  (.lf 16009500) (.lf 16984268)))) (.nd 87 (.nd 86 (.lf 16996554) (.lf 16986467)) (.nd 88 (.lf
  16994518) (.nd 89 (.lf 17130708) (.lf 17141081))))) (.nd 95 (.nd 92 (.nd 91 (.lf 18052319) (.lf
  18066653)) (.nd 93 (.lf 18054396) (.nd 94 (.lf 18064619) (.lf 18094313)))) (.nd 97 (.nd 96 (.lf
  18084102) (.lf 19110120)) (.nd 98 (.lf 19124454) (.nd 99 (.lf 19112380) (.lf 19122420)))))) (.nd
  110 (.nd 105 (.nd 102 (.nd 101 (.lf 19318002) (.lf 19329457)) (.nd 103 (.lf 20152546) (.nd 104
  (.lf 20200672) (.lf 20154607)))) (.nd 107 (.nd 106 (.lf 20167921) (.lf 20170009)) (.nd 108 (.lf
  20210959) (.nd 109 (.lf 21232897) (.lf 21244159))))) (.nd 115 (.nd 112 (.nd 111 (.lf 21235261)
  (.lf 21242122)) (.nd 113 (.lf 21548296) (.nd 114 (.lf 21558835) (.lf 22304023)))) (.nd 117 (.nd
  116 (.lf 22315285) (.lf 22306380)) (.nd 118 (.lf 22313248) (.nd 119 (.lf 22632734) (.lf
  22622806))))))) (.nd 140 (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 23371049) (.lf 23385383)) (.nd
  123 (.lf 23373148) (.nd 124 (.lf 23383349) (.lf 23435571)))) (.nd 127 (.nd 126 (.lf 23425382)
  (.lf 24428850)) (.nd 128 (.lf 24443184) (.nd 129 (.lf 24431106) (.lf 24441150))))) (.nd 135 (.nd
  132 (.nd 131 (.lf 24632636) (.lf 24644087)) (.nd 133 (.lf 25471276) (.nd 134 (.lf 25496874) (.lf
  25473337)))) (.nd 137 (.nd 136 (.lf 25486651) (.lf 25488717)) (.nd 138 (.lf 25507139) (.nd 139
  (.lf 26551627) (.lf 26562889)))))) (.nd 150 (.nd 145 (.nd 142 (.nd 141 (.lf 26553954) (.lf
  26560852)) (.nd 143 (.lf 26846546) (.nd 144 (.lf 26839657) (.lf 27622753)))) (.nd 147 (.nd 146
  (.lf 27634015) (.lf 27625081)) (.nd 148 (.lf 27631978) (.nd 149 (.lf 27903336) (.lf
  27911793))))) (.nd 155 (.nd 152 (.nd 151 (.lf 28689779) (.lf 28704113)) (.nd 153 (.lf 28691908)
  (.nd 154 (.lf 28702079) (.lf 28785021)))) (.nd 157 (.nd 156 (.lf 28774862) (.lf 29747580)) (.nd
  158 (.lf 29761914) (.nd 159 (.lf 29749777) (.lf 29759880))))))))
def i3TriTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 29891974) (.lf 29902343))
  (.nd 163 (.lf 30790006) (.nd 164 (.lf 30816628) (.lf 30792067)))) (.nd 167 (.nd 166 (.lf
  30805381) (.lf 30807449)) (.nd 168 (.lf 30827918) (.nd 169 (.lf 31872407) (.lf 31885717)))))
  (.nd 175 (.nd 172 (.nd 171 (.lf 31874592) (.lf 31883682)) (.nd 173 (.lf 32024992) (.nd 174 (.lf
  32014890) (.lf 32915858)))) (.nd 177 (.nd 176 (.lf 32988560) (.lf 32917917)) (.nd 178 (.lf
  32929183) (.nd 179 (.lf 32931297) (.lf 32998871)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf
  33990059) (.lf 34002345)) (.nd 183 (.lf 33992154) (.nd 184 (.lf 34000309) (.lf 34050483)))) (.nd
  187 (.nd 186 (.lf 34040292) (.lf 35041710)) (.nd 188 (.lf 35063212) (.nd 189 (.lf 35043768) (.lf
  35054010))))) (.nd 195 (.nd 192 (.nd 191 (.lf 35056075) (.lf 35073473)) (.nd 193 (.lf 36117961)
  (.nd 194 (.lf 36129223) (.lf 36120118)))) (.nd 197 (.nd 196 (.lf 36127186) (.lf 36241872)) (.nd
  198 (.lf 36231744) (.nd 199 (.lf 37189087) (.lf 37200349))))))) (.nd 220 (.nd 210 (.nd 205 (.nd
  202 (.nd 201 (.lf 37191251) (.lf 37198312)) (.nd 203 (.lf 37299686) (.nd 204 (.lf 37310025) (.lf
  38256113)))) (.nd 207 (.nd 206 (.lf 38268399) (.lf 38258186)) (.nd 208 (.lf 38266363) (.nd 209
  (.lf 38294009) (.lf 38283796))))) (.nd 215 (.nd 212 (.nd 211 (.lf 39307764) (.lf 39351794)) (.nd
  213 (.lf 39309822) (.nd 214 (.lf 39320064) (.lf 39322151)))) (.nd 217 (.nd 216 (.lf 39362077)
  (.lf 40384015)) (.nd 218 (.lf 40395277) (.nd 219 (.lf 40386151) (.lf 40393240)))))) (.nd 230
  (.nd 225 (.nd 222 (.nd 221 (.lf 40467990) (.lf 40476255)) (.nd 223 (.lf 41455141) (.nd 224 (.lf
  41466403) (.lf 41457268)))) (.nd 227 (.nd 226 (.lf 41464366) (.lf 41545260)) (.nd 228 (.lf
  41538171) (.nd 229 (.lf 42526267) (.lf 42537529))))) (.nd 235 (.nd 232 (.nd 231 (.lf 42528364)
  (.lf 42535492)) (.nd 233 (.lf 42570306) (.nd 234 (.lf 42578532) (.lf 43597393)))) (.nd 237 (.nd
  236 (.lf 43608655) (.lf 43599486)) (.nd 238 (.lf 43606618) (.nd 239 (.lf 43637336) (.lf
  43645558)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf 44207266) (.lf
  44206273)) (.nd 243 (.lf 44210339) (.nd 244 (.lf 44211366) (.lf 44242087)))) (.nd 247 (.nd 246
  (.lf 44238021) (.lf 45258917)) (.nd 248 (.lf 45257917) (.nd 249 (.lf 45261990) (.lf
  45263017))))) (.nd 255 (.nd 252 (.nd 251 (.lf 45284522) (.lf 45282495)) (.nd 253 (.lf 46305443)
  (.nd 254 (.lf 46304425) (.lf 46391460)))) (.nd 257 (.nd 256 (.lf 46310568) (.lf 46309626)) (.nd
  258 (.lf 46393592) (.nd 259 (.lf 47362219) (.lf 47361346)))))) (.nd 270 (.nd 265 (.nd 262 (.nd
  261 (.lf 47365292) (.lf 47366319)) (.nd 263 (.lf 47518896) (.nd 264 (.lf 47515973) (.lf
  48413870)))) (.nd 267 (.nd 266 (.lf 48412862) (.lf 48416943)) (.nd 268 (.lf 48417970) (.nd 269
  (.lf 48428211) (.lf 48429245))))) (.nd 275 (.nd 272 (.nd 271 (.lf 49460396) (.lf 49459378)) (.nd
  273 (.lf 49496237) (.nd 274 (.lf 49465521) (.lf 49464531)))) (.nd 277 (.nd 276 (.lf 49499344)
  (.lf 50517172)) (.nd 278 (.lf 50516222) (.nd 279 (.lf 50520245) (.lf 50521272))))))) (.nd 300
  (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf 50596025) (.lf 50592002)) (.nd 283 (.lf 51568823) (.nd
  284 (.lf 51567807) (.lf 51571896)))) (.nd 287 (.nd 286 (.lf 51572923) (.lf 51574972)) (.nd 288
  (.lf 51575998) (.nd 289 (.lf 52615349) (.lf 52614331))))) (.nd 295 (.nd 292 (.nd 291 (.lf
  52770998) (.lf 52620474)) (.nd 293 (.lf 52619601) (.nd 294 (.lf 52774222) (.lf 53675200)))) (.nd
  297 (.nd 296 (.lf 53674254) (.lf 53677249)) (.nd 298 (.lf 53678275) (.nd 299 (.lf 53757124) (.lf
  53754129)))))) (.nd 310 (.nd 305 (.nd 302 (.nd 301 (.lf 54725826) (.lf 54724823)) (.nd 303 (.lf
  54727875) (.nd 304 (.lf 54728901) (.lf 54748358)))) (.nd 307 (.nd 306 (.lf 54746329) (.lf
  55779527)) (.nd 308 (.lf 55778654) (.nd 309 (.lf 55782600) (.lf 55783627))))) (.nd 315 (.nd 312
  (.nd 311 (.lf 55937228) (.lf 55933282)) (.nd 313 (.lf 56831178) (.nd 314 (.lf 56830168) (.lf
  56834251)))) (.nd 317 (.nd 316 (.lf 56835278) (.lf 56843471)) (.nd 318 (.lf 56844503) (.nd 319
  (.lf 57877704) (.lf 57876686))))))))
def i3TriTree_c2 : LookupTree Nat :=
  .nd 400 (.nd 360 (.nd 340 (.nd 330 (.nd 325 (.nd 322 (.nd 321 (.lf 57960649) (.lf 57882829))
  (.nd 323 (.lf 57881885) (.nd 324 (.lf 57963802) (.lf 58936530)))) (.nd 327 (.nd 326 (.lf
  58935513) (.lf 58938579)) (.nd 328 (.lf 58939605) (.nd 329 (.lf 58941654) (.lf 58942680)))))
  (.nd 335 (.nd 332 (.nd 331 (.lf 59983056) (.lf 59982037)) (.nd 333 (.lf 60121297) (.nd 334 (.lf
  59987156) (.lf 59986266)))) (.nd 337 (.nd 336 (.lf 60123480) (.lf 61041882)) (.nd 338 (.lf
  61040888) (.nd 339 (.lf 61044955) (.lf 61045982)))))) (.nd 350 (.nd 345 (.nd 342 (.nd 341 (.lf
  61074655) (.lf 61071611)) (.nd 343 (.lf 62093533) (.nd 344 (.lf 62092533) (.lf 62096606)))) (.nd
  347 (.nd 346 (.lf 62097633) (.lf 62119138)) (.nd 348 (.lf 62117111) (.nd 349 (.lf 63140059) (.lf
  63139041))))) (.nd 355 (.nd 352 (.nd 351 (.lf 63191260) (.lf 63145184)) (.nd 353 (.lf 63144208)
  (.nd 354 (.lf 63193358) (.lf 64196835)))) (.nd 357 (.nd 356 (.lf 64196023) (.lf 64199908)) (.nd
  358 (.lf 64200935) (.nd 359 (.lf 64417000) (.lf 64413115))))))) (.nd 380 (.nd 370 (.nd 365 (.nd
  362 (.nd 361 (.lf 65248486) (.lf 65247478)) (.nd 363 (.lf 65251559) (.nd 364 (.lf 65252586) (.lf
  65262827)))) (.nd 367 (.nd 366 (.lf 65263861) (.lf 66295012)) (.nd 368 (.lf 66293994) (.nd 369
  (.lf 66326757) (.lf 66300137))))) (.nd 375 (.nd 372 (.nd 371 (.lf 66299143) (.lf 66329860)) (.nd
  373 (.lf 67351788) (.nd 374 (.lf 67350804) (.lf 67354861)))) (.nd 377 (.nd 376 (.lf 67355888)
  (.lf 67395825)) (.nd 378 (.lf 67391768) (.nd 379 (.lf 68403439) (.lf 68402423)))))) (.nd 390
  (.nd 385 (.nd 382 (.nd 381 (.lf 68406512) (.lf 68407539)) (.nd 383 (.lf 68409588) (.nd 384 (.lf
  68410614) (.lf 69449965)))) (.nd 387 (.nd 386 (.lf 69448947) (.lf 69647598)) (.nd 388 (.lf
  69455090) (.nd 389 (.lf 69454258) (.lf 69650863))))) (.nd 395 (.nd 392 (.nd 391 (.lf 70510841)
  (.lf 70509835)) (.nd 393 (.lf 70511866) (.nd 394 (.lf 70512891) (.lf 70530300)))) (.nd 397 (.nd
  396 (.lf 70528269) (.lf 71563517)) (.nd 398 (.lf 71562808) (.nd 399 (.lf 71565566) (.lf
  71566592)))))))) (.nd 440 (.nd 420 (.nd 410 (.nd 405 (.nd 402 (.nd 401 (.lf 71889153) (.lf
  71885372)) (.nd 403 (.lf 72614143) (.nd 404 (.lf 72613132) (.lf 72616192)))) (.nd 407 (.nd 406
  (.lf 72617218) (.lf 72625411)) (.nd 408 (.lf 72626443) (.nd 409 (.lf 73669894) (.lf
  73668877))))) (.nd 415 (.nd 412 (.nd 411 (.lf 73671943) (.lf 73672969)) (.nd 413 (.lf 73675018)
  (.nd 414 (.lf 73676044) (.lf 74716420)))) (.nd 417 (.nd 416 (.lf 74715401) (.lf 75024645)) (.nd
  418 (.lf 74720520) (.nd 419 (.lf 74719796) (.lf 75026994)))))) (.nd 430 (.nd 425 (.nd 422 (.nd
  421 (.lf 75776271) (.lf 75775265)) (.nd 423 (.lf 75777296) (.nd 424 (.lf 75778321) (.lf
  75795730)))) (.nd 427 (.nd 426 (.lf 75793699) (.lf 76828947)) (.nd 428 (.lf 76828232) (.nd 429
  (.lf 76830996) (.lf 76832022))))) (.nd 435 (.nd 432 (.nd 431 (.lf 77147415) (.lf 77144651)) (.nd
  433 (.lf 77879573) (.nd 434 (.lf 77878562) (.lf 77881622)))) (.nd 437 (.nd 436 (.lf 77882648)
  (.lf 77890841)) (.nd 438 (.lf 77891873) (.nd 439 (.lf 78935324) (.lf 78934307))))))) (.nd 460
  (.nd 450 (.nd 445 (.nd 442 (.nd 441 (.lf 78937373) (.lf 78938399)) (.nd 443 (.lf 78940448) (.nd
  444 (.lf 78941474) (.lf 79981850)))) (.nd 447 (.nd 446 (.lf 79980831) (.lf 80302363)) (.nd 448
  (.lf 79985950) (.nd 449 (.lf 79985239) (.lf 80305748))))) (.nd 455 (.nd 452 (.nd 451 (.lf
  81040676) (.lf 81039704)) (.nd 453 (.lf 81043749) (.nd 454 (.lf 81044776) (.lf 81095977)))) (.nd
  457 (.nd 456 (.lf 81092955) (.lf 82092327)) (.nd 458 (.lf 82091327) (.nd 459 (.lf 82095400) (.lf
  82096427)))))) (.nd 470 (.nd 465 (.nd 462 (.nd 461 (.lf 82117932) (.lf 82115905)) (.nd 463 (.lf
  83138853) (.nd 464 (.lf 83137835) (.lf 83167526)))) (.nd 467 (.nd 466 (.lf 83143978) (.lf
  83142980)) (.nd 468 (.lf 83169602) (.nd 469 (.lf 84195629) (.lf 84194813))))) (.nd 475 (.nd 472
  (.nd 471 (.lf 84198702) (.lf 84199729)) (.nd 473 (.lf 84411698) (.nd 474 (.lf 84407809) (.lf
  85247280)))) (.nd 477 (.nd 476 (.lf 85246272) (.lf 85250353)) (.nd 478 (.lf 85251380) (.nd 479
  (.lf 85261621) (.lf 85262655))))))))
def i3TriTree_c3 : LookupTree Nat :=
  .nd 560 (.nd 520 (.nd 500 (.nd 490 (.nd 485 (.nd 482 (.nd 481 (.lf 86293806) (.lf 86292788))
  (.nd 483 (.lf 86348079) (.nd 484 (.lf 86298931) (.lf 86297959)))) (.nd 487 (.nd 486 (.lf
  86351204) (.lf 87350582)) (.nd 488 (.lf 87349576) (.nd 489 (.lf 87353655) (.lf 87354682)))))
  (.nd 495 (.nd 492 (.nd 491 (.lf 87372091) (.lf 87368012)) (.nd 493 (.lf 88402233) (.nd 494 (.lf
  88401217) (.lf 88405306)))) (.nd 497 (.nd 496 (.lf 88406333) (.lf 88408382)) (.nd 498 (.lf
  88409408) (.nd 499 (.lf 89448759) (.lf 89447741)))))) (.nd 510 (.nd 505 (.nd 502 (.nd 501 (.lf
  89642296) (.lf 89453884)) (.nd 503 (.lf 89453048) (.nd 504 (.lf 89645557) (.lf 90509635)))) (.nd
  507 (.nd 506 (.lf 90508629) (.lf 90510660)) (.nd 508 (.lf 90511685) (.nd 509 (.lf 90529094) (.lf
  90527063))))) (.nd 515 (.nd 512 (.nd 511 (.lf 91562311) (.lf 91561566)) (.nd 513 (.lf 91564360)
  (.nd 514 (.lf 91565386) (.lf 91850059)))) (.nd 517 (.nd 516 (.lf 91847265) (.lf 92612937)) (.nd
  518 (.lf 92611926) (.nd 519 (.lf 92614986) (.lf 92616012))))))) (.nd 540 (.nd 530 (.nd 525 (.nd
  522 (.nd 521 (.lf 92624205) (.lf 92625237)) (.nd 523 (.lf 93668688) (.nd 524 (.lf 93667671) (.lf
  93670737)))) (.nd 527 (.nd 526 (.lf 93671763) (.lf 93673812)) (.nd 528 (.lf 93674838) (.nd 529
  (.lf 94715214) (.lf 94714195))))) (.nd 535 (.nd 532 (.nd 531 (.lf 95002959) (.lf 94719314)) (.nd
  533 (.lf 94718570) (.nd 534 (.lf 95005288) (.lf 95775065)))) (.nd 537 (.nd 536 (.lf 95774059)
  (.lf 95776090)) (.nd 538 (.lf 95777115) (.nd 539 (.lf 95794524) (.lf 95792493)))))) (.nd 550
  (.nd 545 (.nd 542 (.nd 541 (.lf 96827741) (.lf 96826997)) (.nd 543 (.lf 96829790) (.nd 544 (.lf
  96830816) (.lf 97116513)))) (.nd 547 (.nd 546 (.lf 97113720) (.lf 97878367)) (.nd 548 (.lf
  97877356) (.nd 549 (.lf 97880416) (.lf 97881442))))) (.nd 555 (.nd 552 (.nd 551 (.lf 97889635)
  (.lf 97890667)) (.nd 553 (.lf 98934118) (.nd 554 (.lf 98933101) (.lf 98936167)))) (.nd 557 (.nd
  556 (.lf 98937193) (.lf 98939242)) (.nd 558 (.lf 98940268) (.nd 559 (.lf 99980644) (.lf
  99979625)))))))) (.nd 600 (.nd 580 (.nd 570 (.nd 565 (.nd 562 (.nd 561 (.lf 100254053) (.lf
  99984744)) (.nd 563 (.lf 99983986) (.nd 564 (.lf 100256368) (.lf 101039470)))) (.nd 567 (.nd 566
  (.lf 101038528) (.lf 101042543)) (.nd 568 (.lf 101043570) (.nd 569 (.lf 101125491) (.lf
  101122499))))) (.nd 575 (.nd 572 (.nd 571 (.lf 102091121) (.lf 102090121)) (.nd 573 (.lf
  102094194) (.nd 574 (.lf 102095221) (.lf 102116726)))) (.nd 577 (.nd 576 (.lf 102114699) (.lf
  103137647)) (.nd 578 (.lf 103136629) (.nd 579 (.lf 103166320) (.lf 103142772)))))) (.nd 590 (.nd
  585 (.nd 582 (.nd 581 (.lf 103141775) (.lf 103169420)) (.nd 583 (.lf 104194423) (.nd 584 (.lf
  104193548) (.lf 104197496)))) (.nd 587 (.nd 586 (.lf 104198523) (.lf 104350076)) (.nd 588 (.lf
  104346128) (.nd 589 (.lf 105246074) (.lf 105245066))))) (.nd 595 (.nd 592 (.nd 591 (.lf
  105249147) (.lf 105250174)) (.nd 593 (.lf 105260415) (.nd 594 (.lf 105261449) (.lf 106292600))))
  (.nd 597 (.nd 596 (.lf 106291582) (.lf 106377593)) (.nd 598 (.lf 106297725) (.nd 599 (.lf
  106296783) (.lf 106380748))))))) (.nd 620 (.nd 610 (.nd 605 (.nd 602 (.nd 601 (.lf 107349376)
  (.lf 107348372)) (.nd 603 (.lf 107352449) (.nd 604 (.lf 107353476) (.lf 107372933)))) (.nd 607
  (.nd 606 (.lf 107368856) (.lf 108401027)) (.nd 608 (.lf 108400011) (.nd 609 (.lf 108404100) (.lf
  108405127))))) (.nd 615 (.nd 612 (.nd 611 (.lf 108407176) (.lf 108408202)) (.nd 613 (.lf
  109447553) (.nd 614 (.lf 109446535) (.lf 109582722)))) (.nd 617 (.nd 616 (.lf 109452678) (.lf
  109451784)) (.nd 618 (.lf 109584902) (.nd 619 (.lf 110509454) (.lf 110508451)))))) (.nd 630 (.nd
  625 (.nd 622 (.nd 621 (.lf 110511503) (.lf 110512529)) (.nd 623 (.lf 110531986) (.nd 624 (.lf
  110529957) (.lf 111555980)))) (.nd 627 (.nd 626 (.lf 111554961) (.lf 111630733)) (.nd 628 (.lf
  111560080) (.nd 629 (.lf 111559128) (.lf 111632854))))) (.nd 635 (.nd 632 (.nd 631 (.lf
  112611731) (.lf 112610844)) (.nd 633 (.lf 112613780) (.nd 634 (.lf 112614806) (.lf 112754071))))
  (.nd 637 (.nd 636 (.lf 112751135) (.lf 113662357)) (.nd 638 (.lf 113661348) (.nd 639 (.lf
  113664406) (.lf 113665432))))))))
def i3TriTree_c4 : LookupTree Nat :=
  .nd 720 (.nd 680 (.nd 660 (.nd 650 (.nd 645 (.nd 642 (.nd 641 (.lf 113675673) (.lf 113676707))
  (.nd 643 (.lf 114716058) (.nd 644 (.lf 114715100) (.lf 114719131)))) (.nd 647 (.nd 646 (.lf
  114720158) (.lf 114786719)) (.nd 648 (.lf 114782688) (.nd 649 (.lf 115767709) (.lf
  115766693))))) (.nd 655 (.nd 652 (.nd 651 (.lf 115770782) (.lf 115771809)) (.nd 653 (.lf
  115773858) (.nd 654 (.lf 115774884) (.lf 116814235)))) (.nd 657 (.nd 656 (.lf 116813217) (.lf
  116957596)) (.nd 658 (.lf 116819360) (.nd 659 (.lf 116818475) (.lf 116960808)))))) (.nd 670 (.nd
  665 (.nd 662 (.nd 661 (.lf 117874086) (.lf 117873110)) (.nd 663 (.lf 117877159) (.nd 664 (.lf
  117878186) (.lf 117925291)))) (.nd 667 (.nd 666 (.lf 117922265) (.lf 118925737)) (.nd 668 (.lf
  118924733) (.nd 669 (.lf 118928810) (.lf 118929837))))) (.nd 675 (.nd 672 (.nd 671 (.lf
  118947246) (.lf 118945215)) (.nd 673 (.lf 119972263) (.nd 674 (.lf 119971245) (.lf 119996840))))
  (.nd 677 (.nd 676 (.lf 119977388) (.lf 119976386)) (.nd 678 (.lf 119998912) (.nd 679 (.lf
  121031089) (.lf 121030078))))))) (.nd 700 (.nd 690 (.nd 685 (.nd 682 (.nd 681 (.lf 121033138)
  (.lf 121034164)) (.nd 683 (.lf 121042357) (.nd 684 (.lf 121043389) (.lf 122077615)))) (.nd 687
  (.nd 686 (.lf 122076596) (.lf 122128816)) (.nd 688 (.lf 122081715) (.nd 689 (.lf 122080741) (.lf
  122131938))))) (.nd 695 (.nd 692 (.nd 691 (.lf 123133366) (.lf 123132358)) (.nd 693 (.lf
  123135415) (.nd 694 (.lf 123136441) (.lf 123152826)))) (.nd 697 (.nd 696 (.lf 123148746) (.lf
  124183992)) (.nd 698 (.lf 124182975) (.nd 699 (.lf 124186041) (.lf 124187067)))))) (.nd 710 (.nd
  705 (.nd 702 (.nd 701 (.lf 124189116) (.lf 124190142)) (.nd 703 (.lf 125241793) (.nd 704 (.lf
  125240787) (.lf 125242818)))) (.nd 707 (.nd 706 (.lf 125243843) (.lf 125261252)) (.nd 708 (.lf
  125259221) (.nd 709 (.lf 126294469) (.lf 126293554))))) (.nd 715 (.nd 712 (.nd 711 (.lf
  126296518) (.lf 126297544)) (.nd 713 (.lf 126408137) (.nd 714 (.lf 126405173) (.lf 127345095))))
  (.nd 717 (.nd 716 (.lf 127344084) (.lf 127347144)) (.nd 718 (.lf 127348170) (.nd 719 (.lf
  127356363) (.lf 127357395)))))))) (.nd 760 (.nd 740 (.nd 730 (.nd 725 (.nd 722 (.nd 721 (.lf
  128400846) (.lf 128399829)) (.nd 723 (.lf 128402895) (.nd 724 (.lf 128403921) (.lf 128405970))))
  (.nd 727 (.nd 726 (.lf 128406996) (.lf 129447372)) (.nd 728 (.lf 129446353) (.nd 729 (.lf
  129563085) (.lf 129451472))))) (.nd 735 (.nd 732 (.nd 731 (.lf 129450561) (.lf 129566270)) (.nd
  733 (.lf 130507223) (.nd 734 (.lf 130506217) (.lf 130508248)))) (.nd 737 (.nd 736 (.lf
  130509273) (.lf 130526682)) (.nd 738 (.lf 130524651) (.nd 739 (.lf 131559899) (.lf
  131558990)))))) (.nd 750 (.nd 745 (.nd 742 (.nd 741 (.lf 131561948) (.lf 131562974)) (.nd 743
  (.lf 131680735) (.nd 744 (.lf 131676754) (.lf 132610525)))) (.nd 747 (.nd 746 (.lf 132609514)
  (.lf 132612574)) (.nd 748 (.lf 132613600) (.nd 749 (.lf 132621793) (.lf 132622825))))) (.nd 755
  (.nd 752 (.nd 751 (.lf 133666276) (.lf 133665259)) (.nd 753 (.lf 133668325) (.nd 754 (.lf
  133669351) (.lf 133671400)))) (.nd 757 (.nd 756 (.lf 133672426) (.lf 134712802)) (.nd 758 (.lf
  134711783) (.nd 759 (.lf 134816227) (.lf 134716902))))))) (.nd 780 (.nd 770 (.nd 765 (.nd 762
  (.nd 761 (.lf 134715978) (.lf 134818376)) (.nd 763 (.lf 135771628) (.nd 764 (.lf 135770630) (.lf
  135774701)))) (.nd 767 (.nd 766 (.lf 135775728) (.lf 135800305)) (.nd 768 (.lf 135797257) (.nd
  769 (.lf 136823279) (.lf 136822275))))) (.nd 775 (.nd 772 (.nd 771 (.lf 136826352) (.lf
  136827379)) (.nd 773 (.lf 136844788) (.nd 774 (.lf 136842757) (.lf 137869805)))) (.nd 777 (.nd
  776 (.lf 137868787) (.lf 137916910)) (.nd 778 (.lf 137874930) (.nd 779 (.lf 137873950) (.lf
  137919004)))))) (.nd 790 (.nd 785 (.nd 782 (.nd 781 (.lf 138928631) (.lf 138927620)) (.nd 783
  (.lf 138930680) (.nd 784 (.lf 138931706) (.lf 138939899)))) (.nd 787 (.nd 786 (.lf 138940931)
  (.lf 139975157)) (.nd 788 (.lf 139974138) (.nd 789 (.lf 140003830) (.lf 139979257))))) (.nd 795
  (.nd 792 (.nd 791 (.lf 139978261) (.lf 140006930)) (.nd 793 (.lf 141030908) (.nd 794 (.lf
  141029922) (.lf 141032957)))) (.nd 797 (.nd 796 (.lf 141033983) (.lf 141072896)) (.nd 798 (.lf
  141068838) (.nd 799 (.lf 142081534) (.lf 142080517))))))))
def i3TriTree_c5 : LookupTree Nat :=
  .nd 880 (.nd 840 (.nd 820 (.nd 810 (.nd 805 (.nd 802 (.nd 801 (.lf 142083583) (.lf 142084609))
  (.nd 803 (.lf 142086658) (.nd 804 (.lf 142087684) (.lf 143139335)))) (.nd 807 (.nd 806 (.lf
  143138329) (.lf 143140360)) (.nd 808 (.lf 143141385) (.nd 809 (.lf 143158794) (.lf
  143156763))))) (.nd 815 (.nd 812 (.nd 811 (.lf 144192011) (.lf 144191075)) (.nd 813 (.lf
  144194060) (.nd 814 (.lf 144195086) (.lf 144284175)))) (.nd 817 (.nd 816 (.lf 144281190) (.lf
  145242637)) (.nd 818 (.lf 145241626) (.nd 819 (.lf 145244686) (.lf 145245712)))))) (.nd 830 (.nd
  825 (.nd 822 (.nd 821 (.lf 145253905) (.lf 145254937)) (.nd 823 (.lf 146298388) (.nd 824 (.lf
  146297371) (.lf 146300437)))) (.nd 827 (.nd 826 (.lf 146301463) (.lf 146303512)) (.nd 828 (.lf
  146304538) (.nd 829 (.lf 147344914) (.lf 147343895))))) (.nd 835 (.nd 832 (.nd 831 (.lf
  147421715) (.lf 147349014)) (.nd 833 (.lf 147348064) (.nd 834 (.lf 147423838) (.lf 148404765))))
  (.nd 837 (.nd 836 (.lf 148403759) (.lf 148405790)) (.nd 838 (.lf 148406815) (.nd 839 (.lf
  148424224) (.lf 148422193))))))) (.nd 860 (.nd 850 (.nd 845 (.nd 842 (.nd 841 (.lf 149457441)
  (.lf 149456496)) (.nd 843 (.lf 149459490) (.nd 844 (.lf 149460516) (.lf 149540389)))) (.nd 847
  (.nd 846 (.lf 149537395) (.lf 150508067)) (.nd 848 (.lf 150507056) (.nd 849 (.lf 150510116) (.lf
  150511142))))) (.nd 855 (.nd 852 (.nd 851 (.lf 150519335) (.lf 150520367)) (.nd 853 (.lf
  151563818) (.nd 854 (.lf 151562801) (.lf 151565867)))) (.nd 857 (.nd 856 (.lf 151566893) (.lf
  151568942)) (.nd 858 (.lf 151569968) (.nd 859 (.lf 152610344) (.lf 152609325)))))) (.nd 870 (.nd
  865 (.nd 862 (.nd 861 (.lf 152693289) (.lf 152614444)) (.nd 863 (.lf 152613500) (.nd 864 (.lf
  152695418) (.lf 153670195)))) (.nd 867 (.nd 866 (.lf 153669189) (.lf 153671220)) (.nd 868 (.lf
  153672245) (.nd 869 (.lf 153689654) (.lf 153687623))))) (.nd 875 (.nd 872 (.nd 871 (.lf
  154722871) (.lf 154721896)) (.nd 873 (.lf 154724920) (.nd 874 (.lf 154725946) (.lf 154775099))))
  (.nd 877 (.nd 876 (.lf 154772075) (.lf 155773497)) (.nd 878 (.lf 155772486) (.nd 879 (.lf
  155775546) (.lf 155776572)))))))) (.nd 920 (.nd 900 (.nd 890 (.nd 885 (.nd 882 (.nd 881 (.lf
  155784765) (.lf 155785797)) (.nd 883 (.lf 156829248) (.nd 884 (.lf 156828231) (.lf 156831297))))
  (.nd 887 (.nd 886 (.lf 156832323) (.lf 156834372)) (.nd 888 (.lf 156835398) (.nd 889 (.lf
  157875774) (.lf 157874755))))) (.nd 895 (.nd 892 (.nd 891 (.lf 157912639) (.lf 157879874)) (.nd
  893 (.lf 157878885) (.nd 894 (.lf 157914723) (.lf 158935625)))) (.nd 897 (.nd 896 (.lf
  158934619) (.lf 158936650)) (.nd 898 (.lf 158937675) (.nd 899 (.lf 158955084) (.lf
  158953053)))))) (.nd 910 (.nd 905 (.nd 902 (.nd 901 (.lf 159988301) (.lf 159987322)) (.nd 903
  (.lf 159990350) (.nd 904 (.lf 159991376) (.lf 160036433)))) (.nd 907 (.nd 906 (.lf 160033405)
  (.lf 161038927)) (.nd 908 (.lf 161037916) (.nd 909 (.lf 161040976) (.lf 161042002))))) (.nd 915
  (.nd 912 (.nd 911 (.lf 161050195) (.lf 161051227)) (.nd 913 (.lf 162094678) (.nd 914 (.lf
  162093661) (.lf 162096727)))) (.nd 917 (.nd 916 (.lf 162097753) (.lf 162099802)) (.nd 918 (.lf
  162100828) (.nd 919 (.lf 163141204) (.lf 163140185))))))) (.nd 940 (.nd 930 (.nd 925 (.nd 922
  (.nd 921 (.lf 163173973) (.lf 163145304)) (.nd 923 (.lf 163144311) (.nd 924 (.lf 163176053) (.lf
  164201055)))) (.nd 927 (.nd 926 (.lf 164200045) (.lf 164202080)) (.nd 928 (.lf 164203105) (.nd
  929 (.lf 164216418) (.lf 164214383))))) (.nd 935 (.nd 932 (.nd 931 (.lf 165254756) (.lf
  165253742)) (.nd 933 (.lf 165255781) (.nd 934 (.lf 165256806) (.lf 165262951)))) (.nd 937 (.nd
  936 (.lf 165263981) (.lf 166308457)) (.nd 938 (.lf 166307439) (.nd 939 (.lf 166309482) (.lf
  166310507)))))) (.nd 950 (.nd 945 (.nd 942 (.nd 941 (.lf 166312556) (.lf 166313582)) (.nd 943
  (.lf 167365233) (.nd 944 (.lf 167364223) (.lf 167366258)))) (.nd 947 (.nd 946 (.lf 167367283)
  (.lf 167380596)) (.nd 948 (.lf 167378561) (.nd 949 (.lf 168418934) (.lf 168417920))))) (.nd 955
  (.nd 952 (.nd 951 (.lf 168419959) (.lf 168420984)) (.nd 953 (.lf 168427129) (.nd 954 (.lf
  168428159) (.lf 169472635)))) (.nd 957 (.nd 956 (.lf 169471617) (.lf 169473660)) (.nd 958 (.lf
  169474685) (.nd 959 (.lf 169476734) (.lf 169477760))))))))
def i3TriTree_c6 : LookupTree Nat :=
  .nd 1040 (.nd 1000 (.nd 980 (.nd 970 (.nd 965 (.nd 962 (.nd 961 (.lf 170036388) (.lf 201524386))
  (.nd 963 (.lf 174236835) (.nd 964 (.lf 172220634) (.lf 173185191)))) (.nd 967 (.nd 966 (.lf
  187888805) (.lf 175314118)) (.nd 968 (.lf 176333994) (.nd 969 (.lf 261351592) (.lf
  178453687))))) (.nd 975 (.nd 972 (.nd 971 (.lf 179482797) (.lf 308611243)) (.nd 973 (.lf
  183683244) (.nd 974 (.lf 181616849) (.lf 182631600)))) (.nd 977 (.nd 976 (.lf 197327022) (.lf
  184882502)) (.nd 978 (.lf 185780403) (.nd 979 (.lf 220417201) (.lf 188929206)))))) (.nd 990 (.nd
  985 (.nd 982 (.nd 981 (.lf 265550004) (.lf 193129653)) (.nd 983 (.lf 191183183) (.nd 984 (.lf
  192078009) (.lf 194251011)))) (.nd 987 (.nd 986 (.lf 195226812) (.lf 352666810)) (.nd 988 (.lf
  199425213) (.nd 989 (.lf 230963392) (.lf 204674241))))) (.nd 995 (.nd 992 (.nd 991 (.lf
  203623620) (.lf 217275586)) (.nd 993 (.lf 205800722) (.nd 994 (.lf 207840466) (.lf 208871625))))
  (.nd 997 (.nd 996 (.lf 366311623) (.lf 213072072)) (.nd 998 (.lf 211052827) (.nd 999 (.lf
  212020428) (.lf 224616650))))))) (.nd 1020 (.nd 1010 (.nd 1005 (.nd 1002 (.nd 1001 (.lf
  214272355) (.lf 215169231)) (.nd 1003 (.lf 298087629) (.nd 1004 (.lf 221467856) (.lf
  219504932)))) (.nd 1007 (.nd 1006 (.lf 222516438) (.lf 362113236)) (.nd 1008 (.lf 226714839)
  (.nd 1009 (.lf 228814044) (.lf 233014491))))) (.nd 1015 (.nd 1012 (.nd 1011 (.lf 231962847) (.lf
  246666461)) (.nd 1013 (.lf 234089724) (.nd 1014 (.lf 235111650) (.lf 284442848)))) (.nd 1017
  (.nd 1016 (.lf 237231343) (.lf 238260453)) (.nd 1018 (.lf 459726051) (.nd 1019 (.lf 242460900)
  (.lf 240390405)))))) (.nd 1030 (.nd 1025 (.nd 1022 (.nd 1021 (.lf 241409256) (.lf 256104678))
  (.nd 1023 (.lf 243723708) (.nd 1024 (.lf 244558059) (.lf 274996457)))) (.nd 1027 (.nd 1026 (.lf
  247706862) (.lf 288641260)) (.nd 1028 (.lf 251907309) (.nd 1029 (.lf 250002864) (.lf
  250855665))))) (.nd 1035 (.nd 1032 (.nd 1031 (.lf 252993817) (.lf 254004468)) (.nd 1033 (.lf
  454478066) (.nd 1034 (.lf 258202869) (.lf 262401272)))) (.nd 1037 (.nd 1036 (.lf 271854841) (.lf
  264516870)) (.nd 1038 (.lf 595124477) (.nd 1039 (.lf 268699902) (.lf 267649281)))))))) (.nd 1080
  (.nd 1060 (.nd 1050 (.nd 1045 (.nd 1042 (.nd 1041 (.lf 279195903) (.lf 270070333)) (.nd 1043
  (.lf 276047108) (.nd 1044 (.lf 274254277) (.lf 277095690)))) (.nd 1047 (.nd 1046 (.lf 590926088)
  (.lf 281294091)) (.nd 1048 (.lf 285492494) (.nd 1049 (.lf 294946063) (.lf 287608092))))) (.nd
  1055 (.nd 1052 (.nd 1051 (.lf 507060499) (.lf 291791124)) (.nd 1053 (.lf 290740503) (.nd 1054
  (.lf 302287125) (.lf 293154380)))) (.nd 1057 (.nd 1056 (.lf 299138330) (.lf 297357909)) (.nd
  1058 (.lf 300186912) (.nd 1059 (.lf 627662110) (.lf 304385313)))))) (.nd 1070 (.nd 1065 (.nd
  1062 (.nd 1061 (.lf 306484518) (.lf 310684965)) (.nd 1063 (.lf 309633321) (.nd 1064 (.lf
  324336935) (.lf 311782748)))) (.nd 1067 (.nd 1066 (.lf 312782124) (.lf 339022122)) (.nd 1068
  (.lf 314901817) (.nd 1069 (.lf 315930927) (.lf 533198125))))) (.nd 1075 (.nd 1072 (.nd 1071 (.lf
  320131374) (.lf 318083429)) (.nd 1073 (.lf 319079730) (.nd 1074 (.lf 333775152) (.lf
  321390082)))) (.nd 1077 (.nd 1076 (.lf 322228533) (.lf 375758131)) (.nd 1078 (.lf 325377336)
  (.nd 1079 (.lf 343220534) (.lf 329577783))))))) (.nd 1100 (.nd 1090 (.nd 1085 (.nd 1082 (.nd
  1081 (.lf 327669238) (.lf 328526139)) (.nd 1083 (.lf 330641741) (.nd 1084 (.lf 331674942) (.lf
  527950140)))) (.nd 1087 (.nd 1086 (.lf 335873343) (.lf 340071746)) (.nd 1088 (.lf 349525315)
  (.nd 1089 (.lf 342187344) (.lf 557414727))))) (.nd 1095 (.nd 1092 (.nd 1091 (.lf 346370376) (.lf
  345319755)) (.nd 1093 (.lf 356866377) (.nd 1094 (.lf 347702882) (.lf 353717582)))) (.nd 1097
  (.nd 1096 (.lf 351904311) (.lf 354766164)) (.nd 1098 (.lf 647604562) (.nd 1099 (.lf 358964565)
  (.lf 363162968)))))) (.nd 1110 (.nd 1105 (.nd 1102 (.nd 1101 (.lf 372616537) (.lf 365278566))
  (.nd 1103 (.lf 626644317) (.nd 1104 (.lf 369461598) (.lf 368410977)))) (.nd 1107 (.nd 1106 (.lf
  379957599) (.lf 370795129)) (.nd 1108 (.lf 376808804) (.nd 1109 (.lf 374981153) (.lf
  377857386))))) (.nd 1115 (.nd 1112 (.nd 1111 (.lf 656001384) (.lf 382055787)) (.nd 1113 (.lf
  384154992) (.nd 1114 (.lf 445055342) (.lf 388355439)))) (.nd 1117 (.nd 1116 (.lf 386281869) (.lf
  387303795)) (.nd 1118 (.lf 402007409) (.nd 1119 (.lf 389483972) (.lf 390452598))))))))
def i3TriTree_c7 : LookupTree Nat :=
  .nd 1200 (.nd 1160 (.nd 1140 (.nd 1130 (.nd 1125 (.nd 1122 (.nd 1121 (.lf 417742196) (.lf
  392572291)) (.nd 1123 (.lf 393601401) (.nd 1124 (.lf 548942199) (.lf 397801848)))) (.nd 1127
  (.nd 1126 (.lf 395784653) (.lf 396750204)) (.nd 1128 (.lf 411445626) (.nd 1129 (.lf 399000081)
  (.lf 399899007))))) (.nd 1135 (.nd 1132 (.nd 1131 (.lf 484916605) (.lf 403047810)) (.nd 1133
  (.lf 422990208) (.nd 1134 (.lf 407248257) (.lf 405281260)))) (.nd 1137 (.nd 1136 (.lf 406196613)
  (.lf 408314265)) (.nd 1138 (.lf 409345416) (.nd 1139 (.lf 544743814) (.lf 413543817)))))) (.nd
  1150 (.nd 1145 (.nd 1142 (.nd 1141 (.lf 418792844) (.lf 416766374)) (.nd 1143 (.lf 429297038)
  (.nd 1144 (.lf 419841426) (.lf 494363024)))) (.nd 1147 (.nd 1146 (.lf 421959069) (.lf
  518549907)) (.nd 1148 (.lf 426140052) (.nd 1149 (.lf 425089431) (.lf 438735253))))) (.nd 1155
  (.nd 1152 (.nd 1151 (.lf 427327008) (.lf 430337436)) (.nd 1153 (.lf 498561434) (.nd 1154 (.lf
  434537883) (.lf 432579113)))) (.nd 1157 (.nd 1156 (.lf 433486239) (.lf 435651041)) (.nd 1158
  (.lf 436635042) (.nd 1159 (.lf 581479840) (.lf 440833443))))))) (.nd 1180 (.nd 1170 (.nd 1165
  (.nd 1162 (.nd 1161 (.lf 442932648) (.lf 447133095)) (.nd 1163 (.lf 446081451) (.nd 1164 (.lf
  458683817) (.lf 448226778)))) (.nd 1167 (.nd 1166 (.lf 449230254) (.lf 471271852)) (.nd 1168
  (.lf 451345848) (.nd 1169 (.lf 455528879) (.lf 453478883))))) (.nd 1175 (.nd 1172 (.nd 1171 (.lf
  466024881) (.lf 456577461)) (.nd 1173 (.lf 508007859) (.nd 1174 (.lf 475470262) (.lf
  462876087)))) (.nd 1177 (.nd 1176 (.lf 461825466) (.lf 463940043)) (.nd 1178 (.lf 468123069)
  (.nd 1179 (.lf 472321472) (.lf 481775041)))))) (.nd 1190 (.nd 1185 (.nd 1182 (.nd 1181 (.lf
  474437070) (.lf 478620102)) (.nd 1183 (.lf 477569481) (.nd 1184 (.lf 489116103) (.lf
  479778358)))) (.nd 1187 (.nd 1186 (.lf 485967308) (.lf 483981887)) (.nd 1188 (.lf 487015890)
  (.nd 1189 (.lf 604571088) (.lf 491214291))))) (.nd 1195 (.nd 1192 (.nd 1191 (.lf 495412694) (.lf
  504866263)) (.nd 1193 (.lf 497528292) (.nd 1194 (.lf 618215899) (.lf 501711324)))) (.nd 1197
  (.nd 1196 (.lf 500660703) (.lf 512207325)) (.nd 1198 (.lf 502876755) (.nd 1199 (.lf 509058530)
  (.lf 510107112)))))))) (.nd 1240 (.nd 1220 (.nd 1210 (.nd 1205 (.nd 1202 (.nd 1201 (.lf
  614017510) (.lf 514305513)) (.nd 1203 (.lf 516404718) (.nd 1204 (.lf 520605165) (.lf
  519553521)))) (.nd 1207 (.nd 1206 (.lf 532155887) (.lf 521676298)) (.nd 1208 (.lf 522702324)
  (.nd 1209 (.lf 567835122) (.lf 524817918))))) (.nd 1215 (.nd 1212 (.nd 1211 (.lf 529000949) (.lf
  526928403)) (.nd 1213 (.lf 539496951) (.nd 1214 (.lf 530049531) (.lf 558388729)))) (.nd 1217
  (.nd 1216 (.lf 572033532) (.lf 536348157)) (.nd 1218 (.lf 535297536) (.nd 1219 (.lf 537434663)
  (.lf 541595139)))))) (.nd 1230 (.nd 1225 (.nd 1222 (.nd 1221 (.lf 545793542) (.lf 555247111))
  (.nd 1223 (.lf 547909140) (.nd 1224 (.lf 603557387) (.lf 552092172)))) (.nd 1227 (.nd 1226 (.lf
  551041551) (.lf 562588173)) (.nd 1228 (.lf 553228903) (.nd 1229 (.lf 559439378) (.lf
  560487960))))) (.nd 1235 (.nd 1232 (.nd 1231 (.lf 637108758) (.lf 564686361)) (.nd 1233 (.lf
  568884764) (.nd 1234 (.lf 578338333) (.lf 571000362)))) (.nd 1237 (.nd 1236 (.lf 575183394) (.lf
  574132773)) (.nd 1238 (.lf 585679395) (.nd 1239 (.lf 576310900) (.lf 582530600))))))) (.nd 1260
  (.nd 1250 (.nd 1245 (.nd 1242 (.nd 1241 (.lf 580512333) (.lf 583579182)) (.nd 1243 (.lf
  666497580) (.nd 1244 (.lf 587777583) (.lf 591975986)))) (.nd 1247 (.nd 1246 (.lf 601429555) (.lf
  594091584)) (.nd 1248 (.lf 598274616) (.nd 1249 (.lf 597223995) (.lf 608770617))))) (.nd 1255
  (.nd 1252 (.nd 1251 (.lf 599371372) (.lf 605621822)) (.nd 1253 (.lf 606670404) (.nd 1254 (.lf
  642356802) (.lf 610868805)))) (.nd 1257 (.nd 1256 (.lf 615067208) (.lf 624520777)) (.nd 1258
  (.lf 617182806) (.nd 1259 (.lf 621365838) (.lf 620315217)))))) (.nd 1270 (.nd 1265 (.nd 1262
  (.nd 1261 (.lf 631861839) (.lf 622458494)) (.nd 1263 (.lf 628713044) (.nd 1264 (.lf 629761626)
  (.lf 661249624)))) (.nd 1267 (.nd 1266 (.lf 633960027) (.lf 638158430)) (.nd 1268 (.lf
  645510751) (.nd 1269 (.lf 640269929) (.lf 643406435))))) (.nd 1275 (.nd 1272 (.nd 1271 (.lf
  650754660) (.lf 648654440)) (.nd 1273 (.lf 652852845) (.nd 1274 (.lf 657051248) (.lf
  664403569)))) (.nd 1277 (.nd 1276 (.lf 659162747) (.lf 662299253)) (.nd 1278 (.lf 669647478)
  (.nd 1279 (.lf 667547258) (.lf 671745663))))))))
def i3TriTree : LookupTree Nat :=
  .nd 640 (.nd 320 (.nd 160 i3TriTree_c0 i3TriTree_c1) (.nd 480 i3TriTree_c2 i3TriTree_c3)) (.nd
  960 (.nd 800 i3TriTree_c4 i3TriTree_c5) (.nd 1120 i3TriTree_c6 i3TriTree_c7))

def i3TwinTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 48335192068) (.lf 48385499146)) (.nd 3
  (.lf 48486211585) (.nd 4 (.lf 49744465933) (.lf 50751123463)))) (.nd 7 (.nd 6 (.lf 48838570003)
  (.lf 48888877084)) (.nd 8 (.lf 48989577232) (.nd 9 (.lf 50549870614) (.lf 53368406041))))) (.nd
  15 (.nd 12 (.nd 11 (.lf 55985725474) (.lf 56036032555)) (.nd 13 (.lf 56136732703) (.nd 14 (.lf
  57445367845) (.lf 58401632296)))) (.nd 17 (.nd 16 (.lf 56942088241) (.lf 56992395319)) (.nd 18
  (.lf 57093107758) (.nd 19 (.lf 57697050682) (.lf 60515647540)))))) (.nd 30 (.nd 25 (.nd 22 (.nd
  21 (.lf 51154010176) (.lf 51204317257)) (.nd 23 (.lf 51305017405) (.nd 24 (.lf 52512989251) (.lf
  59056066630)))) (.nd 27 (.nd 26 (.lf 51607056463) (.lf 51657363541)) (.nd 28 (.lf 51758075980)
  (.nd 29 (.lf 52865335384) (.lf 58854826066))))) (.nd 35 (.nd 32 (.nd 31 (.lf 54224363614) (.lf
  54274670692)) (.nd 33 (.lf 54375383131) (.nd 34 (.lf 54828331111) (.lf 60968816737)))) (.nd 37
  (.nd 36 (.lf 53771440237) (.lf 53821747318)) (.nd 38 (.lf 53922447466) (.nd 39 (.lf 55784730736)
  (.lf 61170180211))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 49291985020) (.lf
  49342292098)) (.nd 43 (.lf 49443004537) (.nd 44 (.lf 52211208325) (.lf 55130468479)))) (.nd 47
  (.nd 46 (.lf 50047021195) (.lf 50097328276)) (.nd 48 (.lf 50198028424) (.nd 49 (.lf 53167607950)
  (.lf 55482826897))))) (.nd 55 (.nd 52 (.nd 51 (.lf 56489533594) (.lf 56539840675)) (.nd 53 (.lf
  56640540823) (.nd 54 (.lf 59710783645) (.lf 61573017760)))) (.nd 57 (.nd 56 (.lf 57949212841)
  (.lf 57999519919)) (.nd 58 (.lf 58100232358) (.nd 59 (.lf 60063129778) (.lf 62428741804))))))
  (.nd 70 (.nd 65 (.nd 62 (.nd 61 (.lf 48537256120) (.lf 48587563198)) (.nd 63 (.lf 48637956277)
  (.nd 64 (.lf 49191555265) (.lf 49241911492)))) (.nd 67 (.nd 66 (.lf 49996898491) (.lf
  49040646346)) (.nd 68 (.lf 49090953424) (.nd 69 (.lf 49141346503) (.lf 49594282195))))) (.nd 75
  (.nd 72 (.nd 71 (.lf 49644638422) (.lf 54778478797)) (.nd 73 (.lf 48688398556) (.nd 74 (.lf
  48738705640) (.lf 48789074137)))) (.nd 77 (.nd 76 (.lf 49493729503) (.lf 49544073442)) (.nd 78
  (.lf 52110938341) (.nd 79 (.lf 49846100206) (.lf 49896407284)))))))) (.nd 120 (.nd 100 (.nd 90
  (.nd 85 (.nd 82 (.nd 81 (.lf 49946800363) (.lf 50399736055)) (.nd 83 (.lf 50450092282) (.nd 84
  (.lf 52815692017) (.lf 50248827136)))) (.nd 87 (.nd 86 (.lf 50299134214) (.lf 50349527293)) (.nd
  88 (.lf 50601136393) (.nd 89 (.lf 50651492620) (.lf 55382679811))))) (.nd 95 (.nd 92 (.nd 91
  (.lf 50852880658) (.lf 50903187736)) (.nd 93 (.lf 50953580815) (.nd 94 (.lf 51507179803) (.lf
  51557536030)))) (.nd 97 (.nd 96 (.lf 52161528085) (.lf 51356270884)) (.nd 98 (.lf 51406577962)
  (.nd 99 (.lf 51456971041) (.lf 51909906733)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf
  51960262960) (.lf 58906042663)) (.nd 103 (.lf 51004023094) (.nd 104 (.lf 51054330178) (.lf
  51104698675)))) (.nd 107 (.nd 106 (.lf 51809354041) (.lf 51859697980)) (.nd 108 (.lf
  52765618495) (.nd 109 (.lf 52312719688) (.lf 52363026766))))) (.nd 115 (.nd 112 (.nd 111 (.lf
  52413419845) (.lf 52564365649)) (.nd 113 (.lf 52614721876) (.nd 114 (.lf 62681063755) (.lf
  52967104858)))) (.nd 117 (.nd 116 (.lf 53017411936) (.lf 53067805015)) (.nd 118 (.lf
  53218750819) (.nd 119 (.lf 53269107046) (.lf 63285117277))))))) (.nd 140 (.nd 130 (.nd 125 (.nd
  122 (.nd 121 (.lf 53470495084) (.lf 53520802162)) (.nd 123 (.lf 53571195241) (.nd 124 (.lf
  54124794229) (.lf 54175150456)))) (.nd 127 (.nd 126 (.lf 55433453935) (.lf 53973885310)) (.nd
  128 (.lf 54024192388) (.nd 129 (.lf 54074585467) (.lf 54527521159))))) (.nd 135 (.nd 132 (.nd
  131 (.lf 54577877386) (.lf 61020340609)) (.nd 133 (.lf 53621637520) (.nd 134 (.lf 53671944604)
  (.lf 53722313101)))) (.nd 137 (.nd 136 (.lf 54426968467) (.lf 54477312406)) (.nd 138 (.lf
  54728921497) (.nd 139 (.lf 54930334114) (.lf 54980641192)))))) (.nd 150 (.nd 145 (.nd 142 (.nd
  141 (.lf 55031034271) (.lf 55181980075)) (.nd 143 (.lf 55232336302) (.nd 144 (.lf 63839060389)
  (.lf 55584719284)))) (.nd 147 (.nd 146 (.lf 55635026362) (.lf 55685419441)) (.nd 148 (.lf
  55836365245) (.nd 149 (.lf 55886721472) (.lf 64141124023))))) (.nd 155 (.nd 152 (.nd 151 (.lf
  56188772806) (.lf 56239079884)) (.nd 153 (.lf 56289472963) (.nd 154 (.lf 56843071951) (.lf
  56893428178)))) (.nd 157 (.nd 156 (.lf 59410022857) (.lf 56692163032)) (.nd 158 (.lf
  56742470110) (.nd 159 (.lf 56792863189) (.lf 57245798881))))))))
def i3TwinTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 57296155108) (.lf
  61473694171)) (.nd 163 (.lf 56339915242) (.nd 164 (.lf 56390222326) (.lf 56440590823)))) (.nd
  167 (.nd 166 (.lf 57145246189) (.lf 57195590128)) (.nd 168 (.lf 57497530867) (.nd 169 (.lf
  57799606780) (.lf 57849913858))))) (.nd 175 (.nd 172 (.nd 171 (.lf 57900306937) (.lf
  58252579333)) (.nd 173 (.lf 58302935560) (.nd 174 (.lf 62128153087) (.lf 57548022286)))) (.nd
  177 (.nd 176 (.lf 57598329370) (.lf 57648697867)) (.nd 178 (.lf 58152026641) (.nd 179 (.lf
  58202370580) (.lf 59963929111)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf 58504397344) (.lf
  58554704422)) (.nd 183 (.lf 58605097501) (.nd 184 (.lf 58957369897) (.lf 59007726124)))) (.nd
  187 (.nd 186 (.lf 60014371363) (.lf 58655466034)) (.nd 188 (.lf 58705773118) (.nd 189 (.lf
  58756141615) (.lf 59158807093))))) (.nd 195 (.nd 192 (.nd 191 (.lf 59209151032) (.lf
  59360096827)) (.nd 193 (.lf 59511177796) (.nd 194 (.lf 59561484874) (.lf 59611877953)))) (.nd
  197 (.nd 196 (.lf 59762823757) (.lf 59813179984)) (.nd 198 (.lf 62732427847) (.nd 199 (.lf
  60165562966) (.lf 60215870044))))))) (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf
  60266263123) (.lf 60366877279)) (.nd 203 (.lf 60417233506) (.nd 204 (.lf 63235818073) (.lf
  60618621544)))) (.nd 207 (.nd 206 (.lf 60668928622) (.lf 60719321701)) (.nd 208 (.lf
  61071594097) (.nd 209 (.lf 61121950324) (.lf 61524615787))))) (.nd 215 (.nd 212 (.nd 211 (.lf
  60769690234) (.lf 60819997318)) (.nd 213 (.lf 60870365815) (.nd 214 (.lf 61273031293) (.lf
  61323375232)))) (.nd 217 (.nd 216 (.lf 62078300803) (.lf 61675733644)) (.nd 218 (.lf
  61726040722) (.nd 219 (.lf 61776433801) (.lf 61877047957)))))) (.nd 230 (.nd 225 (.nd 222 (.nd
  221 (.lf 61927404184) (.lf 63789687439)) (.nd 223 (.lf 62229455518) (.nd 224 (.lf 62279762596)
  (.lf 62330155675)))) (.nd 227 (.nd 226 (.lf 62481101479) (.lf 62531457706)) (.nd 228 (.lf
  64192414369) (.nd 229 (.lf 62833509040) (.lf 62883816118))))) (.nd 235 (.nd 232 (.nd 231 (.lf
  62934209197) (.lf 63034823353)) (.nd 233 (.lf 63085179580) (.nd 234 (.lf 63940829875) (.lf
  63387230914)))) (.nd 237 (.nd 236 (.lf 63437537992) (.lf 63487931071)) (.nd 238 (.lf
  63588545227) (.nd 239 (.lf 63638901454) (.lf 64293225157)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd
  245 (.nd 242 (.nd 241 (.lf 48354906839) (.lf 48371733201)) (.nd 243 (.lf 48438780634) (.nd 244
  (.lf 48522691293) (.lf 48656921312)))) (.nd 247 (.nd 246 (.lf 49781007060) (.lf 48556307177))
  (.nd 248 (.lf 48573133539) (.nd 249 (.lf 48455631596) (.lf 48673759983))))) (.nd 255 (.nd 252
  (.nd 251 (.lf 48807990002) (.lf 49680417510)) (.nd 253 (.lf 48321499899) (.nd 254 (.lf
  48422187765) (.lf 48506036996)))) (.nd 257 (.nd 256 (.lf 48707412728) (.lf 48724202238)) (.nd
  258 (.lf 52062831361) (.nd 259 (.lf 48858444557) (.lf 48875270919)))))) (.nd 270 (.nd 265 (.nd
  262 (.nd 261 (.lf 48942318352) (.lf 49026229011)) (.nd 263 (.lf 49160459030) (.nd 264 (.lf
  54663398154) (.lf 49059844895)))) (.nd 267 (.nd 266 (.lf 49076671257) (.lf 48959169314)) (.nd
  268 (.lf 49177297701) (.nd 269 (.lf 48606884648) (.lf 49697415964))))) (.nd 275 (.nd 272 (.nd
  271 (.lf 48825037617) (.lf 48925725483)) (.nd 273 (.lf 49009574714) (.nd 274 (.lf 49210950446)
  (.lf 49227739956)))) (.nd 277 (.nd 276 (.lf 50502771511) (.lf 49311650627)) (.nd 278 (.lf
  49328476989) (.nd 279 (.lf 49395524422) (.lf 49479435081))))))) (.nd 300 (.nd 290 (.nd 285 (.nd
  282 (.nd 281 (.lf 49563333452) (.lf 52247700288)) (.nd 283 (.lf 49513050965) (.nd 284 (.lf
  48774902607) (.lf 49412375384)))) (.nd 287 (.nd 286 (.lf 49580172123) (.lf 49110422366)) (.nd
  288 (.lf 49714414418) (.nd 289 (.lf 49278243687) (.lf 49378931553))))) (.nd 295 (.nd 292 (.nd
  291 (.lf 49462780784) (.lf 49613824868)) (.nd 293 (.lf 49630614378) (.nd 294 (.lf 55083172717)
  (.lf 48405902201)))) (.nd 297 (.nd 296 (.lf 49731351411) (.lf 49798398844)) (.nd 298 (.lf
  49831977855) (.nd 299 (.lf 49966207874) (.lf 52700906358)))))) (.nd 310 (.nd 305 (.nd 302 (.nd
  301 (.lf 49865593739) (.lf 49882420101)) (.nd 303 (.lf 49815249806) (.nd 304 (.lf 48624092049)
  (.lf 50016613268)))) (.nd 307 (.nd 306 (.lf 50687714184) (.lf 50066994077)) (.nd 308 (.lf
  50083820439) (.nd 309 (.lf 50150867872) (.lf 50234778531))))) (.nd 315 (.nd 312 (.nd 311 (.lf
  50369008550) (.lf 55519626138)) (.nd 313 (.lf 50268394415) (.nd 314 (.lf 50285220777) (.lf
  50167718834)))) (.nd 317 (.nd 316 (.lf 50385847221) (.lf 49916097464)) (.nd 318 (.lf
  50704638892) (.nd 319 (.lf 50033587137) (.lf 50134275003))))))))
def i3TwinTree_c2 : LookupTree Nat :=
  .nd 400 (.nd 360 (.nd 340 (.nd 330 (.nd 325 (.nd 322 (.nd 321 (.lf 50218124234) (.lf
  50419499966)) (.nd 323 (.lf 50436289476) (.nd 324 (.lf 53120607175) (.lf 49261908947)))) (.nd
  327 (.nd 326 (.lf 49983378381) (.lf 50520187862)) (.nd 328 (.lf 50587321305) (.nd 329 (.lf
  50318898140) (.lf 50721563600))))) (.nd 335 (.nd 332 (.nd 331 (.lf 48976770021) (.lf
  50486744031)) (.nd 333 (.lf 50570593262) (.nd 334 (.lf 50620974050) (.lf 50637763560)))) (.nd
  337 (.nd 336 (.lf 55335347179) (.lf 50772005879)) (.nd 338 (.lf 48473576433) (.nd 339 (.lf
  50805548026) (.lf 50839127037)))))) (.nd 350 (.nd 345 (.nd 342 (.nd 341 (.lf 50973357056) (.lf
  52047111156)) (.nd 343 (.lf 50872742921) (.nd 344 (.lf 50889569283) (.lf 50822398988)))) (.nd
  347 (.nd 346 (.lf 50990195727) (.lf 51124425746)) (.nd 348 (.lf 51996853254) (.nd 349 (.lf
  50738598939) (.lf 50788955157))))) (.nd 355 (.nd 352 (.nd 351 (.lf 49765508132) (.lf
  51023848472)) (.nd 353 (.lf 51040637982) (.nd 354 (.lf 52718322721) (.lf 51174880301)))) (.nd
  357 (.nd 356 (.lf 51191706663) (.lf 51258754096)) (.nd 358 (.lf 51342664755) (.nd 359 (.lf
  51476894774) (.lf 59093763114))))))) (.nd 380 (.nd 370 (.nd 365 (.nd 362 (.nd 361 (.lf
  51376280639) (.lf 51393107001)) (.nd 363 (.lf 51275605058) (.nd 364 (.lf 51493733445) (.lf
  50923320392)))) (.nd 367 (.nd 366 (.lf 52013851708) (.lf 51141473361)) (.nd 368 (.lf
  51242161227) (.nd 369 (.lf 51326010458) (.lf 51527386190))))) (.nd 375 (.nd 372 (.nd 371 (.lf
  51544175700) (.lf 52466885719)) (.nd 373 (.lf 51628086371) (.nd 374 (.lf 51644912733) (.lf
  51711960166)))) (.nd 377 (.nd 376 (.lf 51795870825) (.lf 51879769196)) (.nd 378 (.lf
  52903191648) (.nd 379 (.lf 51829486709) (.lf 51091338351)))))) (.nd 390 (.nd 385 (.nd 382 (.nd
  381 (.lf 51728811128) (.lf 51896607867)) (.nd 383 (.lf 51426858110) (.nd 384 (.lf 52030850162)
  (.lf 51594679431)))) (.nd 387 (.nd 386 (.lf 51695367297) (.lf 51779216528)) (.nd 388 (.lf
  51930260612) (.nd 389 (.lf 51947050122) (.lf 58808894605))))) (.nd 395 (.nd 392 (.nd 391 (.lf
  48759403673) (.lf 52098118803)) (.nd 393 (.lf 52081280156) (.nd 394 (.lf 50940454047) (.lf
  52181980322)))) (.nd 397 (.nd 396 (.lf 52651754646) (.lf 49363457195)) (.nd 398 (.lf
  52198855845) (.nd 399 (.lf 52265903278) (.lf 52299482289)))))))) (.nd 440 (.nd 420 (.nd 410 (.nd
  405 (.nd 402 (.nd 401 (.lf 52433712308) (.lf 62768489640)) (.nd 403 (.lf 52333098173) (.nd 404
  (.lf 52349924535) (.lf 52282754240)))) (.nd 407 (.nd 406 (.lf 49531315395) (.lf 52131796166))
  (.nd 408 (.lf 52668679354) (.nd 409 (.lf 51578197199) (.lf 52148671689))))) (.nd 415 (.nd 412
  (.nd 411 (.lf 52484154578) (.lf 52551288021)) (.nd 413 (.lf 52383528152) (.nd 414 (.lf
  52685530316) (.lf 51293058273)))) (.nd 417 (.nd 416 (.lf 52450710747) (.lf 52534559978)) (.nd
  418 (.lf 52584940766) (.nd 419 (.lf 52601730276) (.lf 62634468583)))))) (.nd 430 (.nd 425 (.nd
  422 (.nd 421 (.lf 51075028211) (.lf 52752798957)) (.nd 423 (.lf 52735960310) (.nd 424 (.lf
  49934189817) (.lf 52836660476)))) (.nd 427 (.nd 426 (.lf 53306434800) (.lf 51679081733)) (.nd
  428 (.lf 52853535999) (.nd 429 (.lf 52920583432) (.lf 52954162443))))) (.nd 435 (.nd 432 (.nd
  431 (.lf 53088392462) (.lf 63171511554)) (.nd 433 (.lf 52987778327) (.nd 434 (.lf 53004604689)
  (.lf 52937434394)))) (.nd 437 (.nd 436 (.lf 51846939933) (.lf 52786476320)) (.nd 438 (.lf
  53323359508) (.nd 439 (.lf 50471269673) (.lf 52803351843))))))) (.nd 460 (.nd 450 (.nd 445 (.nd
  442 (.nd 441 (.lf 53138834732) (.lf 53205968175)) (.nd 443 (.lf 53038208306) (.nd 444 (.lf
  53340210470) (.lf 50186130747)))) (.nd 447 (.nd 446 (.lf 53105390901) (.lf 53189240132)) (.nd
  448 (.lf 53239620920) (.nd 449 (.lf 53256410430) (.lf 63540806977))))) (.nd 455 (.nd 452 (.nd
  451 (.lf 53390652749) (.lf 50538575175)) (.nd 453 (.lf 53424194896) (.nd 454 (.lf 53457773907)
  (.lf 53592003926)))) (.nd 457 (.nd 456 (.lf 55320069450) (.lf 53491389791)) (.nd 458 (.lf
  53508216153) (.nd 459 (.lf 53441045858) (.lf 53608842597)))))) (.nd 470 (.nd 465 (.nd 462 (.nd
  461 (.lf 53743072616) (.lf 54615500124)) (.nd 463 (.lf 53357245809) (.nd 464 (.lf 53407602027)
  (.lf 48911271290)))) (.nd 467 (.nd 466 (.lf 53642495342) (.lf 53659284852)) (.nd 468 (.lf
  54682658167) (.nd 469 (.lf 53793527171) (.lf 53810353533))))) (.nd 475 (.nd 472 (.nd 471 (.lf
  53877400966) (.lf 53961311625)) (.nd 473 (.lf 54095541644) (.nd 474 (.lf 61209093504) (.lf
  53994927509)))) (.nd 477 (.nd 476 (.lf 54011753871) (.lf 53894251928)) (.nd 478 (.lf
  54112380315) (.nd 479 (.lf 53541967262) (.lf 54632498578))))))))
def i3TwinTree_c3 : LookupTree Nat :=
  .nd 560 (.nd 520 (.nd 500 (.nd 490 (.nd 485 (.nd 482 (.nd 481 (.lf 53760120231) (.lf
  53860808097)) (.nd 483 (.lf 53944657328) (.nd 484 (.lf 54146033060) (.lf 54162822570)))) (.nd
  487 (.nd 486 (.lf 55739844013) (.lf 54246733241)) (.nd 488 (.lf 54263559603) (.nd 489 (.lf
  54330607036) (.lf 54414517695))))) (.nd 495 (.nd 492 (.nd 491 (.lf 54498416066) (.lf
  54867527094)) (.nd 493 (.lf 54448133579) (.nd 494 (.lf 53709985221) (.lf 54347457998)))) (.nd
  497 (.nd 496 (.lf 54515254737) (.lf 54045504980)) (.nd 498 (.lf 54649497032) (.nd 499 (.lf
  54213326301) (.lf 54314014167)))))) (.nd 510 (.nd 505 (.nd 502 (.nd 501 (.lf 54397863398) (.lf
  54548907482)) (.nd 503 (.lf 54565696992) (.nd 504 (.lf 60924224995) (.lf 53693306351)))) (.nd
  507 (.nd 506 (.lf 54716765673) (.lf 54699927026)) (.nd 508 (.lf 49129915893) (.nd 509 (.lf
  54800627192) (.lf 55270401516))))) (.nd 515 (.nd 512 (.nd 511 (.lf 54297359873) (.lf
  54817502715)) (.nd 513 (.lf 54884550148) (.nd 514 (.lf 54918129159) (.lf 55052359178)))) (.nd
  517 (.nd 516 (.lf 63726192126) (.lf 54951745043)) (.nd 518 (.lf 54968571405) (.nd 519 (.lf
  54901401110) (.lf 54465218073))))))) (.nd 540 (.nd 530 (.nd 525 (.nd 522 (.nd 521 (.lf
  54750443036) (.lf 55287326224)) (.nd 523 (.lf 49666995749) (.nd 524 (.lf 54767318559) (.lf
  55102801448)))) (.nd 527 (.nd 526 (.lf 55169934891) (.lf 55002175022)) (.nd 528 (.lf
  55304177186) (.nd 529 (.lf 49432188471) (.lf 55069357617))))) (.nd 535 (.nd 532 (.nd 531 (.lf
  55153206848) (.lf 55203587636)) (.nd 533 (.lf 55220377146) (.nd 534 (.lf 63994824253) (.lf
  50673776201)))) (.nd 537 (.nd 536 (.lf 55371445827) (.lf 55354607180)) (.nd 538 (.lf
  53559469647) (.nd 539 (.lf 55455307346) (.lf 55925081670)))))) (.nd 550 (.nd 545 (.nd 542 (.nd
  541 (.lf 50120201819) (.lf 55472182869)) (.nd 543 (.lf 55539230302) (.nd 544 (.lf 55572809313)
  (.lf 55707039332)))) (.nd 547 (.nd 546 (.lf 64229877336) (.lf 55606425197)) (.nd 548 (.lf
  55623251559) (.nd 549 (.lf 55556081264) (.lf 50338391667))))) (.nd 555 (.nd 552 (.nd 551 (.lf
  55405123190) (.lf 55942006378)) (.nd 553 (.lf 54197212799) (.nd 554 (.lf 55421998713) (.lf
  55757481602)))) (.nd 557 (.nd 556 (.lf 55824615045) (.lf 55656855176)) (.nd 558 (.lf
  55958857340) (.nd 559 (.lf 53912073873) (.lf 55724037771)))))))) (.nd 600 (.nd 580 (.nd 570 (.nd
  565 (.nd 562 (.nd 561 (.lf 55807887002) (.lf 55858267790)) (.nd 563 (.lf 55875057300) (.nd 564
  (.lf 64095856279) (.lf 56009299619)))) (.nd 567 (.nd 566 (.lf 56026125981) (.lf 56093173414))
  (.nd 568 (.lf 56177084073) (.nd 569 (.lf 56311314092) (.lf 59297670816))))) (.nd 575 (.nd 572
  (.nd 571 (.lf 56210699957) (.lf 56227526319)) (.nd 573 (.lf 56110024376) (.nd 574 (.lf
  56328152763) (.lf 56462382782)))) (.nd 577 (.nd 576 (.lf 57334810290) (.lf 55975892679)) (.nd
  578 (.lf 56076580545) (.nd 579 (.lf 56160429776) (.lf 56361805508)))))) (.nd 590 (.nd 585 (.nd
  582 (.nd 581 (.lf 56378595018) (.lf 57401968333)) (.nd 583 (.lf 56512837337) (.nd 584 (.lf
  56529663699) (.lf 56596711132)))) (.nd 587 (.nd 586 (.lf 56680621791) (.lf 56814851810)) (.nd
  588 (.lf 61613147862) (.nd 589 (.lf 56714237675) (.lf 56731064037))))) (.nd 595 (.nd 592 (.nd
  591 (.lf 56613562094) (.lf 56831690481)) (.nd 593 (.lf 56261277428) (.nd 594 (.lf 57351808744)
  (.lf 56479430397)))) (.nd 597 (.nd 596 (.lf 56580118263) (.lf 56663967494)) (.nd 598 (.lf
  56865343226) (.nd 599 (.lf 56882132736) (.lf 59667113731))))))) (.nd 620 (.nd 610 (.nd 605 (.nd
  602 (.nd 601 (.lf 56966043407) (.lf 56982869769)) (.nd 603 (.lf 57049917202) (.nd 604 (.lf
  57133827861) (.lf 57217726232)))) (.nd 607 (.nd 606 (.lf 57737832204) (.lf 57167443745)) (.nd
  608 (.lf 56429295387) (.nd 609 (.lf 57066768164) (.lf 57234564903))))) (.nd 615 (.nd 612 (.nd
  611 (.lf 56764815146) (.lf 57368807198)) (.nd 613 (.lf 56932636467) (.nd 614 (.lf 57033324333)
  (.lf 57117173564)))) (.nd 617 (.nd 616 (.lf 57268217648) (.lf 57285007158)) (.nd 618 (.lf
  61428942649) (.nd 619 (.lf 56412616517) (.lf 57486407487)))))) (.nd 630 (.nd 625 (.nd 622 (.nd
  621 (.lf 57419237192) (.lf 57536702283)) (.nd 623 (.lf 57670932302) (.nd 624 (.lf 58342033218)
  (.lf 56127477591)))) (.nd 627 (.nd 626 (.lf 57385793361) (.lf 57469642592)) (.nd 628 (.lf
  57570355028) (.nd 629 (.lf 57587144538) (.lf 59919140701))))) (.nd 635 (.nd 632 (.nd 631 (.lf
  57016743785) (.lf 57687881571)) (.nd 633 (.lf 57754929004) (.nd 634 (.lf 57788508015) (.lf
  57922738034)))) (.nd 637 (.nd 636 (.lf 62016391014) (.lf 57822123899)) (.nd 638 (.lf
  57838950261) (.nd 639 (.lf 57771779966) (.lf 57184601985))))))))
def i3TwinTree_c4 : LookupTree Nat :=
  .nd 720 (.nd 680 (.nd 660 (.nd 650 (.nd 645 (.nd 642 (.nd 641 (.lf 57520158596) (.lf
  58359031672)) (.nd 643 (.lf 57973192589) (.nd 644 (.lf 57990018951) (.lf 58057066384)))) (.nd
  647 (.nd 646 (.lf 58140977043) (.lf 58224875414)) (.nd 648 (.lf 60103935882) (.nd 649 (.lf
  58174592927) (.lf 57637771161))))) (.nd 655 (.nd 652 (.nd 651 (.lf 58073917346) (.lf
  58241714085)) (.nd 653 (.lf 57872627624) (.nd 654 (.lf 58375956380) (.lf 57939785649)))) (.nd
  657 (.nd 656 (.lf 58040473515) (.lf 58124322746)) (.nd 658 (.lf 58275366830) (.nd 659 (.lf
  58292156340) (.lf 62385760183)))))) (.nd 670 (.nd 665 (.nd 662 (.nd 661 (.lf 58426398659) (.lf
  57436592061)) (.nd 663 (.lf 58459940806) (.nd 664 (.lf 58493519817) (.lf 58627749836)))) (.nd
  667 (.nd 666 (.lf 59902830528) (.lf 58527135701)) (.nd 668 (.lf 58543962063) (.nd 669 (.lf
  58476791768) (.lf 58644588507))))) (.nd 675 (.nd 672 (.nd 671 (.lf 58778818526) (.lf
  59248592850)) (.nd 673 (.lf 58392991719) (.nd 674 (.lf 58443347937) (.lf 56060946416)))) (.nd
  677 (.nd 676 (.lf 58678241252) (.lf 58695030762)) (.nd 678 (.lf 59315750893) (.nd 679 (.lf
  51984168953) (.lf 58896431091))))))) (.nd 700 (.nd 690 (.nd 685 (.nd 682 (.nd 681 (.lf
  58829260796) (.lf 58946725887)) (.nd 683 (.lf 58577639426) (.nd 684 (.lf 59265517558) (.lf
  51749361675)))) (.nd 687 (.nd 686 (.lf 58795816965) (.lf 58879666196)) (.nd 688 (.lf
  58980378632) (.nd 689 (.lf 58997168142) (.lf 60322531345))))) (.nd 695 (.nd 692 (.nd 691 (.lf
  51229341725) (.lf 59047573527)) (.nd 693 (.lf 59114620960) (.nd 694 (.lf 59148199971) (.lf
  59232098342)))) (.nd 697 (.nd 696 (.lf 59450214426) (.lf 59181815855)) (.nd 698 (.lf
  58745657385) (.nd 699 (.lf 59131471922) (.lf 51447531573)))))) (.nd 710 (.nd 705 (.nd 702 (.nd
  701 (.lf 58930182200) (.lf 59282516012)) (.nd 703 (.lf 58728904769) (.nd 704 (.lf 59349710907)
  (.lf 59332872260)))) (.nd 707 (.nd 706 (.lf 56279443527) (.lf 59433572426)) (.nd 708 (.lf
  59853015102) (.nd 709 (.lf 59081300051) (.lf 52504680525))))) (.nd 715 (.nd 712 (.nd 711 (.lf
  59467163734) (.lf 59500742745)) (.nd 713 (.lf 59634972764) (.nd 714 (.lf 62621329488) (.lf
  59534358629)))) (.nd 717 (.nd 716 (.lf 59551184991) (.lf 59484014696)) (.nd 718 (.lf
  59198826603) (.nd 719 (.lf 59383388270) (.lf 59869939810)))))))) (.nd 760 (.nd 740 (.nd 730 (.nd
  725 (.nd 722 (.nd 721 (.lf 56917186679) (.lf 59400263793)) (.nd 723 (.lf 59685415034) (.nd 724
  (.lf 59752548477) (.lf 59584788608)))) (.nd 727 (.nd 726 (.lf 59886790772) (.lf 56632047753))
  (.nd 728 (.lf 59651971203) (.nd 729 (.lf 59735820434) (.lf 59786201222))))) (.nd 735 (.nd 732
  (.nd 731 (.lf 59802990732) (.lf 62990624911)) (.nd 733 (.lf 57621977243) (.nd 734 (.lf
  59954059413) (.lf 59937220766)))) (.nd 737 (.nd 736 (.lf 58595068065) (.lf 60037920932)) (.nd
  738 (.lf 60457363608) (.nd 739 (.lf 58024704173) (.lf 60054796455)))))) (.nd 750 (.nd 745 (.nd
  742 (.nd 741 (.lf 60121843888) (.lf 60155422899)) (.nd 743 (.lf 60289652918) (.nd 744 (.lf
  63326341290) (.lf 60189038783)))) (.nd 747 (.nd 746 (.lf 60205865145) (.lf 60138694850)) (.nd
  748 (.lf 58192562373) (.nd 749 (.lf 59987736776) (.lf 60474288316))))) (.nd 755 (.nd 752 (.nd
  751 (.lf 59031484625) (.lf 60004612299)) (.nd 753 (.lf 60340095188) (.nd 754 (.lf 60356896983)
  (.lf 60239468762)))) (.nd 757 (.nd 756 (.lf 60491139278) (.lf 58847008995)) (.nd 758 (.lf
  60306651357) (.nd 759 (.lf 52891085036) (.lf 60390549728))))))) (.nd 780 (.nd 770 (.nd 765 (.nd
  762 (.nd 761 (.lf 60407339238) (.lf 63192320233)) (.nd 763 (.lf 60541581557) (.nd 764 (.lf
  57085524207) (.lf 60575123704)))) (.nd 767 (.nd 766 (.lf 60608702715) (.lf 60742932734)) (.nd
  768 (.lf 61414033650) (.nd 769 (.lf 60642318599) (.lf 60659144961))))) (.nd 775 (.nd 772 (.nd
  771 (.lf 60591974666) (.lf 60759771405)) (.nd 773 (.lf 60894001424) (.nd 774 (.lf 61363775748)
  (.lf 60508174617)))) (.nd 777 (.nd 776 (.lf 60558530835) (.lf 57723144482)) (.nd 778 (.lf
  60793424150) (.nd 779 (.lf 60810213660) (.lf 62034913567)))))) (.nd 790 (.nd 785 (.nd 782 (.nd
  781 (.lf 54602668331) (.lf 61011613989)) (.nd 783 (.lf 60944443694) (.nd 784 (.lf 61061908785)
  (.lf 60692822324)))) (.nd 787 (.nd 786 (.lf 61380700456) (.lf 54367861053)) (.nd 788 (.lf
  60910999863) (.nd 789 (.lf 60994849094) (.lf 61095561530))))) (.nd 795 (.nd 792 (.nd 791 (.lf
  61112351040) (.lf 61833734467)) (.nd 793 (.lf 53847841103) (.nd 794 (.lf 61162756425) (.lf
  61229803858)))) (.nd 797 (.nd 796 (.lf 61263382869) (.lf 61347281240)) (.nd 798 (.lf
  62169377100) (.nd 799 (.lf 61296998753) (.lf 60860840283))))))))
def i3TwinTree_c5 : LookupTree Nat :=
  .nd 880 (.nd 840 (.nd 820 (.nd 810 (.nd 805 (.nd 802 (.nd 801 (.lf 61246654820) (.lf
  54066030951)) (.nd 803 (.lf 61045365098) (.nd 804 (.lf 61397698910) (.lf 57320872307)))) (.nd
  807 (.nd 806 (.lf 61464893805) (.lf 61448055158)) (.nd 808 (.lf 60709882233) (.nd 809 (.lf
  61548755324) (.lf 61968198000))))) (.nd 815 (.nd 812 (.nd 811 (.lf 56565971333) (.lf
  61565630847)) (.nd 813 (.lf 61632678280) (.nd 814 (.lf 61666257291) (.lf 61800487310)))) (.nd
  817 (.nd 816 (.lf 63880874370) (.lf 61699873175)) (.nd 818 (.lf 61716699537) (.nd 819 (.lf
  61649529242) (.lf 56784161181)))))) (.nd 830 (.nd 825 (.nd 822 (.nd 821 (.lf 61498571168) (.lf
  61985122708)) (.nd 823 (.lf 61146298793) (.nd 824 (.lf 61515446691) (.lf 61850929580)))) (.nd
  827 (.nd 826 (.lf 61867731375) (.lf 61750303154)) (.nd 828 (.lf 62001973670) (.nd 829 (.lf
  60961823163) (.lf 61817485749))))) (.nd 835 (.nd 832 (.nd 831 (.lf 54854904260) (.lf
  61901384120)) (.nd 833 (.lf 61918173630) (.nd 834 (.lf 63746853313) (.lf 60844456397)))) (.nd
  837 (.nd 836 (.lf 62069242311) (.lf 62052403664)) (.nd 838 (.lf 57891678675) (.nd 839 (.lf
  62153103830) (.lf 62572546506))))))) (.nd 860 (.nd 850 (.nd 845 (.nd 842 (.nd 841 (.lf
  61196851679) (.lf 55777860057)) (.nd 843 (.lf 62186695138) (.nd 844 (.lf 62220274149) (.lf
  62354504168)))) (.nd 847 (.nd 846 (.lf 64082569692) (.lf 62253890033)) (.nd 848 (.lf
  62270716395) (.nd 849 (.lf 62203546100) (.lf 61314378231))))) (.nd 855 (.nd 852 (.nd 851 (.lf
  62102919674) (.lf 62589471214)) (.nd 853 (.lf 58328095235) (.nd 854 (.lf 62119795197) (.lf
  62404946438)))) (.nd 857 (.nd 856 (.lf 62472079881) (.lf 62304320012)) (.nd 858 (.lf
  62606322176) (.nd 859 (.lf 58093287957) (.lf 62371502607)))))) (.nd 870 (.nd 865 (.nd 862 (.nd
  861 (.lf 62455351838) (.lf 62505732626)) (.nd 863 (.lf 62522522136) (.nd 864 (.lf 64351201819)
  (.lf 52640766503)))) (.nd 867 (.nd 866 (.lf 62673590817) (.lf 62656752170)) (.nd 868 (.lf
  59603323437) (.nd 869 (.lf 62757452336) (.lf 63126563364))))) (.nd 875 (.nd 872 (.nd 871 (.lf
  52238187065) (.lf 55123917363)) (.nd 873 (.lf 62791043644) (.nd 874 (.lf 62824622655) (.lf
  62958852674)))) (.nd 877 (.nd 876 (.lf 63982275126) (.lf 62858238539)) (.nd 878 (.lf
  62875064901) (.nd 879 (.lf 62807894606) (.lf 52406045265)))))))) (.nd 920 (.nd 900 (.nd 890 (.nd
  885 (.nd 882 (.nd 881 (.lf 62707268180) (.lf 63143488072)) (.nd 883 (.lf 59838413405) (.nd 884
  (.lf 62724143703) (.lf 63009294944)))) (.nd 887 (.nd 886 (.lf 63026096739) (.lf 62908668518))
  (.nd 888 (.lf 63160339034) (.nd 889 (.lf 59704269423) (.lf 62975851113))))) (.nd 895 (.nd 892
  (.nd 891 (.lf 61600082552) (.lf 63059749484)) (.nd 893 (.lf 63076538994) (.nd 894 (.lf
  63898585717) (.lf 60442540673)))) (.nd 897 (.nd 896 (.lf 63227607675) (.lf 63210769028)) (.nd
  898 (.lf 53060577927) (.nd 899 (.lf 63311469194) (.lf 63680580222)))))) (.nd 910 (.nd 905 (.nd
  902 (.nd 901 (.lf 60090292883) (.lf 62422375053)) (.nd 903 (.lf 63345060502) (.nd 904 (.lf
  63378639513) (.lf 63512869532)))) (.nd 907 (.nd 906 (.lf 64334965392) (.lf 63412255397)) (.nd
  908 (.lf 63429081759) (.nd 909 (.lf 63361911464) (.lf 60258151083))))) (.nd 915 (.nd 912 (.nd
  911 (.lf 63261285038) (.lf 63697504930)) (.nd 913 (.lf 53295667895) (.nd 914 (.lf 63278160561)
  (.lf 63563311802)))) (.nd 917 (.nd 916 (.lf 63580113597) (.lf 63462685376)) (.nd 918 (.lf
  63714355892) (.nd 919 (.lf 53161523913) (.lf 63529867971))))))) (.nd 940 (.nd 930 (.nd 925 (.nd
  922 (.nd 921 (.lf 55510321874) (.lf 63613766342)) (.nd 923 (.lf 63630555852) (.nd 924 (.lf
  64251275983) (.lf 61952858843)))) (.nd 927 (.nd 926 (.lf 63781624533) (.lf 63764785886)) (.nd
  928 (.lf 55023880929) (.nd 929 (.lf 63865486052) (.lf 64033270488))))) (.nd 935 (.nd 932 (.nd
  931 (.lf 63110560493) (.lf 63932693223)) (.nd 933 (.lf 63915854576) (.nd 934 (.lf 61768395507)
  (.lf 63815228150)))) (.nd 937 (.nd 936 (.lf 64050121450) (.lf 55258897151)) (.nd 938 (.lf
  63832103673) (.nd 939 (.lf 64016591618) (.lf 62926097157)))))) (.nd 950 (.nd 945 (.nd 942 (.nd
  941 (.lf 63966296840) (.lf 64066972412)) (.nd 943 (.lf 55913282321) (.nd 944 (.lf 64134167307)
  (.lf 64117328660)))) (.nd 947 (.nd 946 (.lf 62322191127) (.lf 64218028826)) (.nd 948 (.lf
  64385813262) (.nd 949 (.lf 63664429859) (.lf 64285235997))))) (.nd 955 (.nd 952 (.nd 951 (.lf
  64268397350) (.lf 55678487337)) (.nd 953 (.lf 64167770924) (.nd 954 (.lf 64402664224) (.lf
  62557207349)))) (.nd 957 (.nd 956 (.lf 64184646447) (.lf 64369134392)) (.nd 958 (.lf
  63479966523) (.nd 959 (.lf 64318839614) (.lf 64419515186))))))))
def i3TwinTree_c6 : LookupTree Nat :=
  .nd 1040 (.nd 1000 (.nd 980 (.nd 970 (.nd 965 (.nd 962 (.nd 961 (.lf 12683576016) (.lf
  12129940338)) (.nd 963 (.lf 12736881384) (.nd 964 (.lf 16961790714) (.lf 12231328482)))) (.nd
  967 (.nd 966 (.lf 12432667428) (.lf 15251251932)) (.nd 968 (.lf 12533465853) (.nd 969 (.lf
  12885800082) (.lf 14244766446))))) (.nd 975 (.nd 972 (.nd 971 (.lf 13589607174) (.lf
  13035971952)) (.nd 973 (.lf 13643072286) (.nd 974 (.lf 16609530672) (.lf 13137371928)))) (.nd
  977 (.nd 976 (.lf 13338710874) (.lf 25518981906)) (.nd 978 (.lf 13439324979) (.nd 979 (.lf
  13791658956) (.lf 14496006972)))))) (.nd 990 (.nd 985 (.nd 982 (.nd 981 (.lf 13942371492) (.lf
  14549263188)) (.nd 983 (.lf 26575627110) (.nd 984 (.lf 14043452238) (.lf 20385252168)))) (.nd
  987 (.nd 986 (.lf 14345368425) (.lf 14697702942)) (.nd 988 (.lf 12636549981) (.nd 989 (.lf
  14847874074) (.lf 12334891914))))) (.nd 995 (.nd 992 (.nd 991 (.lf 14949458820) (.lf
  15150797748)) (.nd 993 (.lf 21291271038) (.nd 994 (.lf 16358585232) (.lf 16006017942)))) (.nd
  997 (.nd 996 (.lf 15452382804) (.lf 16059581358)) (.nd 998 (.lf 22347830208) (.nd 999 (.lf
  15553512360) (.lf 15754851288))))))) (.nd 1020 (.nd 1010 (.nd 1005 (.nd 1002 (.nd 1001 (.lf
  27633132450) (.lf 15855465411)) (.nd 1003 (.lf 16207799586) (.nd 1004 (.lf 16663155666) (.lf
  22699672548)))) (.nd 1007 (.nd 1006 (.lf 16459518951) (.lf 16811853378)) (.nd 1008 (.lf
  15355048923) (.nd 1009 (.lf 17515463664) (.lf 17569899528))))) (.nd 1015 (.nd 1012 (.nd 1011
  (.lf 17063535618) (.lf 17264874564)) (.nd 1013 (.lf 19781469180) (.nd 1014 (.lf 17365672989)
  (.lf 17718007020)))) (.nd 1017 (.nd 1016 (.lf 19076973582) (.lf 18421629990)) (.nd 1018 (.lf
  17867995158) (.nd 1019 (.lf 18476090430) (.lf 20837573712)))))) (.nd 1030 (.nd 1025 (.nd 1022
  (.nd 1021 (.lf 17969579064) (.lf 18170918010)) (.nd 1023 (.lf 35183027250) (.nd 1024 (.lf
  18271532115) (.lf 18623866056)))) (.nd 1027 (.nd 1026 (.lf 19327661148) (.lf 18774025470)) (.nd
  1028 (.lf 19382281332) (.nd 1029 (.lf 34427180166) (.lf 18875659374))))) (.nd 1035 (.nd 1032
  (.nd 1031 (.lf 21895570536) (.lf 19177575561)) (.nd 1033 (.lf 19529910258) (.nd 1034 (.lf
  17469568125) (.lf 17166251160)))) (.nd 1037 (.nd 1036 (.lf 19680621762) (.lf 20586812574)) (.nd
  1038 (.lf 19982195250) (.nd 1039 (.lf 14148084924) (.lf 20083655862)))))))) (.nd 1080 (.nd 1060
  (.nd 1050 (.nd 1045 (.nd 1042 (.nd 1041 (.lf 20284994772) (.lf 44242871472)) (.nd 1043 (.lf
  20892193998) (.nd 1044 (.lf 35685422304) (.lf 20687672547)))) (.nd 1047 (.nd 1046 (.lf
  21040007712) (.lf 19886003415)) (.nd 1048 (.lf 15053501682) (.nd 1049 (.lf 21190939932) (.lf
  22096614648))))) (.nd 1055 (.nd 1052 (.nd 1051 (.lf 21491960034) (.lf 18980291862)) (.nd 1053
  (.lf 21593679120) (.nd 1054 (.lf 21795018030) (.lf 45148914954)))) (.nd 1057 (.nd 1056 (.lf
  22401553704) (.lf 46205044026)) (.nd 1058 (.lf 22197695805) (.nd 1059 (.lf 22550031024) (.lf
  21396321585)))))) (.nd 1070 (.nd 1065 (.nd 1062 (.nd 1061 (.lf 23253333318) (.lf 23309108574))
  (.nd 1063 (.lf 22801712472) (.nd 1064 (.lf 23003051418) (.lf 27029595474)))) (.nd 1067 (.nd 1066
  (.lf 23103849843) (.lf 23456183784)) (.nd 1068 (.lf 24815150436) (.nd 1069 (.lf 24159622524)
  (.lf 23605987656))))) (.nd 1075 (.nd 1072 (.nd 1071 (.lf 24215299476) (.lf 28085515686)) (.nd
  1073 (.lf 23707755918) (.nd 1074 (.lf 23909094864) (.lf 40317224328)))) (.nd 1077 (.nd 1076 (.lf
  24009708969) (.lf 24362043000)) (.nd 1078 (.lf 25065530802) (.nd 1079 (.lf 24511895034) (.lf
  25121490378))))))) (.nd 1100 (.nd 1090 (.nd 1085 (.nd 1082 (.nd 1081 (.lf 39561070044) (.lf
  24613836228)) (.nd 1083 (.lf 26123797950) (.nd 1084 (.lf 24915752415) (.lf 25268087076)))) (.nd
  1087 (.nd 1086 (.lf 23208777171) (.lf 13242963438)) (.nd 1088 (.lf 25419167256) (.nd 1089 (.lf
  26324325876) (.lf 25719880122))))) (.nd 1095 (.nd 1092 (.nd 1091 (.lf 24719132178) (.lf
  25821832716)) (.nd 1093 (.lf 26023171626) (.nd 1094 (.lf 46659159558) (.lf 26629043748)))) (.nd
  1097 (.nd 1096 (.lf 43839407670) (.lf 26425849401)) (.nd 1098 (.lf 26778184440) (.nd 1099 (.lf
  25625212461) (.lf 22905017928)))))) (.nd 1110 (.nd 1105 (.nd 1102 (.nd 1101 (.lf 26928526962)
  (.lf 27834938958)) (.nd 1103 (.lf 27230026440) (.nd 1104 (.lf 15659804268) (.lf 27331855974))))
  (.nd 1107 (.nd 1106 (.lf 27533194884) (.lf 47867192928)) (.nd 1108 (.lf 28141352574) (.nd 1109
  (.lf 42329384592) (.lf 27935872659))))) (.nd 1115 (.nd 1112 (.nd 1111 (.lf 28288207626) (.lf
  27135530631)) (.nd 1113 (.lf 28991153820) (.nd 1114 (.lf 28437518310) (.lf 29048317620)))) (.nd
  1117 (.nd 1116 (.lf 31407097542) (.lf 28539889326)) (.nd 1118 (.lf 28741228272) (.nd 1119 (.lf
  35485681320) (.lf 28842026697))))))))
def i3TwinTree_c7 : LookupTree Nat :=
  .nd 1200 (.nd 1160 (.nd 1140 (.nd 1130 (.nd 1125 (.nd 1122 (.nd 1121 (.lf 29194360638) (.lf
  30553327290)) (.nd 1123 (.lf 29897615058) (.nd 1124 (.lf 29343979902) (.lf 29954508522)))) (.nd
  1127 (.nd 1126 (.lf 36541417212) (.lf 29445932772)) (.nd 1128 (.lf 29647271718) (.nd 1129 (.lf
  41223562974) (.lf 29747885823))))) (.nd 1135 (.nd 1132 (.nd 1131 (.lf 30100220016) (.lf
  30803154696)) (.nd 1133 (.lf 30249518946) (.nd 1134 (.lf 30860699424) (.lf 38403258162)))) (.nd
  1137 (.nd 1136 (.lf 30352013082) (.lf 32163964692)) (.nd 1138 (.lf 30653929269) (.nd 1139 (.lf
  31006263660) (.lf 28947986217)))))) (.nd 1150 (.nd 1145 (.nd 1142 (.nd 1141 (.lf 31464421188)
  (.lf 33269380950)) (.nd 1143 (.lf 31157344128) (.nd 1144 (.lf 31258093401) (.lf 31610427540))))
  (.nd 1147 (.nd 1146 (.lf 32667404106) (.lf 31759493400)) (.nd 1148 (.lf 30458414970) (.nd 1149
  (.lf 31861999476) (.lf 32063338404))))) (.nd 1155 (.nd 1152 (.nd 1151 (.lf 42129680238) (.lf
  32917575558)) (.nd 1153 (.lf 32363940006) (.nd 1154 (.lf 32975144862) (.lf 43185256368)))) (.nd
  1157 (.nd 1156 (.lf 32466089880) (.lf 37599930258)) (.nd 1158 (.lf 32768006067) (.nd 1159 (.lf
  33120340476) (.lf 31364495271))))))) (.nd 1180 (.nd 1170 (.nd 1165 (.nd 1162 (.nd 1161 (.lf
  33823041468) (.lf 33881335764)) (.nd 1163 (.lf 33372096462) (.nd 1164 (.lf 33573435390) (.lf
  36995999688)))) (.nd 1167 (.nd 1166 (.lf 33674160105) (.lf 34026494010)) (.nd 1168 (.lf
  35083470810) (.nd 1169 (.lf 34481960952) (.lf 38051084298))))) (.nd 1175 (.nd 1172 (.nd 1171
  (.lf 34176432180) (.lf 34278103053)) (.nd 1173 (.lf 34630437066) (.nd 1174 (.lf 34779465804)
  (.lf 18077567022)))) (.nd 1177 (.nd 1176 (.lf 34882156584) (.lf 36090128418)) (.nd 1178 (.lf
  33780930615) (.nd 1179 (.lf 28647028800) (.lf 35385497706)))))) (.nd 1190 (.nd 1185 (.nd 1182
  (.nd 1181 (.lf 36291024966) (.lf 34989221988)) (.nd 1183 (.lf 35788163166) (.nd 1184 (.lf
  35989502076) (.lf 43639924824)))) (.nd 1187 (.nd 1186 (.lf 36598470774) (.lf 44695156872)) (.nd
  1188 (.lf 36392179851) (.nd 1189 (.lf 36744514134) (.lf 35593312383))))) (.nd 1195 (.nd 1192
  (.nd 1191 (.lf 33478277274) (.lf 36895299780)) (.nd 1193 (.lf 37801343136) (.nd 1194 (.lf
  37195803276) (.lf 32573671614)))) (.nd 1197 (.nd 1196 (.lf 37298186424) (.lf 37499525334)) (.nd
  1198 (.lf 45753927858) (.nd 1199 (.lf 38109526224) (.lf 37902203109)))))))) (.nd 1240 (.nd 1220
  (.nd 1210 (.nd 1205 (.nd 1202 (.nd 1201 (.lf 38254537338) (.lf 37103630553)) (.nd 1203 (.lf
  38956931310) (.nd 1204 (.lf 39016417542) (.lf 38506219776)))) (.nd 1207 (.nd 1206 (.lf
  38707558704) (.lf 40620173562)) (.nd 1208 (.lf 38808283419) (.nd 1209 (.lf 39160617414) (.lf
  40217594124))))) (.nd 1215 (.nd 1212 (.nd 1211 (.lf 39617190186) (.lf 41675024700)) (.nd 1213
  (.lf 39310629222) (.nd 1214 (.lf 39412226367) (.lf 39764560290)))) (.nd 1217 (.nd 1216 (.lf
  39913478616) (.lf 23816628576)) (.nd 1218 (.lf 40016279898) (.nd 1219 (.lf 42734201172) (.lf
  38916012393)))))) (.nd 1230 (.nd 1225 (.nd 1222 (.nd 1221 (.lf 38611958130) (.lf 40518957468))
  (.nd 1223 (.lf 41425516920) (.nd 1224 (.lf 40819632750) (.lf 29554657686)))) (.nd 1227 (.nd 1226
  (.lf 40922286480) (.lf 41123625390)) (.nd 1228 (.lf 46962108810) (.nd 1229 (.lf 41734658472)
  (.lf 41526303165))))) (.nd 1235 (.nd 1232 (.nd 1231 (.lf 41878637268) (.lf 40728394161)) (.nd
  1233 (.lf 31970171340) (.nd 1234 (.lf 42029570550) (.lf 42935024082)))) (.nd 1237 (.nd 1236 (.lf
  40124672496) (.lf 42432309738)) (.nd 1238 (.lf 42633648648) (.nd 1239 (.lf 47566162404) (.lf
  43242985986))))))) (.nd 1260 (.nd 1250 (.nd 1245 (.nd 1242 (.nd 1241 (.lf 45349542420) (.lf
  43036326423)) (.nd 1243 (.lf 43388660526) (.nd 1244 (.lf 42238712331) (.lf 35891616294)))) (.nd
  1247 (.nd 1246 (.lf 43538266704) (.lf 44445268524)) (.nd 1248 (.lf 20193708618) (.nd 1249 (.lf
  43942332996) (.lf 44143671906))))) (.nd 1255 (.nd 1252 (.nd 1251 (.lf 47264246334) (.lf
  44753820252)) (.nd 1253 (.lf 44546349681) (.nd 1254 (.lf 44898683622) (.lf 43749030501)))) (.nd
  1257 (.nd 1256 (.lf 21702294144) (.lf 45049322154)) (.nd 1258 (.lf 45954259590) (.nd 1259 (.lf
  37407500964) (.lf 45452356254)))))) (.nd 1270 (.nd 1265 (.nd 1262 (.nd 1261 (.lf 45653695164)
  (.lf 48170289816)) (.nd 1263 (.lf 46260304566) (.nd 1264 (.lf 46056372939) (.lf 46408706844))))
  (.nd 1267 (.nd 1266 (.lf 45259348671) (.lf 25931037402)) (.nd 1268 (.lf 46559492850) (.nd 1269
  (.lf 47162514144) (.lf 41031269100))))) (.nd 1275 (.nd 1272 (.nd 1271 (.lf 46861630212) (.lf
  44046744318)) (.nd 1273 (.lf 46769593095) (.nd 1274 (.lf 42537163536) (.lf 47464577832)))) (.nd
  1277 (.nd 1276 (.lf 48069516054) (.lf 27442092834)) (.nd 1278 (.lf 47767673658) (.nd 1279 (.lf
  45560748852) (.lf 47675783997))))))))
def i3TwinTree : LookupTree Nat :=
  .nd 640 (.nd 320 (.nd 160 i3TwinTree_c0 i3TwinTree_c1) (.nd 480 i3TwinTree_c2 i3TwinTree_c3))
  (.nd 960 (.nd 800 i3TwinTree_c4 i3TwinTree_c5) (.nd 1120 i3TwinTree_c6 i3TwinTree_c7))

def i3VertFaceTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 15)) (.nd 3 (.lf 30) (.nd 4
  (.lf 45) (.lf 60)))) (.nd 7 (.nd 6 (.lf 75) (.lf 90)) (.nd 8 (.lf 105) (.nd 9 (.lf 120) (.lf
  135))))) (.nd 15 (.nd 12 (.nd 11 (.lf 150) (.lf 165)) (.nd 13 (.lf 180) (.nd 14 (.lf 198) (.lf
  216)))) (.nd 17 (.nd 16 (.lf 234) (.lf 252)) (.nd 18 (.lf 270) (.nd 19 (.lf 288) (.lf 306))))))
  (.nd 30 (.nd 25 (.nd 22 (.nd 21 (.lf 324) (.lf 342)) (.nd 23 (.lf 360) (.nd 24 (.lf 378) (.lf
  396)))) (.nd 27 (.nd 26 (.lf 414) (.lf 432)) (.nd 28 (.lf 450) (.nd 29 (.lf 468) (.lf 486)))))
  (.nd 35 (.nd 32 (.nd 31 (.lf 504) (.lf 522)) (.nd 33 (.lf 540) (.nd 34 (.lf 558) (.lf 576))))
  (.nd 37 (.nd 36 (.lf 594) (.lf 612)) (.nd 38 (.lf 630) (.nd 39 (.lf 648) (.lf 666))))))) (.nd 60
  (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 684) (.lf 702)) (.nd 43 (.lf 720) (.nd 44 (.lf 738) (.lf
  756)))) (.nd 47 (.nd 46 (.lf 774) (.lf 792)) (.nd 48 (.lf 810) (.nd 49 (.lf 828) (.lf 846)))))
  (.nd 55 (.nd 52 (.nd 51 (.lf 864) (.lf 882)) (.nd 53 (.lf 900) (.nd 54 (.lf 918) (.lf 936))))
  (.nd 57 (.nd 56 (.lf 954) (.lf 972)) (.nd 58 (.lf 990) (.nd 59 (.lf 1008) (.lf 1026)))))) (.nd
  70 (.nd 65 (.nd 62 (.nd 61 (.lf 1044) (.lf 1062)) (.nd 63 (.lf 1080) (.nd 64 (.lf 1098) (.lf
  1116)))) (.nd 67 (.nd 66 (.lf 1134) (.lf 1152)) (.nd 68 (.lf 1170) (.nd 69 (.lf 1188) (.lf
  1206))))) (.nd 75 (.nd 72 (.nd 71 (.lf 1224) (.lf 1242)) (.nd 73 (.lf 1260) (.nd 74 (.lf 1278)
  (.lf 1296)))) (.nd 77 (.nd 76 (.lf 1314) (.lf 1332)) (.nd 78 (.lf 1350) (.nd 79 (.lf 1368) (.lf
  1386)))))))) (.nd 120 (.nd 100 (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 1404) (.lf 1422)) (.nd 83
  (.lf 1440) (.nd 84 (.lf 1458) (.lf 1476)))) (.nd 87 (.nd 86 (.lf 1494) (.lf 1512)) (.nd 88 (.lf
  1530) (.nd 89 (.lf 1548) (.lf 1566))))) (.nd 95 (.nd 92 (.nd 91 (.lf 1584) (.lf 1602)) (.nd 93
  (.lf 1620) (.nd 94 (.lf 1638) (.lf 1656)))) (.nd 97 (.nd 96 (.lf 1674) (.lf 1692)) (.nd 98 (.lf
  1710) (.nd 99 (.lf 1728) (.lf 1746)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf 1764) (.lf
  1782)) (.nd 103 (.lf 1800) (.nd 104 (.lf 1818) (.lf 1836)))) (.nd 107 (.nd 106 (.lf 1854) (.lf
  1872)) (.nd 108 (.lf 1890) (.nd 109 (.lf 1908) (.lf 1926))))) (.nd 115 (.nd 112 (.nd 111 (.lf
  1944) (.lf 1962)) (.nd 113 (.lf 1980) (.nd 114 (.lf 1998) (.lf 2016)))) (.nd 117 (.nd 116 (.lf
  2034) (.lf 2052)) (.nd 118 (.lf 2070) (.nd 119 (.lf 2088) (.lf 2106))))))) (.nd 140 (.nd 130
  (.nd 125 (.nd 122 (.nd 121 (.lf 2124) (.lf 2142)) (.nd 123 (.lf 2160) (.nd 124 (.lf 2178) (.lf
  2196)))) (.nd 127 (.nd 126 (.lf 2214) (.lf 2232)) (.nd 128 (.lf 2250) (.nd 129 (.lf 2268) (.lf
  2286))))) (.nd 135 (.nd 132 (.nd 131 (.lf 2304) (.lf 2322)) (.nd 133 (.lf 2340) (.nd 134 (.lf
  2358) (.lf 2376)))) (.nd 137 (.nd 136 (.lf 2394) (.lf 2412)) (.nd 138 (.lf 2430) (.nd 139 (.lf
  2448) (.lf 2466)))))) (.nd 150 (.nd 145 (.nd 142 (.nd 141 (.lf 2484) (.lf 2502)) (.nd 143 (.lf
  2520) (.nd 144 (.lf 2538) (.lf 2556)))) (.nd 147 (.nd 146 (.lf 2574) (.lf 2592)) (.nd 148 (.lf
  2610) (.nd 149 (.lf 2628) (.lf 2646))))) (.nd 155 (.nd 152 (.nd 151 (.lf 2664) (.lf 2682)) (.nd
  153 (.lf 2700) (.nd 154 (.lf 2718) (.lf 2736)))) (.nd 157 (.nd 156 (.lf 2754) (.lf 2772)) (.nd
  158 (.lf 2790) (.nd 159 (.lf 2808) (.lf 2826))))))))
def i3VertFaceTree_c1 : LookupTree Nat :=
  .nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 2844) (.lf 2862)) (.nd 163 (.lf 1)
  (.nd 164 (.lf 721) (.lf 2)))) (.nd 167 (.nd 166 (.lf 181) (.lf 727)) (.nd 168 (.lf 182) (.nd 169
  (.lf 217) (.lf 745))))) (.nd 175 (.nd 172 (.nd 171 (.lf 218) (.lf 16)) (.nd 173 (.lf 775) (.nd
  174 (.lf 17) (.lf 199)))) (.nd 177 (.nd 176 (.lf 781) (.lf 200)) (.nd 178 (.lf 190) (.nd 179
  (.lf 799) (.lf 184)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf 121) (.lf 829)) (.nd 183 (.lf
  122) (.nd 184 (.lf 224) (.lf 835)))) (.nd 187 (.nd 186 (.lf 227) (.lf 208)) (.nd 188 (.lf 853)
  (.nd 189 (.lf 202) (.lf 743))))) (.nd 195 (.nd 192 (.nd 191 (.lf 797) (.lf 751)) (.nd 193 (.lf
  4) (.nd 194 (.lf 725) (.lf 235)))) (.nd 197 (.nd 196 (.lf 889) (.lf 236)) (.nd 198 (.lf 733)
  (.nd 199 (.lf 188) (.lf 136))))))) (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf 919) (.lf
  137)) (.nd 203 (.lf 253) (.nd 204 (.lf 925) (.lf 254)))) (.nd 207 (.nd 206 (.lf 244) (.lf 943))
  (.nd 208 (.lf 238) (.nd 209 (.lf 817) (.lf 23))))) (.nd 215 (.nd 212 (.nd 211 (.lf 193) (.lf
  824)) (.nd 213 (.lf 262) (.nd 214 (.lf 979) (.lf 256)))) (.nd 217 (.nd 216 (.lf 905) (.lf 941))
  (.nd 218 (.lf 913) (.nd 219 (.lf 8) (.lf 1009)))))) (.nd 230 (.nd 225 (.nd 222 (.nd 221 (.lf 10)
  (.lf 271)) (.nd 223 (.lf 1015) (.nd 224 (.lf 272) (.lf 307)))) (.nd 227 (.nd 226 (.lf 1033) (.lf
  308)) (.nd 228 (.lf 61) (.nd 229 (.lf 1063) (.lf 62))))) (.nd 235 (.nd 232 (.nd 231 (.lf 289)
  (.lf 1069)) (.nd 233 (.lf 290) (.nd 234 (.lf 280) (.lf 1087)))) (.nd 237 (.nd 236 (.lf 274) (.lf
  76)) (.nd 238 (.lf 1117) (.nd 239 (.lf 77) (.lf 314)))))))
def i3VertFaceTree_c2 : LookupTree Nat :=
  .nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf 1123) (.lf 317)) (.nd 243 (.lf 298)
  (.nd 244 (.lf 1141) (.lf 292)))) (.nd 247 (.nd 246 (.lf 1031) (.lf 1085)) (.nd 248 (.lf 1039)
  (.nd 249 (.lf 763) (.lf 220))))) (.nd 255 (.nd 252 (.nd 251 (.lf 770) (.lf 1021)) (.nd 253 (.lf
  278) (.nd 254 (.lf 124) (.lf 833)))) (.nd 257 (.nd 256 (.lf 325) (.lf 1195)) (.nd 258 (.lf 326)
  (.nd 259 (.lf 841) (.lf 230)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261 (.lf 1105) (.lf 68)) (.nd
  263 (.lf 283) (.nd 264 (.lf 1112) (.lf 334)))) (.nd 267 (.nd 266 (.lf 1231) (.lf 328)) (.nd 268
  (.lf 1175) (.nd 269 (.lf 1211) (.lf 1183))))) (.nd 275 (.nd 272 (.nd 271 (.lf 887) (.lf 310))
  (.nd 273 (.lf 1058) (.nd 274 (.lf 895) (.lf 242)))) (.nd 277 (.nd 276 (.lf 79) (.lf 1121)) (.nd
  278 (.lf 343) (.nd 279 (.lf 1285) (.lf 344))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281
  (.lf 1129) (.lf 320)) (.nd 283 (.lf 961) (.nd 284 (.lf 143) (.lf 247)))) (.nd 287 (.nd 286 (.lf
  968) (.lf 352)) (.nd 288 (.lf 1321) (.nd 289 (.lf 346) (.lf 1265))))) (.nd 295 (.nd 292 (.nd 291
  (.lf 1301) (.lf 1273)) (.nd 293 (.lf 26) (.nd 294 (.lf 1351) (.lf 19)))) (.nd 297 (.nd 296 (.lf
  361) (.lf 1357)) (.nd 298 (.lf 362) (.nd 299 (.lf 397) (.lf 1375)))))) (.nd 310 (.nd 305 (.nd
  302 (.nd 301 (.lf 398) (.lf 106)) (.nd 303 (.lf 1405) (.nd 304 (.lf 107) (.lf 379)))) (.nd 307
  (.nd 306 (.lf 1411) (.lf 380)) (.nd 308 (.lf 370) (.nd 309 (.lf 1429) (.lf 364))))) (.nd 315
  (.nd 312 (.nd 311 (.lf 91) (.lf 1459)) (.nd 313 (.lf 92) (.nd 314 (.lf 404) (.lf 1465)))) (.nd
  318 (.nd 316 (.lf 407) (.nd 317 (.lf 388) (.lf 1483))) (.nd 319 (.lf 382) (.nd 320 (.lf 1373)
  (.lf 1427)))))))
def i3VertFaceTree_c3 : LookupTree Nat :=
  .nd 401 (.nd 361 (.nd 341 (.nd 331 (.nd 326 (.nd 323 (.nd 322 (.lf 1381) (.lf 779)) (.nd 324
  (.lf 400) (.nd 325 (.lf 1400) (.lf 787)))) (.nd 328 (.nd 327 (.lf 206) (.lf 94)) (.nd 329 (.lf
  1463) (.nd 330 (.lf 415) (.lf 1537))))) (.nd 336 (.nd 333 (.nd 332 (.lf 416) (.lf 1471)) (.nd
  334 (.lf 410) (.nd 335 (.lf 871) (.lf 128)))) (.nd 338 (.nd 337 (.lf 211) (.lf 878)) (.nd 339
  (.lf 424) (.nd 340 (.lf 1573) (.lf 418)))))) (.nd 351 (.nd 346 (.nd 343 (.nd 342 (.lf 1517) (.lf
  1553)) (.nd 344 (.lf 1525) (.nd 345 (.lf 997) (.lf 265)))) (.nd 348 (.nd 347 (.lf 1004) (.lf
  1363)) (.nd 349 (.lf 368) (.nd 350 (.lf 139) (.lf 923))))) (.nd 356 (.nd 353 (.nd 352 (.lf 433)
  (.lf 1627)) (.nd 354 (.lf 434) (.nd 355 (.lf 931) (.lf 260)))) (.nd 358 (.nd 357 (.lf 1447) (.lf
  113)) (.nd 359 (.lf 373) (.nd 360 (.lf 1454) (.lf 442))))))) (.nd 381 (.nd 371 (.nd 366 (.nd 363
  (.nd 362 (.lf 1663) (.lf 436)) (.nd 364 (.lf 1607) (.nd 365 (.lf 1643) (.lf 1615)))) (.nd 368
  (.nd 367 (.lf 31) (.lf 1693)) (.nd 369 (.lf 32) (.nd 370 (.lf 451) (.lf 1699))))) (.nd 376 (.nd
  373 (.nd 372 (.lf 452) (.lf 487)) (.nd 374 (.lf 1717) (.nd 375 (.lf 488) (.lf 151)))) (.nd 378
  (.nd 377 (.lf 1747) (.lf 152)) (.nd 379 (.lf 469) (.nd 380 (.lf 1753) (.lf 470)))))) (.nd 391
  (.nd 386 (.nd 383 (.nd 382 (.lf 460) (.lf 1771)) (.nd 384 (.lf 454) (.nd 385 (.lf 46) (.lf
  1801)))) (.nd 388 (.nd 387 (.lf 47) (.lf 494)) (.nd 389 (.lf 1807) (.nd 390 (.lf 497) (.lf
  478))))) (.nd 396 (.nd 393 (.nd 392 (.lf 1825) (.lf 472)) (.nd 394 (.lf 1715) (.nd 395 (.lf
  1769) (.lf 1723)))) (.nd 398 (.nd 397 (.lf 1735) (.lf 38)) (.nd 399 (.lf 490) (.nd 400 (.lf
  1742) (.lf 523)))))))) (.nd 441 (.nd 421 (.nd 411 (.nd 406 (.nd 403 (.nd 402 (.lf 1861) (.lf
  524)) (.nd 404 (.lf 49) (.nd 405 (.lf 1805) (.lf 505)))) (.nd 408 (.nd 407 (.lf 1897) (.lf 506))
  (.nd 409 (.lf 1813) (.nd 410 (.lf 500) (.lf 166))))) (.nd 416 (.nd 413 (.nd 412 (.lf 1927) (.lf
  167)) (.nd 414 (.lf 530) (.nd 415 (.lf 1933) (.lf 533)))) (.nd 418 (.nd 417 (.lf 514) (.lf
  1951)) (.nd 419 (.lf 508) (.nd 420 (.lf 1859) (.lf 1913)))))) (.nd 431 (.nd 426 (.nd 423 (.nd
  422 (.lf 1867) (.lf 41)) (.nd 424 (.lf 1981) (.nd 425 (.lf 34) (.lf 541)))) (.nd 428 (.nd 427
  (.lf 1987) (.lf 542)) (.nd 429 (.lf 559) (.nd 430 (.lf 2005) (.lf 560))))) (.nd 436 (.nd 433
  (.nd 432 (.lf 1159) (.lf 83)) (.nd 434 (.lf 301) (.nd 435 (.lf 1166) (.lf 550)))) (.nd 438 (.nd
  437 (.lf 2041) (.lf 544)) (.nd 439 (.lf 64) (.nd 440 (.lf 1067) (.lf 566))))))) (.nd 461 (.nd
  451 (.nd 446 (.nd 443 (.nd 442 (.lf 2077) (.lf 569)) (.nd 444 (.lf 1075) (.nd 445 (.lf 296) (.lf
  2003)))) (.nd 448 (.nd 447 (.lf 2039) (.lf 2011)) (.nd 449 (.lf 1697) (.nd 450 (.lf 562) (.lf
  2030))))) (.nd 456 (.nd 453 (.nd 452 (.lf 1705) (.lf 458)) (.nd 454 (.lf 71) (.nd 455 (.lf 2075)
  (.lf 577)))) (.nd 458 (.nd 457 (.lf 2131) (.lf 578)) (.nd 459 (.lf 2083) (.nd 460 (.lf 572) (.lf
  1789)))))) (.nd 471 (.nd 466 (.nd 463 (.nd 462 (.lf 158) (.lf 463)) (.nd 464 (.lf 1796) (.nd 465
  (.lf 586) (.lf 2167)))) (.nd 468 (.nd 467 (.lf 580) (.lf 2111)) (.nd 469 (.lf 2147) (.nd 470
  (.lf 2119) (.lf 1879))))) (.nd 476 (.nd 473 (.nd 472 (.lf 526) (.lf 1886)) (.nd 474 (.lf 1993)
  (.nd 475 (.lf 548) (.lf 169)))) (.nd 478 (.nd 477 (.lf 1931) (.lf 595)) (.nd 479 (.lf 2221) (.nd
  480 (.lf 596) (.lf 1939))))))))
def i3VertFaceTree_c4 : LookupTree Nat :=
  .nd 521 (.nd 501 (.nd 491 (.nd 486 (.nd 483 (.nd 482 (.lf 536) (.lf 2059)) (.nd 484 (.lf 85)
  (.nd 485 (.lf 553) (.lf 2066)))) (.nd 488 (.nd 487 (.lf 604) (.lf 2257)) (.nd 489 (.lf 598) (.nd
  490 (.lf 2201) (.lf 2237))))) (.nd 496 (.nd 493 (.nd 492 (.lf 2209) (.lf 53)) (.nd 494 (.lf
  2287) (.nd 495 (.lf 55) (.lf 613)))) (.nd 498 (.nd 497 (.lf 2293) (.lf 614)) (.nd 499 (.lf 631)
  (.nd 500 (.lf 2311) (.lf 632)))))) (.nd 511 (.nd 506 (.nd 503 (.nd 502 (.lf 1501) (.lf 98)) (.nd
  504 (.lf 391) (.nd 505 (.lf 1508) (.lf 622)))) (.nd 508 (.nd 507 (.lf 2347) (.lf 616)) (.nd 509
  (.lf 109) (.nd 510 (.lf 1409) (.lf 638))))) (.nd 516 (.nd 513 (.nd 512 (.lf 2383) (.lf 641))
  (.nd 514 (.lf 1417) (.nd 515 (.lf 386) (.lf 2309)))) (.nd 518 (.nd 517 (.lf 2345) (.lf 2317))
  (.nd 519 (.lf 1843) (.nd 520 (.lf 481) (.lf 1850))))))) (.nd 541 (.nd 531 (.nd 526 (.nd 523 (.nd
  522 (.lf 2299) (.lf 620)) (.nd 524 (.lf 154) (.nd 525 (.lf 1751) (.lf 649)))) (.nd 528 (.nd 527
  (.lf 2437) (.lf 650)) (.nd 529 (.lf 1759) (.nd 530 (.lf 476) (.lf 2365))))) (.nd 536 (.nd 533
  (.nd 532 (.lf 100) (.lf 625)) (.nd 534 (.lf 2372) (.nd 535 (.lf 658) (.lf 2473)))) (.nd 538 (.nd
  537 (.lf 652) (.lf 2417)) (.nd 539 (.lf 2453) (.nd 540 (.lf 2425) (.lf 1895)))))) (.nd 551 (.nd
  546 (.nd 543 (.nd 542 (.lf 634) (.lf 2336)) (.nd 544 (.lf 1903) (.nd 545 (.lf 512) (.lf 116))))
  (.nd 548 (.nd 547 (.lf 2381) (.lf 667)) (.nd 549 (.lf 2527) (.nd 550 (.lf 668) (.lf 2389)))))
  (.nd 556 (.nd 553 (.nd 552 (.lf 644) (.lf 1969)) (.nd 554 (.lf 173) (.nd 555 (.lf 517) (.lf
  1976)))) (.nd 558 (.nd 557 (.lf 676) (.lf 2563)) (.nd 559 (.lf 670) (.nd 560 (.lf 2507) (.lf
  2543)))))))
def i3VertFaceTree_c5 : LookupTree Nat :=
  .nd 601 (.nd 581 (.nd 571 (.nd 566 (.nd 563 (.nd 562 (.lf 2515) (.lf 1249)) (.nd 564 (.lf 337)
  (.nd 565 (.lf 1256) (.lf 2137)))) (.nd 568 (.nd 567 (.lf 584) (.lf 130)) (.nd 569 (.lf 1193)
  (.nd 570 (.lf 685) (.lf 2617))))) (.nd 576 (.nd 573 (.nd 572 (.lf 686) (.lf 1201)) (.nd 574 (.lf
  332) (.nd 575 (.lf 2185) (.lf 161)))) (.nd 578 (.nd 577 (.lf 589) (.lf 2192)) (.nd 579 (.lf 694)
  (.nd 580 (.lf 2653) (.lf 688)))))) (.nd 591 (.nd 586 (.nd 583 (.nd 582 (.lf 2597) (.lf 2633))
  (.nd 584 (.lf 2605) (.nd 585 (.lf 1283) (.lf 607)))) (.nd 588 (.nd 587 (.lf 2282) (.lf 1291))
  (.nd 589 (.lf 350) (.nd 590 (.lf 175) (.lf 2219))))) (.nd 596 (.nd 593 (.nd 592 (.lf 703) (.lf
  2707)) (.nd 594 (.lf 704) (.nd 595 (.lf 2227) (.lf 602)))) (.nd 598 (.nd 597 (.lf 1339) (.lf
  146)) (.nd 599 (.lf 355) (.nd 600 (.lf 1346) (.lf 712))))))) (.nd 621 (.nd 611 (.nd 606 (.nd 603
  (.nd 602 (.lf 2743) (.lf 706)) (.nd 604 (.lf 2687) (.nd 605 (.lf 2723) (.lf 2695)))) (.nd 608
  (.nd 607 (.lf 1535) (.lf 661)) (.nd 609 (.lf 2498) (.nd 610 (.lf 1543) (.lf 422))))) (.nd 616
  (.nd 613 (.nd 612 (.lf 2435) (.lf 697)) (.nd 614 (.lf 2678) (.nd 615 (.lf 2443) (.lf 656))))
  (.nd 618 (.nd 617 (.lf 1591) (.lf 427)) (.nd 619 (.lf 1598) (.nd 620 (.lf 2623) (.lf 692))))))
  (.nd 631 (.nd 626 (.nd 623 (.nd 622 (.lf 2777) (.lf 2795)) (.nd 624 (.lf 2785) (.nd 625 (.lf
  1681) (.lf 445)))) (.nd 628 (.nd 627 (.lf 1688) (.lf 2533)) (.nd 629 (.lf 674) (.nd 630 (.lf
  1625) (.lf 715))))) (.nd 636 (.nd 633 (.nd 632 (.lf 2768) (.lf 1633)) (.nd 634 (.lf 440) (.nd
  635 (.lf 2581) (.lf 679)))) (.nd 639 (.nd 637 (.lf 2588) (.nd 638 (.lf 2713) (.lf 710))) (.nd
  640 (.lf 2831) (.nd 641 (.lf 2849) (.lf 2839)))))))
def i3VertFaceTree : LookupTree Nat :=
  .nd 321 (.nd 160 i3VertFaceTree_c0 (.nd 240 i3VertFaceTree_c1 i3VertFaceTree_c2)) (.nd 481
  i3VertFaceTree_c3 (.nd 561 i3VertFaceTree_c4 i3VertFaceTree_c5))

def i3FaceOrbTree_c0 : LookupTree Nat :=
  .nd 80 (.nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 0) (.lf 9)) (.nd 3 (.lf 60) (.nd 4 (.lf
  147) (.lf 324)))) (.nd 7 (.nd 6 (.lf 225) (.lf 48)) (.nd 8 (.lf 309) (.nd 9 (.lf 123) (.lf
  81))))) (.nd 15 (.nd 12 (.nd 11 (.lf 192) (.lf 135)) (.nd 13 (.lf 354) (.nd 14 (.lf 288) (.lf
  447)))) (.nd 17 (.nd 16 (.lf 432) (.lf 552)) (.nd 18 (.lf 438) (.nd 19 (.lf 651) (.lf 684))))))
  (.nd 30 (.nd 25 (.nd 22 (.nd 21 (.lf 12) (.lf 27)) (.nd 23 (.lf 150) (.nd 24 (.lf 372) (.lf
  267)))) (.nd 27 (.nd 26 (.lf 39) (.lf 126)) (.nd 28 (.lf 66) (.nd 29 (.lf 189) (.lf 261)))))
  (.nd 35 (.nd 32 (.nd 31 (.lf 168) (.lf 105)) (.nd 33 (.lf 501) (.nd 34 (.lf 282) (.lf 387))))
  (.nd 37 (.nd 36 (.lf 351) (.lf 540)) (.nd 38 (.lf 234) (.nd 39 (.lf 396) (.lf 612))))))) (.nd 60
  (.nd 50 (.nd 45 (.nd 42 (.nd 41 (.lf 156) (.lf 18)) (.nd 43 (.lf 513) (.nd 44 (.lf 33) (.lf
  75)))) (.nd 47 (.nd 46 (.lf 231) (.lf 522)) (.nd 48 (.lf 57) (.nd 49 (.lf 84) (.lf 174))))) (.nd
  55 (.nd 52 (.nd 51 (.lf 360) (.lf 198)) (.nd 53 (.lf 276) (.nd 54 (.lf 99) (.lf 141)))) (.nd 57
  (.nd 56 (.lf 621) (.lf 450)) (.nd 58 (.lf 405) (.nd 59 (.lf 216) (.lf 300)))))) (.nd 70 (.nd 65
  (.nd 62 (.nd 61 (.lf 720) (.lf 1440)) (.nd 63 (.lf 729) (.nd 64 (.lf 945) (.lf 1056)))) (.nd 67
  (.nd 66 (.lf 1449) (.lf 1038)) (.nd 68 (.lf 1758) (.nd 69 (.lf 1143) (.lf 1389))))) (.nd 75 (.nd
  72 (.nd 71 (.lf 1302) (.lf 1863)) (.nd 73 (.lf 813) (.nd 74 (.lf 780) (.lf 1533)))) (.nd 77 (.nd
  76 (.lf 876) (.lf 933)) (.nd 78 (.lf 1500) (.nd 79 (.lf 834) (.lf 1554)))))))) (.nd 120 (.nd 100
  (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf 867) (.lf 951)) (.nd 83 (.lf 1062) (.nd 84 (.lf 1587) (.lf
  1248)))) (.nd 87 (.nd 86 (.lf 1749) (.lf 1359)) (.nd 88 (.lf 1029) (.nd 89 (.lf 1128) (.lf
  1848))))) (.nd 95 (.nd 92 (.nd 91 (.lf 1044) (.lf 1647)) (.nd 93 (.lf 1149) (.nd 94 (.lf 927)
  (.lf 870)))) (.nd 97 (.nd 96 (.lf 1590) (.lf 732)) (.nd 98 (.lf 1452) (.nd 99 (.lf 747) (.lf
  759)))))) (.nd 110 (.nd 105 (.nd 102 (.nd 101 (.lf 786) (.lf 1467)) (.nd 103 (.lf 1299) (.nd 104
  (.lf 1380) (.lf 1854)))) (.nd 107 (.nd 106 (.lf 1134) (.lf 1035)) (.nd 108 (.lf 1755) (.nd 109
  (.lf 738) (.lf 1458))))) (.nd 115 (.nd 112 (.nd 111 (.lf 753) (.lf 993)) (.nd 113 (.lf 1092)
  (.nd 114 (.lf 1473) (.lf 846)))) (.nd 117 (.nd 116 (.lf 1497) (.lf 909)) (.nd 118 (.lf 777) (.nd
  119 (.lf 804) (.lf 1524))))))) (.nd 140 (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf 900) (.lf
  1620)) (.nd 123 (.lf 843) (.nd 124 (.lf 1071) (.lf 954)))) (.nd 127 (.nd 126 (.lf 1563) (.lf
  1392)) (.nd 128 (.lf 1905) (.nd 129 (.lf 1437) (.lf 1185))))) (.nd 135 (.nd 132 (.nd 131 (.lf
  1326) (.lf 2046)) (.nd 133 (.lf 801) (.nd 134 (.lf 768) (.lf 1521)))) (.nd 137 (.nd 136 (.lf
  888) (.lf 825)) (.nd 138 (.lf 1488) (.nd 139 (.lf 1266) (.lf 1953)))))) (.nd 150 (.nd 145 (.nd
  142 (.nd 141 (.lf 1293) (.lf 1233)) (.nd 143 (.lf 1206) (.nd 144 (.lf 1926) (.lf 1242)))) (.nd
  147 (.nd 146 (.lf 1737) (.lf 1353)) (.nd 148 (.lf 1017) (.nd 149 (.lf 1116) (.lf 1836))))) (.nd
  155 (.nd 152 (.nd 151 (.lf 912) (.lf 1632)) (.nd 153 (.lf 855) (.nd 154 (.lf 1101) (.lf 996))))
  (.nd 157 (.nd 156 (.lf 1575) (.lf 1080)) (.nd 158 (.lf 1800) (.nd 159 (.lf 969) (.lf
  1317))))))))
def i3FaceOrbTree_c1 : LookupTree Nat :=
  .nd 240 (.nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf 1158) (.lf 1689)) (.nd 163
  (.lf 963) (.nd 164 (.lf 1074) (.lf 1683)))) (.nd 167 (.nd 166 (.lf 1152) (.lf 1311)) (.nd 168
  (.lf 1794) (.nd 169 (.lf 1272) (.lf 1992))))) (.nd 175 (.nd 172 (.nd 171 (.lf 1371) (.lf 1341))
  (.nd 173 (.lf 1194) (.nd 174 (.lf 1914) (.lf 1113)))) (.nd 177 (.nd 176 (.lf 1008) (.lf 1833))
  (.nd 178 (.lf 1344) (.nd 179 (.lf 1239) (.lf 1728)))))) (.nd 190 (.nd 185 (.nd 182 (.nd 181 (.lf
  1398) (.lf 1923)) (.nd 183 (.lf 1413) (.nd 184 (.lf 1203) (.lf 1224)))) (.nd 187 (.nd 186 (.lf
  1944) (.lf 1167)) (.nd 188 (.lf 1176) (.nd 189 (.lf 1692) (.lf 972))))) (.nd 195 (.nd 192 (.nd
  191 (.lf 987) (.lf 1707)) (.nd 193 (.lf 1212) (.nd 194 (.lf 1932) (.lf 1281)))) (.nd 197 (.nd
  196 (.lf 1287) (.lf 1374)) (.nd 198 (.lf 2001) (.nd 199 (.lf 1170) (.lf 1701))))))) (.nd 220
  (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf 1323) (.lf 981)) (.nd 203 (.lf 1086) (.nd 204 (.lf
  1806) (.lf 1404)))) (.nd 207 (.nd 206 (.lf 1941) (.lf 1425)) (.nd 208 (.lf 1221) (.nd 209 (.lf
  1254) (.lf 1974))))) (.nd 215 (.nd 212 (.nd 211 (.lf 1431) (.lf 1416)) (.nd 213 (.lf 1980) (.nd
  214 (.lf 1260) (.lf 1365)))) (.nd 217 (.nd 216 (.lf 2085) (.lf 918)) (.nd 218 (.lf 1638) (.nd
  219 (.lf 861) (.lf 1107)))))) (.nd 230 (.nd 225 (.nd 222 (.nd 221 (.lf 1002) (.lf 1581)) (.nd
  223 (.lf 1332) (.nd 224 (.lf 1845) (.lf 1191)))) (.nd 227 (.nd 226 (.lf 1125) (.lf 1020)) (.nd
  228 (.lf 1740) (.nd 229 (.lf 762) (.lf 1482))))) (.nd 235 (.nd 232 (.nd 231 (.lf 795) (.lf 819))
  (.nd 233 (.lf 882) (.nd 234 (.lf 1515) (.lf 936)))) (.nd 237 (.nd 236 (.lf 1551) (.lf 1053))
  (.nd 238 (.lf 831) (.nd 239 (.lf 894) (.lf 1614)))))))) (.nd 280 (.nd 260 (.nd 250 (.nd 245 (.nd
  242 (.nd 241 (.lf 2160) (.lf 2169)) (.nd 243 (.lf 2880) (.nd 244 (.lf 3600) (.lf 3609)))) (.nd
  247 (.nd 246 (.lf 2889) (.lf 4320)) (.nd 248 (.lf 5040) (.nd 249 (.lf 5760) (.lf 4413))))) (.nd
  255 (.nd 252 (.nd 251 (.lf 5133) (.lf 6480)) (.nd 253 (.lf 2253) (.nd 254 (.lf 2973) (.lf
  2220)))) (.nd 257 (.nd 256 (.lf 3693) (.lf 3660)) (.nd 258 (.lf 2940) (.nd 259 (.lf 2478) (.lf
  2583)))))) (.nd 270 (.nd 265 (.nd 262 (.nd 261 (.lf 3198) (.lf 3918)) (.nd 263 (.lf 4023) (.nd
  264 (.lf 3303) (.lf 4638)))) (.nd 267 (.nd 266 (.lf 5358) (.lf 5985)) (.nd 268 (.lf 4545) (.nd
  269 (.lf 5265) (.lf 6705))))) (.nd 275 (.nd 272 (.nd 271 (.lf 2385) (.lf 3105)) (.nd 273 (.lf
  2496) (.nd 274 (.lf 3825) (.lf 3936)))) (.nd 277 (.nd 276 (.lf 3216) (.lf 2316)) (.nd 278 (.lf
  2373) (.nd 279 (.lf 3036) (.lf 3756))))))) (.nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf
  3813) (.lf 3093)) (.nd 283 (.lf 4476) (.nd 284 (.lf 5196) (.lf 5916)))) (.nd 287 (.nd 286 (.lf
  4989) (.lf 5709)) (.nd 288 (.lf 6636) (.nd 289 (.lf 2829) (.lf 3549))))) (.nd 295 (.nd 292 (.nd
  291 (.lf 2742) (.lf 4269)) (.nd 293 (.lf 4182) (.nd 294 (.lf 3462) (.lf 2274)))) (.nd 297 (.nd
  296 (.lf 2307) (.lf 2994)) (.nd 298 (.lf 3714) (.nd 299 (.lf 3747) (.lf 3027)))))) (.nd 310 (.nd
  305 (.nd 302 (.nd 301 (.lf 4434) (.lf 5154)) (.nd 303 (.lf 5769) (.nd 304 (.lf 4329) (.lf
  5049)))) (.nd 307 (.nd 306 (.lf 6489) (.lf 2688)) (.nd 308 (.lf 2799) (.nd 309 (.lf 3408) (.lf
  4128))))) (.nd 315 (.nd 312 (.nd 311 (.lf 4239) (.lf 3519)) (.nd 313 (.lf 4848) (.nd 314 (.lf
  5568) (.lf 5991)))) (.nd 317 (.nd 316 (.lf 4551) (.lf 5271)) (.nd 318 (.lf 6711) (.nd 319 (.lf
  2391) (.lf 3111))))))))
def i3FaceOrbTree_c2 : LookupTree Nat :=
  .nd 400 (.nd 360 (.nd 340 (.nd 330 (.nd 325 (.nd 322 (.nd 321 (.lf 2502) (.lf 3831)) (.nd 323
  (.lf 3942) (.nd 324 (.lf 3222) (.lf 4656)))) (.nd 327 (.nd 326 (.lf 5376) (.lf 6069)) (.nd 328
  (.lf 4629) (.nd 329 (.lf 5349) (.lf 6789))))) (.nd 335 (.nd 332 (.nd 331 (.lf 2469) (.lf 3189))
  (.nd 333 (.lf 2568) (.nd 334 (.lf 3909) (.lf 4008)))) (.nd 337 (.nd 336 (.lf 3288) (.lf 2484))
  (.nd 338 (.lf 2589) (.nd 339 (.lf 3204) (.lf 3924)))))) (.nd 350 (.nd 345 (.nd 342 (.nd 341 (.lf
  4029) (.lf 3309)) (.nd 343 (.lf 4644) (.nd 344 (.lf 5364) (.lf 6084)))) (.nd 347 (.nd 346 (.lf
  4899) (.lf 5619)) (.nd 348 (.lf 6804) (.nd 349 (.lf 2739) (.lf 3459))))) (.nd 355 (.nd 352 (.nd
  351 (.lf 2820) (.lf 4179)) (.nd 353 (.lf 4260) (.nd 354 (.lf 3540) (.lf 2172)))) (.nd 357 (.nd
  356 (.lf 2187) (.lf 2892)) (.nd 358 (.lf 3612) (.nd 359 (.lf 3627) (.lf 2907))))))) (.nd 380
  (.nd 370 (.nd 365 (.nd 362 (.nd 361 (.lf 4332) (.lf 5052)) (.nd 363 (.lf 5772) (.nd 364 (.lf
  4527) (.lf 5247)))) (.nd 367 (.nd 366 (.lf 6492) (.lf 2367)) (.nd 368 (.lf 3087) (.nd 369 (.lf
  2310) (.lf 3807))))) (.nd 375 (.nd 372 (.nd 371 (.lf 3750) (.lf 3030)) (.nd 373 (.lf 2574) (.nd
  374 (.lf 2475) (.lf 3294)))) (.nd 377 (.nd 376 (.lf 4014) (.lf 3915)) (.nd 378 (.lf 3195) (.nd
  379 (.lf 4734) (.lf 5454)))))) (.nd 390 (.nd 385 (.nd 382 (.nd 381 (.lf 5799) (.lf 4359)) (.nd
  383 (.lf 5079) (.nd 384 (.lf 6519) (.lf 2199)))) (.nd 387 (.nd 386 (.lf 2919) (.lf 2226)) (.nd
  388 (.lf 3639) (.nd 389 (.lf 3666) (.lf 2946))))) (.nd 395 (.nd 392 (.nd 391 (.lf 4380) (.lf
  5100)) (.nd 393 (.lf 5820) (.nd 394 (.lf 4749) (.lf 5469)))) (.nd 397 (.nd 396 (.lf 6540) (.lf
  2178)) (.nd 398 (.lf 2193) (.nd 399 (.lf 2898) (.lf 3618)))))))) (.nd 440 (.nd 420 (.nd 410 (.nd
  405 (.nd 402 (.nd 401 (.lf 3633) (.lf 2913)) (.nd 403 (.lf 4338) (.nd 404 (.lf 5058) (.lf
  5778)))) (.nd 407 (.nd 406 (.lf 4533) (.lf 5253)) (.nd 408 (.lf 6498) (.nd 409 (.lf 4470) (.lf
  5190))))) (.nd 415 (.nd 412 (.nd 411 (.lf 5910) (.lf 4593)) (.nd 413 (.lf 5313) (.nd 414 (.lf
  6630) (.lf 2433)))) (.nd 417 (.nd 416 (.lf 3153) (.lf 2532)) (.nd 418 (.lf 3873) (.nd 419 (.lf
  3972) (.lf 3252)))))) (.nd 430 (.nd 425 (.nd 422 (.nd 421 (.lf 4980) (.lf 5700)) (.nd 423 (.lf
  5907) (.nd 424 (.lf 4467) (.lf 5187)))) (.nd 427 (.nd 426 (.lf 6627) (.lf 2286)) (.nd 428 (.lf
  2349) (.nd 429 (.lf 3006) (.lf 3726))))) (.nd 435 (.nd 432 (.nd 431 (.lf 3789) (.lf 3069)) (.nd
  433 (.lf 4446) (.nd 434 (.lf 5166) (.lf 5886)))) (.nd 437 (.nd 436 (.lf 4635) (.lf 5355)) (.nd
  438 (.lf 6606) (.nd 439 (.lf 4662) (.lf 5382))))))) (.nd 460 (.nd 450 (.nd 445 (.nd 442 (.nd 441
  (.lf 5817) (.lf 4377)) (.nd 443 (.lf 5097) (.nd 444 (.lf 6537) (.lf 2217)))) (.nd 447 (.nd 446
  (.lf 2937) (.lf 2244)) (.nd 448 (.lf 3657) (.nd 449 (.lf 3684) (.lf 2964))))) (.nd 455 (.nd 452
  (.nd 451 (.lf 2340) (.lf 2283)) (.nd 453 (.lf 3060) (.nd 454 (.lf 3780) (.lf 3723)))) (.nd 457
  (.nd 456 (.lf 3003) (.lf 4500)) (.nd 458 (.lf 5220) (.nd 459 (.lf 5841) (.lf 4401)))))) (.nd 470
  (.nd 465 (.nd 462 (.nd 461 (.lf 5121) (.lf 6561)) (.nd 463 (.lf 2241) (.nd 464 (.lf 2961) (.lf
  2208)))) (.nd 467 (.nd 466 (.lf 3681) (.lf 3648)) (.nd 468 (.lf 2928) (.nd 469 (.lf 2832) (.lf
  2877))))) (.nd 475 (.nd 472 (.nd 471 (.lf 3552) (.lf 4272)) (.nd 473 (.lf 4317) (.nd 474 (.lf
  3597) (.lf 4992)))) (.nd 477 (.nd 476 (.lf 5712) (.lf 6111)) (.nd 478 (.lf 4671) (.nd 479 (.lf
  5391) (.lf 6831))))))))
def i3FaceOrbTree_c3 : LookupTree Nat :=
  .nd 560 (.nd 520 (.nd 500 (.nd 490 (.nd 485 (.nd 482 (.nd 481 (.lf 2511) (.lf 3231)) (.nd 483
  (.lf 2394) (.nd 484 (.lf 3951) (.lf 3834)))) (.nd 487 (.nd 486 (.lf 3114) (.lf 2328)) (.nd 488
  (.lf 2265) (.nd 489 (.lf 3048) (.lf 3768))))) (.nd 495 (.nd 492 (.nd 491 (.lf 3705) (.lf 2985))
  (.nd 493 (.lf 4488) (.nd 494 (.lf 5208) (.lf 5928)))) (.nd 497 (.nd 496 (.lf 4785) (.lf 5505))
  (.nd 498 (.lf 6648) (.nd 499 (.lf 2625) (.lf 3345)))))) (.nd 510 (.nd 505 (.nd 502 (.nd 501 (.lf
  2766) (.lf 4065)) (.nd 503 (.lf 4206) (.nd 504 (.lf 3486) (.lf 4368)))) (.nd 507 (.nd 506 (.lf
  5088) (.lf 5808)) (.nd 508 (.lf 4743) (.nd 509 (.lf 5463) (.lf 6528))))) (.nd 515 (.nd 512 (.nd
  511 (.lf 2706) (.lf 2733)) (.nd 513 (.lf 3426) (.nd 514 (.lf 4146) (.lf 4173)))) (.nd 517 (.nd
  516 (.lf 3453) (.lf 4866)) (.nd 518 (.lf 5586) (.nd 519 (.lf 5865) (.lf 4425))))))) (.nd 540
  (.nd 530 (.nd 525 (.nd 522 (.nd 521 (.lf 5145) (.lf 6585)) (.nd 523 (.lf 4902) (.nd 524 (.lf
  5622) (.lf 6273)))) (.nd 527 (.nd 526 (.lf 4833) (.lf 5553)) (.nd 528 (.lf 6993) (.nd 529 (.lf
  2673) (.lf 3393))))) (.nd 535 (.nd 532 (.nd 531 (.lf 2646) (.lf 4113)) (.nd 533 (.lf 4086) (.nd
  534 (.lf 3366) (.lf 4728)))) (.nd 537 (.nd 536 (.lf 5448) (.lf 5883)) (.nd 538 (.lf 4443) (.nd
  539 (.lf 5163) (.lf 6603)))))) (.nd 550 (.nd 545 (.nd 542 (.nd 541 (.lf 2682) (.lf 2793)) (.nd
  543 (.lf 3402) (.nd 544 (.lf 4122) (.lf 4233)))) (.nd 547 (.nd 546 (.lf 3513) (.lf 4842)) (.nd
  548 (.lf 5562) (.nd 549 (.lf 6282) (.lf 4959))))) (.nd 555 (.nd 552 (.nd 551 (.lf 5679) (.lf
  7002)) (.nd 553 (.lf 4554) (.nd 554 (.lf 5274) (.lf 5994)))) (.nd 557 (.nd 556 (.lf 4617) (.lf
  5337)) (.nd 558 (.lf 6714) (.nd 559 (.lf 2457) (.lf 3177)))))))) (.nd 600 (.nd 580 (.nd 570 (.nd
  565 (.nd 562 (.nd 561 (.lf 2556) (.lf 3897)) (.nd 563 (.lf 3996) (.nd 564 (.lf 3276) (.lf
  2352)))) (.nd 567 (.nd 566 (.lf 2295) (.lf 3072)) (.nd 568 (.lf 3792) (.nd 569 (.lf 3735) (.lf
  3015))))) (.nd 575 (.nd 572 (.nd 571 (.lf 4512) (.lf 5232)) (.nd 573 (.lf 5952) (.nd 574 (.lf
  4563) (.lf 5283)))) (.nd 577 (.nd 576 (.lf 6672) (.lf 2403)) (.nd 578 (.lf 3123) (.nd 579 (.lf
  2514) (.lf 3843)))))) (.nd 590 (.nd 585 (.nd 582 (.nd 581 (.lf 3954) (.lf 3234)) (.nd 583 (.lf
  2520) (.nd 584 (.lf 2409) (.lf 3240)))) (.nd 587 (.nd 586 (.lf 3960) (.lf 3849)) (.nd 588 (.lf
  3129) (.nd 589 (.lf 4680) (.lf 5400))))) (.nd 595 (.nd 592 (.nd 591 (.lf 6120) (.lf 4701)) (.nd
  593 (.lf 5421) (.nd 594 (.lf 6840) (.lf 2541)))) (.nd 597 (.nd 596 (.lf 3261) (.lf 2436)) (.nd
  598 (.lf 3981) (.nd 599 (.lf 3876) (.lf 3156))))))) (.nd 620 (.nd 610 (.nd 605 (.nd 602 (.nd 601
  (.lf 2592) (.lf 2751)) (.nd 603 (.lf 3312) (.nd 604 (.lf 4032) (.lf 4191)))) (.nd 607 (.nd 606
  (.lf 3471) (.lf 4752)) (.nd 608 (.lf 5472) (.nd 609 (.lf 6192) (.lf 4917))))) (.nd 615 (.nd 612
  (.nd 611 (.lf 5637) (.lf 6912)) (.nd 613 (.lf 2757) (.nd 614 (.lf 3477) (.lf 2598)))) (.nd 617
  (.nd 616 (.lf 4197) (.lf 4038)) (.nd 618 (.lf 3318) (.nd 619 (.lf 4674) (.lf 5394)))))) (.nd 630
  (.nd 625 (.nd 622 (.nd 621 (.lf 6114) (.lf 4713)) (.nd 623 (.lf 5433) (.nd 624 (.lf 6834) (.lf
  2553)))) (.nd 627 (.nd 626 (.lf 3273) (.lf 2448)) (.nd 628 (.lf 3993) (.nd 629 (.lf 3888) (.lf
  3168))))) (.nd 635 (.nd 632 (.nd 631 (.lf 2712) (.lf 2811)) (.nd 633 (.lf 3432) (.nd 634 (.lf
  4152) (.lf 4251)))) (.nd 637 (.nd 636 (.lf 3531) (.lf 4872)) (.nd 638 (.lf 5592) (.nd 639 (.lf
  6312) (.lf 4911))))))))
def i3FaceOrbTree_c4 : LookupTree Nat :=
  .nd 720 (.nd 680 (.nd 660 (.nd 650 (.nd 645 (.nd 642 (.nd 641 (.lf 5631) (.lf 7032)) (.nd 643
  (.lf 2784) (.nd 644 (.lf 2679) (.lf 3504)))) (.nd 647 (.nd 646 (.lf 4224) (.lf 4119)) (.nd 648
  (.lf 3399) (.nd 649 (.lf 4944) (.lf 5664))))) (.nd 655 (.nd 652 (.nd 651 (.lf 6381) (.lf 4941))
  (.nd 653 (.lf 5661) (.nd 654 (.lf 7101) (.lf 2781)))) (.nd 657 (.nd 656 (.lf 3501) (.lf 2634))
  (.nd 658 (.lf 4221) (.nd 659 (.lf 4074) (.lf 3354)))))) (.nd 670 (.nd 665 (.nd 662 (.nd 661 (.lf
  2838) (.lf 2853)) (.nd 663 (.lf 3558) (.nd 664 (.lf 4278) (.lf 4293)))) (.nd 667 (.nd 666 (.lf
  3573) (.lf 4998)) (.nd 668 (.lf 5718) (.nd 669 (.lf 6207) (.lf 4767))))) (.nd 675 (.nd 672 (.nd
  671 (.lf 5487) (.lf 6927)) (.nd 673 (.lf 2607) (.nd 674 (.lf 3327) (.lf 2616)))) (.nd 677 (.nd
  676 (.lf 4047) (.lf 4056)) (.nd 678 (.lf 3336) (.nd 679 (.lf 4386) (.lf 5106))))))) (.nd 700
  (.nd 690 (.nd 685 (.nd 682 (.nd 681 (.lf 5826) (.lf 4803)) (.nd 683 (.lf 5523) (.nd 684 (.lf
  6546) (.lf 2643)))) (.nd 687 (.nd 686 (.lf 3363) (.lf 2664)) (.nd 688 (.lf 4083) (.nd 689 (.lf
  4104) (.lf 3384))))) (.nd 695 (.nd 692 (.nd 691 (.lf 2412) (.lf 2427)) (.nd 693 (.lf 3132) (.nd
  694 (.lf 3852) (.lf 3867)))) (.nd 697 (.nd 696 (.lf 3147) (.lf 4572)) (.nd 698 (.lf 5292) (.nd
  699 (.lf 5787) (.lf 4347)))))) (.nd 710 (.nd 705 (.nd 702 (.nd 701 (.lf 5067) (.lf 6507)) (.nd
  703 (.lf 4776) (.nd 704 (.lf 5496) (.lf 5895)))) (.nd 707 (.nd 706 (.lf 4455) (.lf 5175)) (.nd
  708 (.lf 6615) (.nd 709 (.lf 2652) (.lf 2721))))) (.nd 715 (.nd 712 (.nd 711 (.lf 3372) (.lf
  4092)) (.nd 713 (.lf 4161) (.nd 714 (.lf 3441) (.lf 4812)))) (.nd 717 (.nd 716 (.lf 5532) (.lf
  6027)) (.nd 718 (.lf 4587) (.nd 719 (.lf 5307) (.lf 6747)))))))) (.nd 760 (.nd 740 (.nd 730 (.nd
  725 (.nd 722 (.nd 721 (.lf 4596) (.lf 5316)) (.nd 723 (.lf 6036) (.nd 724 (.lf 4887) (.lf
  5607)))) (.nd 727 (.nd 726 (.lf 6756) (.lf 2727)) (.nd 728 (.lf 3447) (.nd 729 (.lf 2814) (.lf
  4167))))) (.nd 735 (.nd 732 (.nd 731 (.lf 4254) (.lf 3534)) (.nd 733 (.lf 4608) (.nd 734 (.lf
  5328) (.lf 6048)))) (.nd 737 (.nd 736 (.lf 5013) (.lf 5733)) (.nd 738 (.lf 6768) (.nd 739 (.lf
  2610) (.lf 2763)))))) (.nd 750 (.nd 745 (.nd 742 (.nd 741 (.lf 3330) (.lf 4050)) (.nd 743 (.lf
  4203) (.nd 744 (.lf 3483) (.lf 4770)))) (.nd 747 (.nd 746 (.lf 5490) (.lf 6210)) (.nd 748 (.lf
  4839) (.nd 749 (.lf 5559) (.lf 6930))))) (.nd 755 (.nd 752 (.nd 751 (.lf 4824) (.lf 5544)) (.nd
  753 (.lf 6021) (.nd 754 (.lf 4581) (.lf 5301)))) (.nd 757 (.nd 756 (.lf 6741) (.lf 2421)) (.nd
  758 (.lf 3141) (.nd 759 (.lf 2526) (.lf 3861))))))) (.nd 780 (.nd 770 (.nd 765 (.nd 762 (.nd 761
  (.lf 3966) (.lf 3246)) (.nd 763 (.lf 2844) (.nd 764 (.lf 2865) (.lf 3564)))) (.nd 767 (.nd 766
  (.lf 4284) (.lf 4305)) (.nd 768 (.lf 3585) (.nd 769 (.lf 5004) (.lf 5724))))) (.nd 775 (.nd 772
  (.nd 771 (.lf 6444) (.lf 5031)) (.nd 773 (.lf 5751) (.nd 774 (.lf 7164) (.lf 2871)))) (.nd 777
  (.nd 776 (.lf 3591) (.lf 2856)) (.nd 778 (.lf 4311) (.nd 779 (.lf 4296) (.lf 3576)))))) (.nd 790
  (.nd 785 (.nd 782 (.nd 781 (.lf 4926) (.lf 5646)) (.nd 783 (.lf 6261) (.nd 784 (.lf 4821) (.lf
  5541)))) (.nd 787 (.nd 786 (.lf 6981) (.lf 2661)) (.nd 788 (.lf 3381) (.nd 789 (.lf 2694) (.lf
  4101))))) (.nd 795 (.nd 792 (.nd 791 (.lf 4134) (.lf 3414)) (.nd 793 (.lf 2700) (.nd 794 (.lf
  2805) (.lf 3420)))) (.nd 797 (.nd 796 (.lf 4140) (.lf 4245)) (.nd 798 (.lf 3525) (.nd 799 (.lf
  4860) (.lf 5580))))))))
def i3FaceOrbTree_c5 : LookupTree Nat :=
  .nd 880 (.nd 840 (.nd 820 (.nd 810 (.nd 805 (.nd 802 (.nd 801 (.lf 6300) (.lf 5037)) (.nd 803
  (.lf 5757) (.nd 804 (.lf 7020) (.lf 4758)))) (.nd 807 (.nd 806 (.lf 5478) (.lf 6198)) (.nd 808
  (.lf 5025) (.nd 809 (.lf 5745) (.lf 6918))))) (.nd 815 (.nd 812 (.nd 811 (.lf 2358) (.lf 2301))
  (.nd 813 (.lf 3078) (.nd 814 (.lf 3798) (.lf 3741)))) (.nd 817 (.nd 816 (.lf 3021) (.lf 4518))
  (.nd 818 (.lf 5238) (.nd 819 (.lf 5958) (.lf 4569)))))) (.nd 830 (.nd 825 (.nd 822 (.nd 821 (.lf
  5289) (.lf 6678)) (.nd 823 (.lf 4854) (.nd 824 (.lf 5574) (.lf 6147)))) (.nd 827 (.nd 826 (.lf
  4707) (.lf 5427)) (.nd 828 (.lf 6867) (.nd 829 (.lf 2547) (.lf 3267))))) (.nd 835 (.nd 832 (.nd
  831 (.lf 2442) (.lf 3987)) (.nd 833 (.lf 3882) (.nd 834 (.lf 3162) (.lf 5016)))) (.nd 837 (.nd
  836 (.lf 5736) (.lf 6411)) (.nd 838 (.lf 4971) (.nd 839 (.lf 5691) (.lf 7131))))))) (.nd 860
  (.nd 850 (.nd 845 (.nd 842 (.nd 841 (.lf 2772) (.lf 2631)) (.nd 843 (.lf 3492) (.nd 844 (.lf
  4212) (.lf 4071)))) (.nd 847 (.nd 846 (.lf 3351) (.lf 4932)) (.nd 848 (.lf 5652) (.nd 849 (.lf
  6372) (.lf 4965))))) (.nd 855 (.nd 852 (.nd 851 (.lf 5685) (.lf 7092)) (.nd 853 (.lf 4794) (.nd
  854 (.lf 5514) (.lf 6165)))) (.nd 857 (.nd 856 (.lf 4725) (.lf 5445)) (.nd 858 (.lf 6885) (.nd
  859 (.lf 2565) (.lf 3285)))))) (.nd 870 (.nd 865 (.nd 862 (.nd 861 (.lf 2460) (.lf 4005)) (.nd
  863 (.lf 3900) (.nd 864 (.lf 3180) (.lf 4692)))) (.nd 867 (.nd 866 (.lf 5412) (.lf 6132)) (.nd
  868 (.lf 4881) (.nd 869 (.lf 5601) (.lf 6852))))) (.nd 875 (.nd 872 (.nd 871 (.lf 2202) (.lf
  2235)) (.nd 873 (.lf 2922) (.nd 874 (.lf 3642) (.lf 3675)))) (.nd 877 (.nd 876 (.lf 2955) (.lf
  4362)) (.nd 878 (.lf 5082) (.nd 879 (.lf 5793) (.lf 4353)))))))) (.nd 920 (.nd 900 (.nd 890 (.nd
  885 (.nd 882 (.nd 881 (.lf 5073) (.lf 6513)) (.nd 883 (.lf 4974) (.nd 884 (.lf 5694) (.lf
  5859)))) (.nd 887 (.nd 886 (.lf 4419) (.lf 5139)) (.nd 888 (.lf 6579) (.nd 889 (.lf 2259) (.lf
  2979))))) (.nd 895 (.nd 892 (.nd 891 (.lf 2322) (.lf 3699)) (.nd 893 (.lf 3762) (.nd 894 (.lf
  3042) (.lf 4686)))) (.nd 897 (.nd 896 (.lf 5406) (.lf 5949)) (.nd 898 (.lf 4509) (.nd 899 (.lf
  5229) (.lf 6669)))))) (.nd 910 (.nd 905 (.nd 902 (.nd 901 (.lf 2376) (.lf 2493)) (.nd 903 (.lf
  3096) (.nd 904 (.lf 3816) (.lf 3933)))) (.nd 907 (.nd 906 (.lf 3213) (.lf 4536)) (.nd 908 (.lf
  5256) (.nd 909 (.lf 5976) (.lf 4923))))) (.nd 915 (.nd 912 (.nd 911 (.lf 5643) (.lf 6696)) (.nd
  913 (.lf 4404) (.nd 914 (.lf 5124) (.lf 5844)))) (.nd 917 (.nd 916 (.lf 4431) (.lf 5151)) (.nd
  918 (.lf 6564) (.nd 919 (.lf 2271) (.lf 2991))))))) (.nd 940 (.nd 930 (.nd 925 (.nd 922 (.nd 921
  (.lf 2334) (.lf 3711)) (.nd 923 (.lf 3774) (.nd 924 (.lf 3054) (.lf 4602)))) (.nd 927 (.nd 926
  (.lf 5322) (.lf 6042)) (.nd 928 (.lf 4893) (.nd 929 (.lf 5613) (.lf 6762))))) (.nd 935 (.nd 932
  (.nd 931 (.lf 4482) (.lf 5202)) (.nd 933 (.lf 5901) (.nd 934 (.lf 4461) (.lf 5181)))) (.nd 937
  (.nd 936 (.lf 6621) (.lf 4806)) (.nd 938 (.lf 5526) (.nd 939 (.lf 5835) (.lf 4395)))))) (.nd 950
  (.nd 945 (.nd 942 (.nd 941 (.lf 5115) (.lf 6555)) (.nd 943 (.lf 4716) (.nd 944 (.lf 5436) (.lf
  6156)))) (.nd 947 (.nd 946 (.lf 4791) (.lf 5511)) (.nd 948 (.lf 6876) (.nd 949 (.lf 4494) (.lf
  5214))))) (.nd 955 (.nd 952 (.nd 951 (.lf 5934) (.lf 4953)) (.nd 953 (.lf 5673) (.nd 954 (.lf
  6654) (.lf 4620)))) (.nd 957 (.nd 956 (.lf 5340) (.lf 6060)) (.nd 958 (.lf 4653) (.nd 959 (.lf
  5373) (.lf 6780))))))))
def i3FaceOrbTree_c6 : LookupTree Nat :=
  .nd 1040 (.nd 1000 (.nd 980 (.nd 970 (.nd 965 (.nd 962 (.nd 961 (.lf 7200) (.lf 7210)) (.nd 963
  (.lf 7920) (.nd 964 (.lf 7260) (.lf 8640)))) (.nd 967 (.nd 966 (.lf 9360) (.lf 8650)) (.nd 968
  (.lf 8734) (.nd 969 (.lf 8700) (.lf 9454))))) (.nd 975 (.nd 972 (.nd 971 (.lf 7426) (.lf 7248))
  (.nd 973 (.lf 8147) (.nd 974 (.lf 7510) (.lf 8958)))) (.nd 977 (.nd 976 (.lf 9678) (.lf 9064))
  (.nd 978 (.lf 8866) (.nd 979 (.lf 8976) (.lf 7356)))))) (.nd 990 (.nd 985 (.nd 982 (.nd 981 (.lf
  7218) (.lf 8076)) (.nd 983 (.lf 7714) (.nd 984 (.lf 8796) (.lf 8854)))) (.nd 987 (.nd 986 (.lf
  9310) (.lf 9222)) (.nd 988 (.lf 10080) (.nd 989 (.lf 7348) (.lf 7931))))) (.nd 995 (.nd 992 (.nd
  991 (.lf 8754) (.lf 9474)) (.nd 993 (.lf 8788) (.nd 994 (.lf 9370) (.lf 7432)))) (.nd 997 (.nd
  996 (.lf 7722) (.lf 8153)) (.nd 998 (.lf 7258) (.nd 999 (.lf 9168) (.lf 9670))))))) (.nd 1020
  (.nd 1010 (.nd 1005 (.nd 1002 (.nd 1001 (.lf 9280) (.lf 8872)) (.nd 1003 (.lf 8982) (.nd 1004
  (.lf 8231) (.lf 7324)))) (.nd 1007 (.nd 1006 (.lf 8950) (.lf 9048)) (.nd 1008 (.lf 10089) (.nd
  1009 (.lf 7524) (.lf 8244))))) (.nd 1015 (.nd 1012 (.nd 1011 (.lf 8964) (.lf 9568)) (.nd 1013
  (.lf 9070) (.nd 1014 (.lf 9220) (.lf 9300)))) (.nd 1017 (.nd 1016 (.lf 9774) (.lf 7212)) (.nd
  1018 (.lf 7228) (.nd 1019 (.lf 7932) (.lf 7350)))))) (.nd 1030 (.nd 1025 (.nd 1022 (.nd 1021
  (.lf 8652) (.lf 9372)) (.nd 1023 (.lf 8668) (.nd 1024 (.lf 8848) (.lf 8790)))) (.nd 1027 (.nd
  1026 (.lf 7240) (.lf 7326)) (.nd 1028 (.lf 7961) (.nd 1029 (.lf 7266) (.lf 9054))))) (.nd 1035
  (.nd 1032 (.nd 1031 (.lf 8956) (.lf 8680)) (.nd 1033 (.lf 8706) (.nd 1034 (.lf 10094) (.lf
  7980)))) (.nd 1037 (.nd 1036 (.lf 9420) (.lf 9510)) (.nd 1038 (.lf 7234) (.nd 1039 (.lf 7938)
  (.lf 8658)))))))) (.nd 1080 (.nd 1060 (.nd 1050 (.nd 1045 (.nd 1042 (.nd 1041 (.lf 9378) (.lf
  8674)) (.nd 1043 (.lf 8070) (.nd 1044 (.lf 7572) (.lf 8914)))) (.nd 1047 (.nd 1046 (.lf 9012)
  (.lf 10100)) (.nd 1048 (.lf 8069) (.nd 1049 (.lf 9676) (.lf 9508))))) (.nd 1055 (.nd 1052 (.nd
  1051 (.lf 7390) (.lf 8046)) (.nd 1053 (.lf 8766) (.nd 1054 (.lf 9418) (.lf 8830)))) (.nd 1057
  (.nd 1056 (.lf 7979) (.lf 7284)) (.nd 1058 (.lf 8698) (.nd 1059 (.lf 8724) (.lf 10138)))))) (.nd
  1070 (.nd 1065 (.nd 1062 (.nd 1061 (.lf 7282) (.lf 8003)) (.nd 1063 (.lf 8820) (.nd 1064 (.lf
  9540) (.lf 8764)))) (.nd 1067 (.nd 1066 (.lf 8722) (.lf 8688)) (.nd 1068 (.lf 9442) (.nd 1069
  (.lf 7552) (.lf 7740))))) (.nd 1075 (.nd 1072 (.nd 1071 (.lf 8273) (.lf 7434)) (.nd 1073 (.lf
  9312) (.nd 1074 (.lf 9826) (.lf 9358)))) (.nd 1077 (.nd 1076 (.lf 8992) (.lf 8874)) (.nd 1078
  (.lf 7368) (.nd 1079 (.lf 7306) (.lf 8088))))))) (.nd 1100 (.nd 1090 (.nd 1085 (.nd 1082 (.nd
  1081 (.lf 7702) (.lf 8808)) (.nd 1083 (.lf 8746) (.nd 1084 (.lf 9106) (.lf 9246)))) (.nd 1087
  (.nd 1086 (.lf 10161) (.lf 7968)) (.nd 1088 (.lf 9408) (.nd 1089 (.lf 9784) (.lf 7482))))) (.nd
  1095 (.nd 1092 (.nd 1091 (.lf 8027) (.lf 9186)) (.nd 1093 (.lf 9874) (.nd 1094 (.lf 9214) (.lf
  8435)))) (.nd 1097 (.nd 1096 (.lf 7276) (.lf 9154)) (.nd 1098 (.lf 9126) (.nd 1099 (.lf 10128)
  (.lf 8045)))))) (.nd 1110 (.nd 1105 (.nd 1102 (.nd 1101 (.lf 9768) (.lf 9484)) (.nd 1103 (.lf
  7374) (.nd 1104 (.lf 8442) (.lf 9162)))) (.nd 1107 (.nd 1106 (.lf 9658) (.lf 9274)) (.nd 1108
  (.lf 8154) (.nd 1109 (.lf 7596) (.lf 8938))))) (.nd 1115 (.nd 1112 (.nd 1111 (.lf 9036) (.lf
  10203)) (.nd 1113 (.lf 7392) (.nd 1114 (.lf 7336) (.lf 8112)))) (.nd 1117 (.nd 1116 (.lf 7554)
  (.lf 8832)) (.nd 1118 (.lf 9552) (.nd 1119 (.lf 8776) (.lf 8884))))))))
def i3FaceOrbTree_c7 : LookupTree Nat :=
  .nd 1200 (.nd 1160 (.nd 1140 (.nd 1130 (.nd 1125 (.nd 1122 (.nd 1121 (.lf 8994) (.lf 9604)) (.nd
  1123 (.lf 7560) (.nd 1124 (.lf 7398) (.lf 8280)))) (.nd 1127 (.nd 1126 (.lf 7476) (.lf 9000))
  (.nd 1128 (.lf 9720) (.nd 1129 (.lf 8890) (.lf 9022))))) (.nd 1135 (.nd 1132 (.nd 1131 (.lf
  8916) (.lf 7632)) (.nd 1133 (.lf 7752) (.nd 1134 (.lf 8352) (.lf 7638)))) (.nd 1137 (.nd 1136
  (.lf 9072) (.lf 9232)) (.nd 1138 (.lf 9238) (.nd 1139 (.lf 9078) (.lf 10272)))))) (.nd 1150 (.nd
  1145 (.nd 1142 (.nd 1141 (.lf 8274) (.lf 7488)) (.nd 1143 (.lf 9714) (.nd 1144 (.lf 9034) (.lf
  8928)))) (.nd 1147 (.nd 1146 (.lf 9754) (.lf 7852)) (.nd 1148 (.lf 8472) (.nd 1149 (.lf 9192)
  (.lf 9912))))) (.nd 1155 (.nd 1152 (.nd 1151 (.lf 9292) (.lf 7822)) (.nd 1153 (.lf 7650) (.nd
  1154 (.lf 8543) (.lf 7606)))) (.nd 1157 (.nd 1156 (.lf 9264) (.lf 9160)) (.nd 1158 (.lf 9262)
  (.nd 1159 (.lf 9114) (.lf 10434))))))) (.nd 1180 (.nd 1170 (.nd 1165 (.nd 1162 (.nd 1161 (.lf
  7648) (.lf 8369)) (.nd 1163 (.lf 9318) (.nd 1164 (.lf 9844) (.lf 9334)))) (.nd 1167 (.nd 1166
  (.lf 9088) (.lf 9096)) (.nd 1168 (.lf 9612) (.nd 1169 (.lf 7986) (.lf 7462))))) (.nd 1175 (.nd
  1172 (.nd 1171 (.lf 9388) (.lf 9124)) (.nd 1173 (.lf 9144) (.nd 1174 (.lf 7468) (.lf 7949))))
  (.nd 1177 (.nd 1176 (.lf 8892) (.lf 8908)) (.nd 1178 (.lf 10108) (.nd 1179 (.lf 8057) (.lf
  9628)))))) (.nd 1190 (.nd 1185 (.nd 1182 (.nd 1181 (.lf 9496) (.lf 8189)) (.nd 1183 (.lf 9132)
  (.nd 1184 (.lf 9852) (.lf 9202)))) (.nd 1187 (.nd 1186 (.lf 8196) (.lf 7300)) (.nd 1188 (.lf
  9208) (.nd 1189 (.lf 9294) (.lf 10215))))) (.nd 1195 (.nd 1192 (.nd 1191 (.lf 8208) (.lf 9648))
  (.nd 1193 (.lf 9864) (.nd 1194 (.lf 7416) (.lf 8370)))) (.nd 1197 (.nd 1196 (.lf 9090) (.lf
  9622)) (.nd 1198 (.lf 9244) (.nd 1199 (.lf 8183) (.lf 8902)))))))) (.nd 1240 (.nd 1220 (.nd 1210
  (.nd 1205 (.nd 1202 (.nd 1201 (.lf 9006) (.lf 10342)) (.nd 1203 (.lf 7884) (.nd 1204 (.lf 8604)
  (.lf 9324)))) (.nd 1207 (.nd 1206 (.lf 9862) (.lf 9346)) (.nd 1208 (.lf 9352) (.nd 1209 (.lf
  9336) (.lf 9900))))) (.nd 1215 (.nd 1212 (.nd 1211 (.lf 8423) (.lf 7588)) (.nd 1213 (.lf 9966)
  (.nd 1214 (.lf 9142) (.lf 9174)))) (.nd 1217 (.nd 1216 (.lf 7812) (.lf 8460)) (.nd 1218 (.lf
  9180) (.nd 1219 (.lf 9286) (.lf 10583)))))) (.nd 1230 (.nd 1225 (.nd 1222 (.nd 1221 (.lf 8358)
  (.lf 9610)) (.nd 1223 (.lf 9894) (.nd 1224 (.lf 7342) (.lf 8118)))) (.nd 1227 (.nd 1226 (.lf
  8838) (.lf 9558)) (.nd 1228 (.lf 8782) (.nd 1229 (.lf 8309) (.lf 9028))))) (.nd 1235 (.nd 1232
  (.nd 1231 (.lf 8922) (.lf 10280)) (.nd 1233 (.lf 8573) (.nd 1234 (.lf 10006) (.lf 9834)))) (.nd
  1237 (.nd 1236 (.lf 8532) (.lf 9252)) (.nd 1238 (.lf 9766) (.nd 1239 (.lf 9112) (.lf 8327)))))))
  (.nd 1260 (.nd 1250 (.nd 1245 (.nd 1242 (.nd 1241 (.lf 7500) (.lf 9046)) (.nd 1243 (.lf 8940)
  (.nd 1244 (.lf 10486) (.lf 8292)))) (.nd 1247 (.nd 1246 (.lf 9394) (.lf 9922)) (.nd 1248 (.lf
  7955) (.nd 1249 (.lf 8682) (.lf 9402))))) (.nd 1255 (.nd 1252 (.nd 1251 (.lf 8716) (.lf 8021))
  (.nd 1253 (.lf 8740) (.nd 1254 (.lf 8802) (.lf 10115)))) (.nd 1257 (.nd 1256 (.lf 8111) (.lf
  9726)) (.nd 1258 (.lf 9444) (.nd 1259 (.lf 8136) (.lf 8856)))))) (.nd 1270 (.nd 1265 (.nd 1262
  (.nd 1261 (.lf 9472) (.lf 8974)) (.nd 1263 (.lf 8004) (.nd 1264 (.lf 8752) (.lf 8814)))) (.nd
  1267 (.nd 1266 (.lf 10165) (.lf 8202)) (.nd 1268 (.lf 9502) (.nd 1269 (.lf 9846) (.lf 8063)))))
  (.nd 1275 (.nd 1272 (.nd 1271 (.lf 9436) (.lf 7997)) (.nd 1273 (.lf 10156) (.nd 1274 (.lf 8316)
  (.lf 9756)))) (.nd 1277 (.nd 1276 (.lf 9660) (.lf 8094)) (.nd 1278 (.lf 9534) (.nd 1279 (.lf
  8220) (.lf 10256))))))))
def i3FaceOrbTree : LookupTree Nat :=
  .nd 640 (.nd 320 (.nd 160 i3FaceOrbTree_c0 i3FaceOrbTree_c1) (.nd 480 i3FaceOrbTree_c2
  i3FaceOrbTree_c3)) (.nd 960 (.nd 800 i3FaceOrbTree_c4 i3FaceOrbTree_c5) (.nd 1120
  i3FaceOrbTree_c6 i3FaceOrbTree_c7))

def i3FaceRep (o : Fin 15) : Fin 1280 :=
  match o.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨60, by decide⟩
  | 2 => ⟨61, by decide⟩
  | 3 => ⟨240, by decide⟩
  | 4 => ⟨242, by decide⟩
  | 5 => ⟨243, by decide⟩
  | 6 => ⟨246, by decide⟩
  | 7 => ⟨247, by decide⟩
  | 8 => ⟨248, by decide⟩
  | 9 => ⟨251, by decide⟩
  | 10 => ⟨960, by decide⟩
  | 11 => ⟨962, by decide⟩
  | 12 => ⟨964, by decide⟩
  | 13 => ⟨965, by decide⟩
  | _ => ⟨987, by decide⟩

def i3AxisVert (k : Fin 6) : Fin 642 :=
  match k.1 with
  | 0 => ⟨40, by decide⟩
  | 1 => ⟨41, by decide⟩
  | 2 => ⟨18, by decide⟩
  | 3 => ⟨23, by decide⟩
  | 4 => ⟨12, by decide⟩
  | _ => ⟨29, by decide⟩

def i3FaceEdgeMap (o : Fin 15) (s : Fin 3) : Fin 20 × Fin 120 × Bool :=
  match o.1, s.1 with
  | 0, 0 => (⟨11, by decide⟩, ⟨0, by decide⟩, false)
  | 0, 1 => (⟨0, by decide⟩, ⟨10, by decide⟩, true)
  | 0, 2 => (⟨0, by decide⟩, ⟨0, by decide⟩, false)
  | 1, 0 => (⟨14, by decide⟩, ⟨0, by decide⟩, false)
  | 1, 1 => (⟨2, by decide⟩, ⟨0, by decide⟩, true)
  | 1, 2 => (⟨1, by decide⟩, ⟨0, by decide⟩, false)
  | 2, 0 => (⟨15, by decide⟩, ⟨0, by decide⟩, true)
  | 2, 1 => (⟨1, by decide⟩, ⟨0, by decide⟩, true)
  | 2, 2 => (⟨1, by decide⟩, ⟨37, by decide⟩, false)
  | 3, 0 => (⟨10, by decide⟩, ⟨0, by decide⟩, true)
  | 3, 1 => (⟨3, by decide⟩, ⟨0, by decide⟩, true)
  | 3, 2 => (⟨4, by decide⟩, ⟨0, by decide⟩, false)
  | 4, 0 => (⟨12, by decide⟩, ⟨0, by decide⟩, true)
  | 4, 1 => (⟨4, by decide⟩, ⟨0, by decide⟩, true)
  | 4, 2 => (⟨5, by decide⟩, ⟨0, by decide⟩, false)
  | 5, 0 => (⟨17, by decide⟩, ⟨0, by decide⟩, true)
  | 5, 1 => (⟨5, by decide⟩, ⟨0, by decide⟩, true)
  | 5, 2 => (⟨6, by decide⟩, ⟨0, by decide⟩, false)
  | 6, 0 => (⟨13, by decide⟩, ⟨0, by decide⟩, true)
  | 6, 1 => (⟨7, by decide⟩, ⟨0, by decide⟩, true)
  | 6, 2 => (⟨8, by decide⟩, ⟨0, by decide⟩, false)
  | 7, 0 => (⟨16, by decide⟩, ⟨0, by decide⟩, false)
  | 7, 1 => (⟨9, by decide⟩, ⟨0, by decide⟩, true)
  | 7, 2 => (⟨7, by decide⟩, ⟨0, by decide⟩, false)
  | 8, 0 => (⟨18, by decide⟩, ⟨0, by decide⟩, true)
  | 8, 1 => (⟨8, by decide⟩, ⟨0, by decide⟩, true)
  | 8, 2 => (⟨8, by decide⟩, ⟨15, by decide⟩, false)
  | 9, 0 => (⟨19, by decide⟩, ⟨26, by decide⟩, true)
  | 9, 1 => (⟨9, by decide⟩, ⟨15, by decide⟩, true)
  | 9, 2 => (⟨9, by decide⟩, ⟨0, by decide⟩, false)
  | 10, 0 => (⟨10, by decide⟩, ⟨15, by decide⟩, true)
  | 10, 1 => (⟨11, by decide⟩, ⟨0, by decide⟩, true)
  | 10, 2 => (⟨10, by decide⟩, ⟨0, by decide⟩, false)
  | 11, 0 => (⟨12, by decide⟩, ⟨15, by decide⟩, true)
  | 11, 1 => (⟨12, by decide⟩, ⟨0, by decide⟩, false)
  | 11, 2 => (⟨18, by decide⟩, ⟨0, by decide⟩, false)
  | 12, 0 => (⟨17, by decide⟩, ⟨0, by decide⟩, false)
  | 12, 1 => (⟨14, by decide⟩, ⟨0, by decide⟩, true)
  | 12, 2 => (⟨13, by decide⟩, ⟨0, by decide⟩, false)
  | 13, 0 => (⟨16, by decide⟩, ⟨0, by decide⟩, true)
  | 13, 1 => (⟨15, by decide⟩, ⟨0, by decide⟩, false)
  | 13, 2 => (⟨16, by decide⟩, ⟨37, by decide⟩, false)
  | 14, 0 => (⟨19, by decide⟩, ⟨26, by decide⟩, false)
  | 14, 1 => (⟨19, by decide⟩, ⟨0, by decide⟩, false)
  | _, _ => (⟨19, by decide⟩, ⟨15, by decide⟩, true)

def i3OrbSpec (o : Fin 10) : VecSpec 20 :=
  match o.1 with
  | 0 =>
      [(⟨0, by decide⟩, vec3Q5 (0, 0) (2, 0) (1, 1))]
  | 1 =>
      [(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))]
  | 2 =>
      [(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | 3 =>
      [(⟨4, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨5, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | 4 =>
      [(⟨6, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨7, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | 5 =>
      [(⟨8, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨9, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | 6 =>
      [(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))]
  | 7 =>
      [(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))]
  | 8 =>
      [(⟨16, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨17, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]
  | _ =>
      [(⟨18, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨19, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))]

def i3EdgeRep (e : Fin 20) : Fin 642 × Fin 642 :=
  match e.1 with
  | 0 => (⟨0, by decide⟩, ⟨162, by decide⟩)
  | 1 => (⟨12, by decide⟩, ⟨165, by decide⟩)
  | 2 => (⟨12, by decide⟩, ⟨167, by decide⟩)
  | 3 => (⟨42, by decide⟩, ⟨162, by decide⟩)
  | 4 => (⟨42, by decide⟩, ⟨163, by decide⟩)
  | 5 => (⟨42, by decide⟩, ⟨166, by decide⟩)
  | 6 => (⟨42, by decide⟩, ⟨167, by decide⟩)
  | 7 => (⟨43, by decide⟩, ⟨165, by decide⟩)
  | 8 => (⟨43, by decide⟩, ⟨166, by decide⟩)
  | 9 => (⟨43, by decide⟩, ⟨189, by decide⟩)
  | 10 => (⟨162, by decide⟩, ⟨163, by decide⟩)
  | 11 => (⟨162, by decide⟩, ⟨164, by decide⟩)
  | 12 => (⟨163, by decide⟩, ⟨166, by decide⟩)
  | 13 => (⟨165, by decide⟩, ⟨166, by decide⟩)
  | 14 => (⟨165, by decide⟩, ⟨167, by decide⟩)
  | 15 => (⟨165, by decide⟩, ⟨179, by decide⟩)
  | 16 => (⟨165, by decide⟩, ⟨189, by decide⟩)
  | 17 => (⟨166, by decide⟩, ⟨167, by decide⟩)
  | 18 => (⟨166, by decide⟩, ⟨169, by decide⟩)
  | _ => (⟨189, by decide⟩, ⟨190, by decide⟩)

def i3EdgeSpecs (e : Fin 20) : EdgeSpec 20 :=
  match e.1 with
  | 0 =>
      ([(⟨0, by decide⟩, vec3Q5 (0, 0) (2, 0) (1, 1))],
       [(⟨6, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨7, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 1 =>
      ([(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 2 =>
      ([(⟨1, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨16, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨17, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 3 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨6, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨7, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 4 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨8, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨9, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
       0))])
  | 5 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 6 =>
      ([(⟨2, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨3, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨16, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨17, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 7 =>
      ([(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
      0))],
       [(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 8 =>
      ([(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
      0))],
       [(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 9 =>
      ([(⟨4, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨5, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
      0))],
       [(⟨18, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0)), (⟨19, by decide⟩, vec3Q5 (4, 0) (0, 0) (0,
       0))])
  | 10 =>
      ([(⟨6, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨7, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨8, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨9, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
       0))])
  | 11 =>
      ([(⟨6, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨7, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
      0))],
       [(⟨6, by decide⟩, vec3Q5 (-1, -1) (2, 0) (-1, 1)), (⟨7, by decide⟩, vec3Q5 (2, 0) (-1, 1)
       (1, 1))])
  | 12 =>
      ([(⟨8, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨9, by decide⟩, vec3Q5 (1, -1) (1, 1) (2,
      0))],
       [(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 13 =>
      ([(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
       0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 14 =>
      ([(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨16, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨17, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 15 =>
      ([(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (-4, 0)
       (0, 0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))])
  | 16 =>
      ([(⟨10, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨11, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨12, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨18, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0)), (⟨19, by decide⟩, vec3Q5 (4, 0) (0, 0) (0,
       0))])
  | 17 =>
      ([(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨16, by decide⟩, vec3Q5 (0, 0) (4, 0) (0, 0)), (⟨17, by decide⟩, vec3Q5 (0, 0) (0, 0) (4,
       0))])
  | 18 =>
      ([(⟨13, by decide⟩, vec3Q5 (4, 0) (0, 0) (0, 0)), (⟨14, by decide⟩, vec3Q5 (0, 0) (4, 0) (0,
      0)), (⟨15, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0))],
       [(⟨13, by decide⟩, vec3Q5 (1, -1) (-1, -1) (2, 0)), (⟨14, by decide⟩, vec3Q5 (-1, -1) (2,
       0) (-1, 1)), (⟨15, by decide⟩, vec3Q5 (2, 0) (-1, 1) (1, 1))])
  | _ =>
      ([(⟨18, by decide⟩, vec3Q5 (0, 0) (0, 0) (4, 0)), (⟨19, by decide⟩, vec3Q5 (4, 0) (0, 0) (0,
      0))],
       [(⟨18, by decide⟩, vec3Q5 (2, 0) (1, -1) (1, 1)), (⟨19, by decide⟩, vec3Q5 (1, -1) (1, 1)
       (2, 0))])

def i3ZHatInt (o : Fin 15) : Fin 3 → ℤ :=
  match o.1 with
  | 0 => vec3Z (2609) (31321) (57508)
  | 1 => vec3Z (2986) (5099) (65269)
  | 2 => vec3Z (5940) (0) (65266)
  | 3 => vec3Z (2750) (23989) (60926)
  | 4 => vec3Z (5565) (19735) (62246)
  | 5 => vec3Z (2906) (14999) (63730)
  | 6 => vec3Z (11715) (10189) (63670)
  | 7 => vec3Z (14739) (5151) (63649)
  | 8 => vec3Z (14324) (15213) (62116)
  | 9 => vec3Z (20501) (5166) (62032)
  | 10 => vec3Z (5048) (28247) (58920)
  | 11 => vec3Z (11193) (19863) (61442)
  | 12 => vec3Z (5850) (10150) (64480)
  | 13 => vec3Z (11881) (0) (64450)
  | _ => vec3Z (23385) (0) (61222)

def i3XHatTree : LookupTree ℤ :=
  .nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf 1613017058883819624092438632103451063285415246082272766) (.lf
  1537244482478366429343312400355055413197436649417510321)) (.nd 3 (.lf
  463405842756319924404795589748749282543812428871043787) (.nd 4 (.lf
  1465055719182414251019020868613636512025821771315365151) (.lf
  1312706161224006798551020105737038955269739958944553033)))) (.nd 7 (.nd 6 (.lf
  799921182437490403839176318045158952226317263710315415) (.lf
  659448250654933323709917109554988609451074806037557661)) (.nd 8 (.lf
  1386881791235072983646216412137224594812760028280415735) (.nd 9 (.lf
  1060857287074429018829168304969550208588453439483068460) (.lf
  1111371855250789472572126852310803895441507007459775973))))) (.nd 15 (.nd 12 (.nd 11 (.lf
  208206568481117927528066547189097563428954430798002688) (.lf
  120637367743607821084010721926537113851895596697616197)) (.nd 13 (.lf
  1518286075683746359592580118148230119921784278854417127) (.nd 14 (.lf
  201573627583804161714403636780769315641932451158407886) (.lf
  355414083502380420976192009980803290954557050165839080)))) (.nd 17 (.nd 16 (.lf
  1481653631244243044316431346934754946056726539655567756) (.lf
  238725794803237944656546880092687758517263659191139863)) (.nd 18 (.lf
  1518436191210045410118571259858473195663872711655856789) (.nd 19 (.lf
  1480263222651099550103320863050988026982875124993846927) (.lf
  414946903958850834621530417725804869742452710828881816)))))

def i3AMatTree_c0 : LookupTree ℤ :=
  .nd 50 (.nd 25 (.nd 12 (.nd 6 (.nd 3 (.nd 1 (.lf 25275675759046817578036912703705109263420) (.nd
  2 (.lf (-309075972950967419898427005079778634149)) (.lf
  316558045895442720934084428935705795339))) (.nd 4 (.lf 2282409174882969143153845850056202107723)
  (.nd 5 (.lf (-2501498466939943861020019821730709225168)) (.lf
  (-130373495668224515760084363696766732689))))) (.nd 9 (.nd 7 (.lf
  610446339748068831670522549598428606841) (.nd 8 (.lf (-414209519298387631325408951922803137495))
  (.lf 218734163047081503111967653916258325136))) (.nd 10 (.lf
  202325506754428780212836561712755900162) (.nd 11 (.lf 1575313410061737541229988640589671475948)
  (.lf (-9870356249419410083451169623362445912480)))))) (.nd 18 (.nd 15 (.nd 13 (.lf
  1122984518638824270803775138453788758867) (.nd 14 (.lf 599132859315900562517149882177997567150)
  (.lf (-213474979975248154947913468583277790746)))) (.nd 16 (.lf
  230691012155358783530152618301731491683) (.nd 17 (.lf
  (-101262424954571346134117216537143654871)) (.lf (-681260356453163031434541603177352489958)))))
  (.nd 21 (.nd 19 (.lf (-527811640900958171929288621237144205870)) (.nd 20 (.lf
  (-49728502046238436547119318737425395265)) (.lf 0))) (.nd 23 (.nd 22 (.lf
  9421278794026696471193175625713710618419) (.lf 4448807772514243132625993929218744633613)) (.nd
  24 (.lf 134905630031002184635808512518935420682) (.lf
  343607710625190855684514209403892985774)))))) (.nd 37 (.nd 31 (.nd 28 (.nd 26 (.lf
  (-1302613829441580930910402418099915509904)) (.nd 27 (.lf
  867762162374177515873138650696051110045) (.lf 2634859098692242153058480690832037817001))) (.nd
  29 (.lf (-1391406215568543474063160549900313007105)) (.nd 30 (.lf
  (-1287027886931280700770176273141060881500)) (.lf (-216386234691812607756781326081799916339)))))
  (.nd 34 (.nd 32 (.lf 44830349838998886996197922501799943957) (.nd 33 (.lf
  (-154253998000264325748113814666241275796)) (.lf 135923606977516310023341602034465410253))) (.nd
  35 (.lf (-6347659243830409428233994547778790258744)) (.nd 36 (.lf
  (-3325008156492685431801117800224780520330)) (.lf 644147971777990161554351699896601909043)))))
  (.nd 43 (.nd 40 (.nd 38 (.lf 1165778460544198648945593323564131281405) (.nd 39 (.lf
  741701692506643246232796812169784427303) (.lf 316331687168390892752485925692784259785))) (.nd 41
  (.lf 0) (.nd 42 (.lf 34991332418799958058604305580794900313443) (.lf
  (-35838398268280850848003647537369582360517))))) (.nd 46 (.nd 44 (.lf
  43898518337029745408439161350606957356118) (.nd 45 (.lf
  111810525492215415387410609914265657566567) (.lf (-47116368974688347449533592323904384854825))))
  (.nd 48 (.nd 47 (.lf (-82071100864419979804562863186280853770426)) (.lf
  42520768804988279996175487185302145674139)) (.nd 49 (.lf
  (-22454203352042005599281095695199424512058)) (.lf
  (-20769769151200309805900461873724330974401)))))))) (.nd 75 (.nd 62 (.nd 56 (.nd 53 (.nd 51 (.lf
  (-70412443789902750680437281252651119322002)) (.nd 52 (.lf
  14587871047416592353753081699668579766458) (.lf (-50194509734090517381626290271909783800225))))
  (.nd 54 (.lf (-59776499094271316936894594240163740200085)) (.nd 55 (.lf
  18541644099123801548537261326409109906337) (.lf (-24494665907172958608904823633173972565816)))))
  (.nd 59 (.nd 57 (.lf 10395116383175225593767858142592827543909) (.nd 58 (.lf
  95178743750987068430919662301199068675932) (.lf 39265926897985924498163926268649787201438)))
  (.nd 60 (.lf 5104890254835633197444663171291838433227) (.nd 61 (.lf 0) (.lf
  (-12000870137966139332616998196702217425564)))))) (.nd 68 (.nd 65 (.nd 63 (.lf
  12291385718689338262016271374850876690001) (.nd 64 (.lf
  (-11301366924039093181653096361865782165860)) (.lf
  (-28784838815192035562997114265143600430433)))) (.nd 66 (.lf
  19611643559265683893161153263443528469738) (.nd 67 (.lf
  28870801160549190037284164625280499911637) (.lf (-14339232500723893888374113062512012037328)))))
  (.nd 71 (.nd 69 (.lf 7572206513013279344880337975854592608975) (.nd 70 (.lf
  7004166604120414237879853050562567866150) (.lf 18127191837741901631579908340502036091571))) (.nd
  73 (.nd 72 (.lf (-3755545507975710076258704128289428946483)) (.lf
  12922225933049365245537983591470277851247)) (.nd 74 (.lf
  20052061032040569662964700567952316759082) (.lf
  (-6045252962621784639742704412244061113033))))))) (.nd 87 (.nd 81 (.nd 78 (.nd 76 (.lf
  8310336311017845876568375124958528920546) (.nd 77 (.lf
  (-3505533763372289385792061800686430545028)) (.lf
  (-33650310692370262455411628078498917489421)))) (.nd 79 (.lf
  (-12323760990656826234481172035281499687642)) (.nd 80 (.lf
  (-1721516574417638137058365247005008928091)) (.lf 0)))) (.nd 84 (.nd 82 (.lf
  (-16033349733763167411356255218653777580719)) (.nd 83 (.lf
  16421483082036508753923413643151600477622) (.lf 1421338608683626604237891480706373718642))) (.nd
  85 (.lf 3620181791084192769829009350888302556045) (.nd 86 (.lf
  (-13724077546393513306038850269915473662495)) (.lf 9142567765732009642498971341587656159937)))))
  (.nd 93 (.nd 90 (.nd 88 (.lf (-5474867052794667160680979210620470010824)) (.nd 89 (.lf
  (-45983816444027049677549597466542548221836)) (.lf 60383615116407228332556927905680776828018)))
  (.nd 91 (.lf (-2279801885840278042763494107896605515997)) (.nd 92 (.lf
  472323557232710449925525065950762301199) (.lf (-1625189125547971599818150326454405083545)))))
  (.nd 96 (.nd 94 (.lf 32638359839840517638038769100514688794269) (.nd 95 (.lf
  (-20852146102494127145876212484489679012311)) (.lf 20653649699612821827093214429686122769100)))
  (.nd 98 (.nd 97 (.lf (-30221554327465250529430968002311522778015)) (.lf
  (-3969180496693827727103695650978610916467))) (.nd 99 (.lf
  16153993025966023746503932036121948305239) (.lf
  (-14841365164700381498601028506771672896598))))))))
def i3AMatTree_c1 : LookupTree ℤ :=
  .nd 150 (.nd 125 (.nd 112 (.nd 106 (.nd 103 (.nd 101 (.lf 0) (.nd 102 (.lf
  27982506951521219038708636268580147179868) (.lf (-28659904020538238595880479114563033582722))))
  (.nd 104 (.lf (-2586799340496278419916367957837395498087)) (.nd 105 (.lf
  (-6588636805079355471150709137481748524466)) (.lf 24977464573913314701671567054679648356634))))
  (.nd 109 (.nd 107 (.lf (-16639235803734019146003205466869231662573)) (.nd 108 (.lf
  17146444737246012215910386527605948150227) (.lf 84951330301053719174755479349443023274233)))
  (.nd 110 (.lf (-89976848841162197904471319227162364172415)) (.nd 111 (.lf
  4149180201483215527030281295780445193799) (.lf (-859616602888180201865184492945650801522))))))
  (.nd 118 (.nd 115 (.nd 113 (.lf 2957801985019451633029589801378861698417) (.nd 114 (.lf
  (-60658194316942766341414033471566311368568)) (.lf 36096105682104826489018824312385513852439)))
  (.nd 116 (.lf (-34017221097878891518985915316049714936221)) (.nd 117 (.lf
  45032749699155550022569897621182954718094) (.lf 7878543176284498890823442886490717159361))))
  (.nd 121 (.nd 119 (.lf (-29735829159695232480169033073279240543049)) (.nd 120 (.lf
  22114927492274172709480305602041708105489) (.lf 0))) (.nd 123 (.nd 122 (.lf
  13883191976345117098274013805099175317882) (.lf (-14219274571434601394539790248046039660916)))
  (.nd 124 (.lf (-102522122444304787676693048962880937676733)) (.lf
  112363258500749588355619486408013294509149)))))) (.nd 137 (.nd 131 (.nd 128 (.nd 126 (.lf
  5856166209582077144001110811900550252551) (.nd 127 (.lf
  (-27420260607977187082854828324768675646981)) (.lf 18605620553239913865606455296662165921599)))
  (.nd 129 (.lf (-9825184236658734604915322467468516740388)) (.nd 130 (.lf
  (-9088133979371667602999333096065600849348)) (.lf
  (-70760526242095017398747387682359182327030))))) (.nd 134 (.nd 132 (.lf
  107915363059340812147231135194152551117533) (.nd 133 (.lf
  (-50442645249553713321838401973183917079625)) (.lf
  (-26912077395737219351068467932947799658333)))) (.nd 135 (.lf
  9588950253383075818752958007207700367785) (.nd 136 (.lf
  (-10362266527519108077560974850442123452902)) (.lf 4548544075464517984899964278966019440363)))))
  (.nd 143 (.nd 140 (.nd 138 (.lf 30601111513812233041868530043531268715041) (.nd 139 (.lf
  23708443810804468115094230509901715434181) (.lf 2233723747635098242211687594220089028891))) (.nd
  141 (.lf 0) (.nd 142 (.lf (-7255864210667416241476801070482156166498)) (.lf
  7431513274491713699268483815136881182724)))) (.nd 146 (.nd 144 (.lf
  53581813196328717033250020406543182576690) (.nd 145 (.lf
  (-58725151055945695457139414804522862671816)) (.lf
  (-3060646779517685430030427583347240903538)))) (.nd 148 (.nd 147 (.lf
  14330831694295475070801732797489555728765) (.lf (-9723978211893284328430667288243882943941)))
  (.nd 149 (.lf 5135000854807281629431513543973975451921) (.lf
  4749791416486143045185293787565345108997))))))) (.nd 175 (.nd 162 (.nd 156 (.nd 153 (.nd 151
  (.lf 36982040640424449755389821960104834847542) (.nd 152 (.lf
  (-44848386629776501161511953021463475116717)) (.lf 26363172459276462150010201429893412056521)))
  (.nd 154 (.lf 14065236549573958032517396551871493765465) (.nd 155 (.lf
  (-5011536329681230183028666851648885782018)) (.lf 5415699715636761630493373980654111648778))))
  (.nd 159 (.nd 157 (.lf (-2377235597119130603555922762451148937776)) (.nd 158 (.lf
  (-15993260787435014394656180347321101025913)) (.lf
  (-12390900394559179894949025640254626153463)))) (.nd 160 (.lf
  (-1167425778207110084164168355965139592426)) (.nd 161 (.lf 0) (.lf
  (-21046264069118893541228840306267731238816)))))) (.nd 168 (.nd 165 (.nd 163 (.lf
  21555749427913892827888081696627371280810) (.nd 164 (.lf
  50076774917260335853291701015919824644641) (.lf (-41767410723849453161385082689440112423362))))
  (.nd 166 (.lf (-37419169234980942048687609974934996877151)) (.nd 167 (.lf
  35589428378739204768466178281302007860635) (.lf (-30222372111413653742352370767280086575828)))))
  (.nd 171 (.nd 169 (.lf 15959713529242532661585374253525459527492) (.nd 170 (.lf
  14762472777352429487122595557605780157560) (.lf (-80322257620865818982507687477108569812930))))
  (.nd 173 (.nd 172 (.lf 16640961076522004695350259791580658727233) (.lf
  111959301664206753227586225266640646685750)) (.nd 174 (.lf
  44512005714319317663976320325316094580111) (.lf
  (-17131687023159142960272424709639449711367))))))) (.nd 187 (.nd 181 (.nd 178 (.nd 176 (.lf
  16457109035706581735598909871742511537065) (.nd 177 (.lf
  (-7388508822938266244195541363673628018567)) (.lf
  (-38063324783793124706982833572803215253846)))) (.nd 179 (.lf
  (-45391811971817159803367975580431267558651)) (.nd 180 (.lf
  (-3628389072106155332896035972799244447142)) (.lf 0)))) (.nd 184 (.nd 182 (.lf
  19197401198440080912960989236251057789031) (.nd 183 (.lf
  (-19662129513422601658452374846762655753643)) (.lf
  (-53166899232613577020605903865241675262718)))) (.nd 185 (.lf
  47238883168012234946065035990554135357530) (.nd 186 (.lf
  32102839074823444256209776619038902129145) (.lf
  (-32888015783706218596059611110491686921720)))))) (.nd 193 (.nd 190 (.nd 188 (.lf
  27424003497599171495204907744672038392172) (.nd 189 (.lf
  (-14481961840491532262402455834316025051903)) (.lf
  (-13395576746486855241905908802501244028129)))) (.nd 191 (.lf
  85278762143139950376714779032464336701379) (.nd 192 (.lf
  (-17667837079187329497883772823921164975030)) (.lf
  (-99600756836489406556526344097727582146389))))) (.nd 196 (.nd 194 (.lf
  (-40337649035365850196732244689468204479779)) (.nd 195 (.lf
  15442198906307198248434059027527308980220) (.lf (-14958184859159040541510458480191593897427))))
  (.nd 198 (.nd 197 (.lf 6704387433764002741900905888279372067188) (.lf
  35311525437073641349237631543963038817612)) (.nd 199 (.lf
  40732341738144905380114475084177842306149) (.lf 3292427021852172692649097550697135083955)))))))
def i3AMatTree_c2 : LookupTree ℤ :=
  .nd 250 (.nd 225 (.nd 212 (.nd 206 (.nd 203 (.nd 201 (.lf 0) (.nd 202 (.lf
  (-50578293394590180264749755459223058644836)) (.lf 51802686468475066717668153397163480153416)))
  (.nd 204 (.lf 1960115991438138327508256323727819978671) (.nd 205 (.lf
  4992460049466488115180914436627636264306) (.lf (-18926372436570330940629941555577998492802)))))
  (.nd 209 (.nd 207 (.lf 12608180183760178184221743330995629311241) (.nd 208 (.lf
  63288851768438368540925285725706688528683) (.lf (-33421332385670398910059922604063707631952))))
  (.nd 210 (.lf (-30914183304249000262779593967267692548829)) (.nd 211 (.lf
  (-3143991239276206302952309379601832634153)) (.lf 651364109866980184098197559332574616559)))))
  (.nd 218 (.nd 215 (.nd 213 (.lf (-2241238769309341779745946840850088598883)) (.nd 214 (.lf
  15130034864560852452865788903089196905514) (.lf (-72826308768976345939811669238136423847835))))
  (.nd 216 (.lf 15127556179409254438743443468003888178782) (.nd 217 (.lf
  15472320900586862505947198928815635689311) (.lf 10087301882042096771701811426000682125436))))
  (.nd 221 (.nd 219 (.lf 14292157744499530550751170637277536522071) (.nd 220 (.lf
  7598231445771409758772708174583102365816) (.lf 0))) (.nd 223 (.nd 222 (.lf
  21569617968469456492362414268738884313341) (.lf (-22091772613761655303111565082195555510925)))
  (.nd 224 (.lf 9707163173287818656054136214579403615) (.lf
  24724365572230609229618765927543347258)))))) (.nd 237 (.nd 231 (.nd 228 (.nd 226 (.lf
  (-93729853907986671071008396858450211733)) (.nd 227 (.lf 62440010130306968247922572109020458474)
  (.lf 43848352950805565019939055726538336056763))) (.nd 229 (.lf
  (-23155268859908156718328480527506211111815)) (.nd 230 (.lf
  (-21418243226631036496646339702636508519061)) (.lf (-15570117334051000640224448090242449397)))))
  (.nd 234 (.nd 232 (.lf 3225777314873614556848843701217295538) (.nd 233 (.lf
  (-11099379087266214803317849919853094237)) (.lf 22978121546386010294590174625513922104293)))
  (.nd 235 (.lf 33418780845513976243379129481034829715480) (.nd 236 (.lf
  (-64886481062925499011641934910133048154244)) (.lf
  10719672878555665858098115786235250379364))))) (.nd 243 (.nd 240 (.nd 238 (.lf
  (-11877549169153561882207089395921083219618)) (.nd 239 (.lf
  6191430618056536290456790229428141848945) (.lf 5264275222674264791529020835327094771953))) (.nd
  241 (.lf 0) (.nd 242 (.lf 6935934588332699336778056975954870337976) (.lf
  (-7103838835409994158124432825623503784659))))) (.nd 246 (.nd 244 (.lf
  (-268795868537825397897315713878651998871)) (.nd 245 (.lf
  (-684629195924343199522874699519588779249)) (.lf 2595423301263770165473561001222372895892)))
  (.nd 248 (.nd 247 (.lf (-1728992956528396609926697632684761633939)) (.lf
  (-8678966935715637505644225287348164248932))) (.nd 249 (.lf
  4583155336489253207504440907106536690414) (.lf 4239343379524386642283317797125926125206)))))))
  (.nd 275 (.nd 262 (.nd 256 (.nd 253 (.nd 251 (.lf 431143799411848827169062548366978187369) (.nd
  252 (.lf (-89323275974909647041142357344887058447)) (.lf
  307346975499722315806561958218127393456))) (.nd 254 (.lf
  (-2074821531068339189739453910358312868113)) (.nd 255 (.lf
  9986863534335208218522516731343135037756) (.lf 4853868115643999984118405443486956067782)))) (.nd
  259 (.nd 257 (.lf (-2121760116715240926027666717438219818663)) (.nd 258 (.lf
  (-1383298275423676276650524892148624334216)) (.lf (-1959921234760051684044781421687947458094))))
  (.nd 260 (.lf (-1041965490684585639361289013009424046867)) (.nd 261 (.lf 0) (.lf
  (-19064265643982753241107544645557847064080)))))) (.nd 268 (.nd 265 (.nd 263 (.lf
  19525771029921511280497108674991993745434) (.nd 264 (.lf
  7268877011625148875063854559508931562643) (.lf 18513995214333322665273137006424239536967))) (.nd
  266 (.lf (-70186394131045373099227451415156018773581)) (.nd 267 (.lf
  46756065200468271773429482447585281018130) (.lf (-22477735891483493141442951930940389024478)))))
  (.nd 271 (.nd 269 (.lf 11869955948248350742513616425523093625157) (.nd 270 (.lf
  10979514214545268505686713437847516717280) (.lf (-11659149633873559139038531101688698535786))))
  (.nd 273 (.nd 272 (.lf 2415512972237897147482349267889903406470) (.lf
  (-8311390264125535658735414242453232600170))) (.nd 274 (.lf
  31299529351494058703440288207970012358647) (.lf
  (-9215809806257414575411631006258947158608))))))) (.nd 287 (.nd 281 (.nd 278 (.nd 276 (.lf
  13089832300522765094548331294872870012316) (.nd 277 (.lf
  (-5495165943350356778966439383847624574672)) (.lf
  (-54699281330088369258083255090554820909085)))) (.nd 279 (.lf
  43022798255150665843981065197673633187638) (.nd 280 (.lf
  (-2698595959764064186207609569650134674370)) (.lf 0)))) (.nd 284 (.nd 282 (.lf
  36979001464638642917967841597753292641419) (.nd 283 (.lf
  (-37874184560660728262882056424791967681455)) (.lf
  (-3926352406020035486374035388537087545970)))) (.nd 285 (.lf
  (-10000508956002922953803161539799719365396)) (.nd 286 (.lf
  37911842094118484882126169547347871155451) (.lf
  (-25255729159027816853897048043649743896408)))))) (.nd 293 (.nd 290 (.nd 288 (.lf
  65678813755233667652003262342435382064616) (.nd 289 (.lf
  (-34683414280315172100396319266436056639278)) (.lf
  (-32081588319279186230791995216646228685313)))) (.nd 291 (.lf
  6297799528578377052457889292329474359285) (.nd 292 (.lf
  (-1304762091193842059780538529374553309905)) (.lf 4489475762037240561565025500820640581815))))
  (.nd 296 (.nd 294 (.lf (-101369939249350689473271170811884179005896)) (.nd 295 (.lf
  46282953091588658271376776087750383497671) (.lf (-33582088864416678042271965088602368647774))))
  (.nd 298 (.nd 297 (.lf 16056598506620817509855273795800866237561) (.lf
  14961574981815560630683013268416372333392)) (.nd 299 (.lf
  45365869267597674238484088135703385736658) (.lf 7885161668312156538792254620014497749102)))))))
def i3AMatTree_c3 : LookupTree ℤ :=
  .nd 350 (.nd 325 (.nd 312 (.nd 306 (.nd 303 (.nd 301 (.lf 0) (.nd 302 (.lf
  (-6682206961193111663611006742400147060613)) (.lf 6843969001239036258379014581695467389363)))
  (.nd 304 (.lf (-365527501350783081871277434216309265117)) (.nd 305 (.lf
  (-931006866658016318791982768976746196145)) (.lf 3529438898816423601762846452974763952826))))
  (.nd 309 (.nd 307 (.lf (-2351206060907117779586512124767829619862)) (.nd 308 (.lf
  (-14201480167382991214478848204820509074778)) (.lf 7499462792897568772302483139532336544487)))
  (.nd 310 (.lf 6936879858279777011733731672275916790296) (.nd 311 (.lf
  586299620523071045040776540705593750635) (.lf (-121468064435598191286801582622027865640))))))
  (.nd 318 (.nd 315 (.nd 313 (.lf 417952004296988079248695013685247961576) (.nd 314 (.lf
  22614326721145405000851702363434901830295) (.lf (-11365333165820359362864948766954973920888))))
  (.nd 316 (.lf 6934024192223396510999599164668397864665) (.nd 317 (.lf
  (-3471857242994684069989791147001845771818)) (.lf 6927375319236218066242684519957553073019))))
  (.nd 321 (.nd 319 (.lf (-14083082986876876078117073656648501096151)) (.nd 320 (.lf
  (-1704978525745988829416236383587634492047)) (.lf 0))) (.nd 323 (.nd 322 (.lf
  82909334198987477018502771962462889861920) (.lf (-84916393111823500941066354574149180983488)))
  (.nd 324 (.lf 6644029456379473768208493664607877830401) (.lf
  16922494267350058272226256855486315784105)))))) (.nd 337 (.nd 331 (.nd 328 (.nd 326 (.lf
  (-64153027943372322543608415386389799340764)) (.nd 327 (.lf
  42736818075128877587887300319891497575295) (.lf 44547124967019504004756607255350169321260)))
  (.nd 329 (.lf (-23524273687190194949981819934953695190776)) (.nd 330 (.lf
  (-21759566628675914291314748904619566424113)) (.lf
  (-10656905252338672622898375603595255726618))))) (.nd 334 (.nd 332 (.lf
  2207870529952357027026380891285537334999) (.nd 333 (.lf
  (-7596926134532230532198440501640606355995)) (.lf
  (-38138123534281730850210374210855834812031)))) (.nd 335 (.lf
  (-28378750579502229333542175458832624510190)) (.nd 336 (.lf
  (-37185782689534387042632913492959916232962)) (.lf
  10890502725663175222002482989225794760851))))) (.nd 343 (.nd 340 (.nd 338 (.lf
  80761680298021507825644876662596844406293) (.nd 339 (.lf
  24547423815064018270913820339514683387947) (.lf 5348167272516597537936767236318378692773))) (.nd
  341 (.lf 0) (.nd 342 (.lf (-15796286731041233013281574870341094987116)) (.lf
  16178681287450985374192029207580338426866)))) (.nd 346 (.nd 344 (.lf
  (-656113701519408136171887352906524374586)) (.nd 345 (.lf
  (-1671136533272145523863571091070422691652)) (.lf 6335263999648343993789859395315102437934)))
  (.nd 348 (.nd 347 (.lf (-4220362369331560371244210888144830917096)) (.lf
  (-6100619884939111273185897688792929814300))) (.nd 349 (.lf
  3221591784903562350548259256807737056776) (.lf 2979919466426553984499168608864131848862)))))))
  (.nd 375 (.nd 362 (.nd 356 (.nd 353 (.nd 351 (.lf 1052394724881874831745356331217566035925) (.nd
  352 (.lf (-218032462889177269063373654688154129440)) (.lf
  750214513500011218799788232260430950285))) (.nd 354 (.lf
  2871099655356964087620005031361955130215) (.nd 355 (.lf
  8477664302010010398015928433181201194431) (.lf 6199288647612220685261161142802556566568)))) (.nd
  359 (.nd 357 (.lf (-1491427730394551478142056149377234737240)) (.nd 358 (.lf
  (-7509242501023205061934789431529089123944)) (.lf (-2663331249230734608103177611779450524157))))
  (.nd 360 (.lf (-732418436315493966046344740235604833582)) (.nd 361 (.lf 0) (.lf
  6502947569333633232369515724576261161624))))) (.nd 368 (.nd 365 (.nd 363 (.lf
  (-6660370120181904550004171307513082058508)) (.nd 364 (.lf
  (-334709657810941251522125073086506641368)) (.lf (-852513117637334962783267947181406984285))))
  (.nd 366 (.lf 3231869781950511037391287248226876858982) (.nd 367 (.lf
  (-2152974463428965004224551528968229733643)) (.lf
  (-15064534278843520543653350711757232412663))))) (.nd 371 (.nd 369 (.lf
  7955221074490003254927582876354158662108) (.nd 370 (.lf
  7358448780098673945625695761791193939037) (.lf 536868346799540767950796214149474165361))) (.nd
  373 (.nd 372 (.lf (-111227018847974114347015582028015725940)) (.lf
  382714219375226309526838014885811778280)) (.nd 374 (.lf
  (-4823331730431955756299750316590196990936)) (.lf 9132505999334434260353355462392365361632))))))
  (.nd 387 (.nd 381 (.nd 378 (.nd 376 (.lf (-12996711821484478560241803708359751666489)) (.nd 377
  (.lf 29817341589165470500864304839505267744463) (.lf
  (-556106876184998766816744518416074374022)))) (.nd 379 (.lf
  (-3039074985303915660866844422279451003622)) (.nd 380 (.lf
  (-11822424972736555420809667743185053843843)) (.lf 0)))) (.nd 384 (.nd 382 (.lf
  (-18272258088116780979478034884653474500053)) (.nd 383 (.lf
  18714590653053031345965691315935202495800) (.lf 940481402763866498784374038181956147888))) (.nd
  385 (.lf 2395427541571072492799916725815449484823) (.nd 386 (.lf
  (-9081044885163782608233729714004738930825)) (.lf 6049519027097121577799721964245440727857)))))
  (.nd 393 (.nd 390 (.nd 388 (.lf 42328967808134678543020977097265769690790) (.nd 389 (.lf
  (-22352917822464048030992399746252401683967)) (.lf
  (-20676081700583187852319450727342923822602)))) (.nd 391 (.lf
  (-1508515467404732328051008973347227037135)) (.nd 392 (.lf
  312530398422122373789982388099853878100) (.lf (-1075366657328419393352498653342130982628)))))
  (.nd 396 (.nd 394 (.lf 13552802215209425363707487200356246438256) (.nd 395 (.lf
  (-25660902972375220148748387294417885419744)) (.lf 36518712501841315119695261208492720305175)))
  (.nd 398 (.nd 397 (.lf (-83782031949336353284107797476843381942553)) (.lf
  1562572703822360285270818007309260528136)) (.nd 399 (.lf
  8539321882661769722147803483450516040946) (.lf 53342128691229069488469488966119284784568)))))))
def i3AMatTree : LookupTree ℤ :=
  .nd 200 (.nd 100 i3AMatTree_c0 i3AMatTree_c1) (.nd 300 i3AMatTree_c2 i3AMatTree_c3)

def i3FTab (k : Fin 20) : DI :=
  match k.1 with
  | 0 =>
    ⟨(-9), 10⟩
  | 1 =>
    ⟨(-6), 5⟩
  | 2 =>
    ⟨(-5), 4⟩
  | 3 =>
    ⟨(-7), 5⟩
  | 4 =>
    ⟨(-15), 14⟩
  | 5 =>
    ⟨(-8), 6⟩
  | 6 =>
    ⟨(-8), 4⟩
  | 7 =>
    ⟨(-17), 16⟩
  | 8 =>
    ⟨(-18), 16⟩
  | 9 =>
    ⟨(-15), 14⟩
  | 10 =>
    ⟨(-12), 14⟩
  | 11 =>
    ⟨(-16), 15⟩
  | 12 =>
    ⟨(-16), 17⟩
  | 13 =>
    ⟨(-7), 10⟩
  | 14 =>
    ⟨(-7), 7⟩
  | 15 =>
    ⟨(-7), 8⟩
  | 16 =>
    ⟨(-9), 5⟩
  | 17 =>
    ⟨(-7), 7⟩
  | 18 =>
    ⟨(-14), 17⟩
  | _ =>
    ⟨(-12), 14⟩

def i3JTab_e0 (j : Fin 20) : DI :=
  match j.1 with
  | 0 =>
    ⟨4581166902960891724445526100440924552, 4581166902960891724445526100440924597⟩
  | 6 =>
    ⟨1649775393983093919949376200450006742, 1649775393983093919949376200450006768⟩
  | 7 =>
    ⟨2961496972771729275458161250133301432, 2961496972771729275458161250133301476⟩
  | _ => DI.zero
def i3JTab_e1 (j : Fin 20) : DI :=
  match j.1 with
  | 1 =>
    ⟨8412105255727879063473887530633063778, 8412105255727879063473887530633063806⟩
  | 10 =>
    ⟨573937544306163659974811308234595872, 573937544306163659974811308234595880⟩
  | 11 =>
    ⟨332546254901679699195380175263950932, 332546254901679699195380175263950940⟩
  | 12 =>
    ⟨8419223893438885109366990192303467410, 8419223893438885109366990192303467434⟩
  | _ => DI.zero
def i3JTab_e2 (j : Fin 20) : DI :=
  match j.1 with
  | 1 =>
    ⟨8213279208005974822680523079525985410, 8213279208005974822680523079525985436⟩
  | 16 =>
    ⟨658066157237172683835959804803183394, 658066157237172683835959804803183400⟩
  | 17 =>
    ⟨8352559207978513466815124964429547518, 8352559207978513466815124964429547542⟩
  | _ => DI.zero
def i3JTab_e3 (j : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    ⟨2239193743960769951105668199502781778, 2239193743960769951105668199502781796⟩
  | 3 =>
    ⟨5615387954066728866720774186349537950, 5615387954066728866720774186349537982⟩
  | 6 =>
    ⟨2541891781522287610262731839879462840, 2541891781522287610262731839879462860⟩
  | 7 =>
    ⟨6374485695576122765647693363903926202, 6374485695576122765647693363903926232⟩
  | _ => DI.zero
def i3JTab_e4 (j : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    ⟨2382645742961712512169642379971063628, 2382645742961712512169642379971063666⟩
  | 3 =>
    ⟨6620245608577416997115434790674097312, 6620245608577416997115434790674097380⟩
  | 8 =>
    ⟨4950008537181157705638679073577503390, 4950008537181157705638679073577503449⟩
  | 9 =>
    ⟨5222370693998954456284298894101967832, 5222370693998954456284298894101967889⟩
  | _ => DI.zero
def i3JTab_e5 (j : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    ⟨2083850505228043267169253464917527836, 2083850505228043267169253464917527852⟩
  | 3 =>
    ⟨7477389674414627656701158171764423330, 7477389674414627656701158171764423360⟩
  | 13 =>
    ⟨479903299663707393961478259805547402, 479903299663707393961478259805547408⟩
  | 14 =>
    ⟨1997263402023063984281340551445329414, 1997263402023063984281340551445329430⟩
  | 15 =>
    ⟨7166692957055081028174178642384749320, 7166692957055081028174178642384749348⟩
  | _ => DI.zero
def i3JTab_e6 (j : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    ⟨1836536857608740212583007097272469270, 1836536857608740212583007097272469286⟩
  | 3 =>
    ⟨7730040098213149462310374937566787446, 7730040098213149462310374937566787476⟩
  | 16 =>
    ⟨1735711466772097897285753467970250154, 1735711466772097897285753467970250172⟩
  | 17 =>
    ⟨7305662928293426857939529907250691800, 7305662928293426857939529907250691830⟩
  | _ => DI.zero
def i3JTab_e7 (j : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    ⟨7173575716651096322150679716002948711, 7173575716651096322150679716002948778⟩
  | 5 =>
    ⟨4380097748078813507829166483693886967, 4380097748078813507829166483693887026⟩
  | 10 =>
    ⟨1697032698357941844883162893746190998, 1697032698357941844883162893746191024⟩
  | 11 =>
    ⟨995453174181699636575313017650982444, 995453174181699636575313017650982474⟩
  | 12 =>
    ⟨8190937348726956906424978997112951042, 8190937348726956906424978997112951110⟩
  | _ => DI.zero
def i3JTab_e8 (j : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    ⟨6576492814572841027953964563797342798, 6576492814572841027953964563797342866⟩
  | 5 =>
    ⟨4650959782583655132380078553550835923, 4650959782583655132380078553550835983⟩
  | 13 =>
    ⟨1645566297752914654387007557511643720, 1645566297752914654387007557511643750⟩
  | 14 =>
    ⟨1620826020726554631232026297080889978, 1620826020726554631232026297080890010⟩
  | 15 =>
    ⟨7971516027315606649108895799421552872, 7971516027315606649108895799421552936⟩
  | _ => DI.zero
def i3JTab_e9 (j : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    ⟨7576205898371476893275584573395606311, 7576205898371476893275584573395606370⟩
  | 5 =>
    ⟨3938971413376473405017020831629970064, 3938971413376473405017020831629970114⟩
  | 18 =>
    ⟨8122799566566120667910726311255468180, 8122799566566120667910726311255468242⟩
  | 19 =>
    ⟨2275169036589027090488045574056836464, 2275169036589027090488045574056836494⟩
  | _ => DI.zero
def i3JTab_e10 (j : Fin 20) : DI :=
  match j.1 with
  | 6 =>
    ⟨2670061296881519698619974685715606032, 2670061296881519698619974685715606076⟩
  | 7 =>
    ⟨6050792939778285751457257839471468350, 6050792939778285751457257839471468418⟩
  | 8 =>
    ⟨3841820902820953650576478511643722800, 3841820902820953650576478511643722862⟩
  | 9 =>
    ⟨4567844089169590669442905783374848419, 4567844089169590669442905783374848479⟩
  | _ => DI.zero
def i3JTab_e11 (j : Fin 20) : DI :=
  match j.1 with
  | 6 =>
    ⟨5238616227958566826037964579935246714, 5238616227958566826037964579935246799⟩
  | 7 =>
    ⟨10023439341136166554520247062632561265, 10023439341136166554520247062632561386⟩
  | _ => DI.zero
def i3JTab_e12 (j : Fin 20) : DI :=
  match j.1 with
  | 8 =>
    ⟨5637091762851755873711779040504673287, 5637091762851755873711779040504673353⟩
  | 9 =>
    ⟨5225331372513460901932630258943567915, 5225331372513460901932630258943567976⟩
  | 13 =>
    ⟨912172399266796421673848479007787378, 912172399266796421673848479007787404⟩
  | 14 =>
    ⟨2194753348565031542511568668240896346, 2194753348565031542511568668240896384⟩
  | 15 =>
    ⟨6800590217032902683597406399036543206, 6800590217032902683597406399036543276⟩
  | _ => DI.zero
def i3JTab_e13 (j : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    ⟨1077928825956440572672166758440063316, 1077928825956440572672166758440063332⟩
  | 11 =>
    ⟨1261823357719838067808065525081025098, 1261823357719838067808065525081025112⟩
  | 12 =>
    ⟨7891826767840184142578624522444362296, 7891826767840184142578624522444362328⟩
  | 13 =>
    ⟨1110750715741868195931548806139633254, 1110750715741868195931548806139633270⟩
  | 14 =>
    ⟨1300244658067763218134254630536826566, 1300244658067763218134254630536826580⟩
  | 15 =>
    ⟨8132125257074764923411703839348040868, 8132125257074764923411703839348040900⟩
  | _ => DI.zero
def i3JTab_e14 (j : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    ⟨554956168470334790722658334265436052, 554956168470334790722658334265436060⟩
  | 11 =>
    ⟨968093907713470415925273611388180656, 968093907713470415925273611388180670⟩
  | 12 =>
    ⟨8159267178686750994786884924135662602, 8159267178686750994786884924135662632⟩
  | 16 =>
    ⟨983678325875028391897058007739475800, 983678325875028391897058007739475814⟩
  | 17 =>
    ⟨8290615419380529708392066789825682468, 8290615419380529708392066789825682500⟩
  | _ => DI.zero
def i3JTab_e15 (j : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    ⟨2291869604626769753648868532029781896, 2291869604626769753648868532029781920⟩
  | 11 =>
    ⟨(-12), 12⟩
  | 12 =>
    ⟨16712795054317461629193944297727617584, 16712795054317461629193944297727617648⟩
  | _ => DI.zero
def i3JTab_e16 (j : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    ⟨1735585913938564680254731236553620018, 1735585913938564680254731236553620034⟩
  | 11 =>
    ⟨338010576653151777799194544392490462, 338010576653151777799194544392490468⟩
  | 12 =>
    ⟨8364414621598223410994754063678949578, 8364414621598223410994754063678949606⟩
  | 18 =>
    ⟨8289514152903589364444558603629159412, 8289514152903589364444558603629159442⟩
  | 19 =>
    ⟨1720044336399099716325593653122136358, 1720044336399099716325593653122136372⟩
  | _ => DI.zero
def i3JTab_e17 (j : Fin 20) : DI :=
  match j.1 with
  | 13 =>
    ⟨537276651954998446996668115797826628, 537276651954998446996668115797826634⟩
  | 14 =>
    ⟨1574765487572300290505764974308967596, 1574765487572300290505764974308967612⟩
  | 15 =>
    ⟨7940107862787836601150049154290350492, 7940107862787836601150049154290350520⟩
  | 16 =>
    ⟨1552833843354826429385388631235443314, 1552833843354826429385388631235443328⟩
  | 17 =>
    ⟨7829526559051311492604535600754415712, 7829526559051311492604535600754415742⟩
  | _ => DI.zero
def i3JTab_e18 (j : Fin 20) : DI :=
  match j.1 with
  | 13 =>
    ⟨3071535794362737322769873089759680794, 3071535794362737322769873089759680895⟩
  | 14 =>
    ⟨4291318476425166459978409225790103549, 4291318476425166459978409225790103652⟩
  | 15 =>
    ⟨14984884258709887668275350919497237200, 14984884258709887668275350919497237346⟩
  | _ => DI.zero
def i3JTab_e19 (j : Fin 20) : DI :=
  match j.1 with
  | 18 =>
    ⟨16168458744329032487571937008305712266, 16168458744329032487571937008305712391⟩
  | 19 =>
    ⟨5754222547878978150694655755966412576, 5754222547878978150694655755966412660⟩
  | _ => DI.zero
def i3JTabTree : LookupTree (Fin 20 → DI) :=
  .nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf i3JTab_e0) (.lf i3JTab_e1)) (.nd 3 (.lf i3JTab_e2) (.nd 4 (.lf
  i3JTab_e3) (.lf i3JTab_e4)))) (.nd 7 (.nd 6 (.lf i3JTab_e5) (.lf i3JTab_e6)) (.nd 8 (.lf
  i3JTab_e7) (.nd 9 (.lf i3JTab_e8) (.lf i3JTab_e9))))) (.nd 15 (.nd 12 (.nd 11 (.lf i3JTab_e10)
  (.lf i3JTab_e11)) (.nd 13 (.lf i3JTab_e12) (.nd 14 (.lf i3JTab_e13) (.lf i3JTab_e14)))) (.nd 17
  (.nd 16 (.lf i3JTab_e15) (.lf i3JTab_e16)) (.nd 18 (.lf i3JTab_e17) (.nd 19 (.lf i3JTab_e18)
  (.lf i3JTab_e19)))))
def i3JTab (k j : Fin 20) : DI := (i3JTabTree.get k.1) j

def i3HTab_e0 (j q : Fin 20) : DI :=
  match j.1 with
  | 0 =>
    match q.1 with
    | 0 => ⟨(-29984824), (-29984790)⟩
    | 6 => ⟨10813378, 10813412⟩
    | 7 => ⟨30831922, 30831978⟩
    | _ => DI.zero
  | 6 =>
    match q.1 with
    | 0 => ⟨10813378, 10813412⟩
    | 6 => ⟨(-9224302), (-9224282)⟩
    | 7 => ⟨(-15036858), (-15036852)⟩
    | _ => DI.zero
  | 7 =>
    match q.1 with
    | 0 => ⟨30831922, 30831978⟩
    | 6 => ⟨(-15036858), (-15036852)⟩
    | 7 => ⟨(-24261158), (-24261130)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e1 (j q : Fin 20) : DI :=
  match j.1 with
  | 1 =>
    match q.1 with
    | 1 => ⟨(-32727156), (-32727138)⟩
    | 10 => ⟨9145736, 9145742⟩
    | 11 => ⟨5299146, 5299152⟩
    | 12 => ⟨33554422, 33554444⟩
    | _ => DI.zero
  | 10 =>
    match q.1 with
    | 1 => ⟨9145736, 9145742⟩
    | 10 => ⟨208278, 208284⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 1 => ⟨5299146, 5299152⟩
    | 11 => ⟨208278, 208284⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 1 => ⟨33554422, 33554444⟩
    | 12 => ⟨(-33554438), (-33554426)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e2 (j q : Fin 20) : DI :=
  match j.1 with
  | 1 =>
    match q.1 with
    | 1 => ⟨(-32740204), (-32740188)⟩
    | 16 => ⟨10486334, 10486340⟩
    | 17 => ⟨33554420, 33554442⟩
    | _ => DI.zero
  | 16 =>
    match q.1 with
    | 1 => ⟨10486334, 10486340⟩
    | 16 => ⟨208278, 208284⟩
    | _ => DI.zero
  | 17 =>
    match q.1 with
    | 1 => ⟨33554420, 33554442⟩
    | 17 => ⟨(-33554438), (-33554426)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e3 (j q : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-6073578), (-6073564)⟩
    | 3 => ⟨(-13066874), (-13066868)⟩
    | 6 => ⟨4524558, 4524574⟩
    | 7 => ⟨4561226, 4561240⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-13066874), (-13066868)⟩
    | 3 => ⟨(-27341276), (-27341260)⟩
    | 6 => ⟨18424488, 18424500⟩
    | 7 => ⟨29188322, 29188342⟩
    | _ => DI.zero
  | 6 =>
    match q.1 with
    | 2 => ⟨4524558, 4524574⟩
    | 3 => ⟨18424488, 18424500⟩
    | 6 => ⟨(-2888254), (-2888244)⟩
    | 7 => ⟨(-9699898), (-9699894)⟩
    | _ => DI.zero
  | 7 =>
    match q.1 with
    | 2 => ⟨4561226, 4561240⟩
    | 3 => ⟨29188322, 29188342⟩
    | 6 => ⟨(-9699898), (-9699894)⟩
    | 7 => ⟨(-30486304), (-30486290)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e4 (j q : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-4491328), (-4491294)⟩
    | 3 => ⟨(-11540986), (-11540972)⟩
    | 8 => ⟨5487630, 5487666⟩
    | 9 => ⟨5819434, 5819480⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-11540986), (-11540972)⟩
    | 3 => ⟨(-28391774), (-28391734)⟩
    | 8 => ⟨23502410, 23502478⟩
    | 9 => ⟨24242110, 24242172⟩
    | _ => DI.zero
  | 8 =>
    match q.1 with
    | 2 => ⟨5487630, 5487666⟩
    | 3 => ⟨23502410, 23502478⟩
    | 8 => ⟨(-15334442), (-15334406)⟩
    | 9 => ⟨(-16487662), (-16487630)⟩
    | _ => DI.zero
  | 9 =>
    match q.1 with
    | 2 => ⟨5819434, 5819480⟩
    | 3 => ⟨24242110, 24242172⟩
    | 8 => ⟨(-16487662), (-16487630)⟩
    | 9 => ⟨(-17342180), (-17342144)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e5 (j q : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-1608950), (-1608938)⟩
    | 3 => ⟨(-7523724), (-7523720)⟩
    | 13 => ⟨2669172, 2669174⟩
    | 14 => ⟨2540820, 2540832⟩
    | 15 => ⟨12180134, 12180144⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-7523724), (-7523720)⟩
    | 3 => ⟨(-31169152), (-31169136)⟩
    | 13 => ⟨8438576, 8438582⟩
    | 14 => ⟨5069084, 5069094⟩
    | 15 => ⟨31201284, 31201302⟩
    | _ => DI.zero
  | 13 =>
    match q.1 with
    | 2 => ⟨2669172, 2669174⟩
    | 3 => ⟨8438576, 8438582⟩
    | 13 => ⟨179882, 179890⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 2 => ⟨2540820, 2540832⟩
    | 3 => ⟨5069084, 5069094⟩
    | 14 => ⟨(-2888254), (-2888244)⟩
    | 15 => ⟨(-9699898), (-9699894)⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 2 => ⟨12180134, 12180144⟩
    | 3 => ⟨31201284, 31201302⟩
    | 14 => ⟨(-9699898), (-9699894)⟩
    | 15 => ⟨(-30486304), (-30486290)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e6 (j q : Fin 20) : DI :=
  match j.1 with
  | 2 =>
    match q.1 with
    | 2 => ⟨(-612848), (-612834)⟩
    | 3 => ⟨(-5179020), (-5179016)⟩
    | 16 => ⟨1770894, 1770908⟩
    | 17 => ⟨15109686, 15109696⟩
    | _ => DI.zero
  | 3 =>
    match q.1 with
    | 2 => ⟨(-5179020), (-5179016)⟩
    | 3 => ⟨(-32740204), (-32740188)⟩
    | 16 => ⟨(-59426), (-59414)⟩
    | 17 => ⟨31973854, 31973878⟩
    | _ => DI.zero
  | 16 =>
    match q.1 with
    | 2 => ⟨1770894, 1770908⟩
    | 3 => ⟨(-59426), (-59414)⟩
    | 16 => ⟨(-2888254), (-2888244)⟩
    | 17 => ⟨(-9699898), (-9699894)⟩
    | _ => DI.zero
  | 17 =>
    match q.1 with
    | 2 => ⟨15109686, 15109696⟩
    | 3 => ⟨31973854, 31973878⟩
    | 16 => ⟨(-9699898), (-9699894)⟩
    | 17 => ⟨(-30486304), (-30486290)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e7 (j q : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    match q.1 with
    | 4 => ⟨(-23757636), (-23757586)⟩
    | 5 => ⟨(-14662736), (-14662700)⟩
    | 10 => ⟨342492, 342522⟩
    | 11 => ⟨(-7868), (-7836)⟩
    | 12 => ⟨30066812, 30066896⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 4 => ⟨(-14662736), (-14662700)⟩
    | 5 => ⟨(-8763110), (-8763072)⟩
    | 10 => ⟨62596, 62626⟩
    | 11 => ⟨191416, 191452⟩
    | 12 => ⟨18256736, 18256800⟩
    | _ => DI.zero
  | 10 =>
    match q.1 with
    | 4 => ⟨342492, 342522⟩
    | 5 => ⟨62596, 62626⟩
    | 10 => ⟨(-2184356), (-2184320)⟩
    | 11 => ⟨(-1411786), (-1411782)⟩
    | 12 => ⟨(-8546438), (-8546428)⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 4 => ⟨(-7868), (-7836)⟩
    | 5 => ⟨191416, 191452⟩
    | 10 => ⟨(-1411786), (-1411782)⟩
    | 11 => ⟨(-625718), (-625682)⟩
    | 12 => ⟨(-5044378), (-5044366)⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 4 => ⟨30066812, 30066896⟩
    | 5 => ⟨18256736, 18256800⟩
    | 10 => ⟨(-8546438), (-8546428)⟩
    | 11 => ⟨(-5044378), (-5044366)⟩
    | 12 => ⟨(-30329260), (-30329212)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e8 (j q : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    match q.1 with
    | 4 => ⟨(-20024292), (-20024252)⟩
    | 5 => ⟨(-16420174), (-16420140)⟩
    | 13 => ⟨707376, 707406⟩
    | 14 => ⟨9164568, 9164604⟩
    | 15 => ⟨30891452, 30891532⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 4 => ⟨(-16420174), (-16420140)⟩
    | 5 => ⟨(-13138538), (-13138498)⟩
    | 13 => ⟨(-1102380), (-1102352)⟩
    | 14 => ⟨4953610, 4953658⟩
    | 15 => ⟨13788760, 13788826⟩
    | _ => DI.zero
  | 13 =>
    match q.1 with
    | 4 => ⟨707376, 707406⟩
    | 5 => ⟨(-1102380), (-1102352)⟩
    | 13 => ⟨(-2184356), (-2184320)⟩
    | 14 => ⟨(-1411786), (-1411782)⟩
    | 15 => ⟨(-8546438), (-8546428)⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 4 => ⟨9164568, 9164604⟩
    | 5 => ⟨4953610, 4953658⟩
    | 13 => ⟨(-1411786), (-1411782)⟩
    | 14 => ⟨(-625718), (-625682)⟩
    | 15 => ⟨(-5044378), (-5044366)⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 4 => ⟨30891452, 30891532⟩
    | 5 => ⟨13788760, 13788826⟩
    | 13 => ⟨(-8546438), (-8546428)⟩
    | 14 => ⟨(-5044378), (-5044366)⟩
    | 15 => ⟨(-30329260), (-30329212)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e9 (j q : Fin 20) : DI :=
  match j.1 with
  | 4 =>
    match q.1 with
    | 4 => ⟨(-27993152), (-27993112)⟩
    | 5 => ⟨(-12283516), (-12283486)⟩
    | 18 => ⟨26346800, 26346872⟩
    | 19 => ⟨7455902, 7455934⟩
    | _ => DI.zero
  | 5 =>
    match q.1 with
    | 4 => ⟨(-12283516), (-12283486)⟩
    | 5 => ⟨(-5137904), (-5137872)⟩
    | 18 => ⟨21158678, 21158734⟩
    | 19 => ⟨5842734, 5842764⟩
    | _ => DI.zero
  | 18 =>
    match q.1 with
    | 4 => ⟨26346800, 26346872⟩
    | 5 => ⟨21158678, 21158734⟩
    | 18 => ⟨(-30329260), (-30329212)⟩
    | 19 => ⟨(-8546438), (-8546428)⟩
    | _ => DI.zero
  | 19 =>
    match q.1 with
    | 4 => ⟨7455902, 7455934⟩
    | 5 => ⟨5842734, 5842764⟩
    | 18 => ⟨(-8546438), (-8546428)⟩
    | 19 => ⟨(-2184356), (-2184320)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e10 (j q : Fin 20) : DI :=
  match j.1 with
  | 6 =>
    match q.1 with
    | 6 => ⟨(-4491328), (-4491294)⟩
    | 7 => ⟨(-11540986), (-11540972)⟩
    | 8 => ⟨12447550, 12447588⟩
    | 9 => ⟨11052720, 11052770⟩
    | _ => DI.zero
  | 7 =>
    match q.1 with
    | 6 => ⟨(-11540986), (-11540972)⟩
    | 7 => ⟨(-28391774), (-28391734)⟩
    | 8 => ⟨23617170, 23617232⟩
    | 9 => ⟨19334706, 19334762⟩
    | _ => DI.zero
  | 8 =>
    match q.1 with
    | 6 => ⟨12447550, 12447588⟩
    | 7 => ⟨23617170, 23617232⟩
    | 8 => ⟨(-11906752), (-11906714)⟩
    | 9 => ⟨(-16096402), (-16096370)⟩
    | _ => DI.zero
  | 9 =>
    match q.1 with
    | 6 => ⟨11052720, 11052770⟩
    | 7 => ⟨19334706, 19334762⟩
    | 8 => ⟨(-16096402), (-16096370)⟩
    | 9 => ⟨(-21368532), (-21368494)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e11 (j q : Fin 20) : DI :=
  match j.1 with
  | 6 =>
    match q.1 with
    | 6 => ⟨(-7590090), (-7589956)⟩
    | 7 => ⟨(-5100862), (-5100722)⟩
    | _ => DI.zero
  | 7 =>
    match q.1 with
    | 6 => ⟨(-5100862), (-5100722)⟩
    | 7 => ⟨9975596, 9975832⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e12 (j q : Fin 20) : DI :=
  match j.1 with
  | 8 =>
    match q.1 with
    | 8 => ⟨(-20024292), (-20024252)⟩
    | 9 => ⟨(-16420174), (-16420140)⟩
    | 13 => ⟨3023794, 3023820⟩
    | 14 => ⟨1007006, 1007042⟩
    | 15 => ⟨21030272, 21030342⟩
    | _ => DI.zero
  | 9 =>
    match q.1 with
    | 8 => ⟨(-16420174), (-16420140)⟩
    | 9 => ⟨(-13138538), (-13138498)⟩
    | 13 => ⟨3763670, 3763698⟩
    | 14 => ⟨3549898, 3549944⟩
    | 15 => ⟨27628652, 27628714⟩
    | _ => DI.zero
  | 13 =>
    match q.1 with
    | 8 => ⟨3023794, 3023820⟩
    | 9 => ⟨3763670, 3763698⟩
    | 13 => ⟨(-327832), (-327802)⟩
    | 14 => ⟨(-1526318), (-1526314)⟩
    | 15 => ⟨(-3777584), (-3777576)⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 8 => ⟨1007006, 1007042⟩
    | 9 => ⟨3549898, 3549944⟩
    | 13 => ⟨(-1526318), (-1526314)⟩
    | 14 => ⟨(-4491328), (-4491294)⟩
    | 15 => ⟨(-11540986), (-11540972)⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 8 => ⟨21030272, 21030342⟩
    | 9 => ⟨27628652, 27628714⟩
    | 13 => ⟨(-3777584), (-3777576)⟩
    | 14 => ⟨(-11540986), (-11540972)⟩
    | 15 => ⟨(-28391774), (-28391734)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e13 (j q : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    match q.1 with
    | 10 => ⟨(-384708), (-384696)⟩
    | 11 => ⟨(-1023576), (-1023574)⟩
    | 12 => ⟨(-4267092), (-4267088)⟩
    | 13 => ⟨801404, 801420⟩
    | 14 => ⟨1767082, 1767088⟩
    | 15 => ⟨4442410, 4442420⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 10 => ⟨(-1023576), (-1023574)⟩
    | 11 => ⟨(-1608950), (-1608938)⟩
    | 12 => ⟨(-7523724), (-7523720)⟩
    | 13 => ⟨(-362400), (-362396)⟩
    | 14 => ⟨814366, 814382⟩
    | 15 => ⟨(-2602226), (-2602216)⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 10 => ⟨(-4267092), (-4267088)⟩
    | 11 => ⟨(-7523724), (-7523720)⟩
    | 12 => ⟨(-31169152), (-31169136)⟩
    | 13 => ⟨4337674, 4337684⟩
    | 14 => ⟨12865714, 12865724⟩
    | 15 => ⟨32342208, 32342234⟩
    | _ => DI.zero
  | 13 =>
    match q.1 with
    | 10 => ⟨801404, 801420⟩
    | 11 => ⟨(-362400), (-362396)⟩
    | 12 => ⟨4337674, 4337684⟩
    | 13 => ⟨(-411436), (-411420)⟩
    | 14 => ⟨(-358864), (-358860)⟩
    | 15 => ⟨(-4516476), (-4516472)⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 10 => ⟨1767082, 1767088⟩
    | 11 => ⟨814366, 814382⟩
    | 12 => ⟨12865714, 12865724⟩
    | 13 => ⟨(-358864), (-358860)⟩
    | 14 => ⟨(-8), 6⟩
    | 15 => ⟨(-2616900), (-2616896)⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 10 => ⟨4442410, 4442420⟩
    | 11 => ⟨(-2602226), (-2602216)⟩
    | 12 => ⟨32342208, 32342234⟩
    | 13 => ⟨(-4516476), (-4516472)⟩
    | 14 => ⟨(-2616900), (-2616896)⟩
    | 15 => ⟨(-32727156), (-32727138)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e14 (j q : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    match q.1 with
    | 10 => ⟨201390, 201400⟩
    | 16 => ⟨1420282, 1420286⟩
    | 17 => ⟨9033838, 9033844⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 11 => ⟨(-612848), (-612834)⟩
    | 12 => ⟨(-5179020), (-5179016)⟩
    | 16 => ⟨616092, 616104⟩
    | 17 => ⟨55802, 55812⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 11 => ⟨(-5179020), (-5179016)⟩
    | 12 => ⟨(-32740204), (-32740188)⟩
    | 16 => ⟨7739850, 7739862⟩
    | 17 => ⟨33142954, 33142978⟩
    | _ => DI.zero
  | 16 =>
    match q.1 with
    | 10 => ⟨1420282, 1420286⟩
    | 11 => ⟨616092, 616104⟩
    | 12 => ⟨7739850, 7739862⟩
    | 16 => ⟨(-8), 6⟩
    | 17 => ⟨(-2616900), (-2616896)⟩
    | _ => DI.zero
  | 17 =>
    match q.1 with
    | 10 => ⟨9033838, 9033844⟩
    | 11 => ⟨55802, 55812⟩
    | 12 => ⟨33142954, 33142978⟩
    | 16 => ⟨(-2616900), (-2616896)⟩
    | 17 => ⟨(-32727156), (-32727138)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e15 (j q : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    match q.1 with
    | 10 => ⟨831684, 831748⟩
    | 11 => ⟨2870888, 2870904⟩
    | 12 => ⟨(-12), 12⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 10 => ⟨2870888, 2870904⟩
    | 11 => ⟨(-36), 28⟩
    | 12 => ⟨20935168, 20935192⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 10 => ⟨(-12), 12⟩
    | 11 => ⟨20935168, 20935192⟩
    | 12 => ⟨831672, 831760⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e16 (j q : Fin 20) : DI :=
  match j.1 with
  | 10 =>
    match q.1 with
    | 10 => ⟨(-2248310), (-2248296)⟩
    | 12 => ⟨(-8775726), (-8775722)⟩
    | 18 => ⟨(-194414), (-194404)⟩
    | 19 => ⟨1444150, 1444166⟩
    | _ => DI.zero
  | 11 =>
    match q.1 with
    | 11 => ⟨211700, 211710⟩
    | 18 => ⟨5102722, 5102728⟩
    | 19 => ⟨1430392, 1430396⟩
    | _ => DI.zero
  | 12 =>
    match q.1 with
    | 10 => ⟨(-8775726), (-8775722)⟩
    | 12 => ⟨(-31094432), (-31094416)⟩
    | 18 => ⟨32320072, 32320092⟩
    | 19 => ⟨13598912, 13598924⟩
    | _ => DI.zero
  | 18 =>
    match q.1 with
    | 10 => ⟨(-194414), (-194404)⟩
    | 11 => ⟨5102722, 5102728⟩
    | 12 => ⟨32320072, 32320092⟩
    | 18 => ⟨(-32727156), (-32727138)⟩
    | 19 => ⟨(-4516476), (-4516472)⟩
    | _ => DI.zero
  | 19 =>
    match q.1 with
    | 10 => ⟨1444150, 1444166⟩
    | 11 => ⟨1430392, 1430396⟩
    | 12 => ⟨13598912, 13598924⟩
    | 18 => ⟨(-4516476), (-4516472)⟩
    | 19 => ⟨(-411436), (-411420)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e17 (j q : Fin 20) : DI :=
  match j.1 with
  | 13 =>
    match q.1 with
    | 13 => ⟨201390, 201400⟩
    | 16 => ⟨1375036, 1375040⟩
    | 17 => ⟨8746042, 8746048⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 14 => ⟨(-612848), (-612834)⟩
    | 15 => ⟨(-5179020), (-5179016)⟩
    | 16 => ⟨1410812, 1410826⟩
    | 17 => ⟨10367434, 10367446⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 14 => ⟨(-5179020), (-5179016)⟩
    | 15 => ⟨(-32740204), (-32740188)⟩
    | 16 => ⟨2396616, 2396628⟩
    | 17 => ⟨32342188, 32342212⟩
    | _ => DI.zero
  | 16 =>
    match q.1 with
    | 13 => ⟨1375036, 1375040⟩
    | 14 => ⟨1410812, 1410826⟩
    | 15 => ⟨2396616, 2396628⟩
    | 16 => ⟨(-1608950), (-1608938)⟩
    | 17 => ⟨(-7523724), (-7523720)⟩
    | _ => DI.zero
  | 17 =>
    match q.1 with
    | 13 => ⟨8746042, 8746048⟩
    | 14 => ⟨10367434, 10367446⟩
    | 15 => ⟨32342188, 32342212⟩
    | 16 => ⟨(-7523724), (-7523720)⟩
    | 17 => ⟨(-31169152), (-31169136)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e18 (j q : Fin 20) : DI :=
  match j.1 with
  | 13 =>
    match q.1 with
    | 13 => ⟨(-6144462), (-6144336)⟩
    | 14 => ⟨(-6780548), (-6780434)⟩
    | 15 => ⟨(-14227328), (-14227182)⟩
    | _ => DI.zero
  | 14 =>
    match q.1 with
    | 13 => ⟨(-6780548), (-6780432)⟩
    | 14 => ⟨(-4951778), (-4951644)⟩
    | 15 => ⟨(-7838496), (-7838340)⟩
    | _ => DI.zero
  | 15 =>
    match q.1 with
    | 13 => ⟨(-14227328), (-14227182)⟩
    | 14 => ⟨(-7838496), (-7838340)⟩
    | 15 => ⟨12662556, 12662816⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTab_e19 (j q : Fin 20) : DI :=
  match j.1 with
  | 18 =>
    match q.1 with
    | 18 => ⟨13170996, 13171216⟩
    | 19 => ⟨(-13819470), (-13819338)⟩
    | _ => DI.zero
  | 19 =>
    match q.1 with
    | 18 => ⟨(-13819470), (-13819338)⟩
    | 19 => ⟨(-11265830), (-11265712)⟩
    | _ => DI.zero
  | _ => DI.zero
def i3HTabTree : LookupTree (Fin 20 → Fin 20 → DI) :=
  .nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf i3HTab_e0) (.lf i3HTab_e1)) (.nd 3 (.lf i3HTab_e2) (.nd 4 (.lf
  i3HTab_e3) (.lf i3HTab_e4)))) (.nd 7 (.nd 6 (.lf i3HTab_e5) (.lf i3HTab_e6)) (.nd 8 (.lf
  i3HTab_e7) (.nd 9 (.lf i3HTab_e8) (.lf i3HTab_e9))))) (.nd 15 (.nd 12 (.nd 11 (.lf i3HTab_e10)
  (.lf i3HTab_e11)) (.nd 13 (.lf i3HTab_e12) (.nd 14 (.lf i3HTab_e13) (.lf i3HTab_e14)))) (.nd 17
  (.nd 16 (.lf i3HTab_e15) (.lf i3HTab_e16)) (.nd 18 (.lf i3HTab_e17) (.nd 19 (.lf i3HTab_e18)
  (.lf i3HTab_e19)))))
def i3HTab (k j q : Fin 20) : DI := (i3HTabTree.get k.1) j q

def i3VertGeoTree_c0 : LookupTree Vec3DI :=
  .nd 40 (.nd 20 (.nd 10 (.nd 5 (.nd 2 (.nd 1 (.lf (⟨0, 0⟩,⟨2260318327, 2260318329⟩,⟨3657271877,
  3657271882⟩)) (.lf (⟨(-3), 2⟩,⟨(-2260318331), (-2260318323)⟩,⟨3657271876, 3657271882⟩))) (.nd 3
  (.lf (⟨(-3), 3⟩,⟨2260318325, 2260318330⟩,⟨(-3657271883), (-3657271875)⟩)) (.nd 4 (.lf (⟨0,
  0⟩,⟨(-2260318329), (-2260318327)⟩,⟨(-3657271882), (-3657271877)⟩)) (.lf (⟨2260318327,
  2260318329⟩,⟨3657271877, 3657271882⟩,⟨0, 0⟩))))) (.nd 7 (.nd 6 (.lf (⟨(-2260318329),
  (-2260318327)⟩,⟨3657271877, 3657271882⟩,⟨0, 0⟩)) (.lf (⟨2260318325, 2260318330⟩,⟨(-3657271883),
  (-3657271875)⟩,⟨(-3), 3⟩))) (.nd 8 (.lf (⟨(-2260318330), (-2260318325)⟩,⟨(-3657271883),
  (-3657271875)⟩,⟨(-3), 3⟩)) (.nd 9 (.lf (⟨3657271875, 3657271883⟩,⟨(-3), 3⟩,⟨2260318325,
  2260318330⟩)) (.lf (⟨(-3657271883), (-3657271875)⟩,⟨(-3), 3⟩,⟨2260318325, 2260318330⟩)))))) (.nd
  15 (.nd 12 (.nd 11 (.lf (⟨3657271877, 3657271882⟩,⟨0, 0⟩,⟨(-2260318329), (-2260318327)⟩)) (.lf
  (⟨(-3657271882), (-3657271877)⟩,⟨0, 0⟩,⟨(-2260318329), (-2260318327)⟩))) (.nd 13 (.lf (⟨0,
  0⟩,⟨0, 0⟩,⟨4308276664, 4308276667⟩)) (.nd 14 (.lf (⟨2154138332, 2154138334⟩,⟨(-1331330707),
  (-1331330704)⟩,⟨3485469036, 3485469041⟩)) (.lf (⟨2154138332, 2154138334⟩,⟨1331330704,
  1331330707⟩,⟨3485469036, 3485469041⟩))))) (.nd 17 (.nd 16 (.lf (⟨(-2154138334),
  (-2154138332)⟩,⟨1331330704, 1331330707⟩,⟨3485469036, 3485469041⟩)) (.lf (⟨(-2154138334),
  (-2154138332)⟩,⟨(-1331330707), (-1331330704)⟩,⟨3485469036, 3485469041⟩))) (.nd 18 (.lf
  (⟨1331330704, 1331330707⟩,⟨3485469036, 3485469041⟩,⟨2154138332, 2154138334⟩)) (.nd 19 (.lf (⟨0,
  0⟩,⟨4308276664, 4308276667⟩,⟨0, 0⟩)) (.lf (⟨(-1331330707), (-1331330704)⟩,⟨3485469036,
  3485469041⟩,⟨2154138332, 2154138334⟩))))))) (.nd 30 (.nd 25 (.nd 22 (.nd 21 (.lf (⟨3485469036,
  3485469041⟩,⟨2154138332, 2154138334⟩,⟨1331330704, 1331330707⟩)) (.lf (⟨(-3485469041),
  (-3485469036)⟩,⟨2154138332, 2154138334⟩,⟨1331330704, 1331330707⟩))) (.nd 23 (.lf
  (⟨(-1331330707), (-1331330704)⟩,⟨(-3485469041), (-3485469036)⟩,⟨2154138332, 2154138334⟩)) (.nd
  24 (.lf (⟨0, 0⟩,⟨(-4308276667), (-4308276664)⟩,⟨0, 0⟩)) (.lf (⟨1331330704,
  1331330707⟩,⟨(-3485469041), (-3485469036)⟩,⟨2154138332, 2154138334⟩))))) (.nd 27 (.nd 26 (.lf
  (⟨3485469036, 3485469041⟩,⟨(-2154138334), (-2154138332)⟩,⟨1331330704, 1331330707⟩)) (.lf
  (⟨(-3485469041), (-3485469036)⟩,⟨(-2154138334), (-2154138332)⟩,⟨1331330704, 1331330707⟩))) (.nd
  28 (.lf (⟨2154138332, 2154138334⟩,⟨1331330704, 1331330707⟩,⟨(-3485469041), (-3485469036)⟩)) (.nd
  29 (.lf (⟨2154138332, 2154138334⟩,⟨(-1331330707), (-1331330704)⟩,⟨(-3485469041),
  (-3485469036)⟩)) (.lf (⟨0, 0⟩,⟨0, 0⟩,⟨(-4308276667), (-4308276664)⟩)))))) (.nd 35 (.nd 32 (.nd
  31 (.lf (⟨(-2154138334), (-2154138332)⟩,⟨(-1331330707), (-1331330704)⟩,⟨(-3485469041),
  (-3485469036)⟩)) (.lf (⟨(-2154138334), (-2154138332)⟩,⟨1331330704, 1331330707⟩,⟨(-3485469041),
  (-3485469036)⟩))) (.nd 33 (.lf (⟨(-1331330707), (-1331330704)⟩,⟨3485469036,
  3485469041⟩,⟨(-2154138334), (-2154138332)⟩)) (.nd 34 (.lf (⟨1331330704, 1331330707⟩,⟨3485469036,
  3485469041⟩,⟨(-2154138334), (-2154138332)⟩)) (.lf (⟨3485469036, 3485469041⟩,⟨2154138332,
  2154138334⟩,⟨(-1331330707), (-1331330704)⟩))))) (.nd 37 (.nd 36 (.lf (⟨(-3485469041),
  (-3485469036)⟩,⟨2154138332, 2154138334⟩,⟨(-1331330707), (-1331330704)⟩)) (.lf (⟨1331330704,
  1331330707⟩,⟨(-3485469041), (-3485469036)⟩,⟨(-2154138334), (-2154138332)⟩))) (.nd 38 (.lf
  (⟨(-1331330707), (-1331330704)⟩,⟨(-3485469041), (-3485469036)⟩,⟨(-2154138334), (-2154138332)⟩))
  (.nd 39 (.lf (⟨3485469036, 3485469041⟩,⟨(-2154138334), (-2154138332)⟩,⟨(-1331330707),
  (-1331330704)⟩)) (.lf (⟨(-3485469041), (-3485469036)⟩,⟨(-2154138334),
  (-2154138332)⟩,⟨(-1331330707), (-1331330704)⟩)))))))) (.nd 60 (.nd 50 (.nd 45 (.nd 42 (.nd 41
  (.lf (⟨4308276664, 4308276667⟩,⟨0, 0⟩,⟨0, 0⟩)) (.lf (⟨(-4308276667), (-4308276664)⟩,⟨0, 0⟩,⟨0,
  0⟩))) (.nd 43 (.lf (⟨0, 0⟩,⟨1298739790, 1298739793⟩,⟨4105960657, 4105960660⟩)) (.nd 44 (.lf
  (⟨1146721322, 1146721327⟩,⟨676830850, 676830857⟩,⟨4097290724, 4097290731⟩)) (.lf (⟨1002277764,
  1002277769⟩,⟨1918181515, 1918181520⟩,⟨3723124615, 3723124621⟩))))) (.nd 47 (.nd 46 (.lf
  (⟨1002277764, 1002277769⟩,⟨(-1918181520), (-1918181515)⟩,⟨3723124615, 3723124621⟩)) (.lf
  (⟨1146721322, 1146721327⟩,⟨(-676830857), (-676830850)⟩,⟨4097290724, 4097290731⟩))) (.nd 48 (.lf
  (⟨0, 0⟩,⟨(-1298739793), (-1298739790)⟩,⟨4105960657, 4105960660⟩)) (.nd 49 (.lf (⟨3103682889,
  3103682894⟩,⟨619441723, 619441728⟩,⟨2920459281, 2920459287⟩)) (.lf (⟨2241856648, 2241856651⟩,⟨0,
  0⟩,⟨3678986254, 3678986257⟩)))))) (.nd 55 (.nd 52 (.nd 51 (.lf (⟨3103682889,
  3103682894⟩,⟨(-619441728), (-619441723)⟩,⟨2920459281, 2920459287⟩)) (.lf (⟨(-1002277769),
  (-1002277764)⟩,⟨1918181515, 1918181520⟩,⟨3723124615, 3723124621⟩))) (.nd 53 (.lf
  (⟨(-1146721327), (-1146721322)⟩,⟨676830850, 676830857⟩,⟨4097290724, 4097290731⟩)) (.nd 54 (.lf
  (⟨(-3103682894), (-3103682889)⟩,⟨(-619441728), (-619441723)⟩,⟨2920459281, 2920459287⟩)) (.lf
  (⟨(-2241856651), (-2241856648)⟩,⟨0, 0⟩,⟨3678986254, 3678986257⟩))))) (.nd 57 (.nd 56 (.lf
  (⟨(-3103682894), (-3103682889)⟩,⟨619441723, 619441728⟩,⟨2920459281, 2920459287⟩)) (.lf
  (⟨(-1146721327), (-1146721322)⟩,⟨(-676830857), (-676830850)⟩,⟨4097290724, 4097290731⟩))) (.nd 58
  (.lf (⟨(-1002277769), (-1002277764)⟩,⟨(-1918181520), (-1918181515)⟩,⟨3723124615, 3723124621⟩))
  (.nd 59 (.lf (⟨619441723, 619441728⟩,⟨2920459281, 2920459287⟩,⟨3103682889, 3103682894⟩)) (.lf
  (⟨0, 0⟩,⟨3678986254, 3678986257⟩,⟨2241856648, 2241856651⟩))))))) (.nd 70 (.nd 65 (.nd 62 (.nd 61
  (.lf (⟨(-619441728), (-619441723)⟩,⟨2920459281, 2920459287⟩,⟨3103682889, 3103682894⟩)) (.lf
  (⟨1298739790, 1298739793⟩,⟨4105960657, 4105960660⟩,⟨0, 0⟩))) (.nd 63 (.lf (⟨676830850,
  676830857⟩,⟨4097290724, 4097290731⟩,⟨1146721322, 1146721327⟩)) (.nd 64 (.lf (⟨1918181515,
  1918181520⟩,⟨3723124615, 3723124621⟩,⟨1002277764, 1002277769⟩)) (.lf (⟨(-1918181520),
  (-1918181515)⟩,⟨3723124615, 3723124621⟩,⟨1002277764, 1002277769⟩))))) (.nd 67 (.nd 66 (.lf
  (⟨(-676830857), (-676830850)⟩,⟨4097290724, 4097290731⟩,⟨1146721322, 1146721327⟩)) (.lf
  (⟨(-1298739793), (-1298739790)⟩,⟨4105960657, 4105960660⟩,⟨0, 0⟩))) (.nd 68 (.lf (⟨1855434074,
  1855434081⟩,⟨2532264929, 2532264934⟩,⟨2950569399, 2950569406⟩)) (.nd 69 (.lf (⟨3723124615,
  3723124621⟩,⟨1002277764, 1002277769⟩,⟨1918181515, 1918181520⟩)) (.lf (⟨2950569399,
  2950569406⟩,⟨1855434074, 1855434081⟩,⟨2532264929, 2532264934⟩)))))) (.nd 75 (.nd 72 (.nd 71 (.lf
  (⟨2532264929, 2532264934⟩,⟨2950569399, 2950569406⟩,⟨1855434074, 1855434081⟩)) (.lf (⟨2920459281,
  2920459287⟩,⟨3103682889, 3103682894⟩,⟨619441723, 619441728⟩))) (.nd 73 (.lf (⟨(-1855434081),
  (-1855434074)⟩,⟨2532264929, 2532264934⟩,⟨2950569399, 2950569406⟩)) (.nd 74 (.lf (⟨(-2920459287),
  (-2920459281)⟩,⟨3103682889, 3103682894⟩,⟨619441723, 619441728⟩)) (.lf (⟨(-2532264934),
  (-2532264929)⟩,⟨2950569399, 2950569406⟩,⟨1855434074, 1855434081⟩))))) (.nd 77 (.nd 76 (.lf
  (⟨(-2950569406), (-2950569399)⟩,⟨1855434074, 1855434081⟩,⟨2532264929, 2532264934⟩)) (.lf
  (⟨(-3723124621), (-3723124615)⟩,⟨1002277764, 1002277769⟩,⟨1918181515, 1918181520⟩))) (.nd 78
  (.lf (⟨(-619441728), (-619441723)⟩,⟨(-2920459287), (-2920459281)⟩,⟨3103682889, 3103682894⟩))
  (.nd 79 (.lf (⟨0, 0⟩,⟨(-3678986257), (-3678986254)⟩,⟨2241856648, 2241856651⟩)) (.lf (⟨619441723,
  619441728⟩,⟨(-2920459287), (-2920459281)⟩,⟨3103682889, 3103682894⟩))))))))
def i3VertGeoTree_c1 : LookupTree Vec3DI :=
  .nd 120 (.nd 100 (.nd 90 (.nd 85 (.nd 82 (.nd 81 (.lf (⟨(-1298739793),
  (-1298739790)⟩,⟨(-4105960660), (-4105960657)⟩,⟨0, 0⟩)) (.lf (⟨(-676830857),
  (-676830850)⟩,⟨(-4097290731), (-4097290724)⟩,⟨1146721322, 1146721327⟩))) (.nd 83 (.lf
  (⟨(-1918181520), (-1918181515)⟩,⟨(-3723124621), (-3723124615)⟩,⟨1002277764, 1002277769⟩)) (.nd
  84 (.lf (⟨1918181515, 1918181520⟩,⟨(-3723124621), (-3723124615)⟩,⟨1002277764, 1002277769⟩)) (.lf
  (⟨676830850, 676830857⟩,⟨(-4097290731), (-4097290724)⟩,⟨1146721322, 1146721327⟩))))) (.nd 87
  (.nd 86 (.lf (⟨1298739790, 1298739793⟩,⟨(-4105960660), (-4105960657)⟩,⟨0, 0⟩)) (.lf
  (⟨1855434074, 1855434081⟩,⟨(-2532264934), (-2532264929)⟩,⟨2950569399, 2950569406⟩))) (.nd 88
  (.lf (⟨2920459281, 2920459287⟩,⟨(-3103682894), (-3103682889)⟩,⟨619441723, 619441728⟩)) (.nd 89
  (.lf (⟨2532264929, 2532264934⟩,⟨(-2950569406), (-2950569399)⟩,⟨1855434074, 1855434081⟩)) (.lf
  (⟨2950569399, 2950569406⟩,⟨(-1855434081), (-1855434074)⟩,⟨2532264929, 2532264934⟩)))))) (.nd 95
  (.nd 92 (.nd 91 (.lf (⟨3723124615, 3723124621⟩,⟨(-1002277769), (-1002277764)⟩,⟨1918181515,
  1918181520⟩)) (.lf (⟨(-1855434081), (-1855434074)⟩,⟨(-2532264934), (-2532264929)⟩,⟨2950569399,
  2950569406⟩))) (.nd 93 (.lf (⟨(-3723124621), (-3723124615)⟩,⟨(-1002277769),
  (-1002277764)⟩,⟨1918181515, 1918181520⟩)) (.nd 94 (.lf (⟨(-2950569406),
  (-2950569399)⟩,⟨(-1855434081), (-1855434074)⟩,⟨2532264929, 2532264934⟩)) (.lf (⟨(-2532264934),
  (-2532264929)⟩,⟨(-2950569406), (-2950569399)⟩,⟨1855434074, 1855434081⟩))))) (.nd 97 (.nd 96 (.lf
  (⟨(-2920459287), (-2920459281)⟩,⟨(-3103682894), (-3103682889)⟩,⟨619441723, 619441728⟩)) (.lf
  (⟨1002277764, 1002277769⟩,⟨1918181515, 1918181520⟩,⟨(-3723124621), (-3723124615)⟩))) (.nd 98
  (.lf (⟨1146721322, 1146721327⟩,⟨676830850, 676830857⟩,⟨(-4097290731), (-4097290724)⟩)) (.nd 99
  (.lf (⟨0, 0⟩,⟨1298739790, 1298739793⟩,⟨(-4105960660), (-4105960657)⟩)) (.lf (⟨3103682889,
  3103682894⟩,⟨(-619441728), (-619441723)⟩,⟨(-2920459287), (-2920459281)⟩))))))) (.nd 110 (.nd 105
  (.nd 102 (.nd 101 (.lf (⟨2241856648, 2241856651⟩,⟨0, 0⟩,⟨(-3678986257), (-3678986254)⟩)) (.lf
  (⟨3103682889, 3103682894⟩,⟨619441723, 619441728⟩,⟨(-2920459287), (-2920459281)⟩))) (.nd 103 (.lf
  (⟨0, 0⟩,⟨(-1298739793), (-1298739790)⟩,⟨(-4105960660), (-4105960657)⟩)) (.nd 104 (.lf
  (⟨1146721322, 1146721327⟩,⟨(-676830857), (-676830850)⟩,⟨(-4097290731), (-4097290724)⟩)) (.lf
  (⟨1002277764, 1002277769⟩,⟨(-1918181520), (-1918181515)⟩,⟨(-3723124621), (-3723124615)⟩)))))
  (.nd 107 (.nd 106 (.lf (⟨(-1146721327), (-1146721322)⟩,⟨676830850, 676830857⟩,⟨(-4097290731),
  (-4097290724)⟩)) (.lf (⟨(-1002277769), (-1002277764)⟩,⟨1918181515, 1918181520⟩,⟨(-3723124621),
  (-3723124615)⟩))) (.nd 108 (.lf (⟨(-1002277769), (-1002277764)⟩,⟨(-1918181520),
  (-1918181515)⟩,⟨(-3723124621), (-3723124615)⟩)) (.nd 109 (.lf (⟨(-1146721327),
  (-1146721322)⟩,⟨(-676830857), (-676830850)⟩,⟨(-4097290731), (-4097290724)⟩)) (.lf
  (⟨(-3103682894), (-3103682889)⟩,⟨619441723, 619441728⟩,⟨(-2920459287), (-2920459281)⟩)))))) (.nd
  115 (.nd 112 (.nd 111 (.lf (⟨(-2241856651), (-2241856648)⟩,⟨0, 0⟩,⟨(-3678986257),
  (-3678986254)⟩)) (.lf (⟨(-3103682894), (-3103682889)⟩,⟨(-619441728),
  (-619441723)⟩,⟨(-2920459287), (-2920459281)⟩))) (.nd 113 (.lf (⟨(-619441728),
  (-619441723)⟩,⟨2920459281, 2920459287⟩,⟨(-3103682894), (-3103682889)⟩)) (.nd 114 (.lf (⟨0,
  0⟩,⟨3678986254, 3678986257⟩,⟨(-2241856651), (-2241856648)⟩)) (.lf (⟨619441723,
  619441728⟩,⟨2920459281, 2920459287⟩,⟨(-3103682894), (-3103682889)⟩))))) (.nd 117 (.nd 116 (.lf
  (⟨(-676830857), (-676830850)⟩,⟨4097290724, 4097290731⟩,⟨(-1146721327), (-1146721322)⟩)) (.lf
  (⟨(-1918181520), (-1918181515)⟩,⟨3723124615, 3723124621⟩,⟨(-1002277769), (-1002277764)⟩))) (.nd
  118 (.lf (⟨1918181515, 1918181520⟩,⟨3723124615, 3723124621⟩,⟨(-1002277769), (-1002277764)⟩))
  (.nd 119 (.lf (⟨676830850, 676830857⟩,⟨4097290724, 4097290731⟩,⟨(-1146721327), (-1146721322)⟩))
  (.lf (⟨1855434074, 1855434081⟩,⟨2532264929, 2532264934⟩,⟨(-2950569406), (-2950569399)⟩))))))))
  (.nd 140 (.nd 130 (.nd 125 (.nd 122 (.nd 121 (.lf (⟨2920459281, 2920459287⟩,⟨3103682889,
  3103682894⟩,⟨(-619441728), (-619441723)⟩)) (.lf (⟨2532264929, 2532264934⟩,⟨2950569399,
  2950569406⟩,⟨(-1855434081), (-1855434074)⟩))) (.nd 123 (.lf (⟨2950569399,
  2950569406⟩,⟨1855434074, 1855434081⟩,⟨(-2532264934), (-2532264929)⟩)) (.nd 124 (.lf
  (⟨3723124615, 3723124621⟩,⟨1002277764, 1002277769⟩,⟨(-1918181520), (-1918181515)⟩)) (.lf
  (⟨(-1855434081), (-1855434074)⟩,⟨2532264929, 2532264934⟩,⟨(-2950569406), (-2950569399)⟩)))))
  (.nd 127 (.nd 126 (.lf (⟨(-3723124621), (-3723124615)⟩,⟨1002277764, 1002277769⟩,⟨(-1918181520),
  (-1918181515)⟩)) (.lf (⟨(-2950569406), (-2950569399)⟩,⟨1855434074, 1855434081⟩,⟨(-2532264934),
  (-2532264929)⟩))) (.nd 128 (.lf (⟨(-2532264934), (-2532264929)⟩,⟨2950569399,
  2950569406⟩,⟨(-1855434081), (-1855434074)⟩)) (.nd 129 (.lf (⟨(-2920459287),
  (-2920459281)⟩,⟨3103682889, 3103682894⟩,⟨(-619441728), (-619441723)⟩)) (.lf (⟨619441723,
  619441728⟩,⟨(-2920459287), (-2920459281)⟩,⟨(-3103682894), (-3103682889)⟩)))))) (.nd 135 (.nd 132
  (.nd 131 (.lf (⟨0, 0⟩,⟨(-3678986257), (-3678986254)⟩,⟨(-2241856651), (-2241856648)⟩)) (.lf
  (⟨(-619441728), (-619441723)⟩,⟨(-2920459287), (-2920459281)⟩,⟨(-3103682894), (-3103682889)⟩)))
  (.nd 133 (.lf (⟨676830850, 676830857⟩,⟨(-4097290731), (-4097290724)⟩,⟨(-1146721327),
  (-1146721322)⟩)) (.nd 134 (.lf (⟨1918181515, 1918181520⟩,⟨(-3723124621),
  (-3723124615)⟩,⟨(-1002277769), (-1002277764)⟩)) (.lf (⟨(-1918181520),
  (-1918181515)⟩,⟨(-3723124621), (-3723124615)⟩,⟨(-1002277769), (-1002277764)⟩))))) (.nd 137 (.nd
  136 (.lf (⟨(-676830857), (-676830850)⟩,⟨(-4097290731), (-4097290724)⟩,⟨(-1146721327),
  (-1146721322)⟩)) (.lf (⟨1855434074, 1855434081⟩,⟨(-2532264934), (-2532264929)⟩,⟨(-2950569406),
  (-2950569399)⟩))) (.nd 138 (.lf (⟨3723124615, 3723124621⟩,⟨(-1002277769),
  (-1002277764)⟩,⟨(-1918181520), (-1918181515)⟩)) (.nd 139 (.lf (⟨2950569399,
  2950569406⟩,⟨(-1855434081), (-1855434074)⟩,⟨(-2532264934), (-2532264929)⟩)) (.lf (⟨2532264929,
  2532264934⟩,⟨(-2950569406), (-2950569399)⟩,⟨(-1855434081), (-1855434074)⟩))))))) (.nd 150 (.nd
  145 (.nd 142 (.nd 141 (.lf (⟨2920459281, 2920459287⟩,⟨(-3103682894),
  (-3103682889)⟩,⟨(-619441728), (-619441723)⟩)) (.lf (⟨(-1855434081),
  (-1855434074)⟩,⟨(-2532264934), (-2532264929)⟩,⟨(-2950569406), (-2950569399)⟩))) (.nd 143 (.lf
  (⟨(-2920459287), (-2920459281)⟩,⟨(-3103682894), (-3103682889)⟩,⟨(-619441728), (-619441723)⟩))
  (.nd 144 (.lf (⟨(-2532264934), (-2532264929)⟩,⟨(-2950569406), (-2950569399)⟩,⟨(-1855434081),
  (-1855434074)⟩)) (.lf (⟨(-2950569406), (-2950569399)⟩,⟨(-1855434081),
  (-1855434074)⟩,⟨(-2532264934), (-2532264929)⟩))))) (.nd 147 (.nd 146 (.lf (⟨(-3723124621),
  (-3723124615)⟩,⟨(-1002277769), (-1002277764)⟩,⟨(-1918181520), (-1918181515)⟩)) (.lf
  (⟨3678986254, 3678986257⟩,⟨2241856648, 2241856651⟩,⟨0, 0⟩))) (.nd 148 (.lf (⟨4105960657,
  4105960660⟩,⟨0, 0⟩,⟨1298739790, 1298739793⟩)) (.nd 149 (.lf (⟨4097290724,
  4097290731⟩,⟨1146721322, 1146721327⟩,⟨676830850, 676830857⟩)) (.lf (⟨4097290724,
  4097290731⟩,⟨1146721322, 1146721327⟩,⟨(-676830857), (-676830850)⟩)))))) (.nd 155 (.nd 152 (.nd
  151 (.lf (⟨4105960657, 4105960660⟩,⟨0, 0⟩,⟨(-1298739793), (-1298739790)⟩)) (.lf (⟨(-3678986257),
  (-3678986254)⟩,⟨2241856648, 2241856651⟩,⟨0, 0⟩))) (.nd 153 (.lf (⟨(-4105960660),
  (-4105960657)⟩,⟨0, 0⟩,⟨(-1298739793), (-1298739790)⟩)) (.nd 154 (.lf (⟨(-4097290731),
  (-4097290724)⟩,⟨1146721322, 1146721327⟩,⟨(-676830857), (-676830850)⟩)) (.lf (⟨(-4097290731),
  (-4097290724)⟩,⟨1146721322, 1146721327⟩,⟨676830850, 676830857⟩))))) (.nd 157 (.nd 156 (.lf
  (⟨(-4105960660), (-4105960657)⟩,⟨0, 0⟩,⟨1298739790, 1298739793⟩)) (.lf (⟨3678986254,
  3678986257⟩,⟨(-2241856651), (-2241856648)⟩,⟨0, 0⟩))) (.nd 158 (.lf (⟨4097290724,
  4097290731⟩,⟨(-1146721327), (-1146721322)⟩,⟨(-676830857), (-676830850)⟩)) (.nd 159 (.lf
  (⟨4097290724, 4097290731⟩,⟨(-1146721327), (-1146721322)⟩,⟨676830850, 676830857⟩)) (.lf
  (⟨(-3678986257), (-3678986254)⟩,⟨(-2241856651), (-2241856648)⟩,⟨0, 0⟩))))))))
def i3VertGeoTree_c2 : LookupTree Vec3DI :=
  .nd 200 (.nd 180 (.nd 170 (.nd 165 (.nd 162 (.nd 161 (.lf (⟨(-4097290731),
  (-4097290724)⟩,⟨(-1146721327), (-1146721322)⟩,⟨676830850, 676830857⟩)) (.lf (⟨(-4097290731),
  (-4097290724)⟩,⟨(-1146721327), (-1146721322)⟩,⟨(-676830857), (-676830850)⟩))) (.nd 163 (.lf (⟨0,
  0⟩,⟨1848167640, 1848167643⟩,⟨3886870647, 3886870650⟩)) (.nd 164 (.lf (⟨524074001,
  524074006⟩,⟨1601111817, 1601111824⟩,⟨3962696896, 3962696902⟩)) (.lf (⟨448236291,
  448236297⟩,⟨2125192904, 2125192909⟩,⟨3715659615, 3715659623⟩))))) (.nd 167 (.nd 166 (.lf
  (⟨583519088, 583519091⟩,⟨338097915, 338097918⟩,⟨4255143891, 4255143894⟩)) (.lf (⟨564929628,
  564929631⟩,⟨996082417, 996082420⟩,⟨4152477915, 4152477918⟩))) (.nd 168 (.lf (⟨0, 0⟩,⟨669052178,
  669052181⟩,⟨4255564604, 4255564607⟩)) (.nd 169 (.lf (⟨1586507717, 1586507722⟩,⟨1649567871,
  1649567876⟩,⟨3649572577, 3649572583⟩)) (.lf (⟨1095818494, 1095818502⟩,⟨1324189778,
  1324189787⟩,⟨3949696409, 3949696417⟩)))))) (.nd 175 (.nd 172 (.nd 171 (.lf (⟨1673727667,
  1673727675⟩,⟨1011883870, 1011883879⟩,⟨3838721265, 3838721274⟩)) (.lf (⟨448236291,
  448236297⟩,⟨(-2125192909), (-2125192904)⟩,⟨3715659615, 3715659623⟩))) (.nd 173 (.lf (⟨524074001,
  524074006⟩,⟨(-1601111824), (-1601111817)⟩,⟨3962696896, 3962696902⟩)) (.nd 174 (.lf (⟨0,
  0⟩,⟨(-1848167643), (-1848167640)⟩,⟨3886870647, 3886870650⟩)) (.lf (⟨1673727667,
  1673727675⟩,⟨(-1011883879), (-1011883870)⟩,⟨3838721265, 3838721274⟩))))) (.nd 177 (.nd 176 (.lf
  (⟨1095818494, 1095818502⟩,⟨(-1324189787), (-1324189778)⟩,⟨3949696409, 3949696417⟩)) (.lf
  (⟨1586507717, 1586507722⟩,⟨(-1649567876), (-1649567871)⟩,⟨3649572577, 3649572583⟩))) (.nd 178
  (.lf (⟨0, 0⟩,⟨(-669052181), (-669052178)⟩,⟨4255564604, 4255564607⟩)) (.nd 179 (.lf (⟨564929628,
  564929631⟩,⟨(-996082420), (-996082417)⟩,⟨4152477915, 4152477918⟩)) (.lf (⟨583519088,
  583519091⟩,⟨(-338097918), (-338097915)⟩,⟨4255143891, 4255143894⟩))))))) (.nd 190 (.nd 185 (.nd
  182 (.nd 181 (.lf (⟨3438634351, 3438634357⟩,⟨277025262, 277025267⟩,⟨2573429196, 2573429204⟩))
  (.lf (⟨3114727347, 3114727350⟩,⟨0, 0⟩,⟨2973155373, 2973155376⟩))) (.nd 183 (.lf (⟨3438634351,
  3438634357⟩,⟨(-277025267), (-277025262)⟩,⟨2573429196, 2573429204⟩)) (.nd 184 (.lf (⟨2220781587,
  2220781595⟩,⟨673785954, 673785963⟩,⟨3629765261, 3629765270⟩)) (.lf (⟨2707513702,
  2707513710⟩,⟨328107360, 328107369⟩,⟨3334083619, 3334083627⟩))))) (.nd 187 (.nd 186 (.lf
  (⟨2669056884, 2669056889⟩,⟨980515691, 980515696⟩,⟨3236075589, 3236075595⟩)) (.lf (⟨2669056884,
  2669056889⟩,⟨(-980515696), (-980515691)⟩,⟨3236075589, 3236075595⟩))) (.nd 188 (.lf (⟨2707513702,
  2707513710⟩,⟨(-328107369), (-328107360)⟩,⟨3334083619, 3334083627⟩)) (.nd 189 (.lf (⟨2220781587,
  2220781595⟩,⟨(-673785963), (-673785954)⟩,⟨3629765261, 3629765270⟩)) (.lf (⟨1162928917,
  1162928920⟩,⟨0, 0⟩,⟨4148581160, 4148581163⟩)))))) (.nd 195 (.nd 192 (.nd 191 (.lf (⟨1714925780,
  1714925784⟩,⟨(-341152827), (-341152820)⟩,⟨3937737118, 3937737124⟩)) (.lf (⟨1714925780,
  1714925784⟩,⟨341152820, 341152827⟩,⟨3937737118, 3937737124⟩))) (.nd 193 (.lf (⟨(-448236297),
  (-448236291)⟩,⟨2125192904, 2125192909⟩,⟨3715659615, 3715659623⟩)) (.nd 194 (.lf (⟨(-524074006),
  (-524074001)⟩,⟨1601111817, 1601111824⟩,⟨3962696896, 3962696902⟩)) (.lf (⟨(-1673727675),
  (-1673727667)⟩,⟨1011883870, 1011883879⟩,⟨3838721265, 3838721274⟩))))) (.nd 197 (.nd 196 (.lf
  (⟨(-1095818502), (-1095818494)⟩,⟨1324189778, 1324189787⟩,⟨3949696409, 3949696417⟩)) (.lf
  (⟨(-1586507722), (-1586507717)⟩,⟨1649567871, 1649567876⟩,⟨3649572577, 3649572583⟩))) (.nd 198
  (.lf (⟨(-564929631), (-564929628)⟩,⟨996082417, 996082420⟩,⟨4152477915, 4152477918⟩)) (.nd 199
  (.lf (⟨(-583519091), (-583519088)⟩,⟨338097915, 338097918⟩,⟨4255143891, 4255143894⟩)) (.lf
  (⟨(-3438634357), (-3438634351)⟩,⟨(-277025267), (-277025262)⟩,⟨2573429196, 2573429204⟩))))))))
  (.nd 220 (.nd 210 (.nd 205 (.nd 202 (.nd 201 (.lf (⟨(-3114727350), (-3114727347)⟩,⟨0,
  0⟩,⟨2973155373, 2973155376⟩)) (.lf (⟨(-3438634357), (-3438634351)⟩,⟨277025262,
  277025267⟩,⟨2573429196, 2573429204⟩))) (.nd 203 (.lf (⟨(-2220781595),
  (-2220781587)⟩,⟨(-673785963), (-673785954)⟩,⟨3629765261, 3629765270⟩)) (.nd 204 (.lf
  (⟨(-2707513710), (-2707513702)⟩,⟨(-328107369), (-328107360)⟩,⟨3334083619, 3334083627⟩)) (.lf
  (⟨(-2669056889), (-2669056884)⟩,⟨(-980515696), (-980515691)⟩,⟨3236075589, 3236075595⟩))))) (.nd
  207 (.nd 206 (.lf (⟨(-2669056889), (-2669056884)⟩,⟨980515691, 980515696⟩,⟨3236075589,
  3236075595⟩)) (.lf (⟨(-2707513710), (-2707513702)⟩,⟨328107360, 328107369⟩,⟨3334083619,
  3334083627⟩))) (.nd 208 (.lf (⟨(-2220781595), (-2220781587)⟩,⟨673785954, 673785963⟩,⟨3629765261,
  3629765270⟩)) (.nd 209 (.lf (⟨(-524074006), (-524074001)⟩,⟨(-1601111824),
  (-1601111817)⟩,⟨3962696896, 3962696902⟩)) (.lf (⟨(-448236297), (-448236291)⟩,⟨(-2125192909),
  (-2125192904)⟩,⟨3715659615, 3715659623⟩)))))) (.nd 215 (.nd 212 (.nd 211 (.lf (⟨(-583519091),
  (-583519088)⟩,⟨(-338097918), (-338097915)⟩,⟨4255143891, 4255143894⟩)) (.lf (⟨(-564929631),
  (-564929628)⟩,⟨(-996082420), (-996082417)⟩,⟨4152477915, 4152477918⟩))) (.nd 213 (.lf
  (⟨(-1586507722), (-1586507717)⟩,⟨(-1649567876), (-1649567871)⟩,⟨3649572577, 3649572583⟩)) (.nd
  214 (.lf (⟨(-1095818502), (-1095818494)⟩,⟨(-1324189787), (-1324189778)⟩,⟨3949696409,
  3949696417⟩)) (.lf (⟨(-1673727675), (-1673727667)⟩,⟨(-1011883879), (-1011883870)⟩,⟨3838721265,
  3838721274⟩))))) (.nd 217 (.nd 216 (.lf (⟨(-1714925784), (-1714925780)⟩,⟨341152820,
  341152827⟩,⟨3937737118, 3937737124⟩)) (.lf (⟨(-1714925784), (-1714925780)⟩,⟨(-341152827),
  (-341152820)⟩,⟨3937737118, 3937737124⟩))) (.nd 218 (.lf (⟨(-1162928920), (-1162928917)⟩,⟨0,
  0⟩,⟨4148581160, 4148581163⟩)) (.nd 219 (.lf (⟨277025262, 277025267⟩,⟨2573429196,
  2573429204⟩,⟨3438634351, 3438634357⟩)) (.lf (⟨0, 0⟩,⟨2973155373, 2973155376⟩,⟨3114727347,
  3114727350⟩))))))) (.nd 230 (.nd 225 (.nd 222 (.nd 221 (.lf (⟨(-277025267),
  (-277025262)⟩,⟨2573429196, 2573429204⟩,⟨3438634351, 3438634357⟩)) (.lf (⟨673785954,
  673785963⟩,⟨3629765261, 3629765270⟩,⟨2220781587, 2220781595⟩))) (.nd 223 (.lf (⟨328107360,
  328107369⟩,⟨3334083619, 3334083627⟩,⟨2707513702, 2707513710⟩)) (.nd 224 (.lf (⟨980515691,
  980515696⟩,⟨3236075589, 3236075595⟩,⟨2669056884, 2669056889⟩)) (.lf (⟨(-980515696),
  (-980515691)⟩,⟨3236075589, 3236075595⟩,⟨2669056884, 2669056889⟩))))) (.nd 227 (.nd 226 (.lf
  (⟨(-328107369), (-328107360)⟩,⟨3334083619, 3334083627⟩,⟨2707513702, 2707513710⟩)) (.lf
  (⟨(-673785963), (-673785954)⟩,⟨3629765261, 3629765270⟩,⟨2220781587, 2220781595⟩))) (.nd 228 (.lf
  (⟨1848167640, 1848167643⟩,⟨3886870647, 3886870650⟩,⟨0, 0⟩)) (.nd 229 (.lf (⟨1601111817,
  1601111824⟩,⟨3962696896, 3962696902⟩,⟨524074001, 524074006⟩)) (.lf (⟨2125192904,
  2125192909⟩,⟨3715659615, 3715659623⟩,⟨448236291, 448236297⟩)))))) (.nd 235 (.nd 232 (.nd 231
  (.lf (⟨338097915, 338097918⟩,⟨4255143891, 4255143894⟩,⟨583519088, 583519091⟩)) (.lf (⟨996082417,
  996082420⟩,⟨4152477915, 4152477918⟩,⟨564929628, 564929631⟩))) (.nd 233 (.lf (⟨669052178,
  669052181⟩,⟨4255564604, 4255564607⟩,⟨0, 0⟩)) (.nd 234 (.lf (⟨1649567871,
  1649567876⟩,⟨3649572577, 3649572583⟩,⟨1586507717, 1586507722⟩)) (.lf (⟨1324189778,
  1324189787⟩,⟨3949696409, 3949696417⟩,⟨1095818494, 1095818502⟩))))) (.nd 237 (.nd 236 (.lf
  (⟨1011883870, 1011883879⟩,⟨3838721265, 3838721274⟩,⟨1673727667, 1673727675⟩)) (.lf
  (⟨(-2125192909), (-2125192904)⟩,⟨3715659615, 3715659623⟩,⟨448236291, 448236297⟩))) (.nd 238 (.lf
  (⟨(-1601111824), (-1601111817)⟩,⟨3962696896, 3962696902⟩,⟨524074001, 524074006⟩)) (.nd 239 (.lf
  (⟨(-1848167643), (-1848167640)⟩,⟨3886870647, 3886870650⟩,⟨0, 0⟩)) (.lf (⟨(-1011883879),
  (-1011883870)⟩,⟨3838721265, 3838721274⟩,⟨1673727667, 1673727675⟩))))))))
def i3VertGeoTree_c3 : LookupTree Vec3DI :=
  .nd 260 (.nd 250 (.nd 245 (.nd 242 (.nd 241 (.lf (⟨(-1324189787), (-1324189778)⟩,⟨3949696409,
  3949696417⟩,⟨1095818494, 1095818502⟩)) (.lf (⟨(-1649567876), (-1649567871)⟩,⟨3649572577,
  3649572583⟩,⟨1586507717, 1586507722⟩))) (.nd 243 (.lf (⟨(-669052181), (-669052178)⟩,⟨4255564604,
  4255564607⟩,⟨0, 0⟩)) (.nd 244 (.lf (⟨(-996082420), (-996082417)⟩,⟨4152477915,
  4152477918⟩,⟨564929628, 564929631⟩)) (.lf (⟨(-338097918), (-338097915)⟩,⟨4255143891,
  4255143894⟩,⟨583519088, 583519091⟩))))) (.nd 247 (.nd 246 (.lf (⟨341152820,
  341152827⟩,⟨3937737118, 3937737124⟩,⟨1714925780, 1714925784⟩)) (.lf (⟨0, 0⟩,⟨4148581160,
  4148581163⟩,⟨1162928917, 1162928920⟩))) (.nd 248 (.lf (⟨(-341152827), (-341152820)⟩,⟨3937737118,
  3937737124⟩,⟨1714925780, 1714925784⟩)) (.nd 249 (.lf (⟨847969548, 847969554⟩,⟨2449081368,
  2449081373⟩,⟨3438622892, 3438622899⟩)) (.lf (⟨2034362297, 2034362305⟩,⟨1956037590,
  1956037599⟩,⟨3255202175, 3255202184⟩)))))) (.nd 255 (.nd 252 (.nd 251 (.lf (⟨1444964206,
  1444964214⟩,⟨2238265120, 2238265129⟩,⟨3384766779, 3384766787⟩)) (.lf (⟨1242182702,
  1242182711⟩,⟨2769153989, 2769153997⟩,⟨3056659414, 3056659422⟩))) (.nd 253 (.lf (⟨1617939674,
  1617939683⟩,⟨3046246171, 3046246180⟩,⟨2581416217, 2581416225⟩)) (.nd 254 (.lf (⟨3715659615,
  3715659623⟩,⟨448236291, 448236297⟩,⟨2125192904, 2125192909⟩)) (.lf (⟨3438622892,
  3438622899⟩,⟨847969548, 847969554⟩,⟨2449081368, 2449081373⟩))))) (.nd 257 (.nd 256 (.lf
  (⟨3255202175, 3255202184⟩,⟨2034362297, 2034362305⟩,⟨1956037590, 1956037599⟩)) (.lf (⟨3384766779,
  3384766787⟩,⟨1444964206, 1444964214⟩,⟨2238265120, 2238265129⟩))) (.nd 258 (.lf (⟨3649572577,
  3649572583⟩,⟨1586507717, 1586507722⟩,⟨1649567871, 1649567876⟩)) (.nd 259 (.lf (⟨3056659414,
  3056659422⟩,⟨1242182702, 1242182711⟩,⟨2769153989, 2769153997⟩)) (.lf (⟨2581416217,
  2581416225⟩,⟨1617939674, 1617939683⟩,⟨3046246171, 3046246180⟩))))))) (.nd 270 (.nd 265 (.nd 262
  (.nd 261 (.lf (⟨2449081368, 2449081373⟩,⟨3438622892, 3438622899⟩,⟨847969548, 847969554⟩)) (.lf
  (⟨2573429196, 2573429204⟩,⟨3438634351, 3438634357⟩,⟨277025262, 277025267⟩))) (.nd 263 (.lf
  (⟨1956037590, 1956037599⟩,⟨3255202175, 3255202184⟩,⟨2034362297, 2034362305⟩)) (.nd 264 (.lf
  (⟨2238265120, 2238265129⟩,⟨3384766779, 3384766787⟩,⟨1444964206, 1444964214⟩)) (.lf (⟨3236075589,
  3236075595⟩,⟨2669056884, 2669056889⟩,⟨980515691, 980515696⟩))))) (.nd 267 (.nd 266 (.lf
  (⟨2769153989, 2769153997⟩,⟨3056659414, 3056659422⟩,⟨1242182702, 1242182711⟩)) (.lf (⟨3046246171,
  3046246180⟩,⟨2581416217, 2581416225⟩,⟨1617939674, 1617939683⟩))) (.nd 268 (.lf (⟨2433655378,
  2433655382⟩,⟨2222811336, 2222811343⟩,⟨2774808200, 2774808206⟩)) (.nd 269 (.lf (⟨2774808200,
  2774808206⟩,⟨2433655378, 2433655382⟩,⟨2222811336, 2222811343⟩)) (.lf (⟨2222811336,
  2222811343⟩,⟨2774808200, 2774808206⟩,⟨2433655378, 2433655382⟩)))))) (.nd 275 (.nd 272 (.nd 271
  (.lf (⟨(-847969554), (-847969548)⟩,⟨2449081368, 2449081373⟩,⟨3438622892, 3438622899⟩)) (.lf
  (⟨(-1617939683), (-1617939674)⟩,⟨3046246171, 3046246180⟩,⟨2581416217, 2581416225⟩))) (.nd 273
  (.lf (⟨(-1242182711), (-1242182702)⟩,⟨2769153989, 2769153997⟩,⟨3056659414, 3056659422⟩)) (.nd
  274 (.lf (⟨(-1444964214), (-1444964206)⟩,⟨2238265120, 2238265129⟩,⟨3384766779, 3384766787⟩))
  (.lf (⟨(-2034362305), (-2034362297)⟩,⟨1956037590, 1956037599⟩,⟨3255202175, 3255202184⟩))))) (.nd
  277 (.nd 276 (.lf (⟨(-2573429204), (-2573429196)⟩,⟨3438634351, 3438634357⟩,⟨277025262,
  277025267⟩)) (.lf (⟨(-2449081373), (-2449081368)⟩,⟨3438622892, 3438622899⟩,⟨847969548,
  847969554⟩))) (.nd 278 (.lf (⟨(-3046246180), (-3046246171)⟩,⟨2581416217,
  2581416225⟩,⟨1617939674, 1617939683⟩)) (.nd 279 (.lf (⟨(-2769153997),
  (-2769153989)⟩,⟨3056659414, 3056659422⟩,⟨1242182702, 1242182711⟩)) (.lf (⟨(-3236075595),
  (-3236075589)⟩,⟨2669056884, 2669056889⟩,⟨980515691, 980515696⟩)))))))
def i3VertGeoTree_c4 : LookupTree Vec3DI :=
  .nd 300 (.nd 290 (.nd 285 (.nd 282 (.nd 281 (.lf (⟨(-2238265129), (-2238265120)⟩,⟨3384766779,
  3384766787⟩,⟨1444964206, 1444964214⟩)) (.lf (⟨(-1956037599), (-1956037590)⟩,⟨3255202175,
  3255202184⟩,⟨2034362297, 2034362305⟩))) (.nd 283 (.lf (⟨(-3438622899),
  (-3438622892)⟩,⟨847969548, 847969554⟩,⟨2449081368, 2449081373⟩)) (.nd 284 (.lf (⟨(-3715659623),
  (-3715659615)⟩,⟨448236291, 448236297⟩,⟨2125192904, 2125192909⟩)) (.lf (⟨(-2581416225),
  (-2581416217)⟩,⟨1617939674, 1617939683⟩,⟨3046246171, 3046246180⟩))))) (.nd 287 (.nd 286 (.lf
  (⟨(-3056659422), (-3056659414)⟩,⟨1242182702, 1242182711⟩,⟨2769153989, 2769153997⟩)) (.lf
  (⟨(-3649572583), (-3649572577)⟩,⟨1586507717, 1586507722⟩,⟨1649567871, 1649567876⟩))) (.nd 288
  (.lf (⟨(-3384766787), (-3384766779)⟩,⟨1444964206, 1444964214⟩,⟨2238265120, 2238265129⟩)) (.nd
  289 (.lf (⟨(-3255202184), (-3255202175)⟩,⟨2034362297, 2034362305⟩,⟨1956037590, 1956037599⟩))
  (.lf (⟨(-2222811343), (-2222811336)⟩,⟨2774808200, 2774808206⟩,⟨2433655378, 2433655382⟩))))))
  (.nd 295 (.nd 292 (.nd 291 (.lf (⟨(-2774808206), (-2774808200)⟩,⟨2433655378,
  2433655382⟩,⟨2222811336, 2222811343⟩)) (.lf (⟨(-2433655382), (-2433655378)⟩,⟨2222811336,
  2222811343⟩,⟨2774808200, 2774808206⟩))) (.nd 293 (.lf (⟨(-277025267),
  (-277025262)⟩,⟨(-2573429204), (-2573429196)⟩,⟨3438634351, 3438634357⟩)) (.nd 294 (.lf (⟨0,
  0⟩,⟨(-2973155376), (-2973155373)⟩,⟨3114727347, 3114727350⟩)) (.lf (⟨277025262,
  277025267⟩,⟨(-2573429204), (-2573429196)⟩,⟨3438634351, 3438634357⟩))))) (.nd 297 (.nd 296 (.lf
  (⟨(-673785963), (-673785954)⟩,⟨(-3629765270), (-3629765261)⟩,⟨2220781587, 2220781595⟩)) (.lf
  (⟨(-328107369), (-328107360)⟩,⟨(-3334083627), (-3334083619)⟩,⟨2707513702, 2707513710⟩))) (.nd
  298 (.lf (⟨(-980515696), (-980515691)⟩,⟨(-3236075595), (-3236075589)⟩,⟨2669056884, 2669056889⟩))
  (.nd 299 (.lf (⟨980515691, 980515696⟩,⟨(-3236075595), (-3236075589)⟩,⟨2669056884, 2669056889⟩))
  (.lf (⟨328107360, 328107369⟩,⟨(-3334083627), (-3334083619)⟩,⟨2707513702, 2707513710⟩))))))) (.nd
  310 (.nd 305 (.nd 302 (.nd 301 (.lf (⟨673785954, 673785963⟩,⟨(-3629765270),
  (-3629765261)⟩,⟨2220781587, 2220781595⟩)) (.lf (⟨(-1848167643), (-1848167640)⟩,⟨(-3886870650),
  (-3886870647)⟩,⟨0, 0⟩))) (.nd 303 (.lf (⟨(-1601111824), (-1601111817)⟩,⟨(-3962696902),
  (-3962696896)⟩,⟨524074001, 524074006⟩)) (.nd 304 (.lf (⟨(-2125192909),
  (-2125192904)⟩,⟨(-3715659623), (-3715659615)⟩,⟨448236291, 448236297⟩)) (.lf (⟨(-338097918),
  (-338097915)⟩,⟨(-4255143894), (-4255143891)⟩,⟨583519088, 583519091⟩))))) (.nd 307 (.nd 306 (.lf
  (⟨(-996082420), (-996082417)⟩,⟨(-4152477918), (-4152477915)⟩,⟨564929628, 564929631⟩)) (.lf
  (⟨(-669052181), (-669052178)⟩,⟨(-4255564607), (-4255564604)⟩,⟨0, 0⟩))) (.nd 308 (.lf
  (⟨(-1649567876), (-1649567871)⟩,⟨(-3649572583), (-3649572577)⟩,⟨1586507717, 1586507722⟩)) (.nd
  309 (.lf (⟨(-1324189787), (-1324189778)⟩,⟨(-3949696417), (-3949696409)⟩,⟨1095818494,
  1095818502⟩)) (.lf (⟨(-1011883879), (-1011883870)⟩,⟨(-3838721274), (-3838721265)⟩,⟨1673727667,
  1673727675⟩)))))) (.nd 315 (.nd 312 (.nd 311 (.lf (⟨2125192904, 2125192909⟩,⟨(-3715659623),
  (-3715659615)⟩,⟨448236291, 448236297⟩)) (.lf (⟨1601111817, 1601111824⟩,⟨(-3962696902),
  (-3962696896)⟩,⟨524074001, 524074006⟩))) (.nd 313 (.lf (⟨1848167640, 1848167643⟩,⟨(-3886870650),
  (-3886870647)⟩,⟨0, 0⟩)) (.nd 314 (.lf (⟨1011883870, 1011883879⟩,⟨(-3838721274),
  (-3838721265)⟩,⟨1673727667, 1673727675⟩)) (.lf (⟨1324189778, 1324189787⟩,⟨(-3949696417),
  (-3949696409)⟩,⟨1095818494, 1095818502⟩))))) (.nd 318 (.nd 316 (.lf (⟨1649567871,
  1649567876⟩,⟨(-3649572583), (-3649572577)⟩,⟨1586507717, 1586507722⟩)) (.nd 317 (.lf (⟨669052178,
  669052181⟩,⟨(-4255564607), (-4255564604)⟩,⟨0, 0⟩)) (.lf (⟨996082417, 996082420⟩,⟨(-4152477918),
  (-4152477915)⟩,⟨564929628, 564929631⟩)))) (.nd 319 (.lf (⟨338097915, 338097918⟩,⟨(-4255143894),
  (-4255143891)⟩,⟨583519088, 583519091⟩)) (.nd 320 (.lf (⟨(-341152827),
  (-341152820)⟩,⟨(-3937737124), (-3937737118)⟩,⟨1714925780, 1714925784⟩)) (.lf (⟨0,
  0⟩,⟨(-4148581163), (-4148581160)⟩,⟨1162928917, 1162928920⟩)))))))
def i3VertGeoTree_c5 : LookupTree Vec3DI :=
  .nd 361 (.nd 341 (.nd 331 (.nd 326 (.nd 323 (.nd 322 (.lf (⟨341152820,
  341152827⟩,⟨(-3937737124), (-3937737118)⟩,⟨1714925780, 1714925784⟩)) (.lf (⟨847969548,
  847969554⟩,⟨(-2449081373), (-2449081368)⟩,⟨3438622892, 3438622899⟩))) (.nd 324 (.lf
  (⟨1617939674, 1617939683⟩,⟨(-3046246180), (-3046246171)⟩,⟨2581416217, 2581416225⟩)) (.nd 325
  (.lf (⟨1242182702, 1242182711⟩,⟨(-2769153997), (-2769153989)⟩,⟨3056659414, 3056659422⟩)) (.lf
  (⟨1444964206, 1444964214⟩,⟨(-2238265129), (-2238265120)⟩,⟨3384766779, 3384766787⟩))))) (.nd 328
  (.nd 327 (.lf (⟨2034362297, 2034362305⟩,⟨(-1956037599), (-1956037590)⟩,⟨3255202175,
  3255202184⟩)) (.lf (⟨2573429196, 2573429204⟩,⟨(-3438634357), (-3438634351)⟩,⟨277025262,
  277025267⟩))) (.nd 329 (.lf (⟨2449081368, 2449081373⟩,⟨(-3438622899), (-3438622892)⟩,⟨847969548,
  847969554⟩)) (.nd 330 (.lf (⟨3046246171, 3046246180⟩,⟨(-2581416225), (-2581416217)⟩,⟨1617939674,
  1617939683⟩)) (.lf (⟨2769153989, 2769153997⟩,⟨(-3056659422), (-3056659414)⟩,⟨1242182702,
  1242182711⟩)))))) (.nd 336 (.nd 333 (.nd 332 (.lf (⟨3236075589, 3236075595⟩,⟨(-2669056889),
  (-2669056884)⟩,⟨980515691, 980515696⟩)) (.lf (⟨2238265120, 2238265129⟩,⟨(-3384766787),
  (-3384766779)⟩,⟨1444964206, 1444964214⟩))) (.nd 334 (.lf (⟨1956037590,
  1956037599⟩,⟨(-3255202184), (-3255202175)⟩,⟨2034362297, 2034362305⟩)) (.nd 335 (.lf
  (⟨3438622892, 3438622899⟩,⟨(-847969554), (-847969548)⟩,⟨2449081368, 2449081373⟩)) (.lf
  (⟨3715659615, 3715659623⟩,⟨(-448236297), (-448236291)⟩,⟨2125192904, 2125192909⟩))))) (.nd 338
  (.nd 337 (.lf (⟨2581416217, 2581416225⟩,⟨(-1617939683), (-1617939674)⟩,⟨3046246171,
  3046246180⟩)) (.lf (⟨3056659414, 3056659422⟩,⟨(-1242182711), (-1242182702)⟩,⟨2769153989,
  2769153997⟩))) (.nd 339 (.lf (⟨3649572577, 3649572583⟩,⟨(-1586507722),
  (-1586507717)⟩,⟨1649567871, 1649567876⟩)) (.nd 340 (.lf (⟨3384766779,
  3384766787⟩,⟨(-1444964214), (-1444964206)⟩,⟨2238265120, 2238265129⟩)) (.lf (⟨3255202175,
  3255202184⟩,⟨(-2034362305), (-2034362297)⟩,⟨1956037590, 1956037599⟩))))))) (.nd 351 (.nd 346
  (.nd 343 (.nd 342 (.lf (⟨2222811336, 2222811343⟩,⟨(-2774808206), (-2774808200)⟩,⟨2433655378,
  2433655382⟩)) (.lf (⟨2774808200, 2774808206⟩,⟨(-2433655382), (-2433655378)⟩,⟨2222811336,
  2222811343⟩))) (.nd 344 (.lf (⟨2433655378, 2433655382⟩,⟨(-2222811343),
  (-2222811336)⟩,⟨2774808200, 2774808206⟩)) (.nd 345 (.lf (⟨(-847969554),
  (-847969548)⟩,⟨(-2449081373), (-2449081368)⟩,⟨3438622892, 3438622899⟩)) (.lf (⟨(-2034362305),
  (-2034362297)⟩,⟨(-1956037599), (-1956037590)⟩,⟨3255202175, 3255202184⟩))))) (.nd 348 (.nd 347
  (.lf (⟨(-1444964214), (-1444964206)⟩,⟨(-2238265129), (-2238265120)⟩,⟨3384766779, 3384766787⟩))
  (.lf (⟨(-1242182711), (-1242182702)⟩,⟨(-2769153997), (-2769153989)⟩,⟨3056659414, 3056659422⟩)))
  (.nd 349 (.lf (⟨(-1617939683), (-1617939674)⟩,⟨(-3046246180), (-3046246171)⟩,⟨2581416217,
  2581416225⟩)) (.nd 350 (.lf (⟨(-3715659623), (-3715659615)⟩,⟨(-448236297),
  (-448236291)⟩,⟨2125192904, 2125192909⟩)) (.lf (⟨(-3438622899), (-3438622892)⟩,⟨(-847969554),
  (-847969548)⟩,⟨2449081368, 2449081373⟩)))))) (.nd 356 (.nd 353 (.nd 352 (.lf (⟨(-3255202184),
  (-3255202175)⟩,⟨(-2034362305), (-2034362297)⟩,⟨1956037590, 1956037599⟩)) (.lf (⟨(-3384766787),
  (-3384766779)⟩,⟨(-1444964214), (-1444964206)⟩,⟨2238265120, 2238265129⟩))) (.nd 354 (.lf
  (⟨(-3649572583), (-3649572577)⟩,⟨(-1586507722), (-1586507717)⟩,⟨1649567871, 1649567876⟩)) (.nd
  355 (.lf (⟨(-3056659422), (-3056659414)⟩,⟨(-1242182711), (-1242182702)⟩,⟨2769153989,
  2769153997⟩)) (.lf (⟨(-2581416225), (-2581416217)⟩,⟨(-1617939683), (-1617939674)⟩,⟨3046246171,
  3046246180⟩))))) (.nd 358 (.nd 357 (.lf (⟨(-2449081373), (-2449081368)⟩,⟨(-3438622899),
  (-3438622892)⟩,⟨847969548, 847969554⟩)) (.lf (⟨(-2573429204), (-2573429196)⟩,⟨(-3438634357),
  (-3438634351)⟩,⟨277025262, 277025267⟩))) (.nd 359 (.lf (⟨(-1956037599),
  (-1956037590)⟩,⟨(-3255202184), (-3255202175)⟩,⟨2034362297, 2034362305⟩)) (.nd 360 (.lf
  (⟨(-2238265129), (-2238265120)⟩,⟨(-3384766787), (-3384766779)⟩,⟨1444964206, 1444964214⟩)) (.lf
  (⟨(-3236075595), (-3236075589)⟩,⟨(-2669056889), (-2669056884)⟩,⟨980515691, 980515696⟩))))))))
  (.nd 381 (.nd 371 (.nd 366 (.nd 363 (.nd 362 (.lf (⟨(-2769153997),
  (-2769153989)⟩,⟨(-3056659422), (-3056659414)⟩,⟨1242182702, 1242182711⟩)) (.lf (⟨(-3046246180),
  (-3046246171)⟩,⟨(-2581416225), (-2581416217)⟩,⟨1617939674, 1617939683⟩))) (.nd 364 (.lf
  (⟨(-2433655382), (-2433655378)⟩,⟨(-2222811343), (-2222811336)⟩,⟨2774808200, 2774808206⟩)) (.nd
  365 (.lf (⟨(-2774808206), (-2774808200)⟩,⟨(-2433655382), (-2433655378)⟩,⟨2222811336,
  2222811343⟩)) (.lf (⟨(-2222811343), (-2222811336)⟩,⟨(-2774808206), (-2774808200)⟩,⟨2433655378,
  2433655382⟩))))) (.nd 368 (.nd 367 (.lf (⟨448236291, 448236297⟩,⟨2125192904,
  2125192909⟩,⟨(-3715659623), (-3715659615)⟩)) (.lf (⟨524074001, 524074006⟩,⟨1601111817,
  1601111824⟩,⟨(-3962696902), (-3962696896)⟩))) (.nd 369 (.lf (⟨0, 0⟩,⟨1848167640,
  1848167643⟩,⟨(-3886870650), (-3886870647)⟩)) (.nd 370 (.lf (⟨1673727667,
  1673727675⟩,⟨1011883870, 1011883879⟩,⟨(-3838721274), (-3838721265)⟩)) (.lf (⟨1095818494,
  1095818502⟩,⟨1324189778, 1324189787⟩,⟨(-3949696417), (-3949696409)⟩)))))) (.nd 376 (.nd 373 (.nd
  372 (.lf (⟨1586507717, 1586507722⟩,⟨1649567871, 1649567876⟩,⟨(-3649572583), (-3649572577)⟩))
  (.lf (⟨0, 0⟩,⟨669052178, 669052181⟩,⟨(-4255564607), (-4255564604)⟩))) (.nd 374 (.lf (⟨564929628,
  564929631⟩,⟨996082417, 996082420⟩,⟨(-4152477918), (-4152477915)⟩)) (.nd 375 (.lf (⟨583519088,
  583519091⟩,⟨338097915, 338097918⟩,⟨(-4255143894), (-4255143891)⟩)) (.lf (⟨3438634351,
  3438634357⟩,⟨(-277025267), (-277025262)⟩,⟨(-2573429204), (-2573429196)⟩))))) (.nd 378 (.nd 377
  (.lf (⟨3114727347, 3114727350⟩,⟨0, 0⟩,⟨(-2973155376), (-2973155373)⟩)) (.lf (⟨3438634351,
  3438634357⟩,⟨277025262, 277025267⟩,⟨(-2573429204), (-2573429196)⟩))) (.nd 379 (.lf (⟨2220781587,
  2220781595⟩,⟨(-673785963), (-673785954)⟩,⟨(-3629765270), (-3629765261)⟩)) (.nd 380 (.lf
  (⟨2707513702, 2707513710⟩,⟨(-328107369), (-328107360)⟩,⟨(-3334083627), (-3334083619)⟩)) (.lf
  (⟨2669056884, 2669056889⟩,⟨(-980515696), (-980515691)⟩,⟨(-3236075595), (-3236075589)⟩)))))))
  (.nd 391 (.nd 386 (.nd 383 (.nd 382 (.lf (⟨2669056884, 2669056889⟩,⟨980515691,
  980515696⟩,⟨(-3236075595), (-3236075589)⟩)) (.lf (⟨2707513702, 2707513710⟩,⟨328107360,
  328107369⟩,⟨(-3334083627), (-3334083619)⟩))) (.nd 384 (.lf (⟨2220781587, 2220781595⟩,⟨673785954,
  673785963⟩,⟨(-3629765270), (-3629765261)⟩)) (.nd 385 (.lf (⟨0, 0⟩,⟨(-1848167643),
  (-1848167640)⟩,⟨(-3886870650), (-3886870647)⟩)) (.lf (⟨524074001, 524074006⟩,⟨(-1601111824),
  (-1601111817)⟩,⟨(-3962696902), (-3962696896)⟩))))) (.nd 388 (.nd 387 (.lf (⟨448236291,
  448236297⟩,⟨(-2125192909), (-2125192904)⟩,⟨(-3715659623), (-3715659615)⟩)) (.lf (⟨583519088,
  583519091⟩,⟨(-338097918), (-338097915)⟩,⟨(-4255143894), (-4255143891)⟩))) (.nd 389 (.lf
  (⟨564929628, 564929631⟩,⟨(-996082420), (-996082417)⟩,⟨(-4152477918), (-4152477915)⟩)) (.nd 390
  (.lf (⟨0, 0⟩,⟨(-669052181), (-669052178)⟩,⟨(-4255564607), (-4255564604)⟩)) (.lf (⟨1586507717,
  1586507722⟩,⟨(-1649567876), (-1649567871)⟩,⟨(-3649572583), (-3649572577)⟩)))))) (.nd 396 (.nd
  393 (.nd 392 (.lf (⟨1095818494, 1095818502⟩,⟨(-1324189787), (-1324189778)⟩,⟨(-3949696417),
  (-3949696409)⟩)) (.lf (⟨1673727667, 1673727675⟩,⟨(-1011883879), (-1011883870)⟩,⟨(-3838721274),
  (-3838721265)⟩))) (.nd 394 (.lf (⟨1714925780, 1714925784⟩,⟨341152820, 341152827⟩,⟨(-3937737124),
  (-3937737118)⟩)) (.nd 395 (.lf (⟨1714925780, 1714925784⟩,⟨(-341152827),
  (-341152820)⟩,⟨(-3937737124), (-3937737118)⟩)) (.lf (⟨1162928917, 1162928920⟩,⟨0,
  0⟩,⟨(-4148581163), (-4148581160)⟩))))) (.nd 398 (.nd 397 (.lf (⟨(-524074006),
  (-524074001)⟩,⟨1601111817, 1601111824⟩,⟨(-3962696902), (-3962696896)⟩)) (.lf (⟨(-448236297),
  (-448236291)⟩,⟨2125192904, 2125192909⟩,⟨(-3715659623), (-3715659615)⟩))) (.nd 399 (.lf
  (⟨(-583519091), (-583519088)⟩,⟨338097915, 338097918⟩,⟨(-4255143894), (-4255143891)⟩)) (.nd 400
  (.lf (⟨(-564929631), (-564929628)⟩,⟨996082417, 996082420⟩,⟨(-4152477918), (-4152477915)⟩)) (.lf
  (⟨(-1586507722), (-1586507717)⟩,⟨1649567871, 1649567876⟩,⟨(-3649572583), (-3649572577)⟩))))))))
def i3VertGeoTree_c6 : LookupTree Vec3DI :=
  .nd 441 (.nd 421 (.nd 411 (.nd 406 (.nd 403 (.nd 402 (.lf (⟨(-1095818502),
  (-1095818494)⟩,⟨1324189778, 1324189787⟩,⟨(-3949696417), (-3949696409)⟩)) (.lf (⟨(-1673727675),
  (-1673727667)⟩,⟨1011883870, 1011883879⟩,⟨(-3838721274), (-3838721265)⟩))) (.nd 404 (.lf
  (⟨(-448236297), (-448236291)⟩,⟨(-2125192909), (-2125192904)⟩,⟨(-3715659623), (-3715659615)⟩))
  (.nd 405 (.lf (⟨(-524074006), (-524074001)⟩,⟨(-1601111824), (-1601111817)⟩,⟨(-3962696902),
  (-3962696896)⟩)) (.lf (⟨(-1673727675), (-1673727667)⟩,⟨(-1011883879),
  (-1011883870)⟩,⟨(-3838721274), (-3838721265)⟩))))) (.nd 408 (.nd 407 (.lf (⟨(-1095818502),
  (-1095818494)⟩,⟨(-1324189787), (-1324189778)⟩,⟨(-3949696417), (-3949696409)⟩)) (.lf
  (⟨(-1586507722), (-1586507717)⟩,⟨(-1649567876), (-1649567871)⟩,⟨(-3649572583), (-3649572577)⟩)))
  (.nd 409 (.lf (⟨(-564929631), (-564929628)⟩,⟨(-996082420), (-996082417)⟩,⟨(-4152477918),
  (-4152477915)⟩)) (.nd 410 (.lf (⟨(-583519091), (-583519088)⟩,⟨(-338097918),
  (-338097915)⟩,⟨(-4255143894), (-4255143891)⟩)) (.lf (⟨(-3438634357), (-3438634351)⟩,⟨277025262,
  277025267⟩,⟨(-2573429204), (-2573429196)⟩)))))) (.nd 416 (.nd 413 (.nd 412 (.lf (⟨(-3114727350),
  (-3114727347)⟩,⟨0, 0⟩,⟨(-2973155376), (-2973155373)⟩)) (.lf (⟨(-3438634357),
  (-3438634351)⟩,⟨(-277025267), (-277025262)⟩,⟨(-2573429204), (-2573429196)⟩))) (.nd 414 (.lf
  (⟨(-2220781595), (-2220781587)⟩,⟨673785954, 673785963⟩,⟨(-3629765270), (-3629765261)⟩)) (.nd 415
  (.lf (⟨(-2707513710), (-2707513702)⟩,⟨328107360, 328107369⟩,⟨(-3334083627), (-3334083619)⟩))
  (.lf (⟨(-2669056889), (-2669056884)⟩,⟨980515691, 980515696⟩,⟨(-3236075595), (-3236075589)⟩)))))
  (.nd 418 (.nd 417 (.lf (⟨(-2669056889), (-2669056884)⟩,⟨(-980515696),
  (-980515691)⟩,⟨(-3236075595), (-3236075589)⟩)) (.lf (⟨(-2707513710),
  (-2707513702)⟩,⟨(-328107369), (-328107360)⟩,⟨(-3334083627), (-3334083619)⟩))) (.nd 419 (.lf
  (⟨(-2220781595), (-2220781587)⟩,⟨(-673785963), (-673785954)⟩,⟨(-3629765270), (-3629765261)⟩))
  (.nd 420 (.lf (⟨(-1162928920), (-1162928917)⟩,⟨0, 0⟩,⟨(-4148581163), (-4148581160)⟩)) (.lf
  (⟨(-1714925784), (-1714925780)⟩,⟨(-341152827), (-341152820)⟩,⟨(-3937737124),
  (-3937737118)⟩))))))) (.nd 431 (.nd 426 (.nd 423 (.nd 422 (.lf (⟨(-1714925784),
  (-1714925780)⟩,⟨341152820, 341152827⟩,⟨(-3937737124), (-3937737118)⟩)) (.lf (⟨(-277025267),
  (-277025262)⟩,⟨2573429196, 2573429204⟩,⟨(-3438634357), (-3438634351)⟩))) (.nd 424 (.lf (⟨0,
  0⟩,⟨2973155373, 2973155376⟩,⟨(-3114727350), (-3114727347)⟩)) (.nd 425 (.lf (⟨277025262,
  277025267⟩,⟨2573429196, 2573429204⟩,⟨(-3438634357), (-3438634351)⟩)) (.lf (⟨(-673785963),
  (-673785954)⟩,⟨3629765261, 3629765270⟩,⟨(-2220781595), (-2220781587)⟩))))) (.nd 428 (.nd 427
  (.lf (⟨(-328107369), (-328107360)⟩,⟨3334083619, 3334083627⟩,⟨(-2707513710), (-2707513702)⟩))
  (.lf (⟨(-980515696), (-980515691)⟩,⟨3236075589, 3236075595⟩,⟨(-2669056889), (-2669056884)⟩)))
  (.nd 429 (.lf (⟨980515691, 980515696⟩,⟨3236075589, 3236075595⟩,⟨(-2669056889), (-2669056884)⟩))
  (.nd 430 (.lf (⟨328107360, 328107369⟩,⟨3334083619, 3334083627⟩,⟨(-2707513710), (-2707513702)⟩))
  (.lf (⟨673785954, 673785963⟩,⟨3629765261, 3629765270⟩,⟨(-2220781595), (-2220781587)⟩)))))) (.nd
  436 (.nd 433 (.nd 432 (.lf (⟨(-1601111824), (-1601111817)⟩,⟨3962696896,
  3962696902⟩,⟨(-524074006), (-524074001)⟩)) (.lf (⟨(-2125192909), (-2125192904)⟩,⟨3715659615,
  3715659623⟩,⟨(-448236297), (-448236291)⟩))) (.nd 434 (.lf (⟨(-338097918),
  (-338097915)⟩,⟨4255143891, 4255143894⟩,⟨(-583519091), (-583519088)⟩)) (.nd 435 (.lf
  (⟨(-996082420), (-996082417)⟩,⟨4152477915, 4152477918⟩,⟨(-564929631), (-564929628)⟩)) (.lf
  (⟨(-1649567876), (-1649567871)⟩,⟨3649572577, 3649572583⟩,⟨(-1586507722), (-1586507717)⟩)))))
  (.nd 438 (.nd 437 (.lf (⟨(-1324189787), (-1324189778)⟩,⟨3949696409, 3949696417⟩,⟨(-1095818502),
  (-1095818494)⟩)) (.lf (⟨(-1011883879), (-1011883870)⟩,⟨3838721265, 3838721274⟩,⟨(-1673727675),
  (-1673727667)⟩))) (.nd 439 (.lf (⟨2125192904, 2125192909⟩,⟨3715659615,
  3715659623⟩,⟨(-448236297), (-448236291)⟩)) (.nd 440 (.lf (⟨1601111817, 1601111824⟩,⟨3962696896,
  3962696902⟩,⟨(-524074006), (-524074001)⟩)) (.lf (⟨1011883870, 1011883879⟩,⟨3838721265,
  3838721274⟩,⟨(-1673727675), (-1673727667)⟩)))))))) (.nd 461 (.nd 451 (.nd 446 (.nd 443 (.nd 442
  (.lf (⟨1324189778, 1324189787⟩,⟨3949696409, 3949696417⟩,⟨(-1095818502), (-1095818494)⟩)) (.lf
  (⟨1649567871, 1649567876⟩,⟨3649572577, 3649572583⟩,⟨(-1586507722), (-1586507717)⟩))) (.nd 444
  (.lf (⟨996082417, 996082420⟩,⟨4152477915, 4152477918⟩,⟨(-564929631), (-564929628)⟩)) (.nd 445
  (.lf (⟨338097915, 338097918⟩,⟨4255143891, 4255143894⟩,⟨(-583519091), (-583519088)⟩)) (.lf
  (⟨(-341152827), (-341152820)⟩,⟨3937737118, 3937737124⟩,⟨(-1714925784), (-1714925780)⟩))))) (.nd
  448 (.nd 447 (.lf (⟨0, 0⟩,⟨4148581160, 4148581163⟩,⟨(-1162928920), (-1162928917)⟩)) (.lf
  (⟨341152820, 341152827⟩,⟨3937737118, 3937737124⟩,⟨(-1714925784), (-1714925780)⟩))) (.nd 449 (.lf
  (⟨847969548, 847969554⟩,⟨2449081368, 2449081373⟩,⟨(-3438622899), (-3438622892)⟩)) (.nd 450 (.lf
  (⟨1617939674, 1617939683⟩,⟨3046246171, 3046246180⟩,⟨(-2581416225), (-2581416217)⟩)) (.lf
  (⟨1242182702, 1242182711⟩,⟨2769153989, 2769153997⟩,⟨(-3056659422), (-3056659414)⟩)))))) (.nd 456
  (.nd 453 (.nd 452 (.lf (⟨1444964206, 1444964214⟩,⟨2238265120, 2238265129⟩,⟨(-3384766787),
  (-3384766779)⟩)) (.lf (⟨2034362297, 2034362305⟩,⟨1956037590, 1956037599⟩,⟨(-3255202184),
  (-3255202175)⟩))) (.nd 454 (.lf (⟨2573429196, 2573429204⟩,⟨3438634351,
  3438634357⟩,⟨(-277025267), (-277025262)⟩)) (.nd 455 (.lf (⟨2449081368, 2449081373⟩,⟨3438622892,
  3438622899⟩,⟨(-847969554), (-847969548)⟩)) (.lf (⟨3046246171, 3046246180⟩,⟨2581416217,
  2581416225⟩,⟨(-1617939683), (-1617939674)⟩))))) (.nd 458 (.nd 457 (.lf (⟨2769153989,
  2769153997⟩,⟨3056659414, 3056659422⟩,⟨(-1242182711), (-1242182702)⟩)) (.lf (⟨3236075589,
  3236075595⟩,⟨2669056884, 2669056889⟩,⟨(-980515696), (-980515691)⟩))) (.nd 459 (.lf (⟨2238265120,
  2238265129⟩,⟨3384766779, 3384766787⟩,⟨(-1444964214), (-1444964206)⟩)) (.nd 460 (.lf
  (⟨1956037590, 1956037599⟩,⟨3255202175, 3255202184⟩,⟨(-2034362305), (-2034362297)⟩)) (.lf
  (⟨3438622892, 3438622899⟩,⟨847969548, 847969554⟩,⟨(-2449081373), (-2449081368)⟩))))))) (.nd 471
  (.nd 466 (.nd 463 (.nd 462 (.lf (⟨3715659615, 3715659623⟩,⟨448236291, 448236297⟩,⟨(-2125192909),
  (-2125192904)⟩)) (.lf (⟨2581416217, 2581416225⟩,⟨1617939674, 1617939683⟩,⟨(-3046246180),
  (-3046246171)⟩))) (.nd 464 (.lf (⟨3056659414, 3056659422⟩,⟨1242182702,
  1242182711⟩,⟨(-2769153997), (-2769153989)⟩)) (.nd 465 (.lf (⟨3649572577,
  3649572583⟩,⟨1586507717, 1586507722⟩,⟨(-1649567876), (-1649567871)⟩)) (.lf (⟨3384766779,
  3384766787⟩,⟨1444964206, 1444964214⟩,⟨(-2238265129), (-2238265120)⟩))))) (.nd 468 (.nd 467 (.lf
  (⟨3255202175, 3255202184⟩,⟨2034362297, 2034362305⟩,⟨(-1956037599), (-1956037590)⟩)) (.lf
  (⟨2222811336, 2222811343⟩,⟨2774808200, 2774808206⟩,⟨(-2433655382), (-2433655378)⟩))) (.nd 469
  (.lf (⟨2774808200, 2774808206⟩,⟨2433655378, 2433655382⟩,⟨(-2222811343), (-2222811336)⟩)) (.nd
  470 (.lf (⟨2433655378, 2433655382⟩,⟨2222811336, 2222811343⟩,⟨(-2774808206), (-2774808200)⟩))
  (.lf (⟨(-847969554), (-847969548)⟩,⟨2449081368, 2449081373⟩,⟨(-3438622899), (-3438622892)⟩))))))
  (.nd 476 (.nd 473 (.nd 472 (.lf (⟨(-2034362305), (-2034362297)⟩,⟨1956037590,
  1956037599⟩,⟨(-3255202184), (-3255202175)⟩)) (.lf (⟨(-1444964214), (-1444964206)⟩,⟨2238265120,
  2238265129⟩,⟨(-3384766787), (-3384766779)⟩))) (.nd 474 (.lf (⟨(-1242182711),
  (-1242182702)⟩,⟨2769153989, 2769153997⟩,⟨(-3056659422), (-3056659414)⟩)) (.nd 475 (.lf
  (⟨(-1617939683), (-1617939674)⟩,⟨3046246171, 3046246180⟩,⟨(-2581416225), (-2581416217)⟩)) (.lf
  (⟨(-3715659623), (-3715659615)⟩,⟨448236291, 448236297⟩,⟨(-2125192909), (-2125192904)⟩))))) (.nd
  478 (.nd 477 (.lf (⟨(-3438622899), (-3438622892)⟩,⟨847969548, 847969554⟩,⟨(-2449081373),
  (-2449081368)⟩)) (.lf (⟨(-3255202184), (-3255202175)⟩,⟨2034362297, 2034362305⟩,⟨(-1956037599),
  (-1956037590)⟩))) (.nd 479 (.lf (⟨(-3384766787), (-3384766779)⟩,⟨1444964206,
  1444964214⟩,⟨(-2238265129), (-2238265120)⟩)) (.nd 480 (.lf (⟨(-3649572583),
  (-3649572577)⟩,⟨1586507717, 1586507722⟩,⟨(-1649567876), (-1649567871)⟩)) (.lf (⟨(-3056659422),
  (-3056659414)⟩,⟨1242182702, 1242182711⟩,⟨(-2769153997), (-2769153989)⟩))))))))
def i3VertGeoTree_c7 : LookupTree Vec3DI :=
  .nd 521 (.nd 501 (.nd 491 (.nd 486 (.nd 483 (.nd 482 (.lf (⟨(-2581416225),
  (-2581416217)⟩,⟨1617939674, 1617939683⟩,⟨(-3046246180), (-3046246171)⟩)) (.lf (⟨(-2449081373),
  (-2449081368)⟩,⟨3438622892, 3438622899⟩,⟨(-847969554), (-847969548)⟩))) (.nd 484 (.lf
  (⟨(-2573429204), (-2573429196)⟩,⟨3438634351, 3438634357⟩,⟨(-277025267), (-277025262)⟩)) (.nd 485
  (.lf (⟨(-1956037599), (-1956037590)⟩,⟨3255202175, 3255202184⟩,⟨(-2034362305), (-2034362297)⟩))
  (.lf (⟨(-2238265129), (-2238265120)⟩,⟨3384766779, 3384766787⟩,⟨(-1444964214),
  (-1444964206)⟩))))) (.nd 488 (.nd 487 (.lf (⟨(-3236075595), (-3236075589)⟩,⟨2669056884,
  2669056889⟩,⟨(-980515696), (-980515691)⟩)) (.lf (⟨(-2769153997), (-2769153989)⟩,⟨3056659414,
  3056659422⟩,⟨(-1242182711), (-1242182702)⟩))) (.nd 489 (.lf (⟨(-3046246180),
  (-3046246171)⟩,⟨2581416217, 2581416225⟩,⟨(-1617939683), (-1617939674)⟩)) (.nd 490 (.lf
  (⟨(-2433655382), (-2433655378)⟩,⟨2222811336, 2222811343⟩,⟨(-2774808206), (-2774808200)⟩)) (.lf
  (⟨(-2774808206), (-2774808200)⟩,⟨2433655378, 2433655382⟩,⟨(-2222811343), (-2222811336)⟩))))))
  (.nd 496 (.nd 493 (.nd 492 (.lf (⟨(-2222811343), (-2222811336)⟩,⟨2774808200,
  2774808206⟩,⟨(-2433655382), (-2433655378)⟩)) (.lf (⟨277025262, 277025267⟩,⟨(-2573429204),
  (-2573429196)⟩,⟨(-3438634357), (-3438634351)⟩))) (.nd 494 (.lf (⟨0, 0⟩,⟨(-2973155376),
  (-2973155373)⟩,⟨(-3114727350), (-3114727347)⟩)) (.nd 495 (.lf (⟨(-277025267),
  (-277025262)⟩,⟨(-2573429204), (-2573429196)⟩,⟨(-3438634357), (-3438634351)⟩)) (.lf (⟨673785954,
  673785963⟩,⟨(-3629765270), (-3629765261)⟩,⟨(-2220781595), (-2220781587)⟩))))) (.nd 498 (.nd 497
  (.lf (⟨328107360, 328107369⟩,⟨(-3334083627), (-3334083619)⟩,⟨(-2707513710), (-2707513702)⟩))
  (.lf (⟨980515691, 980515696⟩,⟨(-3236075595), (-3236075589)⟩,⟨(-2669056889), (-2669056884)⟩)))
  (.nd 499 (.lf (⟨(-980515696), (-980515691)⟩,⟨(-3236075595), (-3236075589)⟩,⟨(-2669056889),
  (-2669056884)⟩)) (.nd 500 (.lf (⟨(-328107369), (-328107360)⟩,⟨(-3334083627),
  (-3334083619)⟩,⟨(-2707513710), (-2707513702)⟩)) (.lf (⟨(-673785963),
  (-673785954)⟩,⟨(-3629765270), (-3629765261)⟩,⟨(-2220781595), (-2220781587)⟩))))))) (.nd 511 (.nd
  506 (.nd 503 (.nd 502 (.lf (⟨1601111817, 1601111824⟩,⟨(-3962696902),
  (-3962696896)⟩,⟨(-524074006), (-524074001)⟩)) (.lf (⟨2125192904, 2125192909⟩,⟨(-3715659623),
  (-3715659615)⟩,⟨(-448236297), (-448236291)⟩))) (.nd 504 (.lf (⟨338097915,
  338097918⟩,⟨(-4255143894), (-4255143891)⟩,⟨(-583519091), (-583519088)⟩)) (.nd 505 (.lf
  (⟨996082417, 996082420⟩,⟨(-4152477918), (-4152477915)⟩,⟨(-564929631), (-564929628)⟩)) (.lf
  (⟨1649567871, 1649567876⟩,⟨(-3649572583), (-3649572577)⟩,⟨(-1586507722), (-1586507717)⟩)))))
  (.nd 508 (.nd 507 (.lf (⟨1324189778, 1324189787⟩,⟨(-3949696417), (-3949696409)⟩,⟨(-1095818502),
  (-1095818494)⟩)) (.lf (⟨1011883870, 1011883879⟩,⟨(-3838721274), (-3838721265)⟩,⟨(-1673727675),
  (-1673727667)⟩))) (.nd 509 (.lf (⟨(-2125192909), (-2125192904)⟩,⟨(-3715659623),
  (-3715659615)⟩,⟨(-448236297), (-448236291)⟩)) (.nd 510 (.lf (⟨(-1601111824),
  (-1601111817)⟩,⟨(-3962696902), (-3962696896)⟩,⟨(-524074006), (-524074001)⟩)) (.lf
  (⟨(-1011883879), (-1011883870)⟩,⟨(-3838721274), (-3838721265)⟩,⟨(-1673727675),
  (-1673727667)⟩)))))) (.nd 516 (.nd 513 (.nd 512 (.lf (⟨(-1324189787),
  (-1324189778)⟩,⟨(-3949696417), (-3949696409)⟩,⟨(-1095818502), (-1095818494)⟩)) (.lf
  (⟨(-1649567876), (-1649567871)⟩,⟨(-3649572583), (-3649572577)⟩,⟨(-1586507722), (-1586507717)⟩)))
  (.nd 514 (.lf (⟨(-996082420), (-996082417)⟩,⟨(-4152477918), (-4152477915)⟩,⟨(-564929631),
  (-564929628)⟩)) (.nd 515 (.lf (⟨(-338097918), (-338097915)⟩,⟨(-4255143894),
  (-4255143891)⟩,⟨(-583519091), (-583519088)⟩)) (.lf (⟨341152820, 341152827⟩,⟨(-3937737124),
  (-3937737118)⟩,⟨(-1714925784), (-1714925780)⟩))))) (.nd 518 (.nd 517 (.lf (⟨0,
  0⟩,⟨(-4148581163), (-4148581160)⟩,⟨(-1162928920), (-1162928917)⟩)) (.lf (⟨(-341152827),
  (-341152820)⟩,⟨(-3937737124), (-3937737118)⟩,⟨(-1714925784), (-1714925780)⟩))) (.nd 519 (.lf
  (⟨847969548, 847969554⟩,⟨(-2449081373), (-2449081368)⟩,⟨(-3438622899), (-3438622892)⟩)) (.nd 520
  (.lf (⟨2034362297, 2034362305⟩,⟨(-1956037599), (-1956037590)⟩,⟨(-3255202184), (-3255202175)⟩))
  (.lf (⟨1444964206, 1444964214⟩,⟨(-2238265129), (-2238265120)⟩,⟨(-3384766787),
  (-3384766779)⟩)))))))) (.nd 541 (.nd 531 (.nd 526 (.nd 523 (.nd 522 (.lf (⟨1242182702,
  1242182711⟩,⟨(-2769153997), (-2769153989)⟩,⟨(-3056659422), (-3056659414)⟩)) (.lf (⟨1617939674,
  1617939683⟩,⟨(-3046246180), (-3046246171)⟩,⟨(-2581416225), (-2581416217)⟩))) (.nd 524 (.lf
  (⟨3715659615, 3715659623⟩,⟨(-448236297), (-448236291)⟩,⟨(-2125192909), (-2125192904)⟩)) (.nd 525
  (.lf (⟨3438622892, 3438622899⟩,⟨(-847969554), (-847969548)⟩,⟨(-2449081373), (-2449081368)⟩))
  (.lf (⟨3255202175, 3255202184⟩,⟨(-2034362305), (-2034362297)⟩,⟨(-1956037599),
  (-1956037590)⟩))))) (.nd 528 (.nd 527 (.lf (⟨3384766779, 3384766787⟩,⟨(-1444964214),
  (-1444964206)⟩,⟨(-2238265129), (-2238265120)⟩)) (.lf (⟨3649572577, 3649572583⟩,⟨(-1586507722),
  (-1586507717)⟩,⟨(-1649567876), (-1649567871)⟩))) (.nd 529 (.lf (⟨3056659414,
  3056659422⟩,⟨(-1242182711), (-1242182702)⟩,⟨(-2769153997), (-2769153989)⟩)) (.nd 530 (.lf
  (⟨2581416217, 2581416225⟩,⟨(-1617939683), (-1617939674)⟩,⟨(-3046246180), (-3046246171)⟩)) (.lf
  (⟨2449081368, 2449081373⟩,⟨(-3438622899), (-3438622892)⟩,⟨(-847969554), (-847969548)⟩)))))) (.nd
  536 (.nd 533 (.nd 532 (.lf (⟨2573429196, 2573429204⟩,⟨(-3438634357),
  (-3438634351)⟩,⟨(-277025267), (-277025262)⟩)) (.lf (⟨1956037590, 1956037599⟩,⟨(-3255202184),
  (-3255202175)⟩,⟨(-2034362305), (-2034362297)⟩))) (.nd 534 (.lf (⟨2238265120,
  2238265129⟩,⟨(-3384766787), (-3384766779)⟩,⟨(-1444964214), (-1444964206)⟩)) (.nd 535 (.lf
  (⟨3236075589, 3236075595⟩,⟨(-2669056889), (-2669056884)⟩,⟨(-980515696), (-980515691)⟩)) (.lf
  (⟨2769153989, 2769153997⟩,⟨(-3056659422), (-3056659414)⟩,⟨(-1242182711), (-1242182702)⟩)))))
  (.nd 538 (.nd 537 (.lf (⟨3046246171, 3046246180⟩,⟨(-2581416225), (-2581416217)⟩,⟨(-1617939683),
  (-1617939674)⟩)) (.lf (⟨2433655378, 2433655382⟩,⟨(-2222811343), (-2222811336)⟩,⟨(-2774808206),
  (-2774808200)⟩))) (.nd 539 (.lf (⟨2774808200, 2774808206⟩,⟨(-2433655382),
  (-2433655378)⟩,⟨(-2222811343), (-2222811336)⟩)) (.nd 540 (.lf (⟨2222811336,
  2222811343⟩,⟨(-2774808206), (-2774808200)⟩,⟨(-2433655382), (-2433655378)⟩)) (.lf (⟨(-847969554),
  (-847969548)⟩,⟨(-2449081373), (-2449081368)⟩,⟨(-3438622899), (-3438622892)⟩))))))) (.nd 551 (.nd
  546 (.nd 543 (.nd 542 (.lf (⟨(-1617939683), (-1617939674)⟩,⟨(-3046246180),
  (-3046246171)⟩,⟨(-2581416225), (-2581416217)⟩)) (.lf (⟨(-1242182711),
  (-1242182702)⟩,⟨(-2769153997), (-2769153989)⟩,⟨(-3056659422), (-3056659414)⟩))) (.nd 544 (.lf
  (⟨(-1444964214), (-1444964206)⟩,⟨(-2238265129), (-2238265120)⟩,⟨(-3384766787), (-3384766779)⟩))
  (.nd 545 (.lf (⟨(-2034362305), (-2034362297)⟩,⟨(-1956037599), (-1956037590)⟩,⟨(-3255202184),
  (-3255202175)⟩)) (.lf (⟨(-2573429204), (-2573429196)⟩,⟨(-3438634357),
  (-3438634351)⟩,⟨(-277025267), (-277025262)⟩))))) (.nd 548 (.nd 547 (.lf (⟨(-2449081373),
  (-2449081368)⟩,⟨(-3438622899), (-3438622892)⟩,⟨(-847969554), (-847969548)⟩)) (.lf
  (⟨(-3046246180), (-3046246171)⟩,⟨(-2581416225), (-2581416217)⟩,⟨(-1617939683), (-1617939674)⟩)))
  (.nd 549 (.lf (⟨(-2769153997), (-2769153989)⟩,⟨(-3056659422), (-3056659414)⟩,⟨(-1242182711),
  (-1242182702)⟩)) (.nd 550 (.lf (⟨(-3236075595), (-3236075589)⟩,⟨(-2669056889),
  (-2669056884)⟩,⟨(-980515696), (-980515691)⟩)) (.lf (⟨(-2238265129),
  (-2238265120)⟩,⟨(-3384766787), (-3384766779)⟩,⟨(-1444964214), (-1444964206)⟩)))))) (.nd 556 (.nd
  553 (.nd 552 (.lf (⟨(-1956037599), (-1956037590)⟩,⟨(-3255202184), (-3255202175)⟩,⟨(-2034362305),
  (-2034362297)⟩)) (.lf (⟨(-3438622899), (-3438622892)⟩,⟨(-847969554),
  (-847969548)⟩,⟨(-2449081373), (-2449081368)⟩))) (.nd 554 (.lf (⟨(-3715659623),
  (-3715659615)⟩,⟨(-448236297), (-448236291)⟩,⟨(-2125192909), (-2125192904)⟩)) (.nd 555 (.lf
  (⟨(-2581416225), (-2581416217)⟩,⟨(-1617939683), (-1617939674)⟩,⟨(-3046246180), (-3046246171)⟩))
  (.lf (⟨(-3056659422), (-3056659414)⟩,⟨(-1242182711), (-1242182702)⟩,⟨(-2769153997),
  (-2769153989)⟩))))) (.nd 558 (.nd 557 (.lf (⟨(-3649572583), (-3649572577)⟩,⟨(-1586507722),
  (-1586507717)⟩,⟨(-1649567876), (-1649567871)⟩)) (.lf (⟨(-3384766787),
  (-3384766779)⟩,⟨(-1444964214), (-1444964206)⟩,⟨(-2238265129), (-2238265120)⟩))) (.nd 559 (.lf
  (⟨(-3255202184), (-3255202175)⟩,⟨(-2034362305), (-2034362297)⟩,⟨(-1956037599), (-1956037590)⟩))
  (.nd 560 (.lf (⟨(-2222811343), (-2222811336)⟩,⟨(-2774808206), (-2774808200)⟩,⟨(-2433655382),
  (-2433655378)⟩)) (.lf (⟨(-2774808206), (-2774808200)⟩,⟨(-2433655382),
  (-2433655378)⟩,⟨(-2222811343), (-2222811336)⟩))))))))
def i3VertGeoTree_c8 : LookupTree Vec3DI :=
  .nd 581 (.nd 571 (.nd 566 (.nd 563 (.nd 562 (.lf (⟨(-2433655382), (-2433655378)⟩,⟨(-2222811343),
  (-2222811336)⟩,⟨(-2774808206), (-2774808200)⟩)) (.lf (⟨2973155373, 2973155376⟩,⟨3114727347,
  3114727350⟩,⟨0, 0⟩))) (.nd 564 (.lf (⟨3629765261, 3629765270⟩,⟨2220781587,
  2220781595⟩,⟨673785954, 673785963⟩)) (.nd 565 (.lf (⟨3334083619, 3334083627⟩,⟨2707513702,
  2707513710⟩,⟨328107360, 328107369⟩)) (.lf (⟨3334083619, 3334083627⟩,⟨2707513702,
  2707513710⟩,⟨(-328107369), (-328107360)⟩))))) (.nd 568 (.nd 567 (.lf (⟨3629765261,
  3629765270⟩,⟨2220781587, 2220781595⟩,⟨(-673785963), (-673785954)⟩)) (.lf (⟨3886870647,
  3886870650⟩,⟨0, 0⟩,⟨1848167640, 1848167643⟩))) (.nd 569 (.lf (⟨3962696896,
  3962696902⟩,⟨524074001, 524074006⟩,⟨1601111817, 1601111824⟩)) (.nd 570 (.lf (⟨4255143891,
  4255143894⟩,⟨583519088, 583519091⟩,⟨338097915, 338097918⟩)) (.lf (⟨4152477915,
  4152477918⟩,⟨564929628, 564929631⟩,⟨996082417, 996082420⟩)))))) (.nd 576 (.nd 573 (.nd 572 (.lf
  (⟨4255564604, 4255564607⟩,⟨0, 0⟩,⟨669052178, 669052181⟩)) (.lf (⟨3949696409,
  3949696417⟩,⟨1095818494, 1095818502⟩,⟨1324189778, 1324189787⟩))) (.nd 574 (.lf (⟨3838721265,
  3838721274⟩,⟨1673727667, 1673727675⟩,⟨1011883870, 1011883879⟩)) (.nd 575 (.lf (⟨3962696896,
  3962696902⟩,⟨524074001, 524074006⟩,⟨(-1601111824), (-1601111817)⟩)) (.lf (⟨3886870647,
  3886870650⟩,⟨0, 0⟩,⟨(-1848167643), (-1848167640)⟩))))) (.nd 578 (.nd 577 (.lf (⟨3838721265,
  3838721274⟩,⟨1673727667, 1673727675⟩,⟨(-1011883879), (-1011883870)⟩)) (.lf (⟨3949696409,
  3949696417⟩,⟨1095818494, 1095818502⟩,⟨(-1324189787), (-1324189778)⟩))) (.nd 579 (.lf
  (⟨4255564604, 4255564607⟩,⟨0, 0⟩,⟨(-669052181), (-669052178)⟩)) (.nd 580 (.lf (⟨4152477915,
  4152477918⟩,⟨564929628, 564929631⟩,⟨(-996082420), (-996082417)⟩)) (.lf (⟨4255143891,
  4255143894⟩,⟨583519088, 583519091⟩,⟨(-338097918), (-338097915)⟩))))))) (.nd 591 (.nd 586 (.nd
  583 (.nd 582 (.lf (⟨3937737118, 3937737124⟩,⟨1714925780, 1714925784⟩,⟨341152820, 341152827⟩))
  (.lf (⟨4148581160, 4148581163⟩,⟨1162928917, 1162928920⟩,⟨0, 0⟩))) (.nd 584 (.lf (⟨3937737118,
  3937737124⟩,⟨1714925780, 1714925784⟩,⟨(-341152827), (-341152820)⟩)) (.nd 585 (.lf
  (⟨(-2973155376), (-2973155373)⟩,⟨3114727347, 3114727350⟩,⟨0, 0⟩)) (.lf (⟨(-3629765270),
  (-3629765261)⟩,⟨2220781587, 2220781595⟩,⟨(-673785963), (-673785954)⟩))))) (.nd 588 (.nd 587 (.lf
  (⟨(-3334083627), (-3334083619)⟩,⟨2707513702, 2707513710⟩,⟨(-328107369), (-328107360)⟩)) (.lf
  (⟨(-3334083627), (-3334083619)⟩,⟨2707513702, 2707513710⟩,⟨328107360, 328107369⟩))) (.nd 589 (.lf
  (⟨(-3629765270), (-3629765261)⟩,⟨2220781587, 2220781595⟩,⟨673785954, 673785963⟩)) (.nd 590 (.lf
  (⟨(-3886870650), (-3886870647)⟩,⟨0, 0⟩,⟨(-1848167643), (-1848167640)⟩)) (.lf (⟨(-3962696902),
  (-3962696896)⟩,⟨524074001, 524074006⟩,⟨(-1601111824), (-1601111817)⟩)))))) (.nd 596 (.nd 593
  (.nd 592 (.lf (⟨(-4255143894), (-4255143891)⟩,⟨583519088, 583519091⟩,⟨(-338097918),
  (-338097915)⟩)) (.lf (⟨(-4152477918), (-4152477915)⟩,⟨564929628, 564929631⟩,⟨(-996082420),
  (-996082417)⟩))) (.nd 594 (.lf (⟨(-4255564607), (-4255564604)⟩,⟨0, 0⟩,⟨(-669052181),
  (-669052178)⟩)) (.nd 595 (.lf (⟨(-3949696417), (-3949696409)⟩,⟨1095818494,
  1095818502⟩,⟨(-1324189787), (-1324189778)⟩)) (.lf (⟨(-3838721274), (-3838721265)⟩,⟨1673727667,
  1673727675⟩,⟨(-1011883879), (-1011883870)⟩))))) (.nd 598 (.nd 597 (.lf (⟨(-3962696902),
  (-3962696896)⟩,⟨524074001, 524074006⟩,⟨1601111817, 1601111824⟩)) (.lf (⟨(-3886870650),
  (-3886870647)⟩,⟨0, 0⟩,⟨1848167640, 1848167643⟩))) (.nd 599 (.lf (⟨(-3838721274),
  (-3838721265)⟩,⟨1673727667, 1673727675⟩,⟨1011883870, 1011883879⟩)) (.nd 600 (.lf
  (⟨(-3949696417), (-3949696409)⟩,⟨1095818494, 1095818502⟩,⟨1324189778, 1324189787⟩)) (.lf
  (⟨(-4255564607), (-4255564604)⟩,⟨0, 0⟩,⟨669052178, 669052181⟩)))))))
def i3VertGeoTree_c9 : LookupTree Vec3DI :=
  .nd 621 (.nd 611 (.nd 606 (.nd 603 (.nd 602 (.lf (⟨(-4152477918), (-4152477915)⟩,⟨564929628,
  564929631⟩,⟨996082417, 996082420⟩)) (.lf (⟨(-4255143894), (-4255143891)⟩,⟨583519088,
  583519091⟩,⟨338097915, 338097918⟩))) (.nd 604 (.lf (⟨(-3937737124), (-3937737118)⟩,⟨1714925780,
  1714925784⟩,⟨(-341152827), (-341152820)⟩)) (.nd 605 (.lf (⟨(-4148581163),
  (-4148581160)⟩,⟨1162928917, 1162928920⟩,⟨0, 0⟩)) (.lf (⟨(-3937737124),
  (-3937737118)⟩,⟨1714925780, 1714925784⟩,⟨341152820, 341152827⟩))))) (.nd 608 (.nd 607 (.lf
  (⟨2973155373, 2973155376⟩,⟨(-3114727350), (-3114727347)⟩,⟨0, 0⟩)) (.lf (⟨3629765261,
  3629765270⟩,⟨(-2220781595), (-2220781587)⟩,⟨(-673785963), (-673785954)⟩))) (.nd 609 (.lf
  (⟨3334083619, 3334083627⟩,⟨(-2707513710), (-2707513702)⟩,⟨(-328107369), (-328107360)⟩)) (.nd 610
  (.lf (⟨3334083619, 3334083627⟩,⟨(-2707513710), (-2707513702)⟩,⟨328107360, 328107369⟩)) (.lf
  (⟨3629765261, 3629765270⟩,⟨(-2220781595), (-2220781587)⟩,⟨673785954, 673785963⟩)))))) (.nd 616
  (.nd 613 (.nd 612 (.lf (⟨3962696896, 3962696902⟩,⟨(-524074006), (-524074001)⟩,⟨(-1601111824),
  (-1601111817)⟩)) (.lf (⟨4255143891, 4255143894⟩,⟨(-583519091), (-583519088)⟩,⟨(-338097918),
  (-338097915)⟩))) (.nd 614 (.lf (⟨4152477915, 4152477918⟩,⟨(-564929631),
  (-564929628)⟩,⟨(-996082420), (-996082417)⟩)) (.nd 615 (.lf (⟨3949696409,
  3949696417⟩,⟨(-1095818502), (-1095818494)⟩,⟨(-1324189787), (-1324189778)⟩)) (.lf (⟨3838721265,
  3838721274⟩,⟨(-1673727675), (-1673727667)⟩,⟨(-1011883879), (-1011883870)⟩))))) (.nd 618 (.nd 617
  (.lf (⟨3962696896, 3962696902⟩,⟨(-524074006), (-524074001)⟩,⟨1601111817, 1601111824⟩)) (.lf
  (⟨3838721265, 3838721274⟩,⟨(-1673727675), (-1673727667)⟩,⟨1011883870, 1011883879⟩))) (.nd 619
  (.lf (⟨3949696409, 3949696417⟩,⟨(-1095818502), (-1095818494)⟩,⟨1324189778, 1324189787⟩)) (.nd
  620 (.lf (⟨4152477915, 4152477918⟩,⟨(-564929631), (-564929628)⟩,⟨996082417, 996082420⟩)) (.lf
  (⟨4255143891, 4255143894⟩,⟨(-583519091), (-583519088)⟩,⟨338097915, 338097918⟩))))))) (.nd 631
  (.nd 626 (.nd 623 (.nd 622 (.lf (⟨3937737118, 3937737124⟩,⟨(-1714925784),
  (-1714925780)⟩,⟨(-341152827), (-341152820)⟩)) (.lf (⟨4148581160, 4148581163⟩,⟨(-1162928920),
  (-1162928917)⟩,⟨0, 0⟩))) (.nd 624 (.lf (⟨3937737118, 3937737124⟩,⟨(-1714925784),
  (-1714925780)⟩,⟨341152820, 341152827⟩)) (.nd 625 (.lf (⟨(-2973155376),
  (-2973155373)⟩,⟨(-3114727350), (-3114727347)⟩,⟨0, 0⟩)) (.lf (⟨(-3629765270),
  (-3629765261)⟩,⟨(-2220781595), (-2220781587)⟩,⟨673785954, 673785963⟩))))) (.nd 628 (.nd 627 (.lf
  (⟨(-3334083627), (-3334083619)⟩,⟨(-2707513710), (-2707513702)⟩,⟨328107360, 328107369⟩)) (.lf
  (⟨(-3334083627), (-3334083619)⟩,⟨(-2707513710), (-2707513702)⟩,⟨(-328107369), (-328107360)⟩)))
  (.nd 629 (.lf (⟨(-3629765270), (-3629765261)⟩,⟨(-2220781595), (-2220781587)⟩,⟨(-673785963),
  (-673785954)⟩)) (.nd 630 (.lf (⟨(-3962696902), (-3962696896)⟩,⟨(-524074006),
  (-524074001)⟩,⟨1601111817, 1601111824⟩)) (.lf (⟨(-4255143894), (-4255143891)⟩,⟨(-583519091),
  (-583519088)⟩,⟨338097915, 338097918⟩)))))) (.nd 636 (.nd 633 (.nd 632 (.lf (⟨(-4152477918),
  (-4152477915)⟩,⟨(-564929631), (-564929628)⟩,⟨996082417, 996082420⟩)) (.lf (⟨(-3949696417),
  (-3949696409)⟩,⟨(-1095818502), (-1095818494)⟩,⟨1324189778, 1324189787⟩))) (.nd 634 (.lf
  (⟨(-3838721274), (-3838721265)⟩,⟨(-1673727675), (-1673727667)⟩,⟨1011883870, 1011883879⟩)) (.nd
  635 (.lf (⟨(-3962696902), (-3962696896)⟩,⟨(-524074006), (-524074001)⟩,⟨(-1601111824),
  (-1601111817)⟩)) (.lf (⟨(-3838721274), (-3838721265)⟩,⟨(-1673727675),
  (-1673727667)⟩,⟨(-1011883879), (-1011883870)⟩))))) (.nd 639 (.nd 637 (.lf (⟨(-3949696417),
  (-3949696409)⟩,⟨(-1095818502), (-1095818494)⟩,⟨(-1324189787), (-1324189778)⟩)) (.nd 638 (.lf
  (⟨(-4152477918), (-4152477915)⟩,⟨(-564929631), (-564929628)⟩,⟨(-996082420), (-996082417)⟩)) (.lf
  (⟨(-4255143894), (-4255143891)⟩,⟨(-583519091), (-583519088)⟩,⟨(-338097918), (-338097915)⟩))))
  (.nd 640 (.lf (⟨(-3937737124), (-3937737118)⟩,⟨(-1714925784), (-1714925780)⟩,⟨341152820,
  341152827⟩)) (.nd 641 (.lf (⟨(-4148581163), (-4148581160)⟩,⟨(-1162928920), (-1162928917)⟩,⟨0,
  0⟩)) (.lf (⟨(-3937737124), (-3937737118)⟩,⟨(-1714925784), (-1714925780)⟩,⟨(-341152827),
  (-341152820)⟩)))))))
def i3VertGeoTree : LookupTree Vec3DI :=
  .nd 321 (.nd 160 (.nd 80 i3VertGeoTree_c0 i3VertGeoTree_c1) (.nd 240 i3VertGeoTree_c2 (.nd 280
  i3VertGeoTree_c3 i3VertGeoTree_c4))) (.nd 481 (.nd 401 i3VertGeoTree_c5 i3VertGeoTree_c6) (.nd
  561 i3VertGeoTree_c7 (.nd 601 i3VertGeoTree_c8 i3VertGeoTree_c9)))

def i3FaceNormGeo (o : Fin 15) : Vec3DI × DI :=
  match o.1 with
  | 0 =>
    ((⟨1620519, 1620522⟩,⟨23961649, 23961651⟩,⟨43013341, 43013343⟩), ⟨49237262, 49237267⟩)
  | 1 =>
    ((⟨4127331, 4127335⟩,⟨7161519, 7161521⟩,⟨90898181, 90898183⟩), ⟨91179858, 91179861⟩)
  | 2 =>
    ((⟨8365176, 8365178⟩,⟨(-2), 2⟩,⟨91868726, 91868728⟩), ⟨92153411, 92153414⟩)
  | 3 =>
    ((⟨2902559, 2902564⟩,⟨26733469, 26733471⟩,⟨67041453, 67041455⟩), ⟨72175028, 72175032⟩)
  | 4 =>
    ((⟨6820613, 6820616⟩,⟨24519959, 24519962⟩,⟨76702276, 76702281⟩), ⟨80741376, 80741384⟩)
  | 5 =>
    ((⟨3722354, 3722357⟩,⟨19677844, 19677846⟩,⟨82824655, 82824657⟩), ⟨85130140, 85130145⟩)
  | 6 =>
    ((⟨16085939, 16085942⟩,⟨14145882, 14145887⟩,⟨87748093, 87748099⟩), ⟨90233492, 90233503⟩)
  | 7 =>
    ((⟨20830454, 20830459⟩,⟨7321429, 7321433⟩,⟨90031578, 90031584⟩), ⟨92603181, 92603193⟩)
  | 8 =>
    ((⟨19289000, 19289005⟩,⟨20647030, 20647035⟩,⟨83906862, 83906868⟩), ⟨88448742, 88448753⟩)
  | 9 =>
    ((⟨29152228, 29152233⟩,⟨7387583, 7387586⟩,⟨88274889, 88274895⟩), ⟨93159615, 93159627⟩)
  | 10 =>
    ((⟨4957636, 4957640⟩,⟨28804717, 28804722⟩,⟨59586278, 59586283⟩), ⟨66319503, 66319512⟩)
  | 11 =>
    ((⟨14067676, 14067682⟩,⟨25387244, 25387249⟩,⟨77907088, 77907093⟩), ⟨83060583, 83060593⟩)
  | 12 =>
    ((⟨7975511, 7975514⟩,⟨13950134, 13950137⟩,⟨87962078, 87962082⟩), ⟨89328193, 89328201⟩)
  | 13 =>
    ((⟨16777140, 16777144⟩,⟨(-2), 2⟩,⟨91221766, 91221771⟩), ⟨92655307, 92655316⟩)
  | _ =>
    ((⟨33495032, 33495037⟩,⟨(-2), 2⟩,⟨87691137, 87691143⟩), ⟨93771640, 93771653⟩)

/-! ### 6. Exact $I_h$ (`Fin 120`) Soundness & Generic `IhPolyBundle` Polytope/Midsphere Engine -/

/-- Exact left-word of `g : Fin 120` in generators `{SX, C3, R2}` (length `≤ 7`). -/
def ihWord (g : Fin 120) : List (Fin 3) :=
  ihWordTree.get g.1

/-- Exact `Mat3Q5` matrix of `g : Fin 120`. -/
def ihMat (g : Fin 120) : Mat3Q5 :=
  ihMatTree.get g.1

/-- Exact left-multiplication `ihGenMul k g` of `g : Fin 120` by generator `k : Fin 3`. -/
def ihGenMul (k : Fin 3) (g : Fin 120) : Fin 120 :=
  let c := ihGenMulTree.get g.1
  let v := match k.1 with
    | 0 => c / 14400
    | 1 => (c / 120) % 120
    | _ => c % 120
  ⟨v % 120, Nat.mod_lt _ (by decide)⟩

/-- Exact real orthogonal linear isometry `ihAct g : Euc 3 ≃ₗᵢ[ℝ] Euc 3` for `g : Fin 120`. -/
noncomputable def ihAct (g : Fin 120) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
  ihActWord (ihWord g)

-- tier: T1
theorem s5Res_mem : DI.Mem 180 (Real.sqrt 5) s5Res := by
  have h360 : (2 : ℤ) ^ (2 * 180) = DI.pow2Z 180 * DI.pow2Z 180 := by
    rw [DI.pow2Z_eq, ← pow_add]
  exact DI.mem_sqrt5_of_sq (by decide) (by decide)
    (by rw [h360]; decide) (by rw [h360]; decide)

-- tier: T1
theorem s5Jac_mem : DI.Mem 128 (Real.sqrt 5) s5Jac :=
  DI.mem_sqrt5_of_sq (by decide) (by decide)
    (by rw [← DI.pow2Z_eq]; decide) (by rw [← DI.pow2Z_eq]; decide)

-- tier: T1
theorem s5Hes_mem : DI.Mem 24 (Real.sqrt 5) s5Hes :=
  DI.mem_sqrt5_of_sq (by decide) (by decide)
    (by rw [← DI.pow2Z_eq]; decide) (by rw [← DI.pow2Z_eq]; decide)

-- tier: T1
theorem s5Geo_mem : DI.Mem 32 (Real.sqrt 5) s5Geo :=
  DI.mem_sqrt5_of_sq (by decide) (by decide)
    (by rw [← DI.pow2Z_eq]; decide) (by rw [← DI.pow2Z_eq]; decide)

-- tier: T1
theorem s5Tab_mem : DI.Mem 64 (Real.sqrt 5) s5Tab :=
  DI.mem_sqrt5_of_sq (by decide) (by decide)
    (by rw [← DI.pow2Z_eq]; decide) (by rw [← DI.pow2Z_eq]; decide)

-- tier: T1
theorem ihMat_check :
    (List.finRange 120).all (fun g ↦ ihWordMatOk (ihWord g) && (ihWordMat (ihWord g) == ihMat g)) =
      true := by
  decide

-- tier: T1
theorem ihGenMul_check :
    (List.finRange 3).all (fun k ↦
      (List.finRange 120).all fun g ↦
        mat3Q5MulOk (ihGenMat k) (ihMat g) &&
        (mat3Q5Mul (ihGenMat k) (ihMat g) == ihMat (ihGenMul k g))) = true := by
  decide

-- tier: T1
theorem ihAct_eq_mat3Q5Real (g : Fin 120) (v : Euc 3) :
    ihAct g v = mat3Q5Real (ihMat g) v := by
  have hg := List.all_eq_true.mp ihMat_check g (List.mem_finRange g)
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  simpa [ihAct, hg.2] using ihActWord_eq_mat3Q5Real (ihWord g) hg.1 v

-- tier: T1
theorem ihGenReal_comp_ihAct (k : Fin 3) (g : Fin 120) (v : Euc 3) :
    ihGenReal k (ihAct g v) = ihAct (ihGenMul k g) v := by
  have hk := List.all_eq_true.mp ihGenMul_check k (List.mem_finRange k)
  have hg := List.all_eq_true.mp hk g (List.mem_finRange g)
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  rw [ihAct_eq_mat3Q5Real g v, ihGenReal_apply, ← mat3Q5Real_mul _ _ hg.1 v, hg.2,
    ← ihAct_eq_mat3Q5Real]

/-- Vertex position `ihPos orbSpec vOrb vGrp x v := ihAct (vGrp v) (orbBaseVec x (vOrb v))`. -/
noncomputable def ihPos {d nV nVO : ℕ} (orbSpec : Fin nVO → VecSpec d)
    (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120) (x : Fin d → ℝ) (v : Fin nV) : Euc 3 :=
  ihAct (vGrp v) (toEuc3 (evalVecReal (orbSpec (vOrb v)) x))

/-- Complete $I_h$-equivariant canonical polyhedron bundle parameterized by `(d, nV, nF, nVO, nFO)`.
Once verified for a concrete subdivision ($I_2$ or $I_3$), automatically constructs
`ConvexPolytope 3`, `CanonicalMidsphere3`, `HasEdgeSegmentTangency`, strict facet acuteness,
`IntrinsicDelaunay3`, spherical Voronoi radius bounds, and exact orbit reductions for Table 2. -/
structure IhPolyBundle (d nV nF nVO nFO : ℕ) where
  vOrb : Fin nV → Fin nVO
  vGrp : Fin nV → Fin 120
  genActV : Fin 3 → Fin nV → Fin nV
  tri : Fin nF → Fin 3 → Fin nV
  twin : Fin nF × Fin 3 → Fin nF × Fin 3
  vertFace : Fin nV → Fin nF × Fin 3
  faceOrb : Fin nF → Fin nFO
  faceGrp : Fin nF → Fin 120
  facePerm : Fin nF → Fin 6
  faceRep : Fin nFO → Fin nF
  axisVert : Fin 6 → Fin nV
  faceEdgeMap : Fin nFO → Fin 3 → Fin d × Fin 120 × Bool
  orbSpec : Fin nVO → VecSpec d
  edgeRep : Fin d → Fin nV × Fin nV
  edgeSpecs : Fin d → EdgeSpec d
  xStar : Fin d → ℝ
  xStar_root : edgeSystemF edgeSpecs xStar = 0
  hnV : 0 < nV
  hnF : 0 < nF
  hnVO : 0 < nVO
  hnFO : 0 < nFO
  hd : 2 ≤ d
  htri_inj : ∀ t : Fin nF, tri t 0 ≠ tri t 1 ∧ tri t 1 ≠ tri t 2 ∧ tri t 2 ≠ tri t 0
  htri_chain : ∀ t : Fin (nF - 1),
    lt3Nat (sort3Nat (tri ⟨t.1, by omega⟩ 0).1 (tri ⟨t.1, by omega⟩ 1).1 (tri ⟨t.1, by omega⟩ 2).1)
      (sort3Nat (tri ⟨t.1 + 1, by omega⟩ 0).1 (tri ⟨t.1 + 1, by omega⟩ 1).1
        (tri ⟨t.1 + 1, by omega⟩ 2).1) = true
  hvert_surj : ∀ v : Fin nV, tri (vertFace v).1 (vertFace v).2 = v
  htwin_inv : Function.Involutive twin
  htwin_ne : ∀ s : Fin nF × Fin 3, (twin s).1 ≠ s.1
  htwin_src : ∀ s : Fin nF × Fin 3, tri (twin s).1 (nextFin3 (twin s).2) = tri s.1 (prevFin3 s.2)
  htwin_dst : ∀ s : Fin nF × Fin 3, tri (twin s).1 (prevFin3 (twin s).2) = tri s.1 (nextFin3 s.2)
  hgen_inv0 : ∀ v : Fin nV, genActV 0 (genActV 0 v) = v
  hgen_inv1 : ∀ v : Fin nV, genActV 1 (genActV 1 (genActV 1 v)) = v
  hgen_inv2 : ∀ v : Fin nV, genActV 2 (genActV 2 v) = v
  hgen_equiv : ∀ (k : Fin 3) (v : Fin nV),
    vOrb (genActV k v) = vOrb v ∧
    ∀ p ∈ orbSpec (vOrb v),
      mat3Q5MulVecOk (ihMat (vGrp (genActV k v))) p.2 = true ∧
      mat3Q5MulVecOk (ihMat (ihGenMul k (vGrp v))) p.2 = true ∧
      mat3Q5MulVec (ihMat (vGrp (genActV k v))) p.2 =
        mat3Q5MulVec (ihMat (ihGenMul k (vGrp v))) p.2
  hface_orb : ∀ (t : Fin nF) (r : Fin 3),
    tri t r = actWordV genActV (ihWord (faceGrp t))
      (tri (faceRep (faceOrb t)) (permFin3 (facePerm t).1 r))
  hface_edge : ∀ (fo : Fin nFO) (s : Fin 3),
    let eg := faceEdgeMap fo s
    let t0 := faceRep fo
    let ab := edgeRep eg.1
    if eg.2.2 then
      tri t0 (nextFin3 s) = actWordV genActV (ihWord eg.2.1) ab.2 ∧
      tri t0 (prevFin3 s) = actWordV genActV (ihWord eg.2.1) ab.1
    else
      tri t0 (nextFin3 s) = actWordV genActV (ihWord eg.2.1) ab.1 ∧
      tri t0 (prevFin3 s) = actWordV genActV (ihWord eg.2.1) ab.2
  hedge_spec : ∀ e : Fin d,
    let ab := edgeRep e
    applyMatSpecOk (ihMat (vGrp ab.1)) (orbSpec (vOrb ab.1)) = true ∧
    applyMatSpecOk (ihMat (vGrp ab.2)) (orbSpec (vOrb ab.2)) = true ∧
    (edgeSpecs e).1 = applyMatSpec (ihMat (vGrp ab.1)) (orbSpec (vOrb ab.1)) ∧
    (edgeSpecs e).2 = applyMatSpec (ihMat (vGrp ab.2)) (orbSpec (vOrb ab.2))
  haxis_orb : ∀ k : Fin 6,
    orbSpec (vOrb (axisVert k)) = [(⟨1, by omega⟩, vec3Q5 (0, 0) (0, 0) (4, 0))] ∧
    mat3Q5MulVecOk (ihMat (vGrp (axisVert k))) (vec3Q5 (0, 0) (0, 0) (4, 0)) = true ∧
    mat3Q5MulVec (ihMat (vGrp (axisVert k))) (vec3Q5 (0, 0) (0, 0) (4, 0)) = axisQ5 k
  hxStar_axis_pos : 0 < xStar ⟨1, by omega⟩
  hedge_interior : ∀ e : Fin d,
    let va := ihPos orbSpec vOrb vGrp xStar (edgeRep e).1
    let vb := ihPos orbSpec vOrb vGrp xStar (edgeRep e).2
    ⟪va, vb⟫ < ‖va‖ ^ 2 ∧ ⟪va, vb⟫ < ‖vb‖ ^ 2
  hface_support : ∀ fo : Fin nFO,
    let t0 := faceRep fo
    let u0 := ihPos orbSpec vOrb vGrp xStar (tri t0 0)
    let u1 := ihPos orbSpec vOrb vGrp xStar (tri t0 1)
    let u2 := ihPos orbSpec vOrb vGrp xStar (tri t0 2)
    let n := eucCross3 (u1 - u0) (u2 - u0)
    0 < ⟪n, u0⟫ ∧
    ∀ w : Fin nV, (∀ r : Fin 3, tri t0 r ≠ w) →
      ⟪n, ihPos orbSpec vOrb vGrp xStar w⟫ < ⟪n, u0⟫
  hface_acute : ∀ (fo : Fin nFO) (r : Fin 3),
    let t0 := faceRep fo
    let u := ihPos orbSpec vOrb vGrp xStar (tri t0 (nextFin3 r)) -
      ihPos orbSpec vOrb vGrp xStar (tri t0 r)
    let w := ihPos orbSpec vOrb vGrp xStar (tri t0 (prevFin3 r)) -
      ihPos orbSpec vOrb vGrp xStar (tri t0 r)
    0 < ⟪u, w⟫

namespace IhPolyBundle

variable {d nV nF nVO nFO : ℕ} (B : IhPolyBundle d nV nF nVO nFO)

/-- Real vertex position `B.pos v : Euc 3`. -/
noncomputable def pos (v : Fin nV) : Euc 3 :=
  ihPos B.orbSpec B.vOrb B.vGrp B.xStar v

-- tier: T1
theorem pos_genActV (k : Fin 3) (v : Fin nV) :
    B.pos (B.genActV k v) = ihGenReal k (B.pos v) := by
  obtain ⟨horb, hcols⟩ := B.hgen_equiv k v
  dsimp only [pos, ihPos]
  rw [horb, ihGenReal_comp_ihAct, ihAct_eq_mat3Q5Real, ihAct_eq_mat3Q5Real]
  have hok1 : applyMatSpecOk (ihMat (B.vGrp (B.genActV k v))) (B.orbSpec (B.vOrb v)) = true :=
    List.all_eq_true.mpr fun p hp ↦ (hcols p hp).1
  have hok2 : applyMatSpecOk (ihMat (ihGenMul k (B.vGrp v))) (B.orbSpec (B.vOrb v)) = true :=
    List.all_eq_true.mpr fun p hp ↦ (hcols p hp).2.1
  rw [mat3Q5Real_evalVecReal _ _ hok1, mat3Q5Real_evalVecReal _ _ hok2]
  have hspec_eq : applyMatSpec (ihMat (B.vGrp (B.genActV k v))) (B.orbSpec (B.vOrb v)) =
      applyMatSpec (ihMat (ihGenMul k (B.vGrp v))) (B.orbSpec (B.vOrb v)) :=
    List.map_congr_left fun p hp ↦ Prod.ext rfl (hcols p hp).2.2
  rw [hspec_eq]

-- tier: T1
theorem pos_actWordV (w : List (Fin 3)) (v : Fin nV) :
    B.pos (actWordV B.genActV w v) = ihActWord w (B.pos v) := by
  induction w with
  | nil => rfl
  | cons k rest ih =>
    rw [actWordV, B.pos_genActV, ih, ihActWord_cons]

-- tier: T1
theorem pos_antip (v : Fin nV) :
    B.pos (actWordV B.genActV ihWordNeg v) = -B.pos v := by
  rw [B.pos_actWordV, ihActWord_neg]

-- tier: T1
theorem pos_tri_orb (t : Fin nF) (r : Fin 3) :
    B.pos (B.tri t r) =
      ihAct (B.faceGrp t)
        (B.pos (B.tri (B.faceRep (B.faceOrb t)) (permFin3 (B.facePerm t).1 r))) := by
  rw [B.hface_orb t r, B.pos_actWordV]; rfl

/-- Representative outward unit-support normal for face orbit `fo : Fin nFO`. -/
noncomputable def repNormal (fo : Fin nFO) : Euc 3 :=
  let t0 := B.faceRep fo
  let u0 := B.pos (B.tri t0 0)
  let u1 := B.pos (B.tri t0 1)
  let u2 := B.pos (B.tri t0 2)
  let n := eucCross3 (u1 - u0) (u2 - u0)
  (⟪n, u0⟫)⁻¹ • n

/-- Outward unit-support normal for every facet `t : Fin nF`. -/
noncomputable def normal (t : Fin nF) : Euc 3 :=
  ihAct (B.faceGrp t) (B.repNormal (B.faceOrb t))

-- tier: T1
theorem inner_normal_on_tri (t : Fin nF) (r : Fin 3) :
    ⟪B.normal t, B.pos (B.tri t r)⟫ = 1 := by
  rw [normal, B.pos_tri_orb t r, (ihAct (B.faceGrp t)).inner_map_map]
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set u0 := B.pos (B.tri t0 0)
  set u1 := B.pos (B.tri t0 1)
  set u2 := B.pos (B.tri t0 2)
  set n := eucCross3 (u1 - u0) (u2 - u0)
  have hdet_pos : 0 < ⟪n, u0⟫ := (B.hface_support fo).1
  dsimp only [repNormal]
  rw [real_inner_smul_left]
  have hinner_j : ∀ j : Fin 3, ⟪n, B.pos (B.tri t0 j)⟫ = ⟪n, u0⟫ := fun j ↦ by
    fin_cases j
    · rfl
    · exact (inner_eucCross3_sub_vertices u0 u1 u2).1
    · exact (inner_eucCross3_sub_vertices u0 u1 u2).2
  rw [hinner_j (permFin3 (B.facePerm t).1 r), inv_mul_cancel₀ hdet_pos.ne']

-- tier: T1
theorem inner_normal_lt_off_tri (t : Fin nF) (w : Fin nV) (hnot : ∀ r : Fin 3, B.tri t r ≠ w) :
    ⟪B.normal t, B.pos w⟫ < 1 := by
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set g := B.faceGrp t
  set w' := actWordVInv B.genActV (ihWord g) w
  have hw_eq : actWordV B.genActV (ihWord g) w' = w :=
    (actWordV_inv_laws B.genActV B.hgen_inv0 B.hgen_inv1 B.hgen_inv2 (ihWord g) w).1
  have hpos_w : B.pos w = ihAct g (B.pos w') := by
    conv_lhs => rw [← hw_eq]
    exact B.pos_actWordV (ihWord g) w'
  have hnot' : ∀ j : Fin 3, B.tri t0 j ≠ w' := by
    intro j hj
    have hcode : (B.facePerm t).1 % 6 = (B.facePerm t).1 := Nat.mod_eq_of_lt (B.facePerm t).2
    obtain ⟨r, hr⟩ := (permFin3_bijective (B.facePerm t).1).2 j
    rw [hcode] at hr
    refine hnot r ?_
    rw [B.hface_orb t r, hr, hj, hw_eq]
  rw [normal, hpos_w, (ihAct g).inner_map_map]
  set u0 := B.pos (B.tri t0 0)
  set u1 := B.pos (B.tri t0 1)
  set u2 := B.pos (B.tri t0 2)
  set n := eucCross3 (u1 - u0) (u2 - u0)
  obtain ⟨hdet_pos, hlt⟩ := B.hface_support fo
  dsimp only [repNormal]
  rw [real_inner_smul_left]
  have hlt_w := hlt w' hnot'
  calc (⟪n, u0⟫)⁻¹ * ⟪n, B.pos w'⟫
      < (⟪n, u0⟫)⁻¹ * ⟪n, u0⟫ := mul_lt_mul_of_pos_left hlt_w (inv_pos.mpr hdet_pos)
    _ = 1 := inv_mul_cancel₀ hdet_pos.ne'

-- tier: T1
theorem cross_ne_zero (t : Fin nF) :
    eucCross3 (B.pos (B.tri t 1) - B.pos (B.tri t 0))
      (B.pos (B.tri t 2) - B.pos (B.tri t 0)) ≠ 0 := by
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set g := B.faceGrp t
  have hrep_ne : eucCross3 (B.pos (B.tri t0 1) - B.pos (B.tri t0 0))
      (B.pos (B.tri t0 2) - B.pos (B.tri t0 0)) ≠ 0 := by
    intro h0
    have hdet := (B.hface_support fo).1
    change 0 < ⟪eucCross3 (B.pos (B.tri t0 1) - B.pos (B.tri t0 0))
      (B.pos (B.tri t0 2) - B.pos (B.tri t0 0)), B.pos (B.tri t0 0)⟫ at hdet
    rw [h0, inner_zero_left] at hdet
    exact lt_irrefl 0 hdet
  have hcyc : ∀ a b c : Euc 3,
      eucCross3 (b - a) (c - a) = eucCross3 (c - b) (a - b) := fun a b c ↦ by
    ext k; fin_cases k
    · change (b - a).ofLp 1 * (c - a).ofLp 2 - (b - a).ofLp 2 * (c - a).ofLp 1 =
        (c - b).ofLp 1 * (a - b).ofLp 2 - (c - b).ofLp 2 * (a - b).ofLp 1
      simp only [PiLp.sub_apply]; ring
    · change (b - a).ofLp 2 * (c - a).ofLp 0 - (b - a).ofLp 0 * (c - a).ofLp 2 =
        (c - b).ofLp 2 * (a - b).ofLp 0 - (c - b).ofLp 0 * (a - b).ofLp 2
      simp only [PiLp.sub_apply]; ring
    · change (b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0 =
        (c - b).ofLp 0 * (a - b).ofLp 1 - (c - b).ofLp 1 * (a - b).ofLp 0
      simp only [PiLp.sub_apply]; ring
  have hswap : ∀ a b c : Euc 3,
      eucCross3 (c - a) (b - a) = -eucCross3 (b - a) (c - a) := fun a b c ↦ by
    ext k; fin_cases k
    · change (c - a).ofLp 1 * (b - a).ofLp 2 - (c - a).ofLp 2 * (b - a).ofLp 1 =
        -((b - a).ofLp 1 * (c - a).ofLp 2 - (b - a).ofLp 2 * (c - a).ofLp 1)
      ring
    · change (c - a).ofLp 2 * (b - a).ofLp 0 - (c - a).ofLp 0 * (b - a).ofLp 2 =
        -((b - a).ofLp 2 * (c - a).ofLp 0 - (b - a).ofLp 0 * (c - a).ofLp 2)
      ring
    · change (c - a).ofLp 0 * (b - a).ofLp 1 - (c - a).ofLp 1 * (b - a).ofLp 0 =
        -((b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0)
      ring
  have hperm_ne : ∀ (code : Fin 6),
      eucCross3 (B.pos (B.tri t0 (permFin3 code.1 1)) - B.pos (B.tri t0 (permFin3 code.1 0)))
        (B.pos (B.tri t0 (permFin3 code.1 2)) - B.pos (B.tri t0 (permFin3 code.1 0))) ≠ 0 := by
    intro code
    set u0 := B.pos (B.tri t0 0); set u1 := B.pos (B.tri t0 1); set u2 := B.pos (B.tri t0 2)
    fin_cases code
    · exact hrep_ne
    · change eucCross3 (u2 - u1) (u0 - u1) ≠ 0
      rw [← hcyc u0 u1 u2]; exact hrep_ne
    · change eucCross3 (u0 - u2) (u1 - u2) ≠ 0
      rw [← hcyc u1 u2 u0, ← hcyc u0 u1 u2]; exact hrep_ne
    · change eucCross3 (u2 - u0) (u1 - u0) ≠ 0
      rw [hswap u0 u1 u2]; exact neg_ne_zero.mpr hrep_ne
    · change eucCross3 (u1 - u2) (u0 - u2) ≠ 0
      rw [hswap u2 u0 u1, ← hcyc u1 u2 u0, ← hcyc u0 u1 u2]; exact neg_ne_zero.mpr hrep_ne
    · change eucCross3 (u0 - u1) (u2 - u1) ≠ 0
      rw [hswap u1 u2 u0, ← hcyc u0 u1 u2]; exact neg_ne_zero.mpr hrep_ne
  rw [B.pos_tri_orb t 0, B.pos_tri_orb t 1, B.pos_tri_orb t 2,
    ← (ihAct g).map_sub, ← (ihAct g).map_sub]
  exact eucCross3_ne_zero_of_isometry (ihAct g) (hperm_ne (B.facePerm t))

-- tier: T1
theorem pos_inj : Function.Injective B.pos := by
  intro u v huv
  by_contra hne
  set t := (B.vertFace u).1
  set i := (B.vertFace u).2
  have hi : B.tri t i = u := B.hvert_surj u
  by_cases hex : ∃ j : Fin 3, B.tri t j = v
  · obtain ⟨j, hj⟩ := hex
    have hij : i ≠ j := fun h ↦ hne (hi.symm.trans ((congrArg (B.tri t) h).trans hj))
    have hpos_eq : B.pos (B.tri t i) = B.pos (B.tri t j) := by rw [hi, hj, huv]
    refine B.cross_ne_zero t ?_
    have hzero : ∀ a b c : Euc 3, (a = b ∨ b = c ∨ c = a) →
        eucCross3 (b - a) (c - a) = 0 := by
      intro a b c h
      ext k; rcases h with rfl | rfl | rfl <;> fin_cases k
      · change (a - a).ofLp 1 * (c - a).ofLp 2 - (a - a).ofLp 2 * (c - a).ofLp 1 = 0
        simp only [PiLp.sub_apply]; ring
      · change (a - a).ofLp 2 * (c - a).ofLp 0 - (a - a).ofLp 0 * (c - a).ofLp 2 = 0
        simp only [PiLp.sub_apply]; ring
      · change (a - a).ofLp 0 * (c - a).ofLp 1 - (a - a).ofLp 1 * (c - a).ofLp 0 = 0
        simp only [PiLp.sub_apply]; ring
      · change (b - a).ofLp 1 * (b - a).ofLp 2 - (b - a).ofLp 2 * (b - a).ofLp 1 = 0; ring
      · change (b - a).ofLp 2 * (b - a).ofLp 0 - (b - a).ofLp 0 * (b - a).ofLp 2 = 0; ring
      · change (b - a).ofLp 0 * (b - a).ofLp 1 - (b - a).ofLp 1 * (b - a).ofLp 0 = 0; ring
      · change (b - c).ofLp 1 * (c - c).ofLp 2 - (b - c).ofLp 2 * (c - c).ofLp 1 = 0
        simp only [PiLp.sub_apply]; ring
      · change (b - c).ofLp 2 * (c - c).ofLp 0 - (b - c).ofLp 0 * (c - c).ofLp 2 = 0
        simp only [PiLp.sub_apply]; ring
      · change (b - c).ofLp 0 * (c - c).ofLp 1 - (b - c).ofLp 1 * (c - c).ofLp 0 = 0
        simp only [PiLp.sub_apply]; ring
    have hor : ∀ (a b : Fin 3), a ≠ b → B.pos (B.tri t a) = B.pos (B.tri t b) →
        B.pos (B.tri t 0) = B.pos (B.tri t 1) ∨
        B.pos (B.tri t 1) = B.pos (B.tri t 2) ∨
        B.pos (B.tri t 2) = B.pos (B.tri t 0) := by
      intro a b hab heq
      fin_cases a <;> fin_cases b <;>
        first
          | exact (hab rfl).elim
          | exact Or.inl heq
          | exact Or.inl heq.symm
          | exact Or.inr (Or.inl heq)
          | exact Or.inr (Or.inl heq.symm)
          | exact Or.inr (Or.inr heq)
          | exact Or.inr (Or.inr heq.symm)
    exact hzero _ _ _ (hor i j hij hpos_eq)
  · push Not at hex
    have h1 := B.inner_normal_on_tri t i
    rw [hi, huv] at h1
    linarith [B.inner_normal_lt_off_tri t v hex]

-- tier: T1
theorem zero_mem_interior :
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range B.pos)) := by
  have hd : 2 ≤ d := B.hd
  have hax : ∀ k : Fin 6,
      B.pos (B.axisVert k) =
        toEuc3 (fun c ↦ B.xStar ⟨1, by omega⟩ * q5Real (axisQ5 k c)) := by
    intro k
    obtain ⟨hspec, hok, hmul⟩ := B.haxis_orb k
    dsimp only [pos, ihPos]
    rw [ihAct_eq_mat3Q5Real, hspec]
    have hok_s : applyMatSpecOk (ihMat (B.vGrp (B.axisVert k)))
        ([(⟨1, by omega⟩, vec3Q5 (0, 0) (0, 0) (4, 0))] : VecSpec d) = true := by
      simp [applyMatSpecOk, hok]
    rw [mat3Q5Real_evalVecReal _ _ hok_s]
    ext c
    simp [applyMatSpec, hmul, toEuc3_ofLp, evalVecReal]
  have hval_k : ∀ (k : Fin 6),
      (k = 0 → B.pos (B.axisVert k) = toEuc3 (vec3R (B.xStar ⟨1, by omega⟩) 0 0)) ∧
      (k = 1 → B.pos (B.axisVert k) = toEuc3 (vec3R (-B.xStar ⟨1, by omega⟩) 0 0)) ∧
      (k = 2 → B.pos (B.axisVert k) = toEuc3 (vec3R 0 (B.xStar ⟨1, by omega⟩) 0)) ∧
      (k = 3 → B.pos (B.axisVert k) = toEuc3 (vec3R 0 (-B.xStar ⟨1, by omega⟩) 0)) ∧
      (k = 4 → B.pos (B.axisVert k) = toEuc3 (vec3R 0 0 (B.xStar ⟨1, by omega⟩))) ∧
      (k = 5 → B.pos (B.axisVert k) = toEuc3 (vec3R 0 0 (-B.xStar ⟨1, by omega⟩))) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro rfl; rw [hax]; ext c; fin_cases c <;>
        (simp only [toEuc3_ofLp, vec3R, axisQ5, vec3Q5, q5Real]; push_cast; ring)
  exact zero_mem_interior_convexHull_of_axes B.pos B.hxStar_axis_pos
    ⟨B.axisVert 0, (hval_k 0).1 rfl⟩
    ⟨B.axisVert 1, (hval_k 1).2.1 rfl⟩
    ⟨B.axisVert 2, (hval_k 2).2.2.1 rfl⟩
    ⟨B.axisVert 3, (hval_k 3).2.2.2.1 rfl⟩
    ⟨B.axisVert 4, (hval_k 4).2.2.2.2.1 rfl⟩
    ⟨B.axisVert 5, (hval_k 5).2.2.2.2.2 rfl⟩

/-- `ClosedTriData3` constructed directly from `B : IhPolyBundle`. -/
noncomputable def toClosedTriData3 : ClosedTriData3 (Fin nV) (Fin nF) where
  vert_nonempty := ⟨⟨0, B.hnV⟩⟩
  tri_nonempty := ⟨⟨0, B.hnF⟩⟩
  pos := B.pos
  pos_inj := B.pos_inj
  tri := B.tri
  tri_inj := fun t i j hij ↦ by
    obtain ⟨h01, h12, h20⟩ := B.htri_inj t
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact (h01 (by simpa using hij)).elim
        | exact (h01 (by simpa using hij.symm)).elim
        | exact (h12 (by simpa using hij)).elim
        | exact (h12 (by simpa using hij.symm)).elim
        | exact (h20 (by simpa using hij)).elim
        | exact (h20 (by simpa using hij.symm)).elim
  tri_set_inj := fun {t₁ t₂} hsub ↦ by
    have hinj := injective_of_strict_chain
      (fun t : Fin nF ↦ sort3Nat (B.tri t 0).1 (B.tri t 1).1 (B.tri t 2).1) B.htri_chain
    apply hinj
    obtain ⟨h101, h112, h120⟩ := B.htri_inj t₁
    obtain ⟨h201, h212, h220⟩ := B.htri_inj t₂
    have hmem : ∀ i : Fin 3, (B.tri t₁ i).1 = (B.tri t₂ 0).1 ∨
        (B.tri t₁ i).1 = (B.tri t₂ 1).1 ∨ (B.tri t₁ i).1 = (B.tri t₂ 2).1 := fun i ↦ by
      obtain ⟨j, hj⟩ := hsub i
      fin_cases j
      · exact Or.inl (congrArg Fin.val hj.symm)
      · exact Or.inr (Or.inl (congrArg Fin.val hj.symm))
      · exact Or.inr (Or.inr (congrArg Fin.val hj.symm))
    exact sort3Nat_eq_of_same_set
      (Fin.val_ne_of_ne h101) (Fin.val_ne_of_ne h112) (Fin.val_ne_of_ne h120)
      (Fin.val_ne_of_ne h201) (Fin.val_ne_of_ne h212) (Fin.val_ne_of_ne h220)
      (hmem 0) (hmem 1) (hmem 2)
  vert_surj := fun v ↦ ⟨(B.vertFace v).1, (B.vertFace v).2, B.hvert_surj v⟩
  normal := B.normal
  zero_mem_interior := B.zero_mem_interior
  inner_on_tri := B.inner_normal_on_tri
  inner_lt_off_tri := B.inner_normal_lt_off_tri
  cross_ne_zero := B.cross_ne_zero
  edge_twin_ne := fun t i j hij ↦ by
    obtain ⟨s, hs⟩ : ∃ s : Fin 3,
        (i = nextFin3 s ∧ j = prevFin3 s) ∨ (i = prevFin3 s ∧ j = nextFin3 s) :=
      (by decide : ∀ a b : Fin 3, a ≠ b → ∃ s : Fin 3,
        (a = nextFin3 s ∧ b = prevFin3 s) ∨ (a = prevFin3 s ∧ b = nextFin3 s)) i j hij
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(B.twin (t, s)).1, prevFin3 (B.twin (t, s)).2, nextFin3 (B.twin (t, s)).2,
        B.htwin_ne (t, s), B.htwin_dst (t, s), B.htwin_src (t, s)⟩
    · exact ⟨(B.twin (t, s)).1, nextFin3 (B.twin (t, s)).2, prevFin3 (B.twin (t, s)).2,
        B.htwin_ne (t, s), B.htwin_src (t, s), B.htwin_dst (t, s)⟩

/-- Underlying `SupportTriData3` of `B` (exposed directly so `.pos = B.pos` and `.tri = B.tri`
definitionally inside this module). -/
noncomputable def toSupportTriData3 : SupportTriData3 (Fin nV) (Fin nF) where
  vert_nonempty := B.toClosedTriData3.vert_nonempty
  tri_nonempty := B.toClosedTriData3.tri_nonempty
  pos := B.pos
  pos_inj := B.pos_inj
  tri := B.tri
  tri_inj := B.toClosedTriData3.tri_inj
  tri_set_inj := B.toClosedTriData3.tri_set_inj
  vert_surj := B.toClosedTriData3.vert_surj
  exists_tri_avoid := B.toClosedTriData3.support_props.1
  normal := B.normal
  zero_mem_conv := interior_subset B.zero_mem_interior
  inner_on_tri := B.inner_normal_on_tri
  inner_lt_off_tri := B.inner_normal_lt_off_tri
  cross_ne_zero := B.cross_ne_zero
  halfspace_subset_conv := B.toClosedTriData3.support_props.2.1
  edge_twin := B.toClosedTriData3.support_props.2.2

/-- Convex $3$-polytope realized by `B`. -/
noncomputable def toPolytope : ConvexPolytope 3 :=
  B.toSupportTriData3.toPolytope

-- tier: T1
theorem central_symm (x : Euc 3) :
    x ∈ B.toPolytope.carrier ↔ -x ∈ B.toPolytope.carrier := by
  have hverts : B.toPolytope.vertices = Set.range B.pos := by
    obtain ⟨_, _, _, _, eV0, _, heV0, _, _⟩ := B.toSupportTriData3.facets_and_skeleton
    let eV : Fin nV ≃ B.toPolytope.Vertex := eV0
    have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
    ext y; constructor
    · intro hy; obtain ⟨v, hv⟩ := eV.surjective ⟨y, hy⟩
      exact ⟨v, by rw [← heV v, hv]⟩
    · rintro ⟨v, rfl⟩; rw [← heV v]; exact (eV v).2
  have hP_conv : B.toPolytope.carrier = convexHull ℝ (Set.range B.pos) := by
    rw [B.toPolytope.carrier_eq_convexHull_vertices, hverts]
  have hneg_sub : ∀ y ∈ convexHull ℝ (Set.range B.pos), -y ∈ convexHull ℝ (Set.range B.pos) := by
    intro y hy
    have himg : -y ∈ (-LinearMap.id (R := ℝ) (M := Euc 3)) '' convexHull ℝ (Set.range B.pos) :=
      ⟨y, hy, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨actWordV B.genActV ihWordNeg v, B.pos_antip v⟩
  rw [hP_conv]
  exact ⟨hneg_sub x, fun h ↦ by simpa using hneg_sub (-x) h⟩

-- tier: T1
/-- Every edge `(u, v)` of `B.toPolytope` is unit-sphere-tangent in `openSegment ℝ u.1 v.1`. -/
theorem edge_tangency_props :
    let P := B.toPolytope
    let tanPt : Sym2 P.Vertex → Euc 3 :=
      Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
    (∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      tanPt s(u, v) ∈ Metric.sphere (0 : Euc 3) 1 ∧
      tanPt s(u, v) ∈ openSegment ℝ u.1 v.1 ∧
      tanPt s(u, v) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
      ⟪tanPt s(u, v) - 0, v.1 - u.1⟫ = 0) ∧
    (∑ e ∈ P.oneSkeleton.edgeFinset, (tanPt e - (0 : Euc 3)) = 0) := by
  dsimp only
  set P := B.toPolytope
  set tanPt : Sym2 P.Vertex → Euc 3 :=
    Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
  obtain ⟨_, _, _, _, eV0, _, heV0, _, hadj0⟩ := B.toSupportTriData3.facets_and_skeleton
  let eV : Fin nV ≃ P.Vertex := eV0
  have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
  have hadj_iff : ∀ u v : Fin nV, P.oneSkeleton.Adj (eV u) (eV v) ↔
      ∃ (t : Fin nF) (i j : Fin 3), i ≠ j ∧ B.tri t i = u ∧ B.tri t j = v := hadj0
  have hrep_eq : ∀ e : Fin d,
      let ab := B.edgeRep e
      ‖B.pos ab.1‖ ^ 2 * ‖B.pos ab.2‖ ^ 2 - ⟪B.pos ab.1, B.pos ab.2⟫ ^ 2 -
        ‖B.pos ab.2 - B.pos ab.1‖ ^ 2 = 0 := by
    intro e
    dsimp only
    obtain ⟨hok1, hok2, hs1, hs2⟩ := B.hedge_spec e
    have hF0 : edgeSystemF B.edgeSpecs B.xStar e = 0 := congrFun B.xStar_root e
    have hva : B.pos (B.edgeRep e).1 = toEuc3 (evalVecReal (B.edgeSpecs e).1 B.xStar) := by
      dsimp only [pos, ihPos]; rw [ihAct_eq_mat3Q5Real, mat3Q5Real_evalVecReal _ _ hok1, ← hs1]
    have hvb : B.pos (B.edgeRep e).2 = toEuc3 (evalVecReal (B.edgeSpecs e).2 B.xStar) := by
      dsimp only [pos, ihPos]; rw [ihAct_eq_mat3Q5Real, mat3Q5Real_evalVecReal _ _ hok2, ← hs2]
    have hdiff : B.pos (B.edgeRep e).2 - B.pos (B.edgeRep e).1 =
        toEuc3 (fun c ↦ evalVecReal (B.edgeSpecs e).2 B.xStar c -
          evalVecReal (B.edgeSpecs e).1 B.xStar c) := by
      ext c; rw [PiLp.sub_apply, hva, hvb, toEuc3_ofLp, toEuc3_ofLp, toEuc3_ofLp]
    rw [hdiff, hva, hvb, norm_sq_toEuc3, norm_sq_toEuc3, norm_sq_toEuc3, inner_toEuc3]
    exact hF0
  refine ⟨?_, centroid_balanced_of_antipodal B.central_symm⟩
  intro u v hadj
  obtain ⟨u0, rfl⟩ := eV.surjective u
  obtain ⟨v0, rfl⟩ := eV.surjective v
  obtain ⟨t, i, j, hij, hi, hj⟩ := (hadj_iff u0 v0).mp hadj
  have hu_val : (eV u0).1 = B.pos (B.tri t i) := by rw [heV u0, hi]
  have hv_val : (eV v0).1 = B.pos (B.tri t j) := by rw [heV v0, hj]
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set gt := B.faceGrp t
  set i' := permFin3 (B.facePerm t).1 i
  set j' := permFin3 (B.facePerm t).1 j
  have hij' : i' ≠ j' := by
    have hbij := permFin3_bijective (B.facePerm t).1
    rw [Nat.mod_eq_of_lt (B.facePerm t).2] at hbij
    exact hbij.1.ne hij
  obtain ⟨s, hs⟩ : ∃ s : Fin 3,
      (i' = nextFin3 s ∧ j' = prevFin3 s) ∨ (i' = prevFin3 s ∧ j' = nextFin3 s) :=
    (by decide : ∀ a b : Fin 3, a ≠ b → ∃ s : Fin 3,
      (a = nextFin3 s ∧ b = prevFin3 s) ∨ (a = prevFin3 s ∧ b = nextFin3 s)) i' j' hij'
  set eg := B.faceEdgeMap fo s
  set e := eg.1
  set ge := eg.2.1
  set a := (B.edgeRep e).1
  set b := (B.edgeRep e).2
  have hfe := B.hface_edge fo s
  -- By `ihAct gt ∘ ihAct ge` isometry, `{pos (tri t i), pos (tri t j)}`
  -- equals `{g (pos a), g (pos b)}`:
  let gIso : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := (ihAct ge).trans (ihAct gt)
  have hpair : (B.pos (B.tri t i) = gIso (B.pos a) ∧ B.pos (B.tri t j) = gIso (B.pos b)) ∨
      (B.pos (B.tri t i) = gIso (B.pos b) ∧ B.pos (B.tri t j) = gIso (B.pos a)) := by
    cases hsw : eg.2.2 <;> simp only [eg, hsw, ↓reduceIte, Bool.false_eq_true] at hfe
    · rcases hs with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
      · left
        exact ⟨by rw [B.pos_tri_orb t i, show permFin3 (B.facePerm t).1 i = nextFin3 s from hi',
            hfe.1, B.pos_actWordV]; rfl,
          by rw [B.pos_tri_orb t j, show permFin3 (B.facePerm t).1 j = prevFin3 s from hj',
            hfe.2, B.pos_actWordV]; rfl⟩
      · right
        exact ⟨by rw [B.pos_tri_orb t i, show permFin3 (B.facePerm t).1 i = prevFin3 s from hi',
            hfe.2, B.pos_actWordV]; rfl,
          by rw [B.pos_tri_orb t j, show permFin3 (B.facePerm t).1 j = nextFin3 s from hj',
            hfe.1, B.pos_actWordV]; rfl⟩
    · rcases hs with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
      · right
        exact ⟨by rw [B.pos_tri_orb t i, show permFin3 (B.facePerm t).1 i = nextFin3 s from hi',
            hfe.1, B.pos_actWordV]; rfl,
          by rw [B.pos_tri_orb t j, show permFin3 (B.facePerm t).1 j = prevFin3 s from hj',
            hfe.2, B.pos_actWordV]; rfl⟩
      · left
        exact ⟨by rw [B.pos_tri_orb t i, show permFin3 (B.facePerm t).1 i = prevFin3 s from hi',
            hfe.2, B.pos_actWordV]; rfl,
          by rw [B.pos_tri_orb t j, show permFin3 (B.facePerm t).1 j = nextFin3 s from hj',
            hfe.1, B.pos_actWordV]; rfl⟩
  have hF_ab := hrep_eq e
  obtain ⟨hA_ab, hB_ab⟩ := B.hedge_interior e
  have hF_uv : ‖(eV u0).1‖ ^ 2 * ‖(eV v0).1‖ ^ 2 - ⟪(eV u0).1, (eV v0).1⟫ ^ 2 -
      ‖(eV v0).1 - (eV u0).1‖ ^ 2 = 0 ∧
      ⟪(eV u0).1, (eV v0).1⟫ < ‖(eV u0).1‖ ^ 2 ∧
      ⟪(eV u0).1, (eV v0).1⟫ < ‖(eV v0).1‖ ^ 2 := by
    rw [hu_val, hv_val]
    rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [hp1, hp2, ← gIso.map_sub, gIso.norm_map, gIso.norm_map, gIso.norm_map,
        gIso.inner_map_map]
      exact ⟨hF_ab, hA_ab, hB_ab⟩
    · rw [hp1, hp2, ← gIso.map_sub, gIso.norm_map, gIso.norm_map, gIso.norm_map,
        gIso.inner_map_map, real_inner_comm, norm_sub_rev]
      exact ⟨by linarith, hB_ab, hA_ab⟩
  obtain ⟨_, _, _, hsph, hopen, haff, horth⟩ :=
    edgeFoot_unitSphere_of_quartic hF_uv.1 hF_uv.2.1 hF_uv.2.2
  exact ⟨hsph, hopen, haff, horth⟩

/-- Concrete unit `CanonicalMidsphere3` (`c = 0`, `r_mid = 1`) for `B.toPolytope`. -/
noncomputable def toMidsphere : CanonicalMidsphere3 B.toPolytope where
  P_can := B.toPolytope
  iso := SimpleGraph.Iso.refl
  c := 0
  c_mem_interior := B.toSupportTriData3.facets_and_skeleton.1
  r_mid := 1
  r_mid_pos := one_pos
  tangencyPoint := Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
  tangency_mem_sphere := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact (B.edge_tangency_props.1 he).1
  tangency_on_edge_line_orth := fun _ _ hadj ↦
    ⟨(B.edge_tangency_props.1 hadj).2.2.1, (B.edge_tangency_props.1 hadj).2.2.2⟩
  centroid_balanced := B.edge_tangency_props.2

-- tier: T1
theorem hasEdgeSegmentTangency : B.toMidsphere.HasEdgeSegmentTangency :=
  fun _ _ hadj ↦ openSegment_subset_segment ℝ _ _ (B.edge_tangency_props.1 hadj).2.1

-- tier: T1
/-- Strict facet acuteness (`0 < cos θ` and `θ < π / 2`) across all `nF` triangular facets. -/
theorem facets_acute :
    let P := B.toPolytope
    ∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2 := by
  dsimp only
  set P := B.toPolytope
  obtain ⟨_, _, _, _, eV0, eF0, heV0, heF0, _⟩ := B.toSupportTriData3.facets_and_skeleton
  let eV : Fin nV ≃ P.Vertex := eV0
  let eF : Fin nF ≃ P.Facet := eF0
  have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
  have heF : ∀ t : Fin nF,
      (eF t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (B.tri t i)) := heF0
  intro F u v w hu hv hw huw hvw huv
  obtain ⟨t, rfl⟩ := eF.surjective F
  rw [heF t] at hu hv hw
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hw
  have hir : i ≠ r := fun h ↦ huw (hi.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hr))
  have hjr : j ≠ r := fun h ↦ hvw (hj.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hr))
  have hij : i ≠ j := fun h ↦ huv (hi.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hj))
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set gt := B.faceGrp t
  have hbij := permFin3_bijective (B.facePerm t).1
  rw [Nat.mod_eq_of_lt (B.facePerm t).2] at hbij
  set i' := permFin3 (B.facePerm t).1 i
  set j' := permFin3 (B.facePerm t).1 j
  set r' := permFin3 (B.facePerm t).1 r
  have hir' : i' ≠ r' := hbij.1.ne hir
  have hjr' : j' ≠ r' := hbij.1.ne hjr
  have hij' : i' ≠ j' := hbij.1.ne hij
  have hor : (i' = nextFin3 r' ∧ j' = prevFin3 r') ∨ (i' = prevFin3 r' ∧ j' = nextFin3 r') :=
    (by decide : ∀ a b c : Fin 3, a ≠ c → b ≠ c → a ≠ b →
      (a = nextFin3 c ∧ b = prevFin3 c) ∨ (a = prevFin3 c ∧ b = nextFin3 c))
      i' j' r' hir' hjr' hij'
  have hin_pos : 0 < ⟪u.1 - w.1, v.1 - w.1⟫ := by
    rw [← hi, ← hj, ← hr, heV, heV, heV, B.pos_tri_orb t i, B.pos_tri_orb t j, B.pos_tri_orb t r,
      ← (ihAct gt).map_sub, ← (ihAct gt).map_sub, (ihAct gt).inner_map_map]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show permFin3 (B.facePerm t).1 i = nextFin3 r' from h1,
        show permFin3 (B.facePerm t).1 j = prevFin3 r' from h2]
      exact B.hface_acute fo r'
    · rw [show permFin3 (B.facePerm t).1 i = prevFin3 r' from h1,
        show permFin3 (B.facePerm t).1 j = nextFin3 r' from h2, real_inner_comm]
      exact B.hface_acute fo r'
  have hu_pos : 0 < ‖u.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huw))
  have hv_pos : 0 < ‖v.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hvw))
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) := by
    have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u.1 - w.1) (v.1 - w.1)
    exact pos_of_mul_pos_left (hin_pos.trans_eq hprod.symm) (mul_pos hu_pos hv_pos).le
  refine ⟨hcos_pos, ?_⟩
  by_contra hge; push Not at hge
  have hnp := Real.cos_nonpos_of_pi_div_two_le_of_le hge
    ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos]))
  linarith

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3` witness for `B.toPolytope`. -/
noncomputable def toIntrinsicDelaunay3 : IntrinsicDelaunay3 B.toPolytope :=
  B.toSupportTriData3.toIntrinsicDelaunay3 B.twin B.htwin_inv
    (fun s h ↦ B.htwin_ne s (congrArg Prod.fst h))
    B.htwin_src B.htwin_dst
    (fun F {_u _v _w} hu hv hw huw hvw huv ↦ (B.facets_acute F hu hv hw huw hvw huv).1)

-- tier: T1
/-- Universal spherical Voronoi covering radius bound on `B.toMidsphere`:
if every representative facet `fo : Fin nFO` has a nonzero vector `z fo` with positive inner
products and `c² * (‖z fo‖² * ‖v_r‖²) < ⟪z fo, v_r⟫²` (`0 < c < 1`), then
`maxVoronoiRadius B.toMidsphere / B.toMidsphere.r_mid ≤ arccos c`. -/
theorem maxVoronoiRadius_le_arccos {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (z : Fin nFO → Euc 3)
    (hz_ne : ∀ fo : Fin nFO, z fo ≠ 0)
    (hz_pos : ∀ (fo : Fin nFO) (r : Fin 3), 0 < ⟪z fo, B.pos (B.tri (B.faceRep fo) r)⟫)
    (hz_cos : ∀ (fo : Fin nFO) (r : Fin 3),
      c ^ 2 * (‖z fo‖ ^ 2 * ‖B.pos (B.tri (B.faceRep fo) r)‖ ^ 2) ≤
        ⟪z fo, B.pos (B.tri (B.faceRep fo) r)⟫ ^ 2) :
    maxVoronoiRadius B.toMidsphere / B.toMidsphere.r_mid ≤ Real.arccos c := by
  set P := B.toPolytope
  set C := B.toMidsphere
  change maxVoronoiRadius C / 1 ≤ Real.arccos c
  rw [div_one]
  refine (maxVoronoiRadius_le_maxFacetCircumradius C).trans ?_
  unfold maxFacetCircumradius
  rw [Finset.sup'_le_iff]
  obtain ⟨_, _, _, _, eV0, eF0, heV0, heF0, _⟩ := B.toSupportTriData3.facets_and_skeleton
  let eV : Fin nV ≃ P.Vertex := eV0
  let eF : Fin nF ≃ P.Facet := eF0
  have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
  have heF : ∀ t : Fin nF,
      (eF t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (B.tri t i)) := heF0
  intro F _
  obtain ⟨t, rfl⟩ := eF.surjective F
  set fo := B.faceOrb t
  set t0 := B.faceRep fo
  set gt := B.faceGrp t
  set zt := ihAct gt (z fo)
  have hzt_pos : 0 < ‖zt‖ := norm_pos_iff.mpr (by
    intro h0; exact hz_ne fo ((ihAct gt).injective (by simpa [zt] using h0)))
  let z_sph : Metric.sphere C.c C.r_mid := ⟨‖zt‖⁻¹ • zt, by
    change ‖zt‖⁻¹ • zt ∈ Metric.sphere (0 : Euc 3) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ hzt_pos.ne']⟩
  refine (projectedFacetCircumradius_le P C.c_mem_interior C.r_mid_pos _ z_sph).trans ?_
  unfold facetMaxVertexDist
  rw [Finset.sup'_le_iff]
  intro u huF
  rw [heF t] at huF
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp huF
  set r' := permFin3 (B.facePerm t).1 r
  set vr := B.pos (B.tri t0 r')
  have hpos_t : (eV (B.tri t r)).1 = ihAct gt vr := by rw [heV, B.pos_tri_orb t r]
  have hvr_pos : 0 < ‖vr‖ := by
    have h0 : 0 < ⟪z fo, vr⟫ := hz_pos fo r'
    refine norm_pos_iff.mpr fun h ↦ ?_
    rw [h, inner_zero_right] at h0; exact lt_irrefl 0 h0
  have hproj : (projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos
      (eV (B.tri t r)) : Euc 3) = ‖vr‖⁻¹ • ihAct gt vr := by
    have hsub := radialProj_sub_center (0 : Euc 3) 1 (eV (B.tri t r)).1
    change (projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos
      (eV (B.tri t r)) : Euc 3) - 0 = (1 / ‖(eV (B.tri t r)).1 - 0‖) • ((eV (B.tri t r)).1 - 0)
      at hsub
    rw [sub_zero, sub_zero, hpos_t, (ihAct gt).norm_map, one_div] at hsub
    exact hsub
  rw [sphericalDist_eq_mul_arccos C.r_mid_pos]
  change 1 * Real.arccos ⟪(1 : ℝ)⁻¹ • (‖zt‖⁻¹ • zt - 0),
    (1 : ℝ)⁻¹ • ((projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos
      (eV (B.tri t r)) : Euc 3) - 0)⟫ ≤ Real.arccos c
  rw [one_mul, inv_one, one_smul, one_smul, sub_zero, sub_zero, hproj,
    real_inner_smul_left, inner_smul_right, (ihAct gt).inner_map_map,
    show ‖zt‖ = ‖z fo‖ from (ihAct gt).norm_map (z fo)]
  have hin_ge : c ≤ ‖z fo‖⁻¹ * (‖vr‖⁻¹ * ⟪z fo, vr⟫) := by
    have hz0 : 0 < ‖z fo‖ := norm_pos_iff.mpr (hz_ne fo)
    have hrhs_nn : 0 ≤ ‖z fo‖⁻¹ * (‖vr‖⁻¹ * ⟪z fo, vr⟫) :=
      mul_nonneg (inv_nonneg.mpr hz0.le) (mul_nonneg (inv_nonneg.mpr hvr_pos.le) (hz_pos fo r').le)
    refine (sq_le_sq₀ hc0.le hrhs_nn).mp ?_
    have hden_pos : 0 < ‖z fo‖ ^ 2 * ‖vr‖ ^ 2 := mul_pos (sq_pos_of_pos hz0) (sq_pos_of_pos hvr_pos)
    have heq : (‖z fo‖⁻¹ * (‖vr‖⁻¹ * ⟪z fo, vr⟫)) ^ 2 =
        ⟪z fo, vr⟫ ^ 2 / (‖z fo‖ ^ 2 * ‖vr‖ ^ 2) := by
      field_simp [hz0.ne', hvr_pos.ne']
    rw [heq, le_div_iff₀ hden_pos]
    exact hz_cos fo r'
  have hin_le1 : ‖z fo‖⁻¹ * (‖vr‖⁻¹ * ⟪z fo, vr⟫) ≤ 1 := by
    have hz0 : 0 < ‖z fo‖ := norm_pos_iff.mpr (hz_ne fo)
    have hcs := real_inner_le_norm (z fo) vr
    have hmul : ‖z fo‖⁻¹ * (‖vr‖⁻¹ * ⟪z fo, vr⟫) ≤ ‖z fo‖⁻¹ * (‖vr‖⁻¹ * (‖z fo‖ * ‖vr‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hvr_pos.le))
        (inv_nonneg.mpr hz0.le)
    refine hmul.trans_eq ?_
    field_simp [hz0.ne', hvr_pos.ne']
  exact Real.strictAntiOn_arccos.antitoneOn
    ⟨by linarith, hc1⟩ ⟨by linarith, hin_le1⟩ hin_ge

-- tier: T1
/-- Vertex norm ratio and tangent length depend ONLY on the vertex orbit `o = B.vOrb v`. -/
theorem orbit_norm_and_tangent_eq :
    let C := B.toMidsphere
    (∀ u : B.toPolytope.Vertex, ∃ o : Fin nVO,
      C.canVertexNormRatio u ^ 2 =
        dot3R (evalVecReal (B.orbSpec o) B.xStar) (evalVecReal (B.orbSpec o) B.xStar) ∧
      C.canTangentLen u ^ 2 =
        dot3R (evalVecReal (B.orbSpec o) B.xStar) (evalVecReal (B.orbSpec o) B.xStar) - 1) ∧
    (∀ v : Fin nV, ∃ u : B.toPolytope.Vertex,
      C.canVertexNormRatio u ^ 2 =
        dot3R (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar)
          (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar) ∧
      C.canTangentLen u ^ 2 =
        dot3R (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar)
          (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar) - 1) := by
  dsimp only
  set C := B.toMidsphere
  obtain ⟨_, _, _, _, eV0, _, heV0, _, _⟩ := B.toSupportTriData3.facets_and_skeleton
  let eV : Fin nV ≃ B.toPolytope.Vertex := eV0
  have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
  have hval : ∀ v : Fin nV,
      C.canVertexNormRatio (eV v) ^ 2 =
        dot3R (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar)
          (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar) ∧
      C.canTangentLen (eV v) ^ 2 =
        dot3R (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar)
          (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar) - 1 := fun v ↦ by
    have hr : C.canVertexNormRatio (eV v) = ‖B.pos v‖ := by
      change ‖(eV v).1 - 0‖ / 1 = ‖B.pos v‖
      rw [sub_zero, div_one, heV v]
    have hsq : C.canVertexNormRatio (eV v) ^ 2 =
        dot3R (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar)
          (evalVecReal (B.orbSpec (B.vOrb v)) B.xStar) := by
      rw [hr]
      dsimp only [pos, ihPos]
      rw [(ihAct (B.vGrp v)).norm_map, norm_sq_toEuc3]
    exact ⟨hsq, by linarith [C.one_add_sq_canTangentLen (eV v)]⟩
  refine ⟨fun u ↦ ?_, fun v ↦ ⟨eV v, hval v⟩⟩
  obtain ⟨v, rfl⟩ := eV.surjective u
  exact ⟨B.vOrb v, hval v⟩

-- tier: T1
/-- Facet angle cosine orbit reduction: every facet corner `(F, u, v, w)` of `B.toPolytope` has the
EXACT same angle and cosine as some representative facet corner `(fo, r)`. -/
theorem facet_angle_orbit_reduction :
    let P := B.toPolytope
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      ∃ (fo : Fin nFO) (r : Fin 3),
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) =
          InnerProductGeometry.angle
            (B.pos (B.tri (B.faceRep fo) (nextFin3 r)) - B.pos (B.tri (B.faceRep fo) r))
            (B.pos (B.tri (B.faceRep fo) (prevFin3 r)) - B.pos (B.tri (B.faceRep fo) r))) ∧
    (∀ (fo : Fin nFO) (r : Fin 3),
      ∃ (F : P.Facet) (u v w : P.Vertex),
        u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
        u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) =
          InnerProductGeometry.angle
            (B.pos (B.tri (B.faceRep fo) (nextFin3 r)) - B.pos (B.tri (B.faceRep fo) r))
            (B.pos (B.tri (B.faceRep fo) (prevFin3 r)) - B.pos (B.tri (B.faceRep fo) r))) := by
  dsimp only
  set P := B.toPolytope
  obtain ⟨_, _, _, _, eV0, eF0, heV0, heF0, _⟩ := B.toSupportTriData3.facets_and_skeleton
  let eV : Fin nV ≃ P.Vertex := eV0
  let eF : Fin nF ≃ P.Facet := eF0
  have heV : ∀ v : Fin nV, (eV v).1 = B.pos v := heV0
  have heF : ∀ t : Fin nF,
      (eF t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (B.tri t i)) := heF0
  constructor
  · intro F u v w hu hv hw huw hvw huv
    obtain ⟨t, rfl⟩ := eF.surjective F
    rw [heF t] at hu hv hw
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hw
    have hir : i ≠ r := fun h ↦ huw (hi.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hr))
    have hjr : j ≠ r := fun h ↦ hvw (hj.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hr))
    have hij : i ≠ j := fun h ↦ huv (hi.symm.trans ((congrArg (fun x ↦ eV (B.tri t x)) h).trans hj))
    set fo := B.faceOrb t; set gt := B.faceGrp t
    have hbij := permFin3_bijective (B.facePerm t).1
    rw [Nat.mod_eq_of_lt (B.facePerm t).2] at hbij
    set i' := permFin3 (B.facePerm t).1 i
    set j' := permFin3 (B.facePerm t).1 j
    set r' := permFin3 (B.facePerm t).1 r
    have hor : (i' = nextFin3 r' ∧ j' = prevFin3 r') ∨ (i' = prevFin3 r' ∧ j' = nextFin3 r') :=
      (by decide : ∀ a b c : Fin 3, a ≠ c → b ≠ c → a ≠ b →
        (a = nextFin3 c ∧ b = prevFin3 c) ∨ (a = prevFin3 c ∧ b = nextFin3 c))
        i' j' r' (hbij.1.ne hir) (hbij.1.ne hjr) (hbij.1.ne hij)
    refine ⟨fo, r', ?_⟩
    rw [← hi, ← hj, ← hr, heV, heV, heV, B.pos_tri_orb t i, B.pos_tri_orb t j, B.pos_tri_orb t r,
      ← (ihAct gt).map_sub, ← (ihAct gt).map_sub]
    have hang_map : InnerProductGeometry.angle
        ((ihAct gt) (B.pos (B.tri (B.faceRep fo) i') - B.pos (B.tri (B.faceRep fo) r')))
        ((ihAct gt) (B.pos (B.tri (B.faceRep fo) j') - B.pos (B.tri (B.faceRep fo) r'))) =
        InnerProductGeometry.angle
          (B.pos (B.tri (B.faceRep fo) i') - B.pos (B.tri (B.faceRep fo) r'))
          (B.pos (B.tri (B.faceRep fo) j') - B.pos (B.tri (B.faceRep fo) r')) :=
      (ihAct gt).toLinearIsometry.angle_map _ _
    rw [hang_map]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, InnerProductGeometry.angle_comm]
  · intro fo r
    set t0 := B.faceRep fo
    refine ⟨eF t0, eV (B.tri t0 (nextFin3 r)), eV (B.tri t0 (prevFin3 r)), eV (B.tri t0 r),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heF t0]; exact Finset.mem_image.mpr ⟨nextFin3 r, Finset.mem_univ _, rfl⟩
    · rw [heF t0]; exact Finset.mem_image.mpr ⟨prevFin3 r, Finset.mem_univ _, rfl⟩
    · rw [heF t0]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    · exact eV.injective.ne ((B.toClosedTriData3.tri_inj t0).ne
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) r))
    · exact eV.injective.ne ((B.toClosedTriData3.tri_inj t0).ne
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) r))
    · exact eV.injective.ne ((B.toClosedTriData3.tri_inj t0).ne
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) r))
    · rw [heV, heV, heV]

end IhPolyBundle

/-! ### 7. Fast Kernel-Verifiable 32-Bit & 64-Bit Geometric Checkers -/

/-- Structurally recursive binary range checker on `[lo, lo + 2^d) ∩ [0, hi)` (`d ≤ 11` covers
lengths up to `2048` with recursion depth `≤ 11` and zero `WellFounded.fix` overhead!). -/
def checkRangePow2 (n : ℕ) (f : Fin n → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if hk : lo < hi ∧ lo < n then f ⟨lo, hk.2⟩ else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else checkRangePow2 n f hi d lo && checkRangePow2 n f hi d (lo + 2 ^ d)

-- tier: T1
theorem forall_of_checkRangePow2 {n : ℕ} {f : Fin n → Bool} (hi : ℕ) :
    ∀ (d lo : ℕ), checkRangePow2 n f hi d lo = true →
      ∀ i : Fin n, lo ≤ i.1 → i.1 < hi → i.1 < lo + 2 ^ d → f i = true
  | 0, lo, h, i, hlo, hhi, hpow => by
    have heq : lo = i.1 := by omega
    have hk : lo < hi ∧ lo < n := ⟨heq ▸ hhi, heq ▸ i.2⟩
    simp only [checkRangePow2, dite_eq_left hk] at h
    exact (Fin.ext heq : (⟨lo, hk.2⟩ : Fin n) = i) ▸ h
  | d + 1, lo, h, i, hlo, hhi, hpow => by
    have hnot : ¬ hi ≤ lo := by omega
    simp only [checkRangePow2, hnot, ↓reduceIte, Bool.and_eq_true] at h
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : i.1 < lo + 2 ^ d
    · exact forall_of_checkRangePow2 hi d lo h.1 i hlo hhi hlt
    · exact forall_of_checkRangePow2 hi d (lo + 2 ^ d) h.2 i (by omega) hhi (by omega)

/-- Kernel-reducible binary divide-and-conquer range checker on `[lo, lo + len)` (for `len ≤ 2048`,
recursion depth `≤ 11`, pure structural recursion on `Nat`). -/
def checkRangeBin (n : ℕ) (f : Fin n → Bool) (lo len : ℕ) : Bool :=
  if len ≤ 2048 then checkRangePow2 n f (lo + len) 11 lo else false

-- tier: T1
theorem forall_of_checkRangeBin {n : ℕ} {f : Fin n → Bool}
    (len lo : ℕ) (h : checkRangeBin n f lo len = true) :
    ∀ i : Fin n, lo ≤ i.1 → i.1 < lo + len → f i = true := by
  intro i hlo hhi
  unfold checkRangeBin at h
  by_cases hle : len ≤ 2048
  · simp only [hle, ↓reduceIte] at h
    exact forall_of_checkRangePow2 (lo + len) 11 lo h i hlo hhi (by omega)
  · simp only [hle, ↓reduceIte, Bool.false_eq_true] at h

/-- Verify precomputed `vertGeo` enclosures on a range `[lo, lo + len)` of vertices. -/
def checkVertGeoRange {d nV nVO : ℕ} (pRes : ℕ) (xHatInt : Fin d → ℤ)
    (orbSpec : Fin nVO → VecSpec d) (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120)
    (vertGeo : Fin nV → Vec3DI) (lo len : ℕ) : Bool :=
  let scale : ℤ := DI.pow2Z 32
  let xG : Fin d → DI := boxDI pRes 32 xHatInt
  checkRangeBin nV (fun v ↦
    let base := Vec3DI.ofFn (evalVecDI scale s5Geo (orbSpec (vOrb v)) xG)
    (mat3Q5MulVecDI scale s5Geo (ihMat (vGrp v)) base).subset (vertGeo v)) lo len

-- tier: T1
theorem mem_vertGeo_of_checkRange {d nV nVO : ℕ} {pRes : ℕ} {rDen : ℤ}
    (hr : (2 : ℤ) ^ 32 ≤ rDen)
    (xHatInt : Fin d → ℤ) {xStar : Fin d → ℝ}
    (hx : xStar ∈ Metric.closedBall (fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) (1 / (rDen : ℝ)))
    (orbSpec : Fin nVO → VecSpec d) (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120)
    (vertGeo : Fin nV → Vec3DI) {lo len : ℕ}
    (hchk : checkVertGeoRange pRes xHatInt orbSpec vOrb vGrp vertGeo lo len = true)
    (v : Fin nV) (hlo : lo ≤ v.1) (hhi : v.1 < lo + len) :
    Vec3DI.Mem 32 (ihPos orbSpec vOrb vGrp xStar v) (vertGeo v) := by
  have hall := forall_of_checkRangeBin len lo hchk v hlo hhi
  have hxG : ∀ q, DI.Mem 32 (xStar q) (boxDI pRes 32 xHatInt q) :=
    mem_boxDI_of_closedBall hr xHatInt hx
  have hbase := Vec3DI.mem_evalVecSpec (DI.pow2Z_eq 32) s5Geo_mem (orbSpec (vOrb v)) hxG
  have hmul := Vec3DI.mem_mat3Q5Mul (DI.pow2Z_eq 32) s5Geo_mem (ihMat (vGrp v)) hbase
  rw [← ihAct_eq_mat3Q5Real] at hmul
  exact Vec3DI.mem_of_subset hmul hall

/-- Check precomputed `faceNormGeo fo = (nI, detI)` and strict supporting-hyperplane slack on ALL
off-face vertices `w ∉ t0` for a single representative face orbit `fo`. -/
def checkFaceSupportOrbit {nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (faceRep : Fin nFO → Fin nF) (vertGeo : Fin nV → Vec3DI)
    (faceNormGeo : Fin nFO → Vec3DI × DI) (fo : Fin nFO) : Bool :=
  let scale : ℤ := DI.pow2Z 32
  let t0 := faceRep fo
  let a := tri t0 0; let b := tri t0 1; let c := tri t0 2
  let va := vertGeo a; let vb := vertGeo b; let vc := vertGeo c
  let nCalc := Vec3DI.cross scale (vb.sub va) (vc.sub va)
  let detCalc := Vec3DI.dot scale nCalc va
  let (nI, detI) := faceNormGeo fo
  nCalc.subset nI && detCalc.subset detI && (0 < detI.lo) &&
  checkRangeBin nV (fun w ↦
    if w == a || w == b || w == c then true
    else 0 < (DI.sub detI (Vec3DI.dot scale nI (vertGeo w))).lo) 0 nV

-- tier: T1
theorem face_support_of_check {nV nF nFO : ℕ} {pos : Fin nV → Euc 3}
    (tri : Fin nF → Fin 3 → Fin nV) (faceRep : Fin nFO → Fin nF)
    (vertGeo : Fin nV → Vec3DI) (hvg : ∀ v, Vec3DI.Mem 32 (pos v) (vertGeo v))
    (faceNormGeo : Fin nFO → Vec3DI × DI) (fo : Fin nFO)
    (hchk : checkFaceSupportOrbit tri faceRep vertGeo faceNormGeo fo = true) :
    let t0 := faceRep fo
    let u0 := pos (tri t0 0); let u1 := pos (tri t0 1); let u2 := pos (tri t0 2)
    let n := eucCross3 (u1 - u0) (u2 - u0)
    0 < ⟪n, u0⟫ ∧ ∀ w : Fin nV, (∀ r : Fin 3, tri t0 r ≠ w) → ⟪n, pos w⟫ < ⟪n, u0⟫ := by
  dsimp only
  simp only [checkFaceSupportOrbit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hn_sub, hdet_sub⟩, hdet_pos⟩, hall⟩ := hchk
  set t0 := faceRep fo
  set u0 := pos (tri t0 0); set u1 := pos (tri t0 1); set u2 := pos (tri t0 2)
  set n := eucCross3 (u1 - u0) (u2 - u0)
  have hn_mem : Vec3DI.Mem 32 n (faceNormGeo fo).1 :=
    Vec3DI.mem_of_subset
      (Vec3DI.mem_cross (DI.pow2Z_eq 32) (Vec3DI.mem_sub (hvg _) (hvg _))
        (Vec3DI.mem_sub (hvg _) (hvg _))) hn_sub
  have hdet_mem : DI.Mem 32 ⟪n, u0⟫ (faceNormGeo fo).2 :=
    DI.mem_of_subset
      (Vec3DI.mem_dot (DI.pow2Z_eq 32)
        (Vec3DI.mem_cross (DI.pow2Z_eq 32) (Vec3DI.mem_sub (hvg _) (hvg _))
          (Vec3DI.mem_sub (hvg _) (hvg _))) (hvg _)) hdet_sub
  refine ⟨pos_of_DI_lo_pos hdet_mem hdet_pos, fun w hnot ↦ ?_⟩
  have hw := forall_of_checkRangeBin nV 0 hall w (Nat.zero_le _) (by omega)
  have hne0 : (w == tri t0 0) = false := beq_false_of_ne (hnot 0).symm
  have hne1 : (w == tri t0 1) = false := beq_false_of_ne (hnot 1).symm
  have hne2 : (w == tri t0 2) = false := beq_false_of_ne (hnot 2).symm
  simp only [hne0, hne1, hne2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at hw
  have hsub := DI.mem_sub hdet_mem (Vec3DI.mem_dot (DI.pow2Z_eq 32) hn_mem (hvg w))
  linarith [pos_of_DI_lo_pos hsub hw]

/-- Check strict interior tangency on all `d` edge representatives using `vertGeo`. -/
def checkEdgeInteriorGeo {d nV : ℕ} (edgeRep : Fin d → Fin nV × Fin nV)
    (vertGeo : Fin nV → Vec3DI) : Bool :=
  let scale : ℤ := DI.pow2Z 32
  (List.finRange d).all fun e ↦
    let va := vertGeo (edgeRep e).1; let vb := vertGeo (edgeRep e).2
    let na2 := Vec3DI.dot scale va va; let nb2 := Vec3DI.dot scale vb vb
    let ab := Vec3DI.dot scale va vb
    (0 < (DI.sub na2 ab).lo) && (0 < (DI.sub nb2 ab).lo)

-- tier: T1
theorem edge_interior_of_check {d nV : ℕ} {pos : Fin nV → Euc 3}
    (edgeRep : Fin d → Fin nV × Fin nV) (vertGeo : Fin nV → Vec3DI)
    (hvg : ∀ v, Vec3DI.Mem 32 (pos v) (vertGeo v))
    (hchk : checkEdgeInteriorGeo edgeRep vertGeo = true) (e : Fin d) :
    ⟪pos (edgeRep e).1, pos (edgeRep e).2⟫ < ‖pos (edgeRep e).1‖ ^ 2 ∧
    ⟪pos (edgeRep e).1, pos (edgeRep e).2⟫ < ‖pos (edgeRep e).2‖ ^ 2 := by
  have he := List.all_eq_true.mp hchk e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hna := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hvg (edgeRep e).1) (hvg (edgeRep e).1)
  have hnb := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hvg (edgeRep e).2) (hvg (edgeRep e).2)
  have hab := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hvg (edgeRep e).1) (hvg (edgeRep e).2)
  rw [real_inner_self_eq_norm_sq] at hna hnb
  exact ⟨by linarith [pos_of_DI_lo_pos (DI.mem_sub hna hab) he.1],
    by linarith [pos_of_DI_lo_pos (DI.mem_sub hnb hab) he.2]⟩

/-- Check strict facet acuteness on all `nFO` representative faces using `vertGeo`. -/
def checkFaceAcuteGeo {nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (faceRep : Fin nFO → Fin nF) (vertGeo : Fin nV → Vec3DI) : Bool :=
  let scale : ℤ := DI.pow2Z 32
  (List.finRange nFO).all fun fo ↦
    let t0 := faceRep fo
    (List.finRange 3).all fun r ↦
      let u := (vertGeo (tri t0 (nextFin3 r))).sub (vertGeo (tri t0 r))
      let w := (vertGeo (tri t0 (prevFin3 r))).sub (vertGeo (tri t0 r))
      0 < (Vec3DI.dot scale u w).lo

-- tier: T1
theorem face_acute_of_check {nV nF nFO : ℕ} {pos : Fin nV → Euc 3}
    (tri : Fin nF → Fin 3 → Fin nV) (faceRep : Fin nFO → Fin nF)
    (vertGeo : Fin nV → Vec3DI) (hvg : ∀ v, Vec3DI.Mem 32 (pos v) (vertGeo v))
    (hchk : checkFaceAcuteGeo tri faceRep vertGeo = true) (fo : Fin nFO) (r : Fin 3) :
    0 < ⟪pos (tri (faceRep fo) (nextFin3 r)) - pos (tri (faceRep fo) r),
      pos (tri (faceRep fo) (prevFin3 r)) - pos (tri (faceRep fo) r)⟫ := by
  have h1 := List.all_eq_true.mp hchk fo (List.mem_finRange fo)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 r (List.mem_finRange r))
  exact pos_of_DI_lo_pos
    (Vec3DI.mem_dot (DI.pow2Z_eq 32) (Vec3DI.mem_sub (hvg _) (hvg _))
      (Vec3DI.mem_sub (hvg _) (hvg _))) h2

/-- Check spherical Voronoi circumradius cosine bound `cos > vorNum / vorDen` across all `nFO`
representative faces using `zHatInt` (scaled by `2^16`) and `vertGeo` (precision `32`). -/
def checkFaceVoronoiGeo {nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (faceRep : Fin nFO → Fin nF) (vertGeo : Fin nV → Vec3DI)
    (zHatInt : Fin nFO → Fin 3 → ℤ) (vorNum vorDen : ℤ) : Bool :=
  let scale : ℤ := DI.pow2Z 32
  let sh16 : ℤ := DI.pow2Z 16
  (List.finRange nFO).all fun fo ↦
    let zI : Vec3DI :=
      (DI.point (zHatInt fo 0 * sh16), DI.point (zHatInt fo 1 * sh16),
       DI.point (zHatInt fo 2 * sh16))
    let zn2 := Vec3DI.dot scale zI zI
    (0 < zn2.lo) &&
    (List.finRange 3).all fun r ↦
      let vr := vertGeo (tri (faceRep fo) r)
      let inZV := Vec3DI.dot scale zI vr
      let vn2 := Vec3DI.dot scale vr vr
      let lhs := DI.scaleInt (vorNum * vorNum) (DI.mulS scale zn2 vn2)
      let rhs := DI.scaleInt (vorDen * vorDen) (DI.mulS scale inZV inZV)
      (0 < inZV.lo) && (lhs.hi < rhs.lo)

-- tier: T1
theorem voronoi_of_check {d nV nF nVO nFO : ℕ} (B : IhPolyBundle d nV nF nVO nFO)
    (vertGeo : Fin nV → Vec3DI) (hvg : ∀ v, Vec3DI.Mem 32 (B.pos v) (vertGeo v))
    (zHatInt : Fin nFO → Fin 3 → ℤ) {vorNum vorDen : ℤ}
    (hnum : 0 < vorNum) (hden : 0 < vorDen) (hlt : vorNum ≤ vorDen)
    (hchk : checkFaceVoronoiGeo B.tri B.faceRep vertGeo zHatInt vorNum vorDen = true) :
    maxVoronoiRadius B.toMidsphere / B.toMidsphere.r_mid ≤
      Real.arccos ((vorNum : ℝ) / (vorDen : ℝ)) := by
  let zR : Fin nFO → Euc 3 := fun fo ↦
    toEuc3 (vec3R ((zHatInt fo 0 : ℝ) / (2 : ℝ) ^ 16)
      ((zHatInt fo 1 : ℝ) / (2 : ℝ) ^ 16) ((zHatInt fo 2 : ℝ) / (2 : ℝ) ^ 16))
  have hz_mem : ∀ fo : Fin nFO, Vec3DI.Mem 32 (zR fo)
      (DI.point (zHatInt fo 0 * DI.pow2Z 16), DI.point (zHatInt fo 1 * DI.pow2Z 16),
       DI.point (zHatInt fo 2 * DI.pow2Z 16)) := fun fo ↦ by
    have hpt : ∀ m : ℤ,
        DI.Mem 32 ((m : ℝ) / (2 : ℝ) ^ 16) (DI.point (m * DI.pow2Z 16)) := fun m ↦ by
      simp only [DI.Mem, DI.point, DI.pow2Z_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      have hpow : (2 : ℝ) ^ 32 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 16 := by norm_num
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (by norm_num)]
      exact ⟨le_rfl, le_rfl⟩
    exact ⟨hpt _, hpt _, hpt _⟩
  have hdenR : (0 : ℝ) < (vorDen : ℝ) := Int.cast_pos.mpr hden
  have hc0 : 0 < (vorNum : ℝ) / (vorDen : ℝ) := div_pos (Int.cast_pos.mpr hnum) hdenR
  have hc1 : (vorNum : ℝ) / (vorDen : ℝ) ≤ 1 := (div_le_one hdenR).mpr (by exact_mod_cast hlt)
  refine B.maxVoronoiRadius_le_arccos hc0 hc1 zR ?_ ?_ ?_
  · intro fo h0
    have hfo := List.all_eq_true.mp hchk fo (List.mem_finRange fo)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfo
    have hzn := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hz_mem fo) (hz_mem fo)
    rw [real_inner_self_eq_norm_sq, h0, norm_zero, zero_pow two_ne_zero] at hzn
    exact lt_irrefl 0 (pos_of_DI_lo_pos hzn hfo.1)
  · intro fo r
    have hfo := List.all_eq_true.mp hchk fo (List.mem_finRange fo)
    simp only [Bool.and_eq_true] at hfo
    have hr := List.all_eq_true.mp hfo.2 r (List.mem_finRange r)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact pos_of_DI_lo_pos (Vec3DI.mem_dot (DI.pow2Z_eq 32) (hz_mem fo) (hvg _)) hr.1
  · intro fo r
    have hfo := List.all_eq_true.mp hchk fo (List.mem_finRange fo)
    simp only [Bool.and_eq_true] at hfo
    have hr := List.all_eq_true.mp hfo.2 r (List.mem_finRange r)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hzn := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hz_mem fo) (hz_mem fo)
    have hvn := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hvg (B.tri (B.faceRep fo) r))
      (hvg (B.tri (B.faceRep fo) r))
    have hin := Vec3DI.mem_dot (DI.pow2Z_eq 32) (hz_mem fo) (hvg (B.tri (B.faceRep fo) r))
    rw [real_inner_self_eq_norm_sq] at hzn hvn
    have hlhs := DI.mem_scaleInt (vorNum * vorNum) (DI.mem_mulS (DI.pow2Z_eq 32) hzn hvn)
    have hrhs := DI.mem_scaleInt (vorDen * vorDen) (DI.mem_mulS (DI.pow2Z_eq 32) hin hin)
    have hltR : ((DI.scaleInt (vorNum * vorNum) (DI.mulS (DI.pow2Z 32)
        (Vec3DI.dot (DI.pow2Z 32) (DI.point (zHatInt fo 0 * DI.pow2Z 16),
          DI.point (zHatInt fo 1 * DI.pow2Z 16), DI.point (zHatInt fo 2 * DI.pow2Z 16))
          (DI.point (zHatInt fo 0 * DI.pow2Z 16), DI.point (zHatInt fo 1 * DI.pow2Z 16),
            DI.point (zHatInt fo 2 * DI.pow2Z 16)))
        (Vec3DI.dot (DI.pow2Z 32) (vertGeo (B.tri (B.faceRep fo) r))
          (vertGeo (B.tri (B.faceRep fo) r))))).hi : ℝ) <
        ((DI.scaleInt (vorDen * vorDen) (DI.mulS (DI.pow2Z 32)
          (Vec3DI.dot (DI.pow2Z 32) (DI.point (zHatInt fo 0 * DI.pow2Z 16),
            DI.point (zHatInt fo 1 * DI.pow2Z 16), DI.point (zHatInt fo 2 * DI.pow2Z 16))
            (vertGeo (B.tri (B.faceRep fo) r)))
          (Vec3DI.dot (DI.pow2Z 32) (DI.point (zHatInt fo 0 * DI.pow2Z 16),
            DI.point (zHatInt fo 1 * DI.pow2Z 16), DI.point (zHatInt fo 2 * DI.pow2Z 16))
            (vertGeo (B.tri (B.faceRep fo) r))))).lo : ℝ) := by exact_mod_cast hr.2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 32 := krawczyk_pow_two_pos 32
    have hmul : ((vorNum * vorNum : ℤ) : ℝ) * (‖zR fo‖ ^ 2 * ‖B.pos (B.tri (B.faceRep fo) r)‖ ^ 2) <
        ((vorDen * vorDen : ℤ) : ℝ) * (⟪zR fo, B.pos (B.tri (B.faceRep fo) r)⟫ *
          ⟪zR fo, B.pos (B.tri (B.faceRep fo) r)⟫) := by
      nlinarith [hlhs.2, hrhs.1]
    push_cast at hmul
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hdenR)]
    nlinarith

/-- Check 64-bit Table 2 squared-norm enclosures across all `nVO` vertex orbits:
all orbits lie in `[rMinSqLo, rMaxSqHi] / 2^64`, `maxOrb` has lower bound `≥ rMaxSqLo / 2^64`,
and `minOrb` has upper bound `≤ rMinSqHi / 2^64`. -/
def checkTable2Orbits {d nVO : ℕ} (pRes : ℕ) (xHatInt : Fin d → ℤ)
    (orbSpec : Fin nVO → VecSpec d) (maxOrb minOrb : Fin nVO)
    (rMaxSqLo rMaxSqHi rMinSqLo rMinSqHi : ℤ) : Bool :=
  let scale : ℤ := DI.pow2Z 64
  let xT : Fin d → DI := boxDI pRes 64 xHatInt
  let nsq (o : Fin nVO) : DI :=
    let v := Vec3DI.ofFn (evalVecDI scale s5Tab (orbSpec o) xT)
    Vec3DI.dot scale v v
  ((List.finRange nVO).all fun o ↦
    let q := nsq o
    (rMinSqLo ≤ q.lo) && (q.hi ≤ rMaxSqHi)) &&
  (rMaxSqLo ≤ (nsq maxOrb).lo) &&
  ((nsq minOrb).hi ≤ rMinSqHi)

-- tier: T1
/-- Soundness of `checkTable2Orbits`: certifies `R_can`, `t_min`, `t_max`, and `τ` against
exact 16-digit integer brackets `[lo, hi] / 10^16`. -/
theorem table2_orbits_of_check {d nV nF nVO nFO pRes : ℕ} {rDen : ℤ}
    (B : IhPolyBundle d nV nF nVO nFO) (hr : (2 : ℤ) ^ 64 ≤ rDen)
    (xHatInt : Fin d → ℤ)
    (hx : B.xStar ∈ Metric.closedBall (fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) (1 / (rDen : ℝ)))
    (maxOrb minOrb : Fin nVO) (vMax vMin : Fin nV)
    (hvMax : B.vOrb vMax = maxOrb) (hvMin : B.vOrb vMin = minOrb)
    {rMaxSqLo rMaxSqHi rMinSqLo rMinSqHi Rlo Rhi tMinLo tMinHi tMaxLo tMaxHi tauLo tauHi : ℤ}
    (hchk : checkTable2Orbits pRes xHatInt B.orbSpec maxOrb minOrb
      rMaxSqLo rMaxSqHi rMinSqLo rMinSqHi = true)
    (hS : (10 : ℤ) ^ 16 > 0)
    (hR_pos : 0 < Rlo) (hR_le : Rlo ≤ Rhi)
    (htMin_pos : 0 < tMinLo) (htMin_le : tMinLo ≤ tMinHi)
    (htMax_pos : 0 < tMaxLo) (htMax_le : tMaxLo ≤ tMaxHi)
    (hR_lo : Rlo * Rlo * DI.pow2Z 64 ≤ rMaxSqLo * (10 : ℤ) ^ 32)
    (hR_hi : rMaxSqHi * (10 : ℤ) ^ 32 ≤ Rhi * Rhi * DI.pow2Z 64)
    (htMin_lo : tMinLo * tMinLo * DI.pow2Z 64 ≤ (rMinSqLo - DI.pow2Z 64) * (10 : ℤ) ^ 32)
    (htMin_hi : (rMinSqHi - DI.pow2Z 64) * (10 : ℤ) ^ 32 ≤ tMinHi * tMinHi * DI.pow2Z 64)
    (htMax_lo : tMaxLo * tMaxLo * DI.pow2Z 64 ≤ (rMaxSqLo - DI.pow2Z 64) * (10 : ℤ) ^ 32)
    (htMax_hi : (rMaxSqHi - DI.pow2Z 64) * (10 : ℤ) ^ 32 ≤ tMaxHi * tMaxHi * DI.pow2Z 64)
    (htau_lo : tauLo * tMinHi ≤ tMaxLo * (10 : ℤ) ^ 16)
    (htau_hi : tMaxHi * (10 : ℤ) ^ 16 ≤ tauHi * tMinLo) :
    let C := B.toMidsphere
    (Rlo : ℝ) / 10 ^ 16 ≤ C.canCircumradius ∧ C.canCircumradius ≤ (Rhi : ℝ) / 10 ^ 16 ∧
    (tMinLo : ℝ) / 10 ^ 16 ≤ C.canTangentMin ∧ C.canTangentMin ≤ (tMinHi : ℝ) / 10 ^ 16 ∧
    (tMaxLo : ℝ) / 10 ^ 16 ≤ C.canTangentMax ∧ C.canTangentMax ≤ (tMaxHi : ℝ) / 10 ^ 16 ∧
    (tauLo : ℝ) / 10 ^ 16 ≤ C.canPackingDistortion ∧
      C.canPackingDistortion ≤ (tauHi : ℝ) / 10 ^ 16 := by
  dsimp only
  have _ := hS
  set C := B.toMidsphere
  have hxT := mem_boxDI_of_closedBall hr xHatInt hx
  have hnsq_mem : ∀ o : Fin nVO,
      DI.Mem 64 (dot3R (evalVecReal (B.orbSpec o) B.xStar) (evalVecReal (B.orbSpec o) B.xStar))
        (Vec3DI.dot (DI.pow2Z 64)
          (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec o) (boxDI pRes 64 xHatInt)))
          (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec o) (boxDI pRes 64 xHatInt)))) :=
    fun o ↦ by
      have hv := Vec3DI.mem_evalVecSpec (DI.pow2Z_eq 64) s5Tab_mem (B.orbSpec o) hxT
      have hdot := Vec3DI.mem_dot (DI.pow2Z_eq 64) hv hv
      rwa [inner_toEuc3] at hdot
  simp only [checkTable2Orbits, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hall, hmax_lo⟩, hmin_hi⟩ := hchk
  have hp64 : (0 : ℝ) < (2 : ℝ) ^ 64 := krawczyk_pow_two_pos 64
  have hS16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
  have hS32 : ((10 : ℝ) ^ 16) ^ 2 = (10 : ℝ) ^ 32 := by norm_num
  have horb_bnd : ∀ o : Fin nVO,
      (rMinSqLo : ℝ) / (2 : ℝ) ^ 64 ≤
        dot3R (evalVecReal (B.orbSpec o) B.xStar) (evalVecReal (B.orbSpec o) B.xStar) ∧
      dot3R (evalVecReal (B.orbSpec o) B.xStar) (evalVecReal (B.orbSpec o) B.xStar) ≤
        (rMaxSqHi : ℝ) / (2 : ℝ) ^ 64 := fun o ↦ by
    have ho := List.all_eq_true.mp hall o (List.mem_finRange o)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    set q := Vec3DI.dot (DI.pow2Z 64)
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec o) (boxDI pRes 64 xHatInt)))
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec o) (boxDI pRes 64 xHatInt)))
    have hm : DI.Mem 64 (dot3R (evalVecReal (B.orbSpec o) B.xStar)
        (evalVecReal (B.orbSpec o) B.xStar)) q := hnsq_mem o
    have h1 : (rMinSqLo : ℝ) ≤ (q.lo : ℝ) := by exact_mod_cast ho.1
    have h2 : (q.hi : ℝ) ≤ (rMaxSqHi : ℝ) := by exact_mod_cast ho.2
    exact ⟨(div_le_iff₀ hp64).mpr (h1.trans hm.1), (le_div_iff₀ hp64).mpr (hm.2.trans h2)⟩
  have hmax_ge : (rMaxSqLo : ℝ) / (2 : ℝ) ^ 64 ≤
      dot3R (evalVecReal (B.orbSpec maxOrb) B.xStar)
        (evalVecReal (B.orbSpec maxOrb) B.xStar) := by
    set qM := Vec3DI.dot (DI.pow2Z 64)
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec maxOrb) (boxDI pRes 64 xHatInt)))
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec maxOrb) (boxDI pRes 64 xHatInt)))
    have h1 : (rMaxSqLo : ℝ) ≤ (qM.lo : ℝ) := by exact_mod_cast hmax_lo
    exact (div_le_iff₀ hp64).mpr (h1.trans (hnsq_mem maxOrb).1)
  have hmin_le : dot3R (evalVecReal (B.orbSpec minOrb) B.xStar)
      (evalVecReal (B.orbSpec minOrb) B.xStar) ≤ (rMinSqHi : ℝ) / (2 : ℝ) ^ 64 := by
    set qm := Vec3DI.dot (DI.pow2Z 64)
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec minOrb) (boxDI pRes 64 xHatInt)))
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec minOrb) (boxDI pRes 64 xHatInt)))
    have h2 : (qm.hi : ℝ) ≤ (rMinSqHi : ℝ) := by exact_mod_cast hmin_hi
    exact (le_div_iff₀ hp64).mpr ((hnsq_mem minOrb).2.trans h2)
  have hsq_lo : ∀ {x : ℝ} {a b : ℤ}, 0 ≤ x → 0 < a →
      a * a * DI.pow2Z 64 ≤ b * (10 : ℤ) ^ 32 →
      (b : ℝ) / (2 : ℝ) ^ 64 ≤ x ^ 2 → (a : ℝ) / 10 ^ 16 ≤ x := by
    intro x a b hx0 ha hle hbx
    have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
    have hleR : (a : ℝ) * (a : ℝ) * (2 : ℝ) ^ 64 ≤ (b : ℝ) * (10 : ℝ) ^ 32 := by
      have h := (Int.cast_le (R := ℝ)).mpr hle
      simpa only [DI.pow2Z_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
    refine (sq_le_sq₀ (div_nonneg haR.le hS16.le) hx0).mp ?_
    rw [div_pow, hS32]
    have h1 : (a : ℝ) ^ 2 / (10 : ℝ) ^ 32 ≤ (b : ℝ) / (2 : ℝ) ^ 64 := by
      rw [div_le_div_iff₀ (by norm_num) hp64]; nlinarith
    exact h1.trans hbx
  have hsq_hi : ∀ {x : ℝ} {a b : ℤ}, 0 ≤ x → 0 ≤ a →
      b * (10 : ℤ) ^ 32 ≤ a * a * DI.pow2Z 64 →
      x ^ 2 ≤ (b : ℝ) / (2 : ℝ) ^ 64 → x ≤ (a : ℝ) / 10 ^ 16 := by
    intro x a b hx0 ha hle hxb
    have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hleR : (b : ℝ) * (10 : ℝ) ^ 32 ≤ (a : ℝ) * (a : ℝ) * (2 : ℝ) ^ 64 := by
      have h := (Int.cast_le (R := ℝ)).mpr hle
      simpa only [DI.pow2Z_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
    refine (sq_le_sq₀ hx0 (div_nonneg haR hS16.le)).mp ?_
    rw [div_pow, hS32]
    have h1 : (b : ℝ) / (2 : ℝ) ^ 64 ≤ (a : ℝ) ^ 2 / (10 : ℝ) ^ 32 := by
      rw [div_le_div_iff₀ hp64 (by norm_num)]; nlinarith
    exact hxb.trans h1
  have hsub1_eq : ∀ z : ℤ,
      ((z - DI.pow2Z 64 : ℤ) : ℝ) / (2 : ℝ) ^ 64 = (z : ℝ) / (2 : ℝ) ^ 64 - 1 := fun z ↦ by
    rw [Int.cast_sub, DI.pow2Z_eq, Int.cast_pow, Int.cast_ofNat, sub_div, div_self hp64.ne']
  obtain ⟨hu_ex, hv_ex⟩ := B.orbit_norm_and_tangent_eq
  obtain ⟨uMax, huMax1, huMax2⟩ := hv_ex vMax
  obtain ⟨uMin, huMin1, huMin2⟩ := hv_ex vMin
  rw [hvMax] at huMax1 huMax2
  rw [hvMin] at huMin1 huMin2
  have hRhi_nn : 0 ≤ Rhi := le_trans hR_pos.le hR_le
  have htMinHi_pos : 0 < tMinHi := lt_of_lt_of_le htMin_pos htMin_le
  have htMaxHi_nn : 0 ≤ tMaxHi := le_trans htMax_pos.le htMax_le
  have hR_lb : (Rlo : ℝ) / 10 ^ 16 ≤ C.canCircumradius := by
    have h1 : (Rlo : ℝ) / 10 ^ 16 ≤ C.canVertexNormRatio uMax :=
      hsq_lo (C.canVertexNormRatio_pos uMax).le hR_pos hR_lo (huMax1.symm ▸ hmax_ge)
    exact h1.trans (C.canVertexNormRatio_le_canCircumradius uMax)
  have hR_ub : C.canCircumradius ≤ (Rhi : ℝ) / 10 ^ 16 := by
    unfold CanonicalMidsphere3.canCircumradius
    rw [Finset.sup'_le_iff]
    intro u _
    obtain ⟨o, ho1, _⟩ := hu_ex u
    exact hsq_hi (C.canVertexNormRatio_pos u).le hRhi_nn hR_hi (ho1 ▸ (horb_bnd o).2)
  have htMin_lb : (tMinLo : ℝ) / 10 ^ 16 ≤ C.canTangentMin := by
    unfold CanonicalMidsphere3.canTangentMin
    rw [Finset.le_inf'_iff]
    intro u _
    obtain ⟨o, _, ho2⟩ := hu_ex u
    have hle : ((rMinSqLo - DI.pow2Z 64 : ℤ) : ℝ) / (2 : ℝ) ^ 64 ≤ C.canTangentLen u ^ 2 := by
      rw [hsub1_eq, ho2]; linarith [(horb_bnd o).1]
    exact hsq_lo (C.canTangentLen_pos u).le htMin_pos htMin_lo hle
  have htMin_ub : C.canTangentMin ≤ (tMinHi : ℝ) / 10 ^ 16 := by
    have hle : C.canTangentLen uMin ^ 2 ≤ ((rMinSqHi - DI.pow2Z 64 : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
      rw [hsub1_eq, huMin2]; linarith [hmin_le]
    have h1 := hsq_hi (C.canTangentLen_pos uMin).le htMinHi_pos.le htMin_hi hle
    exact (Finset.inf'_le C.canTangentLen (Finset.mem_univ uMin)).trans h1
  have htMax_lb : (tMaxLo : ℝ) / 10 ^ 16 ≤ C.canTangentMax := by
    have hle : ((rMaxSqLo - DI.pow2Z 64 : ℤ) : ℝ) / (2 : ℝ) ^ 64 ≤ C.canTangentLen uMax ^ 2 := by
      rw [hsub1_eq, huMax2]; linarith [hmax_ge]
    have h1 := hsq_lo (C.canTangentLen_pos uMax).le htMax_pos htMax_lo hle
    exact h1.trans (Finset.le_sup' C.canTangentLen (Finset.mem_univ uMax))
  have htMax_ub : C.canTangentMax ≤ (tMaxHi : ℝ) / 10 ^ 16 := by
    unfold CanonicalMidsphere3.canTangentMax
    rw [Finset.sup'_le_iff]
    intro u _
    obtain ⟨o, _, ho2⟩ := hu_ex u
    have hle : C.canTangentLen u ^ 2 ≤ ((rMaxSqHi - DI.pow2Z 64 : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
      rw [hsub1_eq, ho2]; linarith [(horb_bnd o).2]
    exact hsq_hi (C.canTangentLen_pos u).le htMaxHi_nn htMax_hi hle
  have htau_lb : (tauLo : ℝ) / 10 ^ 16 ≤ C.canPackingDistortion := by
    unfold CanonicalMidsphere3.canPackingDistortion
    rw [div_le_div_iff₀ hS16 C.canTangentMin_pos]
    have htMinHiR : (0 : ℝ) < (tMinHi : ℝ) / 10 ^ 16 :=
      div_pos (Int.cast_pos.mpr htMinHi_pos) hS16
    have htau_loR : (tauLo : ℝ) * (tMinHi : ℝ) ≤ (tMaxLo : ℝ) * (10 : ℝ) ^ 16 := by
      exact_mod_cast htau_lo
    have h1 : (tauLo : ℝ) / 10 ^ 16 ≤ ((tMaxLo : ℝ) / 10 ^ 16) / ((tMinHi : ℝ) / 10 ^ 16) := by
      rw [div_le_div_iff₀ hS16 htMinHiR]
      have : (tauLo : ℝ) * ((tMinHi : ℝ) / 10 ^ 16) = (tauLo : ℝ) * (tMinHi : ℝ) / 10 ^ 16 := by
        ring
      rw [this, div_le_iff₀ hS16]
      have : (tMaxLo : ℝ) / 10 ^ 16 * 10 ^ 16 * 10 ^ 16 = (tMaxLo : ℝ) * 10 ^ 16 := by
        field_simp [hS16.ne']
      linarith
    have h2 : ((tMaxLo : ℝ) / 10 ^ 16) / ((tMinHi : ℝ) / 10 ^ 16) ≤
        C.canTangentMax / C.canTangentMin := by
      rw [div_le_div_iff₀ htMinHiR C.canTangentMin_pos]
      have htMaxLoR : (0 : ℝ) ≤ (tMaxLo : ℝ) / 10 ^ 16 :=
        div_nonneg (Int.cast_pos.mpr htMax_pos).le hS16.le
      exact mul_le_mul htMax_lb htMin_ub C.canTangentMin_pos.le (htMaxLoR.trans htMax_lb)
    exact (div_le_div_iff₀ hS16 C.canTangentMin_pos).mp (h1.trans h2)
  have htau_ub : C.canPackingDistortion ≤ (tauHi : ℝ) / 10 ^ 16 := by
    unfold CanonicalMidsphere3.canPackingDistortion
    have htMinLoR : (0 : ℝ) < (tMinLo : ℝ) / 10 ^ 16 :=
      div_pos (Int.cast_pos.mpr htMin_pos) hS16
    have htau_hiR : (tMaxHi : ℝ) * (10 : ℝ) ^ 16 ≤ (tauHi : ℝ) * (tMinLo : ℝ) := by
      exact_mod_cast htau_hi
    have h1 : C.canTangentMax / C.canTangentMin ≤
        ((tMaxHi : ℝ) / 10 ^ 16) / ((tMinLo : ℝ) / 10 ^ 16) := by
      rw [div_le_div_iff₀ C.canTangentMin_pos htMinLoR]
      exact mul_le_mul htMax_ub htMin_lb htMinLoR.le
        (div_nonneg (by exact_mod_cast htMaxHi_nn) hS16.le)
    have h2 : ((tMaxHi : ℝ) / 10 ^ 16) / ((tMinLo : ℝ) / 10 ^ 16) ≤ (tauHi : ℝ) / 10 ^ 16 := by
      rw [div_le_div_iff₀ htMinLoR hS16]
      have hmul : (tauHi : ℝ) * ((tMinLo : ℝ) / 10 ^ 16) = (tauHi : ℝ) * (tMinLo : ℝ) / 10 ^ 16 :=
        by ring
      rw [hmul, le_div_iff₀ hS16]
      have : (tMaxHi : ℝ) / 10 ^ 16 * 10 ^ 16 * 10 ^ 16 = (tMaxHi : ℝ) * 10 ^ 16 := by
        field_simp [hS16.ne']
      linarith
    exact h1.trans h2
  exact ⟨hR_lb, hR_ub, htMin_lb, htMin_ub, htMax_lb, htMax_ub, htau_lb, htau_ub⟩

/-- Check 64-bit Table 2 facet corner cosine bounds across all `nFO × 3` representative corners:
every corner has `d_uw > 0`, `nu2 > 0`, `nw2 > 0`, and
`cMinLo^2 * (nu2.hi * nw2.hi) ≤ 10^32 * d_uw.lo^2`,
and `(bestFo, bestR)` satisfies `10^32 * d_uw.hi^2 ≤ cMinHi^2 * (nu2.lo * nw2.lo)`. -/
def checkTable2CosMin {d nV nF nVO nFO : ℕ} (pRes : ℕ) (xHatInt : Fin d → ℤ)
    (orbSpec : Fin nVO → VecSpec d) (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120)
    (tri : Fin nF → Fin 3 → Fin nV) (faceRep : Fin nFO → Fin nF)
    (bestFo : Fin nFO) (bestR : Fin 3) (cMinLo cMinHi : ℤ) : Bool :=
  let scale : ℤ := DI.pow2Z 64
  let xT : Fin d → DI := boxDI pRes 64 xHatInt
  let s32 : ℤ := 100000000000000000000000000000000
  let vTab (v : Fin nV) : Vec3DI :=
    mat3Q5MulVecDI scale s5Tab (ihMat (vGrp v))
      (Vec3DI.ofFn (evalVecDI scale s5Tab (orbSpec (vOrb v)) xT))
  let cornerData (fo : Fin nFO) (r : Fin 3) : DI × DI × DI :=
    let t0 := faceRep fo
    let vr := vTab (tri t0 r)
    let u := (vTab (tri t0 (nextFin3 r))).sub vr
    let w := (vTab (tri t0 (prevFin3 r))).sub vr
    (Vec3DI.dot scale u w, Vec3DI.dot scale u u, Vec3DI.dot scale w w)
  ((List.finRange nFO).all fun fo ↦
    (List.finRange 3).all fun r ↦
      let (duw, nu2, nw2) := cornerData fo r
      (0 < duw.lo) && (0 < nu2.lo) && (0 < nw2.lo) &&
      (cMinLo * cMinLo * (nu2.hi * nw2.hi) ≤ s32 * (duw.lo * duw.lo))) &&
  (let (duw, nu2, nw2) := cornerData bestFo bestR
   (0 < duw.lo) && (0 < nu2.lo) && (0 < nw2.lo) &&
   (s32 * (duw.hi * duw.hi) ≤ cMinHi * cMinHi * (nu2.lo * nw2.lo)))

-- tier: T1
/-- Soundness of `checkTable2CosMin`: proves every facet interior angle of `B.toPolytope` satisfies
`cMinLo / 10^16 ≤ cos θ`, and some facet corner realizes `cos θ ≤ cMinHi / 10^16`. -/
theorem table2_cosMin_of_check {d nV nF nVO nFO pRes : ℕ} {rDen : ℤ}
    (B : IhPolyBundle d nV nF nVO nFO) (hr : (2 : ℤ) ^ 64 ≤ rDen)
    (xHatInt : Fin d → ℤ)
    (hx : B.xStar ∈ Metric.closedBall (fun q ↦ (xHatInt q : ℝ) / (2 : ℝ) ^ pRes) (1 / (rDen : ℝ)))
    (bestFo : Fin nFO) (bestR : Fin 3) {cMinLo cMinHi : ℤ}
    (hc_pos : 0 < cMinLo) (hc_le : cMinLo ≤ cMinHi)
    (hchk : checkTable2CosMin pRes xHatInt B.orbSpec B.vOrb B.vGrp B.tri B.faceRep
      bestFo bestR cMinLo cMinHi = true) :
    let P := B.toPolytope
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      (cMinLo : ℝ) / 10 ^ 16 ≤
        Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1))) ∧
    (∃ (F : P.Facet) (u v w : P.Vertex),
      u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
      u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
      (cMinLo : ℝ) / 10 ^ 16 ≤
        Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ≤
        (cMinHi : ℝ) / 10 ^ 16) := by
  dsimp only
  set P := B.toPolytope
  have hxT := mem_boxDI_of_closedBall hr xHatInt hx
  have hp64 : (0 : ℝ) < (2 : ℝ) ^ 64 := krawczyk_pow_two_pos 64
  have hS16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
  have hS32 : ((10 : ℝ) ^ 16) ^ 2 = (10 : ℝ) ^ 32 := by norm_num
  have hS32Z : ((100000000000000000000000000000000 : ℤ) : ℝ) = (10 : ℝ) ^ 32 := by norm_num
  let vTab : Fin nV → Vec3DI := fun v ↦
    mat3Q5MulVecDI (DI.pow2Z 64) s5Tab (ihMat (B.vGrp v))
      (Vec3DI.ofFn (evalVecDI (DI.pow2Z 64) s5Tab (B.orbSpec (B.vOrb v)) (boxDI pRes 64 xHatInt)))
  have hvTab_mem : ∀ v : Fin nV, Vec3DI.Mem 64 (B.pos v) (vTab v) := fun v ↦ by
    have hbase := Vec3DI.mem_evalVecSpec (DI.pow2Z_eq 64) s5Tab_mem (B.orbSpec (B.vOrb v)) hxT
    have hmul := Vec3DI.mem_mat3Q5Mul (DI.pow2Z_eq 64) s5Tab_mem (ihMat (B.vGrp v)) hbase
    rw [← ihAct_eq_mat3Q5Real] at hmul
    exact hmul
  simp only [checkTable2CosMin, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hall, ⟨⟨⟨hbd, hbu⟩, hbw⟩, hbc⟩⟩ := hchk
  have hrep_lb : ∀ (fo : Fin nFO) (r : Fin 3),
      (cMinLo : ℝ) / 10 ^ 16 ≤
        Real.cos (InnerProductGeometry.angle
          (B.pos (B.tri (B.faceRep fo) (nextFin3 r)) - B.pos (B.tri (B.faceRep fo) r))
          (B.pos (B.tri (B.faceRep fo) (prevFin3 r)) - B.pos (B.tri (B.faceRep fo) r))) := by
    intro fo r
    have hfo := List.all_eq_true.mp hall fo (List.mem_finRange fo)
    have hr' := List.all_eq_true.mp hfo r (List.mem_finRange r)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
    obtain ⟨⟨⟨hd_pos, hu_pos⟩, hw_pos⟩, hineq⟩ := hr'
    set u := B.pos (B.tri (B.faceRep fo) (nextFin3 r)) - B.pos (B.tri (B.faceRep fo) r)
    set w := B.pos (B.tri (B.faceRep fo) (prevFin3 r)) - B.pos (B.tri (B.faceRep fo) r)
    have huI := Vec3DI.mem_sub (hvTab_mem (B.tri (B.faceRep fo) (nextFin3 r)))
      (hvTab_mem (B.tri (B.faceRep fo) r))
    have hwI := Vec3DI.mem_sub (hvTab_mem (B.tri (B.faceRep fo) (prevFin3 r)))
      (hvTab_mem (B.tri (B.faceRep fo) r))
    have hduw := Vec3DI.mem_dot (DI.pow2Z_eq 64) huI hwI
    have hnu2 := Vec3DI.mem_dot (DI.pow2Z_eq 64) huI huI
    have hnw2 := Vec3DI.mem_dot (DI.pow2Z_eq 64) hwI hwI
    rw [real_inner_self_eq_norm_sq] at hnu2 hnw2
    have hduw_pos : 0 < ⟪u, w⟫ := pos_of_DI_lo_pos hduw hd_pos
    have hnu_pos : 0 < ‖u‖ := by
      have := pos_of_DI_lo_pos hnu2 hu_pos; nlinarith [norm_nonneg u]
    have hnw_pos : 0 < ‖w‖ := by
      have := pos_of_DI_lo_pos hnw2 hw_pos; nlinarith [norm_nonneg w]
    have hcos_eq : Real.cos (InnerProductGeometry.angle u w) = ⟪u, w⟫ / (‖u‖ * ‖w‖) := by
      rw [eq_div_iff (mul_pos hnu_pos hnw_pos).ne',
        InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rw [hcos_eq]
    have hcos_pos : 0 ≤ ⟪u, w⟫ / (‖u‖ * ‖w‖) := div_nonneg hduw_pos.le (mul_pos hnu_pos hnw_pos).le
    have hcLo_pos : (0 : ℝ) < (cMinLo : ℝ) := Int.cast_pos.mpr hc_pos
    refine (sq_le_sq₀ (div_nonneg hcLo_pos.le hS16.le) hcos_pos).mp ?_
    rw [div_pow, div_pow, mul_pow, hS32,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 32)
        (mul_pos (sq_pos_of_pos hnu_pos) (sq_pos_of_pos hnw_pos))]
    set uV := (vTab (B.tri (B.faceRep fo) (nextFin3 r))).sub (vTab (B.tri (B.faceRep fo) r))
    set wV := (vTab (B.tri (B.faceRep fo) (prevFin3 r))).sub (vTab (B.tri (B.faceRep fo) r))
    set duwI := Vec3DI.dot (DI.pow2Z 64) uV wV
    set nu2I := Vec3DI.dot (DI.pow2Z 64) uV uV
    set nw2I := Vec3DI.dot (DI.pow2Z 64) wV wV
    have hineqR : ((cMinLo : ℝ) * (cMinLo : ℝ)) * ((nu2I.hi : ℝ) * (nw2I.hi : ℝ)) ≤
        (10 : ℝ) ^ 32 * ((duwI.lo : ℝ) * (duwI.lo : ℝ)) := by
      have hcast : ((cMinLo * cMinLo * (nu2I.hi * nw2I.hi) : ℤ) : ℝ) ≤
          ((100000000000000000000000000000000 * (duwI.lo * duwI.lo) : ℤ) : ℝ) := by
        exact_mod_cast hineq
      simpa only [Int.cast_mul, hS32Z] using hcast
    have hd_loR : (0 : ℝ) ≤ (duwI.lo : ℝ) := by exact_mod_cast hd_pos.le
    have h1 : (‖u‖ ^ 2 * (2 : ℝ) ^ 64) * (‖w‖ ^ 2 * (2 : ℝ) ^ 64) ≤
        (nu2I.hi : ℝ) * (nw2I.hi : ℝ) :=
      mul_le_mul hnu2.2 hnw2.2 (mul_nonneg (sq_nonneg _) hp64.le)
        ((mul_nonneg (sq_nonneg _) hp64.le).trans hnu2.2)
    have h2 : (duwI.lo : ℝ) * (duwI.lo : ℝ) ≤
        (⟪u, w⟫ * (2 : ℝ) ^ 64) * (⟪u, w⟫ * (2 : ℝ) ^ 64) :=
      mul_le_mul hduw.1 hduw.1 hd_loR (hd_loR.trans hduw.1)
    have hmul_p64 : (cMinLo : ℝ) ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) * ((2 : ℝ) ^ 64) ^ 2 ≤
        ⟪u, w⟫ ^ 2 * (10 : ℝ) ^ 32 * ((2 : ℝ) ^ 64) ^ 2 := by
      have ha : (cMinLo : ℝ) ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) * ((2 : ℝ) ^ 64) ^ 2 =
          ((cMinLo : ℝ) * (cMinLo : ℝ)) *
            ((‖u‖ ^ 2 * (2 : ℝ) ^ 64) * (‖w‖ ^ 2 * (2 : ℝ) ^ 64)) := by ring
      have hb : ⟪u, w⟫ ^ 2 * (10 : ℝ) ^ 32 * ((2 : ℝ) ^ 64) ^ 2 =
          (10 : ℝ) ^ 32 * ((⟪u, w⟫ * (2 : ℝ) ^ 64) * (⟪u, w⟫ * (2 : ℝ) ^ 64)) := by ring
      rw [ha, hb]
      have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (cMinLo : ℝ))
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 32)
      nlinarith
    exact le_of_mul_le_mul_right hmul_p64 (sq_pos_of_pos hp64)
  have hbest_ub :
      Real.cos (InnerProductGeometry.angle
        (B.pos (B.tri (B.faceRep bestFo) (nextFin3 bestR)) -
          B.pos (B.tri (B.faceRep bestFo) bestR))
        (B.pos (B.tri (B.faceRep bestFo) (prevFin3 bestR)) -
          B.pos (B.tri (B.faceRep bestFo) bestR))) ≤
        (cMinHi : ℝ) / 10 ^ 16 := by
    set u := B.pos (B.tri (B.faceRep bestFo) (nextFin3 bestR)) -
      B.pos (B.tri (B.faceRep bestFo) bestR)
    set w := B.pos (B.tri (B.faceRep bestFo) (prevFin3 bestR)) -
      B.pos (B.tri (B.faceRep bestFo) bestR)
    have huI := Vec3DI.mem_sub (hvTab_mem (B.tri (B.faceRep bestFo) (nextFin3 bestR)))
      (hvTab_mem (B.tri (B.faceRep bestFo) bestR))
    have hwI := Vec3DI.mem_sub (hvTab_mem (B.tri (B.faceRep bestFo) (prevFin3 bestR)))
      (hvTab_mem (B.tri (B.faceRep bestFo) bestR))
    have hduw := Vec3DI.mem_dot (DI.pow2Z_eq 64) huI hwI
    have hnu2 := Vec3DI.mem_dot (DI.pow2Z_eq 64) huI huI
    have hnw2 := Vec3DI.mem_dot (DI.pow2Z_eq 64) hwI hwI
    rw [real_inner_self_eq_norm_sq] at hnu2 hnw2
    have hduw_pos : 0 < ⟪u, w⟫ := pos_of_DI_lo_pos hduw hbd
    have hnu_pos : 0 < ‖u‖ := by
      have := pos_of_DI_lo_pos hnu2 hbu; nlinarith [norm_nonneg u]
    have hnw_pos : 0 < ‖w‖ := by
      have := pos_of_DI_lo_pos hnw2 hbw; nlinarith [norm_nonneg w]
    have hcos_eq : Real.cos (InnerProductGeometry.angle u w) = ⟪u, w⟫ / (‖u‖ * ‖w‖) := by
      rw [eq_div_iff (mul_pos hnu_pos hnw_pos).ne',
        InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rw [hcos_eq]
    have hcos_pos : 0 ≤ ⟪u, w⟫ / (‖u‖ * ‖w‖) := div_nonneg hduw_pos.le (mul_pos hnu_pos hnw_pos).le
    have hcHi_pos : (0 : ℝ) < (cMinHi : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le hc_pos hc_le)
    refine (sq_le_sq₀ hcos_pos (div_nonneg hcHi_pos.le hS16.le)).mp ?_
    rw [div_pow, div_pow, mul_pow, hS32,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hnu_pos) (sq_pos_of_pos hnw_pos))
        (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 32)]
    set uV := (vTab (B.tri (B.faceRep bestFo) (nextFin3 bestR))).sub
      (vTab (B.tri (B.faceRep bestFo) bestR))
    set wV := (vTab (B.tri (B.faceRep bestFo) (prevFin3 bestR))).sub
      (vTab (B.tri (B.faceRep bestFo) bestR))
    set duwI := Vec3DI.dot (DI.pow2Z 64) uV wV
    set nu2I := Vec3DI.dot (DI.pow2Z 64) uV uV
    set nw2I := Vec3DI.dot (DI.pow2Z 64) wV wV
    have hineqR : (10 : ℝ) ^ 32 * ((duwI.hi : ℝ) * (duwI.hi : ℝ)) ≤
        ((cMinHi : ℝ) * (cMinHi : ℝ)) * ((nu2I.lo : ℝ) * (nw2I.lo : ℝ)) := by
      have hcast : ((100000000000000000000000000000000 * (duwI.hi * duwI.hi) : ℤ) : ℝ) ≤
          ((cMinHi * cMinHi * (nu2I.lo * nw2I.lo) : ℤ) : ℝ) := by
        exact_mod_cast hbc
      simpa only [Int.cast_mul, hS32Z] using hcast
    have hu_loR : (0 : ℝ) ≤ (nu2I.lo : ℝ) := by exact_mod_cast hbu.le
    have hw_loR : (0 : ℝ) ≤ (nw2I.lo : ℝ) := by exact_mod_cast hbw.le
    have h1 : (⟪u, w⟫ * (2 : ℝ) ^ 64) * (⟪u, w⟫ * (2 : ℝ) ^ 64) ≤
        (duwI.hi : ℝ) * (duwI.hi : ℝ) :=
      mul_le_mul hduw.2 hduw.2 (mul_nonneg hduw_pos.le hp64.le)
        ((mul_nonneg hduw_pos.le hp64.le).trans hduw.2)
    have h2 : (nu2I.lo : ℝ) * (nw2I.lo : ℝ) ≤
        (‖u‖ ^ 2 * (2 : ℝ) ^ 64) * (‖w‖ ^ 2 * (2 : ℝ) ^ 64) :=
      mul_le_mul hnu2.1 hnw2.1 hw_loR (hu_loR.trans hnu2.1)
    have hmul_p64 : ⟪u, w⟫ ^ 2 * (10 : ℝ) ^ 32 * ((2 : ℝ) ^ 64) ^ 2 ≤
        (cMinHi : ℝ) ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) * ((2 : ℝ) ^ 64) ^ 2 := by
      have ha : ⟪u, w⟫ ^ 2 * (10 : ℝ) ^ 32 * ((2 : ℝ) ^ 64) ^ 2 =
          (10 : ℝ) ^ 32 * ((⟪u, w⟫ * (2 : ℝ) ^ 64) * (⟪u, w⟫ * (2 : ℝ) ^ 64)) := by ring
      have hb : (cMinHi : ℝ) ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) * ((2 : ℝ) ^ 64) ^ 2 =
          ((cMinHi : ℝ) * (cMinHi : ℝ)) *
            ((‖u‖ ^ 2 * (2 : ℝ) ^ 64) * (‖w‖ ^ 2 * (2 : ℝ) ^ 64)) := by ring
      rw [ha, hb]
      have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 32)
      have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg (cMinHi : ℝ))
      nlinarith
    exact le_of_mul_le_mul_right hmul_p64 (sq_pos_of_pos hp64)
  obtain ⟨hred_all, hred_ex⟩ := B.facet_angle_orbit_reduction
  refine ⟨fun F {u v w} hu hv hw huw hvw huv ↦ ?_, ?_⟩
  · obtain ⟨fo, r, hang⟩ := hred_all F hu hv hw huw hvw huv
    rw [hang]; exact hrep_lb fo r
  · obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hang⟩ := hred_ex bestFo bestR
    exact ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hang.symm ▸ hrep_lb bestFo bestR,
      hang.symm ▸ hbest_ub⟩

/-- Even power `x^(2k)` in `DI` arithmetic. -/
def diPowEven (scale : ℤ) (x2 : DI) : ℕ → DI
  | 0 => DI.constS scale 1
  | k + 1 => DI.mulS scale (diPowEven scale x2 k) x2

-- tier: T1
theorem mem_diPowEven {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {x : ℝ} {x2 : DI} (hx2 : DI.Mem p (x ^ 2) x2) (k : ℕ) :
    DI.Mem p (x ^ (2 * k)) (diPowEven scale x2 k) := by
  induction k with
  | zero => simpa [diPowEven] using DI.mem_constS hscale 1
  | succ k ih => simpa [diPowEven, Nat.mul_add, pow_add] using DI.mem_mulS hscale ih hx2

/-- Interval evaluator for `cosTaylor m x` in `DI` arithmetic. -/
def cosTaylorDI (scale : ℤ) (x : DI) : ℕ → DI
  | 0 => DI.constS scale 1
  | m + 1 =>
    let term := DI.divPos (Nat.factorial (2 * (m + 1)) : ℤ)
      (diPowEven scale (DI.mulS scale x x) (m + 1))
    if (m + 1) % 2 = 1 then DI.sub (cosTaylorDI scale x m) term
    else DI.add (cosTaylorDI scale x m) term

-- tier: T1
theorem mem_cosTaylorDI {p : ℕ} {scale : ℤ} (hscale : scale = (2 : ℤ) ^ p)
    {x : ℝ} {xI : DI} (hx : DI.Mem p x xI) (m : ℕ) :
    DI.Mem p (cosTaylor m x) (cosTaylorDI scale xI m) := by
  induction m with
  | zero => simpa [cosTaylor, cosTaylorDI] using DI.mem_constS hscale 1
  | succ m ih =>
    have hsum : cosTaylor (m + 1) x = cosTaylor m x +
        (-1 : ℝ) ^ (m + 1) * x ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
      unfold cosTaylor; rw [Finset.sum_range_succ]
    rw [hsum]
    have hx2 : DI.Mem p (x ^ 2) (DI.mulS scale xI xI) := by
      simpa [sq] using DI.mem_mulS hscale hx hx
    have hpow := mem_diPowEven hscale hx2 (m + 1)
    have hfac_pos : (0 : ℤ) < (Nat.factorial (2 * (m + 1)) : ℤ) :=
      Int.natCast_pos.mpr (Nat.factorial_pos _)
    have hdiv := DI.mem_divPos hfac_pos hpow
    simp only [Int.cast_natCast] at hdiv
    dsimp only [cosTaylorDI]
    split_ifs with hodd
    · have hm1 : (-1 : ℝ) ^ (m + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      rw [hm1, neg_one_mul, neg_div, ← sub_eq_add_neg]
      exact DI.mem_sub ih hdiv
    · have hm1 : (-1 : ℝ) ^ (m + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      rw [hm1, one_mul]
      exact DI.mem_add ih hdiv

/-- 64-bit Taylor check converting `cos θ ∈ [cMinLo, cMinHi] / 10^16` into radian bounds
`θ ∈ [thLo, thHi] / 10^16` (and hence degree bounds via `Real.pi_gt_d20` / `Real.pi_lt_d20`). -/
def checkAngleBoundsFromCos (cMinLo cMinHi thLo thHi : ℤ) : Bool :=
  let scale : ℤ := DI.pow2Z 64
  let s16 : ℤ := 10000000000000000
  let cLoI := DI.divPos s16 (DI.constS scale cMinLo)
  let cHiI := DI.divPos s16 (DI.constS scale cMinHi)
  let thLoI := DI.divPos s16 (DI.constS scale thLo)
  let thHiI := DI.divPos s16 (DI.constS scale thHi)
  (0 < thLo) && (thLo ≤ thHi) && (thHi < 15707963267948966) &&
  (cHiI.hi < (cosTaylorDI scale thLoI 9).lo) &&
  ((cosTaylorDI scale thHiI 10).hi < cLoI.lo)

-- tier: T1
/-- Soundness of `checkAngleBoundsFromCos`: turns `[cMinLo, cMinHi] / 10^16` cosine bounds on
`θ ∈ [0, π]` into tight radian bounds `[thLo, thHi] / 10^16` and degree bounds
`[degLo, degHi] / 10^16`. -/
theorem angle_bounds_from_cos_of_check {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {cMinLo cMinHi thLo thHi degLo degHi : ℤ}
    (hchk : checkAngleBoundsFromCos cMinLo cMinHi thLo thHi = true)
    (hdeg_lo : degLo * 314159265358979323847 ≤ thLo * 180 * 100000000000000000000)
    (hdeg_hi : thHi * 180 * 100000000000000000000 ≤ degHi * 314159265358979323846) :
    (((cMinLo : ℝ) / 10 ^ 16 ≤ Real.cos θ) →
      θ ≤ (thHi : ℝ) / 10 ^ 16 ∧ θ * (180 / Real.pi) ≤ (degHi : ℝ) / 10 ^ 16) ∧
    ((Real.cos θ ≤ (cMinHi : ℝ) / 10 ^ 16) →
      (thLo : ℝ) / 10 ^ 16 ≤ θ ∧ (degLo : ℝ) / 10 ^ 16 ≤ θ * (180 / Real.pi)) := by
  simp only [checkAngleBoundsFromCos, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hthLo_pos, hth_le⟩, hthHi_lt⟩, hlo_lt⟩, hhi_lt⟩ := hchk
  have hp64 : (0 : ℝ) < (2 : ℝ) ^ 64 := krawczyk_pow_two_pos 64
  have hS16 : (0 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
  have hmem_rat : ∀ a : ℤ,
      DI.Mem 64 ((a : ℝ) / 10 ^ 16)
        (DI.divPos 10000000000000000 (DI.constS (DI.pow2Z 64) a)) := fun a ↦ by
    have h16 : ((10000000000000000 : ℤ) : ℝ) = (10 : ℝ) ^ 16 := by norm_num
    rw [← h16]
    exact DI.mem_divPos (by decide : (0 : ℤ) < 10000000000000000)
      (DI.mem_constS (DI.pow2Z_eq 64) a)
  have hthLo_nn : 0 ≤ (thLo : ℝ) / 10 ^ 16 :=
    div_nonneg (Int.cast_pos.mpr hthLo_pos).le hS16.le
  have hthHi_nn : 0 ≤ (thHi : ℝ) / 10 ^ 16 :=
    div_nonneg (Int.cast_pos.mpr (lt_of_lt_of_le hthLo_pos hth_le)).le hS16.le
  have hthHi_le_pi : (thHi : ℝ) / 10 ^ 16 ≤ Real.pi := by
    have h1 : (thHi : ℝ) < 15707963267948966 := by exact_mod_cast hthHi_lt
    linarith [Real.pi_gt_d20]
  have hthLo_le_pi : (thLo : ℝ) / 10 ^ 16 ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hth_le) hS16.le).trans hthHi_le_pi
  have hcos_lo_gt : (cMinHi : ℝ) / 10 ^ 16 < Real.cos ((thLo : ℝ) / 10 ^ 16) := by
    have ht9 := mem_cosTaylorDI (DI.pow2Z_eq 64) (hmem_rat thLo) 9
    have hcHi := hmem_rat cMinHi
    have hltR : ((DI.divPos 10000000000000000 (DI.constS (DI.pow2Z 64) cMinHi)).hi : ℝ) <
        ((cosTaylorDI (DI.pow2Z 64)
          (DI.divPos 10000000000000000 (DI.constS (DI.pow2Z 64) thLo)) 9).lo : ℝ) := by
      exact_mod_cast hlo_lt
    have h1 : (cMinHi : ℝ) / 10 ^ 16 < cosTaylor 9 ((thLo : ℝ) / 10 ^ 16) := by
      nlinarith [hcHi.2, ht9.1]
    exact h1.trans_le (cos_sin_taylor_bounds 4 hthLo_nn).1.1
  have hcos_hi_lt : Real.cos ((thHi : ℝ) / 10 ^ 16) < (cMinLo : ℝ) / 10 ^ 16 := by
    have ht10 := mem_cosTaylorDI (DI.pow2Z_eq 64) (hmem_rat thHi) 10
    have hcLo := hmem_rat cMinLo
    have hltR : ((cosTaylorDI (DI.pow2Z 64)
          (DI.divPos 10000000000000000 (DI.constS (DI.pow2Z 64) thHi)) 10).hi : ℝ) <
        ((DI.divPos 10000000000000000 (DI.constS (DI.pow2Z 64) cMinLo)).lo : ℝ) := by
      exact_mod_cast hhi_lt
    have h1 : cosTaylor 10 ((thHi : ℝ) / 10 ^ 16) < (cMinLo : ℝ) / 10 ^ 16 := by
      nlinarith [ht10.2, hcLo.1]
    exact (cos_sin_taylor_bounds 5 hthHi_nn).1.2.trans_lt h1
  have hpi_gt : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_lt : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  constructor
  · intro hge
    have hθ_le : θ ≤ (thHi : ℝ) / 10 ^ 16 := by
      by_contra hgt; push Not at hgt
      have hanti := Real.strictAntiOn_cos ⟨hthHi_nn, hthHi_le_pi⟩ ⟨hθ0, hθpi⟩ hgt
      linarith
    refine ⟨hθ_le, ?_⟩
    have hmul : θ * (180 / Real.pi) ≤ ((thHi : ℝ) / 10 ^ 16) * (180 / Real.pi) :=
      mul_le_mul_of_nonneg_right hθ_le (div_nonneg (by norm_num) Real.pi_pos.le)
    refine hmul.trans ?_
    rw [show ((thHi : ℝ) / 10 ^ 16) * (180 / Real.pi) = ((thHi : ℝ) * 180 / Real.pi) / 10 ^ 16 by
      ring]
    refine div_le_div_of_nonneg_right ?_ hS16.le
    rw [div_le_iff₀ Real.pi_pos]
    have hcast : (thHi : ℝ) * 180 * 10 ^ 20 ≤ (degHi : ℝ) * 314159265358979323846 := by
      have h : ((thHi * 180 * 100000000000000000000 : ℤ) : ℝ) ≤
          ((degHi * 314159265358979323846 : ℤ) : ℝ) := by exact_mod_cast hdeg_hi
      push_cast at h; linarith
    have hdegHi_nn : (0 : ℝ) ≤ (degHi : ℝ) := by
      have hthHiR : (0 : ℝ) < (thHi : ℝ) :=
        Int.cast_pos.mpr (lt_of_lt_of_le hthLo_pos hth_le)
      nlinarith
    nlinarith
  · intro hle
    have hθ_ge : (thLo : ℝ) / 10 ^ 16 ≤ θ := by
      by_contra hlt; push Not at hlt
      have hanti := Real.strictAntiOn_cos ⟨hθ0, hθpi⟩ ⟨hthLo_nn, hthLo_le_pi⟩ hlt
      linarith
    refine ⟨hθ_ge, ?_⟩
    have hmul : ((thLo : ℝ) / 10 ^ 16) * (180 / Real.pi) ≤ θ * (180 / Real.pi) :=
      mul_le_mul_of_nonneg_right hθ_ge (div_nonneg (by norm_num) Real.pi_pos.le)
    refine le_trans ?_ hmul
    rw [show ((thLo : ℝ) / 10 ^ 16) * (180 / Real.pi) = ((thLo : ℝ) * 180 / Real.pi) / 10 ^ 16 by
      ring]
    refine div_le_div_of_nonneg_right ?_ hS16.le
    rw [le_div_iff₀ Real.pi_pos]
    have hcast : (degLo : ℝ) * 314159265358979323847 ≤ (thLo : ℝ) * 180 * 10 ^ 20 := by
      have h : ((degLo * 314159265358979323847 : ℤ) : ℝ) ≤
          ((thLo * 180 * 100000000000000000000 : ℤ) : ℝ) := by exact_mod_cast hdeg_lo
      push_cast at h; linarith
    by_cases hdegLo_nn : (0 : ℝ) ≤ (degLo : ℝ)
    · nlinarith
    · push Not at hdegLo_nn
      have hthLoR : (0 : ℝ) < (thLo : ℝ) := Int.cast_pos.mpr hthLo_pos
      nlinarith [Real.pi_pos]

/-! ### 8. Fast Kernel Range-Split Combinatorial Helpers -/

/-- Pure `Bool` equality on `Fin 3 → Q5` avoiding `Fintype` decidability overhead. -/
def vec3Q5Eq (u v : Fin 3 → Q5) : Bool :=
  (u 0 == v 0) && (u 1 == v 1) && (u 2 == v 2)

-- tier: T1
theorem vec3Q5Eq_true {u v : Fin 3 → Q5} (h : vec3Q5Eq u v = true) : u = v := by
  simp only [vec3Q5Eq, Bool.and_eq_true, beq_iff_eq] at h
  funext c; fin_cases c
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- Pure `Bool` equality on `VecSpec d`. -/
def vecSpecEq {d : ℕ} : VecSpec d → VecSpec d → Bool
  | [], [] => true
  | (i, u) :: r1, (j, v) :: r2 => (i == j) && vec3Q5Eq u v && vecSpecEq r1 r2
  | _, _ => false

-- tier: T1
theorem vecSpecEq_true {d : ℕ} : ∀ {s1 s2 : VecSpec d}, vecSpecEq s1 s2 = true → s1 = s2
  | [], [], _ => rfl
  | (i, u) :: r1, (j, v) :: r2, h => by
    simp only [vecSpecEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, vec3Q5Eq_true h.1.2, vecSpecEq_true h.2]

/-- Pure `Bool` binary range checker for `f : Fin n → Bool` on `[lo, lo + len)`. -/
def checkFinBoolRange (n : ℕ) (f : Fin n → Bool) (lo len : ℕ) : Bool :=
  checkRangeBin n f lo len

-- tier: T1
theorem forall_finBool_of_range {n : ℕ} {f : Fin n → Bool}
    (lo len : ℕ) (h : checkFinBoolRange n f lo len = true) :
    ∀ i : Fin n, lo ≤ i.1 → i.1 < lo + len → f i = true :=
  forall_of_checkRangeBin len lo h

-- tier: T1
theorem forall_finBool_of_2 {n c : ℕ} {f : Fin n → Bool}
    (hcov : n ≤ 2 * c)
    (h0 : checkFinBoolRange n f 0 c = true)
    (h1 : checkFinBoolRange n f c c = true) :
    ∀ i : Fin n, f i = true := fun i ↦ by
  by_cases hi0 : i.1 < c
  · exact forall_finBool_of_range 0 c h0 i (Nat.zero_le _) (by omega)
  · exact forall_finBool_of_range c c h1 i (by omega) (by omega)

-- tier: T1
theorem forall_finBool_of_4 {n c : ℕ} {f : Fin n → Bool}
    (hcov : n ≤ 4 * c)
    (h0 : checkFinBoolRange n f 0 c = true)
    (h1 : checkFinBoolRange n f c c = true)
    (h2 : checkFinBoolRange n f (2 * c) c = true)
    (h3 : checkFinBoolRange n f (3 * c) c = true) :
    ∀ i : Fin n, f i = true := fun i ↦ by
  by_cases hi0 : i.1 < c
  · exact forall_finBool_of_range 0 c h0 i (Nat.zero_le _) (by omega)
  · by_cases hi1 : i.1 < 2 * c
    · exact forall_finBool_of_range c c h1 i (by omega) (by omega)
    · by_cases hi2 : i.1 < 3 * c
      · exact forall_finBool_of_range (2 * c) c h2 i (by omega) (by omega)
      · exact forall_finBool_of_range (3 * c) c h3 i (by omega) (by omega)

/-- Pure `Bool` checker for all four twin laws on face `t : Fin nF`. -/
def checkTwinFace {nV nF : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (twin : Fin nF × Fin 3 → Fin nF × Fin 3) (t : Fin nF) : Bool :=
  (List.finRange 3).all fun s ↦
    let ts := twin (t, s)
    (twin ts == (t, s)) && (ts.1 != t) &&
    (tri ts.1 (nextFin3 ts.2) == tri t (prevFin3 s)) &&
    (tri ts.1 (prevFin3 ts.2) == tri t (nextFin3 s))

-- tier: T1
theorem twin_props_of_check {nV nF : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (twin : Fin nF × Fin 3 → Fin nF × Fin 3)
    (h : ∀ t : Fin nF, checkTwinFace tri twin t = true) :
    Function.Involutive twin ∧
    (∀ s : Fin nF × Fin 3, (twin s).1 ≠ s.1) ∧
    (∀ s : Fin nF × Fin 3, tri (twin s).1 (nextFin3 (twin s).2) = tri s.1 (prevFin3 s.2)) ∧
    (∀ s : Fin nF × Fin 3, tri (twin s).1 (prevFin3 (twin s).2) = tri s.1 (nextFin3 s.2)) := by
  have hall : ∀ s : Fin nF × Fin 3,
      twin (twin s) = s ∧ (twin s).1 ≠ s.1 ∧
      tri (twin s).1 (nextFin3 (twin s).2) = tri s.1 (prevFin3 s.2) ∧
      tri (twin s).1 (prevFin3 (twin s).2) = tri s.1 (nextFin3 s.2) := fun ⟨t, r⟩ ↦ by
    have h1 := List.all_eq_true.mp (h t) r (List.mem_finRange r)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  exact ⟨fun s ↦ (hall s).1, fun s ↦ (hall s).2.1,
    fun s ↦ (hall s).2.2.1, fun s ↦ (hall s).2.2.2⟩

/-- Pure `Bool` checker for generator equivariance `hgen_equiv` on vertex `v : Fin nV`. -/
def checkGenEquivVert {d nV nVO : ℕ} (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120)
    (genActV : Fin 3 → Fin nV → Fin nV) (orbSpec : Fin nVO → VecSpec d) (v : Fin nV) : Bool :=
  (List.finRange 3).all fun k ↦
    let kv := genActV k v
    (vOrb kv == vOrb v) &&
    (orbSpec (vOrb v)).all fun p ↦
      mat3Q5MulVecOk (ihMat (vGrp kv)) p.2 &&
      mat3Q5MulVecOk (ihMat (ihGenMul k (vGrp v))) p.2 &&
      vec3Q5Eq (mat3Q5MulVec (ihMat (vGrp kv)) p.2)
        (mat3Q5MulVec (ihMat (ihGenMul k (vGrp v))) p.2)

-- tier: T1
theorem gen_equiv_of_check {d nV nVO : ℕ} (vOrb : Fin nV → Fin nVO)
    (vGrp : Fin nV → Fin 120) (genActV : Fin 3 → Fin nV → Fin nV)
    (orbSpec : Fin nVO → VecSpec d)
    (h : ∀ v : Fin nV, checkGenEquivVert vOrb vGrp genActV orbSpec v = true) :
    ∀ (k : Fin 3) (v : Fin nV),
      vOrb (genActV k v) = vOrb v ∧
      ∀ p ∈ orbSpec (vOrb v),
        mat3Q5MulVecOk (ihMat (vGrp (genActV k v))) p.2 = true ∧
        mat3Q5MulVecOk (ihMat (ihGenMul k (vGrp v))) p.2 = true ∧
        mat3Q5MulVec (ihMat (vGrp (genActV k v))) p.2 =
          mat3Q5MulVec (ihMat (ihGenMul k (vGrp v))) p.2 := by
  intro k v
  have hk := List.all_eq_true.mp (h v) k (List.mem_finRange k)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  refine ⟨hk.1, fun p hp ↦ ?_⟩
  have hp' := List.all_eq_true.mp hk.2 p hp
  simp only [Bool.and_eq_true] at hp'
  exact ⟨hp'.1.1, hp'.1.2, vec3Q5Eq_true hp'.2⟩

/-- Pure `Bool` checker for `hface_orb` on face `t : Fin nF`. -/
def checkFaceOrbFace {nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (genActV : Fin 3 → Fin nV → Fin nV) (faceOrb : Fin nF → Fin nFO)
    (faceGrp : Fin nF → Fin 120) (facePerm : Fin nF → Fin 6)
    (faceRep : Fin nFO → Fin nF) (t : Fin nF) : Bool :=
  let w := ihWord (faceGrp t)
  let t0 := faceRep (faceOrb t)
  let pc := (facePerm t).1
  (List.finRange 3).all fun r ↦
    tri t r == actWordV genActV w (tri t0 (permFin3 pc r))

-- tier: T1
theorem face_orb_of_check {nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (genActV : Fin 3 → Fin nV → Fin nV) (faceOrb : Fin nF → Fin nFO)
    (faceGrp : Fin nF → Fin 120) (facePerm : Fin nF → Fin 6)
    (faceRep : Fin nFO → Fin nF)
    (h : ∀ t : Fin nF, checkFaceOrbFace tri genActV faceOrb faceGrp facePerm faceRep t = true) :
    ∀ (t : Fin nF) (r : Fin 3),
      tri t r = actWordV genActV (ihWord (faceGrp t))
        (tri (faceRep (faceOrb t)) (permFin3 (facePerm t).1 r)) := fun t r ↦
  beq_iff_eq.mp (List.all_eq_true.mp (h t) r (List.mem_finRange r))

/-- Pure `Bool` checker for `hface_edge` on face orbit `fo : Fin nFO`. -/
def checkFaceEdgeOrb {d nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (genActV : Fin 3 → Fin nV → Fin nV) (faceRep : Fin nFO → Fin nF)
    (faceEdgeMap : Fin nFO → Fin 3 → Fin d × Fin 120 × Bool)
    (edgeRep : Fin d → Fin nV × Fin nV) (fo : Fin nFO) : Bool :=
  let t0 := faceRep fo
  (List.finRange 3).all fun s ↦
    let eg := faceEdgeMap fo s
    let ab := edgeRep eg.1
    let w := ihWord eg.2.1
    if eg.2.2 then
      (tri t0 (nextFin3 s) == actWordV genActV w ab.2) &&
      (tri t0 (prevFin3 s) == actWordV genActV w ab.1)
    else
      (tri t0 (nextFin3 s) == actWordV genActV w ab.1) &&
      (tri t0 (prevFin3 s) == actWordV genActV w ab.2)

-- tier: T1
theorem face_edge_of_check {d nV nF nFO : ℕ} (tri : Fin nF → Fin 3 → Fin nV)
    (genActV : Fin 3 → Fin nV → Fin nV) (faceRep : Fin nFO → Fin nF)
    (faceEdgeMap : Fin nFO → Fin 3 → Fin d × Fin 120 × Bool)
    (edgeRep : Fin d → Fin nV × Fin nV)
    (h : (List.finRange nFO).all
      (checkFaceEdgeOrb tri genActV faceRep faceEdgeMap edgeRep) = true) :
    ∀ (fo : Fin nFO) (s : Fin 3),
      let eg := faceEdgeMap fo s
      let t0 := faceRep fo
      let ab := edgeRep eg.1
      if eg.2.2 then
        tri t0 (nextFin3 s) = actWordV genActV (ihWord eg.2.1) ab.2 ∧
        tri t0 (prevFin3 s) = actWordV genActV (ihWord eg.2.1) ab.1
      else
        tri t0 (nextFin3 s) = actWordV genActV (ihWord eg.2.1) ab.1 ∧
        tri t0 (prevFin3 s) = actWordV genActV (ihWord eg.2.1) ab.2 := by
  intro fo s
  have h1 := List.all_eq_true.mp h fo (List.mem_finRange fo)
  have h2 := List.all_eq_true.mp h1 s (List.mem_finRange s)
  dsimp only
  cases hsw : (faceEdgeMap fo s).2.2 <;>
    simp only [hsw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2 ⊢ <;>
    exact h2

/-- Pure `Bool` checker for `hedge_spec` across all `d` edge representatives. -/
def checkEdgeSpecsAll {d nV nVO : ℕ} (vOrb : Fin nV → Fin nVO) (vGrp : Fin nV → Fin 120)
    (orbSpec : Fin nVO → VecSpec d) (edgeRep : Fin d → Fin nV × Fin nV)
    (edgeSpecs : Fin d → EdgeSpec d) : Bool :=
  (List.finRange d).all fun e ↦
    let ab := edgeRep e
    let m1 := ihMat (vGrp ab.1); let s1 := orbSpec (vOrb ab.1)
    let m2 := ihMat (vGrp ab.2); let s2 := orbSpec (vOrb ab.2)
    applyMatSpecOk m1 s1 && applyMatSpecOk m2 s2 &&
    vecSpecEq (edgeSpecs e).1 (applyMatSpec m1 s1) &&
    vecSpecEq (edgeSpecs e).2 (applyMatSpec m2 s2)

-- tier: T1
theorem edge_spec_of_check {d nV nVO : ℕ} (vOrb : Fin nV → Fin nVO)
    (vGrp : Fin nV → Fin 120) (orbSpec : Fin nVO → VecSpec d)
    (edgeRep : Fin d → Fin nV × Fin nV) (edgeSpecs : Fin d → EdgeSpec d)
    (h : checkEdgeSpecsAll vOrb vGrp orbSpec edgeRep edgeSpecs = true) :
    ∀ e : Fin d,
      let ab := edgeRep e
      applyMatSpecOk (ihMat (vGrp ab.1)) (orbSpec (vOrb ab.1)) = true ∧
      applyMatSpecOk (ihMat (vGrp ab.2)) (orbSpec (vOrb ab.2)) = true ∧
      (edgeSpecs e).1 = applyMatSpec (ihMat (vGrp ab.1)) (orbSpec (vOrb ab.1)) ∧
      (edgeSpecs e).2 = applyMatSpec (ihMat (vGrp ab.2)) (orbSpec (vOrb ab.2)) := fun e ↦ by
  have he := List.all_eq_true.mp h e (List.mem_finRange e)
  simp only [Bool.and_eq_true] at he
  exact ⟨he.1.1.1, he.1.1.2, vecSpecEq_true he.1.2, vecSpecEq_true he.2⟩

/-- Pure `Bool` checker for `haxis_orb` across all `6` coordinate-axis vertices. -/
def checkAxisOrbAll {d nV nVO : ℕ} (hd : 2 ≤ d) (vOrb : Fin nV → Fin nVO)
    (vGrp : Fin nV → Fin 120) (orbSpec : Fin nVO → VecSpec d)
    (axisVert : Fin 6 → Fin nV) : Bool :=
  let e2 : Fin 3 → Q5 := vec3Q5 (0, 0) (0, 0) (4, 0)
  (List.finRange 6).all fun k ↦
    let v := axisVert k
    vecSpecEq (orbSpec (vOrb v)) [(⟨1, by omega⟩, e2)] &&
    mat3Q5MulVecOk (ihMat (vGrp v)) e2 &&
    vec3Q5Eq (mat3Q5MulVec (ihMat (vGrp v)) e2) (axisQ5 k)

-- tier: T1
theorem axis_orb_of_check {d nV nVO : ℕ} (hd : 2 ≤ d) (vOrb : Fin nV → Fin nVO)
    (vGrp : Fin nV → Fin 120) (orbSpec : Fin nVO → VecSpec d)
    (axisVert : Fin 6 → Fin nV)
    (h : checkAxisOrbAll hd vOrb vGrp orbSpec axisVert = true) :
    ∀ k : Fin 6,
      orbSpec (vOrb (axisVert k)) = [(⟨1, by omega⟩, vec3Q5 (0, 0) (0, 0) (4, 0))] ∧
      mat3Q5MulVecOk (ihMat (vGrp (axisVert k))) (vec3Q5 (0, 0) (0, 0) (4, 0)) = true ∧
      mat3Q5MulVec (ihMat (vGrp (axisVert k))) (vec3Q5 (0, 0) (0, 0) (4, 0)) = axisQ5 k := by
  intro k
  have hk := List.all_eq_true.mp h k (List.mem_finRange k)
  simp only [Bool.and_eq_true] at hk
  exact ⟨vecSpecEq_true hk.1.1, hk.1.2, vec3Q5Eq_true hk.2⟩

/-! ### 9. Krawczyk Certification & Realization of $P_{\mathrm{can}}(I_2)$ ($N_V = 162$) -/

/-- Vertex orbit index `i2VOrb v : Fin 4` unpacked from `i2VOrbGrpTree`. -/
def i2VOrb (v : Fin 162) : Fin 4 :=
  ⟨(i2VOrbGrpTree.get v.1 / 120) % 4, Nat.mod_lt _ (by decide)⟩

/-- Vertex group element `i2VGrp v : Fin 120` unpacked from `i2VOrbGrpTree`. -/
def i2VGrp (v : Fin 162) : Fin 120 :=
  ⟨i2VOrbGrpTree.get v.1 % 120, Nat.mod_lt _ (by decide)⟩

/-- Generator action `i2GenActV k v : Fin 162` unpacked from `i2GenActVTree`. -/
def i2GenActV (k : Fin 3) (v : Fin 162) : Fin 162 :=
  let c := i2GenActVTree.get v.1
  let u := match k.1 with
    | 0 => c / 1048576
    | 1 => (c / 1024) % 1024
    | _ => c % 1024
  ⟨u % 162, Nat.mod_lt _ (by decide)⟩

/-- Facet vertex `i2Tri t r : Fin 162` unpacked from `i2TriTree`. -/
def i2Tri (t : Fin 320) (r : Fin 3) : Fin 162 :=
  let c := i2TriTree.get t.1
  let u := match r.1 with
    | 0 => c / 1048576
    | 1 => (c / 1024) % 1024
    | _ => c % 1024
  ⟨u % 162, Nat.mod_lt _ (by decide)⟩

/-- Twin half-edge map `i2Twin (t, s)` unpacked from `i2TwinTree`. -/
def i2Twin (p : Fin 320 × Fin 3) : Fin 320 × Fin 3 :=
  let c := i2TwinTree.get p.1.1
  let cs := match p.2.1 with
    | 0 => c / 16777216
    | 1 => (c / 4096) % 4096
    | _ => c % 4096
  (⟨(cs / 3) % 320, Nat.mod_lt _ (by decide)⟩, ⟨cs % 3, Nat.mod_lt _ (by decide)⟩)

/-- Incident face-corner `i2VertFace v` unpacked from `i2VertFaceTree`. -/
def i2VertFace (v : Fin 162) : Fin 320 × Fin 3 :=
  let c := i2VertFaceTree.get v.1
  (⟨(c / 3) % 320, Nat.mod_lt _ (by decide)⟩, ⟨c % 3, Nat.mod_lt _ (by decide)⟩)

/-- Face orbit index `i2FaceOrb t : Fin 5` unpacked from `i2FaceOrbTree`. -/
def i2FaceOrb (t : Fin 320) : Fin 5 :=
  ⟨(i2FaceOrbTree.get t.1 / 720) % 5, Nat.mod_lt _ (by decide)⟩

/-- Face group element `i2FaceGrp t : Fin 120` unpacked from `i2FaceOrbTree`. -/
def i2FaceGrp (t : Fin 320) : Fin 120 :=
  ⟨(i2FaceOrbTree.get t.1 / 6) % 120, Nat.mod_lt _ (by decide)⟩

/-- Face vertex permutation code `i2FacePerm t : Fin 6` unpacked from `i2FaceOrbTree`. -/
def i2FacePerm (t : Fin 320) : Fin 6 :=
  ⟨i2FaceOrbTree.get t.1 % 6, Nat.mod_lt _ (by decide)⟩

/-- 180-bit dyadic integer center `i2XHatInt` unpacked from `i2XHatTree`. -/
def i2XHatInt (q : Fin 6) : ℤ := i2XHatTree.get q.1

/-- 128-bit dyadic integer inverse Jacobian `i2AInt` unpacked from `i2AMatTree`. -/
def i2AInt (i j : Fin 6) : ℤ := i2AMatTree.get (i.1 * 6 + j.1)

/-- Real Newton center $\hat{x}_2 \in \mathbb{R}^6$ (`2^{-180}` dyadic). -/
noncomputable def i2XHat : Fin 6 → ℝ := fun q ↦ (i2XHatInt q : ℝ) / (2 : ℝ) ^ 180

/-- Real approximate inverse Jacobian $A_2 \in \mathbb{R}^{6 \times 6}$ (`2^{-128}` dyadic). -/
noncomputable def i2AMat : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j ↦ (i2AInt i j : ℝ) / (2 : ℝ) ^ 128

/-- Precomputed 32-bit dyadic enclosure `i2VertGeo v : Vec3DI` for all 162 vertices of `I_2`. -/
def i2VertGeo (v : Fin 162) : Vec3DI := i2VertGeoTree.get v.1

-- tier: T1
private theorem i2_krawczyk_reg :
    checkEdgeSpecRegular 180 24 s5Hes i2EdgeSpecs i2XHatInt = true := by decide

-- tier: T1
private theorem i2_krawczyk_F :
    ∀ k : Fin 6, checkEdgeFEntry 180 s5Res i2EdgeSpecs i2XHatInt i2FTab k = true := by decide

-- tier: T1
private theorem i2_krawczyk_res :
    ∀ i : Fin 6, checkKrawczykResidualFromTable 180 128 i2FTab i2AInt 52
      10000000000000000000000000000000000000000000000000 i = true := by decide

-- tier: T1
private theorem i2_krawczyk_J :
    ∀ k : Fin 6, checkEdgeJacRow 180 128 s5Jac i2EdgeSpecs i2XHatInt i2JTab k = true := by decide

-- tier: T1
private theorem i2_krawczyk_H :
    ∀ k : Fin 6, checkEdgeHesSlice 180 24 s5Hes i2EdgeSpecs i2XHatInt i2HTab k = true := by decide

-- tier: T1
private theorem i2_krawczyk_rows :
    ∀ i : Fin 6, checkKrawczykRowFromTables 128 24 i2AInt i2JTab i2HTab
      1000000000000000000000000000000 40 10000000000000000000000000000 i = true := by decide

-- tier: T2
/-- **Krawczyk Existence & Uniqueness Certificate for $P_{\mathrm{can}}(I_2)$ (`d_2 = 6`)**:
proves `‖A_2 F_2(xHat2)‖_∞ ≤ 52 / 10^49 < 5.3e-48`,
`‖I - A_2 J_2(x)‖_∞ ≤ 40 / 10^28 < 4.1e-27 < 1` on `B_2 = closedBall i2XHat (1 / 10^30)`,
and `∃! xStar ∈ B_2, edgeSystemF i2EdgeSpecs xStar = 0`. -/
theorem i2_krawczyk_cert :
    let r : ℝ := 1 / (1000000000000000000000000000000 : ℝ)
    (∀ i : Fin 6, |(i2AMat.mulVec (edgeSystemF i2EdgeSpecs i2XHat)) i| ≤
      (52 : ℝ) / (10000000000000000000000000000000000000000000000000 : ℝ)) ∧
    (∀ x ∈ Metric.closedBall i2XHat r, ∀ i : Fin 6,
      ∑ j : Fin 6, |((1 : Matrix (Fin 6) (Fin 6) ℝ) -
        i2AMat * edgeSystemJ i2EdgeSpecs x) i j| ≤
        (40 : ℝ) / (10000000000000000000000000000 : ℝ)) ∧
    (∃! xStar : Fin 6 → ℝ,
      xStar ∈ Metric.closedBall i2XHat r ∧ edgeSystemF i2EdgeSpecs xStar = 0) :=
  krawczyk_edgeSystem_cert_via_tables (by decide : 24 ≤ 128)
    s5Res_mem s5Jac_mem s5Hes_mem i2EdgeSpecs i2XHatInt i2AInt i2FTab i2JTab i2HTab
    (rDen := 1000000000000000000000000000000)
    (ηNum := 52) (ηDen := 10000000000000000000000000000000000000000000000000)
    (θNum := 40) (θDen := 10000000000000000000000000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    i2_krawczyk_reg i2_krawczyk_F i2_krawczyk_res i2_krawczyk_J i2_krawczyk_H i2_krawczyk_rows

/-- Unique Krawczyk-certified exact root $x^*_2 \in B_2 \subset \mathbb{R}^6$ of
$P_{\mathrm{can}}(I_2)$. -/
noncomputable def i2XStar : Fin 6 → ℝ :=
  Classical.choose i2_krawczyk_cert.2.2

-- tier: T1
theorem i2XStar_spec :
    i2XStar ∈ Metric.closedBall i2XHat (1 / (1000000000000000000000000000000 : ℝ)) ∧
    edgeSystemF i2EdgeSpecs i2XStar = 0 :=
  (Classical.choose_spec i2_krawczyk_cert.2.2).1

/-- Per-face injectivity check for `I_2`. -/
def i2TriInjBool (t : Fin 320) : Bool :=
  (i2Tri t 0 != i2Tri t 1) && (i2Tri t 1 != i2Tri t 2) && (i2Tri t 2 != i2Tri t 0)

-- tier: T1
theorem i2_tri_inj :
    ∀ t : Fin 320, i2Tri t 0 ≠ i2Tri t 1 ∧ i2Tri t 1 ≠ i2Tri t 2 ∧ i2Tri t 2 ≠ i2Tri t 0 := by
  have hchk : checkRangeBin 320 i2TriInjBool 0 320 = true := by decide
  intro t
  have h := forall_of_checkRangeBin 320 0 hchk t (Nat.zero_le _) (by omega)
  simp only [i2TriInjBool, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Strict sortedness check between adjacent faces `t` and `t + 1` of `I_2`. -/
def i2TriChainBool (t : Fin 319) : Bool :=
  lt3Nat (sort3Nat (i2Tri ⟨t.1, by omega⟩ 0).1 (i2Tri ⟨t.1, by omega⟩ 1).1
      (i2Tri ⟨t.1, by omega⟩ 2).1)
    (sort3Nat (i2Tri ⟨t.1 + 1, by omega⟩ 0).1 (i2Tri ⟨t.1 + 1, by omega⟩ 1).1
      (i2Tri ⟨t.1 + 1, by omega⟩ 2).1)

-- tier: T1
theorem i2_tri_chain :
    ∀ t : Fin 319, i2TriChainBool t = true :=
  have hchk : checkRangeBin 319 i2TriChainBool 0 319 = true := by decide
  fun t ↦ forall_of_checkRangeBin 319 0 hchk t (Nat.zero_le _) (by omega)

-- tier: T1
theorem i2_vert_surj :
    ∀ v : Fin 162, i2Tri (i2VertFace v).1 (i2VertFace v).2 = v := by
  have hchk : checkRangeBin 162
      (fun v ↦ i2Tri (i2VertFace v).1 (i2VertFace v).2 == v) 0 162 = true := by decide
  exact fun v ↦ beq_iff_eq.mp (forall_of_checkRangeBin 162 0 hchk v (Nat.zero_le _) (by omega))

-- tier: T1
theorem i2_twin_all :
    ∀ t : Fin 320, checkTwinFace i2Tri i2Twin t = true :=
  have hchk : checkRangeBin 320 (checkTwinFace i2Tri i2Twin) 0 320 = true := by decide
  fun t ↦ forall_of_checkRangeBin 320 0 hchk t (Nat.zero_le _) (by omega)

/-- Combined generator order check on vertex `v : Fin 162`. -/
def i2GenInvBool (v : Fin 162) : Bool :=
  (i2GenActV 0 (i2GenActV 0 v) == v) &&
  (i2GenActV 1 (i2GenActV 1 (i2GenActV 1 v)) == v) &&
  (i2GenActV 2 (i2GenActV 2 v) == v)

-- tier: T1
theorem i2_gen_inv :
    (∀ v : Fin 162, i2GenActV 0 (i2GenActV 0 v) = v) ∧
    (∀ v : Fin 162, i2GenActV 1 (i2GenActV 1 (i2GenActV 1 v)) = v) ∧
    (∀ v : Fin 162, i2GenActV 2 (i2GenActV 2 v) = v) := by
  have hchk : checkRangeBin 162 i2GenInvBool 0 162 = true := by decide
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩ <;>
    (have h := forall_of_checkRangeBin 162 0 hchk v (Nat.zero_le _) (by omega)
     simp only [i2GenInvBool, Bool.and_eq_true, beq_iff_eq] at h)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

-- tier: T1
theorem i2_gen_equiv_chk :
    ∀ v : Fin 162, checkGenEquivVert i2VOrb i2VGrp i2GenActV i2OrbSpec v = true :=
  have hchk : checkRangeBin 162
      (checkGenEquivVert i2VOrb i2VGrp i2GenActV i2OrbSpec) 0 162 = true := by decide
  fun v ↦ forall_of_checkRangeBin 162 0 hchk v (Nat.zero_le _) (by omega)

-- tier: T1
theorem i2_face_orb_chk :
    ∀ t : Fin 320, checkFaceOrbFace i2Tri i2GenActV i2FaceOrb i2FaceGrp i2FacePerm i2FaceRep t =
      true :=
  have hchk : checkRangeBin 320
      (checkFaceOrbFace i2Tri i2GenActV i2FaceOrb i2FaceGrp i2FacePerm i2FaceRep) 0 320 =
      true := by decide
  fun t ↦ forall_of_checkRangeBin 320 0 hchk t (Nat.zero_le _) (by omega)

-- tier: T1
theorem i2_face_edge_chk :
    (List.finRange 5).all
      (checkFaceEdgeOrb i2Tri i2GenActV i2FaceRep i2FaceEdgeMap i2EdgeRep) = true := by decide

-- tier: T1
theorem i2_edge_spec_chk :
    checkEdgeSpecsAll i2VOrb i2VGrp i2OrbSpec i2EdgeRep i2EdgeSpecs = true := by decide

-- tier: T1
theorem i2_axis_orb_chk :
    checkAxisOrbAll (by decide : 2 ≤ 6) i2VOrb i2VGrp i2OrbSpec i2AxisVert = true := by decide

-- tier: T1
theorem i2_vertGeo_c0 :
    checkVertGeoRange 180 i2XHatInt i2OrbSpec i2VOrb i2VGrp i2VertGeo 0 81 = true := by decide

-- tier: T1
theorem i2_vertGeo_c1 :
    checkVertGeoRange 180 i2XHatInt i2OrbSpec i2VOrb i2VGrp i2VertGeo 81 81 = true := by decide

-- tier: T1
theorem i2_vertGeo_mem (v : Fin 162) :
    Vec3DI.Mem 32 (ihPos i2OrbSpec i2VOrb i2VGrp i2XStar v) (i2VertGeo v) := by
  by_cases hv : v.1 < 81
  · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
      i2XHatInt i2XStar_spec.1 i2OrbSpec i2VOrb i2VGrp i2VertGeo i2_vertGeo_c0 v (Nat.zero_le _) hv
  · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
      i2XHatInt i2XStar_spec.1 i2OrbSpec i2VOrb i2VGrp i2VertGeo i2_vertGeo_c1 v (by omega)
      (by omega)

-- tier: T1
theorem i2_face_support_0 :
    checkFaceSupportOrbit i2Tri i2FaceRep i2VertGeo i2FaceNormGeo 0 = true := by decide
-- tier: T1
theorem i2_face_support_1 :
    checkFaceSupportOrbit i2Tri i2FaceRep i2VertGeo i2FaceNormGeo 1 = true := by decide
-- tier: T1
theorem i2_face_support_2 :
    checkFaceSupportOrbit i2Tri i2FaceRep i2VertGeo i2FaceNormGeo 2 = true := by decide
-- tier: T1
theorem i2_face_support_3 :
    checkFaceSupportOrbit i2Tri i2FaceRep i2VertGeo i2FaceNormGeo 3 = true := by decide
-- tier: T1
theorem i2_face_support_4 :
    checkFaceSupportOrbit i2Tri i2FaceRep i2VertGeo i2FaceNormGeo 4 = true := by decide

-- tier: T1
theorem i2_edge_interior_chk :
    checkEdgeInteriorGeo i2EdgeRep i2VertGeo = true := by decide

-- tier: T1
theorem i2_face_acute_chk :
    checkFaceAcuteGeo i2Tri i2FaceRep i2VertGeo = true := by decide

-- tier: T1
theorem i2_voronoi_chk :
    checkFaceVoronoiGeo i2Tri i2FaceRep i2VertGeo i2ZHatInt 95 100 = true := by decide

-- tier: T1
theorem i2_axis_pos : 0 < i2XStar ⟨1, by decide⟩ :=
  pos_of_DI_lo_pos
    (mem_boxDI_of_closedBall (pOut := 32) (rDen := 1000000000000000000000000000000)
      (by decide) i2XHatInt i2XStar_spec.1 ⟨1, by decide⟩)
    (by decide)

/-- Verified $I_h$-equivariant polyhedron bundle for $P_{\mathrm{can}}(I_2)$. -/
noncomputable def i2Bundle : IhPolyBundle 6 162 320 4 5 where
  vOrb := i2VOrb
  vGrp := i2VGrp
  genActV := i2GenActV
  tri := i2Tri
  twin := i2Twin
  vertFace := i2VertFace
  faceOrb := i2FaceOrb
  faceGrp := i2FaceGrp
  facePerm := i2FacePerm
  faceRep := i2FaceRep
  axisVert := i2AxisVert
  faceEdgeMap := i2FaceEdgeMap
  orbSpec := i2OrbSpec
  edgeRep := i2EdgeRep
  edgeSpecs := i2EdgeSpecs
  xStar := i2XStar
  xStar_root := i2XStar_spec.2
  hnV := by decide
  hnF := by decide
  hnVO := by decide
  hnFO := by decide
  hd := by decide
  htri_inj := i2_tri_inj
  htri_chain := i2_tri_chain
  hvert_surj := i2_vert_surj
  htwin_inv := (twin_props_of_check i2Tri i2Twin i2_twin_all).1
  htwin_ne := (twin_props_of_check i2Tri i2Twin i2_twin_all).2.1
  htwin_src := (twin_props_of_check i2Tri i2Twin i2_twin_all).2.2.1
  htwin_dst := (twin_props_of_check i2Tri i2Twin i2_twin_all).2.2.2
  hgen_inv0 := i2_gen_inv.1
  hgen_inv1 := i2_gen_inv.2.1
  hgen_inv2 := i2_gen_inv.2.2
  hgen_equiv := gen_equiv_of_check i2VOrb i2VGrp i2GenActV i2OrbSpec i2_gen_equiv_chk
  hface_orb := face_orb_of_check i2Tri i2GenActV i2FaceOrb i2FaceGrp i2FacePerm i2FaceRep
    i2_face_orb_chk
  hface_edge := face_edge_of_check i2Tri i2GenActV i2FaceRep i2FaceEdgeMap i2EdgeRep
    i2_face_edge_chk
  hedge_spec := edge_spec_of_check i2VOrb i2VGrp i2OrbSpec i2EdgeRep i2EdgeSpecs i2_edge_spec_chk
  haxis_orb := axis_orb_of_check (by decide : 2 ≤ 6) i2VOrb i2VGrp i2OrbSpec i2AxisVert
    i2_axis_orb_chk
  hxStar_axis_pos := i2_axis_pos
  hedge_interior := edge_interior_of_check i2EdgeRep i2VertGeo i2_vertGeo_mem i2_edge_interior_chk
  hface_support := fun fo ↦ by
    refine face_support_of_check i2Tri i2FaceRep i2VertGeo i2_vertGeo_mem i2FaceNormGeo fo ?_
    fin_cases fo
    · exact i2_face_support_0
    · exact i2_face_support_1
    · exact i2_face_support_2
    · exact i2_face_support_3
    · exact i2_face_support_4
  hface_acute := face_acute_of_check i2Tri i2FaceRep i2VertGeo i2_vertGeo_mem i2_face_acute_chk

/-- **Canonical $162$-vertex geodesic icosahedron $P_{\mathrm{can}}(I_2) \subset \mathbb{R}^3$**,
certified via $I_h$-equivariant Krawczyk interval arithmetic (`prop:canonical-I2-I3-interval`). -/
noncomputable def canonicalIcosahedronI2 : ConvexPolytope 3 :=
  i2Bundle.toPolytope

/-- Unit canonical midsphere (`c = 0`, `r_mid = 1`) for `canonicalIcosahedronI2`. -/
noncomputable def canonicalIcosahedronI2_midsphere : CanonicalMidsphere3 canonicalIcosahedronI2 :=
  i2Bundle.toMidsphere

-- tier: T1
/-- Strict interior edge-segment tangency for `canonicalIcosahedronI2_midsphere`. -/
theorem canonicalIcosahedronI2_hasEdgeSegmentTangency :
    canonicalIcosahedronI2_midsphere.HasEdgeSegmentTangency :=
  i2Bundle.hasEdgeSegmentTangency

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3` witness for `canonicalIcosahedronI2`. -/
noncomputable def canonicalIcosahedronI2_delaunay3 : IntrinsicDelaunay3 canonicalIcosahedronI2 :=
  i2Bundle.toIntrinsicDelaunay3

-- tier: T1
/-- Combinatorial, midsphere, strict acuteness, and Voronoi covering certification for
`canonicalIcosahedronI2` (`N_V = 162`, `|E| = 480`, `n_F = 320`, `r_max / r_mid < π / 8`). -/
theorem canonicalIcosahedronI2_structure :
    let P := canonicalIcosahedronI2
    let C := canonicalIcosahedronI2_midsphere
    Fintype.card P.Vertex = 162 ∧
    P.oneSkeleton.edgeFinset.card = 480 ∧
    Fintype.card P.Facet = 320 ∧
    ((Fintype.card P.Vertex : ℤ) - P.oneSkeleton.edgeFinset.card + Fintype.card P.Facet = 2) ∧
    IsSimplicialPolytope P ∧
    C.HasEdgeSegmentTangency ∧
    C.c = 0 ∧ C.r_mid = 1 ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    Nonempty (IntrinsicDelaunay3 P) := by
  dsimp only
  obtain ⟨_, hcardV, hcardF, hsimp, _, _, _, _, _⟩ := i2Bundle.toSupportTriData3.facets_and_skeleton
  have h2E : 2 * canonicalIcosahedronI2.oneSkeleton.edgeFinset.card = 3 * Fintype.card (Fin 320) :=
    i2Bundle.toSupportTriData3.two_mul_edgeFinset_card
  have hcardE : canonicalIcosahedronI2.oneSkeleton.edgeFinset.card = 480 := by
    simp only [Fintype.card_fin] at h2E; omega
  have hcardV' : Fintype.card canonicalIcosahedronI2.Vertex = 162 :=
    (hcardV : Fintype.card canonicalIcosahedronI2.Vertex = Fintype.card (Fin 162)).trans
      (Fintype.card_fin 162)
  have hcardF' : Fintype.card canonicalIcosahedronI2.Facet = 320 :=
    (hcardF : Fintype.card canonicalIcosahedronI2.Facet = Fintype.card (Fin 320)).trans
      (Fintype.card_fin 320)
  have heuler : (Fintype.card canonicalIcosahedronI2.Vertex : ℤ) -
      canonicalIcosahedronI2.oneSkeleton.edgeFinset.card +
      Fintype.card canonicalIcosahedronI2.Facet = 2 := by
    rw [hcardV', hcardE, hcardF']; exact ico_I2_euler
  have hvor_le := voronoi_of_check i2Bundle i2VertGeo i2_vertGeo_mem i2ZHatInt
    (by decide : (0 : ℤ) < 95) (by decide : (0 : ℤ) < 100) (by decide : (95 : ℤ) ≤ 100)
    i2_voronoi_chk
  have hvor_lt : maxVoronoiRadius canonicalIcosahedronI2_midsphere /
      canonicalIcosahedronI2_midsphere.r_mid < Real.pi / 8 := by
    refine hvor_le.trans_lt ?_
    have hcos_lt : Real.cos (Real.pi / 8) < (95 : ℝ) / 100 := cos_pi_div_8_and_32_lt.1
    have hpi8_mem : Real.pi / 8 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos_mem : Real.cos (Real.pi / 8) ∈ Set.Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _
    have h95_mem : ((95 : ℝ) / 100) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hlt := Real.strictAntiOn_arccos hcos_mem h95_mem hcos_lt
    rwa [Real.arccos_cos hpi8_mem.1 hpi8_mem.2] at hlt
  exact ⟨hcardV', hcardE, hcardF', heuler, hsimp, canonicalIcosahedronI2_hasEdgeSegmentTangency,
    rfl, rfl, fun F {u v w} hu hv hw huw hvw huv ↦ (i2Bundle.facets_acute F hu hv hw huw hvw huv).2,
    hvor_lt, ⟨canonicalIcosahedronI2_delaunay3⟩⟩

-- tier: T1
private theorem i2_table2_orbits_chk :
    checkTable2Orbits 180 i2XHatInt i2OrbSpec ⟨3, by decide⟩ ⟨0, by decide⟩
      18909774754922598925 18909774754922598935
      18648507945549160593 18648507945549160603 = true := by decide

-- tier: T1
private theorem i2_table2_cos_chk :
    checkTable2CosMin 180 i2XHatInt i2OrbSpec i2VOrb i2VGrp i2Tri i2FaceRep
      ⟨0, by decide⟩ ⟨0, by decide⟩ 3164929493949068 3164929493949069 = true := by decide

-- tier: T1
private theorem i2_table2_angle_chk :
    checkAngleBoundsFromCos 3164929493949068 3164929493949069
      12487662315466606 12487662315466609 = true := by decide

-- tier: T2
/-- **Table 2 `< 10^{-14}` Certified Enclosures for $P_{\mathrm{can}}(I_2)$**:
certifies $R_{\mathrm{can}}, t_{\min}, t_{\max}, \tau$, and maximum facet interior angle
($\cos\theta$, radians, and degrees) to accuracy $< 10^{-14}$. -/
theorem canonicalIcosahedronI2_table2 :
    let P := canonicalIcosahedronI2
    let C := canonicalIcosahedronI2_midsphere
    (10124726877920862 / 10 ^ 16 : ℝ) ≤ C.canCircumradius ∧
      C.canCircumradius ≤ 10124726877920863 / 10 ^ 16 ∧
    (1045831793783280 / 10 ^ 16 : ℝ) ≤ C.canTangentMin ∧
      C.canTangentMin ≤ 1045831793783281 / 10 ^ 16 ∧
    (1584327728878449 / 10 ^ 16 : ℝ) ≤ C.canTangentMax ∧
      C.canTangentMax ≤ 1584327728878450 / 10 ^ 16 ∧
    (15148972696146164 / 10 ^ 16 : ℝ) ≤ C.canPackingDistortion ∧
      C.canPackingDistortion ≤ 15148972696146189 / 10 ^ 16 ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      (3164929493949068 / 10 ^ 16 : ℝ) ≤
        Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) ≤ 12487662315466609 / 10 ^ 16 ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) ≤
        715490346660801875 / 10 ^ 16) ∧
    (∃ (F : P.Facet) (u v w : P.Vertex),
      u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
      u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
      Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ≤
        3164929493949069 / 10 ^ 16 ∧
      (12487662315466606 / 10 ^ 16 : ℝ) ≤ InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) ∧
      (715490346660801702 / 10 ^ 16 : ℝ) ≤
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi)) := by
  dsimp only
  have horb := table2_orbits_of_check i2Bundle (rDen := 1000000000000000000000000000000)
    (by decide) i2XHatInt i2XStar_spec.1 ⟨3, by decide⟩ ⟨0, by decide⟩
    ⟨43, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
    (rMaxSqLo := 18909774754922598925) (rMaxSqHi := 18909774754922598935)
    (rMinSqLo := 18648507945549160593) (rMinSqHi := 18648507945549160603)
    (Rlo := 10124726877920862) (Rhi := 10124726877920863)
    (tMinLo := 1045831793783280) (tMinHi := 1045831793783281)
    (tMaxLo := 1584327728878449) (tMaxHi := 1584327728878450)
    (tauLo := 15148972696146164) (tauHi := 15148972696146189)
    i2_table2_orbits_chk (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨hcos_all, hcos_ex⟩ := table2_cosMin_of_check i2Bundle
    (rDen := 1000000000000000000000000000000) (by decide) i2XHatInt i2XStar_spec.1
    ⟨0, by decide⟩ ⟨0, by decide⟩ (cMinLo := 3164929493949068) (cMinHi := 3164929493949069)
    (by decide) (by decide) i2_table2_cos_chk
  have hang_fn : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi →
      (((3164929493949068 / 10 ^ 16 : ℝ) ≤ Real.cos θ) →
        θ ≤ 12487662315466609 / 10 ^ 16 ∧
        θ * (180 / Real.pi) ≤ 715490346660801875 / 10 ^ 16) ∧
      ((Real.cos θ ≤ 3164929493949069 / 10 ^ 16) →
        (12487662315466606 / 10 ^ 16 : ℝ) ≤ θ ∧
        (715490346660801702 / 10 ^ 16 : ℝ) ≤ θ * (180 / Real.pi)) := fun {θ} h0 hpi ↦ by
    simpa only [Int.cast_ofNat] using angle_bounds_from_cos_of_check h0 hpi
      (cMinLo := 3164929493949068) (cMinHi := 3164929493949069)
      (thLo := 12487662315466606) (thHi := 12487662315466609)
      (degLo := 715490346660801702) (degHi := 715490346660801875)
      i2_table2_angle_chk (by decide) (by decide)
  simp only [Int.cast_ofNat] at horb hcos_all hcos_ex
  refine ⟨horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1, horb.2.2.2.2.1, horb.2.2.2.2.2.1,
    horb.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro F u v w hu hv hw huw hvw huv
    have hc := hcos_all F hu hv hw huw hvw huv
    have ha := (hang_fn (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).1 hc
    exact ⟨hc, ha.1, ha.2⟩
  · obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, _, hc_hi⟩ := hcos_ex
    have ha := (hang_fn (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).2 hc_hi
    exact ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hc_hi, ha.1, ha.2⟩

/-! ### 10. Krawczyk Certification & Realization of $P_{\mathrm{can}}(I_3)$ ($N_V = 642$) -/

/-- Vertex orbit index `i3VOrb v : Fin 10` unpacked from `i3VOrbGrpTree`. -/
def i3VOrb (v : Fin 642) : Fin 10 :=
  ⟨(i3VOrbGrpTree.get v.1 / 120) % 10, Nat.mod_lt _ (by decide)⟩

/-- Vertex group element `i3VGrp v : Fin 120` unpacked from `i3VOrbGrpTree`. -/
def i3VGrp (v : Fin 642) : Fin 120 :=
  ⟨i3VOrbGrpTree.get v.1 % 120, Nat.mod_lt _ (by decide)⟩

/-- Generator action `i3GenActV k v : Fin 642` unpacked from `i3GenActVTree`. -/
def i3GenActV (k : Fin 3) (v : Fin 642) : Fin 642 :=
  let c := i3GenActVTree.get v.1
  let u := match k.1 with
    | 0 => c / 1048576
    | 1 => (c / 1024) % 1024
    | _ => c % 1024
  ⟨u % 642, Nat.mod_lt _ (by decide)⟩

/-- Facet vertex `i3Tri t r : Fin 642` unpacked from `i3TriTree`. -/
def i3Tri (t : Fin 1280) (r : Fin 3) : Fin 642 :=
  let c := i3TriTree.get t.1
  let u := match r.1 with
    | 0 => c / 1048576
    | 1 => (c / 1024) % 1024
    | _ => c % 1024
  ⟨u % 642, Nat.mod_lt _ (by decide)⟩

/-- Twin half-edge map `i3Twin (t, s)` unpacked from `i3TwinTree`. -/
def i3Twin (p : Fin 1280 × Fin 3) : Fin 1280 × Fin 3 :=
  let c := i3TwinTree.get p.1.1
  let cs := match p.2.1 with
    | 0 => c / 16777216
    | 1 => (c / 4096) % 4096
    | _ => c % 4096
  (⟨(cs / 3) % 1280, Nat.mod_lt _ (by decide)⟩, ⟨cs % 3, Nat.mod_lt _ (by decide)⟩)

/-- Incident face-corner `i3VertFace v` unpacked from `i3VertFaceTree`. -/
def i3VertFace (v : Fin 642) : Fin 1280 × Fin 3 :=
  let c := i3VertFaceTree.get v.1
  (⟨(c / 3) % 1280, Nat.mod_lt _ (by decide)⟩, ⟨c % 3, Nat.mod_lt _ (by decide)⟩)

/-- Face orbit index `i3FaceOrb t : Fin 15` unpacked from `i3FaceOrbTree`. -/
def i3FaceOrb (t : Fin 1280) : Fin 15 :=
  ⟨(i3FaceOrbTree.get t.1 / 720) % 15, Nat.mod_lt _ (by decide)⟩

/-- Face group element `i3FaceGrp t : Fin 120` unpacked from `i3FaceOrbTree`. -/
def i3FaceGrp (t : Fin 1280) : Fin 120 :=
  ⟨(i3FaceOrbTree.get t.1 / 6) % 120, Nat.mod_lt _ (by decide)⟩

/-- Face vertex permutation code `i3FacePerm t : Fin 6` unpacked from `i3FaceOrbTree`. -/
def i3FacePerm (t : Fin 1280) : Fin 6 :=
  ⟨i3FaceOrbTree.get t.1 % 6, Nat.mod_lt _ (by decide)⟩

/-- 180-bit dyadic integer center `i3XHatInt` unpacked from `i3XHatTree`. -/
def i3XHatInt (q : Fin 20) : ℤ := i3XHatTree.get q.1

/-- 128-bit dyadic integer inverse Jacobian `i3AInt` unpacked from `i3AMatTree`. -/
def i3AInt (i j : Fin 20) : ℤ := i3AMatTree.get (i.1 * 20 + j.1)

/-- Real Newton center $\hat{x}_3 \in \mathbb{R}^{20}$ (`2^{-180}` dyadic). -/
noncomputable def i3XHat : Fin 20 → ℝ := fun q ↦ (i3XHatInt q : ℝ) / (2 : ℝ) ^ 180

/-- Real approximate inverse Jacobian $A_3 \in \mathbb{R}^{20 \times 20}$ (`2^{-128}` dyadic). -/
noncomputable def i3AMat : Matrix (Fin 20) (Fin 20) ℝ :=
  fun i j ↦ (i3AInt i j : ℝ) / (2 : ℝ) ^ 128

/-- Precomputed 32-bit dyadic enclosure `i3VertGeo v : Vec3DI` for all 642 vertices of `I_3`. -/
def i3VertGeo (v : Fin 642) : Vec3DI := i3VertGeoTree.get v.1

-- tier: T1
private theorem i3_krawczyk_reg :
    checkEdgeSpecRegular 180 24 s5Hes i3EdgeSpecs i3XHatInt = true := by decide

-- tier: T1
private theorem i3_krawczyk_F_c0 :
    checkFinBoolRange 20 (checkEdgeFEntry 180 s5Res i3EdgeSpecs i3XHatInt i3FTab) 0 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_F_c1 :
    checkFinBoolRange 20 (checkEdgeFEntry 180 s5Res i3EdgeSpecs i3XHatInt i3FTab) 5 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_F_c2 :
    checkFinBoolRange 20 (checkEdgeFEntry 180 s5Res i3EdgeSpecs i3XHatInt i3FTab) 10 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_F_c3 :
    checkFinBoolRange 20 (checkEdgeFEntry 180 s5Res i3EdgeSpecs i3XHatInt i3FTab) 15 5 =
      true := by decide

-- tier: T1
private theorem i3_krawczyk_res_c0 :
    checkFinBoolRange 20 (checkKrawczykResidualFromTable 180 128 i3FTab i3AInt 10
      100000000000000000000000000000000000000000000000) 0 5 = true := by decide
-- tier: T1
private theorem i3_krawczyk_res_c1 :
    checkFinBoolRange 20 (checkKrawczykResidualFromTable 180 128 i3FTab i3AInt 10
      100000000000000000000000000000000000000000000000) 5 5 = true := by decide
-- tier: T1
private theorem i3_krawczyk_res_c2 :
    checkFinBoolRange 20 (checkKrawczykResidualFromTable 180 128 i3FTab i3AInt 10
      100000000000000000000000000000000000000000000000) 10 5 = true := by decide
-- tier: T1
private theorem i3_krawczyk_res_c3 :
    checkFinBoolRange 20 (checkKrawczykResidualFromTable 180 128 i3FTab i3AInt 10
      100000000000000000000000000000000000000000000000) 15 5 = true := by decide

-- tier: T1
private theorem i3_krawczyk_J_c0 :
    checkFinBoolRange 20 (checkEdgeJacRow 180 128 s5Jac i3EdgeSpecs i3XHatInt i3JTab) 0 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_J_c1 :
    checkFinBoolRange 20 (checkEdgeJacRow 180 128 s5Jac i3EdgeSpecs i3XHatInt i3JTab) 5 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_J_c2 :
    checkFinBoolRange 20 (checkEdgeJacRow 180 128 s5Jac i3EdgeSpecs i3XHatInt i3JTab) 10 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_J_c3 :
    checkFinBoolRange 20 (checkEdgeJacRow 180 128 s5Jac i3EdgeSpecs i3XHatInt i3JTab) 15 5 =
      true := by decide

-- tier: T1
private theorem i3_krawczyk_H_c0 :
    checkFinBoolRange 20 (checkEdgeHesSlice 180 24 s5Hes i3EdgeSpecs i3XHatInt i3HTab) 0 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_H_c1 :
    checkFinBoolRange 20 (checkEdgeHesSlice 180 24 s5Hes i3EdgeSpecs i3XHatInt i3HTab) 5 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_H_c2 :
    checkFinBoolRange 20 (checkEdgeHesSlice 180 24 s5Hes i3EdgeSpecs i3XHatInt i3HTab) 10 5 =
      true := by decide
-- tier: T1
private theorem i3_krawczyk_H_c3 :
    checkFinBoolRange 20 (checkEdgeHesSlice 180 24 s5Hes i3EdgeSpecs i3XHatInt i3HTab) 15 5 =
      true := by decide

-- tier: T1
private theorem krawczyk_I3_row_0 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 0 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_1 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 1 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_2 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 2 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_3 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 3 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_4 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 4 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_5 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 5 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_6 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 6 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_7 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 7 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_8 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 8 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_9 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 9 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_10 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 10 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_11 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 11 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_12 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 12 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_13 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 13 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_14 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 14 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_15 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 15 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_16 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 16 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_17 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 17 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_18 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 18 = true := by decide
-- tier: T1
private theorem krawczyk_I3_row_19 :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 19 = true := by decide

-- tier: T1
private theorem i3_krawczyk_rows (i : Fin 20) :
    checkKrawczykRowFromTables 128 24 i3AInt i3JTab i3HTab
      1000000000000000000000000000000 11 100000000000000000000000000 i = true := by
  fin_cases i
  · exact krawczyk_I3_row_0
  · exact krawczyk_I3_row_1
  · exact krawczyk_I3_row_2
  · exact krawczyk_I3_row_3
  · exact krawczyk_I3_row_4
  · exact krawczyk_I3_row_5
  · exact krawczyk_I3_row_6
  · exact krawczyk_I3_row_7
  · exact krawczyk_I3_row_8
  · exact krawczyk_I3_row_9
  · exact krawczyk_I3_row_10
  · exact krawczyk_I3_row_11
  · exact krawczyk_I3_row_12
  · exact krawczyk_I3_row_13
  · exact krawczyk_I3_row_14
  · exact krawczyk_I3_row_15
  · exact krawczyk_I3_row_16
  · exact krawczyk_I3_row_17
  · exact krawczyk_I3_row_18
  · exact krawczyk_I3_row_19

-- tier: T2
/-- **Krawczyk Existence & Uniqueness Certificate for $P_{\mathrm{can}}(I_3)$ (`d_3 = 20`)**:
proves `‖A_3 F_3(xHat3)‖_∞ ≤ 10 / 10^47 < 1.1e-46`,
`‖I - A_3 J_3(x)‖_∞ ≤ 11 / 10^26 < 1.2e-25 < 1` on `B_3 = closedBall i3XHat (1 / 10^30)`,
and `∃! xStar ∈ B_3, edgeSystemF i3EdgeSpecs xStar = 0`. -/
theorem i3_krawczyk_cert :
    let r : ℝ := 1 / (1000000000000000000000000000000 : ℝ)
    (∀ i : Fin 20, |(i3AMat.mulVec (edgeSystemF i3EdgeSpecs i3XHat)) i| ≤
      (10 : ℝ) / (100000000000000000000000000000000000000000000000 : ℝ)) ∧
    (∀ x ∈ Metric.closedBall i3XHat r, ∀ i : Fin 20,
      ∑ j : Fin 20, |((1 : Matrix (Fin 20) (Fin 20) ℝ) -
        i3AMat * edgeSystemJ i3EdgeSpecs x) i j| ≤
        (11 : ℝ) / (100000000000000000000000000 : ℝ)) ∧
    (∃! xStar : Fin 20 → ℝ,
      xStar ∈ Metric.closedBall i3XHat r ∧ edgeSystemF i3EdgeSpecs xStar = 0) :=
  krawczyk_edgeSystem_cert_via_tables (by decide : 24 ≤ 128)
    s5Res_mem s5Jac_mem s5Hes_mem i3EdgeSpecs i3XHatInt i3AInt i3FTab i3JTab i3HTab
    (rDen := 1000000000000000000000000000000)
    (ηNum := 10) (ηDen := 100000000000000000000000000000000000000000000000)
    (θNum := 11) (θDen := 100000000000000000000000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    i3_krawczyk_reg
    (forall_finBool_of_4 (by decide) i3_krawczyk_F_c0 i3_krawczyk_F_c1
      i3_krawczyk_F_c2 i3_krawczyk_F_c3)
    (forall_finBool_of_4 (by decide) i3_krawczyk_res_c0 i3_krawczyk_res_c1
      i3_krawczyk_res_c2 i3_krawczyk_res_c3)
    (forall_finBool_of_4 (by decide) i3_krawczyk_J_c0 i3_krawczyk_J_c1
      i3_krawczyk_J_c2 i3_krawczyk_J_c3)
    (forall_finBool_of_4 (by decide) i3_krawczyk_H_c0 i3_krawczyk_H_c1
      i3_krawczyk_H_c2 i3_krawczyk_H_c3)
    i3_krawczyk_rows

/-- Unique Krawczyk-certified exact root $x^*_3 \in B_3 \subset \mathbb{R}^{20}$ of
$P_{\mathrm{can}}(I_3)$. -/
noncomputable def i3XStar : Fin 20 → ℝ :=
  Classical.choose i3_krawczyk_cert.2.2

-- tier: T1
theorem i3XStar_spec :
    i3XStar ∈ Metric.closedBall i3XHat (1 / (1000000000000000000000000000000 : ℝ)) ∧
    edgeSystemF i3EdgeSpecs i3XStar = 0 :=
  (Classical.choose_spec i3_krawczyk_cert.2.2).1

/-- Per-face injectivity check for `I_3`. -/
def i3TriInjBool (t : Fin 1280) : Bool :=
  (i3Tri t 0 != i3Tri t 1) && (i3Tri t 1 != i3Tri t 2) && (i3Tri t 2 != i3Tri t 0)

-- tier: T1
theorem i3_tri_inj_c0 : checkFinBoolRange 1280 i3TriInjBool 0 320 = true := by decide
-- tier: T1
theorem i3_tri_inj_c1 : checkFinBoolRange 1280 i3TriInjBool 320 320 = true := by decide
-- tier: T1
theorem i3_tri_inj_c2 : checkFinBoolRange 1280 i3TriInjBool 640 320 = true := by decide
-- tier: T1
theorem i3_tri_inj_c3 : checkFinBoolRange 1280 i3TriInjBool 960 320 = true := by decide

-- tier: T1
theorem i3_tri_inj :
    ∀ t : Fin 1280, i3Tri t 0 ≠ i3Tri t 1 ∧ i3Tri t 1 ≠ i3Tri t 2 ∧ i3Tri t 2 ≠ i3Tri t 0 := by
  intro t
  have h := forall_finBool_of_4 (by decide) i3_tri_inj_c0 i3_tri_inj_c1
    i3_tri_inj_c2 i3_tri_inj_c3 t
  simp only [i3TriInjBool, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Strict sortedness check between adjacent faces `t` and `t + 1` of `I_3`. -/
def i3TriChainBool (t : Fin 1279) : Bool :=
  lt3Nat (sort3Nat (i3Tri ⟨t.1, by omega⟩ 0).1 (i3Tri ⟨t.1, by omega⟩ 1).1
      (i3Tri ⟨t.1, by omega⟩ 2).1)
    (sort3Nat (i3Tri ⟨t.1 + 1, by omega⟩ 0).1 (i3Tri ⟨t.1 + 1, by omega⟩ 1).1
      (i3Tri ⟨t.1 + 1, by omega⟩ 2).1)

-- tier: T1
theorem i3_tri_chain_c0 : checkFinBoolRange 1279 i3TriChainBool 0 320 = true := by decide
-- tier: T1
theorem i3_tri_chain_c1 : checkFinBoolRange 1279 i3TriChainBool 320 320 = true := by decide
-- tier: T1
theorem i3_tri_chain_c2 : checkFinBoolRange 1279 i3TriChainBool 640 320 = true := by decide
-- tier: T1
theorem i3_tri_chain_c3 : checkFinBoolRange 1279 i3TriChainBool 960 320 = true := by decide

-- tier: T1
theorem i3_vert_surj_c0 :
    checkFinBoolRange 642 (fun v ↦ i3Tri (i3VertFace v).1 (i3VertFace v).2 == v) 0 321 =
      true := by decide
-- tier: T1
theorem i3_vert_surj_c1 :
    checkFinBoolRange 642 (fun v ↦ i3Tri (i3VertFace v).1 (i3VertFace v).2 == v) 321 321 =
      true := by decide

-- tier: T1
theorem i3_twin_c0 :
    checkFinBoolRange 1280 (checkTwinFace i3Tri i3Twin) 0 320 = true := by decide
-- tier: T1
theorem i3_twin_c1 :
    checkFinBoolRange 1280 (checkTwinFace i3Tri i3Twin) 320 320 = true := by decide
-- tier: T1
theorem i3_twin_c2 :
    checkFinBoolRange 1280 (checkTwinFace i3Tri i3Twin) 640 320 = true := by decide
-- tier: T1
theorem i3_twin_c3 :
    checkFinBoolRange 1280 (checkTwinFace i3Tri i3Twin) 960 320 = true := by decide

-- tier: T1
theorem i3_twin_all :
    ∀ t : Fin 1280, checkTwinFace i3Tri i3Twin t = true :=
  forall_finBool_of_4 (by decide) i3_twin_c0 i3_twin_c1 i3_twin_c2 i3_twin_c3

/-- Combined generator order check on vertex `v : Fin 642`. -/
def i3GenInvBool (v : Fin 642) : Bool :=
  (i3GenActV 0 (i3GenActV 0 v) == v) &&
  (i3GenActV 1 (i3GenActV 1 (i3GenActV 1 v)) == v) &&
  (i3GenActV 2 (i3GenActV 2 v) == v)

-- tier: T1
theorem i3_gen_inv_c0 : checkFinBoolRange 642 i3GenInvBool 0 321 = true := by decide
-- tier: T1
theorem i3_gen_inv_c1 : checkFinBoolRange 642 i3GenInvBool 321 321 = true := by decide

-- tier: T1
theorem i3_gen_inv :
    (∀ v : Fin 642, i3GenActV 0 (i3GenActV 0 v) = v) ∧
    (∀ v : Fin 642, i3GenActV 1 (i3GenActV 1 (i3GenActV 1 v)) = v) ∧
    (∀ v : Fin 642, i3GenActV 2 (i3GenActV 2 v) = v) := by
  have hall := forall_finBool_of_2 (by decide) i3_gen_inv_c0 i3_gen_inv_c1
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩ <;>
    (have h := hall v; simp only [i3GenInvBool, Bool.and_eq_true, beq_iff_eq] at h)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

-- tier: T1
theorem i3_gen_equiv_c0 :
    checkFinBoolRange 642 (checkGenEquivVert i3VOrb i3VGrp i3GenActV i3OrbSpec) 0 161 =
      true := by decide
-- tier: T1
theorem i3_gen_equiv_c1 :
    checkFinBoolRange 642 (checkGenEquivVert i3VOrb i3VGrp i3GenActV i3OrbSpec) 161 161 =
      true := by decide
-- tier: T1
theorem i3_gen_equiv_c2 :
    checkFinBoolRange 642 (checkGenEquivVert i3VOrb i3VGrp i3GenActV i3OrbSpec) 322 161 =
      true := by decide
-- tier: T1
theorem i3_gen_equiv_c3 :
    checkFinBoolRange 642 (checkGenEquivVert i3VOrb i3VGrp i3GenActV i3OrbSpec) 483 161 =
      true := by decide

-- tier: T1
theorem i3_face_orb_c0 :
    checkFinBoolRange 1280
      (checkFaceOrbFace i3Tri i3GenActV i3FaceOrb i3FaceGrp i3FacePerm i3FaceRep) 0 320 =
      true := by decide
-- tier: T1
theorem i3_face_orb_c1 :
    checkFinBoolRange 1280
      (checkFaceOrbFace i3Tri i3GenActV i3FaceOrb i3FaceGrp i3FacePerm i3FaceRep) 320 320 =
      true := by decide
-- tier: T1
theorem i3_face_orb_c2 :
    checkFinBoolRange 1280
      (checkFaceOrbFace i3Tri i3GenActV i3FaceOrb i3FaceGrp i3FacePerm i3FaceRep) 640 320 =
      true := by decide
-- tier: T1
theorem i3_face_orb_c3 :
    checkFinBoolRange 1280
      (checkFaceOrbFace i3Tri i3GenActV i3FaceOrb i3FaceGrp i3FacePerm i3FaceRep) 960 320 =
      true := by decide

-- tier: T1
theorem i3_face_edge_chk :
    (List.finRange 15).all
      (checkFaceEdgeOrb i3Tri i3GenActV i3FaceRep i3FaceEdgeMap i3EdgeRep) = true := by decide

-- tier: T1
theorem i3_edge_spec_chk :
    checkEdgeSpecsAll i3VOrb i3VGrp i3OrbSpec i3EdgeRep i3EdgeSpecs = true := by decide

-- tier: T1
theorem i3_axis_orb_chk :
    checkAxisOrbAll (by decide : 2 ≤ 20) i3VOrb i3VGrp i3OrbSpec i3AxisVert = true := by decide

-- tier: T1
theorem i3_vertGeo_c0 :
    checkVertGeoRange 180 i3XHatInt i3OrbSpec i3VOrb i3VGrp i3VertGeo 0 161 = true := by decide
-- tier: T1
theorem i3_vertGeo_c1 :
    checkVertGeoRange 180 i3XHatInt i3OrbSpec i3VOrb i3VGrp i3VertGeo 161 161 = true := by decide
-- tier: T1
theorem i3_vertGeo_c2 :
    checkVertGeoRange 180 i3XHatInt i3OrbSpec i3VOrb i3VGrp i3VertGeo 322 161 = true := by decide
-- tier: T1
theorem i3_vertGeo_c3 :
    checkVertGeoRange 180 i3XHatInt i3OrbSpec i3VOrb i3VGrp i3VertGeo 483 161 = true := by decide

-- tier: T1
theorem i3_vertGeo_mem (v : Fin 642) :
    Vec3DI.Mem 32 (ihPos i3OrbSpec i3VOrb i3VGrp i3XStar v) (i3VertGeo v) := by
  by_cases hv0 : v.1 < 161
  · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
      i3XHatInt i3XStar_spec.1 i3OrbSpec i3VOrb i3VGrp i3VertGeo i3_vertGeo_c0 v (Nat.zero_le _) hv0
  · by_cases hv1 : v.1 < 322
    · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
        i3XHatInt i3XStar_spec.1 i3OrbSpec i3VOrb i3VGrp i3VertGeo i3_vertGeo_c1 v
        (by omega) (by omega)
    · by_cases hv2 : v.1 < 483
      · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
          i3XHatInt i3XStar_spec.1 i3OrbSpec i3VOrb i3VGrp i3VertGeo i3_vertGeo_c2 v
          (by omega) (by omega)
      · exact mem_vertGeo_of_checkRange (rDen := 1000000000000000000000000000000) (by decide)
          i3XHatInt i3XStar_spec.1 i3OrbSpec i3VOrb i3VGrp i3VertGeo i3_vertGeo_c3 v
          (by omega) (by omega)

-- tier: T1
theorem i3_face_support_0 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 0 = true := by decide
-- tier: T1
theorem i3_face_support_1 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 1 = true := by decide
-- tier: T1
theorem i3_face_support_2 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 2 = true := by decide
-- tier: T1
theorem i3_face_support_3 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 3 = true := by decide
-- tier: T1
theorem i3_face_support_4 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 4 = true := by decide
-- tier: T1
theorem i3_face_support_5 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 5 = true := by decide
-- tier: T1
theorem i3_face_support_6 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 6 = true := by decide
-- tier: T1
theorem i3_face_support_7 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 7 = true := by decide
-- tier: T1
theorem i3_face_support_8 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 8 = true := by decide
-- tier: T1
theorem i3_face_support_9 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 9 = true := by decide
-- tier: T1
theorem i3_face_support_10 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 10 = true := by decide
-- tier: T1
theorem i3_face_support_11 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 11 = true := by decide
-- tier: T1
theorem i3_face_support_12 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 12 = true := by decide
-- tier: T1
theorem i3_face_support_13 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 13 = true := by decide
-- tier: T1
theorem i3_face_support_14 :
    checkFaceSupportOrbit i3Tri i3FaceRep i3VertGeo i3FaceNormGeo 14 = true := by decide

-- tier: T1
theorem i3_edge_interior_chk :
    checkEdgeInteriorGeo i3EdgeRep i3VertGeo = true := by decide

-- tier: T1
theorem i3_face_acute_chk :
    checkFaceAcuteGeo i3Tri i3FaceRep i3VertGeo = true := by decide

-- tier: T1
theorem i3_voronoi_chk :
    checkFaceVoronoiGeo i3Tri i3FaceRep i3VertGeo i3ZHatInt 9955 10000 = true := by decide

-- tier: T1
theorem i3_axis_pos : 0 < i3XStar ⟨1, by decide⟩ :=
  pos_of_DI_lo_pos
    (mem_boxDI_of_closedBall (pOut := 32) (rDen := 1000000000000000000000000000000)
      (by decide) i3XHatInt i3XStar_spec.1 ⟨1, by decide⟩)
    (by decide)

/-- Verified $I_h$-equivariant polyhedron bundle for $P_{\mathrm{can}}(I_3)$. -/
noncomputable def i3Bundle : IhPolyBundle 20 642 1280 10 15 where
  vOrb := i3VOrb
  vGrp := i3VGrp
  genActV := i3GenActV
  tri := i3Tri
  twin := i3Twin
  vertFace := i3VertFace
  faceOrb := i3FaceOrb
  faceGrp := i3FaceGrp
  facePerm := i3FacePerm
  faceRep := i3FaceRep
  axisVert := i3AxisVert
  faceEdgeMap := i3FaceEdgeMap
  orbSpec := i3OrbSpec
  edgeRep := i3EdgeRep
  edgeSpecs := i3EdgeSpecs
  xStar := i3XStar
  xStar_root := i3XStar_spec.2
  hnV := by decide
  hnF := by decide
  hnVO := by decide
  hnFO := by decide
  hd := by decide
  htri_inj := i3_tri_inj
  htri_chain := forall_finBool_of_4 (by decide) i3_tri_chain_c0 i3_tri_chain_c1
    i3_tri_chain_c2 i3_tri_chain_c3
  hvert_surj := fun v ↦ beq_iff_eq.mp (forall_finBool_of_2 (by decide)
    i3_vert_surj_c0 i3_vert_surj_c1 v)
  htwin_inv := (twin_props_of_check i3Tri i3Twin i3_twin_all).1
  htwin_ne := (twin_props_of_check i3Tri i3Twin i3_twin_all).2.1
  htwin_src := (twin_props_of_check i3Tri i3Twin i3_twin_all).2.2.1
  htwin_dst := (twin_props_of_check i3Tri i3Twin i3_twin_all).2.2.2
  hgen_inv0 := i3_gen_inv.1
  hgen_inv1 := i3_gen_inv.2.1
  hgen_inv2 := i3_gen_inv.2.2
  hgen_equiv := gen_equiv_of_check i3VOrb i3VGrp i3GenActV i3OrbSpec
    (forall_finBool_of_4 (by decide) i3_gen_equiv_c0 i3_gen_equiv_c1
      i3_gen_equiv_c2 i3_gen_equiv_c3)
  hface_orb := face_orb_of_check i3Tri i3GenActV i3FaceOrb i3FaceGrp i3FacePerm i3FaceRep
    (forall_finBool_of_4 (by decide) i3_face_orb_c0 i3_face_orb_c1 i3_face_orb_c2 i3_face_orb_c3)
  hface_edge := face_edge_of_check i3Tri i3GenActV i3FaceRep i3FaceEdgeMap i3EdgeRep
    i3_face_edge_chk
  hedge_spec := edge_spec_of_check i3VOrb i3VGrp i3OrbSpec i3EdgeRep i3EdgeSpecs i3_edge_spec_chk
  haxis_orb := axis_orb_of_check (by decide : 2 ≤ 20) i3VOrb i3VGrp i3OrbSpec i3AxisVert
    i3_axis_orb_chk
  hxStar_axis_pos := i3_axis_pos
  hedge_interior := edge_interior_of_check i3EdgeRep i3VertGeo i3_vertGeo_mem i3_edge_interior_chk
  hface_support := fun fo ↦ by
    refine face_support_of_check i3Tri i3FaceRep i3VertGeo i3_vertGeo_mem i3FaceNormGeo fo ?_
    fin_cases fo
    · exact i3_face_support_0
    · exact i3_face_support_1
    · exact i3_face_support_2
    · exact i3_face_support_3
    · exact i3_face_support_4
    · exact i3_face_support_5
    · exact i3_face_support_6
    · exact i3_face_support_7
    · exact i3_face_support_8
    · exact i3_face_support_9
    · exact i3_face_support_10
    · exact i3_face_support_11
    · exact i3_face_support_12
    · exact i3_face_support_13
    · exact i3_face_support_14
  hface_acute := face_acute_of_check i3Tri i3FaceRep i3VertGeo i3_vertGeo_mem i3_face_acute_chk

/-- **Canonical $642$-vertex geodesic icosahedron $P_{\mathrm{can}}(I_3) \subset \mathbb{R}^3$**,
certified via $I_h$-equivariant Krawczyk interval arithmetic (`prop:canonical-I2-I3-interval`). -/
noncomputable def canonicalIcosahedronI3 : ConvexPolytope 3 :=
  i3Bundle.toPolytope

/-- Unit canonical midsphere (`c = 0`, `r_mid = 1`) for `canonicalIcosahedronI3`. -/
noncomputable def canonicalIcosahedronI3_midsphere : CanonicalMidsphere3 canonicalIcosahedronI3 :=
  i3Bundle.toMidsphere

-- tier: T1
/-- Strict interior edge-segment tangency for `canonicalIcosahedronI3_midsphere`. -/
theorem canonicalIcosahedronI3_hasEdgeSegmentTangency :
    canonicalIcosahedronI3_midsphere.HasEdgeSegmentTangency :=
  i3Bundle.hasEdgeSegmentTangency

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3` witness for `canonicalIcosahedronI3`. -/
noncomputable def canonicalIcosahedronI3_delaunay3 : IntrinsicDelaunay3 canonicalIcosahedronI3 :=
  i3Bundle.toIntrinsicDelaunay3

-- tier: T1
/-- Combinatorial, midsphere, strict acuteness, and Voronoi covering certification for
`canonicalIcosahedronI3` (`N_V = 642`, `|E| = 1920`, `n_F = 1280`,
`r_max / r_mid < π / 32 < π / 8`). -/
theorem canonicalIcosahedronI3_structure :
    let P := canonicalIcosahedronI3
    let C := canonicalIcosahedronI3_midsphere
    Fintype.card P.Vertex = 642 ∧
    P.oneSkeleton.edgeFinset.card = 1920 ∧
    Fintype.card P.Facet = 1280 ∧
    ((Fintype.card P.Vertex : ℤ) - P.oneSkeleton.edgeFinset.card + Fintype.card P.Facet = 2) ∧
    IsSimplicialPolytope P ∧
    C.HasEdgeSegmentTangency ∧
    C.c = 0 ∧ C.r_mid = 1 ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 32 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    Nonempty (IntrinsicDelaunay3 P) := by
  dsimp only
  obtain ⟨_, hcardV, hcardF, hsimp, _, _, _, _, _⟩ := i3Bundle.toSupportTriData3.facets_and_skeleton
  have h2E : 2 * canonicalIcosahedronI3.oneSkeleton.edgeFinset.card =
      3 * Fintype.card (Fin 1280) :=
    i3Bundle.toSupportTriData3.two_mul_edgeFinset_card
  have hcardE : canonicalIcosahedronI3.oneSkeleton.edgeFinset.card = 1920 := by
    simp only [Fintype.card_fin] at h2E; omega
  have hcardV' : Fintype.card canonicalIcosahedronI3.Vertex = 642 :=
    (hcardV : Fintype.card canonicalIcosahedronI3.Vertex = Fintype.card (Fin 642)).trans
      (Fintype.card_fin 642)
  have hcardF' : Fintype.card canonicalIcosahedronI3.Facet = 1280 :=
    (hcardF : Fintype.card canonicalIcosahedronI3.Facet = Fintype.card (Fin 1280)).trans
      (Fintype.card_fin 1280)
  have heuler : (Fintype.card canonicalIcosahedronI3.Vertex : ℤ) -
      canonicalIcosahedronI3.oneSkeleton.edgeFinset.card +
      Fintype.card canonicalIcosahedronI3.Facet = 2 := by
    rw [hcardV', hcardE, hcardF']; exact ico_I3_euler
  have hvor_le := voronoi_of_check i3Bundle i3VertGeo i3_vertGeo_mem i3ZHatInt
    (by decide : (0 : ℤ) < 9955) (by decide : (0 : ℤ) < 10000) (by decide : (9955 : ℤ) ≤ 10000)
    i3_voronoi_chk
  have hvor_lt32 : maxVoronoiRadius canonicalIcosahedronI3_midsphere /
      canonicalIcosahedronI3_midsphere.r_mid < Real.pi / 32 := by
    refine hvor_le.trans_lt ?_
    have hcos_lt : Real.cos (Real.pi / 32) < (9955 : ℝ) / 10000 := cos_pi_div_8_and_32_lt.2
    have hpi32_mem : Real.pi / 32 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos_mem : Real.cos (Real.pi / 32) ∈ Set.Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _
    have h99_mem : ((9955 : ℝ) / 10000) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hlt := Real.strictAntiOn_arccos hcos_mem h99_mem hcos_lt
    rwa [Real.arccos_cos hpi32_mem.1 hpi32_mem.2] at hlt
  have hvor_lt8 : maxVoronoiRadius canonicalIcosahedronI3_midsphere /
      canonicalIcosahedronI3_midsphere.r_mid < Real.pi / 8 :=
    hvor_lt32.trans (by linarith [Real.pi_pos])
  exact ⟨hcardV', hcardE, hcardF', heuler, hsimp, canonicalIcosahedronI3_hasEdgeSegmentTangency,
    rfl, rfl, fun F {u v w} hu hv hw huw hvw huv ↦ (i3Bundle.facets_acute F hu hv hw huw hvw huv).2,
    hvor_lt32, hvor_lt8, ⟨canonicalIcosahedronI3_delaunay3⟩⟩

-- tier: T1
private theorem i3_table2_orbits_chk :
    checkTable2Orbits 180 i3XHatInt i3OrbSpec ⟨9, by decide⟩ ⟨0, by decide⟩
      18563129322369004391 18563129322369004400
      18484676541386399081 18484676541386399093 = true := by decide

-- tier: T1
private theorem i3_table2_cos_chk :
    checkTable2CosMin 180 i3XHatInt i3OrbSpec i3VOrb i3VGrp i3Tri i3FaceRep
      ⟨0, by decide⟩ ⟨0, by decide⟩ 3104349629538099 3104349629538100 = true := by decide

-- tier: T1
private theorem i3_table2_angle_chk :
    checkAngleBoundsFromCos 3104349629538099 3104349629538100
      12551457591795356 12551457591795358 = true := by decide

-- tier: T2
/-- **Table 2 `< 10^{-14}` Certified Enclosures for $P_{\mathrm{can}}(I_3)$**:
certifies $R_{\mathrm{can}}, t_{\min}, t_{\max}, \tau$, and maximum facet interior angle
($\cos\theta$, radians, and degrees) to accuracy $< 10^{-14}$. -/
theorem canonicalIcosahedronI3_table2 :
    let P := canonicalIcosahedronI3
    let C := canonicalIcosahedronI3_midsphere
    (10031496682809062 / 10 ^ 16 : ℝ) ≤ C.canCircumradius ∧
      C.canCircumradius ≤ 10031496682809063 / 10 ^ 16 ∧
    (453466999146432 / 10 ^ 16 : ℝ) ≤ C.canTangentMin ∧
      C.canTangentMin ≤ 453466999146433 / 10 ^ 16 ∧
    (794308313697660 / 10 ^ 16 : ℝ) ≤ C.canTangentMax ∧
      C.canTangentMax ≤ 794308313697661 / 10 ^ 16 ∧
    (17516342207763677 / 10 ^ 16 : ℝ) ≤ C.canPackingDistortion ∧
      C.canPackingDistortion ≤ 17516342207763739 / 10 ^ 16 ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      (3104349629538099 / 10 ^ 16 : ℝ) ≤
        Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) ≤ 12551457591795358 / 10 ^ 16 ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) ≤
        719145546747310037 / 10 ^ 16) ∧
    (∃ (F : P.Facet) (u v w : P.Vertex),
      u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
      u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
      Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ≤
        3104349629538100 / 10 ^ 16 ∧
      (12551457591795356 / 10 ^ 16 : ℝ) ≤ InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) ∧
      (719145546747309922 / 10 ^ 16 : ℝ) ≤
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi)) := by
  dsimp only
  have horb := table2_orbits_of_check i3Bundle (rDen := 1000000000000000000000000000000)
    (by decide) i3XHatInt i3XStar_spec.1 ⟨9, by decide⟩ ⟨0, by decide⟩
    ⟨189, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
    (rMaxSqLo := 18563129322369004391) (rMaxSqHi := 18563129322369004400)
    (rMinSqLo := 18484676541386399081) (rMinSqHi := 18484676541386399093)
    (Rlo := 10031496682809062) (Rhi := 10031496682809063)
    (tMinLo := 453466999146432) (tMinHi := 453466999146433)
    (tMaxLo := 794308313697660) (tMaxHi := 794308313697661)
    (tauLo := 17516342207763677) (tauHi := 17516342207763739)
    i3_table2_orbits_chk (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨hcos_all, hcos_ex⟩ := table2_cosMin_of_check i3Bundle
    (rDen := 1000000000000000000000000000000) (by decide) i3XHatInt i3XStar_spec.1
    ⟨0, by decide⟩ ⟨0, by decide⟩ (cMinLo := 3104349629538099) (cMinHi := 3104349629538100)
    (by decide) (by decide) i3_table2_cos_chk
  have hang_fn : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi →
      (((3104349629538099 / 10 ^ 16 : ℝ) ≤ Real.cos θ) →
        θ ≤ 12551457591795358 / 10 ^ 16 ∧
        θ * (180 / Real.pi) ≤ 719145546747310037 / 10 ^ 16) ∧
      ((Real.cos θ ≤ 3104349629538100 / 10 ^ 16) →
        (12551457591795356 / 10 ^ 16 : ℝ) ≤ θ ∧
        (719145546747309922 / 10 ^ 16 : ℝ) ≤ θ * (180 / Real.pi)) := fun {θ} h0 hpi ↦ by
    simpa only [Int.cast_ofNat] using angle_bounds_from_cos_of_check h0 hpi
      (cMinLo := 3104349629538099) (cMinHi := 3104349629538100)
      (thLo := 12551457591795356) (thHi := 12551457591795358)
      (degLo := 719145546747309922) (degHi := 719145546747310037)
      i3_table2_angle_chk (by decide) (by decide)
  simp only [Int.cast_ofNat] at horb hcos_all hcos_ex
  refine ⟨horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1, horb.2.2.2.2.1, horb.2.2.2.2.2.1,
    horb.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro F u v w hu hv hw huw hvw huv
    have hc := hcos_all F hu hv hw huw hvw huv
    have ha := (hang_fn (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).1 hc
    exact ⟨hc, ha.1, ha.2⟩
  · obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, _, hc_hi⟩ := hcos_ex
    have ha := (hang_fn (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).2 hc_hi
    exact ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hc_hi, ha.1, ha.2⟩

/-! ### 11. Headline Manuscript Theorems (`prop:canonical-I2-I3-interval` & Remark 18) -/

-- tier: T2
/-- **Proposition `prop_canonical_I2_I3_interval` (`prop:canonical-I2-I3-interval` & Table 2,
`tab:canonical-ico-summary`)**:
complete kernel-verified Krawczyk interval certification of both $P_{\mathrm{can}}(I_2)$
($d_2 = 6$, $N_V = 162$, $|E| = 480$, $n_{\mathcal{F}} = 320$) and $P_{\mathrm{can}}(I_3)$
($d_3 = 20$, $N_V = 642$, $|E| = 1920$, $n_{\mathcal{F}} = 1280$), certifying:
1. strict Krawczyk residual and contraction bounds on
   $B_k := \hat{x}_k + [-10^{-30}, 10^{-30}]^{d_k}$
   yielding unique exact roots $x^*_k \in B_k$,
2. simplicial $3$-polytope face lattices with Euler characteristic $2$,
3. unit canonical midspheres (`c = 0`, `r_mid = 1`) with strict interior edge-segment tangency
   and vanishing tangency centroid $\sum_e p_e = 0$,
4. strict facet acuteness, Bobenko–Springborn `IntrinsicDelaunay3` witnesses, and spherical
   Voronoi covering radius `< π / 8` (and `< π / 32` for `I_3`), and
5. `< 10^{-14}` enclosures for $R_{\mathrm{can}}, t_{\min}, t_{\max}, \tau$, and maximum facet
   interior angle ($\cos\theta$, radians, and degrees) matching Table 2. -/
theorem prop_canonical_I2_I3_interval :
    let P2 := canonicalIcosahedronI2
    let C2 := canonicalIcosahedronI2_midsphere
    let P3 := canonicalIcosahedronI3
    let C3 := canonicalIcosahedronI3_midsphere
    let rBox : ℝ := 1 / (10 : ℝ) ^ 30
    -- (A) `P_can(I_2)` Krawczyk certification (`d_2 = 6`, `N_V = 162`, `|E| = 480`, `n_F = 320`):
    ((∀ i : Fin 6, |(i2AMat.mulVec (edgeSystemF i2EdgeSpecs i2XHat)) i| < 53 / 10 ^ 49) ∧
      (∀ x ∈ Metric.closedBall i2XHat rBox, ∀ i : Fin 6,
        ∑ j : Fin 6, |((1 : Matrix (Fin 6) (Fin 6) ℝ) -
          i2AMat * edgeSystemJ i2EdgeSpecs x) i j| < 41 / 10 ^ 28) ∧
      (∃! xStar : Fin 6 → ℝ,
        xStar ∈ Metric.closedBall i2XHat rBox ∧ edgeSystemF i2EdgeSpecs xStar = 0) ∧
      Fintype.card P2.Vertex = 162 ∧
      P2.oneSkeleton.edgeFinset.card = 480 ∧
      Fintype.card P2.Facet = 320 ∧
      ((Fintype.card P2.Vertex : ℤ) - P2.oneSkeleton.edgeFinset.card +
        Fintype.card P2.Facet = 2) ∧
      IsSimplicialPolytope P2 ∧
      C2.HasEdgeSegmentTangency ∧
      C2.c = 0 ∧ C2.r_mid = 1 ∧
      (∀ (F : P2.Facet) {u v w : P2.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ w → v ≠ w → u ≠ v →
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
      maxVoronoiRadius C2 / C2.r_mid < Real.pi / 8 ∧
      Nonempty (IntrinsicDelaunay3 P2) ∧
      -- Table 2 `< 10^{-14}` enclosures for `P_can(I_2)`:
      |C2.canCircumradius - 10124726877920862 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C2.canTangentMin - 1045831793783280 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C2.canTangentMax - 1584327728878449 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C2.canPackingDistortion - 15148972696146176 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      (∀ (F : P2.Facet) {u v w : P2.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ w → v ≠ w → u ≠ v →
        (3164929493949068 / 10 ^ 16 : ℝ) ≤
          Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) ≤
          715490346660801875 / 10 ^ 16) ∧
      (∃ (F : P2.Facet) (u v w : P2.Vertex),
        u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
        u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
        |Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) -
          3164929493949068 / 10 ^ 16| < 1 / 10 ^ 14 ∧
        |InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) -
          715490346660801788 / 10 ^ 16| < 1 / 10 ^ 14)) ∧
    -- (B) `P_can(I_3)` Krawczyk cert (`d_3 = 20`, `N_V = 642`, `|E| = 1920`, `n_F = 1280`):
    ((∀ i : Fin 20, |(i3AMat.mulVec (edgeSystemF i3EdgeSpecs i3XHat)) i| < 11 / 10 ^ 47) ∧
      (∀ x ∈ Metric.closedBall i3XHat rBox, ∀ i : Fin 20,
        ∑ j : Fin 20, |((1 : Matrix (Fin 20) (Fin 20) ℝ) -
          i3AMat * edgeSystemJ i3EdgeSpecs x) i j| < 12 / 10 ^ 26) ∧
      (∃! xStar : Fin 20 → ℝ,
        xStar ∈ Metric.closedBall i3XHat rBox ∧ edgeSystemF i3EdgeSpecs xStar = 0) ∧
      Fintype.card P3.Vertex = 642 ∧
      P3.oneSkeleton.edgeFinset.card = 1920 ∧
      Fintype.card P3.Facet = 1280 ∧
      ((Fintype.card P3.Vertex : ℤ) - P3.oneSkeleton.edgeFinset.card +
        Fintype.card P3.Facet = 2) ∧
      IsSimplicialPolytope P3 ∧
      C3.HasEdgeSegmentTangency ∧
      C3.c = 0 ∧ C3.r_mid = 1 ∧
      (∀ (F : P3.Facet) {u v w : P3.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ w → v ≠ w → u ≠ v →
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
      maxVoronoiRadius C3 / C3.r_mid < Real.pi / 32 ∧
      maxVoronoiRadius C3 / C3.r_mid < Real.pi / 8 ∧
      Nonempty (IntrinsicDelaunay3 P3) ∧
      -- Table 2 `< 10^{-14}` enclosures for `P_can(I_3)`:
      |C3.canCircumradius - 10031496682809062 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C3.canTangentMin - 453466999146432 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C3.canTangentMax - 794308313697660 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      |C3.canPackingDistortion - 17516342207763708 / 10 ^ 16| < 1 / 10 ^ 14 ∧
      (∀ (F : P3.Facet) {u v w : P3.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ w → v ≠ w → u ≠ v →
        (3104349629538099 / 10 ^ 16 : ℝ) ≤
          Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
        InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) ≤
          719145546747310037 / 10 ^ 16) ∧
      (∃ (F : P3.Facet) (u v w : P3.Vertex),
        u ∈ F.vertices ∧ v ∈ F.vertices ∧ w ∈ F.vertices ∧
        u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
        |Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) -
          3104349629538099 / 10 ^ 16| < 1 / 10 ^ 14 ∧
        |InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) * (180 / Real.pi) -
          719145546747309979 / 10 ^ 16| < 1 / 10 ^ 14)) := by
  dsimp only
  have hr_eq : (1 / (1000000000000000000000000000000 : ℝ)) = 1 / (10 : ℝ) ^ 30 := by norm_num
  obtain ⟨hk2_res, hk2_con, hk2_uniq⟩ := i2_krawczyk_cert
  obtain ⟨hk3_res, hk3_con, hk3_uniq⟩ := i3_krawczyk_cert
  rw [hr_eq] at hk2_con hk2_uniq hk3_con hk3_uniq
  have hs2 := canonicalIcosahedronI2_structure
  have ht2 := canonicalIcosahedronI2_table2
  have hs3 := canonicalIcosahedronI3_structure
  have ht3 := canonicalIcosahedronI3_table2
  constructor
  · refine ⟨fun i ↦ (hk2_res i).trans_lt (by norm_num),
      fun x hx i ↦ (hk2_con x hx i).trans_lt (by norm_num), hk2_uniq,
      hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1, hs2.2.2.2.2.2.1,
      hs2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1,
      hs2.2.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.2.2,
      abs_lt.mpr ⟨by linarith [ht2.1], by linarith [ht2.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht2.2.2.1], by linarith [ht2.2.2.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht2.2.2.2.2.1], by linarith [ht2.2.2.2.2.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht2.2.2.2.2.2.2.1], by linarith [ht2.2.2.2.2.2.2.2.1]⟩,
      fun F {u v w} hu hv hw huw hvw huv ↦
        ⟨(ht2.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv).1,
         (ht2.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv).2.2⟩, ?_⟩
    obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hcos_hi, _, hdeg_lo⟩ := ht2.2.2.2.2.2.2.2.2.2
    have hlow := ht2.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv
    exact ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv,
      abs_lt.mpr ⟨by linarith [hlow.1], by linarith [hcos_hi]⟩,
      abs_lt.mpr ⟨by linarith [hdeg_lo], by linarith [hlow.2.2]⟩⟩
  · refine ⟨fun i ↦ (hk3_res i).trans_lt (by norm_num),
      fun x hx i ↦ (hk3_con x hx i).trans_lt (by norm_num), hk3_uniq,
      hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2.1, hs3.2.2.2.2.1, hs3.2.2.2.2.2.1,
      hs3.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2.2.1,
      hs3.2.2.2.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2.2.2.2.2,
      abs_lt.mpr ⟨by linarith [ht3.1], by linarith [ht3.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht3.2.2.1], by linarith [ht3.2.2.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht3.2.2.2.2.1], by linarith [ht3.2.2.2.2.2.1]⟩,
      abs_lt.mpr ⟨by linarith [ht3.2.2.2.2.2.2.1], by linarith [ht3.2.2.2.2.2.2.2.1]⟩,
      fun F {u v w} hu hv hw huw hvw huv ↦
        ⟨(ht3.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv).1,
         (ht3.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv).2.2⟩, ?_⟩
    obtain ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv, hcos_hi, _, hdeg_lo⟩ := ht3.2.2.2.2.2.2.2.2.2
    have hlow := ht3.2.2.2.2.2.2.2.2.1 F hu hv hw huw hvw huv
    exact ⟨F, u, v, w, hu, hv, hw, huw, hvw, huv,
      abs_lt.mpr ⟨by linarith [hlow.1], by linarith [hcos_hi]⟩,
      abs_lt.mpr ⟨by linarith [hdeg_lo], by linarith [hlow.2.2]⟩⟩

-- tier: T1
/-- Exact formula `canonicalIcosahedronI1_midsphere.canPackingDistortion = canI1TanW / canI1TanU`
together with certified decimal bracket `13311 / 10000 < τ(I_1) < 13312 / 10000`. -/
theorem canonicalIcosahedronI1_canPackingDistortion_bounds :
    canonicalIcosahedronI1_midsphere.canPackingDistortion = canI1TanW / canI1TanU ∧
    (13311 / 10000 : ℝ) < canonicalIcosahedronI1_midsphere.canPackingDistortion ∧
    canonicalIcosahedronI1_midsphere.canPackingDistortion < 13312 / 10000 := by
  set C := canonicalIcosahedronI1_midsphere
  have hverts := canonicalIcosahedronI1_structure.2.2.1
  have htan := canonicalIcosahedronI1_conditioning_and_voronoi.2.1
  have htrig := canI1_trig_and_radical_props
  have hphi_inv : goldenRatioPhi⁻¹ = (Real.sqrt 5 - 1) / 2 := htrig.1.2.2
  have htU_pos : 0 < canI1TanU := htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_lt_tW : canI1TanU < canI1TanW := htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let i0 : Fin 12 := 0
  obtain ⟨t0⟩ := icosahedronMesh0.instNonemptyTri
  let e0 : icosahedronMesh0.EdgeCanon := icosahedronMesh0.toEdgeCanon (t0, (0 : Fin 3))
  have hvU_mem : canI1Pos (Sum.inl i0) ∈ canonicalIcosahedronI1.vertices := by
    rw [hverts]; exact ⟨Sum.inl i0, rfl⟩
  have hvW_mem : canI1Pos (Sum.inr e0) ∈ canonicalIcosahedronI1.vertices := by
    rw [hverts]; exact ⟨Sum.inr e0, rfl⟩
  let u0 : canonicalIcosahedronI1.Vertex := ⟨canI1Pos (Sum.inl i0), hvU_mem⟩
  let w0 : canonicalIcosahedronI1.Vertex := ⟨canI1Pos (Sum.inr e0), hvW_mem⟩
  have hu0_tan : C.canTangentLen u0 = canI1TanU := (htan u0).1 ⟨i0, rfl⟩
  have hw0_tan : C.canTangentLen w0 = canI1TanW := (htan w0).2 ⟨e0, rfl⟩
  have hall_bnd : ∀ v : canonicalIcosahedronI1.Vertex,
      canI1TanU ≤ C.canTangentLen v ∧ C.canTangentLen v ≤ canI1TanW := fun v ↦ by
    have hv : v.1 ∈ Set.range canI1Pos := hverts ▸ v.2
    obtain ⟨w, hw⟩ := hv
    rcases w with i | e
    · have h := (htan v).1 ⟨i, hw.symm⟩; rw [h]; exact ⟨le_rfl, htU_lt_tW.le⟩
    · have h := (htan v).2 ⟨e, hw.symm⟩; rw [h]; exact ⟨htU_lt_tW.le, le_rfl⟩
  have htmin_eq : C.canTangentMin = canI1TanU := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le C.canTangentLen (Finset.mem_univ u0)).trans_eq hu0_tan
    · unfold CanonicalMidsphere3.canTangentMin
      rw [Finset.le_inf'_iff]; exact fun v _ ↦ (hall_bnd v).1
  have htmax_eq : C.canTangentMax = canI1TanW := by
    refine le_antisymm ?_ ?_
    · unfold CanonicalMidsphere3.canTangentMax
      rw [Finset.sup'_le_iff]; exact fun v _ ↦ (hall_bnd v).2
    · exact hw0_tan.symm.le.trans (Finset.le_sup' C.canTangentLen (Finset.mem_univ w0))
  have htau_eq : C.canPackingDistortion = canI1TanW / canI1TanU := by
    unfold CanonicalMidsphere3.canPackingDistortion; rw [htmax_eq, htmin_eq]
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_lo : (22360679 / 10000000 : ℝ) < Real.sqrt 5 :=
    (sq_lt_sq₀ (by norm_num) hsq5_pos.le).mp (by rw [hsq5_sq]; norm_num)
  have hsq5_hi : Real.sqrt 5 < 22360680 / 10000000 :=
    (sq_lt_sq₀ hsq5_pos.le (by norm_num)).mp (by rw [hsq5_sq]; norm_num)
  have htW_pos : 0 < canI1TanW := htU_pos.trans htU_lt_tW
  have htW_sq : canI1TanW ^ 2 = 1 - 2 / Real.sqrt 5 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one hsq5_pos]; linarith)
  have h2_lo : (2 : ℝ) / (22360680 / 10000000) < 2 / Real.sqrt 5 :=
    div_lt_div_of_pos_left two_pos hsq5_pos hsq5_hi
  have h2_hi : 2 / Real.sqrt 5 < (2 : ℝ) / (22360679 / 10000000) :=
    div_lt_div_of_pos_left two_pos (by norm_num) hsq5_lo
  have htW_lo : (3249196 / 10000000 : ℝ) < canI1TanW :=
    (sq_lt_sq₀ (by norm_num) htW_pos.le).mp (by rw [htW_sq]; linarith)
  have htW_hi : canI1TanW < 3249198 / 10000000 :=
    (sq_lt_sq₀ htW_pos.le (by norm_num)).mp (by rw [htW_sq]; linarith)
  have hpinv_lo : (6180339 / 10000000 : ℝ) < goldenRatioPhi⁻¹ := by rw [hphi_inv]; linarith
  have hpinv_hi : goldenRatioPhi⁻¹ < 6180340 / 10000000 := by rw [hphi_inv]; linarith
  have hden_pos : 0 < 1 + goldenRatioPhi⁻¹ * canI1TanW := by positivity
  have hmul_lo : (6180339 / 10000000 : ℝ) * (3249196 / 10000000) <
      goldenRatioPhi⁻¹ * canI1TanW :=
    mul_lt_mul'' hpinv_lo htW_lo (by norm_num) (by norm_num)
  have hmul_hi : goldenRatioPhi⁻¹ * canI1TanW <
      (6180340 / 10000000 : ℝ) * (3249198 / 10000000) :=
    mul_lt_mul'' hpinv_hi htW_hi (by positivity) htW_pos.le
  have htU_lo : (244096 / 1000000 : ℝ) < canI1TanU := by
    dsimp [canI1TanU]; rw [lt_div_iff₀ hden_pos]; linarith [hpinv_lo, htW_hi, hmul_hi]
  have htU_hi : canI1TanU < 244098 / 1000000 := by
    dsimp [canI1TanU]; rw [div_lt_iff₀ hden_pos]; linarith [hpinv_hi, htW_lo, hmul_lo]
  refine ⟨htau_eq, ?_, ?_⟩
  · rw [htau_eq, lt_div_iff₀ htU_pos]; linarith [htW_lo, htU_hi]
  · rw [htau_eq, div_lt_iff₀ htU_pos]; linarith [htW_hi, htU_lo]

-- tier: T2
/-- **Remark `rem_icosahedron_conformal_cone` (`rem:icosahedron-conformal-cone`)**:
certifies the conformal cone distortion ratios along the canonical geodesic icosahedra
$P_{\mathrm{can}}(I_1), P_{\mathrm{can}}(I_2), P_{\mathrm{can}}(I_3)$:
`τ(I_2) / τ(I_1) ∈ (1.137, 1.139)` (`≈ 1.138`),
`τ(I_3) / τ(I_2) ∈ (1.155, 1.157)` (`≈ 1.156`),
sitting alongside `2^(1/5) ∈ (1.148, 1.150)` (`≈ 1.149`). -/
theorem rem_icosahedron_conformal_cone :
    let τ1 := canonicalIcosahedronI1_midsphere.canPackingDistortion
    let τ2 := canonicalIcosahedronI2_midsphere.canPackingDistortion
    let τ3 := canonicalIcosahedronI3_midsphere.canPackingDistortion
    (1137 / 1000 : ℝ) < τ2 / τ1 ∧ τ2 / τ1 < 1139 / 1000 ∧
    (1155 / 1000 : ℝ) < τ3 / τ2 ∧ τ3 / τ2 < 1157 / 1000 ∧
    (1148 / 1000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 5) ∧
      (2 : ℝ) ^ ((1 : ℝ) / 5) < 1150 / 1000 := by
  dsimp only
  obtain ⟨_, hτ1_lo, hτ1_hi⟩ := canonicalIcosahedronI1_canPackingDistortion_bounds
  have hτ2_lo := canonicalIcosahedronI2_table2.2.2.2.2.2.2.1
  have hτ2_hi := canonicalIcosahedronI2_table2.2.2.2.2.2.2.2.1
  have hτ3_lo := canonicalIcosahedronI3_table2.2.2.2.2.2.2.1
  have hτ3_hi := canonicalIcosahedronI3_table2.2.2.2.2.2.2.2.1
  have hτ1_pos : 0 < canonicalIcosahedronI1_midsphere.canPackingDistortion := by linarith
  have hτ2_pos : 0 < canonicalIcosahedronI2_midsphere.canPackingDistortion := by linarith
  obtain ⟨h5_lo, h5_hi⟩ := rem18_two_fifth_pow_bounds
  have hrpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg zero_le_two _
  have hrpow_5 : ((2 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h2_lo : (1148 / 1000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 5) := by
    by_contra hge; push Not at hge
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) ≤ (1148 / 1000 : ℝ) ^ (5 : ℕ) :=
      pow_le_pow_left₀ hrpow_pos hge 5
    linarith
  have h2_hi : (2 : ℝ) ^ ((1 : ℝ) / 5) < 1150 / 1000 := by
    by_contra hle; push Not at hle
    have hpow : (1150 / 1000 : ℝ) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hle 5
    linarith
  refine ⟨?_, ?_, ?_, ?_, h2_lo, h2_hi⟩
  · rw [lt_div_iff₀ hτ1_pos]; nlinarith
  · rw [div_lt_iff₀ hτ1_pos]; nlinarith
  · rw [lt_div_iff₀ hτ2_pos]; nlinarith
  · rw [div_lt_iff₀ hτ2_pos]; nlinarith

-- tier: T2
/-- Concrete instantiation of Corollary 17 (`cor_pos_roughBS_consequences`) on the $162$-vertex
Krawczyk-certified canonical geodesic icosahedron `canonicalIcosahedronI2_midsphere`
(`r_max / r_mid < π / 8`, `h₀ < π r_mid`, `h_s < π r_mid`). -/
theorem canonicalIcosahedronI2_pos_roughBS_consequences :
    let P := canonicalIcosahedronI2
    let C := canonicalIcosahedronI2_midsphere
    let M_V := canonicalProbSkeletonSphereSpace C
    let h₀ := 4 * maxVoronoiRadius C
    let h_s := Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C)
    Fintype.card P.Vertex = 162 ∧
    C.r_mid = 1 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    h₀ < Real.pi * C.r_mid ∧
    h_s < Real.pi * C.r_mid ∧
    (∀ (ν : MeasureTheory.Measure (canonicalProbVoronoiDiscretization C).NetCarrier)
      [MeasureTheory.IsProbabilityMeasure ν],
      perturbedWassersteinPlus h₀ ν M_V.reference ≤
        C.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
    (∀ {r : ℝ}, 2 * C.r_mid * Real.sqrt (2 * Real.log 2) + 16 * maxVoronoiRadius C ≤ r →
      roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * C.r_mid ^ 2))) ∧
    Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
      Real.pi * C.r_mid + h_s := by
  dsimp only
  obtain ⟨hV, _, _, _, _, _, _, hrmid, _, hvor8, _⟩ := canonicalIcosahedronI2_structure
  have hcor := cor_pos_roughBS_consequences canonicalIcosahedronI2 canonicalIcosahedronI2_midsphere
  have hrmax_lt : maxVoronoiRadius canonicalIcosahedronI2_midsphere < Real.pi / 8 := by
    have h := hvor8; rw [hrmid, div_one] at h; exact h
  have hh0_lt : 4 * maxVoronoiRadius canonicalIcosahedronI2_midsphere <
      Real.pi * canonicalIcosahedronI2_midsphere.r_mid := by
    rw [hrmid, mul_one]; linarith [Real.pi_pos]
  have hhs_lt : Real.sqrt (8 * Real.pi * canonicalIcosahedronI2_midsphere.r_mid *
      maxVoronoiRadius canonicalIcosahedronI2_midsphere) <
      Real.pi * canonicalIcosahedronI2_midsphere.r_mid := by
    have hrmax_nn : 0 ≤ maxVoronoiRadius canonicalIcosahedronI2_midsphere :=
      (maxVoronoiRadius_pos canonicalIcosahedronI2_midsphere).le
    rw [hrmid, mul_one, mul_one]
    conv_rhs => rw [← Real.sqrt_sq Real.pi_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith [Real.pi_pos, hrmax_lt]
  exact ⟨hV, hrmid, hvor8, hh0_lt, hhs_lt,
    fun ν _ ↦ hcor.1 le_rfl ν, hcor.2.1.2.1, hcor.2.2.2.2.1⟩

-- tier: T2
/-- Concrete instantiation of Corollary 17 (`cor_pos_roughBS_consequences`) on the $642$-vertex
Krawczyk-certified canonical geodesic icosahedron `canonicalIcosahedronI3_midsphere`
(`r_max / r_mid < π / 32 < π / 8`, `h₀ < π r_mid`, `h_s / (π r_mid) < 1 / 2`). -/
theorem canonicalIcosahedronI3_pos_roughBS_consequences :
    let P := canonicalIcosahedronI3
    let C := canonicalIcosahedronI3_midsphere
    let M_V := canonicalProbSkeletonSphereSpace C
    let h₀ := 4 * maxVoronoiRadius C
    let h_s := Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C)
    Fintype.card P.Vertex = 642 ∧
    C.r_mid = 1 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 32 ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    h₀ < Real.pi * C.r_mid ∧
    h_s / (Real.pi * C.r_mid) < 1 / 2 ∧
    h_s < Real.pi * C.r_mid ∧
    (∀ (ν : MeasureTheory.Measure (canonicalProbVoronoiDiscretization C).NetCarrier)
      [MeasureTheory.IsProbabilityMeasure ν],
      perturbedWassersteinPlus h₀ ν M_V.reference ≤
        C.r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
    (∀ {r : ℝ}, 2 * C.r_mid * Real.sqrt (2 * Real.log 2) + 16 * maxVoronoiRadius C ≤ r →
      roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * C.r_mid ^ 2))) ∧
    Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
      Real.pi * C.r_mid + h_s := by
  dsimp only
  obtain ⟨hV, _, _, _, _, _, _, hrmid, _, hvor32, hvor8, _⟩ := canonicalIcosahedronI3_structure
  have hcor := cor_pos_roughBS_consequences canonicalIcosahedronI3 canonicalIcosahedronI3_midsphere
  have hhs_half : Real.sqrt (8 * Real.pi * canonicalIcosahedronI3_midsphere.r_mid *
      maxVoronoiRadius canonicalIcosahedronI3_midsphere) /
      (Real.pi * canonicalIcosahedronI3_midsphere.r_mid) < 1 / 2 :=
    hcor.2.1.2.2.2.1 hvor32
  have hh0_lt : 4 * maxVoronoiRadius canonicalIcosahedronI3_midsphere <
      Real.pi * canonicalIcosahedronI3_midsphere.r_mid := by
    have h := hvor8; rw [hrmid, div_one] at h
    rw [hrmid, mul_one]; linarith [Real.pi_pos]
  have hhs_lt : Real.sqrt (8 * Real.pi * canonicalIcosahedronI3_midsphere.r_mid *
      maxVoronoiRadius canonicalIcosahedronI3_midsphere) <
      Real.pi * canonicalIcosahedronI3_midsphere.r_mid := by
    have hpi_pos : 0 < Real.pi * canonicalIcosahedronI3_midsphere.r_mid :=
      mul_pos Real.pi_pos canonicalIcosahedronI3_midsphere.r_mid_pos
    have h1 := (div_lt_iff₀ hpi_pos).mp hhs_half
    linarith
  exact ⟨hV, hrmid, hvor32, hvor8, hh0_lt, hhs_half, hhs_lt,
    fun ν _ ↦ hcor.1 le_rfl ν, hcor.2.1.2.1, hcor.2.2.2.2.1⟩

end RoughRicciPolytopes

end
