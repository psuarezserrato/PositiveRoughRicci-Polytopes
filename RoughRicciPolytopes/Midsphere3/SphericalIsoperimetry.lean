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

public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
public import TauCeti.Topology.Schoenflies.Components
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# Unconditional Spherical Isoperimetric Inequality for Simple Geodesic Polygons

This module proves **`spherical_isoperimetric_polygon`** unconditionally on the unit $2$-sphere
$S^2(0, 1) = \text{`RoundSphere 2 (0 : Euc 3) 1`}$ with zero external geometric measure theory
axioms: for every simple closed spherical geodesic polygon $\Gamma \subset S^2(0, 1)$ of spherical
perimeter $L$ and either open Jordan component $\Omega$ of $S^2(0, 1) \setminus \Gamma$ with
spherical surface area $A := \mathcal{H}^2(\Omega) \le 2\pi$,
$$A\,(4\pi - A) \le L^2.$$

## Proof Architecture

1. **Simple Geodesic Polygons & Jordan–Brouwer Separation**:
   piecewise constant-speed arclength parametrization of $\Gamma$ yields a continuous injection
   $S^1 \hookrightarrow S^2$, so `TauCeti.exists_connectedComponentIn_compl_range_sphere_eq_union`
   splits $S^2 \setminus \Gamma$ into exactly two disjoint open connected components $\Omega^\pm$
   whose areas sum to $4\pi$.
2. **Spherical Lune Area & Girard's Theorem**:
   using the Lambert azimuthal equal-area chart (`normDet = 1`) and `Real.polarCoord`, every open
   spherical lune of angle $\alpha \in (0, \pi)$ has `roundSphereMeasure 2 0 1` equal to $2\alpha$.
   The 8-sign indicator identity yields Girard's theorem for spherical triangles and hence for
   every strictly hemispherical convex spherical polygon:
   $\operatorname{Area}(K) = 2\pi - \sum_{i} \psi_i$.
3. **Hemisphere Containment & 2-Opt Convex Hull Reduction ($L < 2\pi$)**:
   bisecting $\Gamma$ at arclength $0$ and $L / 2$ yields $m = (p + q) / \|p + q\|$ with
   $\langle x, m \rangle > 0$ on $\Gamma$ and $\Omega \subset H_m$. Gnomonic projection reduces to
   the spherical convex hull $K \subset H_m$, with $A \le \operatorname{Area}(K) < 2\pi$ and
   $\operatorname{Per}(K) \le L$ (by finite-permutation minimum tour / 2-opt uncrossing).
4. **Bol–Fiala Inner Parallel Flow (`bol_fiala_isoperimetric`)**:
   by strong induction on the number of active caps $m \ge 2$ of
   $K_{-t} = \bigcap_{i} \{\langle x, n_i \rangle \ge \sin t\}$, on each merger-free interval
   $[t_0, t_1]$ the closed-form perimeter $L(t)$ and area $A(t) = 2\pi - \sum_i \psi_i(t) -
   L(t)\tan t$ satisfy $A'(t) = -L(t)$ and $L'(t) = -L(t)\tan t - \sum_i 2\tan(\psi_i(t)/2)
   \le -(2\pi - A(t))$, so $F(t) = L(t)^2 - A(t)(4\pi - A(t))$ has $F'(t) \le 0$ and
   $F(r_{\mathrm{in}}) = 0$, proving $F(0) \ge 0$.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 0. Tracked Tier-`T0` Algebraic & Cross-Product Helpers -/

-- tier: T0
theorem sph_isoperim_ge_two_pi {A L : ℝ} (hL : 2 * Real.pi ≤ L) :
    A * (4 * Real.pi - A) ≤ L ^ 2 := by
  have hid : A * (4 * Real.pi - A) = 4 * Real.pi ^ 2 - (2 * Real.pi - A) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * Real.pi - A), Real.pi_pos]

-- tier: T0
theorem sph_isoperim_area_mono {A₁ A₂ : ℝ} (h1 : A₁ ≤ A₂) (h2 : A₂ ≤ 2 * Real.pi) :
    A₁ * (4 * Real.pi - A₁) ≤ A₂ * (4 * Real.pi - A₂) := by
  have hid : A₂ * (4 * Real.pi - A₂) - A₁ * (4 * Real.pi - A₁) =
      (A₂ - A₁) * (4 * Real.pi - A₁ - A₂) := by ring
  nlinarith

-- tier: T0
theorem sph_bol_fiala_deriv_nonpos {L A dL : ℝ} (hL : 0 ≤ L) (hdL : dL ≤ -(2 * Real.pi - A)) :
    2 * L * dL - (4 * Real.pi - 2 * A) * (-L) ≤ 0 := by
  nlinarith

-- tier: T0
theorem sph_cross3_lagrange_id (a0 a1 a2 b0 b1 b2 : ℝ) :
    (a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) -
        (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 := by
  ring

-- tier: T0
theorem sph_cross3_bac_cab_coords (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    (a1 * (b0 * c1 - b1 * c0) - a2 * (b2 * c0 - b0 * c2) =
        (a0 * c0 + a1 * c1 + a2 * c2) * b0 - (a0 * b0 + a1 * b1 + a2 * b2) * c0) ∧
    (a2 * (b1 * c2 - b2 * c1) - a0 * (b0 * c1 - b1 * c0) =
        (a0 * c0 + a1 * c1 + a2 * c2) * b1 - (a0 * b0 + a1 * b1 + a2 * b2) * c1) ∧
    (a0 * (b2 * c0 - b0 * c2) - a1 * (b1 * c2 - b2 * c1) =
        (a0 * c0 + a1 * c1 + a2 * c2) * b2 - (a0 * b0 + a1 * b1 + a2 * b2) * c2) := by
  refine ⟨by ring, by ring, by ring⟩

-- tier: T0
theorem sph_bol_fiala_vertex_norm_alg {a s : ℝ} (ha : -1 < a) :
    (s / (1 + a)) ^ 2 * (2 + 2 * a) + (1 - 2 * s ^ 2 / (1 + a)) = 1 := by
  have h1a : 1 + a ≠ 0 := by linarith
  field_simp [h1a]
  ring

/-! ### 1. 3D Cross Product & Cyclic Fin Helpers -/

-- tier: T1
theorem norm_cross3_sq (u v : Euc 3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hexp : ∀ a b : Euc 3,
      ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := fun a b ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hns : ∀ a : Euc 3,
      ‖a‖ ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hexp]; ring
  rw [hns (cross3 u v), hns u, hns v, hexp u v]
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact sph_cross3_lagrange_id _ _ _ _ _ _

-- tier: T1
theorem cross3_cross3 (a b c : Euc 3) :
    cross3 a (cross3 b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  have hexp : ∀ x y : Euc 3,
      ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have h := sph_cross3_bac_cab_coords (a.ofLp 0) (a.ofLp 1) (a.ofLp 2)
    (b.ofLp 0) (b.ofLp 1) (b.ofLp 2) (c.ofLp 0) (c.ofLp 1) (c.ofLp 2)
  ext i
  rw [hexp a c, hexp a b]
  fin_cases i
  · simpa [cross3] using h.1
  · simpa [cross3] using h.2.1
  · simpa [cross3] using h.2.2

-- tier: T1
theorem inner_cross3_cross3 (a b c d : Euc 3) :
    ⟪cross3 a b, cross3 c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  have h1 := (cross3_cramer_and_wallJump a b (cross3 c d) 0).2.2.2.1
  rw [← h1, cross3_cross3, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm c a, real_inner_comm d a]
  ring

-- tier: T1
theorem cross3_smul_left (r : ℝ) (u v : Euc 3) : cross3 (r • u) v = r • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_smul_right (r : ℝ) (u v : Euc 3) : cross3 u (r • v) = r • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_add_left (u₁ u₂ v : Euc 3) : cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_add_right (u v₁ v₂ : Euc 3) : cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_neg_left (u v : Euc 3) : cross3 (-u) v = -cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_neg_right (u v : Euc 3) : cross3 u (-v) = -cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
theorem cross3_self (u : Euc 3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

/-- Cyclic successor `(i + 1) % m` on `Fin m` (`0 < m`). -/
def cycNextFin {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- Cyclic predecessor `(i + m - 1) % m` on `Fin m` (`0 < m`). -/
def cycPrevFin {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩

-- tier: T1
theorem cycNextFin_cycPrevFin {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycNextFin hm (cycPrevFin hm i) = i ∧ cycPrevFin hm (cycNextFin hm i) = i := by
  have hi := i.2
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp [cycNextFin, cycPrevFin]
  · rcases eq_or_ne i.1 0 with h0 | h0
    · have h1 : (i.1 + m - 1) % m = m - 1 := by
        rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
    · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
        rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]
  · rcases lt_or_ge (i.1 + 1) m with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + m - 1 = i.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have him : i.1 + 1 = m := by omega
      rw [him, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- Cyclic shift bijection `Fin m ≃ Fin m` sending `i` to `cycNextFin hm i`. -/
def cycNextEquiv {m : ℕ} (hm : 0 < m) : Fin m ≃ Fin m where
  toFun := cycNextFin hm
  invFun := cycPrevFin hm
  left_inv i := (cycNextFin_cycPrevFin hm i).2
  right_inv i := (cycNextFin_cycPrevFin hm i).1

-- tier: T1
/-- Orthonormal completion of a unit vector `v : Euc 3` into a right-handed basis `(e₁, e₂, v)`
with `cross3 e₁ e₂ = v`. -/
theorem exists_orthonormal_right_basis {v : Euc 3} (hv : ‖v‖ = 1) :
    ∃ e₁ e₂ : Euc 3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, v⟫ = 0 ∧ ⟪e₂, v⟫ = 0 ∧
      cross3 e₁ e₂ = v ∧ cross3 e₂ v = e₁ ∧ cross3 v e₁ = e₂ := by
  have hv_ne : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv; exact zero_ne_one hv
  set W := (ℝ ∙ v)ᗮ
  have hdim_W : Module.finrank ℝ W = 2 := by
    have h1 := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at h1
    change 1 + Module.finrank ℝ W = 3 at h1
    omega
  let bW := stdOrthonormalBasis ℝ W
  let e₁ : Euc 3 := (bW ⟨0, by omega⟩ : Euc 3)
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖(bW ⟨0, by omega⟩ : W)‖ = 1
    exact bW.orthonormal.1 _
  have he₁v : ⟪e₁, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW _).2
  let e₂ : Euc 3 := cross3 v e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      dsimp [e₂]; rw [norm_cross3_sq, hv, he₁_norm, real_inner_comm e₁ v, he₁v]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₂])
  have he₂v : ⟪e₂, v⟫ = 0 := (cross3_cramer_and_wallJump v e₁ 0 0).1
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]; exact (cross3_cramer_and_wallJump v e₁ 0 0).2.1
  have hc12 : cross3 e₁ e₂ = v := by
    dsimp [e₂]
    rw [cross3_cross3, real_inner_self_eq_norm_sq, he₁_norm, he₁v]
    simp
  have hc2v : cross3 e₂ v = e₁ := by
    dsimp [e₂]
    have hanti : cross3 (cross3 v e₁) v = -cross3 v (cross3 v e₁) :=
      (cross3_cramer_and_wallJump v (cross3 v e₁) 0 0).2.2.1
    rw [hanti, cross3_cross3, real_inner_comm e₁ v, he₁v, real_inner_self_eq_norm_sq, hv]
    simp
  exact ⟨e₁, e₂, he₁_norm, he₂_norm, he₁₂, he₁v, he₂v, hc12, hc2v, rfl⟩

-- tier: T1
/-- Orthonormal basis decomposition of any `x : Euc 3` in a right-handed frame `(e₁, e₂, v)`. -/
theorem euc3_orthonormal_decomp {e₁ e₂ v : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hv : ‖v‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1v : ⟪e₁, v⟫ = 0) (h2v : ⟪e₂, v⟫ = 0) (x : Euc 3) :
    x = ⟪x, e₁⟫ • e₁ + ⟪x, e₂⟫ • e₂ + ⟪x, v⟫ • v := by
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have hv1 : ⟪v, e₁⟫ = 0 := (real_inner_comm e₁ v).trans h1v
  have hv2 : ⟪v, e₂⟫ = 0 := (real_inner_comm e₂ v).trans h2v
  have hli : LinearIndependent ℝ ![e₁, e₂, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg; dsimp at hg
    have h0 : g 0 = 0 := by
      have := congrArg (⟪·, e₁⟫) hg
      simpa [inner_add_left, real_inner_smul_left, h1, h21, hv1] using this
    have h1' : g 1 = 0 := by
      have := congrArg (⟪·, e₂⟫) hg
      simpa [inner_add_left, real_inner_smul_left, h2, h12, hv2] using this
    have h2' : g 2 = 0 := by
      have := congrArg (⟪·, v⟫) hg
      simpa [inner_add_left, real_inner_smul_left, hv, h1v, h2v] using this
    fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range ![e₁, e₂, v]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
  set d := x - (⟪x, e₁⟫ • e₁ + ⟪x, e₂⟫ • e₂ + ⟪x, v⟫ • v)
  have hd_orth : ∀ w ∈ (⊤ : Submodule ℝ (Euc 3)), ⟪d, w⟫ = 0 := by
    rw [← hspan]
    intro w hw
    refine Submodule.span_induction (fun q hq ↦ ?_) (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    obtain ⟨i, rfl⟩ := hq
    fin_cases i <;>
      simp [d, inner_sub_left, inner_add_left, real_inner_smul_left,
        h1, h2, hv, h12, h1v, h2v, h21, hv1, hv2]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd_orth d trivial))

/-! ### 2. Spherical Geodesic Segments, Simple Geodesic Polygons & Jordan Separation -/

/-- Unit-sphere point constructor from a nonzero vector `x : Euc 3`. -/
def mkUnitSphere (x : Euc 3) (hx : ‖x‖ = 1) : RoundSphere 2 (0 : Euc 3) 1 :=
  RoundSphere.ofSphere ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩

@[simp]
theorem coeEuc_mkUnitSphere (x : Euc 3) (hx : ‖x‖ = 1) :
    (mkUnitSphere x hx).coeEuc = x := rfl

-- tier: T1
theorem norm_coeEuc_unitSphere (x : RoundSphere 2 (0 : Euc 3) 1) : ‖x.coeEuc‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.toSphere.2

-- tier: T1
theorem dist_unitSphere_eq_arccos (x y : RoundSphere 2 (0 : Euc 3) 1) :
    dist x y = Real.arccos ⟪x.coeEuc, y.coeEuc⟫ := by
  rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul, InnerProductGeometry.angle]
  have hx : ‖x.val - 0‖ = 1 := by
    rw [sub_zero]; exact norm_coeEuc_unitSphere x
  have hy : ‖y.val - 0‖ = 1 := by
    rw [sub_zero]; exact norm_coeEuc_unitSphere y
  rw [hx, hy, mul_one, div_one, sub_zero, sub_zero]
  rfl

-- tier: T1
theorem cos_dist_unitSphere (x y : RoundSphere 2 (0 : Euc 3) 1) :
    Real.cos (dist x y) = ⟪x.coeEuc, y.coeEuc⟫ := by
  rw [dist_unitSphere_eq_arccos, Real.cos_arccos]
  · have h := (abs_le.mp (abs_real_inner_le_norm x.coeEuc y.coeEuc)).1
    rw [norm_coeEuc_unitSphere x, norm_coeEuc_unitSphere y, mul_one] at h; exact h
  · have h := (abs_le.mp (abs_real_inner_le_norm x.coeEuc y.coeEuc)).2
    rw [norm_coeEuc_unitSphere x, norm_coeEuc_unitSphere y, mul_one] at h; exact h

-- tier: T1
theorem dist_unitSphere_lt_pi_iff (x y : RoundSphere 2 (0 : Euc 3) 1) :
    dist x y < Real.pi ↔ -1 < ⟪x.coeEuc, y.coeEuc⟫ := by
  rw [dist_unitSphere_eq_arccos, Real.arccos_lt_pi]

-- tier: T1
theorem dist_unitSphere_pos_iff (x y : RoundSphere 2 (0 : Euc 3) 1) :
    0 < dist x y ↔ ⟪x.coeEuc, y.coeEuc⟫ < 1 := by
  rw [dist_unitSphere_eq_arccos, Real.arccos_pos]

/-- Minimizing great-circle geodesic segment `[a, b]` on `RoundSphere 2 0 1`: all unit-sphere
points lying on positive rays through the Euclidean segment `[(1 - t) a + t b]`, `t ∈ [0, 1]`. -/
def sphereGeodSeg (a b : RoundSphere 2 (0 : Euc 3) 1) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
    x.coeEuc = c • ((1 - t) • a.coeEuc + t • b.coeEuc)}

-- tier: T1
theorem left_mem_sphereGeodSeg (a b : RoundSphere 2 (0 : Euc 3) 1) : a ∈ sphereGeodSeg a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, by simp⟩

-- tier: T1
theorem right_mem_sphereGeodSeg (a b : RoundSphere 2 (0 : Euc 3) 1) : b ∈ sphereGeodSeg a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, 1, one_pos, by simp⟩

-- tier: T1
theorem sphereGeodSeg_symm (a b : RoundSphere 2 (0 : Euc 3) 1) :
    sphereGeodSeg a b = sphereGeodSeg b a := by
  ext x; simp only [sphereGeodSeg, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, c, hc, hx⟩ <;>
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, c, hc, by rw [hx]; congr 1; module⟩

/-- Constant-speed arclength geodesic from `a` to `b` (`0 < dist a b < π`), evaluated at
arclength parameter `s : ℝ`. -/
def sphereGeodCurve (a b : RoundSphere 2 (0 : Euc 3) 1) (s : ℝ) : Euc 3 :=
  let d := dist a b
  Real.cos s • a.coeEuc +
    Real.sin s • ((Real.sin d)⁻¹ • (b.coeEuc - Real.cos d • a.coeEuc))

-- tier: T1
theorem norm_sphereGeodCurve {a b : RoundSphere 2 (0 : Euc 3) 1}
    (hpos : 0 < dist a b) (hlt : dist a b < Real.pi) (s : ℝ) :
    ‖sphereGeodCurve a b s‖ = 1 := by
  set d := dist a b
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have ha : ‖a.coeEuc‖ = 1 := norm_coeEuc_unitSphere a
  have hb : ‖b.coeEuc‖ = 1 := norm_coeEuc_unitSphere b
  have hcos : ⟪a.coeEuc, b.coeEuc⟫ = Real.cos d := (cos_dist_unitSphere a b).symm
  set u := (Real.sin d)⁻¹ • (b.coeEuc - Real.cos d • a.coeEuc)
  have hu_orth : ⟪a.coeEuc, u⟫ = 0 := by
    dsimp [u]; rw [inner_smul_right, inner_sub_right, hcos, inner_smul_right,
      real_inner_self_eq_norm_sq, ha]; ring
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), mul_pow,
        norm_sub_sq_real, hb, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs,
        inner_smul_right, real_inner_comm a.coeEuc b.coeEuc, hcos]
      have hsc := Real.sin_sq_add_cos_sq d
      field_simp [hsin.ne']; nlinarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hsq : ‖sphereGeodCurve a b s‖ ^ 2 = 1 := by
    change ‖Real.cos s • a.coeEuc + Real.sin s • u‖ ^ 2 = 1
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, ha, hu_norm, real_inner_smul_left, inner_smul_right,
      hu_orth]
    linarith [Real.cos_sq_add_sin_sq s]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (sphereGeodCurve a b s)])

-- tier: T1
theorem sphereGeodCurve_props {a b : RoundSphere 2 (0 : Euc 3) 1}
    (hpos : 0 < dist a b) (hlt : dist a b < Real.pi) :
    let d := dist a b
    let u := (Real.sin d)⁻¹ • (b.coeEuc - Real.cos d • a.coeEuc)
    (0 < Real.sin d) ∧
    ‖u‖ = 1 ∧
    ⟪a.coeEuc, u⟫ = 0 ∧
    (∀ s : ℝ, ‖sphereGeodCurve a b s‖ = 1) ∧
    sphereGeodCurve a b 0 = a.coeEuc ∧
    sphereGeodCurve a b d = b.coeEuc ∧
    (∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ Real.pi →
      dist (mkUnitSphere (sphereGeodCurve a b s₁) (norm_sphereGeodCurve hpos hlt s₁))
        (mkUnitSphere (sphereGeodCurve a b s₂) (norm_sphereGeodCurve hpos hlt s₂)) =
        |s₁ - s₂|) := by
  dsimp only
  set d := dist a b
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have ha : ‖a.coeEuc‖ = 1 := norm_coeEuc_unitSphere a
  have hb : ‖b.coeEuc‖ = 1 := norm_coeEuc_unitSphere b
  have hcos : ⟪a.coeEuc, b.coeEuc⟫ = Real.cos d := (cos_dist_unitSphere a b).symm
  set u := (Real.sin d)⁻¹ • (b.coeEuc - Real.cos d • a.coeEuc)
  have hu_orth : ⟪a.coeEuc, u⟫ = 0 := by
    dsimp [u]; rw [inner_smul_right, inner_sub_right, hcos, inner_smul_right,
      real_inner_self_eq_norm_sq, ha]; ring
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), mul_pow,
        norm_sub_sq_real, hb, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs,
        inner_smul_right, real_inner_comm a.coeEuc b.coeEuc, hcos]
      have hsc := Real.sin_sq_add_cos_sq d
      field_simp [hsin.ne']; nlinarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  refine ⟨hsin, hu_norm, hu_orth, norm_sphereGeodCurve hpos hlt, ?_, ?_, fun s₁ s₂ hs ↦ ?_⟩
  · simp [sphereGeodCurve]
  · change Real.cos d • a.coeEuc + Real.sin d • u = b.coeEuc
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul, add_sub_cancel]
  · rw [dist_unitSphere_eq_arccos, coeEuc_mkUnitSphere, coeEuc_mkUnitSphere]
    have hin : ⟪sphereGeodCurve a b s₁, sphereGeodCurve a b s₂⟫ = Real.cos |s₁ - s₂| := by
      change ⟪Real.cos s₁ • a.coeEuc + Real.sin s₁ • u,
        Real.cos s₂ • a.coeEuc + Real.sin s₂ • u⟫ = Real.cos |s₁ - s₂|
      have hsm : ∀ (c₁ c₂ : ℝ) (x y : Euc 3), ⟪c₁ • x, c₂ • y⟫ = c₁ * c₂ * ⟪x, y⟫ :=
        fun c₁ c₂ x y ↦ by rw [real_inner_smul_left, inner_smul_right, mul_assoc]
      have hua : ⟪u, a.coeEuc⟫ = 0 := (real_inner_comm a.coeEuc u).trans hu_orth
      have haa : ⟪a.coeEuc, a.coeEuc⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
      rw [inner_add_left, inner_add_right, inner_add_right, hsm, hsm, hsm, hsm,
        haa, huu, hu_orth, hua, Real.cos_abs, Real.cos_sub]
      ring
    rw [hin, Real.arccos_cos (abs_nonneg _) hs]

-- tier: T1
/-- Equivalence between the ray characterization `sphereGeodSeg a b` and the arclength geodesic
image `sphereGeodCurve a b '' [0, dist a b]` for `0 < dist a b < π`. -/
theorem mem_sphereGeodSeg_iff_exists_arclength {a b x : RoundSphere 2 (0 : Euc 3) 1}
    (hpos : 0 < dist a b) (hlt : dist a b < Real.pi) :
    x ∈ sphereGeodSeg a b ↔
      ∃ s ∈ Set.Icc (0 : ℝ) (dist a b), x.coeEuc = sphereGeodCurve a b s := by
  set d := dist a b
  obtain ⟨hsin, hu_norm, hu_orth, hunit, h0, hd, _⟩ := sphereGeodCurve_props hpos hlt
  have ha : ‖a.coeEuc‖ = 1 := norm_coeEuc_unitSphere a
  have hb : ‖b.coeEuc‖ = 1 := norm_coeEuc_unitSphere b
  have hcos : ⟪a.coeEuc, b.coeEuc⟫ = Real.cos d := (cos_dist_unitSphere a b).symm
  set u := (Real.sin d)⁻¹ • (b.coeEuc - Real.cos d • a.coeEuc)
  have hb_eq : b.coeEuc = Real.cos d • a.coeEuc + Real.sin d • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul, add_sub_cancel]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, c, hc, hx⟩
    have hcoeff : x.coeEuc = (c * ((1 - t) + t * Real.cos d)) • a.coeEuc +
        (c * (t * Real.sin d)) • u := by
      rw [hx, hb_eq]; module
    set p := c * ((1 - t) + t * Real.cos d)
    set q := c * (t * Real.sin d)
    have hpq_sq : p ^ 2 + q ^ 2 = 1 := by
      have hnx := norm_coeEuc_unitSphere x
      have hsq : ‖x.coeEuc‖ ^ 2 = p ^ 2 + q ^ 2 := by
        rw [hcoeff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, ha, hu_norm, real_inner_smul_left, inner_smul_right,
          hu_orth]
        ring
      rw [hnx, one_pow] at hsq; exact hsq.symm
    have hp_le : |p| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg q]
    have hq_nn : 0 ≤ q := mul_nonneg hc.le (mul_nonneg ht0 hsin.le)
    set s := Real.arccos p
    have hs0 : 0 ≤ s := Real.arccos_nonneg p
    have hs_pi : s ≤ Real.pi := Real.arccos_le_pi p
    have hcos_s : Real.cos s = p := Real.cos_arccos (abs_le.mp hp_le).1 (abs_le.mp hp_le).2
    have hsin_s : Real.sin s = q := by
      have hsq : Real.sin s ^ 2 = q ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq s
        rw [hcos_s] at hsc
        linarith
      exact (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs_pi) hq_nn).mp hsq
    have hs_le_d : s ≤ d := by
      by_contra hgt; push Not at hgt
      have hsin_sub : 0 < Real.sin (s - d) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin_exp : Real.sin (s - d) = q * Real.cos d - p * Real.sin d := by
        rw [Real.sin_sub, hsin_s, hcos_s]
      have hval : q * Real.cos d - p * Real.sin d = -(c * (1 - t) * Real.sin d) := by
        dsimp [p, q]; ring
      have hnp : -(c * (1 - t) * Real.sin d) ≤ 0 := by
        have : 0 ≤ c * (1 - t) * Real.sin d := mul_nonneg (mul_nonneg hc.le (by linarith)) hsin.le
        linarith
      linarith
    refine ⟨s, ⟨hs0, hs_le_d⟩, ?_⟩
    rw [hcoeff, ← hcos_s, ← hsin_s]; rfl
  · rintro ⟨s, ⟨hs0, hsd⟩, hx⟩
    have hsin_s : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hsd.trans hlt.le)
    have hsin_ds : 0 ≤ Real.sin (d - s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hsd) (by linarith)
    set α := Real.sin (d - s) / Real.sin d
    set β := Real.sin s / Real.sin d
    have hα_nn : 0 ≤ α := div_nonneg hsin_ds hsin.le
    have hβ_nn : 0 ≤ β := div_nonneg hsin_s hsin.le
    have hsum_pos : 0 < α + β := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · have : α = 1 := by dsimp [α]; rw [sub_zero, div_self hsin.ne']
        linarith
      · exact add_pos_of_nonneg_of_pos hα_nn
          (div_pos (Real.sin_pos_of_pos_of_lt_pi hs_pos (hsd.trans_lt hlt)) hsin)
    have hcomb : α • a.coeEuc + β • b.coeEuc = sphereGeodCurve a b s := by
      rw [hb_eq]
      change α • a.coeEuc + β • (Real.cos d • a.coeEuc + Real.sin d • u) =
        Real.cos s • a.coeEuc + Real.sin s • u
      have h1 : α + β * Real.cos d = Real.cos s := by
        dsimp [α, β]
        have hne : Real.sin d ≠ 0 := hsin.ne'
        rw [Real.sin_sub]
        field_simp [hne]
        ring
      have h2 : β * Real.sin d = Real.sin s := by
        dsimp [β]; exact div_mul_cancel₀ _ hsin.ne'
      calc α • a.coeEuc + β • (Real.cos d • a.coeEuc + Real.sin d • u)
          = (α + β * Real.cos d) • a.coeEuc + (β * Real.sin d) • u := by module
        _ = Real.cos s • a.coeEuc + Real.sin s • u := by rw [h1, h2]
    refine ⟨β / (α + β), ⟨div_nonneg hβ_nn hsum_pos.le,
      (div_le_one hsum_pos).mpr (by linarith)⟩, α + β, hsum_pos, ?_⟩
    rw [hx, ← hcomb]
    have h1m : 1 - β / (α + β) = α / (α + β) := by field_simp [hsum_pos.ne']; ring
    rw [h1m, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
      mul_div_cancel₀ _ hsum_pos.ne']

-- tier: T1
/-- Closed geodesic polygon trace `Γ = ⋃_i [v_i, v_{i+1}]` on `RoundSphere 2 0 1`. -/
def spherePolygonTrace {ℓ : ℕ} (hℓ : 0 < ℓ) (v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1) :
    Set (RoundSphere 2 (0 : Euc 3) 1) :=
  ⋃ i : Fin ℓ, sphereGeodSeg (v i) (v (cycNextFin hℓ i))

/-- Total spherical perimeter `L(Γ) = ∑_i dist (v i) (v (i + 1))` of a spherical geodesic
polygon. -/
def spherePolygonPerim {ℓ : ℕ} (hℓ : 0 < ℓ) (v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1) : ℝ :=
  ∑ i : Fin ℓ, dist (v i) (v (cycNextFin hℓ i))

/-- Predicate asserting that `v : Fin ℓ → S^2` (`ℓ ≥ 3`) defines a simple closed spherical geodesic
polygon: every consecutive edge has length in `(0, π)`, non-adjacent closed geodesic edges are
disjoint, and adjacent edges meet only at their shared vertex. -/
structure IsSimpleSpherePolygon {ℓ : ℕ} (v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1) : Prop where
  hℓ : 3 ≤ ℓ
  hstep_pos : ∀ i : Fin ℓ, 0 < dist (v i) (v (cycNextFin (by omega) i))
  hstep_lt_pi : ∀ i : Fin ℓ, dist (v i) (v (cycNextFin (by omega) i)) < Real.pi
  hsimple : ∀ i j : Fin ℓ, i ≠ j →
    ∀ x ∈ sphereGeodSeg (v i) (v (cycNextFin (by omega) i)),
      x ∈ sphereGeodSeg (v j) (v (cycNextFin (by omega) j)) →
      (j = cycNextFin (by omega) i ∧ x = v j) ∨ (i = cycNextFin (by omega) j ∧ x = v i)

-- tier: T1
theorem IsSimpleSpherePolygon.perim_pos {ℓ : ℕ} {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1}
    (hv : IsSimpleSpherePolygon v) :
    0 < spherePolygonPerim (by have := hv.hℓ; omega) v := by
  have hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
  exact Finset.sum_pos (fun i _ ↦ hv.hstep_pos i)
    ⟨⟨0, hℓ0⟩, Finset.mem_univ _⟩

-- tier: T1
/-- Piecewise arclength parametrization `γ : ℝ → RoundSphere 2 0 1` of a spherical geodesic polygon
on `[0, L]`: `1`-Lipschitz, periodic (`γ 0 = γ L`), surjective onto `spherePolygonTrace`, and
injective on `[0, L)` whenever `IsSimpleSpherePolygon v`. -/
theorem spherePolygon_arclength_param {ℓ : ℕ} {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1}
    (hv : IsSimpleSpherePolygon v) :
    let hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
    let L := spherePolygonPerim hℓ0 v
    ∃ γ : ℝ → RoundSphere 2 (0 : Euc 3) 1,
      ContinuousOn γ (Set.Icc 0 L) ∧
      γ 0 = γ L ∧
      Set.InjOn γ (Set.Ico 0 L) ∧
      γ '' Set.Icc 0 L = spherePolygonTrace hℓ0 v ∧
      (∀ s₁ ∈ Set.Icc 0 L, ∀ s₂ ∈ Set.Icc 0 L, dist (γ s₁) (γ s₂) ≤ |s₁ - s₂|) := by
  have hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
  set L := spherePolygonPerim hℓ0 v
  let d : ℕ → ℝ := fun k ↦
    if hk : k < ℓ then dist (v ⟨k, hk⟩) (v (cycNextFin hℓ0 ⟨k, hk⟩)) else 0
  have hd_pos : ∀ k < ℓ, 0 < d k := fun k hk ↦ by
    simp only [d, hk, ↓reduceDIte]; exact hv.hstep_pos ⟨k, hk⟩
  let cum : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, d j
  have hcum0 : cum 0 = 0 := by simp [cum]
  have hcum_succ : ∀ k, cum (k + 1) = cum k + d k := fun k ↦ Finset.sum_range_succ d k
  have hcum_L : cum ℓ = L := by
    dsimp [cum, L, spherePolygonPerim]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [d, i.2]
  have hcum_mono : ∀ {a b}, a ≤ b → b ≤ ℓ → cum a ≤ cum b := by
    intro a b hab _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j _ _ ↦ by
      dsimp [d]; split_ifs with hj
      · exact (hv.hstep_pos ⟨j, hj⟩).le
      · exact le_rfl
  have hcum_strict : ∀ {a b}, a < b → b ≤ ℓ → cum a < cum b := by
    intro a b hab hbℓ
    calc cum a < cum a + d a := lt_add_of_pos_right _ (hd_pos a (by omega))
      _ = cum (a + 1) := (hcum_succ a).symm
      _ ≤ cum b := hcum_mono (by omega) hbℓ
  -- Edge index `edgeOf s` for `s ∈ [0, L]`: largest `k < ℓ` with `cum k ≤ s` (or `0` if none):
  let edgeOf (s : ℝ) : Fin ℓ :=
    if h : ∃ k : Fin ℓ, cum k.1 ≤ s ∧ s ≤ cum (k.1 + 1) then h.choose else ⟨0, hℓ0⟩
  have hedge_spec : ∀ s ∈ Set.Icc (0 : ℝ) L,
      cum (edgeOf s).1 ≤ s ∧ s ≤ cum ((edgeOf s).1 + 1) := by
    intro s ⟨hs0, hsL⟩
    have hex : ∃ k : Fin ℓ, cum k.1 ≤ s ∧ s ≤ cum (k.1 + 1) := by
      have hex_k : ∃ k : ℕ, k ≤ ℓ ∧ cum k ≤ s := ⟨0, Nat.zero_le ℓ, by rwa [hcum0]⟩
      let S := (Finset.range ℓ).filter (fun k ↦ cum k ≤ s)
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ0, by rwa [hcum0]⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
      have hk_lt : k < ℓ := Finset.mem_range.mp hk_mem.1
      refine ⟨⟨k, hk_lt⟩, hk_mem.2, ?_⟩
      by_cases hk1 : k + 1 < ℓ
      · by_contra hgt; push Not at hgt
        have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hgt.le⟩
        have hle := Finset.le_max' S (k + 1) hmem1
        omega
      · have hk1_eq : k + 1 = ℓ := by omega
        rw [hk1_eq, hcum_L]; exact hsL
    simp only [edgeOf, hex, ↓reduceDIte]; exact hex.choose_spec
  let segPt (k : Fin ℓ) (s : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
    mkUnitSphere (sphereGeodCurve (v k) (v (cycNextFin hℓ0 k)) (s - cum k.1))
      ((sphereGeodCurve_props (hv.hstep_pos k) (hv.hstep_lt_pi k)).2.2.2.1 _)
  have hsegPt_start : ∀ k : Fin ℓ, segPt k (cum k.1) = v k := fun k ↦ by
    apply RoundSphere.ext; apply Subtype.ext
    change sphereGeodCurve (v k) (v (cycNextFin hℓ0 k)) (cum k.1 - cum k.1) = (v k).coeEuc
    rw [sub_self]
    exact (sphereGeodCurve_props (hv.hstep_pos k) (hv.hstep_lt_pi k)).2.2.2.2.1
  have hsegPt_end : ∀ k : Fin ℓ, segPt k (cum (k.1 + 1)) = v (cycNextFin hℓ0 k) := fun k ↦ by
    apply RoundSphere.ext; apply Subtype.ext
    change sphereGeodCurve (v k) (v (cycNextFin hℓ0 k)) (cum (k.1 + 1) - cum k.1) =
      (v (cycNextFin hℓ0 k)).coeEuc
    rw [hcum_succ, add_sub_cancel_left]
    have hd_eq : d k.1 = dist (v k) (v (cycNextFin hℓ0 k)) := by simp [d, k.2]
    rw [hd_eq]
    exact (sphereGeodCurve_props (hv.hstep_pos k) (hv.hstep_lt_pi k)).2.2.2.2.2.1
  -- On `[cum k, cum (k+1)]`, `γ s = segPt k s` uniquely (agreement at shared boundary endpoints!):
  let γ (s : ℝ) : RoundSphere 2 (0 : Euc 3) 1 := segPt (edgeOf s) s
  have hγ_on_seg : ∀ (k : Fin ℓ) (s : ℝ), cum k.1 ≤ s → s ≤ cum (k.1 + 1) →
      γ s = segPt k s := by
    intro k s hlo hhi
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) L :=
      ⟨(hcum0 ▸ hcum_mono (Nat.zero_le k.1) k.2.le).trans hlo,
        hhi.trans (hcum_L ▸ hcum_mono k.2 (le_refl ℓ))⟩
    obtain ⟨hj_lo, hj_hi⟩ := hedge_spec s hs_Icc
    set j := edgeOf s
    by_cases hjk : j = k
    · rw [← hjk]
    · have hne_v : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · have hj1_le : j.1 + 1 ≤ k.1 := by omega
        have hle_c := hcum_mono hj1_le k.2.le
        have hs_eq : s = cum k.1 := le_antisymm (hj_hi.trans hle_c) hlo
        have hs_eq_j : s = cum (j.1 + 1) := le_antisymm hj_hi (hle_c.trans hlo)
        have hjk1 : j.1 + 1 = k.1 := by
          by_contra hne
          have hlt' := hcum_strict (by omega : j.1 + 1 < k.1) k.2.le
          linarith
        have hnxt : cycNextFin hℓ0 j = k := Fin.ext (by
          dsimp [cycNextFin]; rw [hjk1, Nat.mod_eq_of_lt k.2])
        change segPt j s = segPt k s
        calc segPt j s = segPt j (cum (j.1 + 1)) := by rw [hs_eq_j]
          _ = v (cycNextFin hℓ0 j) := hsegPt_end j
          _ = v k := by rw [hnxt]
          _ = segPt k (cum k.1) := (hsegPt_start k).symm
          _ = segPt k s := by rw [hs_eq]
      · have hk1_le : k.1 + 1 ≤ j.1 := by omega
        have hle_c := hcum_mono hk1_le j.2.le
        have hs_eq : s = cum j.1 := le_antisymm (hhi.trans hle_c) hj_lo
        have hs_eq_k : s = cum (k.1 + 1) := le_antisymm hhi (hle_c.trans hj_lo)
        have hkj1 : k.1 + 1 = j.1 := by
          by_contra hne
          have hlt' := hcum_strict (by omega : k.1 + 1 < j.1) j.2.le
          linarith
        have hnxt : cycNextFin hℓ0 k = j := Fin.ext (by
          dsimp [cycNextFin]; rw [hkj1, Nat.mod_eq_of_lt j.2])
        change segPt j s = segPt k s
        calc segPt j s = segPt j (cum j.1) := by rw [hs_eq]
          _ = v j := hsegPt_start j
          _ = v (cycNextFin hℓ0 k) := by rw [hnxt]
          _ = segPt k (cum (k.1 + 1)) := (hsegPt_end k).symm
          _ = segPt k s := by rw [hs_eq_k]
  -- 1-Lipschitz on each segment and hence on all of `[0, L]`:
  have hseg_lip : ∀ (k : Fin ℓ) (s₁ s₂ : ℝ),
      cum k.1 ≤ s₁ → s₁ ≤ cum (k.1 + 1) → cum k.1 ≤ s₂ → s₂ ≤ cum (k.1 + 1) →
      dist (segPt k s₁) (segPt k s₂) = |s₁ - s₂| := by
    intro k s₁ s₂ h1l h1h h2l h2h
    have hd_eq : d k.1 = dist (v k) (v (cycNextFin hℓ0 k)) := by simp [d, k.2]
    have hdiff_le : |(s₁ - cum k.1) - (s₂ - cum k.1)| ≤ Real.pi := by
      rw [sub_sub_sub_cancel_right, abs_le]
      have hlt_pi := hv.hstep_lt_pi k
      rw [hcum_succ, hd_eq] at h1h h2h
      exact ⟨by linarith, by linarith⟩
    have h := (sphereGeodCurve_props (hv.hstep_pos k) (hv.hstep_lt_pi k)).2.2.2.2.2.2
      (s₁ - cum k.1) (s₂ - cum k.1) hdiff_le
    rwa [sub_sub_sub_cancel_right] at h
  have hlip_le : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L → dist (γ s₁) (γ s₂) ≤ s₂ - s₁ := by
    intro s₁ s₂ hs₁ h12 hs₂
    -- Induct on the gap `j₂.1 - j₁.1` of edge indices:
    obtain ⟨h1l, h1h⟩ := hedge_spec s₁ ⟨hs₁, h12.trans hs₂⟩
    obtain ⟨h2l, h2h⟩ := hedge_spec s₂ ⟨hs₁.trans h12, hs₂⟩
    have hstep_ind : ∀ (n : ℕ) (k₁ k₂ : Fin ℓ) (a b : ℝ),
        k₁.1 ≤ k₂.1 → k₂.1 - k₁.1 ≤ n →
        cum k₁.1 ≤ a → a ≤ cum (k₁.1 + 1) →
        cum k₂.1 ≤ b → b ≤ cum (k₂.1 + 1) → a ≤ b →
        dist (γ a) (γ b) ≤ b - a := by
      intro n
      induction n with
      | zero =>
        intro k₁ k₂ a b hle hsub ha1 ha2 hb1 hb2 hab
        have hkeq : k₁ = k₂ := Fin.ext (by omega)
        subst hkeq
        rw [hγ_on_seg k₁ a ha1 ha2, hγ_on_seg k₁ b hb1 hb2, hseg_lip k₁ a b ha1 ha2 hb1 hb2,
          abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      | succ n ih =>
        intro k₁ k₂ a b hle hsub ha1 ha2 hb1 hb2 hab
        by_cases hkeq : k₁.1 = k₂.1
        · exact ih k₁ k₂ a b hle (by omega) ha1 ha2 hb1 hb2 hab
        · have hk1_lt : k₁.1 + 1 < ℓ := by have := k₂.2; omega
          let k₁' : Fin ℓ := ⟨k₁.1 + 1, hk1_lt⟩
          have hmid_le_b : cum (k₁.1 + 1) ≤ b :=
            (hcum_mono (by omega : k₁.1 + 1 ≤ k₂.1) k₂.2.le).trans hb1
          have hd1 : dist (γ a) (γ (cum (k₁.1 + 1))) ≤ cum (k₁.1 + 1) - a := by
            rw [hγ_on_seg k₁ a ha1 ha2, hγ_on_seg k₁ (cum (k₁.1 + 1)) (by
                rw [hcum_succ]; linarith [hd_pos k₁.1 k₁.2]) le_rfl,
              hseg_lip k₁ a (cum (k₁.1 + 1)) ha1 ha2
                (by rw [hcum_succ]; linarith [hd_pos k₁.1 k₁.2]) le_rfl,
              abs_of_nonpos (sub_nonpos.mpr ha2), neg_sub]
          have hd2 : dist (γ (cum (k₁.1 + 1))) (γ b) ≤ b - cum (k₁.1 + 1) :=
            ih k₁' k₂ (cum (k₁.1 + 1)) b (by dsimp [k₁']; omega) (by dsimp [k₁']; omega)
              le_rfl (by
                dsimp [k₁']; rw [hcum_succ (k₁.1 + 1)]; linarith [hd_pos (k₁.1 + 1) hk1_lt])
              hb1 hb2 hmid_le_b
          exact (dist_triangle _ _ _).trans (by linarith)
    rcases le_or_gt (edgeOf s₁).1 (edgeOf s₂).1 with hle | hgt
    · exact hstep_ind ℓ (edgeOf s₁) (edgeOf s₂) s₁ s₂ hle (by omega) h1l h1h h2l h2h h12
    · have hle_c := hcum_mono (by omega : (edgeOf s₂).1 + 1 ≤ (edgeOf s₁).1) (edgeOf s₁).2.le
      have h21 : s₂ ≤ s₁ := h2h.trans (hle_c.trans h1l)
      have heq_s : s₁ = s₂ := le_antisymm h12 h21
      rw [heq_s, dist_self, sub_self]
  have hlip : ∀ s₁ ∈ Set.Icc 0 L, ∀ s₂ ∈ Set.Icc 0 L, dist (γ s₁) (γ s₂) ≤ |s₁ - s₂| := by
    intro s₁ h1 s₂ h2
    rcases le_total s₁ s₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]; exact hlip_le h1.1 h12 h2.2
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h21)]; exact hlip_le h2.1 h21 h1.2
  have hcont : ContinuousOn γ (Set.Icc 0 L) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    exact ⟨ε, hε, fun t ht hst ↦ (hlip t ht s hs).trans_lt (by simpa [Real.dist_eq] using hst)⟩
  have hclosed : γ 0 = γ L := by
    have h0_eq : γ 0 = v ⟨0, hℓ0⟩ := by
      rw [hγ_on_seg ⟨0, hℓ0⟩ 0 (by simp [hcum0])
        (by rw [hcum_succ, hcum0]; linarith [hd_pos 0 hℓ0]),
        ← hcum0, hsegPt_start ⟨0, hℓ0⟩]
    have hL_eq : γ L = v ⟨0, hℓ0⟩ := by
      let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
      have hl1 : last.1 + 1 = ℓ := by dsimp [last]; omega
      have hcum_last : cum (last.1 + 1) = L := by rw [hl1, hcum_L]
      have hnxt : cycNextFin hℓ0 last = ⟨0, hℓ0⟩ := Fin.ext (by
        dsimp [cycNextFin, last]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self])
      calc γ L = segPt last L := hγ_on_seg last L
            (by rw [← hcum_L]; exact hcum_mono (by dsimp [last]; omega) le_rfl) hcum_last.ge
        _ = segPt last (cum (last.1 + 1)) := by rw [hcum_last]
        _ = v (cycNextFin hℓ0 last) := hsegPt_end last
        _ = v ⟨0, hℓ0⟩ := by rw [hnxt]
    exact h0_eq.trans hL_eq.symm
  have himg : γ '' Set.Icc 0 L = spherePolygonTrace hℓ0 v := by
    ext x
    simp only [Set.mem_image, spherePolygonTrace, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hlo, hhi⟩ := hedge_spec s hs
      set k := edgeOf s
      have hd_eq : d k.1 = dist (v k) (v (cycNextFin hℓ0 k)) := by simp [d, k.2]
      refine ⟨k, (mem_sphereGeodSeg_iff_exists_arclength (hv.hstep_pos k) (hv.hstep_lt_pi k)).mpr
        ⟨s - cum k.1, ⟨sub_nonneg.mpr hlo, ?_⟩, rfl⟩⟩
      rw [hcum_succ, hd_eq] at hhi; linarith
    · rintro ⟨k, hx⟩
      obtain ⟨r, ⟨hr0, hrd⟩, hxr⟩ :=
        (mem_sphereGeodSeg_iff_exists_arclength (hv.hstep_pos k) (hv.hstep_lt_pi k)).mp hx
      have hd_eq : d k.1 = dist (v k) (v (cycNextFin hℓ0 k)) := by simp [d, k.2]
      have hs_lo : cum k.1 ≤ cum k.1 + r := by linarith
      have hs_hi : cum k.1 + r ≤ cum (k.1 + 1) := by rw [hcum_succ, hd_eq]; linarith
      refine ⟨cum k.1 + r, ⟨(hcum0 ▸ hcum_mono (Nat.zero_le _) k.2.le).trans hs_lo,
        hs_hi.trans (hcum_L ▸ hcum_mono k.2 le_rfl)⟩, ?_⟩
      rw [hγ_on_seg k _ hs_lo hs_hi]
      apply RoundSphere.ext; apply Subtype.ext
      change sphereGeodCurve (v k) (v (cycNextFin hℓ0 k)) (cum k.1 + r - cum k.1) = x.coeEuc
      rw [add_sub_cancel_left, ← hxr]
  -- Injectivity on `[0, L)` from `hv.hsimple`:
  have hinj : Set.InjOn γ (Set.Ico 0 L) := by
    intro s₁ h1 s₂ h2 heq
    have hfind : ∀ s ∈ Set.Ico 0 L, ∃ k : Fin ℓ, cum k.1 ≤ s ∧ s < cum (k.1 + 1) := by
      intro s ⟨hs0, hsL⟩
      obtain ⟨hlo, hhi⟩ := hedge_spec s ⟨hs0, hsL.le⟩
      rcases lt_or_eq_of_le hhi with hlt | heq_hi
      · exact ⟨edgeOf s, hlo, hlt⟩
      · have hk1_lt : (edgeOf s).1 + 1 < ℓ := by
          by_contra hge
          have hlast : (edgeOf s).1 + 1 = ℓ := by have := (edgeOf s).2; omega
          rw [heq_hi, hlast, hcum_L] at hsL; exact lt_irrefl _ hsL
        refine ⟨⟨(edgeOf s).1 + 1, hk1_lt⟩, heq_hi.ge, ?_⟩
        have hlt_c : cum ((edgeOf s).1 + 1) < cum ((edgeOf s).1 + 1 + 1) := by
          rw [hcum_succ ((edgeOf s).1 + 1)]; linarith [hd_pos ((edgeOf s).1 + 1) hk1_lt]
        exact heq_hi.le.trans_lt hlt_c
    obtain ⟨k₁, hk1l, hk1h⟩ := hfind s₁ h1
    obtain ⟨k₂, hk2l, hk2h⟩ := hfind s₂ h2
    have hγ1 : γ s₁ = segPt k₁ s₁ := hγ_on_seg k₁ s₁ hk1l hk1h.le
    have hγ2 : γ s₂ = segPt k₂ s₂ := hγ_on_seg k₂ s₂ hk2l hk2h.le
    by_cases hk : k₁ = k₂
    · subst hk
      have hd0 : dist (segPt k₁ s₁) (segPt k₁ s₂) = 0 := by rw [← hγ1, ← hγ2, heq, dist_self]
      rw [hseg_lip k₁ s₁ s₂ hk1l hk1h.le hk2l hk2h.le] at hd0
      exact sub_eq_zero.mp (abs_eq_zero.mp hd0)
    · have hm1 : γ s₁ ∈ sphereGeodSeg (v k₁) (v (cycNextFin hℓ0 k₁)) := by
        rw [hγ1, mem_sphereGeodSeg_iff_exists_arclength (hv.hstep_pos k₁) (hv.hstep_lt_pi k₁)]
        have hd_eq : d k₁.1 = dist (v k₁) (v (cycNextFin hℓ0 k₁)) := by simp [d, k₁.2]
        rw [hcum_succ, hd_eq] at hk1h
        exact ⟨s₁ - cum k₁.1, ⟨sub_nonneg.mpr hk1l, by linarith⟩, rfl⟩
      have hm2 : γ s₁ ∈ sphereGeodSeg (v k₂) (v (cycNextFin hℓ0 k₂)) := by
        rw [heq, hγ2, mem_sphereGeodSeg_iff_exists_arclength (hv.hstep_pos k₂) (hv.hstep_lt_pi k₂)]
        have hd_eq : d k₂.1 = dist (v k₂) (v (cycNextFin hℓ0 k₂)) := by simp [d, k₂.2]
        rw [hcum_succ, hd_eq] at hk2h
        exact ⟨s₂ - cum k₂.1, ⟨sub_nonneg.mpr hk2l, by linarith⟩, rfl⟩
      rcases hv.hsimple k₁ k₂ hk (γ s₁) hm1 hm2 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exfalso
        have hd0 : dist (segPt k₁ s₁) (segPt k₁ (cum (k₁.1 + 1))) = 0 := by
          rw [← hγ1, hsegPt_end k₁, hx, dist_self]
        rw [hseg_lip k₁ s₁ (cum (k₁.1 + 1)) hk1l hk1h.le
          (by rw [hcum_succ]; linarith [hd_pos k₁.1 k₁.2]) le_rfl] at hd0
        linarith [abs_eq_zero.mp hd0]
      · exfalso
        have hd0 : dist (segPt k₂ s₂) (segPt k₂ (cum (k₂.1 + 1))) = 0 := by
          rw [← hγ2, ← heq, hsegPt_end k₂, hx, dist_self]
        rw [hseg_lip k₂ s₂ (cum (k₂.1 + 1)) hk2l hk2h.le
          (by rw [hcum_succ]; linarith [hd_pos k₂.1 k₂.2]) le_rfl] at hd0
        linarith [abs_eq_zero.mp hd0]
  exact ⟨γ, hcont, hclosed, hinj, himg, hlip⟩

-- tier: T1
/-- The spherical area (`roundSphereMeasure 2 0 1`) of an open geodesic ball `Metric.ball u₀ α`
(`0 < α ≤ π`) on `S^2(0, 1)` equals `4π sin²(α / 2)`. -/
theorem roundSphereMeasure_ball_eq_sin_half_sq (u₀ : RoundSphere 2 (0 : Euc 3) 1)
    {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi) :
    roundSphereMeasure 2 (0 : Euc 3) 1 (Metric.ball u₀ α) =
      ENNReal.ofReal (4 * Real.pi * Real.sin (α / 2) ^ 2) := by
  obtain ⟨h4pi, hball⟩ := unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀
  have hb := hball hα0 hαpi
  simp only [unitSphereProbMeasure, h4pi, smul_apply, smul_eq_mul] at hb
  have h4pi_ne0 : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmul := congrArg (ENNReal.ofReal (4 * Real.pi) * ·) hb
  rw [← mul_assoc, ENNReal.mul_inv_cancel h4pi_ne0 ENNReal.ofReal_ne_top, one_mul,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)] at hmul
  exact hmul

-- tier: T1
/-- Great circles `{x : S^2 | ⟪x.coeEuc, n⟫ = 0}` have `roundSphereMeasure 2 0 1` zero. -/
theorem roundSphereMeasure_greatCircle_eq_zero {n : Euc 3} (hn : ‖n‖ = 1) :
    roundSphereMeasure 2 (0 : Euc 3) 1
      {x : RoundSphere 2 (0 : Euc 3) 1 | ⟪x.coeEuc, n⟫ = 0} = 0 := by
  let u₀ : RoundSphere 2 0 1 := mkUnitSphere n hn
  have hmeas_ball : ∀ {α : ℝ}, 0 < α → α ≤ Real.pi →
      roundSphereMeasure 2 0 1 (Metric.ball u₀ α) =
        ENNReal.ofReal (4 * Real.pi * Real.sin (α / 2) ^ 2) :=
    fun hα0 hαpi ↦ roundSphereMeasure_ball_eq_sin_half_sq u₀ hα0 hαpi
  have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
    isFiniteMeasure_roundSphereMeasure 2 0 one_pos
  have hsub : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      {x : RoundSphere 2 0 1 | ⟪x.coeEuc, n⟫ = 0} ⊆
        Metric.ball u₀ (Real.pi / 2 + ε) \ Metric.ball u₀ (Real.pi / 2 - ε) := by
    intro ε hε hε2 x hx
    have hd : dist x u₀ = Real.pi / 2 := by
      rw [dist_unitSphere_eq_arccos, coeEuc_mkUnitSphere, hx, Real.arccos_zero]
    simp only [Set.mem_sdiff, Metric.mem_ball, hd]
    exact ⟨by linarith, by linarith⟩
  have hle_eps : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      roundSphereMeasure 2 0 1 {x : RoundSphere 2 0 1 | ⟪x.coeEuc, n⟫ = 0} ≤
        ENNReal.ofReal (4 * Real.pi *
          (Real.sin ((Real.pi / 2 + ε) / 2) ^ 2 - Real.sin ((Real.pi / 2 - ε) / 2) ^ 2)) := by
    intro ε hε hε2
    have h1 := measure_mono (μ := roundSphereMeasure 2 0 1) (hsub ε hε hε2)
    have hsub_b : Metric.ball u₀ (Real.pi / 2 - ε) ⊆ Metric.ball u₀ (Real.pi / 2 + ε) :=
      Metric.ball_subset_ball (by linarith)
    have hfin : roundSphereMeasure 2 0 1 (Metric.ball u₀ (Real.pi / 2 - ε)) ≠ ∞ :=
      measure_ne_top _ _
    rw [measure_sdiff hsub_b measurableSet_ball.nullMeasurableSet hfin,
      hmeas_ball (by linarith) (by linarith), hmeas_ball (by linarith) (by linarith),
      ← ENNReal.ofReal_sub _ (by positivity)] at h1
    convert h1 using 2; ring
  have htend : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (4 * Real.pi *
        (Real.sin ((Real.pi / 2 + min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) / 2) ^ 2 -
         Real.sin ((Real.pi / 2 - min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) / 2) ^ 2)))
      atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦ min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (min_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 4)) ▸ (tendsto_const_nhds.min hinv)
    have hcont_r : Continuous (fun ε : ℝ ↦
        4 * Real.pi *
          (Real.sin ((Real.pi / 2 + ε) / 2) ^ 2 - Real.sin ((Real.pi / 2 - ε) / 2) ^ 2)) :=
      continuous_const.mul
        (((Real.continuous_sin.comp ((continuous_const.add continuous_id).div_const 2)).pow 2).sub
         ((Real.continuous_sin.comp ((continuous_const.sub continuous_id).div_const 2)).pow 2))
    have h0 := ((ENNReal.continuous_ofReal.comp hcont_r).tendsto 0).comp ht0
    have hval : (ENNReal.ofReal (4 * Real.pi *
        (Real.sin ((Real.pi / 2 + 0) / 2) ^ 2 - Real.sin ((Real.pi / 2 - 0) / 2) ^ 2))) = 0 := by
      simp [ENNReal.ofReal_zero]
    rw [Function.comp_apply, hval] at h0
    exact h0
  refine le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)) bot_le
  exact hle_eps _ (lt_min (by positivity) (by positivity))
    ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))

-- tier: T1
/-- Every geodesic segment `sphereGeodSeg a b` (`0 < dist a b < π`) has `roundSphereMeasure 2 0 1`
zero (it lies inside the great circle orthogonal to `cross3 a.coeEuc b.coeEuc`). -/
theorem roundSphereMeasure_sphereGeodSeg_eq_zero {a b : RoundSphere 2 (0 : Euc 3) 1}
    (hpos : 0 < dist a b) (hlt : dist a b < Real.pi) :
    roundSphereMeasure 2 (0 : Euc 3) 1 (sphereGeodSeg a b) = 0 := by
  have hcos_lt : ⟪a.coeEuc, b.coeEuc⟫ < 1 := (dist_unitSphere_pos_iff a b).mp hpos
  have hcos_gt : -1 < ⟪a.coeEuc, b.coeEuc⟫ := (dist_unitSphere_lt_pi_iff a b).mp hlt
  have hcn_pos : 0 < ‖cross3 a.coeEuc b.coeEuc‖ := by
    have hsq : 0 < ‖cross3 a.coeEuc b.coeEuc‖ ^ 2 := by
      rw [norm_cross3_sq, norm_coeEuc_unitSphere a, norm_coeEuc_unitSphere b]
      nlinarith
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
  let n : Euc 3 := ‖cross3 a.coeEuc b.coeEuc‖⁻¹ • cross3 a.coeEuc b.coeEuc
  have hn : ‖n‖ = 1 := by
    dsimp [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn_pos),
      inv_mul_cancel₀ hcn_pos.ne']
  refine measure_mono_null ?_ (roundSphereMeasure_greatCircle_eq_zero hn)
  rintro x ⟨t, _, c, _, hx⟩
  change ⟪x.coeEuc, n⟫ = 0
  rw [hx, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have ha0 : ⟪a.coeEuc, n⟫ = 0 := by
    dsimp [n]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump a.coeEuc b.coeEuc 0 0).1, mul_zero]
  have hb0 : ⟪b.coeEuc, n⟫ = 0 := by
    dsimp [n]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump a.coeEuc b.coeEuc 0 0).2.1, mul_zero]
  rw [ha0, hb0]; ring

-- tier: T1
/-- **Jordan–Brouwer Separation for Simple Closed Spherical Geodesic Polygons**:
the complement `(spherePolygonTrace hℓ0 v)ᶜ` decomposes into exactly two disjoint nonempty open
connected components `Ω⁺` and `Ω⁻` whose areas sum to `4 * Real.pi` and whose frontiers are
contained in `spherePolygonTrace hℓ0 v`. -/
theorem simpleSpherePolygon_jordan_separation {ℓ : ℕ}
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} (hv : IsSimpleSpherePolygon v) :
    let hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
    let Γ := spherePolygonTrace hℓ0 v
    roundSphereMeasure 2 (0 : Euc 3) 1 Γ = 0 ∧
    ∃ Ω₁ Ω₂ : Set (RoundSphere 2 (0 : Euc 3) 1),
      IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ Ω₁.Nonempty ∧ Ω₂.Nonempty ∧
      IsConnected Ω₁ ∧ IsConnected Ω₂ ∧
      Disjoint Ω₁ Ω₂ ∧ Γᶜ = Ω₁ ∪ Ω₂ ∧
      frontier Ω₁ ⊆ Γ ∧ frontier Ω₂ ⊆ Γ ∧
      (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₁).toReal +
        (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₂).toReal = 4 * Real.pi := by
  have hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
  set Γ := spherePolygonTrace hℓ0 v
  have hΓ_zero : roundSphereMeasure 2 0 1 Γ = 0 := by
    refine measure_iUnion_null fun i ↦
      roundSphereMeasure_sphereGeodSeg_eq_zero (hv.hstep_pos i) (hv.hstep_lt_pi i)
  obtain ⟨γ, hγ_cont, hγ_closed, hγ_inj, hγ_img, _⟩ := spherePolygon_arclength_param hv
  set L := spherePolygonPerim hℓ0 v
  have hL_pos : 0 < L := hv.perim_pos
  -- Build continuous injection `σ : Metric.sphere (0 : Euc 2) 1 → Metric.sphere (0 : Euc 3) 1`:
  let toAngle (u : Metric.sphere (0 : Euc 2) 1) : ℝ :=
    let θ := Complex.arg ⟨u.1 0, u.1 1⟩
    if 0 ≤ θ then θ else θ + 2 * Real.pi
  have htoAngle_Ico : ∀ u : Metric.sphere (0 : Euc 2) 1,
      toAngle u ∈ Set.Ico 0 (2 * Real.pi) := by
    intro u; dsimp [toAngle]
    split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
    · push Not at h0
      exact ⟨by linarith [Complex.neg_pi_lt_arg (⟨u.1 0, u.1 1⟩ : ℂ)], by linarith⟩
  let σ : Metric.sphere (0 : Euc 2) 1 → Metric.sphere (0 : Euc 3) 1 := fun u ↦
    (γ (L * toAngle u / (2 * Real.pi))).toSphere
  have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
    isFiniteMeasure_roundSphereMeasure 2 0 one_pos
  have hσ_range : Set.range σ = RoundSphere.toSphere '' Γ := by
    ext p
    dsimp only [Γ]
    rw [← hγ_img]
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      have ha := htoAngle_Ico u
      refine ⟨γ (L * toAngle u / (2 * Real.pi)),
        ⟨L * toAngle u / (2 * Real.pi),
          ⟨div_nonneg (mul_nonneg hL_pos.le ha.1) Real.two_pi_pos.le, ?_⟩, rfl⟩, rfl⟩
      rw [div_le_iff₀ Real.two_pi_pos]; nlinarith [ha.2, hL_pos]
    · rintro ⟨_, ⟨s, ⟨hs0, hsL⟩, rfl⟩, rfl⟩
      rcases eq_or_lt_of_le hsL with rfl | hs_lt
      · let u₀ : Metric.sphere (0 : Euc 2) 1 := ⟨WithLp.toLp 2 ![1, 0], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
        refine ⟨u₀, ?_⟩
        have harg0 : toAngle u₀ = 0 := by
          have hz : (⟨u₀.1 0, u₀.1 1⟩ : ℂ) = ⟨1, 0⟩ := rfl
          have ha0 : Complex.arg (⟨1, 0⟩ : ℂ) = 0 :=
            Complex.arg_eq_zero_iff.mpr ⟨zero_le_one, rfl⟩
          dsimp only [toAngle]; rw [hz, ha0]; exact ite_eq_left le_rfl
        simp [σ, harg0, hγ_closed]
      · set φ := 2 * Real.pi * s / L
        have hφ0 : 0 ≤ φ := by positivity
        have hφ_lt : φ < 2 * Real.pi := by
          dsimp [φ]; rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
        let u : Metric.sphere (0 : Euc 2) 1 :=
          ⟨WithLp.toLp 2 ![Real.cos φ, Real.sin φ], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp [Real.cos_sq_add_sin_sq]⟩
        refine ⟨u, ?_⟩
        have htoA : toAngle u = φ := by
          have huz : (⟨u.1 0, u.1 1⟩ : ℂ) = ⟨Real.cos φ, Real.sin φ⟩ := rfl
          dsimp only [toAngle]; rw [huz]
          by_cases hφ_pi : φ ≤ Real.pi
          · have harg : Complex.arg ⟨Real.cos φ, Real.sin φ⟩ = φ := by
              have hc : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = Complex.exp (φ * Complex.I) := by
                apply Complex.ext
                · rw [Complex.exp_ofReal_mul_I_re]
                · rw [Complex.exp_ofReal_mul_I_im]
              rw [hc, Complex.arg_exp_mul_I]
              exact (toIocMod_eq_self _).mpr ⟨by linarith [Real.pi_pos], by linarith⟩
            rw [harg]; exact ite_eq_left hφ0
          · push Not at hφ_pi
            have harg : Complex.arg ⟨Real.cos φ, Real.sin φ⟩ = φ - 2 * Real.pi := by
              have hc : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) =
                  Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
                apply Complex.ext
                · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_two_pi]
                · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_two_pi]
              rw [hc, Complex.arg_exp_mul_I]
              exact (toIocMod_eq_self _).mpr ⟨by linarith, by linarith⟩
            rw [harg, ite_eq_right (by linarith)]; ring
        dsimp [σ]; rw [htoA]
        have hs_eq : L * φ / (2 * Real.pi) = s := by
          dsimp [φ]; field_simp [Real.two_pi_pos.ne', hL_pos.ne']
        rw [hs_eq]
  have hσ_inj : Function.Injective σ := by
    intro u₁ u₂ heq
    have hγ_eq : γ (L * toAngle u₁ / (2 * Real.pi)) = γ (L * toAngle u₂ / (2 * Real.pi)) :=
      RoundSphere.ext heq
    have h1 := htoAngle_Ico u₁
    have h2 := htoAngle_Ico u₂
    have hs1 : L * toAngle u₁ / (2 * Real.pi) ∈ Set.Ico 0 L :=
      ⟨div_nonneg (mul_nonneg hL_pos.le h1.1) Real.two_pi_pos.le,
        (div_lt_iff₀ Real.two_pi_pos).mpr (by nlinarith [h1.2, hL_pos])⟩
    have hs2 : L * toAngle u₂ / (2 * Real.pi) ∈ Set.Ico 0 L :=
      ⟨div_nonneg (mul_nonneg hL_pos.le h2.1) Real.two_pi_pos.le,
        (div_lt_iff₀ Real.two_pi_pos).mpr (by nlinarith [h2.2, hL_pos])⟩
    have harg_eq : toAngle u₁ = toAngle u₂ := by
      have hs := hγ_inj hs1 hs2 hγ_eq
      have hmul := congrArg (· * (2 * Real.pi) / L) hs
      field_simp [Real.two_pi_pos.ne', hL_pos.ne'] at hmul
      exact hmul
    -- Same angle in `[0, 2π)` on unit circle implies `u₁ = u₂`:
    have hu_eq : ∀ u : Metric.sphere (0 : Euc 2) 1,
        u.1 0 = Real.cos (toAngle u) ∧ u.1 1 = Real.sin (toAngle u) := by
      intro u
      set z : ℂ := ⟨u.1 0, u.1 1⟩
      have hz_norm : ‖z‖ = 1 := by
        have hnu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        have hsq : Complex.normSq z = 1 := by
          rw [Complex.normSq_apply]
          have h2 : ‖u.1‖ ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          rw [hnu, one_pow] at h2; dsimp [z]; linarith [sq (u.1 0), sq (u.1 1)]
        rw [Complex.normSq_eq_norm_sq] at hsq
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z])
      have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
      have hcos_z := Complex.cos_arg hz_ne
      have hsin_z := Complex.sin_arg z
      rw [hz_norm, div_one] at hcos_z hsin_z
      dsimp [toAngle]
      split_ifs with h0
      · exact ⟨hcos_z.symm, hsin_z.symm⟩
      · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨hcos_z.symm, hsin_z.symm⟩
    apply Subtype.ext; ext i; fin_cases i
    · change u₁.1 0 = u₂.1 0; rw [(hu_eq u₁).1, (hu_eq u₂).1, harg_eq]
    · change u₁.1 1 = u₂.1 1; rw [(hu_eq u₁).2, (hu_eq u₂).2, harg_eq]
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro u₀
    by_cases hu0 : u₀.1 1 = 0 ∧ 0 < u₀.1 0
    · have hz0 : (⟨u₀.1 0, u₀.1 1⟩ : ℂ) ∈ Complex.slitPlane := Or.inl hu0.2
      have harg_c : ContinuousAt (fun u : Metric.sphere (0 : Euc 2) 1 ↦
          Complex.arg ⟨u.1 0, u.1 1⟩) u₀ := by
        have hf : Continuous (fun u : Metric.sphere (0 : Euc 2) 1 ↦ (⟨u.1 0, u.1 1⟩ : ℂ)) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            (Continuous.prodMk ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
              ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))
        exact (Complex.continuousAt_arg hz0).comp
          (f := fun u : Metric.sphere (0 : Euc 2) 1 ↦ (⟨u.1 0, u.1 1⟩ : ℂ)) hf.continuousAt
      have harg0 : Complex.arg ⟨u₀.1 0, u₀.1 1⟩ = 0 := by
        rw [Complex.arg_eq_zero_iff]; exact ⟨hu0.2.le, hu0.1⟩
      have hto0 : toAngle u₀ = 0 := by
        dsimp only [toAngle]; rw [harg0]; exact ite_eq_left le_rfl
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hγ0_c := Metric.continuousOn_iff.mp hγ_cont 0 ⟨le_rfl, hL_pos.le⟩ ε hε
      have hγL_c := Metric.continuousOn_iff.mp hγ_cont L ⟨hL_pos.le, le_rfl⟩ ε hε
      obtain ⟨δ₁, hδ₁, hB₁⟩ := hγ0_c
      obtain ⟨δ₂, hδ₂, hB₂⟩ := hγL_c
      set δ_θ := min (Real.pi / 2) (min δ₁ δ₂ * (2 * Real.pi) / L)
      have hδθ_pos : 0 < δ_θ := lt_min (by positivity) (by positivity)
      obtain ⟨δ, hδ, hB⟩ := Metric.continuousAt_iff.mp harg_c δ_θ hδθ_pos
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      have hθ := hB hu
      rw [harg0, Real.dist_0_eq_abs] at hθ
      set θ := Complex.arg ⟨u.1 0, u.1 1⟩
      have hdist_coe : dist (σ u) (σ u₀) =
          dist (γ (L * toAngle u / (2 * Real.pi))).toSphere (γ 0).toSphere := by
        dsimp [σ]; rw [hto0, mul_zero, zero_div]
      rw [hdist_coe]
      refine (RoundSphere.chordal_dist_le_dist one_pos _ _).trans_lt ?_
      by_cases hθ0 : 0 ≤ θ
      · have hta : toAngle u = θ := ite_eq_left hθ0
        rw [hta]
        have hs_mem : L * θ / (2 * Real.pi) ∈ Set.Icc 0 L :=
          ⟨by positivity, (div_le_iff₀ Real.two_pi_pos).mpr (by
            have : θ ≤ Real.pi / 2 := (le_abs_self θ).trans (hθ.le.trans (min_le_left _ _))
            nlinarith [Real.pi_pos, hL_pos])⟩
        have hs_lt : dist (L * θ / (2 * Real.pi)) 0 < δ₁ := by
          rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ Real.two_pi_pos]
          have h1 : θ < min δ₁ δ₂ * (2 * Real.pi) / L :=
            (le_abs_self θ).trans_lt (hθ.trans_le (min_le_right _ _))
          have h2 : L * θ < min δ₁ δ₂ * (2 * Real.pi) := by
            have := (lt_div_iff₀ hL_pos).mp h1; linarith
          have h3 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
          nlinarith [Real.two_pi_pos]
        exact hB₁ _ hs_mem hs_lt
      · push Not at hθ0
        have hta : toAngle u = θ + 2 * Real.pi := ite_eq_right (not_le.mpr hθ0)
        rw [hta, hγ_closed]
        have hs_mem : L * (θ + 2 * Real.pi) / (2 * Real.pi) ∈ Set.Icc 0 L :=
          ⟨by
            have : -Real.pi / 2 ≤ θ := by
              have := (abs_lt.mp (hθ.trans_le (min_le_left _ _))).1; linarith
            exact div_nonneg (mul_nonneg hL_pos.le (by linarith [Real.pi_pos]))
              Real.two_pi_pos.le,
           (div_le_iff₀ Real.two_pi_pos).mpr (by nlinarith [hL_pos])⟩
        have hs_lt : dist (L * (θ + 2 * Real.pi) / (2 * Real.pi)) L < δ₂ := by
          have hdiff : L * (θ + 2 * Real.pi) / (2 * Real.pi) - L = L * θ / (2 * Real.pi) := by
            field_simp [Real.two_pi_pos.ne']; ring
          rw [Real.dist_eq, hdiff, abs_div, abs_mul, abs_of_pos hL_pos,
            abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
          have h1 : |θ| < min δ₁ δ₂ * (2 * Real.pi) / L := hθ.trans_le (min_le_right _ _)
          have h2 : L * |θ| < min δ₁ δ₂ * (2 * Real.pi) := by
            have := (lt_div_iff₀ hL_pos).mp h1; linarith
          have h3 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
          nlinarith [Real.two_pi_pos]
        exact hB₂ _ hs_mem hs_lt
    · have hneg_slit : (⟨-(u₀.1 0), -(u₀.1 1)⟩ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hy : u₀.1 1 = 0
        · left
          have hnu : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
          have hx_sq : u₀.1 0 ^ 2 = 1 := by
            have h2 : ‖u₀.1‖ ^ 2 = u₀.1 0 ^ 2 + u₀.1 1 ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [hnu, one_pow, hy, zero_pow two_ne_zero, add_zero] at h2; exact h2.symm
          have hx_le : u₀.1 0 ≤ 0 := not_lt.mp fun hpos ↦ hu0 ⟨hy, hpos⟩
          have hx_m1 : u₀.1 0 = -1 := (sq_eq_one_iff.mp hx_sq).resolve_left (by linarith)
          simp [hx_m1]
        · right; simp [hy]
      have harg_neg : ContinuousAt (fun u : Metric.sphere (0 : Euc 2) 1 ↦
          Real.pi + Complex.arg ⟨-(u.1 0), -(u.1 1)⟩) u₀ := by
        have hf : Continuous (fun u : Metric.sphere (0 : Euc 2) 1 ↦
            (⟨-(u.1 0), -(u.1 1)⟩ : ℂ)) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            (Continuous.prodMk (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).neg)
              (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).neg))
        exact continuousAt_const.add ((Complex.continuousAt_arg hneg_slit).comp
          (f := fun u : Metric.sphere (0 : Euc 2) 1 ↦ (⟨-(u.1 0), -(u.1 1)⟩ : ℂ)) hf.continuousAt)
      have hev_eq : (fun u : Metric.sphere (0 : Euc 2) 1 ↦ toAngle u) =ᶠ[𝓝 u₀]
          fun u ↦ Real.pi + Complex.arg ⟨-(u.1 0), -(u.1 1)⟩ := by
        have hopen : IsOpen {u : Metric.sphere (0 : Euc 2) 1 |
            (⟨-(u.1 0), -(u.1 1)⟩ : ℂ) ∈ Complex.slitPlane} :=
          Complex.isOpen_slitPlane.preimage
            (Complex.equivRealProdCLM.symm.continuous.comp
              (Continuous.prodMk (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).neg)
                (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).neg)))
        filter_upwards [hopen.mem_nhds hneg_slit] with u hu_slit
        set z : ℂ := ⟨u.1 0, u.1 1⟩
        have hnegz : -z = ⟨-(u.1 0), -(u.1 1)⟩ := Complex.ext rfl rfl
        rw [← hnegz] at hu_slit ⊢
        dsimp [toAngle]
        rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
        · have harg_neg0 : Complex.arg z < 0 := Complex.arg_neg_iff.mpr him_neg
          rw [ite_eq_right (not_le.mpr harg_neg0),
            Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg]
          ring
        · have hre_neg : z.re < 0 := by
            rw [Complex.mem_slitPlane_iff] at hu_slit
            rcases hu_slit with h1 | h2
            · simp at h1; linarith
            · simp [him_zero] at h2
          have harg_z : Complex.arg z = Real.pi :=
            Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero⟩
          have harg_nz : Complex.arg (-z) = 0 :=
            Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him_zero]⟩
          rw [harg_z, harg_nz, ite_eq_left Real.pi_pos.le, add_zero]
        · have harg_nn : 0 ≤ Complex.arg z :=
            not_lt.mp fun h ↦ not_lt_of_gt him_pos (Complex.arg_neg_iff.mp h)
          rw [ite_eq_left harg_nn,
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos]
          ring
      have hto_cont : ContinuousAt toAngle u₀ := harg_neg.congr hev_eq.symm
      have hs_cont : ContinuousAt (fun u ↦ L * toAngle u / (2 * Real.pi)) u₀ :=
        (continuousAt_const.mul hto_cont).div_const _
      have hs_mem : ∀ u, L * toAngle u / (2 * Real.pi) ∈ Set.Icc 0 L := fun u ↦
        ⟨div_nonneg (mul_nonneg hL_pos.le (htoAngle_Ico u).1) Real.two_pi_pos.le,
         (div_le_iff₀ Real.two_pi_pos).mpr (by nlinarith [(htoAngle_Ico u).2, hL_pos])⟩
      have hγ_at : ContinuousAt (fun u ↦ γ (L * toAngle u / (2 * Real.pi))) u₀ :=
        (ContinuousWithinAt.comp (f := fun u ↦ L * toAngle u / (2 * Real.pi)) (g := γ)
          (hγ_cont.continuousWithinAt (hs_mem u₀)) hs_cont.continuousWithinAt
          (fun u _ ↦ hs_mem u)).continuousAt Filter.univ_mem
      exact RoundSphere.continuous_toSphere.continuousAt.comp hγ_at
  -- Pick a point `y₀ ∉ Set.range σ` (since `roundSphereMeasure Γ = 0 < 4π`):
  have hex_y0 : ∃ y₀ : RoundSphere 2 0 1, y₀ ∉ Γ := by
    by_contra hall; push Not at hall
    have hΓu : Γ = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have h4 := (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq (v ⟨0, hℓ0⟩)).1
    rw [hΓu, h4] at hΓ_zero
    exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 4 * Real.pi)).ne' hΓ_zero
  obtain ⟨y₀, hy₀⟩ := hex_y0
  have hy₀_not : y₀.toSphere ∉ Set.range σ := by
    rw [hσ_range]; rintro ⟨x, hx, heq⟩; exact hy₀ (RoundSphere.ext heq ▸ hx)
  have hfin : Module.finrank ℝ (Euc 3) = Module.finrank ℝ (Euc 2) + 1 := by simp
  obtain ⟨w₀, hw₀_not, hdisj_s, hcov_s⟩ :=
    TauCeti.exists_connectedComponentIn_compl_range_sphere_eq_union hfin hσ_cont hσ_inj hy₀_not
  -- Pull the two components back along the homeomorphism `RoundSphere.homeomorphSphere 2 0 1`:
  let hS := RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1
  set C₁ : Set (Metric.sphere (0 : Euc 3) 1) := connectedComponentIn (Set.range σ)ᶜ y₀.toSphere
  set C₂ : Set (Metric.sphere (0 : Euc 3) 1) := connectedComponentIn (Set.range σ)ᶜ w₀
  let Ω₁ : Set (RoundSphere 2 0 1) := hS ⁻¹' C₁
  let Ω₂ : Set (RoundSphere 2 0 1) := hS ⁻¹' C₂
  have hrange_compact : IsCompact (Set.range σ) := by
    rw [← Set.image_univ]; exact isCompact_univ.image hσ_cont
  have hcompl_open : IsOpen (Set.range σ)ᶜ := hrange_compact.isClosed.isOpen_compl
  have hC₁_conn : IsConnected C₁ :=
    ⟨⟨y₀.toSphere, mem_connectedComponentIn hy₀_not⟩, isPreconnected_connectedComponentIn⟩
  have hC₂_conn : IsConnected C₂ :=
    ⟨⟨w₀, mem_connectedComponentIn hw₀_not⟩, isPreconnected_connectedComponentIn⟩
  have hC₁_open : IsOpen C₁ := by
    have hcl2 : closure C₂ ∩ (Set.range σ)ᶜ ⊆ C₂ :=
      IsPreconnected.subset_connectedComponentIn
        (hC₂_conn.isPreconnected.subset_closure
          (Set.subset_inter_iff.mpr ⟨subset_closure, connectedComponentIn_subset _ _⟩)
          Set.inter_subset_left)
        ⟨subset_closure (mem_connectedComponentIn hw₀_not), hw₀_not⟩
        Set.inter_subset_right
    have heq : C₁ = (Set.range σ)ᶜ ∩ (closure C₂)ᶜ := by
      ext z; constructor
      · intro hz
        have hzu : z ∈ (Set.range σ)ᶜ := connectedComponentIn_subset _ _ hz
        refine ⟨hzu, fun hcl ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj_s hz (hcl2 ⟨hcl, hzu⟩)
      · rintro ⟨hzu, hncl⟩
        rcases hcov_s.subset hzu with h1 | h2
        · exact h1
        · exact absurd (subset_closure h2) hncl
    rw [heq]; exact hcompl_open.inter isClosed_closure.isOpen_compl
  have hC₂_open : IsOpen C₂ := by
    have hcl1 : closure C₁ ∩ (Set.range σ)ᶜ ⊆ C₁ :=
      IsPreconnected.subset_connectedComponentIn
        (hC₁_conn.isPreconnected.subset_closure
          (Set.subset_inter_iff.mpr ⟨subset_closure, connectedComponentIn_subset _ _⟩)
          Set.inter_subset_left)
        ⟨subset_closure (mem_connectedComponentIn hy₀_not), hy₀_not⟩
        Set.inter_subset_right
    have heq : C₂ = (Set.range σ)ᶜ ∩ (closure C₁)ᶜ := by
      ext z; constructor
      · intro hz
        have hzu : z ∈ (Set.range σ)ᶜ := connectedComponentIn_subset _ _ hz
        refine ⟨hzu, fun hcl ↦ ?_⟩
        exact Set.disjoint_right.mp hdisj_s hz (hcl1 ⟨hcl, hzu⟩)
      · rintro ⟨hzu, hncl⟩
        rcases hcov_s.subset hzu with h1 | h2
        · exact absurd (subset_closure h1) hncl
        · exact h2
    rw [heq]; exact hcompl_open.inter isClosed_closure.isOpen_compl
  have hΩ₁_open : IsOpen Ω₁ := hC₁_open.preimage hS.continuous
  have hΩ₂_open : IsOpen Ω₂ := hC₂_open.preimage hS.continuous
  have hΩ₁_ne : Ω₁.Nonempty := ⟨y₀, mem_connectedComponentIn hy₀_not⟩
  have hΩ₂_ne : Ω₂.Nonempty :=
    ⟨RoundSphere.ofSphere w₀, mem_connectedComponentIn hw₀_not⟩
  have hΩ₁_conn : IsConnected Ω₁ := by
    have hpre : Ω₁ = hS.symm '' C₁ := by
      ext x; exact ⟨fun hx ↦ ⟨hS x, hx, hS.symm_apply_apply x⟩,
        fun ⟨y, hy, heq⟩ ↦ by
          rw [← heq]; change hS (hS.symm y) ∈ C₁; rw [hS.apply_symm_apply]; exact hy⟩
    rw [hpre]; exact hC₁_conn.image hS.symm hS.symm.continuous.continuousOn
  have hΩ₂_conn : IsConnected Ω₂ := by
    have hpre : Ω₂ = hS.symm '' C₂ := by
      ext x; exact ⟨fun hx ↦ ⟨hS x, hx, hS.symm_apply_apply x⟩,
        fun ⟨y, hy, heq⟩ ↦ by
          rw [← heq]; change hS (hS.symm y) ∈ C₂; rw [hS.apply_symm_apply]; exact hy⟩
    rw [hpre]; exact hC₂_conn.image hS.symm hS.symm.continuous.continuousOn
  have hdisj : Disjoint Ω₁ Ω₂ := hdisj_s.preimage hS
  have hpre_Γ : hS ⁻¹' Set.range σ = Γ := by
    ext x
    simp only [Set.mem_preimage, hσ_range, Set.mem_image]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ (RoundSphere.ext heq : y = x) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hcov : Γᶜ = Ω₁ ∪ Ω₂ := by
    have hpre_r : hS ⁻¹' (Set.range σ)ᶜ = Γᶜ := by rw [Set.preimage_compl, hpre_Γ]
    rw [← hpre_r, hcov_s, Set.preimage_union]
  have hfr₁ : frontier Ω₁ ⊆ Γ := by
    intro x ⟨hx_cl, hx_nint⟩
    by_contra hx_nΓ
    have hx_u : x ∈ Ω₁ ∪ Ω₂ := hcov ▸ hx_nΓ
    rcases hx_u with h1 | h2
    · exact hx_nint (hΩ₁_open.interior_eq.symm ▸ h1)
    · have hsub : Ω₁ ⊆ Ω₂ᶜ := hdisj.subset_compl_right
      exact (closure_minimal hsub hΩ₂_open.isClosed_compl hx_cl) h2
  have hfr₂ : frontier Ω₂ ⊆ Γ := by
    intro x ⟨hx_cl, hx_nint⟩
    by_contra hx_nΓ
    have hx_u : x ∈ Ω₁ ∪ Ω₂ := hcov ▸ hx_nΓ
    rcases hx_u with h1 | h2
    · have hsub : Ω₂ ⊆ Ω₁ᶜ := hdisj.symm.subset_compl_right
      exact (closure_minimal hsub hΩ₁_open.isClosed_compl hx_cl) h1
    · exact hx_nint (hΩ₂_open.interior_eq.symm ▸ h2)
  have harea_sum : (roundSphereMeasure 2 0 1 Ω₁).toReal +
      (roundSphereMeasure 2 0 1 Ω₂).toReal = 4 * Real.pi := by
    have hunion : roundSphereMeasure 2 0 1 (Ω₁ ∪ Ω₂) =
        roundSphereMeasure 2 0 1 Ω₁ + roundSphereMeasure 2 0 1 Ω₂ :=
      measure_union hdisj hΩ₂_open.measurableSet
    have hΓ_meas : MeasurableSet Γ := by
      rw [← hpre_Γ]; exact hrange_compact.isClosed.preimage hS.continuous |>.measurableSet
    have htot : roundSphereMeasure 2 0 1 (Ω₁ ∪ Ω₂) = ENNReal.ofReal (4 * Real.pi) := by
      have huniv : Set.univ = (Ω₁ ∪ Ω₂) ∪ Γ := by rw [← hcov, compl_union_self]
      have hdisj_u : Disjoint (Ω₁ ∪ Ω₂) Γ := by rw [← hcov]; exact disjoint_compl_left
      have h4 := (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq y₀).1
      rw [huniv, measure_union hdisj_u hΓ_meas, hΓ_zero, add_zero] at h4
      exact h4
    rw [htot] at hunion
    have hto := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    exact hto.symm
  exact ⟨hΓ_zero, Ω₁, Ω₂, hΩ₁_open, hΩ₂_open, hΩ₁_ne, hΩ₂_ne, hΩ₁_conn, hΩ₂_conn,
    hdisj, hcov, hfr₁, hfr₂, harea_sum⟩

/-! ### 3. Spherical Isometries, Lune Area & Girard's Theorem -/

/-- Action of a linear isometry `T : Euc 3 ≃ₗᵢ[ℝ] Euc 3` on `RoundSphere 2 0 1`. -/
def sphereIsom (T : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (x : RoundSphere 2 (0 : Euc 3) 1) :
    RoundSphere 2 (0 : Euc 3) 1 :=
  mkUnitSphere (T x.coeEuc) (by rw [T.norm_map]; exact norm_coeEuc_unitSphere x)

-- tier: T1
theorem roundSphereMeasure_sphereIsom_image (T : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (S : Set (RoundSphere 2 (0 : Euc 3) 1)) :
    roundSphereMeasure 2 (0 : Euc 3) 1 (sphereIsom T '' S) =
      roundSphereMeasure 2 (0 : Euc 3) 1 S := by
  rw [roundSphereMeasure_apply, roundSphereMeasure_apply]
  have himg : RoundSphere.coeEuc '' (sphereIsom T '' S) =
      T '' (RoundSphere.coeEuc '' S) := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.coeEuc, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨sphereIsom T x, ⟨x, hx, rfl⟩, rfl⟩
  rw [himg, T.isometry.euclideanHausdorffMeasure_image]

-- tier: T1
theorem roundSphereMeasure_neg_image (S : Set (RoundSphere 2 (0 : Euc 3) 1)) :
    roundSphereMeasure 2 (0 : Euc 3) 1
        ((fun x : RoundSphere 2 (0 : Euc 3) 1 ↦
          mkUnitSphere (-x.coeEuc) (by rw [norm_neg]; exact norm_coeEuc_unitSphere x)) '' S) =
      roundSphereMeasure 2 (0 : Euc 3) 1 S :=
  roundSphereMeasure_sphereIsom_image (LinearIsometryEquiv.neg ℝ) S

-- tier: T1
/-- Euclidean area of the open circular sector
`{x ∈ B(0, 2) | 0 < x 0 ∧ 0 < cos φ * x 0 + sin φ * x 1}` (`0 < φ < π`) equals `2 * (π - φ)`. -/
theorem lambert_lune_sector_volume {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt_pi : φ < Real.pi) :
    volume {x : Euc 2 | x ∈ Metric.ball (0 : Euc 2) 2 ∧ 0 < x 0 ∧
        0 < Real.cos φ * x 0 + Real.sin φ * x 1} =
      ENNReal.ofReal (2 * (Real.pi - φ)) := by
  let S : Set (Euc 2) :=
    {x | x ∈ Metric.ball (0 : Euc 2) 2 ∧ 0 < x 0 ∧
      0 < Real.cos φ * x 0 + Real.sin φ * x 1}
  have hS_open : IsOpen S := by
    change IsOpen (Metric.ball (0 : Euc 2) 2 ∩
      ({x : Euc 2 | 0 < x 0} ∩ {x : Euc 2 | 0 < Real.cos φ * x 0 + Real.sin φ * x 1}))
    exact Metric.isOpen_ball.inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const
          ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))))
  let T : Set (ℝ × ℝ) :=
    {p | p.1 ^ 2 + p.2 ^ 2 < 4 ∧ 0 < p.1 ∧ 0 < Real.cos φ * p.1 + Real.sin φ * p.2}
  have hvol_ST : volume S = volume T := by
    have hpre : ((MeasurableEquiv.finTwoArrow).symm ⁻¹' (WithLp.toLp 2 ⁻¹' S)) = T := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, S, T, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      have h0 : (MeasurableEquiv.finTwoArrow.symm (a, b) : Fin 2 → ℝ) 0 = a := rfl
      have h1 : (MeasurableEquiv.finTwoArrow.symm (a, b) : Fin 2 → ℝ) 1 = b := rfl
      have hnorm_iff : ‖(WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm (a, b)) : Euc 2)‖ < 2 ↔
          a ^ 2 + b ^ 2 < 4 := by
        rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        change ‖(MeasurableEquiv.finTwoArrow.symm (a, b) : Fin 2 → ℝ) 0‖ ^ 2 +
            ‖(MeasurableEquiv.finTwoArrow.symm (a, b) : Fin 2 → ℝ) 1‖ ^ 2 < 2 ^ 2 ↔ _
        rw [h0, h1]; simp [Real.norm_eq_abs, sq_abs]; norm_num
      rw [hnorm_iff, h0, h1]
    have h1 := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      hS_open.measurableSet.nullMeasurableSet
    have hS_pre_meas : MeasurableSet (WithLp.toLp 2 ⁻¹' S) :=
      hS_open.measurableSet.preimage (PiLp.continuous_toLp 2 _).measurable
    have h2 := (volume_preserving_finTwoArrow ℝ).symm.measure_preimage
      hS_pre_meas.nullMeasurableSet
    rw [hpre] at h2
    exact (h2.trans h1).symm
  have hT_open : IsOpen T :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
  have hvol_T : volume T = ENNReal.ofReal (2 * (Real.pi - φ)) := by
    have hT_int : volume T = ∫⁻ p : ℝ × ℝ, T.indicator 1 p := by
      rw [lintegral_indicator_one hT_open.measurableSet]
    rw [hT_int, ← lintegral_comp_polarCoord_symm (T.indicator 1)]
    let R : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (φ - Real.pi / 2) (Real.pi / 2)
    have hR_sub : R ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨⟨hr0, _⟩, ⟨hθ1, hθ2⟩⟩
      exact ⟨hr0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    have hmatch : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • T.indicator 1 (polarCoord.symm p) =
          R.indicator (fun q ↦ ENNReal.ofReal q.1) p := by
      rintro ⟨r, θ⟩ ⟨hr0, hθ_lo, hθ_hi⟩
      have hiff : polarCoord.symm (r, θ) ∈ T ↔ (r, θ) ∈ R := by
        simp only [T, R, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
        have hsq_r : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          have hsc := Real.cos_sq_add_sin_sq θ
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [hsc, mul_one]
        have hdot : Real.cos φ * (r * Real.cos θ) + Real.sin φ * (r * Real.sin θ) =
            r * Real.cos (θ - φ) := by rw [Real.cos_sub]; ring
        rw [hsq_r, hdot]
        constructor
        · rintro ⟨hr2, hrcos, hrcos_sub⟩
          have hr_lt2 : r < 2 := by nlinarith
          have hcos_pos : 0 < Real.cos θ := pos_of_mul_pos_right hrcos hr0.le
          have hcos_sub_pos : 0 < Real.cos (θ - φ) := pos_of_mul_pos_right hrcos_sub hr0.le
          have hθ_lt : θ < Real.pi / 2 := by
            by_contra hge; push Not at hge
            have hnp : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
            linarith
          have hθ_gt : -(Real.pi / 2) < θ := by
            by_contra hle; push Not at hle
            have hnp : Real.cos (-θ) ≤ 0 :=
              Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
            rw [Real.cos_neg] at hnp; linarith
          have hθ_sub_gt : -(Real.pi / 2) < θ - φ := by
            by_contra hle; push Not at hle
            have hnp : Real.cos (-(θ - φ)) ≤ 0 :=
              Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
            rw [Real.cos_neg] at hnp; linarith
          exact ⟨⟨hr0, hr_lt2⟩, ⟨by linarith, hθ_lt⟩⟩
        · rintro ⟨⟨_, hr2⟩, ⟨hθ1, hθ2⟩⟩
          refine ⟨by nlinarith, mul_pos hr0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩),
            mul_pos hr0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
      by_cases hmem : (r, θ) ∈ R
      · have hTmem : polarCoord.symm (r, θ) ∈ T := hiff.mpr hmem
        rw [Set.indicator_of_mem hTmem, Set.indicator_of_mem hmem]; simp
      · have hTnmem : polarCoord.symm (r, θ) ∉ T := fun h ↦ hmem (hiff.mp h)
        rw [Set.indicator_of_notMem hTnmem, Set.indicator_of_notMem hmem]; simp
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hmatch,
      setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_left.mpr hR_sub]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
        (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
    have hinner : ∫⁻ r in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal r = ENNReal.ofReal 2 := by
      have hint : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioo (0 : ℝ) 2) volume :=
        (continuousOn_id.intervalIntegrable (a := (0 : ℝ)) (b := 2)).1.mono_set
          Set.Ioo_subset_Ioc_self
      have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) 2)), (0 : ℝ) ≤ r :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hr.1.le
      have hconv := ofReal_integral_eq_lintegral_ofReal hint hae
      rw [← hconv, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_two]
      have hval : ∫ r in (0 : ℝ)..2, r = 2 := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := fun r _ ↦ by
          simpa using ((hasDerivAt_pow 2 r).div_const 2)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd continuousOn_id.intervalIntegrable]
        norm_num
      rw [hval]
    dsimp only
    simp_rw [hinner]
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  exact hvol_ST.trans hvol_T

-- tier: T1
/-- **Spherical Lune Area Formula**: for any two non-collinear unit vectors `n₁, n₂ : Euc 3`,
the open spherical lune `{x ∈ S^2 | 0 < ⟪x, n₁⟫ ∧ 0 < ⟪x, n₂⟫}` has spherical surface measure
`2 * (π - arccos ⟪n₁, n₂⟫)`. -/
theorem roundSphereMeasure_lune_eq {n₁ n₂ : Euc 3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hlt : |⟪n₁, n₂⟫| < 1) :
    roundSphereMeasure 2 (0 : Euc 3) 1
      {x : RoundSphere 2 (0 : Euc 3) 1 | 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫} =
      ENNReal.ofReal (2 * (Real.pi - Real.arccos ⟪n₁, n₂⟫)) := by
  have hlt1 : -1 < ⟪n₁, n₂⟫ ∧ ⟪n₁, n₂⟫ < 1 := abs_lt.mp hlt
  have hcn_sq : ‖cross3 n₁ n₂‖ ^ 2 = 1 - ⟪n₁, n₂⟫ ^ 2 := by
    rw [norm_cross3_sq, hn₁, hn₂]; ring
  have hcn_pos : 0 < ‖cross3 n₁ n₂‖ := by
    have hsq : 0 < ‖cross3 n₁ n₂‖ ^ 2 := by nlinarith
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
  set φ := Real.arccos ⟪n₁, n₂⟫
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hlt1.2
  have hφ_lt_pi : φ < Real.pi := Real.arccos_lt_pi.mpr hlt1.1
  have hcos_φ : Real.cos φ = ⟪n₁, n₂⟫ := Real.cos_arccos hlt1.1.le hlt1.2.le
  have hsin_φ : Real.sin φ = ‖cross3 n₁ n₂‖ := by
    have h1 : Real.sin φ ^ 2 = ‖cross3 n₁ n₂‖ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      rw [hcos_φ] at hsc; linarith
    exact (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi).le hcn_pos.le).mp h1
  -- Right-handed orthonormal basis `(w₀, w₁, v₀)` with `v₀ = unit(n₁ × n₂)`, `w₀ = n₁`,
  -- `w₁ = v₀ × w₀`, so `n₂ = cos φ • w₀ + sin φ • w₁`:
  let v₀ : Euc 3 := ‖cross3 n₁ n₂‖⁻¹ • cross3 n₁ n₂
  let w₀ : Euc 3 := n₁
  let w₁ : Euc 3 := cross3 v₀ w₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp [v₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn_pos),
      inv_mul_cancel₀ hcn_pos.ne']
  have hw₀_norm : ‖w₀‖ = 1 := hn₁
  have hw₀v : ⟪w₀, v₀⟫ = 0 := by
    dsimp [v₀, w₀]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump n₁ n₂ 0 0).1, mul_zero]
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      dsimp [w₁]; rw [norm_cross3_sq, hv₀_norm, hw₀_norm, real_inner_comm w₀ v₀, hw₀v]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg w₁])
  have hw₁v : ⟪w₁, v₀⟫ = 0 := (cross3_cramer_and_wallJump v₀ w₀ 0 0).1
  have hw₀₁ : ⟪w₀, w₁⟫ = 0 := by
    rw [real_inner_comm]; exact (cross3_cramer_and_wallJump v₀ w₀ 0 0).2.1
  have hw₁₀ : ⟪w₁, w₀⟫ = 0 := (real_inner_comm w₀ w₁).trans hw₀₁
  have hvw₀ : ⟪v₀, w₀⟫ = 0 := (real_inner_comm w₀ v₀).trans hw₀v
  have hvw₁ : ⟪v₀, w₁⟫ = 0 := (real_inner_comm w₁ v₀).trans hw₁v
  have hin_basis3 : ∀ a₀ a₁ c d₀ d₁ e : ℝ,
      ⟪a₀ • w₀ + a₁ • w₁ + c • v₀, d₀ • w₀ + d₁ • w₁ + e • v₀⟫ =
        a₀ * d₀ + a₁ * d₁ + c * e := fun a₀ a₁ c d₀ d₁ e ↦ by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hw₀_norm, hw₁_norm, hv₀_norm, hw₀₁, hw₁₀, hw₀v, hvw₀,
      hw₁v, hvw₁]
    ring
  have hnorm_sq_basis3 : ∀ a₀ a₁ c : ℝ,
      ‖a₀ • w₀ + a₁ • w₁ + c • v₀‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + c ^ 2 := fun a₀ a₁ c ↦ by
    rw [← real_inner_self_eq_norm_sq, hin_basis3]; ring
  have hn₂_v : ⟪n₂, v₀⟫ = 0 := by
    dsimp [v₀]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump n₁ n₂ 0 0).2.1, mul_zero]
  have hn₂_w₀ : ⟪n₂, w₀⟫ = Real.cos φ := by
    dsimp [w₀]; rw [real_inner_comm, hcos_φ]
  have hn₂_w₁ : ⟪n₂, w₁⟫ = Real.sin φ := by
    dsimp [w₁, w₀]
    rw [real_inner_comm, ← (cross3_cramer_and_wallJump v₀ n₁ n₂ 0).2.2.2.1, real_inner_comm]
    dsimp [v₀]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hsin_φ]
    field_simp [hcn_pos.ne']
  have hn₂_eq : n₂ = Real.cos φ • w₀ + Real.sin φ • w₁ + (0 : ℝ) • v₀ := by
    have hd := euc3_orthonormal_decomp hw₀_norm hw₁_norm hv₀_norm hw₀₁ hw₀v hw₁v n₂
    rw [hn₂_w₀, hn₂_w₁, hn₂_v] at hd; exact hd
  -- Lambert azimuthal equal-area chart `lam : Metric.ball (0 : Euc 2) 2 → S^2`:
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let sq2 : Euc 2 → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hsq2_eq_norm : ∀ x : Euc 2, sq2 x = ‖x‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [sq2, Real.norm_eq_abs, sq_abs]
  let s_fn : Euc 2 → ℝ := fun x ↦ Real.sqrt (1 - (1 / 4 : ℝ) * sq2 x)
  let lam : Euc 2 → Euc 3 := fun x ↦
    (s_fn x * x 0) • w₀ + (s_fn x * x 1) • w₁ + (1 - (1 / 2 : ℝ) * sq2 x) • v₀
  have hs_pos_on : ∀ {x : Euc 2}, x ∈ Metric.ball (0 : Euc 2) 2 →
      0 < 1 - (1 / 4 : ℝ) * sq2 x ∧ 0 < s_fn x ∧ s_fn x ^ 2 = 1 - (1 / 4 : ℝ) * sq2 x := by
    intro x hx
    have hnorm_lt : ‖x‖ < 2 := by simpa [Metric.mem_ball] using hx
    have hsq_lt : sq2 x < 4 := by
      rw [hsq2_eq_norm]
      exact (pow_lt_pow_left₀ hnorm_lt (norm_nonneg x) two_ne_zero).trans_eq (by norm_num)
    have hrad : 0 < 1 - (1 / 4 : ℝ) * sq2 x := by linarith
    exact ⟨hrad, Real.sqrt_pos.mpr hrad, Real.sq_sqrt hrad.le⟩
  let p₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hlam_fderiv : ∀ x ∈ Metric.ball (0 : Euc 2) 2,
      DifferentiableAt ℝ lam x ∧ Function.Injective (fderiv ℝ lam x) ∧
      (fderiv ℝ lam x).normDet = 1 := by
    intro x hx
    obtain ⟨hrad_pos, hs_pos, hs_sq⟩ := hs_pos_on hx
    set s := s_fn x
    let A₀ : Euc 3 :=
      (s - x 0 ^ 2 / (4 * s)) • w₀ + (-x 0 * x 1 / (4 * s)) • w₁ + (-x 0) • v₀
    let A₁ : Euc 3 :=
      (-x 0 * x 1 / (4 * s)) • w₀ + (s - x 1 ^ 2 / (4 * s)) • w₁ + (-x 1) • v₀
    let L_x : Euc 2 →L[ℝ] Euc 3 := p₀.smulRight A₀ + p₁.smulRight A₁
    have hp₀ : HasFDerivAt (fun y : Euc 2 ↦ y 0) p₀ x := p₀.hasFDerivAt
    have hp₁ : HasFDerivAt (fun y : Euc 2 ↦ y 1) p₁ x := p₁.hasFDerivAt
    have hsq2_d : HasFDerivAt sq2 ((2 * x 0) • p₀ + (2 * x 1) • p₁) x :=
      ((hp₀.pow 2).add (hp₁.pow 2)).congr_fderiv (by ext u; simp [p₀, p₁])
    have hrad_d : HasFDerivAt (fun y ↦ 1 - (1 / 4 : ℝ) * sq2 y)
        ((-x 0 / 2) • p₀ + (-x 1 / 2) • p₁) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hsq2_d.const_mul (1 / 4 : ℝ))).congr_fderiv
        (by ext u; simp [p₀, p₁]; ring)
    have hs_d : HasFDerivAt s_fn ((-x 0 / (4 * s)) • p₀ + (-x 1 / (4 * s)) • p₁) x :=
      (hrad_d.sqrt hrad_pos.ne').congr_fderiv
        (by ext u; simp [p₀, p₁, s, s_fn]; field_simp [hs_pos.ne']; ring)
    have hg₀ : HasFDerivAt (fun y ↦ s_fn y * y 0)
        ((s - x 0 ^ 2 / (4 * s)) • p₀ + (-x 0 * x 1 / (4 * s)) • p₁) x :=
      (hs_d.mul hp₀).congr_fderiv (by ext u; simp [p₀, p₁]; field_simp [hs_pos.ne']; ring)
    have hg₁ : HasFDerivAt (fun y ↦ s_fn y * y 1)
        ((-x 0 * x 1 / (4 * s)) • p₀ + (s - x 1 ^ 2 / (4 * s)) • p₁) x :=
      (hs_d.mul hp₁).congr_fderiv (by ext u; simp [p₀, p₁]; field_simp [hs_pos.ne']; ring)
    have hg₂ : HasFDerivAt (fun y ↦ 1 - (1 / 2 : ℝ) * sq2 y)
        ((-x 0) • p₀ + (-x 1) • p₁) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hsq2_d.const_mul (1 / 2 : ℝ))).congr_fderiv
        (by ext u; simp [p₀, p₁]; ring)
    have hlam_d : HasFDerivAt lam L_x x :=
      (((hg₀.smul_const w₀).add (hg₁.smul_const w₁)).add (hg₂.smul_const v₀)).congr_fderiv
        (by ext u i; simp [L_x, A₀, A₁, p₀, p₁]; ring)
    have hLb0 : (L_x : Euc 2 →ₗ[ℝ] Euc 3) (b2 0) = A₀ := by simp [L_x, p₀, p₁, b2]
    have hLb1 : (L_x : Euc 2 →ₗ[ℝ] Euc 3) (b2 1) = A₁ := by simp [L_x, p₀, p₁, b2]
    have h4s2 : 4 * s ^ 2 = 4 - x 0 ^ 2 - x 1 ^ 2 := by dsimp only [sq2] at hs_sq; linarith
    have hg00 : 16 * s ^ 2 * ⟪A₀, A₀⟫ = 16 - x 1 ^ 2 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₀]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 * ((s - x 0 ^ 2 / (4 * s)) * (s - x 0 ^ 2 / (4 * s)) +
            (-x 0 * x 1 / (4 * s)) * (-x 0 * x 1 / (4 * s)) + (-x 0) * (-x 0)) =
          (4 * s ^ 2 - x 0 ^ 2) ^ 2 + x 0 ^ 2 * x 1 ^ 2 + 4 * (4 * s ^ 2) * x 0 ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hg11 : 16 * s ^ 2 * ⟪A₁, A₁⟫ = 16 - x 0 ^ 2 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₁]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 * ((-x 0 * x 1 / (4 * s)) * (-x 0 * x 1 / (4 * s)) +
            (s - x 1 ^ 2 / (4 * s)) * (s - x 1 ^ 2 / (4 * s)) + (-x 1) * (-x 1)) =
          x 0 ^ 2 * x 1 ^ 2 + (4 * s ^ 2 - x 1 ^ 2) ^ 2 + 4 * (4 * s ^ 2) * x 1 ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hg01 : 16 * s ^ 2 * ⟪A₀, A₁⟫ = x 0 * x 1 * (8 - x 0 ^ 2 - x 1 ^ 2) := by
      dsimp only [A₀, A₁]; rw [hin_basis3]
      have h1 : 16 * s ^ 2 * ((s - x 0 ^ 2 / (4 * s)) * (-x 0 * x 1 / (4 * s)) +
            (-x 0 * x 1 / (4 * s)) * (s - x 1 ^ 2 / (4 * s)) + (-x 0) * (-x 1)) =
          x 0 * x 1 * (2 * (4 * s ^ 2) + x 0 ^ 2 + x 1 ^ 2) := by
        field_simp [hs_pos.ne']; ring
      rw [h1, h4s2]; ring
    have hdet_sq : (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet ^ 2 = 1 ^ 2 := by
      have hsq := (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet_sq_eq_det_gram b2
      simp only [RCLike.ofReal_real_eq_id, id] at hsq
      rw [hsq, Matrix.det_fin_two]
      simp only [Matrix.gram_apply, Fin.isValue, hLb0, hLb1, real_inner_comm A₀ A₁]
      have hmul : 256 * s ^ 4 * (⟪A₀, A₀⟫ * ⟪A₁, A₁⟫ - ⟪A₀, A₁⟫ * ⟪A₀, A₁⟫) =
          256 * s ^ 4 * 1 ^ 2 := by
        calc 256 * s ^ 4 * (⟪A₀, A₀⟫ * ⟪A₁, A₁⟫ - ⟪A₀, A₁⟫ * ⟪A₀, A₁⟫)
            = (16 * s ^ 2 * ⟪A₀, A₀⟫) * (16 * s ^ 2 * ⟪A₁, A₁⟫) -
                (16 * s ^ 2 * ⟪A₀, A₁⟫) ^ 2 := by ring
          _ = 16 * (4 - x 0 ^ 2 - x 1 ^ 2) ^ 2 := by rw [hg00, hg11, hg01]; ring
          _ = 256 * s ^ 4 * 1 ^ 2 := by rw [← h4s2]; ring
      exact mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 256) (pow_pos hs_pos 4)).ne' hmul
    have hdet1 : (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet = 1 :=
      (sq_eq_sq₀ (L_x : Euc 2 →ₗ[ℝ] Euc 3).normDet_nonneg zero_le_one).mp hdet_sq
    have hL_inj : Function.Injective L_x :=
      LinearMap.ker_eq_bot.mp
        (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr
          (by rw [hdet1]; exact one_ne_zero)))
    rw [hlam_d.fderiv]
    exact ⟨hlam_d.differentiableAt, hL_inj, hdet1⟩
  have hlam_inj : Set.InjOn lam (Metric.ball (0 : Euc 2) 2) := by
    intro x hx y hy hxy
    have hinv : ⟪lam x, v₀⟫ = ⟪lam y, v₀⟫ := congrArg (⟪·, v₀⟫) hxy
    have hinw₀ : ⟪lam x, w₀⟫ = ⟪lam y, w₀⟫ := congrArg (⟪·, w₀⟫) hxy
    have hinw₁ : ⟪lam x, w₁⟫ = ⟪lam y, w₁⟫ := congrArg (⟪·, w₁⟫) hxy
    have h1 : ⟪lam x, v₀⟫ = 1 - (1 / 2 : ℝ) * sq2 x := by
      dsimp only [lam]
      simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 0 0 1
    have h2 : ⟪lam y, v₀⟫ = 1 - (1 / 2 : ℝ) * sq2 y := by
      dsimp only [lam]
      simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 0 0 1
    have hsq_eq : sq2 x = sq2 y := by linarith
    have hs_eq : s_fn x = s_fn y := by dsimp only [s_fn]; rw [hsq_eq]
    have hs_pos : 0 < s_fn x := (hs_pos_on hx).2.1
    have hx0_eq : s_fn x * x 0 = s_fn y * y 0 := by
      have ha : ⟪lam x, w₀⟫ = s_fn x * x 0 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 1 0 0
      have hb : ⟪lam y, w₀⟫ = s_fn y * y 0 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 1 0 0
      linarith
    have hx1_eq : s_fn x * x 1 = s_fn y * y 1 := by
      have ha : ⟪lam x, w₁⟫ = s_fn x * x 1 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 0 1 0
      have hb : ⟪lam y, w₁⟫ = s_fn y * y 1 := by
        dsimp only [lam]
        simpa using hin_basis3 (s_fn y * y 0) (s_fn y * y 1) (1 - (1 / 2 : ℝ) * sq2 y) 0 1 0
      linarith
    rw [← hs_eq] at hx0_eq hx1_eq
    ext i; fin_cases i
    · exact mul_left_cancel₀ hs_pos.ne' hx0_eq
    · exact mul_left_cancel₀ hs_pos.ne' hx1_eq
  -- Sector `S ⊂ B(0, 2)` whose Lambert image equals the open lune:
  let S : Set (Euc 2) :=
    {x | x ∈ Metric.ball (0 : Euc 2) 2 ∧ 0 < x 0 ∧
      0 < Real.cos φ * x 0 + Real.sin φ * x 1}
  have hS_sub : S ⊆ Metric.ball (0 : Euc 2) 2 := fun _ hx ↦ hx.1
  have hS_open : IsOpen S := by
    change IsOpen (Metric.ball (0 : Euc 2) 2 ∩
      ({x : Euc 2 | 0 < x 0} ∩ {x : Euc 2 | 0 < Real.cos φ * x 0 + Real.sin φ * x 1}))
    exact Metric.isOpen_ball.inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const
          ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))))
  let Lune : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    {x | 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫}
  have himg_eq : lam '' S = RoundSphere.coeEuc '' Lune := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨x, ⟨hxB, hx0, hx2⟩, rfl⟩
      obtain ⟨_, hs_pos, hs_sq⟩ := hs_pos_on hxB
      have hnz : ‖lam x‖ = 1 := by
        have hsq : ‖lam x‖ ^ 2 = 1 ^ 2 := by
          dsimp only [lam]; rw [hnorm_sq_basis3]
          have h1 : (s_fn x * x 0) ^ 2 + (s_fn x * x 1) ^ 2 = s_fn x ^ 2 * sq2 x := by
            dsimp only [sq2]; ring
          rw [h1, hs_sq]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hin1 : ⟪lam x, n₁⟫ = s_fn x * x 0 := by
        change ⟪lam x, w₀⟫ = _
        dsimp only [lam]
        simpa using hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x) 1 0 0
      have hin2 : ⟪lam x, n₂⟫ = s_fn x * (Real.cos φ * x 0 + Real.sin φ * x 1) := by
        rw [hn₂_eq]; dsimp only [lam]
        have h := hin_basis3 (s_fn x * x 0) (s_fn x * x 1) (1 - (1 / 2 : ℝ) * sq2 x)
          (Real.cos φ) (Real.sin φ) 0
        linarith
      exact ⟨mkUnitSphere (lam x) hnz,
        ⟨by rw [coeEuc_mkUnitSphere, hin1]; exact mul_pos hs_pos hx0,
         by rw [coeEuc_mkUnitSphere, hin2]; exact mul_pos hs_pos hx2⟩, rfl⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      set z := u.coeEuc
      have hnz : ‖z‖ = 1 := norm_coeEuc_unitSphere u
      set y₀ := ⟪z, w₀⟫
      set y₁ := ⟪z, w₁⟫
      set c := ⟪z, v₀⟫
      have hz_dec : z = y₀ • w₀ + y₁ • w₁ + c • v₀ :=
        euc3_orthonormal_decomp hw₀_norm hw₁_norm hv₀_norm hw₀₁ hw₀v hw₁v z
      have hy_sq : y₀ ^ 2 + y₁ ^ 2 + c ^ 2 = 1 := by
        have h1 : ‖z‖ ^ 2 = y₀ ^ 2 + y₁ ^ 2 + c ^ 2 := by rw [hz_dec, hnorm_sq_basis3]
        rw [hnz, one_pow] at h1; exact h1.symm
      have hy₀_pos : 0 < y₀ := hu1
      have h1c_pos : 0 < 1 + c := by
        have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg y₀, sq_nonneg y₁]
        have hc_ne : c ≠ -1 := fun h ↦ by
          rw [h] at hy_sq; nlinarith [sq_nonneg y₁]
        linarith [lt_of_le_of_ne hc_ge hc_ne.symm]
      set rfac := Real.sqrt (2 / (1 + c))
      have hrfac_pos : 0 < rfac := Real.sqrt_pos.mpr (div_pos two_pos h1c_pos)
      let x : Euc 2 := WithLp.toLp 2 ![rfac * y₀, rfac * y₁]
      have hx0 : x 0 = rfac * y₀ := rfl
      have hx1 : x 1 = rfac * y₁ := rfl
      have hx_sq : sq2 x = 2 * (1 - c) := by
        dsimp only [sq2]; rw [hx0, hx1, mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg zero_le_two h1c_pos.le)]
        have hy12 : y₀ ^ 2 + y₁ ^ 2 = 1 - c ^ 2 := by linarith
        have hfac : (2 / (1 + c)) * (y₀ ^ 2 + y₁ ^ 2) = 2 * (1 - c) := by
          rw [hy12]; field_simp [h1c_pos.ne']; ring
        linarith
      have hxB : x ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by rw [← hsq2_eq_norm, hx_sq]; linarith
        exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
      have hin2_y : 0 < Real.cos φ * y₀ + Real.sin φ * y₁ := by
        have h2 : ⟪z, n₂⟫ = Real.cos φ * y₀ + Real.sin φ * y₁ := by
          rw [hz_dec, hn₂_eq, hin_basis3]; ring
        linarith
      have hxS : x ∈ S := ⟨hxB, by rw [hx0]; exact mul_pos hrfac_pos hy₀_pos, by
        rw [hx0, hx1]
        have : Real.cos φ * (rfac * y₀) + Real.sin φ * (rfac * y₁) =
            rfac * (Real.cos φ * y₀ + Real.sin φ * y₁) := by ring
        rw [this]; exact mul_pos hrfac_pos hin2_y⟩
      refine ⟨x, hxS, ?_⟩
      have hs_x : s_fn x = Real.sqrt ((1 + c) / 2) := by
        dsimp only [s_fn]; rw [hx_sq]; congr 1; ring
      have hprod : s_fn x * rfac = 1 := by
        have hmul1 : ((1 + c) / 2) * (2 / (1 + c)) = 1 := by field_simp [h1c_pos.ne']
        rw [hs_x, ← Real.sqrt_mul (div_nonneg h1c_pos.le zero_le_two), hmul1, Real.sqrt_one]
      dsimp only [lam]
      rw [hx0, hx1, ← mul_assoc, hprod, one_mul, ← mul_assoc, hprod, one_mul, hx_sq]
      have hc_eq : 1 - (1 / 2 : ℝ) * (2 * (1 - c)) = c := by ring
      rw [hc_eq, ← hz_dec]
  -- Area formula: `roundSphereMeasure 2 0 1 Lune = volume S`:
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    hS_open.measurableSet (fun x hx ↦ (hlam_fderiv x (hS_sub hx)).1)
    (fun x hx ↦ (hlam_fderiv x (hS_sub hx)).2.1) (hlam_inj.mono hS_sub)
  have hdet_one : ∀ x ∈ S, ENNReal.ofReal ((fderiv ℝ lam x).normDet) = 1 := fun x hx ↦ by
    rw [(hlam_fderiv x (hS_sub hx)).2.2, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun hS_open.measurableSet hdet_one, setLIntegral_one,
    finrank_euclideanSpace_fin] at harea
  have hmeas_eq : roundSphereMeasure 2 (0 : Euc 3) 1 Lune = volume S := by
    rw [roundSphereMeasure_apply, ← himg_eq, ← harea]
  exact hmeas_eq.trans (lambert_lune_sector_volume hφ_pos hφ_lt_pi)

-- tier: T1
/-- **Girard's Theorem for Three Half-Spaces (Spherical Triangle Area)**: for any three unit
vectors `n₀, n₁, n₂ : Euc 3` with pairwise `|⟪nᵢ, nⱼ⟫| < 1`, the open spherical triangle
`{x ∈ S^2 | 0 < ⟪x, n₀⟫ ∧ 0 < ⟪x, n₁⟫ ∧ 0 < ⟪x, n₂⟫}` has `roundSphereMeasure 2 0 1` equal to
`2π - (arccos ⟪n₁, n₂⟫ + arccos ⟪n₂, n₀⟫ + arccos ⟪n₀, n₁⟫)`. -/
theorem roundSphereMeasure_triangle_girard {n₀ n₁ n₂ : Euc 3}
    (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (h01 : |⟪n₀, n₁⟫| < 1) (h12 : |⟪n₁, n₂⟫| < 1) (h20 : |⟪n₂, n₀⟫| < 1) :
    (roundSphereMeasure 2 (0 : Euc 3) 1
      {x : RoundSphere 2 (0 : Euc 3) 1 |
        0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫}).toReal =
      2 * Real.pi -
        (Real.arccos ⟪n₁, n₂⟫ + Real.arccos ⟪n₂, n₀⟫ + Real.arccos ⟪n₀, n₁⟫) := by
  have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
    isFiniteMeasure_roundSphereMeasure 2 0 one_pos
  set μ := roundSphereMeasure 2 (0 : Euc 3) 1
  -- The 8 open octants `oct s₀ s₁ s₂`:
  let oct (s₀ s₁ s₂ : ℝ) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    {x | 0 < s₀ * ⟪x.coeEuc, n₀⟫ ∧ 0 < s₁ * ⟪x.coeEuc, n₁⟫ ∧ 0 < s₂ * ⟪x.coeEuc, n₂⟫}
  have hoct_open : ∀ s₀ s₁ s₂, IsOpen (oct s₀ s₁ s₂) := fun s₀ s₁ s₂ ↦ by
    have hc : ∀ n : Euc 3, Continuous (fun x : RoundSphere 2 0 1 ↦ ⟪x.coeEuc, n⟫) := fun n ↦
      (continuous_subtype_val.comp RoundSphere.continuous_toSphere).inner continuous_const
    exact (isOpen_lt continuous_const (continuous_const.mul (hc n₀))).inter
      ((isOpen_lt continuous_const (continuous_const.mul (hc n₁))).inter
        (isOpen_lt continuous_const (continuous_const.mul (hc n₂))))
  have hoct_neg : ∀ s₀ s₁ s₂, μ (oct (-s₀) (-s₁) (-s₂)) = μ (oct s₀ s₁ s₂) := fun s₀ s₁ s₂ ↦ by
    have heq : oct (-s₀) (-s₁) (-s₂) =
        (fun x : RoundSphere 2 0 1 ↦
          mkUnitSphere (-x.coeEuc) (by rw [norm_neg]; exact norm_coeEuc_unitSphere x)) ''
          oct s₀ s₁ s₂ := by
      ext x; simp only [Set.mem_image, oct, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨mkUnitSphere (-x.coeEuc) (by rw [norm_neg]; exact norm_coeEuc_unitSphere x),
          ?_, by apply RoundSphere.ext; apply Subtype.ext; change -(-x.coeEuc) = x.coeEuc; simp⟩
        simp only [coeEuc_mkUnitSphere, inner_neg_left]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
      · rintro ⟨y, hy, rfl⟩
        simp only [coeEuc_mkUnitSphere, inner_neg_left]
        exact ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2]⟩
    rw [heq]; exact roundSphereMeasure_neg_image (oct s₀ s₁ s₂)
  -- Null great-circle union `Z`:
  let Z : Set (RoundSphere 2 0 1) :=
    {x | ⟪x.coeEuc, n₀⟫ = 0} ∪ {x | ⟪x.coeEuc, n₁⟫ = 0} ∪ {x | ⟪x.coeEuc, n₂⟫ = 0}
  have hZ_zero : μ Z = 0 :=
    measure_union_null (measure_union_null (roundSphereMeasure_greatCircle_eq_zero hn₀)
      (roundSphereMeasure_greatCircle_eq_zero hn₁)) (roundSphereMeasure_greatCircle_eq_zero hn₂)
  -- Measure of a lune split across a great circle:
  have hlune_split : ∀ (a b c : Euc 3), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → |⟪a, b⟫| < 1 →
      (μ {x | 0 < ⟪x.coeEuc, a⟫ ∧ 0 < ⟪x.coeEuc, b⟫ ∧ 0 < ⟪x.coeEuc, c⟫}).toReal +
      (μ {x | 0 < ⟪x.coeEuc, a⟫ ∧ 0 < ⟪x.coeEuc, b⟫ ∧ 0 < (-1 : ℝ) * ⟪x.coeEuc, c⟫}).toReal =
        2 * (Real.pi - Real.arccos ⟪a, b⟫) := by
    intro a b c ha hb hc hab
    let L := {x : RoundSphere 2 0 1 | 0 < ⟪x.coeEuc, a⟫ ∧ 0 < ⟪x.coeEuc, b⟫}
    let A := {x : RoundSphere 2 0 1 | 0 < ⟪x.coeEuc, a⟫ ∧ 0 < ⟪x.coeEuc, b⟫ ∧ 0 < ⟪x.coeEuc, c⟫}
    let B := {x : RoundSphere 2 0 1 |
      0 < ⟪x.coeEuc, a⟫ ∧ 0 < ⟪x.coeEuc, b⟫ ∧ 0 < (-1 : ℝ) * ⟪x.coeEuc, c⟫}
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hA hB ↦ by linarith [hA.2.2, hB.2.2]
    have hsub1 : A ∪ B ⊆ L := fun x hx ↦ hx.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
    have hsub2 : L ⊆ (A ∪ B) ∪ {x | ⟪x.coeEuc, c⟫ = 0} := fun x ⟨h1, h2⟩ ↦ by
      rcases lt_trichotomy ⟪x.coeEuc, c⟫ 0 with hneg | hzero | hpos
      · exact Or.inl (Or.inr ⟨h1, h2, by linarith⟩)
      · exact Or.inr hzero
      · exact Or.inl (Or.inl ⟨h1, h2, hpos⟩)
    have hmu_eq : μ L = μ A + μ B := by
      have hle1 : μ (A ∪ B) ≤ μ L := measure_mono hsub1
      have hle2 : μ L ≤ μ (A ∪ B) := (measure_mono hsub2).trans
        ((measure_union_le _ _).trans (by rw [roundSphereMeasure_greatCircle_eq_zero hc, add_zero]))
      have hB_open : IsOpen B := by
        have hcont : ∀ n : Euc 3, Continuous (fun x : RoundSphere 2 0 1 ↦ ⟪x.coeEuc, n⟫) := fun n ↦
          (continuous_subtype_val.comp RoundSphere.continuous_toSphere).inner continuous_const
        exact (isOpen_lt continuous_const (hcont a)).inter
          ((isOpen_lt continuous_const (hcont b)).inter
            (isOpen_lt continuous_const (continuous_const.mul (hcont c))))
      rw [le_antisymm hle2 hle1, measure_union hdisj hB_open.measurableSet]
    have hL_val : μ L = ENNReal.ofReal (2 * (Real.pi - Real.arccos ⟪a, b⟫)) :=
      roundSphereMeasure_lune_eq ha hb hab
    have hto := congrArg ENNReal.toReal (hL_val.symm.trans hmu_eq)
    rw [ENNReal.toReal_ofReal (by linarith [Real.arccos_le_pi ⟪a, b⟫]),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    exact hto.symm
  -- Apply `hlune_split` to all three pairs:
  set t := (μ (oct 1 1 1)).toReal
  set a := (μ (oct (-1) 1 1)).toReal
  set b := (μ (oct 1 (-1) 1)).toReal
  set c := (μ (oct 1 1 (-1))).toReal
  have hta : t + a = 2 * (Real.pi - Real.arccos ⟪n₁, n₂⟫) := by
    have h := hlune_split n₁ n₂ n₀ hn₁ hn₂ hn₀ h12
    have h1 : oct 1 1 1 = {x | 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫ ∧ 0 < ⟪x.coeEuc, n₀⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]; tauto
    have h2 : oct (-1) 1 1 =
        {x | 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫ ∧ 0 < (-1 : ℝ) * ⟪x.coeEuc, n₀⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]; tauto
    dsimp only [t, a]; rw [h1, h2]; exact h
  have htb : t + b = 2 * (Real.pi - Real.arccos ⟪n₂, n₀⟫) := by
    have h := hlune_split n₂ n₀ n₁ hn₂ hn₀ hn₁ h20
    have h1 : oct 1 1 1 = {x | 0 < ⟪x.coeEuc, n₂⟫ ∧ 0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < ⟪x.coeEuc, n₁⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]; tauto
    have h2 : oct 1 (-1) 1 =
        {x | 0 < ⟪x.coeEuc, n₂⟫ ∧ 0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < (-1 : ℝ) * ⟪x.coeEuc, n₁⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]; tauto
    dsimp only [t, b]; rw [h1, h2]; exact h
  have htc : t + c = 2 * (Real.pi - Real.arccos ⟪n₀, n₁⟫) := by
    have h := hlune_split n₀ n₁ n₂ hn₀ hn₁ hn₂ h01
    have h1 : oct 1 1 1 = {x | 0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]
    have h2 : oct 1 1 (-1) =
        {x | 0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < (-1 : ℝ) * ⟪x.coeEuc, n₂⟫} := by
      ext x; simp only [oct, Set.mem_ofPred_eq, one_mul]
    dsimp only [t, c]; rw [h1, h2]; exact h
  -- Total sphere measure `2 * (t + a + b + c) = 4π`:
  have htot : 2 * (t + a + b + c) = 4 * Real.pi := by
    -- Partition `S^2 \ Z` into the 8 pairwise disjoint octants:
    let U₁ := oct 1 1 1 ∪ oct (-1) 1 1 ∪ oct 1 (-1) 1 ∪ oct 1 1 (-1)
    let U₂ := oct (-1) (-1) (-1) ∪ oct 1 (-1) (-1) ∪ oct (-1) 1 (-1) ∪ oct (-1) (-1) 1
    have hdisj_oct : ∀ {p₀ p₁ p₂ q₀ q₁ q₂ : ℝ}, (p₀ = 1 ∨ p₀ = -1) → (p₁ = 1 ∨ p₁ = -1) →
        (p₂ = 1 ∨ p₂ = -1) → (q₀ = 1 ∨ q₀ = -1) → (q₁ = 1 ∨ q₁ = -1) → (q₂ = 1 ∨ q₂ = -1) →
        (p₀ ≠ q₀ ∨ p₁ ≠ q₁ ∨ p₂ ≠ q₂) → Disjoint (oct p₀ p₁ p₂) (oct q₀ q₁ q₂) := by
      intro p₀ p₁ p₂ q₀ q₁ q₂ hp0 hp1 hp2 hq0 hq1 hq2 hne
      refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      rcases hne with h0 | h1 | h2
      · rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl <;>
          first | exact h0 rfl | linarith [hx.1, hy.1]
      · rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
          first | exact h1 rfl | linarith [hx.2.1, hy.2.1]
      · rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
          first | exact h2 rfl | linarith [hx.2.2, hy.2.2]
    have hU₁_meas : μ U₁ = μ (oct 1 1 1) + μ (oct (-1) 1 1) +
        μ (oct 1 (-1) 1) + μ (oct 1 1 (-1)) := by
      have hd1 : Disjoint (oct 1 1 1) (oct (-1) 1 1) :=
        hdisj_oct (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
          (Or.inl (by norm_num))
      have hd2 : Disjoint (oct 1 1 1 ∪ oct (-1) 1 1) (oct 1 (-1) 1) :=
        Set.disjoint_union_left.mpr
          ⟨hdisj_oct (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
            (Or.inr (Or.inl (by norm_num))),
           hdisj_oct (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
            (Or.inl (by norm_num))⟩
      have hd3 : Disjoint (oct 1 1 1 ∪ oct (-1) 1 1 ∪ oct 1 (-1) 1) (oct 1 1 (-1)) :=
        Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr
            ⟨hdisj_oct (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inr (Or.inr (by norm_num))),
             hdisj_oct (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (Or.inr rfl) (Or.inl (by norm_num))⟩,
           hdisj_oct (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            (Or.inr rfl) (Or.inr (Or.inl (by norm_num)))⟩
      dsimp only [U₁]
      rw [measure_union hd3 (hoct_open _ _ _).measurableSet,
        measure_union hd2 (hoct_open _ _ _).measurableSet,
        measure_union hd1 (hoct_open _ _ _).measurableSet]
    have hU₂_meas : μ U₂ = μ (oct (-1) (-1) (-1)) + μ (oct 1 (-1) (-1)) +
        μ (oct (-1) 1 (-1)) + μ (oct (-1) (-1) 1) := by
      have hd1 : Disjoint (oct (-1) (-1) (-1)) (oct 1 (-1) (-1)) :=
        hdisj_oct (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
          (Or.inl (by norm_num))
      have hd2 : Disjoint (oct (-1) (-1) (-1) ∪ oct 1 (-1) (-1)) (oct (-1) 1 (-1)) :=
        Set.disjoint_union_left.mpr
          ⟨hdisj_oct (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
            (Or.inr (Or.inl (by norm_num))),
           hdisj_oct (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
            (Or.inl (by norm_num))⟩
      have hd3 : Disjoint (oct (-1) (-1) (-1) ∪ oct 1 (-1) (-1) ∪ oct (-1) 1 (-1))
          (oct (-1) (-1) 1) :=
        Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr
            ⟨hdisj_oct (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inr (Or.inr (by norm_num))),
             hdisj_oct (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
              (Or.inl rfl) (Or.inl (by norm_num))⟩,
           hdisj_oct (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
            (Or.inl rfl) (Or.inr (Or.inl (by norm_num)))⟩
      dsimp only [U₂]
      rw [measure_union hd3 (hoct_open _ _ _).measurableSet,
        measure_union hd2 (hoct_open _ _ _).measurableSet,
        measure_union hd1 (hoct_open _ _ _).measurableSet]
    have hU₂_eq : μ U₂ = μ U₁ := by
      rw [hU₂_meas, hU₁_meas]
      have h0 := hoct_neg 1 1 1
      have h1 := hoct_neg (-1) 1 1
      have h2 := hoct_neg 1 (-1) 1
      have h3 := hoct_neg 1 1 (-1)
      norm_num at h1 h2 h3
      rw [h0, h1, h2, h3]
    have hdisj_U : Disjoint U₁ U₂ := by
      refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
      rcases h1 with ((h1 | h1) | h1) | h1 <;> rcases h2 with ((h2 | h2) | h2) | h2 <;>
        first
          | linarith [h1.1, h2.1]
          | linarith [h1.2.1, h2.2.1]
          | linarith [h1.2.2, h2.2.2]
    have hU₂_open : IsOpen U₂ :=
      (((hoct_open _ _ _).union (hoct_open _ _ _)).union (hoct_open _ _ _)).union (hoct_open _ _ _)
    have hcov : (Set.univ : Set (RoundSphere 2 0 1)) ⊆ (U₁ ∪ U₂) ∪ Z := by
      intro x _
      rcases lt_trichotomy ⟪x.coeEuc, n₀⟫ 0 with h0n | h0z | h0p
      · rcases lt_trichotomy ⟪x.coeEuc, n₁⟫ 0 with h1n | h1z | h1p
        · rcases lt_trichotomy ⟪x.coeEuc, n₂⟫ 0 with h2n | h2z | h2p
          · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
        · exact Or.inr (Or.inl (Or.inr h1z))
        · rcases lt_trichotomy ⟪x.coeEuc, n₂⟫ 0 with h2n | h2z | h2p
          · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
      · exact Or.inr (Or.inl (Or.inl h0z))
      · rcases lt_trichotomy ⟪x.coeEuc, n₁⟫ 0 with h1n | h1z | h1p
        · rcases lt_trichotomy ⟪x.coeEuc, n₂⟫ 0 with h2n | h2z | h2p
          · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
        · exact Or.inr (Or.inl (Or.inr h1z))
        · rcases lt_trichotomy ⟪x.coeEuc, n₂⟫ 0 with h2n | h2z | h2p
          · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩))
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    have huniv_eq : μ Set.univ = μ (U₁ ∪ U₂) := by
      refine le_antisymm ((measure_mono hcov).trans ?_) (measure_mono (Set.subset_univ _))
      exact (measure_union_le _ _).trans (by rw [hZ_zero, add_zero])
    have h4pi : μ Set.univ = ENNReal.ofReal (4 * Real.pi) :=
      (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq (mkUnitSphere n₀ hn₀)).1
    rw [h4pi, measure_union hdisj_U hU₂_open.measurableSet, hU₂_eq, hU₁_meas] at huniv_eq
    have hto := congrArg ENNReal.toReal huniv_eq
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    linarith
  have hgoal_eq : (μ {x | 0 < ⟪x.coeEuc, n₀⟫ ∧ 0 < ⟪x.coeEuc, n₁⟫ ∧ 0 < ⟪x.coeEuc, n₂⟫}).toReal =
      t := by
    congr 2; ext x; simp [oct]
  rw [hgoal_eq]
  linarith

-- tier: T1
/-- **Angle Additivity in a 2D Positive Cone**: if unit vectors `a, b, c : Euc 3` are all
orthogonal to a unit vector `v` and `c = α • a + β • b` with `0 < α`, `0 < β`, then
`arccos ⟪a, b⟫ = arccos ⟪a, c⟫ + arccos ⟪c, b⟫`. -/
theorem arccos_inner_add_of_pos_cone {a b c : Euc 3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : |⟪a, b⟫| < 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc_eq : c = α • a + β • b) :
    Real.arccos ⟪a, b⟫ = Real.arccos ⟪a, c⟫ + Real.arccos ⟪c, b⟫ := by
  have hab_b := abs_lt.mp hab
  set φ := Real.arccos ⟪a, b⟫
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hab_b.2
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hab_b.1
  have hcos_φ : Real.cos φ = ⟪a, b⟫ := Real.cos_arccos hab_b.1.le hab_b.2.le
  have hsin_φ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  let u : Euc 3 := (Real.sin φ)⁻¹ • (b - Real.cos φ • a)
  have hu_orth : ⟪a, u⟫ = 0 := by
    dsimp [u]; rw [inner_smul_right, inner_sub_right, ← hcos_φ, inner_smul_right,
      real_inner_self_eq_norm_sq, ha]; ring
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_φ_pos), mul_pow,
        norm_sub_sq_real, hb, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs,
        inner_smul_right, real_inner_comm a b, ← hcos_φ]
      have hsc := Real.sin_sq_add_cos_sq φ
      field_simp [hsin_φ_pos.ne']; nlinarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hb_eq : b = Real.cos φ • a + Real.sin φ • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hsin_φ_pos.ne', one_smul, add_sub_cancel]
  have hc_au : c = (α + β * Real.cos φ) • a + (β * Real.sin φ) • u := by
    rw [hc_eq, hb_eq]; module
  set p := α + β * Real.cos φ
  set q := β * Real.sin φ
  have hq_pos : 0 < q := mul_pos hβ hsin_φ_pos
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have hsq : ‖c‖ ^ 2 = p ^ 2 + q ^ 2 := by
      rw [hc_au, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, ha, hu_norm, real_inner_smul_left, inner_smul_right,
        hu_orth]
      ring
    rw [hc, one_pow] at hsq; exact hsq.symm
  have hac : ⟪a, c⟫ = p := by
    rw [hc_au, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ha, hu_orth]; ring
  have hcb : ⟪c, b⟫ = p * Real.cos φ + q * Real.sin φ := by
    rw [hc_au, hb_eq]
    have hua : ⟪u, a⟫ = 0 := (real_inner_comm a u).trans hu_orth
    have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hsm : ∀ (c₁ c₂ : ℝ) (x y : Euc 3), ⟪c₁ • x, c₂ • y⟫ = c₁ * c₂ * ⟪x, y⟫ :=
      fun c₁ c₂ x y ↦ by rw [real_inner_smul_left, inner_smul_right, mul_assoc]
    rw [inner_add_left, inner_add_right, inner_add_right, hsm, hsm, hsm, hsm,
      haa, huu, hu_orth, hua]; ring
  set θ := Real.arccos p
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg p
  have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi p
  have hp_le : |p| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg q]⟩
  have hcos_θ : Real.cos θ = p := Real.cos_arccos (abs_le.mp hp_le).1 (abs_le.mp hp_le).2
  have hsin_θ : Real.sin θ = q := by
    have hsq : Real.sin θ ^ 2 = q ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; rw [hcos_θ] at hsc; linarith
    exact (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ_pi) hq_pos.le).mp hsq
  have hθ_le_φ : θ ≤ φ := by
    by_contra hgt; push Not at hgt
    have hsin_sub : 0 < Real.sin (θ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hval : Real.sin (θ - φ) = -(α * Real.sin φ) := by
      rw [Real.sin_sub, hsin_θ, hcos_θ]; dsimp [p, q]; ring
    linarith [mul_pos hα hsin_φ_pos]
  have hcb_cos : ⟪c, b⟫ = Real.cos (φ - θ) := by
    rw [hcb, Real.cos_sub, hcos_θ, hsin_θ]; ring
  rw [hac, hcb_cos, Real.arccos_cos (sub_nonneg.mpr hθ_le_φ) (by linarith)]
  ring

/-- Strictly convex spherical `m`-gon (`m ≥ 3`) lying in an open hemisphere `H_{m₀}`, given by
cyclically ordered vertices `v : Fin m → RoundSphere 2 0 1` in CCW orientation. -/
structure ConvexHemiSpherePoly (m : ℕ) where
  hm : 3 ≤ m
  m₀ : Euc 3
  hm₀ : ‖m₀‖ = 1
  v : Fin m → RoundSphere 2 (0 : Euc 3) 1
  hv_hemi : ∀ i : Fin m, 0 < ⟪(v i).coeEuc, m₀⟫
  hstrict : ∀ (i k : Fin m), k ≠ i → k ≠ cycNextFin (by omega) i →
    0 < ⟪(v k).coeEuc, cross3 (v i).coeEuc (v (cycNextFin (by omega) i)).coeEuc⟫

-- tier: T1
/-- Positivity of `m` for any `ConvexHemiSpherePoly m`. -/
theorem ConvexHemiSpherePoly.hm_pos {m : ℕ} (P : ConvexHemiSpherePoly m) : 0 < m := by
  have := P.hm; omega

/-- Inward unit normal `n i = unit(v i × v (i + 1))` of side `i` of a `ConvexHemiSpherePoly`. -/
def ConvexHemiSpherePoly.inwardNormal {m : ℕ} (P : ConvexHemiSpherePoly m) (i : Fin m) : Euc 3 :=
  let c := cross3 (P.v i).coeEuc (P.v (cycNextFin P.hm_pos i)).coeEuc
  ‖c‖⁻¹ • c

/-- Open spherical interior `{x ∈ S^2 | ∀ i, 0 < ⟪x, n i⟫}` of a `ConvexHemiSpherePoly`. -/
def ConvexHemiSpherePoly.openInterior {m : ℕ} (P : ConvexHemiSpherePoly m) :
    Set (RoundSphere 2 (0 : Euc 3) 1) :=
  {x | ∀ i : Fin m, 0 < ⟪x.coeEuc, P.inwardNormal i⟫}

-- tier: T1
theorem ConvexHemiSpherePoly.cross_pos_and_unit {m : ℕ} (P : ConvexHemiSpherePoly m) (i : Fin m) :
    0 < ‖cross3 (P.v i).coeEuc (P.v (cycNextFin P.hm_pos i)).coeEuc‖ ∧
    ‖P.inwardNormal i‖ = 1 ∧
    ⟪(P.v i).coeEuc, P.inwardNormal i⟫ = 0 ∧
    ⟪(P.v (cycNextFin P.hm_pos i)).coeEuc, P.inwardNormal i⟫ = 0 ∧
    (∀ k : Fin m, k ≠ i → k ≠ cycNextFin P.hm_pos i → 0 < ⟪(P.v k).coeEuc, P.inwardNormal i⟫) := by
  have hm0 : 0 < m := P.hm_pos
  have hne2 : cycNextFin hm0 (cycNextFin hm0 i) ≠ i ∧
      cycNextFin hm0 (cycNextFin hm0 i) ≠ cycNextFin hm0 i := by
    have hi := i.2; have hm3 := P.hm
    have h1 : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.1 + 1 = m by omega, Nat.mod_self]
    have h2 : ((i.1 + 1) % m + 1) % m =
        if i.1 + 2 < m then i.1 + 2 else i.1 + 2 - m := by
      rw [h1]
      split_ifs with h1' h2'
      · exact Nat.mod_eq_of_lt h2'
      · rw [show i.1 + 1 + 1 = m by omega, Nat.mod_self]; omega
      · omega
      · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
      simp only [cycNextFin] at hval <;> rw [h2] at hval
    · split_ifs at hval <;> omega
    · rw [h1] at hval; split_ifs at hval <;> omega
  have hpos_in := P.hstrict i (cycNextFin hm0 (cycNextFin hm0 i)) hne2.1 hne2.2
  set c := cross3 (P.v i).coeEuc (P.v (cycNextFin hm0 i)).coeEuc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at hpos_in; exact lt_irrefl 0 hpos_in
  have hunit : ‖P.inwardNormal i‖ = 1 := by
    change ‖‖c‖⁻¹ • c‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']
  have h01 : ⟪(P.v i).coeEuc, P.inwardNormal i⟫ = 0 := by
    change ⟪(P.v i).coeEuc, ‖c‖⁻¹ • c⟫ = 0
    rw [inner_smul_right, real_inner_comm, (cross3_cramer_and_wallJump _ _ 0 0).1, mul_zero]
  have h02 : ⟪(P.v (cycNextFin hm0 i)).coeEuc, P.inwardNormal i⟫ = 0 := by
    change ⟪(P.v (cycNextFin hm0 i)).coeEuc, ‖c‖⁻¹ • c⟫ = 0
    rw [inner_smul_right, real_inner_comm, (cross3_cramer_and_wallJump _ _ 0 0).2.1, mul_zero]
  have hk_pos : ∀ k : Fin m, k ≠ i → k ≠ cycNextFin hm0 i →
      0 < ⟪(P.v k).coeEuc, P.inwardNormal i⟫ :=
    fun k hki hkni ↦ by
      change 0 < ⟪(P.v k).coeEuc, ‖c‖⁻¹ • c⟫
      rw [inner_smul_right]
      exact mul_pos (inv_pos.mpr hc_pos) (P.hstrict i k hki hkni)
  exact ⟨hc_pos, hunit, h01, h02, hk_pos⟩

-- tier: T1
/-- For any three vectors `v, a, b : Euc 3` with `‖v‖ = 1`, `‖a‖ = 1`, `‖b‖ = 1`,
`⟪v, a⟫ = 0`, `⟪v, b⟫ = 0`, if `a ≠ b` and `a ≠ -b` then `⟪cross3 v a, b⟫ ≠ 0`. -/
theorem inner_cross3_ne_zero_of_orth_unit {v a b : Euc 3}
    (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hva : ⟪v, a⟫ = 0) (hvb : ⟪v, b⟫ = 0) (hab : |⟪a, b⟫| < 1) :
    ⟪cross3 v a, b⟫ ≠ 0 := by
  have h1 : ‖cross3 v a‖ = 1 := by
    have hsq : ‖cross3 v a‖ ^ 2 = 1 := by rw [norm_cross3_sq, hv, ha, hva]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cross3 v a)])
  have hva_c : ⟪a, cross3 v a⟫ = 0 := by
    rw [real_inner_comm]; exact (cross3_cramer_and_wallJump v a 0 0).2.1
  have hvv_c : ⟪v, cross3 v a⟫ = 0 := by
    rw [real_inner_comm]; exact (cross3_cramer_and_wallJump v a 0 0).1
  have hdec := euc3_orthonormal_decomp ha h1 hv hva_c (by rw [real_inner_comm, hva])
    (by rw [real_inner_comm, hvv_c]) b
  intro h0
  have hb_eq : b = ⟪b, a⟫ • a := by
    have hvb' : ⟪b, v⟫ = 0 := (real_inner_comm v b).trans hvb
    have hc' : ⟪b, cross3 v a⟫ = 0 := (real_inner_comm (cross3 v a) b).trans h0
    rw [hvb', hc', zero_smul, zero_smul, add_zero, add_zero] at hdec
    exact hdec
  have hsq : ‖b‖ ^ 2 = ⟪a, b⟫ ^ 2 := by
    conv_lhs => rw [hb_eq]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, one_pow, mul_one, real_inner_comm]
  rw [hb, one_pow] at hsq
  have hlt := abs_lt.mp hab
  nlinarith

-- tier: T1
/-- Consecutive inward normals of a `ConvexHemiSpherePoly m` satisfy `|⟪n (i - 1), n i⟫| < 1`. -/
theorem ConvexHemiSpherePoly.pair_inner_lt_one {m : ℕ} (P : ConvexHemiSpherePoly m) (i : Fin m) :
    |⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫| < 1 := by
  have hm0 : 0 < m := P.hm_pos
  set ip := cycPrevFin hm0 i
  set inxt := cycNextFin hm0 i
  have hip_nxt : cycNextFin hm0 ip = i := (cycNextFin_cycPrevFin hm0 i).1
  have hinxt_ne : inxt ≠ ip ∧ inxt ≠ i := by
    have hi := i.2; have hm3 := P.hm
    have hnxt : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.1 + 1 = m by omega, Nat.mod_self]
    have hprv : (i.1 + m - 1) % m = if i.1 = 0 then m - 1 else i.1 - 1 := by
      split_ifs with h0
      · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
      simp only [inxt, ip, cycNextFin, cycPrevFin] at hval
    · rw [hnxt, hprv] at hval; split_ifs at hval <;> omega
    · rw [hnxt] at hval; split_ifs at hval <;> omega
  obtain ⟨_, hnp_u, _, _, hkp⟩ := P.cross_pos_and_unit ip
  obtain ⟨hcn, hnn_u, _, _, _⟩ := P.cross_pos_and_unit i
  have hpos_det : 0 < ⟪(P.v inxt).coeEuc, P.inwardNormal ip⟫ :=
    hkp inxt hinxt_ne.1 (hip_nxt.symm ▸ hinxt_ne.2)
  set ci := cross3 (P.v i).coeEuc (P.v inxt).coeEuc
  have hcr : cross3 (P.inwardNormal ip) (P.inwardNormal i) =
      (‖ci‖⁻¹ * ⟪(P.v inxt).coeEuc, P.inwardNormal ip⟫) • (P.v i).coeEuc := by
    change cross3 (P.inwardNormal ip) (‖ci‖⁻¹ • ci) = _
    rw [cross3_smul_right, show ci = cross3 (P.v i).coeEuc (P.v inxt).coeEuc from rfl,
      cross3_cross3, real_inner_comm (P.v inxt).coeEuc (P.inwardNormal ip)]
    have h0i : ⟪P.inwardNormal ip, (P.v i).coeEuc⟫ = 0 := by
      rw [real_inner_comm, ← hip_nxt]; exact (P.cross_pos_and_unit ip).2.2.2.1
    rw [h0i, zero_smul, sub_zero, smul_smul]
  have hcr_ne : cross3 (P.inwardNormal ip) (P.inwardNormal i) ≠ 0 := by
    rw [hcr]
    exact smul_ne_zero (mul_pos (inv_pos.mpr hcn) hpos_det).ne'
      (fun h0 ↦ by
        have := norm_coeEuc_unitSphere (P.v i)
        rw [h0, norm_zero] at this; norm_num at this)
  have hsq : 0 < 1 - ⟪P.inwardNormal ip, P.inwardNormal i⟫ ^ 2 := by
    have h1 := norm_cross3_sq (P.inwardNormal ip) (P.inwardNormal i)
    rw [hnp_u, hnn_u] at h1
    have hpos_n : 0 < ‖cross3 (P.inwardNormal ip) (P.inwardNormal i)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hcr_ne) 2
    linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

-- tier: T1
/-- Pure finite-sum bookkeeping identity for ear-slicing angle addition (`m ≥ 4`). -/
theorem earSplit_angle_sum_helper {m : ℕ} {α β : ℝ} (hm4 : 4 ≤ m) (fP : Fin m → ℝ)
    (fQ : Fin (m - 1) → ℝ)
    (hQ0 : fQ ⟨0, by omega⟩ = fP ⟨0, by omega⟩ + α)
    (hQ1 : fQ ⟨1, by omega⟩ = β + fP ⟨2, by omega⟩)
    (htail : ∀ j : Fin (m - 1), 2 ≤ j.1 → fQ j = fP ⟨j.1 + 1, by omega⟩) :
    ((Real.pi - α) + fP ⟨1, by omega⟩ + (Real.pi - β)) + (∑ j : Fin (m - 1), fQ j) =
      2 * Real.pi + ∑ i : Fin m, fP i := by
  have hQ_eq : ∑ j : Fin (m - 1), fQ j =
      fQ ⟨0, by omega⟩ + fQ ⟨1, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ 2 ≤ j.1), fQ j := by
    have h1 : (Finset.univ : Finset (Fin (m - 1))) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
          (Finset.univ.filter (fun j : Fin (m - 1) ↦ 2 ≤ j.1))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_ne j.1 0 with h0 | h0
      · exact Or.inl (Fin.ext h0)
      · rcases eq_or_ne j.1 1 with h1' | h1'
        · exact Or.inr (Or.inl (Fin.ext h1'))
        · exact Or.inr (Or.inr (by omega))
    have h0n : (⟨0, by omega⟩ : Fin (m - 1)) ∉
        insert ⟨1, by omega⟩ (Finset.univ.filter (fun j : Fin (m - 1) ↦ 2 ≤ j.1)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have h1n : (⟨1, by omega⟩ : Fin (m - 1)) ∉
        Finset.univ.filter (fun j : Fin (m - 1) ↦ 2 ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    conv_lhs => rw [h1, Finset.sum_insert h0n, Finset.sum_insert h1n]
    ring
  have hP_eq : ∑ i : Fin m, fP i =
      fP ⟨0, by omega⟩ + fP ⟨1, by omega⟩ + fP ⟨2, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1), fP i := by
    have h1 : (Finset.univ : Finset (Fin m)) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
          (Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1)))) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_ne i.1 0 with h0 | h0
      · exact Or.inl (Fin.ext h0)
      · rcases eq_or_ne i.1 1 with h1' | h1'
        · exact Or.inr (Or.inl (Fin.ext h1'))
        · rcases eq_or_ne i.1 2 with h2' | h2'
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h2')))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
    have h0n : (⟨0, by omega⟩ : Fin m) ∉ insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
        (Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1))) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have h1n : (⟨1, by omega⟩ : Fin m) ∉ insert ⟨2, by omega⟩
        (Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have h2n : (⟨2, by omega⟩ : Fin m) ∉
        Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    conv_lhs => rw [h1, Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n]
    ring
  have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ 2 ≤ j.1), fQ j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 3 ≤ i.1), fP i := by
    refine Finset.sum_nbij (fun j : Fin (m - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact htail j hj
  rw [hQ_eq, hP_eq, htail_eq, hQ0, hQ1]; ring

-- tier: T1
/-- Index embedding `Fin (m - 1) → Fin m` skipping vertex `1` for ear-slicing (`m ≥ 4`). -/
def earSplitEmb {m : ℕ} (hm4 : 4 ≤ m) (j : Fin (m - 1)) : Fin m :=
  if j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩

-- tier: T1
/-- Helper data for ear-slicing `P : ConvexHemiSpherePoly m` (`m ≥ 4`) along diagonal `(v 0, v 2)`:
constructs the ear triangle `T`, remainder `(m - 1)`-gon `Q`, and diagonal normal `d`, together with
normal identifications and positive-cone decompositions at `v 0` and `v 2`. -/
theorem ConvexHemiSpherePoly.earSplit_cones {m : ℕ} (P : ConvexHemiSpherePoly m) (hm4 : 4 ≤ m) :
    ∃ (T : ConvexHemiSpherePoly 3) (Q : ConvexHemiSpherePoly (m - 1)) (d : Euc 3),
      T.m₀ = P.m₀ ∧ Q.m₀ = P.m₀ ∧
      d = ‖cross3 (P.v ⟨0, by omega⟩).coeEuc (P.v ⟨2, by omega⟩).coeEuc‖⁻¹ •
        cross3 (P.v ⟨0, by omega⟩).coeEuc (P.v ⟨2, by omega⟩).coeEuc ∧
      0 < ⟪cross3 (P.v ⟨0, by omega⟩).coeEuc (P.v ⟨1, by omega⟩).coeEuc,
        (P.v ⟨2, by omega⟩).coeEuc⟫ ∧
      0 < ‖cross3 (P.v ⟨0, by omega⟩).coeEuc (P.v ⟨2, by omega⟩).coeEuc‖ ∧ ‖d‖ = 1 ∧
      T.inwardNormal ⟨0, by omega⟩ = P.inwardNormal ⟨0, by omega⟩ ∧
      T.inwardNormal ⟨1, by omega⟩ = P.inwardNormal ⟨1, by omega⟩ ∧
      T.inwardNormal ⟨2, by omega⟩ = -d ∧
      Q.inwardNormal ⟨0, by omega⟩ = d ∧
      (∀ j : Fin (m - 1), j.1 ≠ 0 → Q.inwardNormal j = P.inwardNormal (earSplitEmb hm4 j)) ∧
      |⟪P.inwardNormal ⟨m - 1, by omega⟩, d⟫| < 1 ∧ |⟪d, P.inwardNormal ⟨2, by omega⟩⟫| < 1 ∧
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        P.inwardNormal ⟨0, by omega⟩ = α • P.inwardNormal ⟨m - 1, by omega⟩ + β • d) ∧
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        P.inwardNormal ⟨1, by omega⟩ = α • d + β • P.inwardNormal ⟨2, by omega⟩) := by
  have hm0 : 0 < m := P.hm_pos
  have hm1_pos : 0 < m - 1 := by omega
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  set v0 := P.v i0
  set v1 := P.v i1
  set v2 := P.v i2
  have hnxt0 : cycNextFin hm0 i0 = i1 := Fin.ext (by
    dsimp [cycNextFin, i0, i1]; exact Nat.mod_eq_of_lt (by omega))
  have hnxt1 : cycNextFin hm0 i1 = i2 := Fin.ext (by
    dsimp [cycNextFin, i1, i2]; exact Nat.mod_eq_of_lt (by omega))
  have hnxt_last : cycNextFin hm0 ilast = i0 := Fin.ext (by
    dsimp [cycNextFin, ilast, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
  have hdet012 : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
    rw [real_inner_comm]
    have h := P.hstrict i0 i2
      (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
      (by rw [hnxt0]; intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
    rwa [hnxt0] at h
  have hcyc012 : ⟪v1.coeEuc, cross3 v2.coeEuc v0.coeEuc⟫ =
      ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
    rw [real_inner_comm]
    exact (cross3_cramer_and_wallJump v0.coeEuc v1.coeEuc v2.coeEuc 0).2.2.2.2.1
  have hanti_02 : cross3 v2.coeEuc v0.coeEuc = -cross3 v0.coeEuc v2.coeEuc :=
    (cross3_cramer_and_wallJump v0.coeEuc v2.coeEuc 0 0).2.2.1
  have hd_v1_neg : ⟪v1.coeEuc, cross3 v0.coeEuc v2.coeEuc⟫ < 0 := by
    rw [hanti_02, inner_neg_right] at hcyc012; linarith
  have hd_pos : 0 < ‖cross3 v0.coeEuc v2.coeEuc‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at hd_v1_neg; exact lt_irrefl 0 hd_v1_neg
  let d : Euc 3 := ‖cross3 v0.coeEuc v2.coeEuc‖⁻¹ • cross3 v0.coeEuc v2.coeEuc
  have hd_unit : ‖d‖ = 1 := by
    dsimp [d]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
      inv_mul_cancel₀ hd_pos.ne']
  have hd_v1 : ⟪v1.coeEuc, d⟫ < 0 := by
    dsimp [d]; rw [inner_smul_right]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) hd_v1_neg
  have hv0_d : ⟪v0.coeEuc, d⟫ = 0 := by
    dsimp [d]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump _ _ 0 0).1, mul_zero]
  have hv2_d : ⟪v2.coeEuc, d⟫ = 0 := by
    dsimp [d]; rw [inner_smul_right, real_inner_comm,
      (cross3_cramer_and_wallJump _ _ 0 0).2.1, mul_zero]
  have hd_vk_pos : ∀ k : Fin m, 3 ≤ k.1 → 0 < ⟪(P.v k).coeEuc, cross3 v0.coeEuc v2.coeEuc⟫ := by
    intro k hk3
    have hc := ((cross3_cramer_and_wallJump v0.coeEuc v1.coeEuc v2.coeEuc
      (P.v k).coeEuc).2.2.2.2.2 hdet012.ne').1
    have hα : 0 < ⟪cross3 v1.coeEuc v2.coeEuc, (P.v k).coeEuc⟫ := by
      rw [real_inner_comm]
      have h := P.hstrict i1 k (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
        (by rw [hnxt1]; intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega)
      rwa [hnxt1] at h
    have hγ : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, (P.v k).coeEuc⟫ := by
      rw [real_inner_comm]
      have h := P.hstrict i0 k (by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
        (by rw [hnxt0]; intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
      rwa [hnxt0] at h
    have hkn := P.cross_pos_and_unit k
    have hdot := congrArg (⟪·, P.inwardNormal k⟫) hc
    simp only [inner_add_left, real_inner_smul_left, hkn.2.2.1] at hdot
    have hv1_nk : 0 < ⟪v1.coeEuc, P.inwardNormal k⟫ :=
      hkn.2.2.2.2 i1 (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
        (by
          intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin, i1] at hval
          have hk_lt := k.2
          by_cases hlast : k.1 + 1 = m
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega)
    have hv2_nk : 0 < ⟪v2.coeEuc, P.inwardNormal k⟫ :=
      hkn.2.2.2.2 i2 (by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega)
        (by
          intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin, i2] at hval
          have hk_lt := k.2
          by_cases hlast : k.1 + 1 = m
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega)
    have hv0_nk : 0 ≤ ⟪v0.coeEuc, P.inwardNormal k⟫ := by
      by_cases hn0 : cycNextFin P.hm_pos k = i0
      · dsimp only [v0]; rw [← hn0, hkn.2.2.2.1]
      · exact (hkn.2.2.2.2 i0 (by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
          (Ne.symm hn0)).le
    have hβ_neg : ⟪cross3 v2.coeEuc v0.coeEuc, (P.v k).coeEuc⟫ /
        ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ < 0 := by
      have ha_pos : 0 < ⟪cross3 v1.coeEuc v2.coeEuc, (P.v k).coeEuc⟫ /
          ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := div_pos hα hdet012
      have hg_pos : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, (P.v k).coeEuc⟫ /
          ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := div_pos hγ hdet012
      nlinarith
    have hnum_neg : ⟪cross3 v2.coeEuc v0.coeEuc, (P.v k).coeEuc⟫ < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ ⟪cross3 v2.coeEuc v0.coeEuc, (P.v k).coeEuc⟫ /
          ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := div_nonneg hge hdet012.le
      linarith
    rw [hanti_02, inner_neg_left, real_inner_comm] at hnum_neg; linarith
  let T : ConvexHemiSpherePoly 3 :=
    { hm := le_rfl
      m₀ := P.m₀
      hm₀ := P.hm₀
      v := ![v0, v1, v2]
      hv_hemi := fun i ↦ by fin_cases i <;> exact P.hv_hemi _
      hstrict := fun i k hki hkni ↦ by
        fin_cases i <;> fin_cases k <;> simp [cycNextFin] at hki hkni ⊢
        · rw [real_inner_comm]; exact hdet012
        · have h := P.hstrict i1 i0
            (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
            (by rw [hnxt1]; intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
          rwa [hnxt1] at h
        · rw [hcyc012]; exact hdet012 }
  let emb : Fin (m - 1) → Fin m := earSplitEmb hm4
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ heq
    apply Fin.ext
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · omega
    · have hv := congrArg Fin.val heq; simp [emb, earSplitEmb, h1, h2] at hv
    · have hv := congrArg Fin.val heq; simp [emb, earSplitEmb, h1, h2] at hv
    · have hv := congrArg Fin.val heq; simp [emb, earSplitEmb, h1, h2] at hv; omega
  have hemb_nxt : ∀ j : Fin (m - 1), j.1 ≠ 0 →
      emb (cycNextFin hm1_pos j) = cycNextFin hm0 (emb j) := by
    intro j hj0
    apply Fin.ext
    by_cases hlast : j.1 + 1 = m - 1
    · have h1 : (cycNextFin hm1_pos j).1 = 0 := by dsimp [cycNextFin]; rw [hlast, Nat.mod_self]
      have h2 : (cycNextFin hm0 (emb j)).1 = 0 := by
        dsimp [cycNextFin]; simp only [emb, earSplitEmb, hj0, ↓reduceIte]
        rw [show j.1 + 1 + 1 = m by omega, Nat.mod_self]
      rw [h2]; simp [emb, earSplitEmb, h1]
    · have h1 : (cycNextFin hm1_pos j).1 = j.1 + 1 := by
        dsimp [cycNextFin]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (cycNextFin hm0 (emb j)).1 = j.1 + 2 := by
        dsimp [cycNextFin]; simp only [emb, earSplitEmb, hj0, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h2]; simp [emb, earSplitEmb, h1]
  let Q : ConvexHemiSpherePoly (m - 1) :=
    { hm := by omega
      m₀ := P.m₀
      hm₀ := P.hm₀
      v := fun j ↦ P.v (emb j)
      hv_hemi := fun j ↦ P.hv_hemi (emb j)
      hstrict := fun j k hkj hknj ↦ by
        by_cases hj0 : j.1 = 0
        · have hej : emb j = i0 := by simp [emb, earSplitEmb, hj0, i0]
          have hnxt_j : emb (cycNextFin hm1_pos j) = i2 := by
            have hval : (cycNextFin hm1_pos j).1 = 1 := by
              dsimp [cycNextFin]; rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            apply Fin.ext; simp [emb, earSplitEmb, hval, i2]
          have hk3 : 3 ≤ (emb k).1 := by
            have hk0 : k.1 ≠ 0 := fun h0 ↦ hkj (Fin.ext (h0.trans hj0.symm))
            have hk1 : k.1 ≠ 1 := fun h1 ↦ hknj (Fin.ext (by
              dsimp [cycNextFin]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]; exact h1))
            simp only [emb, earSplitEmb, hk0, ↓reduceIte]; omega
          rw [hej, hnxt_j]; exact hd_vk_pos (emb k) hk3
        · rw [hemb_nxt j hj0]
          exact P.hstrict (emb j) (emb k) (fun h ↦ hkj (hemb_inj h))
            (fun h ↦ hknj (hemb_inj (h.trans (hemb_nxt j hj0).symm))) }
  have hTn0 : T.inwardNormal ⟨0, by omega⟩ = P.inwardNormal i0 := by
    have ht0 : cycNextFin T.hm_pos ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
    change ‖cross3 (T.v ⟨0, by omega⟩).coeEuc
        (T.v (cycNextFin T.hm_pos ⟨0, by omega⟩)).coeEuc‖⁻¹ •
      cross3 (T.v ⟨0, by omega⟩).coeEuc (T.v (cycNextFin T.hm_pos ⟨0, by omega⟩)).coeEuc =
      ‖cross3 (P.v i0).coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc‖⁻¹ •
      cross3 (P.v i0).coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc
    rw [ht0, hnxt0]; rfl
  have hTn1 : T.inwardNormal ⟨1, by omega⟩ = P.inwardNormal i1 := by
    have ht1 : cycNextFin T.hm_pos ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext rfl
    change ‖cross3 (T.v ⟨1, by omega⟩).coeEuc
        (T.v (cycNextFin T.hm_pos ⟨1, by omega⟩)).coeEuc‖⁻¹ •
      cross3 (T.v ⟨1, by omega⟩).coeEuc (T.v (cycNextFin T.hm_pos ⟨1, by omega⟩)).coeEuc =
      ‖cross3 (P.v i1).coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc‖⁻¹ •
      cross3 (P.v i1).coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc
    rw [ht1, hnxt1]; rfl
  have hTn2 : T.inwardNormal ⟨2, by omega⟩ = -d := by
    have ht2 : cycNextFin T.hm_pos ⟨2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [cycNextFin])
    change ‖cross3 (T.v ⟨2, by omega⟩).coeEuc
        (T.v (cycNextFin T.hm_pos ⟨2, by omega⟩)).coeEuc‖⁻¹ •
      cross3 (T.v ⟨2, by omega⟩).coeEuc (T.v (cycNextFin T.hm_pos ⟨2, by omega⟩)).coeEuc = -d
    rw [ht2]
    change ‖cross3 v2.coeEuc v0.coeEuc‖⁻¹ • cross3 v2.coeEuc v0.coeEuc = -d
    rw [hanti_02, norm_neg, smul_neg]
  have hQn0 : Q.inwardNormal ⟨0, by omega⟩ = d := by
    have hnxt : cycNextFin Q.hm_pos ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [cycNextFin]; exact Nat.mod_eq_of_lt (by omega))
    have he0 : emb ⟨0, by omega⟩ = i0 := Fin.ext (by simp [emb, earSplitEmb, i0])
    have he1 : emb ⟨1, by omega⟩ = i2 := Fin.ext (by simp [emb, earSplitEmb, i2])
    change ‖cross3 (P.v (emb ⟨0, by omega⟩)).coeEuc
        (P.v (emb (cycNextFin Q.hm_pos ⟨0, by omega⟩))).coeEuc‖⁻¹ •
      cross3 (P.v (emb ⟨0, by omega⟩)).coeEuc
        (P.v (emb (cycNextFin Q.hm_pos ⟨0, by omega⟩))).coeEuc = d
    rw [hnxt, he0, he1]
  have hQn_rest : ∀ j : Fin (m - 1), j.1 ≠ 0 → Q.inwardNormal j = P.inwardNormal (emb j) := by
    intro j hj0; simp only [ConvexHemiSpherePoly.inwardNormal, Q, hemb_nxt j hj0]
  have hlt_ld : |⟪P.inwardNormal ilast, d⟫| < 1 := by
    have hq := Q.pair_inner_lt_one ⟨0, by omega⟩
    have hp0 : cycPrevFin Q.hm_pos ⟨0, by omega⟩ = ⟨m - 2, by omega⟩ :=
      Fin.ext (by
        dsimp [cycPrevFin]; rw [zero_add, show m - 1 - 1 = m - 2 by omega,
          Nat.mod_eq_of_lt (by omega)])
    have hemb : emb ⟨m - 2, by omega⟩ = ilast :=
      Fin.ext (by simp [emb, earSplitEmb, ilast, show m - 2 ≠ 0 by omega]; omega)
    rw [hp0, hQn0, hQn_rest ⟨m - 2, by omega⟩ (by dsimp; omega), hemb] at hq; exact hq
  have hlt_dn2 : |⟪d, P.inwardNormal i2⟫| < 1 := by
    have hq := Q.pair_inner_lt_one ⟨1, by omega⟩
    have hp1 : cycPrevFin Q.hm_pos ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by
        dsimp [cycPrevFin]; rw [show 1 + (m - 1) - 1 = m - 1 by omega, Nat.mod_self])
    have hemb : emb ⟨1, by omega⟩ = i2 := Fin.ext (by simp [emb, earSplitEmb, i2])
    rw [hp1, hQn0, hQn_rest ⟨1, by omega⟩ (by dsimp; omega), hemb] at hq; exact hq
  have hcone_v0 : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      P.inwardNormal i0 = α • P.inwardNormal ilast + β • d := by
    have hlast := P.cross_pos_and_unit ilast
    have h0 := P.cross_pos_and_unit i0
    have hv0_nlast : ⟪v0.coeEuc, P.inwardNormal ilast⟫ = 0 := by
      dsimp only [v0]; rw [← hnxt_last]; exact hlast.2.2.2.1
    have hv0_n0 : ⟪v0.coeEuc, P.inwardNormal i0⟫ = 0 := h0.2.2.1
    have hne : ⟪cross3 v0.coeEuc (P.inwardNormal ilast), d⟫ ≠ 0 :=
      inner_cross3_ne_zero_of_orth_unit (norm_coeEuc_unitSphere v0) hlast.2.1 hd_unit
        hv0_nlast hv0_d hlt_ld
    have hexp := ((cross3_cramer_and_wallJump v0.coeEuc (P.inwardNormal ilast) d
      (P.inwardNormal i0)).2.2.2.2.2 hne).1
    set c0 := ⟪cross3 (P.inwardNormal ilast) d, P.inwardNormal i0⟫ /
      ⟪cross3 v0.coeEuc (P.inwardNormal ilast), d⟫
    set c1 := ⟪cross3 d v0.coeEuc, P.inwardNormal i0⟫ /
      ⟪cross3 v0.coeEuc (P.inwardNormal ilast), d⟫
    set c2 := ⟪cross3 v0.coeEuc (P.inwardNormal ilast), P.inwardNormal i0⟫ /
      ⟪cross3 v0.coeEuc (P.inwardNormal ilast), d⟫
    have hc0 : c0 = 0 := by
      have := congrArg (⟪v0.coeEuc, ·⟫) hexp
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_coeEuc_unitSphere v0, hv0_nlast, hv0_d, hv0_n0, mul_zero, add_zero] at this
      linarith
    have hv2_nlast : 0 < ⟪v2.coeEuc, P.inwardNormal ilast⟫ :=
      hlast.2.2.2.2 i2 (by intro h; have := congrArg Fin.val h; dsimp [ilast, i2] at this; omega)
        (by rw [hnxt_last]; intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
    have hv1_nlast : 0 < ⟪v1.coeEuc, P.inwardNormal ilast⟫ :=
      hlast.2.2.2.2 i1 (by intro h; have := congrArg Fin.val h; dsimp [ilast, i1] at this; omega)
        (by rw [hnxt_last]; intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
    have hv2_n0 : 0 < ⟪v2.coeEuc, P.inwardNormal i0⟫ :=
      h0.2.2.2.2 i2 (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
        (by rw [hnxt0]; intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
    have hv1_n0 : ⟪v1.coeEuc, P.inwardNormal i0⟫ = 0 := by
      dsimp only [v1]; rw [← hnxt0]; exact h0.2.2.2.1
    have hc1 : 0 < c1 := by
      have := congrArg (⟪v2.coeEuc, ·⟫) hexp
      rw [hc0, zero_smul, zero_add] at this
      simp only [inner_add_right, inner_smul_right, hv2_d, mul_zero, add_zero] at this
      rw [this] at hv2_n0; exact pos_of_mul_pos_left hv2_n0 hv2_nlast.le
    have hc2 : 0 < c2 := by
      have := congrArg (⟪v1.coeEuc, ·⟫) hexp
      rw [hc0, zero_smul, zero_add] at this
      simp only [inner_add_right, inner_smul_right, hv1_n0] at this
      nlinarith
    exact ⟨c1, c2, hc1, hc2, by rw [hexp, hc0, zero_smul, zero_add]⟩
  have hcone_v2 : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      P.inwardNormal i1 = α • d + β • P.inwardNormal i2 := by
    have h1 := P.cross_pos_and_unit i1
    have h2 := P.cross_pos_and_unit i2
    have hv2_n1 : ⟪v2.coeEuc, P.inwardNormal i1⟫ = 0 := by
      dsimp only [v2]; rw [← hnxt1]; exact h1.2.2.2.1
    have hv2_n2 : ⟪v2.coeEuc, P.inwardNormal i2⟫ = 0 := h2.2.2.1
    have hv1_n1 : ⟪v1.coeEuc, P.inwardNormal i1⟫ = 0 := h1.2.2.1
    have hne : ⟪cross3 v2.coeEuc d, P.inwardNormal i2⟫ ≠ 0 :=
      inner_cross3_ne_zero_of_orth_unit (norm_coeEuc_unitSphere v2) hd_unit h2.2.1
        hv2_d hv2_n2 hlt_dn2
    have hexp := ((cross3_cramer_and_wallJump v2.coeEuc d (P.inwardNormal i2)
      (P.inwardNormal i1)).2.2.2.2.2 hne).1
    set c0 := ⟪cross3 d (P.inwardNormal i2), P.inwardNormal i1⟫ /
      ⟪cross3 v2.coeEuc d, P.inwardNormal i2⟫
    set c1 := ⟪cross3 (P.inwardNormal i2) v2.coeEuc, P.inwardNormal i1⟫ /
      ⟪cross3 v2.coeEuc d, P.inwardNormal i2⟫
    set c2 := ⟪cross3 v2.coeEuc d, P.inwardNormal i1⟫ /
      ⟪cross3 v2.coeEuc d, P.inwardNormal i2⟫
    have hc0 : c0 = 0 := by
      have := congrArg (⟪v2.coeEuc, ·⟫) hexp
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_coeEuc_unitSphere v2, hv2_d, hv2_n2, hv2_n1, mul_zero, add_zero] at this
      linarith
    have hnxt2_ne : cycNextFin hm0 i2 ≠ i0 ∧ cycNextFin hm0 i2 ≠ i1 := by
      have hval : (cycNextFin hm0 i2).1 = 3 % m := by dsimp [cycNextFin, i2]
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp [i0, i1] at this <;> omega
    have hv0_n2 : 0 < ⟪v0.coeEuc, P.inwardNormal i2⟫ :=
      h2.2.2.2.2 i0 (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
        (Ne.symm hnxt2_ne.1)
    have hv1_n2 : 0 < ⟪v1.coeEuc, P.inwardNormal i2⟫ :=
      h2.2.2.2.2 i1 (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
        (Ne.symm hnxt2_ne.2)
    have hv0_n1 : 0 < ⟪v0.coeEuc, P.inwardNormal i1⟫ :=
      h1.2.2.2.2 i0 (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
        (by rw [hnxt1]; intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
    have hc2 : 0 < c2 := by
      have := congrArg (⟪v0.coeEuc, ·⟫) hexp
      rw [hc0, zero_smul, zero_add] at this
      simp only [inner_add_right, inner_smul_right, hv0_d, mul_zero, zero_add] at this
      rw [this] at hv0_n1; exact pos_of_mul_pos_left hv0_n1 hv0_n2.le
    have hc1 : 0 < c1 := by
      have := congrArg (⟪v1.coeEuc, ·⟫) hexp
      rw [hc0, zero_smul, zero_add] at this
      simp only [inner_add_right, inner_smul_right, hv1_n1] at this
      nlinarith
    exact ⟨c1, c2, hc1, hc2, by rw [hexp, hc0, zero_smul, zero_add]⟩
  exact ⟨T, Q, d, rfl, rfl, rfl, hdet012, hd_pos, hd_unit, hTn0, hTn1, hTn2, hQn0, hQn_rest,
    hlt_ld, hlt_dn2, hcone_v0, hcone_v2⟩

-- tier: T1
/-- **Ear-Slicing Step (`m ≥ 4`) for `ConvexHemiSpherePoly`**: slices `P` along the diagonal
`(v 0, v 2)` into an ear triangle `T : ConvexHemiSpherePoly 3` and an `(m - 1)`-gon
`Q : ConvexHemiSpherePoly (m - 1)`, preserving exact open-interior decomposition (up to the
diagonal great circle) and positive-cone angle additivity at `v 0` and `v 2`. -/
theorem ConvexHemiSpherePoly.earSplit {m : ℕ} (P : ConvexHemiSpherePoly m) (hm4 : 4 ≤ m) :
    ∃ (T : ConvexHemiSpherePoly 3) (Q : ConvexHemiSpherePoly (m - 1)) (d : Euc 3),
      T.m₀ = P.m₀ ∧ Q.m₀ = P.m₀ ∧ ‖d‖ = 1 ∧
      T.openInterior ⊆ P.openInterior ∧
      Q.openInterior ⊆ P.openInterior ∧
      Disjoint T.openInterior Q.openInterior ∧
      P.openInterior ⊆ (T.openInterior ∪ Q.openInterior) ∪ {x | ⟪x.coeEuc, d⟫ = 0} ∧
      (∀ x ∈ P.openInterior, ⟪x.coeEuc, d⟫ = 0 → 0 < ⟪x.coeEuc, P.m₀⟫) ∧
      (∑ i : Fin 3, Real.arccos ⟪T.inwardNormal (cycPrevFin T.hm_pos i), T.inwardNormal i⟫) +
      (∑ j : Fin (m - 1),
        Real.arccos ⟪Q.inwardNormal (cycPrevFin Q.hm_pos j), Q.inwardNormal j⟫) =
        2 * Real.pi +
          ∑ i : Fin m, Real.arccos ⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫ := by
  have hm0 : 0 < m := P.hm_pos
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  set v0 := P.v i0
  set v1 := P.v i1
  set v2 := P.v i2
  obtain ⟨T, Q, d, hTm, hQm, hd_def, hdet012, hd_pos, hd_unit, hTn0, hTn1, hTn2, hQn0, hQn_rest,
    hlt_ld, hlt_dn2, ⟨α₀, β₀, hα₀, hβ₀, hn0_cone⟩, ⟨α₂, β₂, hα₂, hβ₂, hn1_cone⟩⟩ :=
    P.earSplit_cones hm4
  have hnxt0 : cycNextFin hm0 i0 = i1 := Fin.ext (by
    dsimp [cycNextFin, i0, i1]; exact Nat.mod_eq_of_lt (by omega))
  have hnxt1 : cycNextFin hm0 i1 = i2 := Fin.ext (by
    dsimp [cycNextFin, i1, i2]; exact Nat.mod_eq_of_lt (by omega))
  have hanti_02 : cross3 v2.coeEuc v0.coeEuc = -cross3 v0.coeEuc v2.coeEuc :=
    (cross3_cramer_and_wallJump v0.coeEuc v2.coeEuc 0 0).2.2.1
  have hT_sub : T.openInterior ⊆ P.openInterior := by
    intro x hx i
    by_cases hi0 : i = i0
    · rw [hi0, ← hTn0]; exact hx ⟨0, by omega⟩
    · by_cases hi1 : i = i1
      · rw [hi1, ← hTn1]; exact hx ⟨1, by omega⟩
      · have hexp := ((cross3_cramer_and_wallJump v0.coeEuc v1.coeEuc v2.coeEuc
            x.coeEuc).2.2.2.2.2 hdet012.ne').1
        have h1_c := (P.cross_pos_and_unit i1).1
        have h0_c := (P.cross_pos_and_unit i0).1
        have hc0 : 0 < ⟪cross3 v1.coeEuc v2.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet012
          have hx1 := hTn1 ▸ hx ⟨1, by omega⟩
          change 0 < ⟪x.coeEuc, ‖cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc‖⁻¹ •
            cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc⟫ at hx1
          rw [hnxt1, inner_smul_right, real_inner_comm] at hx1
          exact pos_of_mul_pos_right hx1 (inv_pos.mpr (by rwa [hnxt1] at h1_c)).le
        have hc2 : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet012
          have hx0 := hTn0 ▸ hx ⟨0, by omega⟩
          change 0 < ⟪x.coeEuc, ‖cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc‖⁻¹ •
            cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc⟫ at hx0
          rw [hnxt0, inner_smul_right, real_inner_comm] at hx0
          exact pos_of_mul_pos_right hx0 (inv_pos.mpr (by rwa [hnxt0] at h0_c)).le
        have hc1 : 0 < ⟪cross3 v2.coeEuc v0.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet012
          have hx2 := hTn2 ▸ hx ⟨2, by omega⟩
          rw [inner_neg_right] at hx2
          have hxd_neg : ⟪x.coeEuc, cross3 v0.coeEuc v2.coeEuc⟫ < 0 := by
            rw [hd_def, inner_smul_right] at hx2
            by_contra hge; push Not at hge
            linarith [mul_nonneg (inv_pos.mpr hd_pos).le hge]
          rw [hanti_02, inner_neg_left, real_inner_comm]; linarith
        have hi_ge2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          omega
        have hin := P.cross_pos_and_unit i
        have hv1_ni : 0 < ⟪v1.coeEuc, P.inwardNormal i⟫ :=
          hin.2.2.2.2 i1 (Ne.symm hi1) (by
            intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin, i1] at hval
            have hi_lt := i.2
            by_cases hlast : i.1 + 1 = m
            · rw [hlast, Nat.mod_self] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega)
        have hv0_ni : 0 ≤ ⟪v0.coeEuc, P.inwardNormal i⟫ := by
          by_cases hn0 : cycNextFin P.hm_pos i = i0
          · dsimp only [v0]; rw [← hn0, hin.2.2.2.1]
          · exact (hin.2.2.2.2 i0 (Ne.symm hi0) (Ne.symm hn0)).le
        have hv2_ni : 0 ≤ ⟪v2.coeEuc, P.inwardNormal i⟫ := by
          by_cases hi2' : i = i2
          · dsimp only [v2]; rw [← hi2', hin.2.2.1]
          · exact (hin.2.2.2.2 i2 (Ne.symm hi2') (by
              intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin, i2] at hval
              have hi_lt := i.2
              by_cases hlast : i.1 + 1 = m
              · rw [hlast, Nat.mod_self] at hval; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega)).le
        rw [hexp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left]
        nlinarith
  have hQ_sub : Q.openInterior ⊆ P.openInterior := by
    intro x hx i
    by_cases hi0 : i = i0
    · rw [hi0, hn0_cone, inner_add_right, inner_smul_right, inner_smul_right]
      have hxd : 0 < ⟪x.coeEuc, d⟫ := by have h := hx ⟨0, by omega⟩; rwa [hQn0] at h
      have hxlast : 0 < ⟪x.coeEuc, P.inwardNormal ilast⟫ := by
        have h1 := hx ⟨m - 2, by omega⟩
        have hemb : earSplitEmb hm4 ⟨m - 2, by omega⟩ = ilast :=
          Fin.ext (by simp [earSplitEmb, ilast, show m - 2 ≠ 0 by omega]; omega)
        rw [hQn_rest ⟨m - 2, by omega⟩ (by dsimp; omega), hemb] at h1; exact h1
      exact add_pos (mul_pos hα₀ hxlast) (mul_pos hβ₀ hxd)
    · by_cases hi1 : i = i1
      · rw [hi1, hn1_cone, inner_add_right, inner_smul_right, inner_smul_right]
        have hxd : 0 < ⟪x.coeEuc, d⟫ := by have h := hx ⟨0, by omega⟩; rwa [hQn0] at h
        have hxn2 : 0 < ⟪x.coeEuc, P.inwardNormal i2⟫ := by
          have h1 := hx ⟨1, by omega⟩
          have hemb : earSplitEmb hm4 ⟨1, by omega⟩ = i2 := Fin.ext (by simp [earSplitEmb, i2])
          rw [hQn_rest ⟨1, by omega⟩ (by dsimp; omega), hemb] at h1; exact h1
        exact add_pos (mul_pos hα₂ hxd) (mul_pos hβ₂ hxn2)
      · have hi_ge2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          omega
        let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
        have hj0 : j.1 ≠ 0 := by dsimp [j]; omega
        have hemb : earSplitEmb hm4 j = i := Fin.ext (by simp [earSplitEmb, j, hj0]; omega)
        have h1 := hx j
        rw [hQn_rest j hj0, hemb] at h1; exact h1
  have hdisj : Disjoint T.openInterior Q.openInterior :=
    Set.disjoint_left.mpr fun x hT hQ ↦ by
      have h1 := hTn2 ▸ hT ⟨2, by omega⟩
      have h2 := hQn0 ▸ hQ ⟨0, by omega⟩
      rw [inner_neg_right] at h1; linarith
  have hcov : P.openInterior ⊆ (T.openInterior ∪ Q.openInterior) ∪ {x | ⟪x.coeEuc, d⟫ = 0} := by
    intro x hx
    rcases lt_trichotomy ⟪x.coeEuc, d⟫ 0 with hneg | hzero | hpos
    · refine Or.inl (Or.inl fun i ↦ ?_)
      fin_cases i
      · rw [hTn0]; exact hx i0
      · rw [hTn1]; exact hx i1
      · rw [hTn2, inner_neg_right]; linarith
    · exact Or.inr hzero
    · refine Or.inl (Or.inr fun j ↦ ?_)
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj, hQn0]; exact hpos
      · rw [hQn_rest j hj0]; exact hx (earSplitEmb hm4 j)
  have hdiag_hemi : ∀ x ∈ P.openInterior, ⟪x.coeEuc, d⟫ = 0 → 0 < ⟪x.coeEuc, P.m₀⟫ := by
    intro x hx hxd0
    have hexp := ((cross3_cramer_and_wallJump v0.coeEuc v1.coeEuc v2.coeEuc
      x.coeEuc).2.2.2.2.2 hdet012.ne').1
    have hc1 : ⟪cross3 v2.coeEuc v0.coeEuc, x.coeEuc⟫ = 0 := by
      rw [hd_def, inner_smul_right] at hxd0
      have h0 : ⟪x.coeEuc, cross3 v0.coeEuc v2.coeEuc⟫ = 0 :=
        (mul_eq_zero.mp hxd0).resolve_left (inv_pos.mpr hd_pos).ne'
      rw [hanti_02, inner_neg_left, real_inner_comm, h0, neg_zero]
    have h1_c := (P.cross_pos_and_unit i1).1
    have h0_c := (P.cross_pos_and_unit i0).1
    have hc0 : 0 < ⟪cross3 v1.coeEuc v2.coeEuc, x.coeEuc⟫ /
        ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
      refine div_pos ?_ hdet012
      have hx1 := hx i1
      change 0 < ⟪x.coeEuc, ‖cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc‖⁻¹ •
        cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos i1)).coeEuc⟫ at hx1
      rw [hnxt1, inner_smul_right, real_inner_comm] at hx1
      exact pos_of_mul_pos_right hx1 (inv_pos.mpr (by rwa [hnxt1] at h1_c)).le
    have hc2 : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, x.coeEuc⟫ /
        ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
      refine div_pos ?_ hdet012
      have hx0 := hx i0
      change 0 < ⟪x.coeEuc, ‖cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc‖⁻¹ •
        cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos i0)).coeEuc⟫ at hx0
      rw [hnxt0, inner_smul_right, real_inner_comm] at hx0
      exact pos_of_mul_pos_right hx0 (inv_pos.mpr (by rwa [hnxt0] at h0_c)).le
    rw [hexp, hc1, zero_div, zero_smul, add_zero, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    exact add_pos (mul_pos hc0 (P.hv_hemi i0)) (mul_pos hc2 (P.hv_hemi i2))
  have hang_v0 : Real.arccos ⟪P.inwardNormal ilast, d⟫ =
      Real.arccos ⟪P.inwardNormal ilast, P.inwardNormal i0⟫ +
        Real.arccos ⟪P.inwardNormal i0, d⟫ :=
    arccos_inner_add_of_pos_cone (P.cross_pos_and_unit ilast).2.1 hd_unit
      (P.cross_pos_and_unit i0).2.1 hlt_ld hα₀ hβ₀ hn0_cone
  have hang_v2 : Real.arccos ⟪d, P.inwardNormal i2⟫ =
      Real.arccos ⟪d, P.inwardNormal i1⟫ +
        Real.arccos ⟪P.inwardNormal i1, P.inwardNormal i2⟫ :=
    arccos_inner_add_of_pos_cone hd_unit (P.cross_pos_and_unit i2).2.1
      (P.cross_pos_and_unit i1).2.1 hlt_dn2 hα₂ hβ₂ hn1_cone
  have hsum_angles :
      (∑ i : Fin 3, Real.arccos ⟪T.inwardNormal (cycPrevFin T.hm_pos i), T.inwardNormal i⟫) +
      (∑ j : Fin (m - 1),
        Real.arccos ⟪Q.inwardNormal (cycPrevFin Q.hm_pos j), Q.inwardNormal j⟫) =
      2 * Real.pi +
        ∑ i : Fin m, Real.arccos ⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫ := by
    let fQ : Fin (m - 1) → ℝ := fun j ↦
      Real.arccos ⟪Q.inwardNormal (cycPrevFin Q.hm_pos j), Q.inwardNormal j⟫
    let fP : Fin m → ℝ := fun i ↦
      Real.arccos ⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫
    have hT_sum : (∑ i : Fin 3,
        Real.arccos ⟪T.inwardNormal (cycPrevFin T.hm_pos i), T.inwardNormal i⟫) =
        (Real.pi - Real.arccos ⟪P.inwardNormal i0, d⟫) +
        fP i1 +
        (Real.pi - Real.arccos ⟪d, P.inwardNormal i1⟫) := by
      rw [Fin.sum_univ_three]
      have hp0 : cycPrevFin T.hm_pos 0 = 2 := Fin.ext (by dsimp [cycPrevFin])
      have hp1 : cycPrevFin T.hm_pos 1 = 0 := Fin.ext (by dsimp [cycPrevFin])
      have hp2 : cycPrevFin T.hm_pos 2 = 1 := Fin.ext (by dsimp [cycPrevFin])
      have hp1P : cycPrevFin P.hm_pos i1 = i0 :=
        Fin.ext (by dsimp [cycPrevFin, i0, i1]; rw [show 1 + m - 1 = m by omega, Nat.mod_self])
      have hTn0' : T.inwardNormal 0 = P.inwardNormal i0 := hTn0
      have hTn1' : T.inwardNormal 1 = P.inwardNormal i1 := hTn1
      have hTn2' : T.inwardNormal 2 = -d := hTn2
      dsimp only [fP]
      rw [hp0, hp1, hp2, hp1P, hTn0', hTn1', hTn2', inner_neg_left,
        real_inner_comm d (P.inwardNormal i0), Real.arccos_neg, inner_neg_right,
        real_inner_comm (P.inwardNormal i1) d, Real.arccos_neg]
    have hQ0 : fQ ⟨0, by omega⟩ = fP i0 + Real.arccos ⟪P.inwardNormal i0, d⟫ := by
      dsimp only [fQ, fP]
      have hp0Q : cycPrevFin Q.hm_pos ⟨0, by omega⟩ = ⟨m - 2, by omega⟩ :=
        Fin.ext (by
          dsimp [cycPrevFin]; rw [zero_add, show m - 1 - 1 = m - 2 by omega,
            Nat.mod_eq_of_lt (by omega)])
      have hp0P : cycPrevFin P.hm_pos i0 = ilast :=
        Fin.ext (by dsimp [cycPrevFin, i0, ilast]; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
      have hemb : earSplitEmb hm4 ⟨m - 2, by omega⟩ = ilast :=
        Fin.ext (by simp [earSplitEmb, ilast, show m - 2 ≠ 0 by omega]; omega)
      rw [hp0Q, hp0P, hQn0, hQn_rest ⟨m - 2, by omega⟩ (by dsimp; omega), hemb, hang_v0]
    have hQ1 : fQ ⟨1, by omega⟩ = Real.arccos ⟪d, P.inwardNormal i1⟫ + fP i2 := by
      dsimp only [fQ, fP]
      have hp1Q : cycPrevFin Q.hm_pos ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp [cycPrevFin]; rw [show 1 + (m - 1) - 1 = m - 1 by omega, Nat.mod_self])
      have hp2P : cycPrevFin P.hm_pos i2 = i1 :=
        Fin.ext (by
          dsimp [cycPrevFin, i1, i2]
          rw [show 2 + m - 1 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      have hemb : earSplitEmb hm4 ⟨1, by omega⟩ = i2 := Fin.ext (by simp [earSplitEmb, i2])
      rw [hp1Q, hp2P, hQn0, hQn_rest ⟨1, by omega⟩ (by dsimp; omega), hemb, hang_v2]
    have htail : ∀ j : Fin (m - 1), 2 ≤ j.1 → fQ j = fP ⟨j.1 + 1, by omega⟩ := by
      intro j hj
      have hj0 : j.1 ≠ 0 := by omega
      have hjp_eq : cycPrevFin Q.hm_pos j = ⟨j.1 - 1, by omega⟩ := by
        apply Fin.ext; dsimp [cycPrevFin]
        rw [show j.1 + (m - 1) - 1 = (j.1 - 1) + (m - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hjp0 : (cycPrevFin Q.hm_pos j).1 ≠ 0 := by rw [hjp_eq]; dsimp; omega
      have hemb_j : earSplitEmb hm4 j = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp [earSplitEmb, hj0])
      have hip_eq : cycPrevFin P.hm_pos ⟨j.1 + 1, by omega⟩ =
          earSplitEmb hm4 (cycPrevFin Q.hm_pos j) := by
        apply Fin.ext
        rw [hjp_eq]
        dsimp [cycPrevFin, earSplitEmb]
        rw [show j.1 + 1 + m - 1 = j.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        simp only [show ¬(j.1 - 1 = 0) by omega, ↓reduceIte]
        omega
      dsimp only [fQ, fP]
      rw [hQn_rest j hj0, hQn_rest _ hjp0, hemb_j, ← hip_eq]
    rw [hT_sum]
    exact earSplit_angle_sum_helper hm4 fP fQ hQ0 hQ1 htail
  exact ⟨T, Q, d, hTm, hQm, hd_unit, hT_sub, hQ_sub, hdisj, hcov, hdiag_hemi, hsum_angles⟩

-- tier: T1
/-- **Girard's Theorem & Positive Cone Containment for Convex Spherical Polygons**:
for any `P : ConvexHemiSpherePoly m`, its open spherical interior lies in the open hemisphere
`H_{P.m₀}` and has `roundSphereMeasure 2 0 1` equal to
`2π - ∑ i, arccos ⟪n (i - 1), n i⟫`. -/
theorem ConvexHemiSpherePoly.girard_area_and_hemi :
    ∀ {m : ℕ} (P : ConvexHemiSpherePoly m),
      (∀ x ∈ P.openInterior, 0 < ⟪x.coeEuc, P.m₀⟫) ∧
      (roundSphereMeasure 2 (0 : Euc 3) 1 P.openInterior).toReal =
        2 * Real.pi - ∑ i : Fin m,
          Real.arccos ⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P
    by_cases hm3 : m = 3
    · subst hm3
      have h0 := P.cross_pos_and_unit (0 : Fin 3)
      have h1 := P.cross_pos_and_unit (1 : Fin 3)
      have h2 := P.cross_pos_and_unit (2 : Fin 3)
      have hlt0 := P.pair_inner_lt_one (0 : Fin 3)
      have hlt1 := P.pair_inner_lt_one (1 : Fin 3)
      have hlt2 := P.pair_inner_lt_one (2 : Fin 3)
      have hp0 : cycPrevFin P.hm_pos (0 : Fin 3) = 2 := Fin.ext (by dsimp [cycPrevFin])
      have hp1 : cycPrevFin P.hm_pos (1 : Fin 3) = 0 := Fin.ext (by dsimp [cycPrevFin])
      have hp2 : cycPrevFin P.hm_pos (2 : Fin 3) = 1 := Fin.ext (by dsimp [cycPrevFin])
      have hn0 : cycNextFin P.hm_pos (0 : Fin 3) = 1 := Fin.ext (by dsimp [cycNextFin])
      have hn1 : cycNextFin P.hm_pos (1 : Fin 3) = 2 := Fin.ext (by dsimp [cycNextFin])
      have hn2 : cycNextFin P.hm_pos (2 : Fin 3) = 0 := Fin.ext (by dsimp [cycNextFin])
      have hhemi : ∀ x ∈ P.openInterior, 0 < ⟪x.coeEuc, P.m₀⟫ := by
        intro x hx
        set v0 := P.v 0
        set v1 := P.v 1
        set v2 := P.v 2
        have hdet : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          rw [real_inner_comm]
          have h := P.hstrict 0 2 (by decide) (by rw [hn0]; decide)
          rwa [hn0] at h
        have hexp := ((cross3_cramer_and_wallJump v0.coeEuc v1.coeEuc v2.coeEuc
          x.coeEuc).2.2.2.2.2 hdet.ne').1
        have h1_c := h1.1
        have h2_c := h2.1
        have h0_c := h0.1
        have hc0 : 0 < ⟪cross3 v1.coeEuc v2.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet
          have hx1 := hx 1
          change 0 < ⟪x.coeEuc, ‖cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos 1)).coeEuc‖⁻¹ •
            cross3 v1.coeEuc (P.v (cycNextFin P.hm_pos 1)).coeEuc⟫ at hx1
          rw [hn1, inner_smul_right, real_inner_comm] at hx1
          exact pos_of_mul_pos_right hx1 (inv_pos.mpr (by rwa [hn1] at h1_c)).le
        have hc1 : 0 < ⟪cross3 v2.coeEuc v0.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet
          have hx2 := hx 2
          change 0 < ⟪x.coeEuc, ‖cross3 v2.coeEuc (P.v (cycNextFin P.hm_pos 2)).coeEuc‖⁻¹ •
            cross3 v2.coeEuc (P.v (cycNextFin P.hm_pos 2)).coeEuc⟫ at hx2
          rw [hn2, inner_smul_right, real_inner_comm] at hx2
          exact pos_of_mul_pos_right hx2 (inv_pos.mpr (by rwa [hn2] at h2_c)).le
        have hc2 : 0 < ⟪cross3 v0.coeEuc v1.coeEuc, x.coeEuc⟫ /
            ⟪cross3 v0.coeEuc v1.coeEuc, v2.coeEuc⟫ := by
          refine div_pos ?_ hdet
          have hx0 := hx 0
          change 0 < ⟪x.coeEuc, ‖cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos 0)).coeEuc‖⁻¹ •
            cross3 v0.coeEuc (P.v (cycNextFin P.hm_pos 0)).coeEuc⟫ at hx0
          rw [hn0, inner_smul_right, real_inner_comm] at hx0
          exact pos_of_mul_pos_right hx0 (inv_pos.mpr (by rwa [hn0] at h0_c)).le
        rw [hexp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left]
        exact add_pos (add_pos (mul_pos hc0 (P.hv_hemi 0))
          (mul_pos hc1 (P.hv_hemi 1))) (mul_pos hc2 (P.hv_hemi 2))
      have harea : (roundSphereMeasure 2 0 1 P.openInterior).toReal =
          2 * Real.pi - ∑ i : Fin 3,
            Real.arccos ⟪P.inwardNormal (cycPrevFin P.hm_pos i), P.inwardNormal i⟫ := by
        rw [hp0] at hlt0; rw [hp1] at hlt1; rw [hp2] at hlt2
        have htri := roundSphereMeasure_triangle_girard h0.2.1 h1.2.1 h2.2.1 hlt1 hlt2 hlt0
        have hset : P.openInterior = {x | 0 < ⟪x.coeEuc, P.inwardNormal 0⟫ ∧
            0 < ⟪x.coeEuc, P.inwardNormal 1⟫ ∧
            0 < ⟪x.coeEuc, P.inwardNormal 2⟫} := by
          ext x; simp only [ConvexHemiSpherePoly.openInterior, Set.mem_ofPred_eq]
          constructor
          · intro h; exact ⟨h 0, h 1, h 2⟩
          · rintro ⟨h0', h1', h2'⟩ i; fin_cases i <;> assumption
        rw [hset, htri, Fin.sum_univ_three, hp0, hp1, hp2]; ring
      exact ⟨hhemi, harea⟩
    · have hm4 : 4 ≤ m := by have := P.hm; omega
      have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
        isFiniteMeasure_roundSphereMeasure 2 0 one_pos
      obtain ⟨T, Q, d, hTm, hQm, hd_u, hT_sub, hQ_sub, hdisj, hcov, hdiag, hsum_ang⟩ :=
        P.earSplit hm4
      obtain ⟨hT_hemi, hT_area⟩ := ih 3 (by omega) T
      obtain ⟨hQ_hemi, hQ_area⟩ := ih (m - 1) (by omega) Q
      have hhemi : ∀ x ∈ P.openInterior, 0 < ⟪x.coeEuc, P.m₀⟫ := by
        intro x hx
        rcases hcov hx with (hT | hQ) | hd0
        · exact hTm ▸ hT_hemi x hT
        · exact hQm ▸ hQ_hemi x hQ
        · exact hdiag x hx hd0
      have hQ_open : IsOpen Q.openInterior := by
        have hcont : ∀ n : Euc 3, Continuous (fun x : RoundSphere 2 0 1 ↦ ⟪x.coeEuc, n⟫) := fun n ↦
          (continuous_subtype_val.comp RoundSphere.continuous_toSphere).inner continuous_const
        have heq : Q.openInterior = ⋂ j : Fin (m - 1), {x | 0 < ⟪x.coeEuc, Q.inwardNormal j⟫} := by
          ext x; simp [ConvexHemiSpherePoly.openInterior]
        rw [heq]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (hcont _)
      have hmeas_sum : (roundSphereMeasure 2 0 1 P.openInterior).toReal =
          (roundSphereMeasure 2 0 1 T.openInterior).toReal +
            (roundSphereMeasure 2 0 1 Q.openInterior).toReal := by
        have h1 : roundSphereMeasure 2 0 1 (T.openInterior ∪ Q.openInterior) ≤
            roundSphereMeasure 2 0 1 P.openInterior :=
          measure_mono (Set.union_subset hT_sub hQ_sub)
        have h2 : roundSphereMeasure 2 0 1 P.openInterior ≤
            roundSphereMeasure 2 0 1 (T.openInterior ∪ Q.openInterior) :=
          (measure_mono hcov).trans ((measure_union_le _ _).trans (by
            rw [roundSphereMeasure_greatCircle_eq_zero hd_u, add_zero]))
        have heq := le_antisymm h2 h1
        rw [measure_union hdisj hQ_open.measurableSet] at heq
        rw [heq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ⟨hhemi, by rw [hmeas_sum, hT_area, hQ_area]; linarith⟩

/-! ### 4. Bol–Fiala Inner Parallel Flow & Isoperimetry for Convex Hemispherical Polygons -/

-- tier: T1
/-- Elementary tangent bound `u ≤ tan u` for `u ∈ [0, π / 2)`. -/
theorem le_tan_of_nonneg_of_lt_pi_div_two {u : ℝ} (hu0 : 0 ≤ u) (hu : u < Real.pi / 2) :
    u ≤ Real.tan u := by
  let f : ℝ → ℝ := fun t ↦ Real.tan t - t
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hu⟩
  have hcont_tan : ContinuousOn Real.tan (Set.Icc 0 u) :=
    fun t ht ↦ (Real.continuousAt_tan.mpr (hcos_pos t ht).ne').continuousWithinAt
  have hcont : ContinuousOn f (Set.Icc 0 u) := hcont_tan.sub continuousOn_id
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) u),
      HasDerivAt f (1 / Real.cos t ^ 2 - 1) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hc : Real.cos t ≠ 0 := (hcos_pos t ⟨ht.1.le, ht.2.le⟩).ne'
    exact (Real.hasDerivAt_tan hc).sub (hasDerivAt_id t)
  have hmono : MonotoneOn f (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        rw [interior_Icc] at ht
        have hc_pos : 0 < Real.cos t := hcos_pos t ⟨ht.1.le, ht.2.le⟩
        have hc_le : Real.cos t ≤ 1 := Real.cos_le_one t
        have hsq_pos : 0 < Real.cos t ^ 2 := sq_pos_of_pos hc_pos
        have hsq_le : Real.cos t ^ 2 ≤ 1 := by nlinarith
        rw [sub_nonneg, le_div_iff₀ hsq_pos, one_mul]; exact hsq_le
  have h0u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp [f] at h0u
  rw [Real.tan_zero, sub_zero] at h0u
  linarith

/-- Turning angle `ψ(t) = 2 arcsin(sin(ψ₀ / 2) / cos t)` along the Bol–Fiala inner parallel flow. -/
def bfPsi (ψ₀ t : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sin (ψ₀ / 2) / Real.cos t)

/-- Endpoint retreat angle `β(t) = arcsin(tan t * tan(ψ₀ / 2))` along the Bol–Fiala flow. -/
def bfBeta (ψ₀ t : ℝ) : ℝ :=
  Real.arcsin (Real.tan t * Real.tan (ψ₀ / 2))

/-- Parallel boundary perimeter `L(t) = cos t * ∑ (θ₀ i - β i t - β (i + 1) t)`. -/
def bfLen {m : ℕ} (hm : 0 < m) (ψ₀ θ₀ : Fin m → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * ∑ i : Fin m, (θ₀ i - bfBeta (ψ₀ i) t - bfBeta (ψ₀ (cycNextFin hm i)) t)

/-- Parallel enclosed area `A(t) = 2π - ∑ ψ i t - L(t) tan t` (Gauss–Bonnet for geodesic-curvature
`tan t` arcs). -/
def bfArea {m : ℕ} (hm : 0 < m) (ψ₀ θ₀ : Fin m → ℝ) (t : ℝ) : ℝ :=
  2 * Real.pi - (∑ i : Fin m, bfPsi (ψ₀ i) t) - bfLen hm ψ₀ θ₀ t * Real.tan t

/-- Spherical isoperimetric deficit `F(t) = L(t)^2 - A(t) (4π - A(t))`. -/
def bfDeficit {m : ℕ} (hm : 0 < m) (ψ₀ θ₀ : Fin m → ℝ) (t : ℝ) : ℝ :=
  bfLen hm ψ₀ θ₀ t ^ 2 - bfArea hm ψ₀ θ₀ t * (4 * Real.pi - bfArea hm ψ₀ θ₀ t)

-- tier: T1
/-- Shared algebraic denominator identities for the Bol–Fiala `arcsin` arguments. -/
theorem bf_trig_denom_identities {ψ₀ t : ℝ} (hcos_t : 0 < Real.cos t)
    (hcos_ψ : 0 < Real.cos (ψ₀ / 2)) :
    Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 = Real.cos (ψ₀ / 2) ^ 2 - Real.sin t ^ 2 ∧
    1 - (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2 =
      (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos t ^ 2 ∧
    1 - (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2 =
      (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / (Real.cos t ^ 2 * Real.cos (ψ₀ / 2) ^ 2) := by
  have h1 : Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 = Real.cos (ψ₀ / 2) ^ 2 - Real.sin t ^ 2 := by
    have ht := Real.sin_sq_add_cos_sq t
    have hψ := Real.sin_sq_add_cos_sq (ψ₀ / 2)
    linarith
  have h2 : 1 - (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2 =
      (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos t ^ 2 := by
    field_simp [hcos_t.ne']
  have h3 : 1 - (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2 =
      (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / (Real.cos t ^ 2 * Real.cos (ψ₀ / 2) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have ht := Real.sin_sq_add_cos_sq t
    have hψ := Real.sin_sq_add_cos_sq (ψ₀ / 2)
    field_simp [hcos_t.ne', hcos_ψ.ne']
    nlinarith
  exact ⟨h1, h2, h3⟩

-- tier: T1
/-- Strict bounds and `tan (bfPsi / 2)` formula when `0 ≤ t < π / 2`, `0 < ψ₀ < π`, and
`sin t < cos (ψ₀ / 2)`. -/
theorem bfPsi_and_bfBeta_bounds {ψ₀ t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hψ0 : 0 < ψ₀) (hψ : ψ₀ < Real.pi) (hsin : Real.sin t < Real.cos (ψ₀ / 2)) :
    0 < Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 ∧
    0 < Real.sin (ψ₀ / 2) / Real.cos t ∧ Real.sin (ψ₀ / 2) / Real.cos t < 1 ∧
    0 ≤ Real.tan t * Real.tan (ψ₀ / 2) ∧ Real.tan t * Real.tan (ψ₀ / 2) < 1 ∧
    bfPsi ψ₀ t / 2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
    Real.tan (bfPsi ψ₀ t / 2) =
      Real.sin (ψ₀ / 2) / Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) := by
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_t_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hsin_ψ : 0 < Real.sin (ψ₀ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_ψ : 0 < Real.cos (ψ₀ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨hd1, hd2, hd3⟩ := bf_trig_denom_identities hcos_t hcos_ψ
  have hD_pos : 0 < Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 := by
    rw [hd1]; nlinarith
  have ha_pos : 0 < Real.sin (ψ₀ / 2) / Real.cos t := div_pos hsin_ψ hcos_t
  have ha_lt1 : Real.sin (ψ₀ / 2) / Real.cos t < 1 := by
    have hsq : (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2 < 1 := by
      have : 0 < 1 - (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2 := by
        rw [hd2]; exact div_pos hD_pos (sq_pos_of_pos hcos_t)
      linarith
    nlinarith
  have hb_nn : 0 ≤ Real.tan t * Real.tan (ψ₀ / 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; positivity
  have hb_lt1 : Real.tan t * Real.tan (ψ₀ / 2) < 1 := by
    have hsq : (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2 < 1 := by
      have : 0 < 1 - (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2 := by
        rw [hd3]; exact div_pos hD_pos (mul_pos (sq_pos_of_pos hcos_t) (sq_pos_of_pos hcos_ψ))
      linarith
    nlinarith
  have hhalf_eq : bfPsi ψ₀ t / 2 = Real.arcsin (Real.sin (ψ₀ / 2) / Real.cos t) := by
    dsimp [bfPsi]; ring
  have hhalf_Ioo : bfPsi ψ₀ t / 2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    rw [hhalf_eq]
    exact ⟨Real.arcsin_pos.mpr ha_pos, Real.arcsin_lt_pi_div_two.mpr ha_lt1⟩
  have htan_eq : Real.tan (bfPsi ψ₀ t / 2) =
      Real.sin (ψ₀ / 2) / Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) := by
    rw [hhalf_eq, Real.tan_arcsin, hd2, Real.sqrt_div hD_pos.le, Real.sqrt_sq hcos_t.le]
    have hsD : Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hcos_t.ne', hsD]
  exact ⟨hD_pos, ha_pos, ha_lt1, hb_nn, hb_lt1, hhalf_Ioo, htan_eq⟩

-- tier: T1
/-- Exact derivatives of `bfPsi ψ₀` and `bfBeta ψ₀` at an interior time `t`. -/
theorem hasDerivAt_bfPsi_and_bfBeta {ψ₀ t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hψ0 : 0 < ψ₀) (hψ : ψ₀ < Real.pi) (hsin : Real.sin t < Real.cos (ψ₀ / 2)) :
    HasDerivAt (bfPsi ψ₀) (2 * Real.tan (bfPsi ψ₀ t / 2) * Real.tan t) t ∧
    HasDerivAt (bfBeta ψ₀) (Real.tan (bfPsi ψ₀ t / 2) / Real.cos t) t := by
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hcos_ψ : 0 < Real.cos (ψ₀ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨_, hd2, hd3⟩ := bf_trig_denom_identities hcos_t hcos_ψ
  obtain ⟨hD_pos, ha_pos, ha_lt1, hb_nn, hb_lt1, _, htan_eq⟩ :=
    bfPsi_and_bfBeta_bounds ht0 ht hψ0 hψ hsin
  have hsD_pos : 0 < Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) :=
    Real.sqrt_pos.mpr hD_pos
  have hd_psi : HasDerivAt (bfPsi ψ₀) (2 * Real.tan (bfPsi ψ₀ t / 2) * Real.tan t) t := by
    have hinner : HasDerivAt (fun s ↦ Real.sin (ψ₀ / 2) / Real.cos s)
        ((0 * Real.cos t - Real.sin (ψ₀ / 2) * (-Real.sin t)) / Real.cos t ^ 2) t :=
      (hasDerivAt_const t _).div (Real.hasDerivAt_cos t) hcos_t.ne'
    have hcomp := (Real.hasDerivAt_arcsin (by linarith) ha_lt1.ne).comp t hinner
    have hmul : HasDerivAt (bfPsi ψ₀)
        (2 * (1 / Real.sqrt (1 - (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2) *
          ((0 * Real.cos t - Real.sin (ψ₀ / 2) * (-Real.sin t)) / Real.cos t ^ 2))) t :=
      hcomp.const_mul 2
    convert hmul using 1
    rw [htan_eq, hd2, Real.sqrt_div hD_pos.le, Real.sqrt_sq hcos_t.le, Real.tan_eq_sin_div_cos]
    field_simp [hcos_t.ne', hsD_pos.ne']; ring
  have hd_beta : HasDerivAt (bfBeta ψ₀) (Real.tan (bfPsi ψ₀ t / 2) / Real.cos t) t := by
    have hinner : HasDerivAt (fun s ↦ Real.tan s * Real.tan (ψ₀ / 2))
        ((1 / Real.cos t ^ 2) * Real.tan (ψ₀ / 2)) t :=
      (Real.hasDerivAt_tan hcos_t.ne').mul_const _
    have hcomp : HasDerivAt (bfBeta ψ₀)
        (1 / Real.sqrt (1 - (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2) *
          ((1 / Real.cos t ^ 2) * Real.tan (ψ₀ / 2))) t :=
      (Real.hasDerivAt_arcsin (by linarith) hb_lt1.ne).comp t hinner
    convert hcomp using 1
    rw [htan_eq, hd3, Real.sqrt_div hD_pos.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_t.le, Real.sqrt_sq hcos_ψ.le,
      Real.tan_eq_sin_div_cos (ψ₀ / 2)]
    field_simp [hcos_t.ne', hcos_ψ.ne', hsD_pos.ne']
  exact ⟨hd_psi, hd_beta⟩

-- tier: T1
/-- **Bol–Fiala 1D Calculus Monotonicity Step**: between any two times `0 ≤ t₀ ≤ t₁ < π / 2` with
`sin t₁ ≤ cos (ψ₀ i / 2)` and nonnegative parallel perimeter `bfLen ≥ 0` on `[t₀, t₁]`, the
isoperimetric deficit `bfDeficit` is nonincreasing: `bfDeficit t₁ ≤ bfDeficit t₀`. -/
theorem bol_fiala_step_antitone {m : ℕ} (hm : 2 ≤ m) {t₀ t₁ : ℝ}
    (ht₀_nn : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁_lt : t₁ < Real.pi / 2)
    (ψ₀ θ₀ : Fin m → ℝ) (hψ_pos : ∀ i, 0 < ψ₀ i) (hψ_lt : ∀ i, ψ₀ i < Real.pi)
    (hsin_le : ∀ i, Real.sin t₁ ≤ Real.cos (ψ₀ i / 2))
    (hL_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ bfLen (by omega) ψ₀ θ₀ t) :
    bfDeficit (by omega) ψ₀ θ₀ t₁ ≤ bfDeficit (by omega) ψ₀ θ₀ t₀ := by
  have hm0 : 0 < m := by omega
  have hcos_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 ht₁_lt⟩
  have hcont_tan : ContinuousOn Real.tan (Set.Icc t₀ t₁) :=
    fun t ht ↦ (Real.continuousAt_tan.mpr (hcos_pos t ht).ne').continuousWithinAt
  have hcont_psi : ∀ i : Fin m, ContinuousOn (bfPsi (ψ₀ i)) (Set.Icc t₀ t₁) := fun i ↦
    continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn
      (continuousOn_const.div Real.continuous_cos.continuousOn fun t ht ↦ (hcos_pos t ht).ne'))
  have hcont_beta : ∀ i : Fin m, ContinuousOn (bfBeta (ψ₀ i)) (Set.Icc t₀ t₁) := fun i ↦
    Real.continuous_arcsin.comp_continuousOn (hcont_tan.mul continuousOn_const)
  have hcont_L : ContinuousOn (bfLen hm0 ψ₀ θ₀) (Set.Icc t₀ t₁) :=
    Real.continuous_cos.continuousOn.mul
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_const.sub (hcont_beta i)).sub (hcont_beta (cycNextFin hm0 i)))
  have hcont_A : ContinuousOn (bfArea hm0 ψ₀ θ₀) (Set.Icc t₀ t₁) :=
    (continuousOn_const.sub (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_psi i)).sub
      (hcont_L.mul hcont_tan)
  have hcont_F : ContinuousOn (bfDeficit hm0 ψ₀ θ₀) (Set.Icc t₀ t₁) :=
    (hcont_L.pow 2).sub (hcont_A.mul (continuousOn_const.sub hcont_A))
  have hderiv_F : ∀ t ∈ interior (Set.Icc t₀ t₁),
      ∃ dF : ℝ, HasDerivAt (bfDeficit hm0 ψ₀ θ₀) dF t ∧ dF ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_nn : 0 ≤ t := ht₀_nn.trans ht.1.le
    have ht_lt : t < Real.pi / 2 := ht.2.trans ht₁_lt
    have hc_pos : 0 < Real.cos t := hcos_pos t ⟨ht.1.le, ht.2.le⟩
    have hsin_i : ∀ i : Fin m, Real.sin t < Real.cos (ψ₀ i / 2) := fun i ↦
      (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ht_lt.le⟩
        ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩ ht.2).trans_le (hsin_le i)
    have hd_pb : ∀ i : Fin m,
        HasDerivAt (bfPsi (ψ₀ i)) (2 * Real.tan (bfPsi (ψ₀ i) t / 2) * Real.tan t) t ∧
        HasDerivAt (bfBeta (ψ₀ i)) (Real.tan (bfPsi (ψ₀ i) t / 2) / Real.cos t) t := fun i ↦
      hasDerivAt_bfPsi_and_bfBeta ht_nn ht_lt (hψ_pos i) (hψ_lt i) (hsin_i i)
    set S_tan := ∑ i : Fin m, Real.tan (bfPsi (ψ₀ i) t / 2)
    have hsum_rot : ∑ i : Fin m, Real.tan (bfPsi (ψ₀ (cycNextFin hm0 i)) t / 2) = S_tan :=
      Fintype.sum_equiv (cycNextEquiv hm0) _ _ (fun _ ↦ rfl)
    have hd_sum_θ : HasDerivAt
        (fun s ↦ ∑ i : Fin m, (θ₀ i - bfBeta (ψ₀ i) s - bfBeta (ψ₀ (cycNextFin hm0 i)) s))
        (-(2 * S_tan / Real.cos t)) t := by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((hasDerivAt_const t (θ₀ i)).sub (hd_pb i).2).sub (hd_pb (cycNextFin hm0 i)).2
      convert h1 using 1
      simp only [zero_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        hsum_rot]
      ring
    set L := bfLen hm0 ψ₀ θ₀ t
    set A := bfArea hm0 ψ₀ θ₀ t
    set dL := -(L * Real.tan t) - 2 * S_tan
    have hd_L : HasDerivAt (bfLen hm0 ψ₀ θ₀) dL t := by
      have h1 : HasDerivAt (bfLen hm0 ψ₀ θ₀)
          ((-Real.sin t) *
              (∑ i : Fin m, (θ₀ i - bfBeta (ψ₀ i) t - bfBeta (ψ₀ (cycNextFin hm0 i)) t)) +
            Real.cos t * (-(2 * S_tan / Real.cos t))) t :=
        (Real.hasDerivAt_cos t).fun_mul hd_sum_θ
      convert h1 using 1
      dsimp [dL, L, bfLen]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc_pos.ne']
      ring
    have hd_A : HasDerivAt (bfArea hm0 ψ₀ θ₀) (-L) t := by
      have hsum_psi : HasDerivAt (fun s ↦ ∑ i : Fin m, bfPsi (ψ₀ i) s)
          (2 * S_tan * Real.tan t) t := by
        have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hd_pb i).1
        convert h1 using 1
        simp only [← Finset.sum_mul, ← Finset.mul_sum, S_tan]
      have hprod := hd_L.fun_mul (Real.hasDerivAt_tan hc_pos.ne')
      have h1 : HasDerivAt (bfArea hm0 ψ₀ θ₀)
          ((0 - 2 * S_tan * Real.tan t) -
            (dL * Real.tan t + L * (1 / Real.cos t ^ 2))) t :=
        ((hasDerivAt_const t (2 * Real.pi)).fun_sub hsum_psi).fun_sub hprod
      convert h1 using 1
      dsimp [dL]
      rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hc_pos.ne']
      linear_combination -L * hsc
    have hd_F : HasDerivAt (bfDeficit hm0 ψ₀ θ₀) (2 * L * dL + 2 * (2 * Real.pi - A) * L) t := by
      have hsq : HasDerivAt (fun s ↦ bfLen hm0 ψ₀ θ₀ s ^ 2) (2 * L * dL) t := by
        have h1 := hd_L.fun_pow 2
        convert h1 using 1
        change 2 * L * dL = ((2 : ℕ) : ℝ) * L ^ (2 - 1) * dL
        norm_num
      have hquad : HasDerivAt (fun s ↦ bfArea hm0 ψ₀ θ₀ s * (4 * Real.pi - bfArea hm0 ψ₀ θ₀ s))
          ((-L) * (4 * Real.pi - A) + A * (0 - (-L))) t :=
        hd_A.fun_mul ((hasDerivAt_const t (4 * Real.pi)).fun_sub hd_A)
      have h1 : HasDerivAt (bfDeficit hm0 ψ₀ θ₀)
          (2 * L * dL - ((-L) * (4 * Real.pi - A) + A * (0 - (-L)))) t :=
        hsq.fun_sub hquad
      convert h1 using 1
      ring
    have hpsi_le_tan : ∑ i : Fin m, bfPsi (ψ₀ i) t ≤ 2 * S_tan := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hIoo := (bfPsi_and_bfBeta_bounds ht_nn ht_lt (hψ_pos i) (hψ_lt i) (hsin_i i)).2.2.2.2.2.1
      have hle := le_tan_of_nonneg_of_lt_pi_div_two hIoo.1.le hIoo.2
      linarith
    have hdL_le : dL ≤ -(2 * Real.pi - A) := by
      dsimp [dL, A, bfArea]
      linarith
    have hL_ge : 0 ≤ L := hL_nn t ⟨ht.1.le, ht.2.le⟩
    exact ⟨2 * L * dL + 2 * (2 * Real.pi - A) * L, hd_F,
      by linarith [sph_bol_fiala_deriv_nonpos hL_ge hdL_le]⟩
  have hanti : AntitoneOn (bfDeficit hm0 ψ₀ θ₀) (Set.Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hcont_F
      (fun t ht ↦ let ⟨_, hd, _⟩ := hderiv_F t ht; hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ let ⟨_, hd, hle⟩ := hderiv_F t ht; hd.deriv ▸ hle)
  exact hanti ⟨le_rfl, ht₀₁⟩ ⟨ht₀₁, le_rfl⟩ ht₀₁

/-! #### 4.2 Explicit Rotation, Parallel Vertices, Small-Circle Arcs & Tangent Normals -/

/-- Counterclockwise rotation of a vector `u ∈ n^\perp` around unit axis `n : Euc 3`
by angle `α`. -/
def rotAround (n u : Euc 3) (α : ℝ) : Euc 3 :=
  Real.cos α • u + Real.sin α • cross3 n u

-- tier: T1
theorem rotAround_zero (n u : Euc 3) : rotAround n u 0 = u := by
  simp [rotAround]

-- tier: T1
theorem rotAround_add {n u : Euc 3} (hn : ‖n‖ = 1) (hnu : ⟪n, u⟫ = 0) (α β : ℝ) :
    rotAround n (rotAround n u α) β = rotAround n u (α + β) := by
  dsimp [rotAround]
  rw [cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_cross3, hnu,
    real_inner_self_eq_norm_sq, hn, one_pow, zero_smul, one_smul, zero_sub, smul_neg,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_neg, smul_smul,
    Real.cos_add, Real.sin_add]
  module

-- tier: T1
theorem rotAround_norm_and_orth {n u : Euc 3} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (hnu : ⟪n, u⟫ = 0) (α : ℝ) :
    ‖rotAround n u α‖ = 1 ∧ ⟪n, rotAround n u α⟫ = 0 := by
  have hcu_norm : ‖cross3 n u‖ ^ 2 = 1 := by
    rw [norm_cross3_sq, hn, hu, hnu]; norm_num
  have hu_cu : ⟪u, cross3 n u⟫ = 0 :=
    (real_inner_comm (cross3 n u) u).trans (cross3_cramer_and_wallJump n u 0 0).2.1
  have hn_cu : ⟪n, cross3 n u⟫ = 0 :=
    (real_inner_comm (cross3 n u) n).trans (cross3_cramer_and_wallJump n u 0 0).1
  have hsq : ‖rotAround n u α‖ ^ 2 = 1 := by
    dsimp [rotAround]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu, one_pow, mul_one, hcu_norm, mul_one,
      inner_smul_right, real_inner_smul_left, hu_cu, mul_zero, mul_zero, mul_zero, add_zero]
    have hsc := Real.sin_sq_add_cos_sq α; linarith
  refine ⟨(sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (rotAround n u α)]), ?_⟩
  dsimp [rotAround]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hnu, hn_cu, mul_zero, mul_zero, add_zero]

-- tier: T1
theorem rotAround_eq_self_imp {n u : Euc 3} (hu : ‖u‖ = 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2pi : α < 2 * Real.pi) (heq : rotAround n u α = u) : α = 0 := by
  have hu_cu : ⟪u, cross3 n u⟫ = 0 :=
    (real_inner_comm (cross3 n u) u).trans (cross3_cramer_and_wallJump n u 0 0).2.1
  have hcos : Real.cos α = 1 := by
    have h := congrArg (⟪u, ·⟫) heq
    dsimp [rotAround] at h
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      hu_cu] at h
    linarith
  by_contra hne
  have hpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hne)
  by_cases hle : α ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα0, hle⟩ hpos
    rw [Real.cos_zero] at hlt; linarith
  · push Not at hle
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (show 0 < 2 * Real.pi - α by linarith)
    rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith

/-- Explicit parallel vertex `v(n₁, n₂, t)` lying on `⟪x, n₁⟫ = ⟪x, n₂⟫ = sin t` with
`⟪cross3 n₁ n₂, x⟫ ≥ 0`. -/
def bfVertexVec (n₁ n₂ : Euc 3) (t : ℝ) : Euc 3 :=
  let ψ₀ := Real.arccos ⟪n₁, n₂⟫
  let p := (2 * Real.cos (ψ₀ / 2))⁻¹ • (n₁ + n₂)
  let w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
  (Real.sin t / Real.cos (ψ₀ / 2)) • p +
    (Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2)) • w

-- tier: T1
/-- Basic half-angle trigonometric identities for `ψ₀ = arccos ⟪n₁, n₂⟫` when `|⟪n₁, n₂⟫| < 1`. -/
theorem arccos_half_identities {c : ℝ} (hc : |c| < 1) :
    let ψ₀ := Real.arccos c
    0 < ψ₀ ∧ ψ₀ < Real.pi ∧
    0 < Real.sin (ψ₀ / 2) ∧ 0 < Real.cos (ψ₀ / 2) ∧ 0 < Real.sin ψ₀ ∧
    Real.cos ψ₀ = c ∧
    2 * Real.cos (ψ₀ / 2) ^ 2 = 1 + c ∧
    2 * Real.sin (ψ₀ / 2) ^ 2 = 1 - c ∧
    Real.sin ψ₀ = 2 * Real.sin (ψ₀ / 2) * Real.cos (ψ₀ / 2) := by
  have hc1 : -1 < c ∧ c < 1 := abs_lt.mp hc
  set ψ₀ := Real.arccos c
  have hψ0 : 0 < ψ₀ := Real.arccos_pos.mpr hc1.2
  have hψpi : ψ₀ < Real.pi := Real.arccos_lt_pi.mpr hc1.1
  have hsh : 0 < Real.sin (ψ₀ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hch : 0 < Real.cos (ψ₀ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin ψ₀ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψpi
  have hcos : Real.cos ψ₀ = c := Real.cos_arccos hc1.1.le hc1.2.le
  have h2c : 2 * Real.cos (ψ₀ / 2) ^ 2 = 1 + c := by
    have h1 := Real.cos_two_mul (ψ₀ / 2)
    rw [show 2 * (ψ₀ / 2) = ψ₀ by ring, hcos] at h1; linarith
  have h2s : 2 * Real.sin (ψ₀ / 2) ^ 2 = 1 - c := by
    have hsc := Real.sin_sq_add_cos_sq (ψ₀ / 2); linarith
  have h2sc : Real.sin ψ₀ = 2 * Real.sin (ψ₀ / 2) * Real.cos (ψ₀ / 2) := by
    have h1 := Real.sin_two_mul (ψ₀ / 2)
    rwa [show 2 * (ψ₀ / 2) = ψ₀ by ring] at h1
  exact ⟨hψ0, hψpi, hsh, hch, hs, hcos, h2c, h2s, h2sc⟩

-- tier: T1
/-- Orthonormal bisector frame `(p, q, w)` associated to two non-collinear unit vectors `n₁, n₂`. -/
theorem bfPair_frame_spec {n₁ n₂ : Euc 3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hlt : |⟪n₁, n₂⟫| < 1) :
    let ψ₀ := Real.arccos ⟪n₁, n₂⟫
    let p := (2 * Real.cos (ψ₀ / 2))⁻¹ • (n₁ + n₂)
    let q := (2 * Real.sin (ψ₀ / 2))⁻¹ • (n₂ - n₁)
    let w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
    ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖w‖ = 1 ∧
    ⟪p, q⟫ = 0 ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧
    ⟪p, n₁⟫ = Real.cos (ψ₀ / 2) ∧ ⟪p, n₂⟫ = Real.cos (ψ₀ / 2) ∧
    ⟪q, n₁⟫ = -Real.sin (ψ₀ / 2) ∧ ⟪q, n₂⟫ = Real.sin (ψ₀ / 2) ∧
    ⟪w, n₁⟫ = 0 ∧ ⟪w, n₂⟫ = 0 ∧
    cross3 n₂ w = (Real.sin ψ₀)⁻¹ • (n₁ - ⟪n₁, n₂⟫ • n₂) ∧
    cross3 n₁ w = (Real.sin ψ₀)⁻¹ • (⟪n₁, n₂⟫ • n₁ - n₂) := by
  obtain ⟨_, _, hsh, hch, hs, hcos, h2c, h2s, h2sc⟩ := arccos_half_identities hlt
  set ψ₀ := Real.arccos ⟪n₁, n₂⟫
  set p := (2 * Real.cos (ψ₀ / 2))⁻¹ • (n₁ + n₂)
  set q := (2 * Real.sin (ψ₀ / 2))⁻¹ • (n₂ - n₁)
  set w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
  have hn12 : ⟪n₂, n₁⟫ = ⟪n₁, n₂⟫ := real_inner_comm n₁ n₂
  have hp_sq : ‖p‖ ^ 2 = 1 := by
    dsimp [p]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, hn₁, hn₂]
    field_simp [hch.ne']; linarith
  have hq_sq : ‖q‖ ^ 2 = 1 := by
    dsimp [q]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hn₁, hn₂, hn12]
    field_simp [hsh.ne']; linarith
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    dsimp [w]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_cross3_sq, hn₁, hn₂]
    have hsc := Real.sin_sq_add_cos_sq ψ₀
    rw [hcos] at hsc; field_simp [hs.ne']; linarith
  have hp_u : ‖p‖ = 1 := (sq_eq_one_iff.mp hp_sq).resolve_right (by linarith [norm_nonneg p])
  have hq_u : ‖q‖ = 1 := (sq_eq_one_iff.mp hq_sq).resolve_right (by linarith [norm_nonneg q])
  have hw_u : ‖w‖ = 1 := (sq_eq_one_iff.mp hw_sq).resolve_right (by linarith [norm_nonneg w])
  have hpq : ⟪p, q⟫ = 0 := by
    dsimp [p, q]
    rw [real_inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn₁, hn₂, hn12]
    ring
  have hwn1 : ⟪w, n₁⟫ = 0 := by
    dsimp [w]; rw [real_inner_smul_left, (cross3_cramer_and_wallJump n₁ n₂ 0 0).1, mul_zero]
  have hwn2 : ⟪w, n₂⟫ = 0 := by
    dsimp [w]; rw [real_inner_smul_left, (cross3_cramer_and_wallJump n₁ n₂ 0 0).2.1, mul_zero]
  have hpw : ⟪p, w⟫ = 0 := by
    dsimp [p]; rw [real_inner_smul_left, inner_add_left, real_inner_comm w n₁, hwn1,
      real_inner_comm w n₂, hwn2]; ring
  have hqw : ⟪q, w⟫ = 0 := by
    dsimp [q]; rw [real_inner_smul_left, inner_sub_left, real_inner_comm w n₂, hwn2,
      real_inner_comm w n₁, hwn1]; ring
  have hpn1 : ⟪p, n₁⟫ = Real.cos (ψ₀ / 2) := by
    dsimp [p]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hn₁, hn12]
    field_simp [hch.ne']; linarith
  have hpn2 : ⟪p, n₂⟫ = Real.cos (ψ₀ / 2) := by
    dsimp [p]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hn₂]
    field_simp [hch.ne']; linarith
  have hqn1 : ⟪q, n₁⟫ = -Real.sin (ψ₀ / 2) := by
    dsimp [q]; rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hn₁, hn12]
    field_simp [hsh.ne']; linarith
  have hqn2 : ⟪q, n₂⟫ = Real.sin (ψ₀ / 2) := by
    dsimp [q]; rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hn₂]
    field_simp [hsh.ne']; linarith
  have hcn2w : cross3 n₂ w = (Real.sin ψ₀)⁻¹ • (n₁ - ⟪n₁, n₂⟫ • n₂) := by
    dsimp [w]; rw [cross3_smul_right, cross3_cross3, real_inner_self_eq_norm_sq, hn₂, one_pow,
      one_smul, hn12]
  have hcn1w : cross3 n₁ w = (Real.sin ψ₀)⁻¹ • (⟪n₁, n₂⟫ • n₁ - n₂) := by
    dsimp [w]; rw [cross3_smul_right, cross3_cross3, real_inner_self_eq_norm_sq, hn₁, one_pow,
      one_smul]
  exact ⟨hp_u, hq_u, hw_u, hpq, hpw, hqw, hpn1, hpn2, hqn1, hqn2, hwn1, hwn2, hcn2w, hcn1w⟩

-- tier: T1
/-- Complete specification and uniqueness of the explicit Bol–Fiala parallel vertex
`bfVertexVec n₁ n₂ t`. -/
theorem bfVertexVec_spec {n₁ n₂ : Euc 3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hlt : |⟪n₁, n₂⟫| < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hsin : Real.sin t ≤ Real.cos (Real.arccos ⟪n₁, n₂⟫ / 2)) :
    let ψ₀ := Real.arccos ⟪n₁, n₂⟫
    let v := bfVertexVec n₁ n₂ t
    ‖v‖ = 1 ∧ ⟪v, n₁⟫ = Real.sin t ∧ ⟪v, n₂⟫ = Real.sin t ∧
    ⟪cross3 n₁ n₂, v⟫ =
      Real.sin ψ₀ * Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2) ∧
    (∀ x : Euc 3, ‖x‖ = 1 → ⟪x, n₁⟫ = Real.sin t → ⟪x, n₂⟫ = Real.sin t →
      0 ≤ ⟪cross3 n₁ n₂, x⟫ → x = v) := by
  set ψ₀ := Real.arccos ⟪n₁, n₂⟫
  set p := (2 * Real.cos (ψ₀ / 2))⁻¹ • (n₁ + n₂)
  set q := (2 * Real.sin (ψ₀ / 2))⁻¹ • (n₂ - n₁)
  set w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
  set v := bfVertexVec n₁ n₂ t
  obtain ⟨_, _, hsh, hch, hs, hcos, h2c, _, _⟩ := arccos_half_identities hlt
  obtain ⟨hp_u, hq_u, hw_u, hpq, hpw, hqw, hpn1, hpn2, hqn1, hqn2, hwn1, hwn2, _, _⟩ :=
    bfPair_frame_spec hn₁ hn₂ hlt
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_t_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hD_nn : 0 ≤ Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 := by
    rw [(bf_trig_denom_identities hcos_t hch).1]; nlinarith
  have hv_def : v = (Real.sin t / Real.cos (ψ₀ / 2)) • p +
      (Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2)) • w := rfl
  have hp_u' : ‖p‖ = 1 := hp_u
  have hw_u' : ‖w‖ = 1 := hw_u
  have hpw' : ⟪p, w⟫ = 0 := hpw
  have hpn1' : ⟪p, n₁⟫ = Real.cos (ψ₀ / 2) := hpn1
  have hpn2' : ⟪p, n₂⟫ = Real.cos (ψ₀ / 2) := hpn2
  have hwn1' : ⟪w, n₁⟫ = 0 := hwn1
  have hwn2' : ⟪w, n₂⟫ = 0 := hwn2
  have hnp : ‖(Real.sin t / Real.cos (ψ₀ / 2)) • p‖ ^ 2 =
      (Real.sin t / Real.cos (ψ₀ / 2)) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp_u', one_pow, mul_one]
  have hnw : ‖(Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2)) • w‖ ^ 2 =
      (Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2)) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_u', one_pow, mul_one]
  have hch' : 0 < Real.cos (ψ₀ / 2) := hch
  have hD1 : Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 = Real.cos (ψ₀ / 2) ^ 2 - Real.sin t ^ 2 :=
    (bf_trig_denom_identities hcos_t hch').1
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [hv_def, norm_add_sq_real, hnp, hnw, inner_smul_right, real_inner_smul_left, hpw',
      mul_zero, mul_zero, mul_zero, add_zero, div_pow, div_pow, Real.sq_sqrt hD_nn, hD1]
    field_simp [hch'.ne']; ring
  have hv_u : ‖v‖ = 1 := (sq_eq_one_iff.mp hv_sq).resolve_right (by linarith [norm_nonneg v])
  have hvn1 : ⟪v, n₁⟫ = Real.sin t := by
    rw [hv_def, inner_add_left, real_inner_smul_left, hpn1', real_inner_smul_left, hwn1',
      mul_zero, add_zero, div_mul_cancel₀ _ hch'.ne']
  have hvn2 : ⟪v, n₂⟫ = Real.sin t := by
    rw [hv_def, inner_add_left, real_inner_smul_left, hpn2', real_inner_smul_left, hwn2',
      mul_zero, add_zero, div_mul_cancel₀ _ hch'.ne']
  have hcw : ⟪cross3 n₁ n₂, v⟫ =
      Real.sin ψ₀ * Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2) := by
    have hce : cross3 n₁ n₂ = Real.sin ψ₀ • w := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [hce, real_inner_smul_left, hv_def, inner_add_right, inner_smul_right,
      real_inner_comm p w, hpw', inner_smul_right, real_inner_self_eq_norm_sq, hw_u']
    ring
  refine ⟨hv_u, hvn1, hvn2, hcw, fun x hx hx1 hx2 hcx ↦ ?_⟩
  have hxp : ⟪x, p⟫ = Real.sin t / Real.cos (ψ₀ / 2) := by
    dsimp [p]; rw [inner_smul_right, inner_add_right, hx1, hx2]; field_simp [hch'.ne']; ring
  have hxq : ⟪x, q⟫ = 0 := by
    dsimp [q]; rw [inner_smul_right, inner_sub_right, hx2, hx1, sub_self, mul_zero]
  have hdecomp := euc3_orthonormal_decomp hp_u' hq_u hw_u' hpq hpw' hqw x
  have hxw_nn : 0 ≤ ⟪x, w⟫ := by
    dsimp [w]; rw [inner_smul_right, real_inner_comm]
    exact mul_nonneg (inv_pos.mpr hs).le hcx
  have hxw_sq : ⟪x, w⟫ ^ 2 = (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2) ^ 2 := by
    have hnorm := congrArg (fun z : Euc 3 ↦ ‖z‖ ^ 2) hdecomp
    have hnxw : ‖⟪x, w⟫ • w‖ ^ 2 = ⟪x, w⟫ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_u', one_pow, mul_one]
    rw [hx, one_pow, hxp, hxq, zero_smul, add_zero, norm_add_sq_real, hnp, hnxw,
      inner_smul_right, real_inner_smul_left, hpw', mul_zero, mul_zero, mul_zero, add_zero] at hnorm
    rw [hD1]; have h1 : 1 - Real.sin t ^ 2 / Real.cos (ψ₀ / 2) ^ 2 =
        (Real.cos (ψ₀ / 2) ^ 2 - Real.sin t ^ 2) / Real.cos (ψ₀ / 2) ^ 2 := by
      field_simp [hch'.ne']
    rw [div_pow] at hnorm; linarith
  have hxw : ⟪x, w⟫ = Real.sqrt (Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2) / Real.cos (ψ₀ / 2) := by
    rw [← Real.sqrt_sq hxw_nn, hxw_sq, Real.sqrt_div hD_nn, Real.sqrt_sq hch'.le]
  rw [hv_def, hdecomp, hxp, hxq, zero_smul, add_zero, hxw]

-- tier: T1
/-- Radial projections of `bfVertexVec n₁ n₂ t` onto the small-circle planes `n₂^\perp` and
`n₁^\perp` rotate by `+bfBeta ψ₀ t` and `-bfBeta ψ₀ t` respectively. -/
theorem bfVertexVec_radial {n₁ n₂ : Euc 3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hlt : |⟪n₁, n₂⟫| < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hsin : Real.sin t ≤ Real.cos (Real.arccos ⟪n₁, n₂⟫ / 2)) :
    let ψ₀ := Real.arccos ⟪n₁, n₂⟫
    let w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
    let v := bfVertexVec n₁ n₂ t
    (Real.cos t)⁻¹ • (v - Real.sin t • n₂) = rotAround n₂ w (bfBeta ψ₀ t) ∧
    (Real.cos t)⁻¹ • (v - Real.sin t • n₁) = rotAround n₁ w (-bfBeta ψ₀ t) := by
  obtain ⟨_, _, hsh, hch, _, _, h2c, _, h2sc⟩ := arccos_half_identities hlt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcn2w, hcn1w⟩ := bfPair_frame_spec hn₁ hn₂ hlt
  set ψ₀ := Real.arccos ⟪n₁, n₂⟫
  set w := (Real.sin ψ₀)⁻¹ • cross3 n₁ n₂
  set v := bfVertexVec n₁ n₂ t
  set s_t := Real.sin t
  set c_t := Real.cos t
  set c_h := Real.cos (ψ₀ / 2)
  set rD := Real.sqrt (c_t ^ 2 - Real.sin (ψ₀ / 2) ^ 2)
  have hcos_t : 0 < c_t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_t_nn : 0 ≤ s_t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  obtain ⟨hd1, _, hd3⟩ := bf_trig_denom_identities hcos_t hch
  have hD_nn : 0 ≤ c_t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 := by rw [hd1]; nlinarith
  have harg_nn : 0 ≤ Real.tan t * Real.tan (ψ₀ / 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; positivity
  have harg_le1 : Real.tan t * Real.tan (ψ₀ / 2) ≤ 1 := by
    have hsq : 0 ≤ 1 - (Real.tan t * Real.tan (ψ₀ / 2)) ^ 2 := by
      rw [hd3]; exact div_nonneg hD_nn (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  have hsin_b : Real.sin (bfBeta ψ₀ t) = Real.tan t * Real.tan (ψ₀ / 2) :=
    Real.sin_arcsin (by linarith) harg_le1
  have hcos_b : Real.cos (bfBeta ψ₀ t) = rD / (c_t * c_h) := by
    rw [bfBeta, Real.cos_arcsin, hd3, Real.sqrt_div hD_nn, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hcos_t.le, Real.sqrt_sq hch.le]
  have htan_id : Real.tan t * Real.tan (ψ₀ / 2) * (Real.sin ψ₀)⁻¹ =
      s_t / (2 * c_t * c_h ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, h2sc]
    change s_t / c_t * (Real.sin (ψ₀ / 2) / c_h) * (2 * Real.sin (ψ₀ / 2) * c_h)⁻¹ = _
    field_simp [hcos_t.ne', hch.ne', hsh.ne']
  have hc1 : c_t⁻¹ * (s_t / c_h * (2 * c_h)⁻¹) = s_t / (2 * c_t * c_h ^ 2) := by
    field_simp [hcos_t.ne', hch.ne']
  have hc2 : c_t⁻¹ * (rD / c_h) = rD / (c_t * c_h) := by
    field_simp [hcos_t.ne', hch.ne']
  have hc3 : s_t / (2 * c_t * c_h ^ 2) - c_t⁻¹ * s_t =
      -(s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) := by
    field_simp [hcos_t.ne', hch.ne']
    linear_combination -s_t * h2c
  have hv_exp : v = (s_t / c_h * (2 * c_h)⁻¹) • (n₁ + n₂) + (rD / c_h) • w := by
    have h0 : v = (s_t / c_h) • ((2 * c_h)⁻¹ • (n₁ + n₂)) + (rD / c_h) • w := rfl
    rw [h0, smul_smul]
  have hlin : s_t / (2 * c_t * c_h ^ 2) - c_t⁻¹ * s_t +
      s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫ = 0 := by linarith [hc3]
  have hrt1 : (Real.tan t * Real.tan (ψ₀ / 2)) •
        ((Real.sin ψ₀)⁻¹ • (n₁ - ⟪n₁, n₂⟫ • n₂)) =
      (s_t / (2 * c_t * c_h ^ 2)) • n₁ -
        (s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₂ := by
    rw [smul_smul, htan_id, smul_sub, smul_smul]
  have hrt2 : (-(Real.tan t * Real.tan (ψ₀ / 2))) •
        ((Real.sin ψ₀)⁻¹ • (⟪n₁, n₂⟫ • n₁ - n₂)) =
      (s_t / (2 * c_t * c_h ^ 2)) • n₂ -
        (s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₁ := by
    rw [neg_smul, smul_smul, htan_id, smul_sub, smul_smul, neg_sub]
  constructor
  · change c_t⁻¹ • (v - s_t • n₂) =
        Real.cos (bfBeta ψ₀ t) • w + Real.sin (bfBeta ψ₀ t) • cross3 n₂ w
    rw [hv_exp, hcos_b, hsin_b, hcn2w, hrt1]
    have hlhs : c_t⁻¹ • ((s_t / c_h * (2 * c_h)⁻¹) • (n₁ + n₂) + (rD / c_h) • w - s_t • n₂) =
        (s_t / (2 * c_t * c_h ^ 2)) • n₁ + (s_t / (2 * c_t * c_h ^ 2)) • n₂ +
          (rD / (c_t * c_h)) • w - (c_t⁻¹ * s_t) • n₂ := by
      rw [smul_sub, smul_add, smul_add, smul_add]
      congr 1
      · congr 1
        · congr 1 <;> rw [smul_smul, hc1]
        · rw [smul_smul, hc2]
      · rw [smul_smul]
    rw [hlhs, ← sub_eq_zero]
    calc ((s_t / (2 * c_t * c_h ^ 2)) • n₁ + (s_t / (2 * c_t * c_h ^ 2)) • n₂ +
            (rD / (c_t * c_h)) • w - (c_t⁻¹ * s_t) • n₂) -
          ((rD / (c_t * c_h)) • w + ((s_t / (2 * c_t * c_h ^ 2)) • n₁ -
            (s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₂))
        = (s_t / (2 * c_t * c_h ^ 2) - c_t⁻¹ * s_t +
            s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₂ := by module
      _ = 0 := by rw [hlin, zero_smul]
  · change c_t⁻¹ • (v - s_t • n₁) =
        Real.cos (-bfBeta ψ₀ t) • w + Real.sin (-bfBeta ψ₀ t) • cross3 n₁ w
    rw [hv_exp, Real.cos_neg, Real.sin_neg, hcos_b, hsin_b, hcn1w, hrt2]
    have hlhs : c_t⁻¹ • ((s_t / c_h * (2 * c_h)⁻¹) • (n₁ + n₂) + (rD / c_h) • w - s_t • n₁) =
        (s_t / (2 * c_t * c_h ^ 2)) • n₁ + (s_t / (2 * c_t * c_h ^ 2)) • n₂ +
          (rD / (c_t * c_h)) • w - (c_t⁻¹ * s_t) • n₁ := by
      rw [smul_sub, smul_add, smul_add, smul_add]
      congr 1
      · congr 1
        · congr 1 <;> rw [smul_smul, hc1]
        · rw [smul_smul, hc2]
      · rw [smul_smul]
    rw [hlhs, ← sub_eq_zero]
    calc ((s_t / (2 * c_t * c_h ^ 2)) • n₁ + (s_t / (2 * c_t * c_h ^ 2)) • n₂ +
            (rD / (c_t * c_h)) • w - (c_t⁻¹ * s_t) • n₁) -
          ((rD / (c_t * c_h)) • w + ((s_t / (2 * c_t * c_h ^ 2)) • n₂ -
            (s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₁))
        = (s_t / (2 * c_t * c_h ^ 2) - c_t⁻¹ * s_t +
            s_t / (2 * c_t * c_h ^ 2) * ⟪n₁, n₂⟫) • n₁ := by module
      _ = 0 := by rw [hlin, zero_smul]

/-- Unit inward tangent normal `N(n, x, t) = (n - sin t • x) / cos t ∈ T_x S^2` to the small circle
`{⟪·, n⟫ = sin t}` at `x`. -/
def bfTanNormal (n x : Euc 3) (t : ℝ) : Euc 3 :=
  (Real.cos t)⁻¹ • (n - Real.sin t • x)

-- tier: T1
theorem bfTanNormal_spec {n x : Euc 3} (hn : ‖n‖ = 1) (hx : ‖x‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < Real.pi / 2) (hxn : ⟪x, n⟫ = Real.sin t) :
    ‖bfTanNormal n x t‖ = 1 ∧ ⟪bfTanNormal n x t, x⟫ = 0 := by
  have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsq : ‖bfTanNormal n x t‖ ^ 2 = 1 := by
    dsimp [bfTanNormal]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hn, hx, inner_smul_right, real_inner_comm x n, hxn]
    have hsc := Real.sin_sq_add_cos_sq t
    field_simp [hc_pos.ne']; linarith
  refine ⟨(sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (bfTanNormal n x t)]), ?_⟩
  dsimp [bfTanNormal]
  rw [real_inner_smul_left, inner_sub_left, real_inner_comm x n, hxn, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx]
  ring

-- tier: T1
theorem bfTanNormal_pair_spec {n₁ n₂ x : Euc 3} (_hn₁ : ‖n₁‖ = 1) (_hn₂ : ‖n₂‖ = 1)
    (hx : ‖x‖ = 1) (hlt : |⟪n₁, n₂⟫| < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hsin : Real.sin t ≤ Real.cos (Real.arccos ⟪n₁, n₂⟫ / 2))
    (hx1 : ⟪x, n₁⟫ = Real.sin t) (hx2 : ⟪x, n₂⟫ = Real.sin t) :
    let ψ₀ := Real.arccos ⟪n₁, n₂⟫
    ⟪bfTanNormal n₁ x t, bfTanNormal n₂ x t⟫ = Real.cos (bfPsi ψ₀ t) ∧
    ⟪cross3 (bfTanNormal n₁ x t) (bfTanNormal n₂ x t), x⟫ =
      (Real.cos t ^ 2)⁻¹ * ⟪cross3 n₁ n₂, x⟫ := by
  obtain ⟨_, _, hsh, hch, _, _, _, h2s, _⟩ := arccos_half_identities hlt
  set ψ₀ := Real.arccos ⟪n₁, n₂⟫
  have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hD_nn : 0 ≤ Real.cos t ^ 2 - Real.sin (ψ₀ / 2) ^ 2 := by
    rw [(bf_trig_denom_identities hc_pos hch).1]; nlinarith
  have ha_le1 : Real.sin (ψ₀ / 2) / Real.cos t ≤ 1 := by
    rw [div_le_one hc_pos]; nlinarith [hsh, hc_pos]
  have hinner : ⟪bfTanNormal n₁ x t, bfTanNormal n₂ x t⟫ = Real.cos (bfPsi ψ₀ t) := by
    dsimp [bfTanNormal, bfPsi]
    have ha_nn : 0 ≤ Real.sin (ψ₀ / 2) / Real.cos t := div_nonneg hsh.le hc_pos.le
    have h1m_nn : 0 ≤ 1 - (Real.sin (ψ₀ / 2) / Real.cos t) ^ 2 := by nlinarith
    rw [Real.cos_two_mul', Real.cos_arcsin, Real.sq_sqrt h1m_nn,
      Real.sin_arcsin (by linarith) ha_le1,
      real_inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, real_inner_comm x n₁, hx1, hx2]
    have hsc := Real.sin_sq_add_cos_sq t
    field_simp [hc_pos.ne']; linarith [h2s]
  have hcross : ⟪cross3 (bfTanNormal n₁ x t) (bfTanNormal n₂ x t), x⟫ =
      (Real.cos t ^ 2)⁻¹ * ⟪cross3 n₁ n₂, x⟫ := by
    dsimp [bfTanNormal]
    rw [cross3_smul_left, cross3_smul_right, smul_smul, real_inner_smul_left,
      sub_eq_add_neg, sub_eq_add_neg, cross3_add_left, cross3_add_right, cross3_add_right,
      inner_add_left, inner_add_left, inner_add_left,
      cross3_neg_right, cross3_smul_right, inner_neg_left, real_inner_smul_left,
      (cross3_cramer_and_wallJump n₁ x 0 0).2.1,
      cross3_neg_left, cross3_smul_left, inner_neg_left, real_inner_smul_left,
      (cross3_cramer_and_wallJump x n₂ 0 0).1,
      cross3_neg_left, cross3_neg_right, neg_neg, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, smul_zero, inner_zero_left]
    ring
  exact ⟨hinner, hcross⟩

/-- Point along the parallel small-circle arc of cap `n_cur` starting at
`bfVertexVec n_prev n_cur t`
and rotating counterclockwise around `n_cur` by angle `α`. -/
def bfArcPt (n_prev n_cur : Euc 3) (t α : ℝ) : Euc 3 :=
  let v := bfVertexVec n_prev n_cur t
  let u := (Real.cos t)⁻¹ • (v - Real.sin t • n_cur)
  Real.sin t • n_cur + Real.cos t • rotAround n_cur u α

-- tier: T1
theorem bfArcPt_basic {n_prev n_cur : Euc 3} (hp : ‖n_prev‖ = 1) (hc : ‖n_cur‖ = 1)
    (hlt : |⟪n_prev, n_cur⟫| < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hsin : Real.sin t ≤ Real.cos (Real.arccos ⟪n_prev, n_cur⟫ / 2)) (α : ℝ) :
    bfArcPt n_prev n_cur t 0 = bfVertexVec n_prev n_cur t ∧
    ‖bfArcPt n_prev n_cur t α‖ = 1 ∧
    ⟪bfArcPt n_prev n_cur t α, n_cur⟫ = Real.sin t ∧
    HasDerivAt (bfArcPt n_prev n_cur t) (cross3 n_cur (bfArcPt n_prev n_cur t α)) α := by
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  obtain ⟨hv_u, _, hvc, _, _⟩ := bfVertexVec_spec hp hc hlt ht0 ht hsin
  set v := bfVertexVec n_prev n_cur t
  set u := (Real.cos t)⁻¹ • (v - Real.sin t • n_cur)
  have hu_orth : ⟪n_cur, u⟫ = 0 := by
    dsimp [u]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hc, real_inner_comm v n_cur, hvc]; ring
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hv_u, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hc, inner_smul_right, hvc]
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hcos_t.ne']; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have h0 : bfArcPt n_prev n_cur t 0 = v := by
    dsimp [bfArcPt]; rw [rotAround_zero]
    rw [smul_smul, mul_inv_cancel₀ hcos_t.ne', one_smul, add_sub_cancel]
  obtain ⟨hr_u, hr_o⟩ := rotAround_norm_and_orth hc hu_norm hu_orth α
  have ha_def : bfArcPt n_prev n_cur t α = Real.sin t • n_cur + Real.cos t • rotAround n_cur u α :=
    rfl
  have hnorm : ‖bfArcPt n_prev n_cur t α‖ = 1 := by
    have hsq : ‖bfArcPt n_prev n_cur t α‖ ^ 2 = 1 := by
      have h1 : ‖Real.sin t • n_cur‖ ^ 2 = Real.sin t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc, one_pow, mul_one]
      have h2 : ‖Real.cos t • rotAround n_cur u α‖ ^ 2 = Real.cos t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr_u, one_pow, mul_one]
      rw [ha_def, norm_add_sq_real, h1, h2, inner_smul_right, real_inner_smul_left, hr_o,
        mul_zero, mul_zero, mul_zero, add_zero]
      exact Real.sin_sq_add_cos_sq t
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (bfArcPt n_prev n_cur t α)])
  have hinc : ⟪bfArcPt n_prev n_cur t α, n_cur⟫ = Real.sin t := by
    rw [ha_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hc, real_inner_comm n_cur (rotAround n_cur u α), hr_o]
    ring
  have hderiv : HasDerivAt (bfArcPt n_prev n_cur t)
      (cross3 n_cur (bfArcPt n_prev n_cur t α)) α := by
    have hd1 : HasDerivAt (fun s ↦ Real.cos s • u) ((-Real.sin α) • u) α :=
      (Real.hasDerivAt_cos α).smul_const u
    have hd2 : HasDerivAt (fun s ↦ Real.sin s • cross3 n_cur u) (Real.cos α • cross3 n_cur u) α :=
      (Real.hasDerivAt_sin α).smul_const (cross3 n_cur u)
    have hd3 : HasDerivAt (bfArcPt n_prev n_cur t)
        (0 + Real.cos t • ((-Real.sin α) • u + Real.cos α • cross3 n_cur u)) α :=
      (hasDerivAt_const α (Real.sin t • n_cur)).fun_add ((hd1.fun_add hd2).const_smul (Real.cos t))
    convert hd3 using 1
    have hcu : cross3 n_cur (cross3 n_cur u) = -u := by
      rw [cross3_cross3, hu_orth, real_inner_self_eq_norm_sq, hc, one_pow, zero_smul, one_smul,
        zero_sub]
    rw [ha_def, rotAround, cross3_add_right, cross3_smul_right, cross3_self, smul_zero, zero_add,
      cross3_smul_right, cross3_add_right, cross3_smul_right (Real.cos α),
      cross3_smul_right (Real.sin α), hcu]
    module
  exact ⟨h0, hnorm, hinc, hderiv⟩

-- tier: T1
/-- Exact endpoint propagation along the parallel flow: if `bfArcPt` hits `v_next` at `t₀` after
angle `θ(t₀)`, then for every `t ≥ t₀` (up to vertex existence) it hits `v_next(t)` after angle
`θ₀ - bfBeta ψ_prev t - bfBeta ψ_next t`. -/
theorem bfArcPt_endpoint_propagate {n_prev n_cur n_next : Euc 3}
    (hp : ‖n_prev‖ = 1) (hc : ‖n_cur‖ = 1) (hn : ‖n_next‖ = 1)
    (hlt1 : |⟪n_prev, n_cur⟫| < 1) (hlt2 : |⟪n_cur, n_next⟫| < 1)
    {t₀ t θ₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀ : t₀ < Real.pi / 2)
    (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hs10 : Real.sin t₀ ≤ Real.cos (Real.arccos ⟪n_prev, n_cur⟫ / 2))
    (hs20 : Real.sin t₀ ≤ Real.cos (Real.arccos ⟪n_cur, n_next⟫ / 2))
    (hs1 : Real.sin t ≤ Real.cos (Real.arccos ⟪n_prev, n_cur⟫ / 2))
    (hs2 : Real.sin t ≤ Real.cos (Real.arccos ⟪n_cur, n_next⟫ / 2))
    (hend0 : bfArcPt n_prev n_cur t₀
      (θ₀ - bfBeta (Real.arccos ⟪n_prev, n_cur⟫) t₀ - bfBeta (Real.arccos ⟪n_cur, n_next⟫) t₀) =
      bfVertexVec n_cur n_next t₀) :
    bfArcPt n_prev n_cur t
      (θ₀ - bfBeta (Real.arccos ⟪n_prev, n_cur⟫) t - bfBeta (Real.arccos ⟪n_cur, n_next⟫) t) =
      bfVertexVec n_cur n_next t := by
  set ψ₁ := Real.arccos ⟪n_prev, n_cur⟫
  set ψ₂ := Real.arccos ⟪n_cur, n_next⟫
  set w₁ := (Real.sin ψ₁)⁻¹ • cross3 n_prev n_cur
  set w₂ := (Real.sin ψ₂)⁻¹ • cross3 n_cur n_next
  have hw1_o : ⟪n_cur, w₁⟫ = 0 := by
    rw [real_inner_comm]; exact (bfPair_frame_spec hp hc hlt1).2.2.2.2.2.2.2.2.2.2.2.1
  have hw2_o : ⟪n_cur, w₂⟫ = 0 := by
    rw [real_inner_comm]; exact (bfPair_frame_spec hc hn hlt2).2.2.2.2.2.2.2.2.2.2.1
  have hc0 : 0 < Real.cos t₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₀⟩
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hr10 := (bfVertexVec_radial hp hc hlt1 ht₀0 ht₀ hs10).1
  have hr20 := (bfVertexVec_radial hc hn hlt2 ht₀0 ht₀ hs20).2
  have hr1 := (bfVertexVec_radial hp hc hlt1 ht0 ht hs1).1
  have hr2 := (bfVertexVec_radial hc hn hlt2 ht0 ht hs2).2
  have hrot0 : rotAround n_cur w₁ (θ₀ - bfBeta ψ₂ t₀) = rotAround n_cur w₂ (-bfBeta ψ₂ t₀) := by
    have h1 := congrArg (fun z : Euc 3 ↦ (Real.cos t₀)⁻¹ • (z - Real.sin t₀ • n_cur)) hend0
    dsimp [bfArcPt] at h1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, hr10, hr20,
      rotAround_add hc hw1_o] at h1
    convert h1 using 2; ring
  have hrot_t : rotAround n_cur w₁ (θ₀ - bfBeta ψ₂ t) = rotAround n_cur w₂ (-bfBeta ψ₂ t) := by
    have h1 := congrArg (fun z ↦ rotAround n_cur z (bfBeta ψ₂ t₀ - bfBeta ψ₂ t)) hrot0
    rw [rotAround_add hc hw1_o, rotAround_add hc hw2_o] at h1
    convert h1 using 2 <;> ring
  dsimp [bfArcPt]
  rw [hr1, rotAround_add hc hw1_o,
    show bfBeta ψ₁ t + (θ₀ - bfBeta ψ₁ t - bfBeta ψ₂ t) = θ₀ - bfBeta ψ₂ t by ring,
    hrot_t, ← hr2, smul_smul, mul_inv_cancel₀ hct.ne', one_smul, add_sub_cancel]

-- tier: T1
/-- Exact inner product of `bfArcPt` with the preceding normal `n_prev` (and the succeeding normal
`n_next`). -/
theorem bfArcPt_inner_prev_and_next {n_prev n_cur n_next : Euc 3}
    (hp : ‖n_prev‖ = 1) (hc : ‖n_cur‖ = 1) (hn : ‖n_next‖ = 1)
    (hlt1 : |⟪n_prev, n_cur⟫| < 1) (hlt2 : |⟪n_cur, n_next⟫| < 1)
    {t θ α : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hs1 : Real.sin t ≤ Real.cos (Real.arccos ⟪n_prev, n_cur⟫ / 2))
    (hs2 : Real.sin t ≤ Real.cos (Real.arccos ⟪n_cur, n_next⟫ / 2))
    (hend : bfArcPt n_prev n_cur t θ = bfVertexVec n_cur n_next t) :
    let ψ₁ := Real.arccos ⟪n_prev, n_cur⟫
    let ψ₂ := Real.arccos ⟪n_cur, n_next⟫
    ⟪bfArcPt n_prev n_cur t α, n_prev⟫ - Real.sin t =
      Real.cos t * Real.sin ψ₁ * (Real.sin (bfBeta ψ₁ t + α) - Real.sin (bfBeta ψ₁ t)) ∧
    ⟪bfArcPt n_prev n_cur t α, n_next⟫ - Real.sin t =
      Real.cos t * Real.sin ψ₂ *
        (Real.sin (bfBeta ψ₂ t + (θ - α)) - Real.sin (bfBeta ψ₂ t)) := by
  set ψ₁ := Real.arccos ⟪n_prev, n_cur⟫
  set ψ₂ := Real.arccos ⟪n_cur, n_next⟫
  set w₁ := (Real.sin ψ₁)⁻¹ • cross3 n_prev n_cur
  set w₂ := (Real.sin ψ₂)⁻¹ • cross3 n_cur n_next
  obtain ⟨_, _, _, _, hs1_pos, hcos1, _, _, _⟩ := arccos_half_identities hlt1
  obtain ⟨_, _, _, _, hs2_pos, hcos2, _, _, _⟩ := arccos_half_identities hlt2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hwn1_1, hwn2_1, hcn2w1, _⟩ :=
    bfPair_frame_spec hp hc hlt1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hwn1_2, hwn2_2, _, hcn1w2⟩ :=
    bfPair_frame_spec hc hn hlt2
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hr1 := (bfVertexVec_radial hp hc hlt1 ht0 ht hs1).1
  have hr2 := (bfVertexVec_radial hc hn hlt2 ht0 ht hs2).2
  have hw1_o : ⟪n_cur, w₁⟫ = 0 := by rw [real_inner_comm]; exact hwn2_1
  have hw2_o : ⟪n_cur, w₂⟫ = 0 := by rw [real_inner_comm]; exact hwn1_2
  have h1 : ⟪bfArcPt n_prev n_cur t α, n_prev⟫ - Real.sin t =
      Real.cos t * Real.sin ψ₁ * (Real.sin (bfBeta ψ₁ t + α) - Real.sin (bfBeta ψ₁ t)) := by
    have hval : ∀ γ : ℝ, ⟪bfArcPt n_prev n_cur t γ, n_prev⟫ =
        Real.sin t * ⟪n_prev, n_cur⟫ + Real.cos t * Real.sin ψ₁ * Real.sin (bfBeta ψ₁ t + γ) := by
      intro γ
      dsimp [bfArcPt]
      rw [hr1, rotAround_add hc hw1_o]
      dsimp [rotAround]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, hwn1_1, real_inner_smul_left, hcn2w1, real_inner_smul_left,
        inner_sub_left, real_inner_self_eq_norm_sq, hp, real_inner_smul_left,
        real_inner_comm n_prev n_cur]
      have hsc := Real.sin_sq_add_cos_sq ψ₁; rw [hcos1] at hsc
      have hsub1 : (1 : ℝ) ^ 2 - ⟪n_prev, n_cur⟫ * ⟪n_prev, n_cur⟫ = Real.sin ψ₁ ^ 2 := by
        linear_combination -hsc
      rw [hsub1]; field_simp [hs1_pos.ne']; ring
    have h0 := hval 0
    rw [(bfArcPt_basic hp hc hlt1 ht0 ht hs1 0).1, (bfVertexVec_spec hp hc hlt1 ht0 ht hs1).2.1,
      add_zero] at h0
    linarith [hval α]
  have h2 : ⟪bfArcPt n_prev n_cur t α, n_next⟫ - Real.sin t =
      Real.cos t * Real.sin ψ₂ *
        (Real.sin (bfBeta ψ₂ t + (θ - α)) - Real.sin (bfBeta ψ₂ t)) := by
    have hu_eq : (Real.cos t)⁻¹ • (bfVertexVec n_prev n_cur t - Real.sin t • n_cur) =
        rotAround n_cur w₂ (-bfBeta ψ₂ t - θ) := by
      have he := congrArg (fun z : Euc 3 ↦ (Real.cos t)⁻¹ • (z - Real.sin t • n_cur)) hend
      dsimp [bfArcPt] at he
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hct.ne', one_smul, hr2] at he
      have hu_o : ⟪n_cur,
          (Real.cos t)⁻¹ • (bfVertexVec n_prev n_cur t - Real.sin t • n_cur)⟫ = 0 := by
        rw [hr1]; exact (rotAround_norm_and_orth hc
          (bfPair_frame_spec hp hc hlt1).2.2.1 hw1_o _).2
      have hback := congrArg (fun z ↦ rotAround n_cur z (-θ)) he
      rw [rotAround_add hc hu_o, add_neg_cancel, rotAround_zero, rotAround_add hc hw2_o] at hback
      simpa [sub_eq_add_neg] using hback
    have hval : ∀ γ : ℝ, ⟪bfArcPt n_prev n_cur t γ, n_next⟫ =
        Real.sin t * ⟪n_cur, n_next⟫ +
          Real.cos t * Real.sin ψ₂ * Real.sin (bfBeta ψ₂ t + (θ - γ)) := by
      intro γ
      dsimp [bfArcPt]
      rw [hu_eq, rotAround_add hc hw2_o]
      dsimp [rotAround]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, hwn2_2, real_inner_smul_left, hcn1w2, real_inner_smul_left,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
        show -bfBeta ψ₂ t - θ + γ = -(bfBeta ψ₂ t + (θ - γ)) by ring, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq ψ₂; rw [hcos2] at hsc
      have hsub2 : ⟪n_cur, n_next⟫ * ⟪n_cur, n_next⟫ - (1 : ℝ) ^ 2 = -(Real.sin ψ₂ ^ 2) := by
        linear_combination hsc
      rw [hsub2]; field_simp [hs2_pos.ne']; ring
    have hθ := hval θ
    rw [hend, (bfVertexVec_spec hc hn hlt2 ht0 ht hs2).2.2.1, sub_self, add_zero] at hθ
    linarith [hval α]
  exact ⟨h1, h2⟩

-- tier: T1
/-- Concavity of `sin` on `[0, π]`: if `0 ≤ β < π / 2`, `0 < θ < π`, and
`0 < sin (β + θ) - sin β`, then `0 < sin (β + α) - sin β` for every `α ∈ (0, θ)`. -/
theorem sin_add_sub_sin_pos_of_Ioo {β θ α : ℝ} (hβ0 : 0 ≤ β) (hβ : β < Real.pi / 2)
    (hθpi : θ < Real.pi) (hα0 : 0 < α) (hαθ : α < θ)
    (hend : 0 < Real.sin (β + θ) - Real.sin β) :
    0 < Real.sin (β + α) - Real.sin β := by
  have hlt_pi_sub : β + θ < Real.pi - β := by
    by_contra hge; push Not at hge
    by_cases hle_pi : β + θ ≤ Real.pi
    · have hmono := Real.monotoneOn_sin
        ⟨by linarith [Real.pi_pos], show Real.pi - (β + θ) ≤ Real.pi / 2 by linarith⟩
        ⟨by linarith [Real.pi_pos], hβ.le⟩ (show Real.pi - (β + θ) ≤ β by linarith)
      rw [Real.sin_pi_sub] at hmono; linarith
    · push Not at hle_pi
      have hneg : Real.sin (β + θ) ≤ 0 := by
        have h1 : Real.sin (β + θ - Real.pi) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at h1; linarith
      have hnn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
      linarith
  have h1 : β < β + α := by linarith
  have h2 : β + α < Real.pi - β := by linarith
  by_cases hmid : β + α ≤ Real.pi / 2
  · have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hβ.le⟩
      ⟨by linarith [Real.pi_pos], hmid⟩ h1
    linarith
  · push Not at hmid
    have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hβ.le⟩
      ⟨by linarith [Real.pi_pos], show Real.pi - (β + α) ≤ Real.pi / 2 by linarith⟩
      (show β < Real.pi - (β + α) by linarith)
    rw [Real.sin_pi_sub] at this; linarith

/-! #### 4.3 Non-Intersection Lemmas, Open-Semicircle Additivity & Closed-Loop Angle Sum -/

-- tier: T1
theorem inner_cross3_swap_mid (a b c : Euc 3) : ⟪cross3 a b, c⟫ = -⟪cross3 a c, b⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross3]; ring

-- tier: T1
theorem inner_cross3_cyc (a b c : Euc 3) : ⟪cross3 a b, c⟫ = ⟪cross3 b c, a⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross3]; ring

-- tier: T1
/-- **Interior Touch Impossibility**: an interior point of a small-circle arc `B_j(t)` inside
`K_{-t}` cannot touch a distinct cap circle `C_k(t)` (`n_k ≠ n_j`) while an interior point `x_*`
has `⟪x_*, n_j⟫, ⟪x_*, n_k⟫ > sin t`. -/
theorem bf_interior_touch_impossible {n_prev n_j n_k x_star : Euc 3}
    (hp : ‖n_prev‖ = 1) (hj : ‖n_j‖ = 1) (hk : ‖n_k‖ = 1) (hxs : ‖x_star‖ = 1)
    (hne : n_k ≠ n_j) (hlt : |⟪n_prev, n_j⟫| < 1) {t θ α_star : ℝ}
    (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hs : Real.sin t ≤ Real.cos (Real.arccos ⟪n_prev, n_j⟫ / 2))
    (hxj : Real.sin t < ⟪x_star, n_j⟫) (hxk : Real.sin t < ⟪x_star, n_k⟫)
    (hα0 : 0 < α_star) (hαθ : α_star < θ)
    (hge : ∀ α ∈ Set.Icc (0 : ℝ) θ, Real.sin t ≤ ⟪bfArcPt n_prev n_j t α, n_k⟫)
    (heq : ⟪bfArcPt n_prev n_j t α_star, n_k⟫ = Real.sin t) : False := by
  have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  set x := bfArcPt n_prev n_j t α_star
  obtain ⟨_, hx_u, hxj_eq, hderiv_x⟩ := bfArcPt_basic hp hj hlt ht0 ht hs α_star
  have hderiv_f : HasDerivAt (fun α ↦ ⟪bfArcPt n_prev n_j t α, n_k⟫)
      ⟪cross3 n_j x, n_k⟫ α_star := by
    simpa using hderiv_x.inner ℝ (hasDerivAt_const α_star n_k)
  have hmin : IsLocalMin (fun α ↦ ⟪bfArcPt n_prev n_j t α, n_k⟫) α_star := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hα0 hαθ) fun α hα ↦ ?_
    change ⟪x, n_k⟫ ≤ ⟪bfArcPt n_prev n_j t α, n_k⟫
    rw [heq]; exact hge α ⟨hα.1.le, hα.2.le⟩
  have hd0 : ⟪cross3 n_j x, n_k⟫ = 0 := hderiv_f.deriv ▸ hmin.deriv_eq_zero
  set N_j := bfTanNormal n_j x t
  set N_k := bfTanNormal n_k x t
  obtain ⟨hNj_u, hNj_x⟩ := bfTanNormal_spec hj hx_u ht0 ht hxj_eq
  obtain ⟨hNk_u, hNk_x⟩ := bfTanNormal_spec hk hx_u ht0 ht heq
  have hcross0 : ⟪cross3 N_j N_k, x⟫ = 0 := by
    have hc_eq : ⟪cross3 N_j N_k, x⟫ = (Real.cos t ^ 2)⁻¹ * ⟪cross3 n_j n_k, x⟫ := by
      dsimp [N_j, N_k, bfTanNormal]
      rw [cross3_smul_left, cross3_smul_right, smul_smul, real_inner_smul_left,
        sub_eq_add_neg, sub_eq_add_neg, cross3_add_left, cross3_add_right, cross3_add_right,
        inner_add_left, inner_add_left, inner_add_left,
        cross3_neg_right, cross3_smul_right, inner_neg_left, real_inner_smul_left,
        (cross3_cramer_and_wallJump n_j x 0 0).2.1,
        cross3_neg_left, cross3_smul_left, inner_neg_left, real_inner_smul_left,
        (cross3_cramer_and_wallJump x n_k 0 0).1,
        cross3_neg_left, cross3_neg_right, neg_neg, cross3_smul_left, cross3_smul_right,
        cross3_self, smul_zero, smul_zero, inner_zero_left]
      ring
    rw [hc_eq, inner_cross3_swap_mid n_j n_k x, hd0, neg_zero, mul_zero]
  have hcol : ⟪N_j, N_k⟫ = 1 ∨ ⟪N_j, N_k⟫ = -1 := by
    have hne_imp : |⟪N_j, N_k⟫| < 1 → False := fun hlt' ↦
      inner_cross3_ne_zero_of_orth_unit hx_u hNj_u hNk_u
        ((real_inner_comm N_j x).trans hNj_x) ((real_inner_comm N_k x).trans hNk_x) hlt'
        ((inner_cross3_cyc x N_j N_k).trans hcross0)
    have hle1 : |⟪N_j, N_k⟫| ≤ 1 := by
      calc |⟪N_j, N_k⟫| ≤ ‖N_j‖ * ‖N_k‖ := abs_real_inner_le_norm N_j N_k
        _ = 1 := by rw [hNj_u, hNk_u, mul_one]
    have habs : |⟪N_j, N_k⟫| = 1 := le_antisymm hle1 (not_lt.mp hne_imp)
    exact eq_or_eq_neg_of_abs_eq habs
  have hxs_le1 : ⟪x_star, x⟫ ≤ 1 := by
    calc ⟪x_star, x⟫ ≤ |⟪x_star, x⟫| := le_abs_self _
      _ ≤ ‖x_star‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hxs, hx_u, mul_one]
  set w_star := x_star - ⟪x_star, x⟫ • x
  have hwNj : 0 < ⟪w_star, N_j⟫ := by
    dsimp [w_star, N_j, bfTanNormal]
    rw [inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx_u, hxj_eq]
    have h1 : ⟪x_star, n_j⟫ - Real.sin t * ⟪x_star, x⟫ > 0 := by nlinarith
    have h2 : (Real.cos t)⁻¹ * (⟪x_star, n_j⟫ - Real.sin t * ⟪x_star, x⟫) > 0 :=
      mul_pos (inv_pos.mpr hc_pos) h1
    linarith
  have hwNk : 0 < ⟪w_star, N_k⟫ := by
    dsimp [w_star, N_k, bfTanNormal]
    rw [inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx_u, heq]
    have h1 : ⟪x_star, n_k⟫ - Real.sin t * ⟪x_star, x⟫ > 0 := by nlinarith
    have h2 : (Real.cos t)⁻¹ * (⟪x_star, n_k⟫ - Real.sin t * ⟪x_star, x⟫) > 0 :=
      mul_pos (inv_pos.mpr hc_pos) h1
    linarith
  rcases hcol with hpos1 | hneg1
  · have hNeq : N_k = N_j := by
      have hsq : ‖N_k - N_j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hNk_u, hNj_u, real_inner_comm N_j N_k, hpos1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hneq_n : n_k = n_j := by
      have h1 := congrArg (fun z : Euc 3 ↦ Real.cos t • z + Real.sin t • x) hNeq
      dsimp [N_k, N_j, bfTanNormal] at h1
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, one_smul,
        sub_add_cancel, sub_add_cancel] at h1
      exact h1
    exact hne hneq_n
  · have hNneg : N_k = -N_j := by
      have hsq : ‖N_k + N_j‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hNk_u, hNj_u, real_inner_comm N_j N_k, hneg1]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [hNneg, inner_neg_right] at hwNk; linarith

-- tier: T1
/-- Helper for `bf_vertex_touch_impossible`: if `n_k = a • n_a + b • n_b + ((1 - a - b) sin t) • v`
with `a, b > 0` and `a + b > 1`, then `v` is the unique point of `K_{-t} ∩ C_k(t)` (away from `-v`
at `t = 0`). -/
theorem bf_vertex_cone_comb_unique {n_a n_b n_k y : Euc 3}
    (ha : ‖n_a‖ = 1) (hb : ‖n_b‖ = 1) (hlt_ab : |⟪n_a, n_b⟫| < 1)
    {t a b : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hsab : Real.sin t < Real.cos (Real.arccos ⟪n_a, n_b⟫ / 2))
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hab_gt1 : 1 < a + b)
    (hnk_comb : n_k = a • n_a + b • n_b + ((1 - a - b) * Real.sin t) • bfVertexVec n_a n_b t)
    (hy_u : ‖y‖ = 1) (hyk : ⟪y, n_k⟫ = Real.sin t)
    (hya : Real.sin t ≤ ⟪y, n_a⟫) (hyb : Real.sin t ≤ ⟪y, n_b⟫)
    (hna : t = 0 → y ≠ -bfVertexVec n_a n_b t) : y = bfVertexVec n_a n_b t := by
  set v := bfVertexVec n_a n_b t
  obtain ⟨hv_u, _, _, _, hv_uniq⟩ := bfVertexVec_spec ha hb hlt_ab ht0 ht hsab.le
  have hv_u' : ‖v‖ = 1 := hv_u
  have hyv_le1 : ⟪y, v⟫ ≤ 1 := by
    calc ⟪y, v⟫ ≤ |⟪y, v⟫| := le_abs_self _
      _ ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hy_u, hv_u', mul_one]
  have hdot := congrArg (⟪y, ·⟫) hnk_comb
  rw [hyk, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at hdot
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.sin_zero] at hdot hya hyb
    have hya0 : ⟪y, n_a⟫ = 0 := by nlinarith only [hdot, hya, hyb, ha_pos, hb_pos]
    have hyb0 : ⟪y, n_b⟫ = 0 := by nlinarith only [hdot, hya, hyb, ha_pos, hb_pos]
    obtain ⟨_, _, _, _, hs_ab, _, _, _, _⟩ := arccos_half_identities hlt_ab
    set ψ₀ := Real.arccos ⟪n_a, n_b⟫
    set p := (2 * Real.cos (ψ₀ / 2))⁻¹ • (n_a + n_b)
    set q := (2 * Real.sin (ψ₀ / 2))⁻¹ • (n_b - n_a)
    set w := (Real.sin ψ₀)⁻¹ • cross3 n_a n_b
    obtain ⟨hp_u, hq_u, hw_u, hpq, hpw, hqw, _, _, _, _, _, _, _, _⟩ :=
      bfPair_frame_spec ha hb hlt_ab
    have hde := euc3_orthonormal_decomp hp_u hq_u hw_u hpq hpw hqw y
    have hyp : ⟪y, p⟫ = 0 := by
      dsimp [p]; rw [inner_smul_right, inner_add_right, hya0, hyb0]; ring
    have hyq : ⟪y, q⟫ = 0 := by
      dsimp [q]; rw [inner_smul_right, inner_sub_right, hyb0, hya0]; ring
    have hde' : y = ⟪y, w⟫ • w := by
      have := hde; rw [hyp, hyq, zero_smul, zero_smul, zero_add, zero_add] at this; exact this
    have hnorm := congrArg (fun z : Euc 3 ↦ ‖z‖ ^ 2) hde'
    rw [hy_u, one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_u, one_pow,
      mul_one] at hnorm
    have hcw : cross3 n_a n_b = Real.sin ψ₀ • w := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hs_ab.ne', one_smul]
    have hy_cr : ⟪cross3 n_a n_b, y⟫ ^ 2 = Real.sin ψ₀ ^ 2 := by
      rw [hcw, real_inner_smul_left, real_inner_comm y w, mul_pow, ← hnorm, mul_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_cr with hpos | hneg
    · exact hv_uniq y hy_u (by rwa [Real.sin_zero]) (by rwa [Real.sin_zero]) (by linarith)
    · have hneg_y : -y = v := hv_uniq (-y) (by rwa [norm_neg])
        (by rw [inner_neg_left, hya0, neg_zero, Real.sin_zero])
        (by rw [inner_neg_left, hyb0, neg_zero, Real.sin_zero])
        (by rw [inner_neg_right, hneg]; linarith)
      exact absurd (neg_eq_iff_eq_neg.mp hneg_y) (hna rfl)
  · have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith)
    have hmul_lt : (1 - a - b) * Real.sin t < 0 := mul_neg_of_neg_of_pos (by linarith) hsin_pos
    have hyv1 : ⟪y, v⟫ = 1 := by
      nlinarith only [hdot, hya, hyb, ha_pos, hb_pos, hmul_lt, hyv_le1]
    have hsq : ‖y - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hy_u, hv_u', hyv1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

-- tier: T1
/-- **Vertex Touch Impossibility**: a parallel vertex `v = bfVertexVec n_a n_b t` (with
`0 < ⟪cross3 n_a n_b, v⟫` and adjacent arcs of positive lengths inside `{⟪·, n_k⟫ ≥ sin t}`) cannot
lie on a distinct cap circle `C_k(t)` (`n_k ≠ n_a, n_b`) if `C_k(t) ∩ K_{-t}` contains two distinct
points (neither equal to `-v` when `t = 0`). -/
theorem bf_vertex_touch_impossible {n_p n_a n_b n_k : Euc 3}
    (hp : ‖n_p‖ = 1) (ha : ‖n_a‖ = 1) (hb : ‖n_b‖ = 1) (hk : ‖n_k‖ = 1)
    (hka : n_k ≠ n_a) (hkb : n_k ≠ n_b)
    (hlt_pa : |⟪n_p, n_a⟫| < 1) (hlt_ab : |⟪n_a, n_b⟫| < 1)
    {t θ_a θ_b : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hspa : Real.sin t ≤ Real.cos (Real.arccos ⟪n_p, n_a⟫ / 2))
    (hsab : Real.sin t < Real.cos (Real.arccos ⟪n_a, n_b⟫ / 2))
    (hθa : 0 < θ_a) (hθb : 0 < θ_b)
    (hend_a : bfArcPt n_p n_a t θ_a = bfVertexVec n_a n_b t)
    (hge_a : ∀ α ∈ Set.Icc (0 : ℝ) θ_a, Real.sin t ≤ ⟪bfArcPt n_p n_a t α, n_k⟫)
    (hge_b : ∀ α ∈ Set.Icc (0 : ℝ) θ_b, Real.sin t ≤ ⟪bfArcPt n_a n_b t α, n_k⟫)
    (hv_eq : ⟪bfVertexVec n_a n_b t, n_k⟫ = Real.sin t)
    {y₁ y₂ : Euc 3} (hy₁_u : ‖y₁‖ = 1) (hy₂_u : ‖y₂‖ = 1) (hy_ne : y₁ ≠ y₂)
    (hy₁_k : ⟪y₁, n_k⟫ = Real.sin t) (hy₂_k : ⟪y₂, n_k⟫ = Real.sin t)
    (hy₁_a : Real.sin t ≤ ⟪y₁, n_a⟫) (hy₁_b : Real.sin t ≤ ⟪y₁, n_b⟫)
    (hy₂_a : Real.sin t ≤ ⟪y₂, n_a⟫) (hy₂_b : Real.sin t ≤ ⟪y₂, n_b⟫)
    (hnot_anti : t = 0 → y₁ ≠ -bfVertexVec n_a n_b t ∧ y₂ ≠ -bfVertexVec n_a n_b t) : False := by
  have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  set v := bfVertexVec n_a n_b t
  obtain ⟨hv_u, hva, hvb, hcv_eq, _⟩ := bfVertexVec_spec ha hb hlt_ab ht0 ht hsab.le
  obtain ⟨_, _, _, hch, hs_ab, _, _, _, _⟩ := arccos_half_identities hlt_ab
  have hD_pos : 0 < Real.cos t ^ 2 - Real.sin (Real.arccos ⟪n_a, n_b⟫ / 2) ^ 2 := by
    rw [(bf_trig_denom_identities hc_pos hch).1]; nlinarith
  have hcv_pos : 0 < ⟪cross3 n_a n_b, v⟫ := by
    rw [hcv_eq]; exact div_pos (mul_pos hs_ab (Real.sqrt_pos.mpr hD_pos)) hch
  set N_a := bfTanNormal n_a v t
  set N_b := bfTanNormal n_b v t
  set N_k := bfTanNormal n_k v t
  obtain ⟨hNa_u', hNa_v'⟩ := bfTanNormal_spec ha hv_u ht0 ht hva
  obtain ⟨hNb_u', hNb_v'⟩ := bfTanNormal_spec hb hv_u ht0 ht hvb
  obtain ⟨hNk_u', hNk_v'⟩ := bfTanNormal_spec hk hv_u ht0 ht hv_eq
  have hv_u' : ‖v‖ = 1 := hv_u
  have hNa_u : ‖N_a‖ = 1 := hNa_u'
  have hNb_u : ‖N_b‖ = 1 := hNb_u'
  have hNk_u : ‖N_k‖ = 1 := hNk_u'
  have hNa_v : ⟪N_a, v⟫ = 0 := hNa_v'
  have hNb_v : ⟪N_b, v⟫ = 0 := hNb_v'
  have hNk_v : ⟪N_k, v⟫ = 0 := hNk_v'
  have hdet_ab : 0 < ⟪cross3 N_a N_b, v⟫ := by
    rw [(bfTanNormal_pair_spec ha hb hv_u hlt_ab ht0 ht hsab.le hva hvb).2]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hc_pos)) hcv_pos
  have hd_b_ge : 0 ≤ ⟪cross3 n_b v, n_k⟫ := by
    have hd : HasDerivAt (fun α ↦ ⟪bfArcPt n_a n_b t α, n_k⟫) ⟪cross3 n_b v, n_k⟫ (0 : ℝ) := by
      have h1 := (bfArcPt_basic ha hb hlt_ab ht0 ht hsab.le (0 : ℝ)).2.2.2
      rw [(bfArcPt_basic ha hb hlt_ab ht0 ht hsab.le (0 : ℝ)).1] at h1
      simpa using h1.inner ℝ (hasDerivAt_const (0 : ℝ) n_k)
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
    have hslope : Filter.Tendsto (slope (fun α ↦ ⟪bfArcPt n_a n_b t α, n_k⟫) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪cross3 n_b v, n_k⟫) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine ge_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsGT hθb) fun α hα ↦ ?_)
    rw [slope_def_field, sub_zero, (bfArcPt_basic ha hb hlt_ab ht0 ht hsab.le 0).1, hv_eq]
    exact div_nonneg (sub_nonneg.mpr (hge_b α ⟨hα.1.le, hα.2.le⟩)) hα.1.le
  have hd_a_le : ⟪cross3 n_a v, n_k⟫ ≤ 0 := by
    have hd : HasDerivAt (fun α ↦ ⟪bfArcPt n_p n_a t α, n_k⟫) ⟪cross3 n_a v, n_k⟫ θ_a := by
      have h1 := (bfArcPt_basic hp ha hlt_pa ht0 ht hspa θ_a).2.2.2
      rw [hend_a] at h1
      simpa using h1.inner ℝ (hasDerivAt_const θ_a n_k)
    have hsub : Set.Iio θ_a ⊆ ({θ_a} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_lt hx
    have hslope : Filter.Tendsto (slope (fun α ↦ ⟪bfArcPt n_p n_a t α, n_k⟫) θ_a)
        (nhdsWithin θ_a (Set.Iio θ_a)) (nhds ⟪cross3 n_a v, n_k⟫) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono θ_a hsub)
    refine le_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsLT hθa) fun α hα ↦ ?_)
    rw [slope_def_field, hend_a, hv_eq]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hge_a α ⟨hα.1.le, hα.2.le⟩))
      (by linarith [hα.2])
  have htriple : ∀ u : Euc 3,
      ⟪cross3 (bfTanNormal u v t) N_k, v⟫ = -(Real.cos t ^ 2)⁻¹ * ⟪cross3 u v, n_k⟫ := by
    intro u
    have hc_eq : ⟪cross3 (bfTanNormal u v t) N_k, v⟫ =
        (Real.cos t ^ 2)⁻¹ * ⟪cross3 u n_k, v⟫ := by
      dsimp [bfTanNormal, N_k]
      rw [cross3_smul_left, cross3_smul_right, smul_smul, real_inner_smul_left,
        sub_eq_add_neg, sub_eq_add_neg, cross3_add_left, cross3_add_right, cross3_add_right,
        inner_add_left, inner_add_left, inner_add_left,
        cross3_neg_right, cross3_smul_right, inner_neg_left, real_inner_smul_left,
        (cross3_cramer_and_wallJump u v 0 0).2.1,
        cross3_neg_left, cross3_smul_left, inner_neg_left, real_inner_smul_left,
        (cross3_cramer_and_wallJump v n_k 0 0).1,
        cross3_neg_left, cross3_neg_right, neg_neg, cross3_smul_left, cross3_smul_right,
        cross3_self, smul_zero, smul_zero, inner_zero_left]
      ring
    rw [hc_eq, inner_cross3_swap_mid u n_k v]; ring
  have hinv_pos : 0 < (Real.cos t ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hc_pos)
  have hNk_b_nn : 0 ≤ ⟪cross3 N_k N_b, v⟫ := by
    have hanti : cross3 N_k N_b = -cross3 N_b N_k := (cross3_cramer_and_wallJump N_b N_k 0 0).2.2.1
    rw [hanti, inner_neg_left, htriple n_b, neg_mul, neg_neg]
    exact mul_nonneg hinv_pos.le hd_b_ge
  have hNa_k_nn : 0 ≤ ⟪cross3 N_a N_k, v⟫ := by
    rw [htriple n_a, neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hd_a_le)
  have hdet_vab : 0 < ⟪cross3 v N_a, N_b⟫ := by
    rw [inner_cross3_cyc v N_a N_b]; exact hdet_ab
  have hexp := ((cross3_cramer_and_wallJump v N_a N_b N_k).2.2.2.2.2 hdet_vab.ne').1
  set c0 := ⟪cross3 N_a N_b, N_k⟫ / ⟪cross3 v N_a, N_b⟫
  set a := ⟪cross3 N_b v, N_k⟫ / ⟪cross3 v N_a, N_b⟫
  set b := ⟪cross3 v N_a, N_k⟫ / ⟪cross3 v N_a, N_b⟫
  have hc0 : c0 = 0 := by
    have h := congrArg (⟪·, v⟫) hexp
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_u',
      hNa_v, hNb_v, hNk_v, mul_zero, add_zero] at h
    linarith
  have ha_nn : 0 ≤ a := by
    refine div_nonneg ?_ hdet_vab.le
    rw [← inner_cross3_cyc N_k N_b v]; exact hNk_b_nn
  have hb_nn : 0 ≤ b := by
    refine div_nonneg ?_ hdet_vab.le
    rw [inner_cross3_cyc v N_a N_k]; exact hNa_k_nn
  have hNk_eq : N_k = a • N_a + b • N_b := by
    rw [hexp, hc0, zero_smul, zero_add]
  have hcos_inv : ∀ w : Euc 3, Real.cos t • (Real.cos t)⁻¹ • w = w := fun w ↦ by
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have ha_pos : 0 < a := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := le_antisymm hle ha_nn
    rw [ha0, zero_smul, zero_add] at hNk_eq
    have hb1 : b = 1 := by
      have h := congrArg (fun z : Euc 3 ↦ ‖z‖) hNk_eq
      rw [hNk_u, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_nn, hNb_u, mul_one] at h
      exact h.symm
    rw [hb1, one_smul] at hNk_eq
    have h1 := congrArg (fun z : Euc 3 ↦ Real.cos t • z + Real.sin t • v) hNk_eq
    dsimp [N_k, N_b, bfTanNormal] at h1
    rw [hcos_inv, hcos_inv, sub_add_cancel, sub_add_cancel] at h1
    exact hkb h1
  have hb_pos : 0 < b := by
    by_contra hle; push Not at hle
    have hb0 : b = 0 := le_antisymm hle hb_nn
    rw [hb0, zero_smul, add_zero] at hNk_eq
    have ha1 : a = 1 := by
      have h := congrArg (fun z : Euc 3 ↦ ‖z‖) hNk_eq
      rw [hNk_u, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nn, hNa_u, mul_one] at h
      exact h.symm
    rw [ha1, one_smul] at hNk_eq
    have h1 := congrArg (fun z : Euc 3 ↦ Real.cos t • z + Real.sin t • v) hNk_eq
    dsimp [N_k, N_a, bfTanNormal] at h1
    rw [hcos_inv, hcos_inv, sub_add_cancel, sub_add_cancel] at h1
    exact hka h1
  have hab_gt1 : 1 < a + b := by
    have hlt_ab_N : ⟪N_a, N_b⟫ < 1 := by
      have hne1 : ⟪N_a, N_b⟫ ≠ 1 := fun h1 ↦ by
        have hsq : ‖N_a - N_b‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hNa_u, hNb_u, h1]; ring
        have hEq : N_a = N_b := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        rw [hEq, cross3_self, inner_zero_left] at hdet_ab; exact lt_irrefl 0 hdet_ab
      have hle1 : ⟪N_a, N_b⟫ ≤ 1 := by
        calc ⟪N_a, N_b⟫ ≤ |⟪N_a, N_b⟫| := le_abs_self _
          _ ≤ ‖N_a‖ * ‖N_b‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hNa_u, hNb_u, mul_one]
      exact lt_of_le_of_ne hle1 hne1
    have hna2 : ‖a • N_a‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hNa_u, one_pow, mul_one]
    have hnb2 : ‖b • N_b‖ ^ 2 = b ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hNb_u, one_pow, mul_one]
    have hsq := congrArg (fun z : Euc 3 ↦ ‖z‖ ^ 2) hNk_eq
    rw [hNk_u, one_pow, norm_add_sq_real, hna2, hnb2, real_inner_smul_left, inner_smul_right] at hsq
    have hlt_mul : a * (b * ⟪N_a, N_b⟫) < a * b :=
      mul_lt_mul_of_pos_left
        (by simpa [mul_one] using mul_lt_mul_of_pos_left hlt_ab_N hb_pos) ha_pos
    nlinarith only [hsq, hlt_mul, ha_pos, hb_pos]
  have hnk_comb : n_k = a • n_a + b • n_b + ((1 - a - b) * Real.sin t) • v := by
    have h1 := congrArg (fun z : Euc 3 ↦ Real.cos t • z + Real.sin t • v) hNk_eq
    dsimp [N_k, N_a, N_b, bfTanNormal] at h1
    rw [hcos_inv, sub_add_cancel, smul_add, smul_comm (Real.cos t) a, smul_comm (Real.cos t) b,
      hcos_inv, hcos_inv] at h1
    rw [h1]; module
  have h1 := bf_vertex_cone_comb_unique ha hb hlt_ab ht0 ht hsab ha_pos hb_pos hab_gt1 hnk_comb
    hy₁_u hy₁_k hy₁_a hy₁_b (fun h ↦ (hnot_anti h).1)
  have h2 := bf_vertex_cone_comb_unique ha hb hlt_ab ht0 ht hsab ha_pos hb_pos hab_gt1 hnk_comb
    hy₂_u hy₂_k hy₂_a hy₂_b (fun h ↦ (hnot_anti h).2)
  exact hy_ne (h1.trans h2.symm)

-- tier: T1
/-- **Open-Semicircle Turning-Angle Monotonicity & Exact Additivity**: if unit vectors
`N : Fin (k + 1) → Euc 3` in `v^\perp` all pair positively with a unit vector `w ∈ v^\perp` and
step strictly counterclockwise (`0 < ⟪cross3 (N r) (N (r + 1)), v⟫`), then their angles in
`(-π / 2, π / 2)` strictly increase and turning angles add without wrap-around. -/
theorem semicircle_angles_strictMono_and_add {v w : Euc 3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫ = 0) {k : ℕ} (hk : 1 ≤ k) (N : Fin (k + 1) → Euc 3)
    (hNu : ∀ r, ‖N r‖ = 1) (hNv : ∀ r, ⟪N r, v⟫ = 0) (hNw : ∀ r, 0 < ⟪w, N r⟫)
    (hstep : ∀ r : Fin k, 0 < ⟪cross3 (N r.castSucc) (N r.succ), v⟫) :
    let e := cross3 v w
    let φ : Fin (k + 1) → ℝ := fun r ↦ Real.arcsin ⟪e, N r⟫
    (∀ r : Fin (k + 1), φ r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
    (∀ r : Fin k, φ r.castSucc < φ r.succ) ∧
    0 < ⟪cross3 (N 0) (N (Fin.last k)), v⟫ ∧
    Real.arccos ⟪N 0, N (Fin.last k)⟫ =
      ∑ r : Fin k, Real.arccos ⟪N r.castSucc, N r.succ⟫ := by
  set e := cross3 v w
  have he_u : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by dsimp [e]; rw [norm_cross3_sq, hv, hw, hvw]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e])
  have hwe : ⟪w, e⟫ = 0 :=
    (real_inner_comm (cross3 v w) w).trans (cross3_cramer_and_wallJump v w 0 0).2.1
  have hve : ⟪v, e⟫ = 0 :=
    (real_inner_comm (cross3 v w) v).trans (cross3_cramer_and_wallJump v w 0 0).1
  have hcw_e : cross3 w e = v := by
    dsimp [e]; rw [cross3_cross3, real_inner_self_eq_norm_sq, hw, real_inner_comm v w, hvw]; simp
  set φ : Fin (k + 1) → ℝ := fun r ↦ Real.arcsin ⟪e, N r⟫
  have hdecomp : ∀ r : Fin (k + 1),
      N r = ⟪w, N r⟫ • w + ⟪e, N r⟫ • e ∧
      ⟪w, N r⟫ ^ 2 + ⟪e, N r⟫ ^ 2 = 1 ∧
      φ r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      Real.cos (φ r) = ⟪w, N r⟫ ∧ Real.sin (φ r) = ⟪e, N r⟫ := by
    intro r
    have h1 := euc3_orthonormal_decomp hw he_u hv hwe ((real_inner_comm v w).trans hvw)
      ((real_inner_comm v e).trans hve) (N r)
    rw [hNv r, zero_smul, add_zero, real_inner_comm w (N r), real_inner_comm e (N r)] at h1
    have hsq : ⟪w, N r⟫ ^ 2 + ⟪e, N r⟫ ^ 2 = 1 := by
      have h2 := congrArg (fun z : Euc 3 ↦ ‖z‖ ^ 2) h1
      rw [hNu r, one_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hw, he_u, one_pow, mul_one, mul_one,
        real_inner_smul_left, inner_smul_right, hwe, mul_zero, mul_zero, mul_zero, add_zero] at h2
      exact h2.symm
    have hlt1 : |⟪e, N r⟫| < 1 := abs_lt.mpr ⟨by nlinarith [hNw r], by nlinarith [hNw r]⟩
    have hIoo : φ r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hlt1).1,
        Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hlt1).2⟩
    have hsin : Real.sin (φ r) = ⟪e, N r⟫ :=
      Real.sin_arcsin (abs_lt.mp hlt1).1.le (abs_lt.mp hlt1).2.le
    have hcos : Real.cos (φ r) = ⟪w, N r⟫ := by
      rw [Real.cos_arcsin, show 1 - ⟪e, N r⟫ ^ 2 = ⟪w, N r⟫ ^ 2 by linarith,
        Real.sqrt_sq (hNw r).le]
    exact ⟨h1, hsq, hIoo, hcos, hsin⟩
  have hpair : ∀ a b : Fin (k + 1),
      ⟪N a, N b⟫ = Real.cos (φ b - φ a) ∧
      ⟪cross3 (N a) (N b), v⟫ = Real.sin (φ b - φ a) := by
    intro a b
    obtain ⟨ha_d, _, _, ha_c, ha_s⟩ := hdecomp a
    obtain ⟨hb_d, _, _, hb_c, hb_s⟩ := hdecomp b
    have h1 : ⟪N a, N b⟫ = Real.cos (φ b - φ a) := by
      conv_lhs => rw [ha_d, hb_d]
      rw [Real.cos_sub, ha_c, ha_s, hb_c, hb_s]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hw, he_u, hwe, real_inner_comm w e]
      ring
    have h2 : ⟪cross3 (N a) (N b), v⟫ = Real.sin (φ b - φ a) := by
      conv_lhs => rw [ha_d, hb_d]
      rw [Real.sin_sub, ha_c, ha_s, hb_c, hb_s,
        cross3_add_left, cross3_add_right, cross3_add_right,
        cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
        cross3_smul_left, cross3_smul_right, hcw_e,
        cross3_smul_left, cross3_smul_right,
        show cross3 e w = -v by rw [(cross3_cramer_and_wallJump w e 0 0).2.2.1, hcw_e],
        cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
        zero_add, add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_left,
        real_inner_self_eq_norm_sq, hv]
      ring
    exact ⟨h1, h2⟩
  have hmono : ∀ r : Fin k, φ r.castSucc < φ r.succ := by
    intro r
    have hpos : 0 < Real.sin (φ r.succ - φ r.castSucc) := by
      rw [← (hpair r.castSucc r.succ).2]; exact hstep r
    have hlo := (hdecomp r.castSucc).2.2.1
    have hhi := (hdecomp r.succ).2.2.1
    by_contra hle; push Not at hle
    have hnp : Real.sin (φ r.succ - φ r.castSucc) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ φ r.castSucc - φ r.succ by linarith)
        (by linarith [hlo.2, hhi.1])
      rw [show φ r.castSucc - φ r.succ = -(φ r.succ - φ r.castSucc) by ring, Real.sin_neg] at this
      linarith
    linarith
  have hstep_arccos : ∀ r : Fin k,
      Real.arccos ⟪N r.castSucc, N r.succ⟫ = φ r.succ - φ r.castSucc := by
    intro r
    rw [(hpair r.castSucc r.succ).1]
    have hlo := (hdecomp r.castSucc).2.2.1
    have hhi := (hdecomp r.succ).2.2.1
    exact Real.arccos_cos (by linarith [hmono r]) (by linarith [hlo.1, hhi.2])
  have hsum : ∑ r : Fin k, Real.arccos ⟪N r.castSucc, N r.succ⟫ = φ (Fin.last k) - φ 0 := by
    simp_rw [hstep_arccos]
    have htel : ∀ n : ℕ, (hn : n ≤ k) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < n), (φ r.succ - φ r.castSucc) =
          φ ⟨n, by omega⟩ - φ 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        let r₀ : Fin k := ⟨n, by omega⟩
        have hfilt : Finset.univ.filter (fun r : Fin k ↦ r.1 < n + 1) =
            insert r₀ (Finset.univ.filter (fun r : Fin k ↦ r.1 < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r₀]; omega
        have hr₀_not : r₀ ∉ Finset.univ.filter (fun r : Fin k ↦ r.1 < n) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]; omega
        rw [hfilt, Finset.sum_insert hr₀_not, ihn (by omega)]
        have hcs : r₀.castSucc = ⟨n, by omega⟩ := Fin.ext rfl
        have hsc : r₀.succ = ⟨n + 1, by omega⟩ := Fin.ext rfl
        rw [hcs, hsc]; ring
    have hall : Finset.univ.filter (fun r : Fin k ↦ r.1 < k) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    rw [← hall, htel k le_rfl]; rfl
  have hlt_ends : φ 0 < φ (Fin.last k) := by
    have hpos : ∀ r : Fin k, 0 < φ r.succ - φ r.castSucc := fun r ↦ sub_pos.mpr (hmono r)
    have h0lt : 0 < ∑ r : Fin k, Real.arccos ⟪N r.castSucc, N r.succ⟫ :=
      Finset.sum_pos (fun r _ ↦ by rw [hstep_arccos]; exact hpos r)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith [hsum]
  have h0_Ioo := (hdecomp 0).2.2.1
  have hl_Ioo := (hdecomp (Fin.last k)).2.2.1
  have hcross_ends : 0 < ⟪cross3 (N 0) (N (Fin.last k)), v⟫ := by
    rw [(hpair 0 (Fin.last k)).2]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h0_Ioo.1, hl_Ioo.2])
  have harc_ends : Real.arccos ⟪N 0, N (Fin.last k)⟫ = φ (Fin.last k) - φ 0 := by
    rw [(hpair 0 (Fin.last k)).1]
    exact Real.arccos_cos (by linarith) (by linarith [h0_Ioo.1, hl_Ioo.2])
  exact ⟨fun r ↦ (hdecomp r).2.2.1, hmono, hcross_ends, harc_ends.trans hsum.symm⟩

-- tier: T1
/-- **Closed-Loop Positive CCW Turning Sum**: if unit vectors `N : Fin m → Euc 3` (`m ≥ 2`) in
`x_*^\perp` rotate counterclockwise by angles `ψ i ∈ (0, π]` around `x_*`, then
`2 * π ≤ ∑ i, ψ i`. -/
theorem circle_ccw_sum_ge_two_pi {x_star : Euc 3} (hxs : ‖x_star‖ = 1) {m : ℕ} (hm : 2 ≤ m)
    (N : Fin m → Euc 3) (ψ : Fin m → ℝ)
    (hNu : ∀ i, ‖N i‖ = 1) (hNx : ∀ i, ⟪N i, x_star⟫ = 0)
    (hψ_pos : ∀ i, 0 < ψ i) (hψ_le : ∀ i, ψ i ≤ Real.pi)
    (hcos : ∀ i, ⟪N (cycPrevFin (by omega) i), N i⟫ = Real.cos (ψ i))
    (hsin_nn : ∀ i, 0 ≤ ⟪cross3 (N (cycPrevFin (by omega) i)) (N i), x_star⟫) :
    2 * Real.pi ≤ ∑ i : Fin m, ψ i := by
  have hm0 : 0 < m := by omega
  obtain ⟨e₁, e₂, he1, he2, he12, he1x, he2x, hc12, _, _⟩ := exists_orthonormal_right_basis hxs
  let z : Fin m → ℂ := fun i ↦ ⟨⟪N i, e₁⟫, ⟪N i, e₂⟫⟩
  have hde : ∀ i, N i = ⟪N i, e₁⟫ • e₁ + ⟪N i, e₂⟫ • e₂ := fun i ↦ by
    have h := euc3_orthonormal_decomp he1 he2 hxs he12 he1x he2x (N i)
    rwa [hNx i, zero_smul, add_zero] at h
  have hz_ne : ∀ i, z i ≠ 0 := by
    intro i h0
    have hre : ⟪N i, e₁⟫ = 0 := congrArg Complex.re h0
    have him : ⟪N i, e₂⟫ = 0 := congrArg Complex.im h0
    have hNi0 : N i = 0 := by rw [hde i, hre, him, zero_smul, zero_smul, add_zero]
    have := hNu i; rw [hNi0, norm_zero] at this; exact zero_ne_one this
  have hstep : ∀ i : Fin m, z i = Complex.exp (Complex.I * (ψ i : ℂ)) * z (cycPrevFin hm0 i) := by
    intro i
    set ip := cycPrevFin hm0 i
    have hsin_eq : ⟪cross3 (N ip) (N i), x_star⟫ = Real.sin (ψ i) := by
      have hsq : ⟪cross3 (N ip) (N i), x_star⟫ ^ 2 = Real.sin (ψ i) ^ 2 := by
        have hcr : cross3 (N ip) (N i) =
            (⟪N ip, e₁⟫ * ⟪N i, e₂⟫ - ⟪N ip, e₂⟫ * ⟪N i, e₁⟫) • x_star := by
          conv_lhs => rw [hde ip, hde i]
          rw [cross3_add_left, cross3_add_right, cross3_add_right,
            cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
            cross3_smul_left, cross3_smul_right, hc12,
            cross3_smul_left, cross3_smul_right,
            show cross3 e₂ e₁ = -x_star by rw [(cross3_cramer_and_wallJump e₁ e₂ 0 0).2.2.1, hc12],
            cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero]
          module
        have hnorm_cr : ‖cross3 (N ip) (N i)‖ ^ 2 = Real.sin (ψ i) ^ 2 := by
          rw [norm_cross3_sq, hNu ip, hNu i, hcos i]
          have hsc := Real.sin_sq_add_cos_sq (ψ i); linarith
        rw [hcr, real_inner_smul_left, real_inner_self_eq_norm_sq, hxs]
        rw [hcr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxs] at hnorm_cr
        linarith
      have hsin_i_nn : 0 ≤ Real.sin (ψ i) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hψ_pos i).le (hψ_le i)
      nlinarith [hsin_nn i]
    have hdot_coord : ⟪N ip, e₁⟫ * ⟪N i, e₁⟫ + ⟪N ip, e₂⟫ * ⟪N i, e₂⟫ = Real.cos (ψ i) := by
      rw [← hcos i]
      conv_rhs => rw [hde ip, hde i]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he1, he2, he12, real_inner_comm e₁ e₂]
      ring
    have hcr_coord : ⟪N ip, e₁⟫ * ⟪N i, e₂⟫ - ⟪N ip, e₂⟫ * ⟪N i, e₁⟫ = Real.sin (ψ i) := by
      rw [← hsin_eq]
      conv_rhs => rw [hde ip, hde i]
      rw [cross3_add_left, cross3_add_right, cross3_add_right,
        cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
        cross3_smul_left, cross3_smul_right, hc12,
        cross3_smul_left, cross3_smul_right,
        show cross3 e₂ e₁ = -x_star by rw [(cross3_cramer_and_wallJump e₁ e₂ 0 0).2.2.1, hc12],
        cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
        zero_add, add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_left,
        real_inner_self_eq_norm_sq, hxs]
      ring
    have hn_sq : ⟪N ip, e₁⟫ ^ 2 + ⟪N ip, e₂⟫ ^ 2 = 1 := by
      have h := congrArg (fun u : Euc 3 ↦ ‖u‖ ^ 2) (hde ip)
      rw [hNu ip, one_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, he1, he2, one_pow, mul_one, mul_one,
        real_inner_smul_left, inner_smul_right, he12, mul_zero, mul_zero, mul_zero, add_zero] at h
      exact h.symm
    apply Complex.ext
    · simp only [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        mul_comm Complex.I]
      linear_combination ⟪N ip, e₁⟫ * hdot_coord - ⟪N ip, e₂⟫ * hcr_coord - ⟪N i, e₁⟫ * hn_sq
    · simp only [z, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        mul_comm Complex.I]
      linear_combination ⟪N ip, e₂⟫ * hdot_coord + ⟪N ip, e₁⟫ * hcr_coord - ⟪N i, e₂⟫ * hn_sq
  have hwalk : ∀ k : ℕ, (hk : k < m) →
      z ⟨k, hk⟩ =
        Complex.exp (Complex.I *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ k), ψ i : ℝ) : ℂ)) *
        z ⟨0, hm0⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ 0) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    | succ k ihk =>
      intro hk_lt
      let ik : Fin m := ⟨k + 1, hk_lt⟩
      have hprev_eq : cycPrevFin hm0 ik = ⟨k, by omega⟩ := by
        apply Fin.ext; dsimp [cycPrevFin, ik]
        rw [show k + 1 + m - 1 = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik]; omega
      have hik_not : ik ∉ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ik]; omega
      rw [show (⟨k + 1, hk_lt⟩ : Fin m) = ik from rfl, hstep ik, hprev_eq, ihk (by omega),
        ← mul_assoc, ← Complex.exp_add, hfilt, Finset.sum_insert hik_not, Complex.ofReal_add,
        mul_add]
  have hfinal := hwalk (m - 1) (by omega)
  have hprev0 : cycPrevFin hm0 ⟨0, hm0⟩ = ⟨m - 1, by omega⟩ := by
    apply Fin.ext; dsimp [cycPrevFin]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have hloop := hstep ⟨0, hm0⟩
  rw [hprev0, hfinal, ← mul_assoc, ← Complex.exp_add] at hloop
  have hall : (Finset.univ : Finset (Fin m)) =
      insert ⟨0, hm0⟩ (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ m - 1)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]; have := i.2; omega
  have h0not : (⟨0, hm0⟩ : Fin m) ∉
      Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ m - 1) := by simp
  have hsum_eq : ψ ⟨0, hm0⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 ≤ m - 1), ψ i = ∑ i : Fin m, ψ i := by
    conv_rhs => rw [hall, Finset.sum_insert h0not]
  have hexp1 : Complex.exp (Complex.I * ((∑ i : Fin m, ψ i : ℝ) : ℂ)) = 1 := by
    rw [← hsum_eq, Complex.ofReal_add, mul_add]
    exact mul_right_cancel₀ (hz_ne ⟨0, hm0⟩) (by simpa [one_mul] using hloop.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hreal : ∑ i : Fin m, ψ i = (k : ℝ) * (2 * Real.pi) := by
    have h1 : Complex.I * ((∑ i : Fin m, ψ i : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  have hsum_pos : 0 < ∑ i : Fin m, ψ i :=
    Finset.sum_pos (fun i _ ↦ hψ_pos i) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  have hk_pos : (0 : ℤ) < k := by
    by_contra hle; push Not at hle
    have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkr (by positivity)
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  nlinarith [Real.pi_pos]

/-! #### 4.4 Bol–Fiala State Evolution, Edge-Drop Strong Induction & Convex Isoperimetry -/

-- tier: T1
theorem bfBeta_mono {ψ₀ t₁ t₂ : ℝ} (hψ0 : 0 < ψ₀) (hψ : ψ₀ < Real.pi)
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < Real.pi / 2) :
    bfBeta ψ₀ t₁ ≤ bfBeta ψ₀ t₂ := by
  dsimp [bfBeta]
  refine Real.arcsin_le_arcsin ?_
  have htan_ψ : 0 < Real.tan (ψ₀ / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have htan_le : Real.tan t₁ ≤ Real.tan t₂ := by
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact le_rfl
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], lt_of_lt_of_le hlt ht₂.le⟩
        ⟨by linarith [Real.pi_pos], ht₂⟩ hlt).le
  exact mul_le_mul_of_nonneg_right htan_le htan_ψ.le

-- tier: T1
theorem bfArcPt_ne_zero_of_Ioo {n_prev n_cur : Euc 3} (hp : ‖n_prev‖ = 1) (hc : ‖n_cur‖ = 1)
    (hlt : |⟪n_prev, n_cur⟫| < 1) {t α : ℝ} (ht0 : 0 ≤ t) (ht : t < Real.pi / 2)
    (hs : Real.sin t ≤ Real.cos (Real.arccos ⟪n_prev, n_cur⟫ / 2))
    (hα0 : 0 < α) (hα2pi : α < 2 * Real.pi) :
    bfArcPt n_prev n_cur t α ≠ bfVertexVec n_prev n_cur t := by
  have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  intro heq
  have h1 := congrArg (fun z : Euc 3 ↦ (Real.cos t)⁻¹ • (z - Real.sin t • n_cur)) heq
  dsimp [bfArcPt] at h1
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at h1
  obtain ⟨hv_u, _, hvc, _, _⟩ := bfVertexVec_spec hp hc hlt ht0 ht hs
  set u := (Real.cos t)⁻¹ • (bfVertexVec n_prev n_cur t - Real.sin t • n_cur)
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hv_u, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hc, inner_smul_right, hvc]
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hc_pos.ne']; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  exact hα0.ne' (rotAround_eq_self_imp hu_norm hα0.le hα2pi h1)

/-- Active state of the Bol–Fiala inner parallel flow at time `t₀ ∈ [0, π / 2)` with `m ≥ 2` active
bounding small-circle caps `n : Fin m → Euc 3`, initial arc angles `θ₀ : Fin m → ℝ`, and a fixed
strict interior witness `x_star`. -/
structure ConvexCapState (m : ℕ) where
  hm : 2 ≤ m
  t₀ : ℝ
  ht₀_nn : 0 ≤ t₀
  ht₀_lt : t₀ < Real.pi / 2
  n : Fin m → Euc 3
  hn_unit : ∀ i, ‖n i‖ = 1
  hn_inj : Function.Injective n
  hpairs : ∀ i, |⟪n (cycPrevFin (by omega) i), n i⟫| < 1
  hsin0 : ∀ i, Real.sin t₀ < Real.cos (Real.arccos ⟪n (cycPrevFin (by omega) i), n i⟫ / 2)
  θ₀ : Fin m → ℝ
  hθ_pos : ∀ i, 0 < θ₀ i - bfBeta (Real.arccos ⟪n (cycPrevFin (by omega) i), n i⟫) t₀ -
    bfBeta (Real.arccos ⟪n i, n (cycNextFin (by omega) i)⟫) t₀
  hθ_lt_pi : ∀ i, θ₀ i - bfBeta (Real.arccos ⟪n (cycPrevFin (by omega) i), n i⟫) t₀ -
    bfBeta (Real.arccos ⟪n i, n (cycNextFin (by omega) i)⟫) t₀ < Real.pi
  harc_end : ∀ i, bfArcPt (n (cycPrevFin (by omega) i)) (n i) t₀
    (θ₀ i - bfBeta (Real.arccos ⟪n (cycPrevFin (by omega) i), n i⟫) t₀ -
      bfBeta (Real.arccos ⟪n i, n (cycNextFin (by omega) i)⟫) t₀) =
    bfVertexVec (n i) (n (cycNextFin (by omega) i)) t₀
  hvert_strict : ∀ i k, k ≠ cycPrevFin (by omega) i → k ≠ i →
    Real.sin t₀ < ⟪bfVertexVec (n (cycPrevFin (by omega) i)) (n i) t₀, n k⟫
  harc_strict : ∀ i k α, k ≠ i → 0 < α →
    α < θ₀ i - bfBeta (Real.arccos ⟪n (cycPrevFin (by omega) i), n i⟫) t₀ -
      bfBeta (Real.arccos ⟪n i, n (cycNextFin (by omega) i)⟫) t₀ →
    Real.sin t₀ < ⟪bfArcPt (n (cycPrevFin (by omega) i)) (n i) t₀ α, n k⟫
  x_star : Euc 3
  hx_unit : ‖x_star‖ = 1
  hx_strict : ∀ i, Real.sin t₀ < ⟪x_star, n i⟫

-- tier: T1
theorem ConvexCapState.hm0 {m : ℕ} (S : ConvexCapState m) : 0 < m := by
  have := S.hm; omega

def ConvexCapState.ψ₀ {m : ℕ} (S : ConvexCapState m) (i : Fin m) : ℝ :=
  Real.arccos ⟪S.n (cycPrevFin S.hm0 i), S.n i⟫

def ConvexCapState.θ {m : ℕ} (S : ConvexCapState m) (i : Fin m) (t : ℝ) : ℝ :=
  S.θ₀ i - bfBeta (S.ψ₀ i) t - bfBeta (S.ψ₀ (cycNextFin S.hm0 i)) t

def ConvexCapState.vtx {m : ℕ} (S : ConvexCapState m) (i : Fin m) (t : ℝ) : Euc 3 :=
  bfVertexVec (S.n (cycPrevFin S.hm0 i)) (S.n i) t

def ConvexCapState.arc {m : ℕ} (S : ConvexCapState m) (i : Fin m) (t α : ℝ) : Euc 3 :=
  bfArcPt (S.n (cycPrevFin S.hm0 i)) (S.n i) t α

-- tier: T1
theorem ConvexCapState.ψ₀_next_eq {m : ℕ} (S : ConvexCapState m) (i : Fin m) :
    S.ψ₀ (cycNextFin S.hm0 i) = Real.arccos ⟪S.n i, S.n (cycNextFin S.hm0 i)⟫ := by
  dsimp [ConvexCapState.ψ₀]
  rw [(cycNextFin_cycPrevFin S.hm0 i).2]

-- tier: T1
theorem ConvexCapState.vtx_next_eq {m : ℕ} (S : ConvexCapState m) (i : Fin m) (t : ℝ) :
    S.vtx (cycNextFin S.hm0 i) t = bfVertexVec (S.n i) (S.n (cycNextFin S.hm0 i)) t := by
  dsimp [ConvexCapState.vtx]
  rw [(cycNextFin_cycPrevFin S.hm0 i).2]

-- tier: T1
theorem ConvexCapState.ψ₀_Ioo {m : ℕ} (S : ConvexCapState m) (i : Fin m) :
    0 < S.ψ₀ i ∧ S.ψ₀ i < Real.pi :=
  let h := arccos_half_identities (S.hpairs i); ⟨h.1, h.2.1⟩

-- tier: T1
/-- Unique inradius `r_in ∈ (S.t₀, π / 2)` and unique incenter `x_max ∈ S^2` of `K_{-t₀}`. -/
theorem ConvexCapState.exists_inradius {m : ℕ} (S : ConvexCapState m) :
    ∃ (r_in : ℝ) (x_max : Euc 3),
      S.t₀ < r_in ∧ r_in < Real.pi / 2 ∧ ‖x_max‖ = 1 ∧
      (∀ i, Real.sin r_in ≤ ⟪x_max, S.n i⟫) ∧
      (∀ x : Euc 3, ‖x‖ = 1 → (∀ i, Real.sin r_in ≤ ⟪x, S.n i⟫) → x = x_max) ∧
      (∀ i, Real.sin r_in ≤ Real.cos (S.ψ₀ i / 2)) := by
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, S.hm0⟩, Finset.mem_univ _⟩
  let g : RoundSphere 2 (0 : Euc 3) 1 → ℝ :=
    fun x ↦ Finset.univ.inf' hne_fin (fun i ↦ ⟪x.coeEuc, S.n i⟫)
  have hg_cont : Continuous g := by
    refine Continuous.finset_inf'_apply hne_fin fun i _ ↦ ?_
    exact (continuous_subtype_val.comp RoundSphere.continuous_toSphere).inner continuous_const
  have hcomp : IsCompact (Set.univ : Set (RoundSphere 2 (0 : Euc 3) 1)) := by
    have hsp : IsCompact (Metric.sphere (0 : Euc 3) 1) := isCompact_sphere 0 1
    have h1 : CompactSpace (Metric.sphere (0 : Euc 3) 1) := isCompact_iff_compactSpace.mp hsp
    have h2 : CompactSpace (RoundSphere 2 (0 : Euc 3) 1) :=
      (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.compactSpace
    exact isCompact_univ
  have hx0_mem : S.x_star ∈ Metric.sphere (0 : Euc 3) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact S.hx_unit
  let x0_sph : RoundSphere 2 (0 : Euc 3) 1 :=
    (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm ⟨S.x_star, hx0_mem⟩
  obtain ⟨xm_sph, _, hmax⟩ := hcomp.exists_isMaxOn ⟨x0_sph, Set.mem_univ _⟩ hg_cont.continuousOn
  set x_max : Euc 3 := xm_sph.coeEuc
  have hxm_u : ‖x_max‖ = 1 := norm_coeEuc_unitSphere xm_sph
  set M := g xm_sph
  have hM_le_all : ∀ i, M ≤ ⟪x_max, S.n i⟫ := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hx0_coe : x0_sph.coeEuc = S.x_star := by
    change ((RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1) x0_sph : Euc 3) = S.x_star
    simp [x0_sph]
  have hsin_lt_M : Real.sin S.t₀ < M := by
    have hlt0 : Real.sin S.t₀ < g x0_sph := by
      rw [Finset.lt_inf'_iff]; intro i _; rw [hx0_coe]; exact S.hx_strict i
    exact lt_of_lt_of_le hlt0 (hmax (Set.mem_univ x0_sph))
  have hM_lt1 : M < 1 := by
    have hle1 : M ≤ 1 := by
      calc M ≤ ⟪x_max, S.n ⟨0, S.hm0⟩⟫ := hM_le_all ⟨0, S.hm0⟩
        _ ≤ |⟪x_max, S.n ⟨0, S.hm0⟩⟫| := le_abs_self _
        _ ≤ ‖x_max‖ * ‖S.n ⟨0, S.hm0⟩‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hxm_u, S.hn_unit, mul_one]
    refine lt_of_le_of_ne hle1 fun h1 ↦ ?_
    have heq_all : ∀ i, S.n i = x_max := fun i ↦ by
      have hi1 : ⟪x_max, S.n i⟫ = 1 := by
        have hle_i : ⟪x_max, S.n i⟫ ≤ 1 := by
          calc ⟪x_max, S.n i⟫ ≤ |⟪x_max, S.n i⟫| := le_abs_self _
            _ ≤ ‖x_max‖ * ‖S.n i‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hxm_u, S.hn_unit i, mul_one]
        linarith [hM_le_all i]
      have hsq : ‖S.n i - x_max‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, S.hn_unit i, hxm_u, real_inner_comm x_max (S.n i), hi1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have h01 : (⟨0, S.hm0⟩ : Fin m) = ⟨1, by have := S.hm; omega⟩ :=
      S.hn_inj ((heq_all ⟨0, S.hm0⟩).trans (heq_all ⟨1, by have := S.hm; omega⟩).symm)
    have := congrArg Fin.val h01; norm_num at this
  have hsin_nn : 0 ≤ Real.sin S.t₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi S.ht₀_nn (by linarith [S.ht₀_lt, Real.pi_pos])
  set r_in := Real.arcsin M
  have hr_sin : Real.sin r_in = M := Real.sin_arcsin (by linarith) hM_lt1.le
  have hr_gt : S.t₀ < r_in := by
    have h1 : Real.arcsin (Real.sin S.t₀) < Real.arcsin M :=
      Real.strictMonoOn_arcsin ⟨by linarith, Real.sin_le_one _⟩
        ⟨by linarith, hM_lt1.le⟩ hsin_lt_M
    rwa [Real.arcsin_sin (by linarith [S.ht₀_nn, Real.pi_pos]) S.ht₀_lt.le] at h1
  have hr_lt : r_in < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hM_lt1
  have huniq : ∀ x : Euc 3, ‖x‖ = 1 → (∀ i, Real.sin r_in ≤ ⟪x, S.n i⟫) → x = x_max := by
    intro x hxu hxin
    by_contra hne
    have hx_lt1 : ⟪x, x_max⟫ < 1 := by
      have hle : ⟪x, x_max⟫ ≤ 1 := by
        calc ⟪x, x_max⟫ ≤ |⟪x, x_max⟫| := le_abs_self _
          _ ≤ ‖x‖ * ‖x_max‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hxu, hxm_u, mul_one]
      refine lt_of_le_of_ne hle fun h1 ↦ hne ?_
      have hsq : ‖x - x_max‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hxu, hxm_u, h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hsum_pos : 0 < ‖x + x_max‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hdot := congrArg (⟪·, S.n ⟨0, S.hm0⟩⟫) h0
      rw [inner_add_left, inner_zero_left] at hdot
      linarith [hxin ⟨0, S.hm0⟩, hM_le_all ⟨0, S.hm0⟩]
    have hsum_lt2 : ‖x + x_max‖ < 2 := by
      have hsq : ‖x + x_max‖ ^ 2 < 2 ^ 2 := by
        rw [norm_add_sq_real, hxu, hxm_u]; linarith
      nlinarith [norm_nonneg (x + x_max)]
    let y : Euc 3 := ‖x + x_max‖⁻¹ • (x + x_max)
    have hyu : ‖y‖ = 1 := by
      dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos),
        inv_mul_cancel₀ hsum_pos.ne']
    let y_sph : RoundSphere 2 (0 : Euc 3) 1 :=
      (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm ⟨y, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hyu⟩
    have hy_coe : y_sph.coeEuc = y := by
      change ((RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1) y_sph : Euc 3) = y
      simp [y_sph]
    have hM_lt_y : M < g y_sph := by
      rw [Finset.lt_inf'_iff]; intro i _
      rw [hy_coe]; dsimp [y]
      rw [real_inner_smul_left, inner_add_left, inv_mul_eq_div, lt_div_iff₀ hsum_pos]
      have h2M : 2 * M ≤ ⟪x, S.n i⟫ + ⟪x_max, S.n i⟫ := by linarith [hxin i, hM_le_all i, hr_sin]
      have hM_pos : 0 < M := by linarith
      nlinarith
    have hM_max : g y_sph ≤ M := hmax (Set.mem_univ y_sph)
    linarith
  have hcos_ge : ∀ i, Real.sin r_in ≤ Real.cos (S.ψ₀ i / 2) := by
    intro i
    obtain ⟨_, _, _, hch, _, _, h2c, _, _⟩ := arccos_half_identities (S.hpairs i)
    have hnorm_sum : ‖S.n (cycPrevFin S.hm0 i) + S.n i‖ = 2 * Real.cos (S.ψ₀ i / 2) := by
      have hsq : ‖S.n (cycPrevFin S.hm0 i) + S.n i‖ ^ 2 = (2 * Real.cos (S.ψ₀ i / 2)) ^ 2 := by
        rw [norm_add_sq_real, S.hn_unit, S.hn_unit]
        dsimp [ConvexCapState.ψ₀]; linarith [h2c]
      exact (sq_eq_sq₀ (norm_nonneg _) (by dsimp [ConvexCapState.ψ₀]; positivity)).mp hsq
    have hcs : ⟪x_max, S.n (cycPrevFin S.hm0 i) + S.n i⟫ ≤
        ‖x_max‖ * ‖S.n (cycPrevFin S.hm0 i) + S.n i‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [inner_add_right, hxm_u, one_mul, hnorm_sum] at hcs
    linarith [hM_le_all (cycPrevFin S.hm0 i), hM_le_all i, hr_sin]
  exact ⟨r_in, x_max, hr_gt, hr_lt, hxm_u, fun i ↦ hr_sin.symm ▸ hM_le_all i, huniq, hcos_ge⟩

-- tier: T1
/-- Base case `m = 2` of the Bol–Fiala induction: the spherical lune shrinks to a point at
`t₁ = π / 2 - ψ₀ / 2` with `L(t₁) = A(t₁) = F(t₁) = 0`, hence `0 ≤ F(t₀)`. -/
theorem ConvexCapState.deficit_nonneg_of_eq_two {m : ℕ} (S : ConvexCapState m) (hm2 : m = 2) :
    0 ≤ bfDeficit S.hm0 S.ψ₀ S.θ₀ S.t₀ := by
  let i0 : Fin m := ⟨0, S.hm0⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hp0 : cycPrevFin S.hm0 i0 = i1 := Fin.ext (by
    dsimp [cycPrevFin, i0, i1]; rw [hm2])
  have hn0 : cycNextFin S.hm0 i0 = i1 := Fin.ext (by
    dsimp [cycNextFin, i0, i1]; rw [hm2])
  have hp1 : cycPrevFin S.hm0 i1 = i0 := Fin.ext (by
    dsimp [cycPrevFin, i0, i1]; rw [hm2])
  have hn1 : cycNextFin S.hm0 i1 = i0 := Fin.ext (by
    dsimp [cycNextFin, i0, i1]; rw [hm2])
  set ψ := S.ψ₀ i0
  have hψ_def : ψ = Real.arccos ⟪S.n i1, S.n i0⟫ := by dsimp [ψ, ConvexCapState.ψ₀]; rw [hp0]
  have hψ_eq : S.ψ₀ i1 = ψ := by
    dsimp [ψ, ConvexCapState.ψ₀]; rw [hp0, hp1, real_inner_comm]
  have hlt0 : |⟪S.n i1, S.n i0⟫| < 1 := by simpa [hp0] using S.hpairs i0
  have hlt1 : |⟪S.n i0, S.n i1⟫| < 1 := by simpa [hp1] using S.hpairs i1
  obtain ⟨hψ_pos', hψ_lt', hsh', hch', hs_pos', _, _, _, _⟩ := arccos_half_identities hlt0
  have hψ_pos : 0 < ψ := hψ_def.symm ▸ hψ_pos'
  have hψ_lt : ψ < Real.pi := hψ_def.symm ▸ hψ_lt'
  have hsh : 0 < Real.sin (ψ / 2) := hψ_def.symm ▸ hsh'
  have hch : 0 < Real.cos (ψ / 2) := hψ_def.symm ▸ hch'
  have hsin0_lt : Real.sin S.t₀ < Real.cos (ψ / 2) := by
    simpa [ψ, ConvexCapState.ψ₀] using S.hsin0 i0
  have hθ0_eq : ∀ i : Fin m, S.θ₀ i = Real.pi := by
    intro i
    have hcase : ∀ (a b : Fin m), cycPrevFin S.hm0 a = b → cycNextFin S.hm0 a = b →
        |⟪S.n b, S.n a⟫| < 1 → S.ψ₀ a = ψ → S.θ₀ a = Real.pi := by
      intro a b hpa hna hltab hψa
      have hltba : |⟪S.n a, S.n b⟫| < 1 := by rwa [real_inner_comm]
      have hψab : Real.arccos ⟪S.n b, S.n a⟫ = ψ := by
        simpa [ConvexCapState.ψ₀, hpa] using hψa
      have hψba : Real.arccos ⟪S.n a, S.n b⟫ = ψ := by rw [real_inner_comm, hψab]
      have hs_ab : Real.sin S.t₀ ≤ Real.cos (Real.arccos ⟪S.n b, S.n a⟫ / 2) := by
        rw [hψab]; exact hsin0_lt.le
      have hs_ba : Real.sin S.t₀ ≤ Real.cos (Real.arccos ⟪S.n a, S.n b⟫ / 2) := by
        rw [hψba]; exact hsin0_lt.le
      set w₁ := (Real.sin ψ)⁻¹ • cross3 (S.n b) (S.n a)
      set w₂ := (Real.sin ψ)⁻¹ • cross3 (S.n a) (S.n b)
      have hw₁_u : ‖w₁‖ = 1 := by
        have := (bfPair_frame_spec (S.hn_unit b) (S.hn_unit a) hltab).2.2.1
        simpa [w₁, hψab] using this
      have hw₁_o : ⟪S.n a, w₁⟫ = 0 := by
        rw [real_inner_comm]
        have := (bfPair_frame_spec (S.hn_unit b) (S.hn_unit a) hltab).2.2.2.2.2.2.2.2.2.2.2.1
        simpa [w₁, hψab] using this
      have hw₂_eq : w₂ = rotAround (S.n a) w₁ Real.pi := by
        dsimp [w₁, w₂, rotAround]
        rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul,
          (cross3_cramer_and_wallJump (S.n b) (S.n a) 0 0).2.2.1, smul_neg]
      have hc0 : 0 < Real.cos S.t₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, S.ht₀_nn], S.ht₀_lt⟩
      have hend := congrArg (fun z : Euc 3 ↦ (Real.cos S.t₀)⁻¹ • (z - Real.sin S.t₀ • S.n a))
        (S.harc_end a)
      dsimp [bfArcPt] at hend
      rw [hpa, hna, hψab, hψba, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0.ne',
        one_smul] at hend
      have hr1 := (bfVertexVec_radial (S.hn_unit b) (S.hn_unit a) hltab S.ht₀_nn S.ht₀_lt hs_ab).1
      have hr2 := (bfVertexVec_radial (S.hn_unit a) (S.hn_unit b) hltba S.ht₀_nn S.ht₀_lt hs_ba).2
      rw [hψab] at hr1; rw [hψba] at hr2
      rw [hr1, hr2, rotAround_add (S.hn_unit a) hw₁_o] at hend
      change rotAround (S.n a) w₁ _ = rotAround (S.n a) w₂ _ at hend
      rw [hw₂_eq, rotAround_add (S.hn_unit a) hw₁_o] at hend
      have hβ_bounds := bfPsi_and_bfBeta_bounds S.ht₀_nn S.ht₀_lt hψ_pos hψ_lt hsin0_lt
      have hβ_nn : 0 ≤ bfBeta ψ S.t₀ := Real.arcsin_nonneg.mpr hβ_bounds.2.2.2.1
      have hβ_lt : bfBeta ψ S.t₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hβ_bounds.2.2.2.2.1
      have hθa_pos : 0 < S.θ₀ a - 2 * bfBeta ψ S.t₀ := by
        have := S.hθ_pos a; rw [hpa, hna, hψab, hψba] at this; linarith
      have hθa_lt : S.θ₀ a - 2 * bfBeta ψ S.t₀ < Real.pi := by
        have := S.hθ_lt_pi a; rw [hpa, hna, hψab, hψba] at this; linarith
      by_cases hle : S.θ₀ a ≤ Real.pi
      · have hrot := congrArg (fun z ↦ rotAround (S.n a) z (-(S.θ₀ a - bfBeta ψ S.t₀))) hend
        rw [rotAround_add (S.hn_unit a) hw₁_o, rotAround_add (S.hn_unit a) hw₁_o,
          show bfBeta ψ S.t₀ + (S.θ₀ a - bfBeta ψ S.t₀ - bfBeta ψ S.t₀) +
            -(S.θ₀ a - bfBeta ψ S.t₀) = 0 by ring,
          show Real.pi + -bfBeta ψ S.t₀ + -(S.θ₀ a - bfBeta ψ S.t₀) = Real.pi - S.θ₀ a by ring,
          rotAround_zero] at hrot
        have h0 := rotAround_eq_self_imp hw₁_u (by linarith) (by linarith) hrot.symm
        linarith
      · push Not at hle
        have hrot := congrArg (fun z ↦ rotAround (S.n a) z (-(Real.pi - bfBeta ψ S.t₀))) hend
        rw [rotAround_add (S.hn_unit a) hw₁_o, rotAround_add (S.hn_unit a) hw₁_o,
          show bfBeta ψ S.t₀ + (S.θ₀ a - bfBeta ψ S.t₀ - bfBeta ψ S.t₀) +
            -(Real.pi - bfBeta ψ S.t₀) = S.θ₀ a - Real.pi by ring,
          show Real.pi + -bfBeta ψ S.t₀ + -(Real.pi - bfBeta ψ S.t₀) = 0 by ring,
          rotAround_zero] at hrot
        have h0 := rotAround_eq_self_imp hw₁_u (by linarith) (by linarith) hrot
        linarith
    have hi : i = i0 ∨ i = i1 := by
      have := i.2; rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < 2 by omega) with h | h
      · exact Or.inl (Fin.ext (by dsimp [i0]; omega))
      · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
    rcases hi with rfl | rfl
    · exact hcase i0 i1 hp0 hn0 hlt0 rfl
    · exact hcase i1 i0 hp1 hn1 hlt1 hψ_eq
  set t₁ := Real.pi / 2 - ψ / 2
  have ht₁_lt : t₁ < Real.pi / 2 := by dsimp [t₁]; linarith
  have hsin_t₁ : Real.sin t₁ = Real.cos (ψ / 2) := Real.sin_pi_div_two_sub (ψ / 2)
  have hcos_t₁ : Real.cos t₁ = Real.sin (ψ / 2) := Real.cos_pi_div_two_sub (ψ / 2)
  have ht₀_le_t₁ : S.t₀ ≤ t₁ := by
    by_contra hgt; push Not at hgt
    have hlt := Real.strictMonoOn_sin ⟨by dsimp [t₁]; linarith [Real.pi_pos, hψ_lt], ht₁_lt.le⟩
      ⟨by linarith [Real.pi_pos, S.ht₀_nn], S.ht₀_lt.le⟩ hgt
    linarith [hsin_t₁]
  have hsin_le : ∀ i, Real.sin t₁ ≤ Real.cos (S.ψ₀ i / 2) := fun i ↦ by
    have : S.ψ₀ i = ψ := by
      have := i.2; rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < 2 by omega) with h | h
      · rw [show i = i0 from Fin.ext (by dsimp [i0]; omega)]
      · rw [show i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
    rw [this, hsin_t₁]
  have hβ_t₁ : bfBeta ψ t₁ = Real.pi / 2 := by
    dsimp [bfBeta]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_t₁, hcos_t₁]
    rw [show Real.cos (ψ / 2) / Real.sin (ψ / 2) * (Real.sin (ψ / 2) / Real.cos (ψ / 2)) = 1 by
      field_simp [hsh.ne', hch.ne'], Real.arcsin_one]
  have hψ_t₁ : bfPsi ψ t₁ = Real.pi := by
    dsimp [bfPsi]; rw [hcos_t₁, div_self hsh.ne', Real.arcsin_one]; ring
  have hL_nn : ∀ t ∈ Set.Icc S.t₀ t₁, 0 ≤ bfLen S.hm0 S.ψ₀ S.θ₀ t := by
    intro t ht
    have hct : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 ht₁_lt⟩
    dsimp [bfLen]
    refine mul_nonneg hct.le (Finset.sum_nonneg fun i _ ↦ ?_)
    have hψi : S.ψ₀ i = ψ := by
      have := i.2; rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < 2 by omega) with h | h
      · rw [show i = i0 from Fin.ext (by dsimp [i0]; omega)]
      · rw [show i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
    have hψn : S.ψ₀ (cycNextFin S.hm0 i) = ψ := by
      have := (cycNextFin S.hm0 i).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show (cycNextFin S.hm0 i).1 < 2 by omega) with h | h
      · rw [show cycNextFin S.hm0 i = i0 from Fin.ext (by dsimp [i0]; omega)]
      · rw [show cycNextFin S.hm0 i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
    rw [hθ0_eq i, hψi, hψn]
    have hble : bfBeta ψ t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    linarith
  have hL_t₁ : bfLen S.hm0 S.ψ₀ S.θ₀ t₁ = 0 := by
    dsimp [bfLen]
    have hsum0 : ∑ i : Fin m, (S.θ₀ i - bfBeta (S.ψ₀ i) t₁ -
        bfBeta (S.ψ₀ (cycNextFin S.hm0 i)) t₁) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hψi : S.ψ₀ i = ψ := by
          have := i.2; rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < 2 by omega) with h | h
          · rw [show i = i0 from Fin.ext (by dsimp [i0]; omega)]
          · rw [show i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
        have hψn : S.ψ₀ (cycNextFin S.hm0 i) = ψ := by
          have := (cycNextFin S.hm0 i).2
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show (cycNextFin S.hm0 i).1 < 2 by omega) with h | h
          · rw [show cycNextFin S.hm0 i = i0 from Fin.ext (by dsimp [i0]; omega)]
          · rw [show cycNextFin S.hm0 i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
        rw [hθ0_eq i, hψi, hψn, hβ_t₁]; ring
    rw [hsum0, mul_zero]
  have hA_t₁ : bfArea S.hm0 S.ψ₀ S.θ₀ t₁ = 0 := by
    dsimp [bfArea]; rw [hL_t₁, zero_mul, sub_zero]
    have hsum_psi : ∑ i : Fin m, bfPsi (S.ψ₀ i) t₁ = 2 * Real.pi := by
      have hcard : (Finset.univ : Finset (Fin m)).card = 2 := by
        rw [Finset.card_univ, Fintype.card_fin, hm2]
      calc ∑ i : Fin m, bfPsi (S.ψ₀ i) t₁
          = ∑ _i : Fin m, Real.pi := Finset.sum_congr rfl fun i _ ↦ by
              have hψi : S.ψ₀ i = ψ := by
                have := i.2; rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < 2 by omega) with h | h
                · rw [show i = i0 from Fin.ext (by dsimp [i0]; omega)]
                · rw [show i = i1 from Fin.ext (by dsimp [i1]; omega)]; exact hψ_eq
              rw [hψi, hψ_t₁]
        _ = (Finset.univ : Finset (Fin m)).card • Real.pi := Finset.sum_const _
        _ = 2 * Real.pi := by rw [hcard, nsmul_eq_mul]; norm_num
    linarith
  have hF_t₁ : bfDeficit S.hm0 S.ψ₀ S.θ₀ t₁ = 0 := by dsimp [bfDeficit]; rw [hL_t₁, hA_t₁]; ring
  have hstep := bol_fiala_step_antitone S.hm S.ht₀_nn ht₀_le_t₁ ht₁_lt S.ψ₀ S.θ₀
    (fun i ↦ (S.ψ₀_Ioo i).1) (fun i ↦ (S.ψ₀_Ioo i).2) hsin_le hL_nn
  linarith

-- tier: T1
/-- **Clopen Connectedness on `[S.t₀, t₁)` (`m ≥ 3`)**: while all arc lengths `S.θ i t` stay
strictly positive on `[S.t₀, t₁)`, every vertex and arc interior stays strictly inside all
non-incident half-spaces, and by continuity all vertices and arcs lie in `K_{-t₁}` at `t₁`. -/
theorem ConvexCapState.clopen_strict_on_Ico {m : ℕ} (S : ConvexCapState m) (hm3 : 3 ≤ m)
    {r_in t₁ : ℝ} {x_max : Euc 3}
    (ht₀_lt_t₁ : S.t₀ < t₁) (ht₁_le_r : t₁ ≤ r_in) (hr_lt : r_in < Real.pi / 2)
    (hxm_u : ‖x_max‖ = 1) (hxm_in : ∀ i, Real.sin r_in ≤ ⟪x_max, S.n i⟫)
    (hcos_ge : ∀ i, Real.sin r_in ≤ Real.cos (S.ψ₀ i / 2))
    (hθ_pos_Ico : ∀ t ∈ Set.Ico S.t₀ t₁, ∀ i, 0 < S.θ i t)
    (hθ_nn_Icc : ∀ t ∈ Set.Icc S.t₀ t₁, ∀ i, 0 ≤ S.θ i t) :
    (∀ t ∈ Set.Ico S.t₀ t₁, ∀ i k, k ≠ cycPrevFin S.hm0 i → k ≠ i →
      Real.sin t < ⟪S.vtx i t, S.n k⟫) ∧
    (∀ t ∈ Set.Ico S.t₀ t₁, ∀ i k α, k ≠ i → 0 < α → α < S.θ i t →
      Real.sin t < ⟪S.arc i t α, S.n k⟫) ∧
    (∀ i k, Real.sin t₁ ≤ ⟪S.vtx i t₁, S.n k⟫) ∧
    (∀ i k α, 0 ≤ α → α ≤ S.θ i t₁ → Real.sin t₁ ≤ ⟪S.arc i t₁ α, S.n k⟫) := by
  have hm0 : 0 < m := S.hm0
  have ht₁_lt : t₁ < Real.pi / 2 := lt_of_le_of_lt ht₁_le_r hr_lt
  have hcos_pos : ∀ t ∈ Set.Icc S.t₀ t₁, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 ht₁_lt⟩
  have hsin_lt_Ico : ∀ t ∈ Set.Ico S.t₀ t₁, ∀ i, Real.sin t < Real.cos (S.ψ₀ i / 2) := fun t ht i ↦
    lt_of_lt_of_le (Real.strictMonoOn_sin ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos],
        (lt_of_lt_of_le ht.2 ht₁_lt.le).le⟩
      ⟨by linarith [S.ht₀_nn, ht₀_lt_t₁, ht₁_le_r, Real.pi_pos], hr_lt.le⟩
      (lt_of_lt_of_le ht.2 ht₁_le_r)) (hcos_ge i)
  have hsin_le_Icc : ∀ t ∈ Set.Icc S.t₀ t₁, ∀ i, Real.sin t ≤ Real.cos (S.ψ₀ i / 2) := fun t ht i ↦
    (Real.monotoneOn_sin ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos], (ht.2.trans ht₁_lt.le)⟩
      ⟨by linarith [S.ht₀_nn, ht₀_lt_t₁, ht₁_le_r, Real.pi_pos], hr_lt.le⟩
      (ht.2.trans ht₁_le_r)).trans (hcos_ge i)
  have hθ_lt_pi_Icc : ∀ t ∈ Set.Icc S.t₀ t₁, ∀ i, S.θ i t < Real.pi := fun t ht i ↦ by
    have h1 := bfBeta_mono (S.ψ₀_Ioo i).1 (S.ψ₀_Ioo i).2 S.ht₀_nn ht.1 (lt_of_le_of_lt ht.2 ht₁_lt)
    have h2 := bfBeta_mono (S.ψ₀_Ioo (cycNextFin hm0 i)).1 (S.ψ₀_Ioo (cycNextFin hm0 i)).2
      S.ht₀_nn ht.1 (lt_of_le_of_lt ht.2 ht₁_lt)
    have h0 := S.hθ_lt_pi i
    dsimp [ConvexCapState.θ] at *
    rw [S.ψ₀_next_eq] at *; dsimp [ConvexCapState.ψ₀] at *; linarith
  have hend_Icc : ∀ t ∈ Set.Icc S.t₀ t₁, ∀ i, S.arc i t (S.θ i t) = S.vtx (cycNextFin hm0 i) t := by
    intro t ht i
    rw [S.vtx_next_eq]
    dsimp [ConvexCapState.arc, ConvexCapState.θ]
    rw [S.ψ₀_next_eq]
    exact bfArcPt_endpoint_propagate (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
      (S.hpairs i) (by simpa [(cycNextFin_cycPrevFin hm0 i).2] using S.hpairs (cycNextFin hm0 i))
      S.ht₀_nn S.ht₀_lt (S.ht₀_nn.trans ht.1) (lt_of_le_of_lt ht.2 ht₁_lt)
      (S.hsin0 i).le
        (by simpa [(cycNextFin_cycPrevFin hm0 i).2] using (S.hsin0 (cycNextFin hm0 i)).le)
      (hsin_le_Icc t ht i) (by simpa [S.ψ₀_next_eq] using hsin_le_Icc t ht (cycNextFin hm0 i))
      (S.harc_end i)
  have hcont_vtx : ∀ i, Continuous (fun t ↦ S.vtx i t) := fun i ↦ by
    dsimp [ConvexCapState.vtx, bfVertexVec]
    exact ((Real.continuous_sin.div_const _).smul continuous_const).add
      ((((Real.continuous_cos.pow 2).sub continuous_const).sqrt.div_const _).smul continuous_const)
  have hcont_tan : ContinuousOn Real.tan (Set.Icc S.t₀ t₁) :=
    fun t ht ↦ (Real.continuousAt_tan.mpr (hcos_pos t ht).ne').continuousWithinAt
  have hcont_θ : ∀ i, ContinuousOn (S.θ i) (Set.Icc S.t₀ t₁) := fun i ↦
    (continuousOn_const.sub (Real.continuous_arcsin.comp_continuousOn
      (hcont_tan.mul continuousOn_const))).sub
      (Real.continuous_arcsin.comp_continuousOn (hcont_tan.mul continuousOn_const))
  have hcont_arc : ∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ S.arc i p.1 (p.2 * S.θ i p.1))
      (Set.Icc S.t₀ t₁ ×ˢ Set.univ) := fun i ↦ by
    dsimp [ConvexCapState.arc, bfArcPt, rotAround]
    have hcos_p : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos p.1) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
      Real.continuous_cos.comp_continuousOn continuousOn_fst
    have hsin_p : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.1) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
      Real.continuous_sin.comp_continuousOn continuousOn_fst
    have hinv_p : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.cos p.1)⁻¹) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
      hcos_p.inv₀ fun p hp ↦ (hcos_pos p.1 hp.1).ne'
    have hu_p : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.cos p.1)⁻¹ •
        (S.vtx i p.1 - Real.sin p.1 • S.n i)) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
      hinv_p.smul (((hcont_vtx i).comp_continuousOn continuousOn_fst).sub
        (hsin_p.smul continuousOn_const))
    have hcr_p : ContinuousOn (fun p : ℝ × ℝ ↦ cross3 (S.n i) ((Real.cos p.1)⁻¹ •
        (S.vtx i p.1 - Real.sin p.1 • S.n i))) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) := by
      have hc : Continuous (fun v : Euc 3 ↦ cross3 (S.n i) v) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
        fin_cases j <;> simp <;> fun_prop
      exact hc.comp_continuousOn hu_p
    have hang_p : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * S.θ i p.1) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
      continuousOn_snd.mul ((hcont_θ i).comp continuousOn_fst fun p hp ↦ hp.1)
    exact (hsin_p.smul continuousOn_const).add
      (hcos_p.smul (((Real.continuous_cos.comp_continuousOn hang_p).smul hu_p).add
        ((Real.continuous_sin.comp_continuousOn hang_p).smul hcr_p)))
  let E : Set ℝ := {t ∈ Set.Ico S.t₀ t₁ |
    (∀ i k, k ≠ cycPrevFin hm0 i → k ≠ i → Real.sin t < ⟪S.vtx i t, S.n k⟫) ∧
    (∀ i k α, k ≠ i → 0 < α → α < S.θ i t → Real.sin t < ⟪S.arc i t α, S.n k⟫)}
  have hge_of_Ico : ∀ {t_hi : ℝ} (ht_lo : S.t₀ < t_hi) (ht_le : t_hi ≤ t₁)
      (hsub : Set.Ico S.t₀ t_hi ⊆ E),
      (∀ i k, Real.sin t_hi ≤ ⟪S.vtx i t_hi, S.n k⟫) ∧
      (∀ i k α, 0 ≤ α → α ≤ S.θ i t_hi → Real.sin t_hi ≤ ⟪S.arc i t_hi α, S.n k⟫) := by
    intro t_hi ht_lo ht_le hsub
    have hge_Ico : ∀ t ∈ Set.Ico S.t₀ t_hi, ∀ i k,
        Real.sin t ≤ ⟪S.vtx i t, S.n k⟫ ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Real.sin t ≤ ⟪S.arc i t (s * S.θ i t), S.n k⟫) := by
      intro t ht i k
      have htE := hsub ht
      have htIcc : t ∈ Set.Icc S.t₀ t₁ := ⟨ht.1, (ht.2.trans_le ht_le).le⟩
      have htsin := hsin_le_Icc t htIcc
      have hv_ge : Real.sin t ≤ ⟪S.vtx i t, S.n k⟫ := by
        by_cases h1 : k = cycPrevFin hm0 i
        · rw [h1]; exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs i)
            (S.ht₀_nn.trans ht.1) (lt_of_le_of_lt htIcc.2 ht₁_lt) (htsin i)).2.1.ge
        · by_cases h2 : k = i
          · rw [h2]; exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs i)
              (S.ht₀_nn.trans ht.1) (lt_of_le_of_lt htIcc.2 ht₁_lt) (htsin i)).2.2.1.ge
          · exact (htE.2.1 i k h1 h2).le
      refine ⟨hv_ge, fun s hs ↦ ?_⟩
      by_cases hki : k = i
      · rw [hki]
        exact (bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs i)
          (S.ht₀_nn.trans ht.1) (lt_of_le_of_lt htIcc.2 ht₁_lt) (htsin i) _).2.2.1.ge
      · rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · dsimp [ConvexCapState.arc]; rw [zero_mul, (bfArcPt_basic (S.hn_unit _) (S.hn_unit _)
            (S.hpairs i) (S.ht₀_nn.trans ht.1) (lt_of_le_of_lt htIcc.2 ht₁_lt) (htsin i) 0).1]
          exact hv_ge
        · rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · rw [one_mul, hend_Icc t htIcc i]
            by_cases h1 : k = i
            · exact absurd h1 hki
            · by_cases h2 : k = cycNextFin hm0 i
              · rw [h2]
                exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _)
                  (S.hpairs (cycNextFin hm0 i)) (S.ht₀_nn.trans ht.1)
                  (lt_of_le_of_lt htIcc.2 ht₁_lt) (htsin (cycNextFin hm0 i))).2.2.1.ge
              · exact (htE.2.1 (cycNextFin hm0 i) k
                  (by rwa [(cycNextFin_cycPrevFin hm0 i).2]) h2).le
          · have hθp := hθ_pos_Ico t ⟨ht.1, ht.2.trans_le ht_le⟩ i
            exact (htE.2.2 i k (s * S.θ i t) hki (mul_pos hs0 hθp)
              (by nlinarith)).le
    have hv_lim : ∀ i k, Real.sin t_hi ≤ ⟪S.vtx i t_hi, S.n k⟫ := fun i k ↦ by
      have hc : Continuous (fun t ↦ ⟪S.vtx i t, S.n k⟫ - Real.sin t) :=
        ((hcont_vtx i).inner continuous_const).sub Real.continuous_sin
      have hge := ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht_lo) fun t ht ↦
          sub_nonneg.mpr (hge_Ico t ⟨ht.1.le, ht.2⟩ i k).1)
      linarith
    have ha_lim : ∀ i k α, 0 ≤ α → α ≤ S.θ i t_hi → Real.sin t_hi ≤ ⟪S.arc i t_hi α, S.n k⟫ := by
      intro i k α hα0 hα_le
      rcases eq_or_lt_of_le (hθ_nn_Icc t_hi ⟨ht_lo.le, ht_le⟩ i) with hθ0 | hθ_pos
      · have hα_eq : α = 0 := by linarith
        dsimp [ConvexCapState.arc]; rw [hα_eq, (bfArcPt_basic (S.hn_unit _) (S.hn_unit _)
          (S.hpairs i) (S.ht₀_nn.trans ht_lo.le) (lt_of_le_of_lt ht_le ht₁_lt)
          (hsin_le_Icc t_hi ⟨ht_lo.le, ht_le⟩ i) 0).1]
        exact hv_lim i k
      · set s := α / S.θ i t_hi
        have hs0 : 0 ≤ s := div_nonneg hα0 hθ_pos.le
        have hs1 : s ≤ 1 := (div_le_one hθ_pos).mpr hα_le
        have hcont_s : ContinuousOn (fun t ↦ ⟪S.arc i t (s * S.θ i t), S.n k⟫ - Real.sin t)
            (Set.Icc S.t₀ t₁) :=
          (((hcont_arc i).comp (continuousOn_id.prodMk continuousOn_const)
              (fun t ht ↦ ⟨ht, Set.mem_univ _⟩)).inner continuousOn_const).sub
            Real.continuous_sin.continuousOn
        have htend : Filter.Tendsto (fun t ↦ ⟪S.arc i t (s * S.θ i t), S.n k⟫ - Real.sin t)
            (nhdsWithin t_hi (Set.Ioo S.t₀ t_hi))
            (nhds (⟪S.arc i t_hi (s * S.θ i t_hi), S.n k⟫ - Real.sin t_hi)) :=
          (hcont_s t_hi ⟨ht_lo.le, ht_le⟩).mono_left
            (nhdsWithin_mono t_hi fun t ht ↦ ⟨ht.1.le, ht.2.le.trans ht_le⟩)
        have hne_f : (nhdsWithin t_hi (Set.Ioo S.t₀ t_hi)).NeBot :=
          (nhdsWithin_Ioo_eq_nhdsLT ht_lo).symm ▸ inferInstance
        have hge := ge_of_tendsto htend
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
            sub_nonneg.mpr ((hge_Ico t ⟨ht.1.le, ht.2⟩ i k).2 s ⟨hs0, hs1⟩))
        have hsθ : s * S.θ i t_hi = α := div_mul_cancel₀ α hθ_pos.ne'
        rw [hsθ] at hge; linarith
    exact ⟨hv_lim, ha_lim⟩
  have hE_all : Set.Ico S.t₀ t₁ ⊆ E := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨b₀, hb₀_Ico, hb₀_notE⟩ := hnot
    let B : Set ℝ := Set.Ico S.t₀ t₁ \ E
    have hB_ne : B.Nonempty := ⟨b₀, hb₀_Ico, hb₀_notE⟩
    have hB_bdd : BddBelow B := ⟨S.t₀, fun t ht ↦ ht.1.1⟩
    set t_s := sInf B
    have ht_s_ge : S.t₀ ≤ t_s := le_csInf hB_ne fun t ht ↦ ht.1.1
    have ht_s_lt : t_s < t₁ := (csInf_le hB_bdd ⟨hb₀_Ico, hb₀_notE⟩).trans_lt hb₀_Ico.2
    have ht_s_Ico : t_s ∈ Set.Ico S.t₀ t₁ := ⟨ht_s_ge, ht_s_lt⟩
    have ht_s_Icc : t_s ∈ Set.Icc S.t₀ t₁ := ⟨ht_s_ge, ht_s_lt.le⟩
    have ht_s_mem_E : t_s ∈ E := by
      rcases eq_or_lt_of_le ht_s_ge with h0 | ht_s_gt
      · rw [← h0]; refine ⟨⟨le_rfl, ht₀_lt_t₁⟩, S.hvert_strict, fun i k α hki hα0 hαlt ↦ ?_⟩
        exact S.harc_strict i k α hki hα0 (by
          dsimp [ConvexCapState.θ] at hαlt; rw [S.ψ₀_next_eq] at hαlt
          dsimp [ConvexCapState.ψ₀] at hαlt; exact hαlt)
      · have hsub : Set.Ico S.t₀ t_s ⊆ E := fun t ht ↦ by
          by_contra hnotE
          exact (not_le_of_gt ht.2) (csInf_le hB_bdd ⟨⟨ht.1, ht.2.trans ht_s_lt⟩, hnotE⟩)
        obtain ⟨hv_ge, ha_ge⟩ := hge_of_Ico ht_s_gt ht_s_lt.le hsub
        have ht_s_pos : 0 < t_s := lt_of_le_of_lt S.ht₀_nn ht_s_gt
        have ht_s_lt_pi : t_s < Real.pi / 2 := ht_s_lt.trans ht₁_lt
        refine ⟨ht_s_Ico, fun i k hk1 hk2 ↦ ?_, fun i k α hki hα0 hαlt ↦ ?_⟩
        · refine lt_of_le_of_ne (hv_ge i k) fun heq ↦ ?_
          set ip := cycPrevFin hm0 i
          have hka : S.n k ≠ S.n ip := fun h ↦ hk1 (S.hn_inj h)
          have hkb : S.n k ≠ S.n i := fun h ↦ hk2 (S.hn_inj h)
          have hθk_pos : 0 < S.θ k t_s := hθ_pos_Ico t_s ht_s_Ico k
          have hθk_lt : S.θ k t_s < Real.pi := hθ_lt_pi_Icc t_s ht_s_Icc k
          set y₁ := S.arc k t_s 0
          set y₂ := S.arc k t_s (S.θ k t_s)
          have hy₁_b := bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs k)
            ht_s_pos.le ht_s_lt_pi (hsin_le_Icc t_s ht_s_Icc k) 0
          have hy₂_b := bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs k)
            ht_s_pos.le ht_s_lt_pi (hsin_le_Icc t_s ht_s_Icc k) (S.θ k t_s)
          have hy_ne : y₁ ≠ y₂ := by
            intro heq_y
            have h2 := bfArcPt_ne_zero_of_Ioo (S.hn_unit _) (S.hn_unit _) (S.hpairs k)
              ht_s_pos.le ht_s_lt_pi (hsin_le_Icc t_s ht_s_Icc k) hθk_pos (by linarith)
            exact h2 (heq_y.symm.trans hy₁_b.1)
          have hend_ip : S.arc ip t_s (S.θ ip t_s) = S.vtx i t_s := by
            have := hend_Icc t_s ht_s_Icc ip
            rwa [(cycNextFin_cycPrevFin hm0 i).1] at this
          exact bf_vertex_touch_impossible (S.hn_unit _) (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
            hka hkb (S.hpairs ip) (S.hpairs i) ht_s_pos.le ht_s_lt_pi
            (hsin_le_Icc t_s ht_s_Icc ip) (hsin_lt_Ico t_s ht_s_Ico i)
            (hθ_pos_Ico t_s ht_s_Ico ip) (hθ_pos_Ico t_s ht_s_Ico i)
            hend_ip (fun α hα ↦ ha_ge ip k α hα.1 hα.2) (fun α hα ↦ ha_ge i k α hα.1 hα.2)
            heq.symm hy₁_b.2.1 hy₂_b.2.1 hy_ne hy₁_b.2.2.1 hy₂_b.2.2.1
            (ha_ge k ip 0 le_rfl hθk_pos.le) (ha_ge k i 0 le_rfl hθk_pos.le)
            (ha_ge k ip (S.θ k t_s) hθk_pos.le le_rfl) (ha_ge k i (S.θ k t_s) hθk_pos.le le_rfl)
            (fun h0 ↦ absurd h0 ht_s_pos.ne')
        · refine lt_of_le_of_ne (ha_ge i k α hα0.le hαlt.le) fun heq ↦ ?_
          have hxm_lt : ∀ j, Real.sin t_s < ⟪x_max, S.n j⟫ := fun j ↦
            lt_of_lt_of_le (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ht_s_lt_pi.le⟩
              ⟨by linarith [Real.pi_pos], hr_lt.le⟩ (ht_s_lt.trans_le ht₁_le_r)) (hxm_in j)
          exact bf_interior_touch_impossible (S.hn_unit _) (S.hn_unit _) (S.hn_unit _) hxm_u
            (fun h ↦ hki (S.hn_inj h)) (S.hpairs i) ht_s_pos.le ht_s_lt_pi
            (hsin_le_Icc t_s ht_s_Icc i) (hxm_lt i) (hxm_lt k) hα0 hαlt
            (fun γ hγ ↦ ha_ge i k γ hγ.1 hγ.2) heq.symm
    -- Local openness to the right of `t_s ∈ E`
    have hδ_vtx : ∀ i k : Fin m, k ≠ cycPrevFin hm0 i → k ≠ i →
        ∃ δ > 0, ∀ t ∈ Set.Ico t_s (min t₁ (t_s + δ)), Real.sin t < ⟪S.vtx i t, S.n k⟫ := by
      intro i k hk1 hk2
      have hc : Continuous (fun t ↦ ⟪S.vtx i t, S.n k⟫ - Real.sin t) :=
        ((hcont_vtx i).inner continuous_const).sub Real.continuous_sin
      have hpos : 0 < ⟪S.vtx i t_s, S.n k⟫ - Real.sin t_s :=
        sub_pos.mpr (ht_s_mem_E.2.1 i k hk1 hk2)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hc.continuousAt.eventually (Ioi_mem_nhds hpos))
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hdist : dist t t_s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [(lt_min_iff.mp ht.2).2]
      exact sub_pos.mp (hball hdist)
    have hδ_far : ∀ i k : Fin m, k ≠ cycPrevFin hm0 i → k ≠ i → k ≠ cycNextFin hm0 i →
        ∃ δ > 0, ∀ t ∈ Set.Ico t_s (min t₁ (t_s + δ)), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Real.sin t < ⟪S.arc i t (s * S.θ i t), S.n k⟫ := by
      intro i k hk1 hk2 hk3
      let g : ℝ × ℝ → ℝ := fun p ↦ ⟪S.arc i p.1 (p.2 * S.θ i p.1), S.n k⟫ - Real.sin p.1
      have hg_cont : ContinuousOn g (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
        ((hcont_arc i).inner continuousOn_const).sub
          (Real.continuous_sin.comp_continuousOn continuousOn_fst)
      have hg_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < g (t_s, s) := fun s hs ↦ by
        dsimp [g]; rw [sub_pos]
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · dsimp [ConvexCapState.arc]; rw [zero_mul, (bfArcPt_basic (S.hn_unit _) (S.hn_unit _)
            (S.hpairs i) (S.ht₀_nn.trans ht_s_ge) (ht_s_lt.trans ht₁_lt)
            (hsin_le_Icc t_s ht_s_Icc i) 0).1]
          exact ht_s_mem_E.2.1 i k hk1 hk2
        · rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · rw [one_mul, hend_Icc t_s ht_s_Icc i]
            exact ht_s_mem_E.2.1 (cycNextFin hm0 i) k
              (by rwa [(cycNextFin_cycPrevFin hm0 i).2]) hk3
          · have hθp := hθ_pos_Ico t_s ht_s_Ico i
            exact ht_s_mem_E.2.2 i k (s * S.θ i t_s) hk2 (mul_pos hs0 hθp) (by nlinarith)
      have hloc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∃ r > 0,
          ∀ t ∈ Set.Ico t_s (min t₁ (t_s + δ)), ∀ u ∈ Metric.ball s r, 0 < g (t, u) := by
        intro s hs
        have hmem_nhds :
            {p : ℝ × ℝ | 0 < g p} ∈ nhdsWithin (t_s, s) (Set.Icc S.t₀ t₁ ×ˢ Set.univ) :=
          (hg_cont (t_s, s) ⟨ht_s_Icc, Set.mem_univ s⟩).eventually (Ioi_mem_nhds (hg_pos s hs))
        rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hmem_nhds
        obtain ⟨U, hU, V, hV, hUV⟩ := hmem_nhds
        rw [Metric.mem_nhdsWithin_iff] at hU
        obtain ⟨δ, hδ, hU_sub⟩ := hU
        obtain ⟨r, hr, hV_sub⟩ := Metric.mem_nhds_iff.mp hV
        refine ⟨δ, hδ, r, hr, fun t ht u hu ↦ hUV ⟨hU_sub ⟨?_, ⟨ht_s_ge.trans ht.1,
          (lt_min_iff.mp ht.2).1.le⟩⟩, hV_sub hu⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [(lt_min_iff.mp ht.2).2]
      choose δ_f hδ_f r_f hr_f hgood using hloc
      let U : {s : ℝ // s ∈ Set.Icc (0 : ℝ) 1} → Set ℝ := fun s ↦ Metric.ball s.1 (r_f s.1 s.2)
      obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover U
        (fun s ↦ Metric.isOpen_ball)
        fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_f s hs)⟩
      have hF_ne : F.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        have h00 := hF_cov (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
        rw [h0] at h00; simp at h00
      set δ := F.inf' hF_ne fun s ↦ δ_f s.1 s.2
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hδ_f s.1 s.2
      refine ⟨δ, hδ_pos, fun t ht s hs ↦ ?_⟩
      have hs_cov := hF_cov hs
      simp only [Set.mem_iUnion, exists_prop] at hs_cov
      obtain ⟨u, huF, hsu⟩ := hs_cov
      have hδ_le : δ ≤ δ_f u.1 u.2 := Finset.inf'_le _ huF
      have ht_u : t ∈ Set.Ico t_s (min t₁ (t_s + δ_f u.1 u.2)) :=
        ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_min_left t₁ (by linarith))⟩
      exact sub_pos.mp (hgood u.1 u.2 t ht_u s hsu)
    have hprev_ne_next : ∀ i : Fin m, cycPrevFin hm0 i ≠ cycNextFin hm0 i := by
      intro i heq
      have hval := congrArg Fin.val heq
      dsimp [cycPrevFin, cycNextFin] at hval
      have hi := i.2
      have h1 : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show i.1 + 1 = m by omega, Nat.mod_self]
      have h2 : (i.1 + m - 1) % m = if i.1 = 0 then m - 1 else i.1 - 1 := by
        split_ifs with h0
        · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hval; split_ifs at hval <;> omega
    have hδ_vtx_all : ∀ p : Fin m × Fin m, ∃ δ > 0,
        p.2 ≠ cycPrevFin hm0 p.1 → p.2 ≠ p.1 →
        ∀ t ∈ Set.Ico t_s (min t₁ (t_s + δ)), Real.sin t < ⟪S.vtx p.1 t, S.n p.2⟫ := fun p ↦ by
      by_cases h : p.2 ≠ cycPrevFin hm0 p.1 ∧ p.2 ≠ p.1
      · obtain ⟨δ, hδ, hP⟩ := hδ_vtx p.1 p.2 h.1 h.2
        exact ⟨δ, hδ, fun _ _ ↦ hP⟩
      · exact ⟨1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    have hδ_far_all : ∀ p : Fin m × Fin m, ∃ δ > 0,
        p.2 ≠ cycPrevFin hm0 p.1 → p.2 ≠ p.1 → p.2 ≠ cycNextFin hm0 p.1 →
        ∀ t ∈ Set.Ico t_s (min t₁ (t_s + δ)), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Real.sin t < ⟪S.arc p.1 t (s * S.θ p.1 t), S.n p.2⟫ := fun p ↦ by
      by_cases h : p.2 ≠ cycPrevFin hm0 p.1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ cycNextFin hm0 p.1
      · obtain ⟨δ, hδ, hP⟩ := hδ_far p.1 p.2 h.1 h.2.1 h.2.2
        exact ⟨δ, hδ, fun _ _ _ ↦ hP⟩
      · exact ⟨1, one_pos, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩
    choose dv hdv_pos hdv_spec using hδ_vtx_all
    choose df hdf_pos hdf_spec using hδ_far_all
    have hne_pair : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, hm0⟩, ⟨0, hm0⟩), Finset.mem_univ _⟩
    set ε := min (Finset.univ.inf' hne_pair dv) (Finset.univ.inf' hne_pair df)
    have hε_pos : 0 < ε := lt_min ((Finset.lt_inf'_iff hne_pair).mpr fun p _ ↦ hdv_pos p)
      ((Finset.lt_inf'_iff hne_pair).mpr fun p _ ↦ hdf_pos p)
    have hsub_right : Set.Ico t_s (min t₁ (t_s + ε)) ⊆ E := by
      intro t ht
      have ht_Ico : t ∈ Set.Ico S.t₀ t₁ := ⟨ht_s_ge.trans ht.1, (lt_min_iff.mp ht.2).1⟩
      have ht_Icc : t ∈ Set.Icc S.t₀ t₁ := ⟨ht_Ico.1, ht_Ico.2.le⟩
      have ht_nn : 0 ≤ t := S.ht₀_nn.trans ht_Ico.1
      have ht_lt_pi : t < Real.pi / 2 := ht_Ico.2.trans ht₁_lt
      have hv_ok : ∀ i k, k ≠ cycPrevFin hm0 i → k ≠ i → Real.sin t < ⟪S.vtx i t, S.n k⟫ := by
        intro i k hk1 hk2
        have hε_le : ε ≤ dv (i, k) := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
        exact hdv_spec (i, k) hk1 hk2 t
          ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_min_left t₁ (by linarith))⟩
      refine ⟨ht_Ico, hv_ok, fun i k α hki hα0 hαlt ↦ ?_⟩
      by_cases hkp : k = cycPrevFin hm0 i
      · subst hkp
        have hnxt_ne_p : cycPrevFin hm0 i ≠ cycNextFin hm0 i := hprev_ne_next i
        have hv_end : Real.sin t < ⟪S.vtx (cycNextFin hm0 i) t, S.n (cycPrevFin hm0 i)⟫ :=
          hv_ok (cycNextFin hm0 i) (cycPrevFin hm0 i)
            (by rw [(cycNextFin_cycPrevFin hm0 i).2]; exact hki) hnxt_ne_p
        have hlt2 : |⟪S.n i, S.n (cycNextFin hm0 i)⟫| < 1 := by
          simpa [(cycNextFin_cycPrevFin hm0 i).2] using S.hpairs (cycNextFin hm0 i)
        have hsin2 : Real.sin t ≤ Real.cos (Real.arccos ⟪S.n i, S.n (cycNextFin hm0 i)⟫ / 2) := by
          simpa [S.ψ₀_next_eq] using hsin_le_Icc t ht_Icc (cycNextFin hm0 i)
        have hhend : bfArcPt (S.n (cycPrevFin hm0 i)) (S.n i) t (S.θ i t) =
            bfVertexVec (S.n i) (S.n (cycNextFin hm0 i)) t := by
          simpa [ConvexCapState.arc, S.vtx_next_eq] using hend_Icc t ht_Icc i
        have hform := (bfArcPt_inner_prev_and_next (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
          (S.hpairs i) hlt2 ht_nn ht_lt_pi (hsin_le_Icc t ht_Icc i) hsin2 hhend (α := α)).1
        have hform_end := (bfArcPt_inner_prev_and_next (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
          (S.hpairs i) hlt2 ht_nn ht_lt_pi (hsin_le_Icc t ht_Icc i) hsin2 hhend (α := S.θ i t)).1
        rw [hhend, ← S.vtx_next_eq] at hform_end
        have hc_pos : 0 < Real.cos t := hcos_pos t ht_Icc
        have hs1_pos : 0 < Real.sin (S.ψ₀ i) := (arccos_half_identities (S.hpairs i)).2.2.2.2.1
        have hbd := bfPsi_and_bfBeta_bounds ht_nn ht_lt_pi (S.ψ₀_Ioo i).1 (S.ψ₀_Ioo i).2
          (hsin_lt_Ico t ht_Ico i)
        have hβ0 : 0 ≤ bfBeta (S.ψ₀ i) t := Real.arcsin_nonneg.mpr hbd.2.2.2.1
        have hβlt : bfBeta (S.ψ₀ i) t < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hbd.2.2.2.2.1
        have hsin_end :
            0 < Real.sin (bfBeta (S.ψ₀ i) t + S.θ i t) - Real.sin (bfBeta (S.ψ₀ i) t) := by
          have hmul : 0 < Real.cos t * Real.sin (S.ψ₀ i) *
              (Real.sin (bfBeta (S.ψ₀ i) t + S.θ i t) - Real.sin (bfBeta (S.ψ₀ i) t)) := by
            dsimp [ConvexCapState.ψ₀]; linarith [hform_end, hv_end]
          exact pos_of_mul_pos_right hmul (mul_pos hc_pos hs1_pos).le
        have hsin_α :=
          sin_add_sub_sin_pos_of_Ioo hβ0 hβlt (hθ_lt_pi_Icc t ht_Icc i) hα0 hαlt hsin_end
        have hmul_pos : 0 < Real.cos t * Real.sin (S.ψ₀ i) *
            (Real.sin (bfBeta (S.ψ₀ i) t + α) - Real.sin (bfBeta (S.ψ₀ i) t)) :=
          mul_pos (mul_pos hc_pos hs1_pos) hsin_α
        change Real.sin t < ⟪bfArcPt (S.n (cycPrevFin hm0 i)) (S.n i) t α, S.n (cycPrevFin hm0 i)⟫
        dsimp [ConvexCapState.ψ₀] at hmul_pos; linarith [hform]
      · by_cases hkn : k = cycNextFin hm0 i
        · subst hkn
          have hv_start : Real.sin t < ⟪S.vtx i t, S.n (cycNextFin hm0 i)⟫ :=
            hv_ok i (cycNextFin hm0 i) (hprev_ne_next i).symm hki
          have hlt2 : |⟪S.n i, S.n (cycNextFin hm0 i)⟫| < 1 := by
            simpa [(cycNextFin_cycPrevFin hm0 i).2] using S.hpairs (cycNextFin hm0 i)
          have hsin2 : Real.sin t ≤ Real.cos (Real.arccos ⟪S.n i, S.n (cycNextFin hm0 i)⟫ / 2) := by
            simpa [S.ψ₀_next_eq] using hsin_le_Icc t ht_Icc (cycNextFin hm0 i)
          have hhend : bfArcPt (S.n (cycPrevFin hm0 i)) (S.n i) t (S.θ i t) =
              bfVertexVec (S.n i) (S.n (cycNextFin hm0 i)) t := by
            simpa [ConvexCapState.arc, S.vtx_next_eq] using hend_Icc t ht_Icc i
          have hform := (bfArcPt_inner_prev_and_next (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
            (S.hpairs i) hlt2 ht_nn ht_lt_pi (hsin_le_Icc t ht_Icc i) hsin2 hhend (α := α)).2
          have hform_0 := (bfArcPt_inner_prev_and_next (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
            (S.hpairs i) hlt2 ht_nn ht_lt_pi (hsin_le_Icc t ht_Icc i) hsin2 hhend (α := 0)).2
          rw [(bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs i) ht_nn ht_lt_pi
            (hsin_le_Icc t ht_Icc i) 0).1, sub_zero] at hform_0
          have hc_pos : 0 < Real.cos t := hcos_pos t ht_Icc
          have hs2_pos : 0 < Real.sin (S.ψ₀ (cycNextFin hm0 i)) :=
            (arccos_half_identities (S.hpairs (cycNextFin hm0 i))).2.2.2.2.1
          have hbd := bfPsi_and_bfBeta_bounds ht_nn ht_lt_pi (S.ψ₀_Ioo (cycNextFin hm0 i)).1
            (S.ψ₀_Ioo (cycNextFin hm0 i)).2 (hsin_lt_Ico t ht_Ico (cycNextFin hm0 i))
          have hβ0 : 0 ≤ bfBeta (S.ψ₀ (cycNextFin hm0 i)) t := Real.arcsin_nonneg.mpr hbd.2.2.2.1
          have hβlt : bfBeta (S.ψ₀ (cycNextFin hm0 i)) t < Real.pi / 2 :=
            Real.arcsin_lt_pi_div_two.mpr hbd.2.2.2.2.1
          rw [← S.ψ₀_next_eq] at hform hform_0
          have hsin_end : 0 < Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t + S.θ i t) -
              Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t) := by
            have hmul : 0 < Real.cos t * Real.sin (S.ψ₀ (cycNextFin hm0 i)) *
                (Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t + S.θ i t) -
                  Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t)) := by
              dsimp [ConvexCapState.vtx] at hv_start; linarith [hform_0, hv_start]
            exact pos_of_mul_pos_right hmul (mul_pos hc_pos hs2_pos).le
          have hsin_α := sin_add_sub_sin_pos_of_Ioo hβ0 hβlt (hθ_lt_pi_Icc t ht_Icc i)
            (sub_pos.mpr hαlt) (by linarith) hsin_end
          have hmul_pos : 0 < Real.cos t * Real.sin (S.ψ₀ (cycNextFin hm0 i)) *
              (Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t + (S.θ i t - α)) -
                Real.sin (bfBeta (S.ψ₀ (cycNextFin hm0 i)) t)) :=
            mul_pos (mul_pos hc_pos hs2_pos) hsin_α
          change Real.sin t < ⟪bfArcPt (S.n (cycPrevFin hm0 i)) (S.n i) t α, S.n (cycNextFin hm0 i)⟫
          linarith [hform]
        · have hε_le : ε ≤ df (i, k) :=
            (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
          have hθp : 0 < S.θ i t := hθ_pos_Ico t ht_Ico i
          have hres := hdf_spec (i, k) hkp hki hkn t
            ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_min_left t₁ (by linarith))⟩ (α / S.θ i t)
            ⟨div_nonneg hα0.le hθp.le, (div_le_one hθp).mpr hαlt.le⟩
          rwa [div_mul_cancel₀ α hθp.ne'] at hres
    have hlt_min : t_s < min t₁ (t_s + ε) := lt_min ht_s_lt (by linarith)
    obtain ⟨b, hbB, hb_lt⟩ := exists_lt_of_csInf_lt hB_ne hlt_min
    have hb_ge : t_s ≤ b := csInf_le hB_bdd hbB
    exact hbB.2 (hsub_right ⟨hb_ge, hb_lt⟩)
  obtain ⟨hv_t₁, ha_t₁⟩ := hge_of_Ico ht₀_lt_t₁ le_rfl hE_all
  exact ⟨fun t ht ↦ (hE_all ht).2.1, fun t ht ↦ (hE_all ht).2.2, hv_t₁, ha_t₁⟩

-- tier: T1
/-- **Inradius Termination Case (`t₁ = r_in`)**: when no edge vanishes strictly before `r_in`,
every parallel vertex collapses to the unique incenter `x_max`, `bfLen r_in = 0`, and
`circle_ccw_sum_ge_two_pi` yields `2π ≤ ∑ bfPsi`, hence `0 ≤ bfDeficit r_in ≤ bfDeficit S.t₀`. -/
theorem ConvexCapState.deficit_nonneg_of_eq_inradius {m : ℕ} (S : ConvexCapState m)
    {r_in : ℝ} {x_max : Euc 3}
    (ht₀_lt : S.t₀ < r_in) (hr_lt : r_in < Real.pi / 2)
    (hxm_u : ‖x_max‖ = 1) (hxm_uniq : ∀ x : Euc 3, ‖x‖ = 1 →
      (∀ i, Real.sin r_in ≤ ⟪x, S.n i⟫) → x = x_max)
    (hcos_ge : ∀ i, Real.sin r_in ≤ Real.cos (S.ψ₀ i / 2))
    (hθ_nn_Icc : ∀ t ∈ Set.Icc S.t₀ r_in, ∀ i, 0 ≤ S.θ i t)
    (hv_ge : ∀ i k, Real.sin r_in ≤ ⟪S.vtx i r_in, S.n k⟫)
    (ha_ge : ∀ i k α, 0 ≤ α → α ≤ S.θ i r_in → Real.sin r_in ≤ ⟪S.arc i r_in α, S.n k⟫) :
    0 ≤ bfDeficit S.hm0 S.ψ₀ S.θ₀ S.t₀ := by
  have hm0 : 0 < m := S.hm0
  have hr_nn : 0 ≤ r_in := S.ht₀_nn.trans ht₀_lt.le
  have hcos_r : 0 < Real.cos r_in := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩
  have hv_eq_xm : ∀ i, S.vtx i r_in = x_max := fun i ↦
    hxm_uniq (S.vtx i r_in)
      (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs i) hr_nn hr_lt (hcos_ge i)).1
      (hv_ge i)
  have hxm_eq_sin : ∀ i, ⟪x_max, S.n i⟫ = Real.sin r_in := fun i ↦ by
    rw [← hv_eq_xm i]
    exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs i) hr_nn hr_lt (hcos_ge i)).2.2.1
  have hθ_zero : ∀ i, S.θ i r_in = 0 := by
    intro i
    have hnn := hθ_nn_Icc r_in ⟨ht₀_lt.le, le_rfl⟩ i
    refine le_antisymm ?_ hnn
    by_contra hpos; push Not at hpos
    have hlt_pi : S.θ i r_in < Real.pi := by
      have h1 := bfBeta_mono (S.ψ₀_Ioo i).1 (S.ψ₀_Ioo i).2 S.ht₀_nn ht₀_lt.le hr_lt
      have h2 := bfBeta_mono (S.ψ₀_Ioo (cycNextFin hm0 i)).1 (S.ψ₀_Ioo (cycNextFin hm0 i)).2
        S.ht₀_nn ht₀_lt.le hr_lt
      have h0 := S.hθ_lt_pi i
      dsimp [ConvexCapState.θ] at *; rw [S.ψ₀_next_eq] at *
      dsimp [ConvexCapState.ψ₀] at *; linarith
    have hmid_u := (bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs i) hr_nn hr_lt (hcos_ge i)
      (S.θ i r_in / 2)).2.1
    have hmid_eq : S.arc i r_in (S.θ i r_in / 2) = x_max :=
      hxm_uniq _ hmid_u (fun k ↦ ha_ge i k (S.θ i r_in / 2) (by linarith) (by linarith))
    have hne := bfArcPt_ne_zero_of_Ioo (S.hn_unit _) (S.hn_unit _) (S.hpairs i) hr_nn hr_lt
      (hcos_ge i) (α := S.θ i r_in / 2) (by linarith) (by linarith)
    exact hne (hmid_eq.trans (hv_eq_xm i).symm)
  have hL_r : bfLen hm0 S.ψ₀ S.θ₀ r_in = 0 := by
    dsimp [bfLen]
    have hsum0 : ∑ i : Fin m, (S.θ₀ i - bfBeta (S.ψ₀ i) r_in -
        bfBeta (S.ψ₀ (cycNextFin hm0 i)) r_in) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hθ_zero i
    rw [hsum0, mul_zero]
  let N : Fin m → Euc 3 := fun i ↦ bfTanNormal (S.n i) x_max r_in
  have hN_spec : ∀ i, ‖N i‖ = 1 ∧ ⟪N i, x_max⟫ = 0 := fun i ↦
    bfTanNormal_spec (S.hn_unit i) hxm_u hr_nn hr_lt (hxm_eq_sin i)
  have hψ_pos : ∀ i, 0 < bfPsi (S.ψ₀ i) r_in := fun i ↦ by
    dsimp [bfPsi]
    have hsh := (arccos_half_identities (S.hpairs i)).2.2.1
    exact mul_pos two_pos (Real.arcsin_pos.mpr (div_pos hsh hcos_r))
  have hψ_le : ∀ i, bfPsi (S.ψ₀ i) r_in ≤ Real.pi := fun i ↦ by
    dsimp [bfPsi]; linarith [Real.arcsin_le_pi_div_two (Real.sin (S.ψ₀ i / 2) / Real.cos r_in)]
  have hcos_N : ∀ i, ⟪N (cycPrevFin hm0 i), N i⟫ = Real.cos (bfPsi (S.ψ₀ i) r_in) := fun i ↦
    (bfTanNormal_pair_spec (S.hn_unit _) (S.hn_unit _) hxm_u (S.hpairs i) hr_nn hr_lt (hcos_ge i)
      (hxm_eq_sin _) (hxm_eq_sin _)).1
  have hsin_N : ∀ i, 0 ≤ ⟪cross3 (N (cycPrevFin hm0 i)) (N i), x_max⟫ := fun i ↦ by
    rw [(bfTanNormal_pair_spec (S.hn_unit _) (S.hn_unit _) hxm_u (S.hpairs i) hr_nn hr_lt
      (hcos_ge i) (hxm_eq_sin _) (hxm_eq_sin _)).2]
    rw [← hv_eq_xm i]; dsimp [ConvexCapState.vtx]
    rw [(bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs i) hr_nn hr_lt
      (hcos_ge i)).2.2.2.1]
    have hsh := (arccos_half_identities (S.hpairs i)).2.2.2.2.1
    have hch := (arccos_half_identities (S.hpairs i)).2.2.2.1
    positivity
  have hsum_ge : 2 * Real.pi ≤ ∑ i : Fin m, bfPsi (S.ψ₀ i) r_in :=
    circle_ccw_sum_ge_two_pi hxm_u S.hm N (fun i ↦ bfPsi (S.ψ₀ i) r_in)
      (fun i ↦ (hN_spec i).1) (fun i ↦ (hN_spec i).2) hψ_pos hψ_le hcos_N hsin_N
  have hA_le : bfArea hm0 S.ψ₀ S.θ₀ r_in ≤ 0 := by
    dsimp [bfArea]; rw [hL_r, zero_mul, sub_zero]; linarith
  have hF_nn : 0 ≤ bfDeficit hm0 S.ψ₀ S.θ₀ r_in := by
    dsimp [bfDeficit]; rw [hL_r]
    nlinarith [Real.pi_pos]
  have hL_nn : ∀ t ∈ Set.Icc S.t₀ r_in, 0 ≤ bfLen hm0 S.ψ₀ S.θ₀ t := fun t ht ↦ by
    dsimp [bfLen]
    have hct : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hr_lt⟩
    exact mul_nonneg hct.le (Finset.sum_nonneg fun i _ ↦ hθ_nn_Icc t ht i)
  have hstep := bol_fiala_step_antitone S.hm S.ht₀_nn ht₀_lt.le hr_lt S.ψ₀ S.θ₀
    (fun i ↦ (S.ψ₀_Ioo i).1) (fun i ↦ (S.ψ₀_Ioo i).2) hcos_ge hL_nn
  linarith

-- tier: T1
/-- Shared cross-product identity for tangent normals `bfTanNormal`. -/
theorem bfTanNormal_cross3_eq (n₁ n₂ x : Euc 3) (t : ℝ) :
    ⟪cross3 (bfTanNormal n₁ x t) (bfTanNormal n₂ x t), x⟫ =
      (Real.cos t ^ 2)⁻¹ * ⟪cross3 n₁ n₂, x⟫ := by
  dsimp [bfTanNormal]
  rw [cross3_smul_left, cross3_smul_right, smul_smul, real_inner_smul_left,
    sub_eq_add_neg, sub_eq_add_neg, cross3_add_left, cross3_add_right, cross3_add_right,
    inner_add_left, inner_add_left, inner_add_left,
    cross3_neg_right, cross3_smul_right, inner_neg_left, real_inner_smul_left,
    (cross3_cramer_and_wallJump n₁ x 0 0).2.1,
    cross3_neg_left, cross3_smul_left, inner_neg_left, real_inner_smul_left,
    (cross3_cramer_and_wallJump x n₂ 0 0).1,
    cross3_neg_left, cross3_neg_right, neg_neg, cross3_smul_left, cross3_smul_right,
    cross3_self, smul_zero, smul_zero, inner_zero_left]
  ring

-- tier: T1
/-- **Merged-Vertex Cluster Lemma**: if a cyclic chain `c : Fin (k + 1) → Fin m` (`k ≥ 1`) has
vanished interior edges `S.θ (c r) t₁ = 0` (`1 ≤ r < k`) at `t₁ ∈ (S.t₀, r_in)`, then all vertices
`S.vtx (c r) t₁` (`1 ≤ r ≤ k`) coincide at `v_*`, `0 < ⟪cross3 (N 0) (N k), v_*⟫` (so `c 0 ≠ c k`
and `|⟪n (c 0), n (c k)⟫| < 1`), `bfVertexVec (n (c 0)) (n (c k)) t₁ = v_*`, and turning angles add
exact `bfPsi` values along the cluster. -/
theorem ConvexCapState.edge_drop_cluster {m : ℕ} (S : ConvexCapState m)
    {t₁ : ℝ} {x_max : Euc 3}
    (ht₀_lt : S.t₀ < t₁) (ht₁_lt : t₁ < Real.pi / 2)
    (hxm_u : ‖x_max‖ = 1) (hxm_lt : ∀ i, Real.sin t₁ < ⟪x_max, S.n i⟫)
    (hsin_lt : ∀ i, Real.sin t₁ < Real.cos (S.ψ₀ i / 2))
    (hend_t₁ : ∀ i, S.arc i t₁ (S.θ i t₁) = S.vtx (cycNextFin S.hm0 i) t₁)
    {k : ℕ} (hk : 1 ≤ k) (c : Fin (k + 1) → Fin m)
    (hstep_c : ∀ r : Fin k, c r.succ = cycNextFin S.hm0 (c r.castSucc))
    (hzero_mid : ∀ r : Fin (k + 1), 1 ≤ r.1 → r.1 < k → S.θ (c r) t₁ = 0) :
    let v_star := S.vtx (c (Fin.last k)) t₁
    (∀ r : Fin (k + 1), 1 ≤ r.1 → S.vtx (c r) t₁ = v_star) ∧
    (∀ r : Fin (k + 1), ⟪v_star, S.n (c r)⟫ = Real.sin t₁) ∧
    0 < ⟪cross3 (bfTanNormal (S.n (c 0)) v_star t₁)
      (bfTanNormal (S.n (c (Fin.last k))) v_star t₁), v_star⟫ ∧
    |⟪S.n (c 0), S.n (c (Fin.last k))⟫| < 1 ∧
    Real.sin t₁ < Real.cos (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫ / 2) ∧
    bfVertexVec (S.n (c 0)) (S.n (c (Fin.last k))) t₁ = v_star ∧
    bfPsi (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫) t₁ =
      ∑ r : Fin k, bfPsi (S.ψ₀ (c r.succ)) t₁ := by
  have hm0 : 0 < m := S.hm0
  have ht₁_nn : 0 ≤ t₁ := S.ht₀_nn.trans ht₀_lt.le
  have hcos_t₁ : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₁_lt⟩
  have hsin_nn : 0 ≤ Real.sin t₁ := Real.sin_nonneg_of_nonneg_of_le_pi ht₁_nn (by linarith)
  have hv_adj : ∀ r : Fin k, 1 ≤ r.1 → S.vtx (c r.castSucc) t₁ = S.vtx (c r.succ) t₁ := by
    intro r hr1
    have h0 : S.θ (c r.castSucc) t₁ = 0 := hzero_mid r.castSucc hr1 r.2
    have he := hend_t₁ (c r.castSucc)
    dsimp [ConvexCapState.arc, ConvexCapState.vtx] at he
    rw [h0, (bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs _) ht₁_nn ht₁_lt
      (hsin_lt _).le 0).1, ← hstep_c r] at he
    exact he
  have hv_eq_chain : ∀ d : ℕ, (hd : d ≤ k - 1) →
      S.vtx (c ⟨k - d, by omega⟩) t₁ = S.vtx (c (Fin.last k)) t₁ := by
    intro d
    induction d with
    | zero => intro _; congr 1
    | succ d ihd =>
      intro hd
      let r : Fin k := ⟨k - (d + 1), by omega⟩
      have hrc : r.castSucc = ⟨k - (d + 1), by omega⟩ := Fin.ext rfl
      have hrs : r.succ = ⟨k - d, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [← hrc, hv_adj r (by dsimp [r]; omega), hrs]
      exact ihd (by omega)
  set v_star := S.vtx (c (Fin.last k)) t₁
  have hv_all : ∀ r : Fin (k + 1), 1 ≤ r.1 → S.vtx (c r) t₁ = v_star := by
    intro r hr1
    have h := hv_eq_chain (k - r.1) (by omega)
    have hidx : (⟨k - (k - r.1), by omega⟩ : Fin (k + 1)) = r :=
      Fin.ext (by have := r.2; dsimp; omega)
    rwa [hidx] at h
  have hv_u : ‖v_star‖ = 1 :=
    (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs _) ht₁_nn ht₁_lt (hsin_lt _).le).1
  have hprev_c : ∀ r : Fin k, cycPrevFin hm0 (c r.succ) = c r.castSucc := fun r ↦ by
    rw [hstep_c r, (cycNextFin_cycPrevFin hm0 (c r.castSucc)).2]
  have hv_sin : ∀ r : Fin (k + 1), ⟪v_star, S.n (c r)⟫ = Real.sin t₁ := by
    intro r
    rcases eq_or_lt_of_le (Nat.zero_le r.1) with h0 | hpos
    · have hr0 : r = (⟨0, by omega⟩ : Fin k).castSucc := Fin.ext (by dsimp; omega)
      rw [hr0, ← hprev_c ⟨0, by omega⟩, ← hv_all (⟨0, by omega⟩ : Fin k).succ (by dsimp; omega)]
      exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs _) ht₁_nn ht₁_lt
        (hsin_lt _).le).2.1
    · rw [← hv_all r hpos]
      exact (bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs _) ht₁_nn ht₁_lt
        (hsin_lt _).le).2.2.1
  let N : Fin (k + 1) → Euc 3 := fun r ↦ bfTanNormal (S.n (c r)) v_star t₁
  have hN_spec : ∀ r, ‖N r‖ = 1 ∧ ⟪N r, v_star⟫ = 0 := fun r ↦
    bfTanNormal_spec (S.hn_unit _) hv_u ht₁_nn ht₁_lt (hv_sin r)
  have hxv_le1 : ⟪x_max, v_star⟫ ≤ 1 := by
    calc ⟪x_max, v_star⟫ ≤ |⟪x_max, v_star⟫| := le_abs_self _
      _ ≤ ‖x_max‖ * ‖v_star‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hxm_u, hv_u, mul_one]
  set w_raw := x_max - ⟪x_max, v_star⟫ • v_star
  have hw_raw_N : ∀ r, 0 < ⟪w_raw, N r⟫ := fun r ↦ by
    dsimp [w_raw, N, bfTanNormal]
    rw [inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hv_u, hv_sin r]
    have h1 : ⟪x_max, S.n (c r)⟫ - Real.sin t₁ * ⟪x_max, v_star⟫ > 0 := by
      nlinarith only [hxm_lt (c r), hsin_nn, hxv_le1]
    have h2 : (Real.cos t₁)⁻¹ * (⟪x_max, S.n (c r)⟫ - Real.sin t₁ * ⟪x_max, v_star⟫) > 0 :=
      mul_pos (inv_pos.mpr hcos_t₁) h1
    linarith
  have hw_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h := hw_raw_N 0; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  set w := ‖w_raw‖⁻¹ • w_raw
  have hw_u : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have hvw : ⟪v_star, w⟫ = 0 := by
    dsimp [w, w_raw]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_u,
      real_inner_comm x_max v_star]; ring
  have hw_N : ∀ r, 0 < ⟪w, N r⟫ := fun r ↦ by
    dsimp [w]; rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hw_pos) (hw_raw_N r)
  have hstep_pos : ∀ r : Fin k, 0 < ⟪cross3 (N r.castSucc) (N r.succ), v_star⟫ := by
    intro r
    have hcr := bfTanNormal_cross3_eq (S.n (c r.castSucc)) (S.n (c r.succ)) v_star t₁
    rw [show N r.castSucc = bfTanNormal (S.n (c r.castSucc)) v_star t₁ from rfl,
      show N r.succ = bfTanNormal (S.n (c r.succ)) v_star t₁ from rfl, hcr, ← hprev_c r,
      ← hv_all r.succ (by dsimp; omega)]
    dsimp [ConvexCapState.vtx]
    rw [(bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) (S.hpairs _) ht₁_nn ht₁_lt
      (hsin_lt _).le).2.2.2.1]
    have hsh := (arccos_half_identities (S.hpairs (c r.succ))).2.2.2.2.1
    have hch := (arccos_half_identities (S.hpairs (c r.succ))).2.2.2.1
    have hD := (bfPsi_and_bfBeta_bounds ht₁_nn ht₁_lt (S.ψ₀_Ioo (c r.succ)).1
      (S.ψ₀_Ioo (c r.succ)).2 (hsin_lt (c r.succ))).1
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hcos_t₁))
      (div_pos (mul_pos hsh (Real.sqrt_pos.mpr hD)) hch)
  obtain ⟨_, _, hcross_ends, harc_ends⟩ := semicircle_angles_strictMono_and_add hv_u hw_u hvw hk N
    (fun r ↦ (hN_spec r).1) (fun r ↦ (hN_spec r).2) hw_N hstep_pos
  have hcr_n_ends : 0 < ⟪cross3 (S.n (c 0)) (S.n (c (Fin.last k))), v_star⟫ := by
    have hcr := bfTanNormal_cross3_eq (S.n (c 0)) (S.n (c (Fin.last k))) v_star t₁
    rw [show N 0 = bfTanNormal (S.n (c 0)) v_star t₁ from rfl,
      show N (Fin.last k) = bfTanNormal (S.n (c (Fin.last k))) v_star t₁ from rfl,
      hcr] at hcross_ends
    exact pos_of_mul_pos_right hcross_ends (inv_pos.mpr (sq_pos_of_pos hcos_t₁)).le
  have hlt_ends : |⟪S.n (c 0), S.n (c (Fin.last k))⟫| < 1 := by
    have hne : cross3 (S.n (c 0)) (S.n (c (Fin.last k))) ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left] at hcr_n_ends; exact lt_irrefl 0 hcr_n_ends
    have hsq : 0 < 1 - ⟪S.n (c 0), S.n (c (Fin.last k))⟫ ^ 2 := by
      have h1 := norm_cross3_sq (S.n (c 0)) (S.n (c (Fin.last k)))
      rw [S.hn_unit, S.hn_unit] at h1
      have hp : 0 < ‖cross3 (S.n (c 0)) (S.n (c (Fin.last k)))‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr hne) 2
      linarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hsin_lt_ends :
      Real.sin t₁ < Real.cos (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫ / 2) := by
    obtain ⟨_, _, _, hch, _, _, h2c, _, _⟩ := arccos_half_identities hlt_ends
    have hnsq : ‖S.n (c 0) + S.n (c (Fin.last k))‖ ^ 2 =
        (2 * Real.cos (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫ / 2)) ^ 2 := by
      rw [norm_add_sq_real, S.hn_unit, S.hn_unit]; linarith
    have hn_eq : ‖S.n (c 0) + S.n (c (Fin.last k))‖ =
        2 * Real.cos (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫ / 2) :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnsq
    have hcs : ⟪x_max, S.n (c 0) + S.n (c (Fin.last k))⟫ ≤
        ‖x_max‖ * ‖S.n (c 0) + S.n (c (Fin.last k))‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [inner_add_right, hxm_u, one_mul, hn_eq] at hcs
    linarith [hxm_lt (c 0), hxm_lt (c (Fin.last k))]
  have hv_ends : bfVertexVec (S.n (c 0)) (S.n (c (Fin.last k))) t₁ = v_star :=
    ((bfVertexVec_spec (S.hn_unit _) (S.hn_unit _) hlt_ends ht₁_nn ht₁_lt hsin_lt_ends.le).2.2.2.2
      v_star hv_u (hv_sin 0) (hv_sin (Fin.last k)) hcr_n_ends.le).symm
  have hpsi_sum : bfPsi (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫) t₁ =
      ∑ r : Fin k, bfPsi (S.ψ₀ (c r.succ)) t₁ := by
    have hstep_eq : ∀ r : Fin k,
        Real.arccos ⟪N r.castSucc, N r.succ⟫ = bfPsi (S.ψ₀ (c r.succ)) t₁ := by
      intro r
      have hpair := (bfTanNormal_pair_spec (S.hn_unit _) (S.hn_unit _) hv_u
        (by simpa [hprev_c r] using S.hpairs (c r.succ)) ht₁_nn ht₁_lt
        (by simpa [ConvexCapState.ψ₀, hprev_c r] using (hsin_lt (c r.succ)).le)
        (hv_sin r.castSucc) (hv_sin r.succ)).1
      rw [show N r.castSucc = bfTanNormal (S.n (c r.castSucc)) v_star t₁ from rfl,
        show N r.succ = bfTanNormal (S.n (c r.succ)) v_star t₁ from rfl, hpair]
      have hIoo := (bfPsi_and_bfBeta_bounds ht₁_nn ht₁_lt (S.ψ₀_Ioo (c r.succ)).1
        (S.ψ₀_Ioo (c r.succ)).2 (hsin_lt (c r.succ))).2.2.2.2.2.1
      have heqψ : Real.arccos ⟪S.n (c r.castSucc), S.n (c r.succ)⟫ = S.ψ₀ (c r.succ) := by
        dsimp [ConvexCapState.ψ₀]; rw [hprev_c r]
      rw [heqψ, Real.arccos_cos (by linarith [hIoo.1]) (by linarith [hIoo.2])]
    have hlhs : Real.arccos ⟪N 0, N (Fin.last k)⟫ =
        bfPsi (Real.arccos ⟪S.n (c 0), S.n (c (Fin.last k))⟫) t₁ := by
      have hpair := (bfTanNormal_pair_spec (S.hn_unit _) (S.hn_unit _) hv_u hlt_ends ht₁_nn ht₁_lt
        hsin_lt_ends.le (hv_sin 0) (hv_sin (Fin.last k))).1
      rw [show N 0 = bfTanNormal (S.n (c 0)) v_star t₁ from rfl,
        show N (Fin.last k) = bfTanNormal (S.n (c (Fin.last k))) v_star t₁ from rfl, hpair]
      obtain ⟨hψ0, hψlt, _⟩ := arccos_half_identities hlt_ends
      have hIoo := (bfPsi_and_bfBeta_bounds ht₁_nn ht₁_lt hψ0 hψlt hsin_lt_ends).2.2.2.2.2.1
      exact Real.arccos_cos (by linarith [hIoo.1]) (by linarith [hIoo.2])
    rw [← hlhs, harc_ends]
    exact Finset.sum_congr rfl fun r _ ↦ hstep_eq r
  exact ⟨hv_all, hv_sin, hcross_ends, hlt_ends, hsin_lt_ends, hv_ends, hpsi_sum⟩

-- tier: T1
/-- **Edge-Drop Reduction Step (`t₁ < r_in`)**: dropping all edges with `S.θ i t₁ = 0` produces a
valid `ConvexCapState m'` with `2 ≤ m' < m` at time `t₁` and identical `bfDeficit`. -/
theorem ConvexCapState.reduce_at_edge_drop {m : ℕ} (S : ConvexCapState m) (hm3 : 3 ≤ m)
    {r_in t₁ : ℝ} {x_max : Euc 3}
    (ht₀_lt : S.t₀ < t₁) (ht₁_lt_r : t₁ < r_in) (hr_lt : r_in < Real.pi / 2)
    (hxm_u : ‖x_max‖ = 1) (hxm_in : ∀ i, Real.sin r_in ≤ ⟪x_max, S.n i⟫)
    (hcos_ge : ∀ i, Real.sin r_in ≤ Real.cos (S.ψ₀ i / 2))
    (hθ_nn : ∀ i, 0 ≤ S.θ i t₁) (hdrop : ∃ i_drop, S.θ i_drop t₁ = 0)
    (hv_ge : ∀ i k, Real.sin t₁ ≤ ⟪S.vtx i t₁, S.n k⟫)
    (ha_ge : ∀ i k α, 0 ≤ α → α ≤ S.θ i t₁ → Real.sin t₁ ≤ ⟪S.arc i t₁ α, S.n k⟫) :
    ∃ (m' : ℕ) (_ : m' < m) (S' : ConvexCapState m'),
      bfDeficit S'.hm0 S'.ψ₀ S'.θ₀ S'.t₀ = bfDeficit S.hm0 S.ψ₀ S.θ₀ t₁ := by
  have hm0 : 0 < m := S.hm0
  have ht₁_nn : 0 ≤ t₁ := S.ht₀_nn.trans ht₀_lt.le
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt S.ht₀_nn ht₀_lt
  have ht₁_lt : t₁ < Real.pi / 2 := ht₁_lt_r.trans hr_lt
  have hsin_lt_r : Real.sin t₁ < Real.sin r_in :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ht₁_lt.le⟩
      ⟨by linarith [Real.pi_pos], hr_lt.le⟩ ht₁_lt_r
  have hxm_lt : ∀ i, Real.sin t₁ < ⟪x_max, S.n i⟫ := fun i ↦ lt_of_lt_of_le hsin_lt_r (hxm_in i)
  have hsin_lt : ∀ i, Real.sin t₁ < Real.cos (S.ψ₀ i / 2) := fun i ↦
    lt_of_lt_of_le hsin_lt_r (hcos_ge i)
  have hθ_lt_pi : ∀ i, S.θ i t₁ < Real.pi := fun i ↦ by
    have h1 := bfBeta_mono (S.ψ₀_Ioo i).1 (S.ψ₀_Ioo i).2 S.ht₀_nn ht₀_lt.le ht₁_lt
    have h2 := bfBeta_mono (S.ψ₀_Ioo (cycNextFin hm0 i)).1 (S.ψ₀_Ioo (cycNextFin hm0 i)).2
      S.ht₀_nn ht₀_lt.le ht₁_lt
    have h0 := S.hθ_lt_pi i
    dsimp [ConvexCapState.θ] at *; rw [S.ψ₀_next_eq] at *; dsimp [ConvexCapState.ψ₀] at *; linarith
  have hend_t₁ : ∀ i, S.arc i t₁ (S.θ i t₁) = S.vtx (cycNextFin hm0 i) t₁ := by
    intro i; rw [S.vtx_next_eq]; dsimp [ConvexCapState.arc, ConvexCapState.θ]; rw [S.ψ₀_next_eq]
    exact bfArcPt_endpoint_propagate (S.hn_unit _) (S.hn_unit _) (S.hn_unit _) (S.hpairs i)
      (by simpa [(cycNextFin_cycPrevFin hm0 i).2] using S.hpairs (cycNextFin hm0 i))
      S.ht₀_nn S.ht₀_lt ht₁_nn ht₁_lt (S.hsin0 i).le
      (by simpa [(cycNextFin_cycPrevFin hm0 i).2] using (S.hsin0 (cycNextFin hm0 i)).le)
      (hsin_lt i).le (by simpa [S.ψ₀_next_eq] using (hsin_lt (cycNextFin hm0 i)).le) (S.harc_end i)
  let keep : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < S.θ i t₁)
  have hkeep_lt : keep.card < m := by
    obtain ⟨id, hid⟩ := hdrop
    have hsub : keep ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have : id ∈ keep := h ▸ Finset.mem_univ id
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and] at this; linarith⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub
  have hkeep_ne : keep.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin m, S.θ i t₁ = 0 := fun i ↦ by
      refine le_antisymm ?_ (hθ_nn i)
      by_contra hpos; push Not at hpos
      have : i ∈ keep := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    let c : Fin (m + 1) → Fin m := fun r ↦ ⟨r.1 % m, Nat.mod_lt _ hm0⟩
    have hstep_c : ∀ r : Fin m, c r.succ = cycNextFin hm0 (c r.castSucc) := fun r ↦
      Fin.ext (by dsimp [c, cycNextFin]; rw [Nat.mod_add_mod])
    have hcl := S.edge_drop_cluster ht₀_lt ht₁_lt hxm_u hxm_lt hsin_lt hend_t₁
      (show 1 ≤ m by omega) c hstep_c (fun r _ _ ↦ hall0 (c r))
    have hc0 : c 0 = c (Fin.last m) := Fin.ext (by dsimp [c]; simp)
    have hcr := hcl.2.2.1; rw [hc0, cross3_self, inner_zero_left] at hcr; exact lt_irrefl 0 hcr
  have hkeep_ge2 : 2 ≤ keep.card := by
    by_contra hlt2
    have hcard1 : keep.card = 1 := by have := Finset.card_pos.mpr hkeep_ne; omega
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hi₀_pos : 0 < S.θ i₀ t₁ := by
      have : i₀ ∈ keep := hi₀_eq ▸ Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp this).2
    let c : Fin m → Fin m := fun r ↦ ⟨(i₀.1 + 1 + r.1) % m, Nat.mod_lt _ hm0⟩
    have hstep_c : ∀ r : Fin (m - 1),
        c ⟨r.1 + 1, by omega⟩ = cycNextFin hm0 (c ⟨r.1, by omega⟩) := fun r ↦
      Fin.ext (by dsimp [c, cycNextFin]; rw [Nat.mod_add_mod, ← add_assoc])
    have hzero_c : ∀ r : Fin (m - 1), S.θ (c ⟨r.1, by omega⟩) t₁ = 0 := fun r ↦ by
      refine le_antisymm ?_ (hθ_nn _)
      by_contra hpos; push Not at hpos
      have hmem : c ⟨r.1, by omega⟩ ∈ keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      rw [hi₀_eq, Finset.mem_singleton] at hmem
      have hval := congrArg Fin.val hmem; dsimp [c] at hval
      have hr_lt := r.2; have hi_lt := i₀.2
      by_cases hltm : i₀.1 + 1 + r.1 < m
      · rw [Nat.mod_eq_of_lt hltm] at hval; omega
      · rw [show i₀.1 + 1 + r.1 = (i₀.1 + 1 + r.1 - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hv_walk : ∀ d : ℕ, (hd : d ≤ m - 1) →
        S.vtx (c ⟨d, by omega⟩) t₁ = S.vtx (cycNextFin hm0 i₀) t₁ := by
      intro d; induction d with
      | zero => intro _; congr 1
      | succ d ihd =>
        intro hd
        have he := hend_t₁ (c ⟨d, by omega⟩)
        dsimp [ConvexCapState.arc, ConvexCapState.vtx] at he
        rw [hzero_c ⟨d, by omega⟩, (bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs _)
          ht₁_nn ht₁_lt (hsin_lt _).le 0).1, ← hstep_c ⟨d, by omega⟩] at he
        exact he.symm.trans (ihd (by omega))
    have hc_last : c ⟨m - 1, by omega⟩ = i₀ := Fin.ext (by
      dsimp [c]; rw [show i₀.1 + 1 + (m - 1) = i₀.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i₀.2])
    have hv_eq : S.vtx i₀ t₁ = S.vtx (cycNextFin hm0 i₀) t₁ := hc_last ▸ hv_walk (m - 1) le_rfl
    have hne := bfArcPt_ne_zero_of_Ioo (S.hn_unit _) (S.hn_unit _) (S.hpairs i₀) ht₁_nn ht₁_lt
      (hsin_lt i₀).le hi₀_pos (by linarith [hθ_lt_pi i₀])
    exact hne ((hend_t₁ i₀).trans hv_eq.symm)
  set m' := keep.card
  have hm'0 : 0 < m' := by omega
  let idx : Fin m' ↪o Fin m := keep.orderEmbOfFin rfl
  have hidx_mem : ∀ j : Fin m', idx j ∈ keep := fun j ↦ keep.orderEmbOfFin_mem rfl j
  have hidx_pos : ∀ j : Fin m', 0 < S.θ (idx j) t₁ := fun j ↦ (Finset.mem_filter.mp (hidx_mem j)).2
  let gap : Fin m' → ℕ := fun j ↦
    if j.1 = 0 then (idx j).1 + m - (idx (cycPrevFin hm'0 j)).1
    else (idx j).1 - (idx (cycPrevFin hm'0 j)).1
  have hgap_spec : ∀ j : Fin m', 1 ≤ gap j ∧ gap j < m ∧
      ((idx (cycPrevFin hm'0 j)).1 + gap j) % m = (idx j).1 := by
    intro j
    have hj_lt := j.2; have h1 := (idx j).2; have h2 := (idx (cycPrevFin hm'0 j)).2
    by_cases hj0 : j.1 = 0
    · have hp : cycPrevFin hm'0 j = ⟨m' - 1, by omega⟩ := Fin.ext (by
        dsimp [cycPrevFin]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)])
      have hlt_idx : (idx j).1 < (idx (cycPrevFin hm'0 j)).1 := by
        have hlt_fin : j < cycPrevFin hm'0 j := by rw [hp]; exact Fin.mk_lt_mk.mpr (by omega)
        exact idx.strictMono hlt_fin
      simp only [gap, hj0, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (idx (cycPrevFin hm'0 j)).1 + ((idx j).1 + m - (idx (cycPrevFin hm'0 j)).1) =
        (idx j).1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · have hp : cycPrevFin hm'0 j = ⟨j.1 - 1, by omega⟩ := Fin.ext (by
        dsimp [cycPrevFin]; rw [show j.1 + m' - 1 = (j.1 - 1) + m' by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      have hlt_idx : (idx (cycPrevFin hm'0 j)).1 < (idx j).1 := by
        have hlt_fin : cycPrevFin hm'0 j < j := by rw [hp]; exact Fin.mk_lt_mk.mpr (by omega)
        exact idx.strictMono hlt_fin
      simp only [gap, hj0, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (idx (cycPrevFin hm'0 j)).1 + ((idx j).1 - (idx (cycPrevFin hm'0 j)).1) =
        (idx j).1 by omega, Nat.mod_eq_of_lt h1]
  let chain : ∀ j : Fin m', Fin (gap j + 1) → Fin m := fun j r ↦
    ⟨((idx (cycPrevFin hm'0 j)).1 + r.1) % m, Nat.mod_lt _ hm0⟩
  have hchain_0 : ∀ j, chain j 0 = idx (cycPrevFin hm'0 j) := fun j ↦
    Fin.ext (by dsimp [chain]; exact Nat.mod_eq_of_lt (idx _).2)
  have hchain_last : ∀ j, chain j (Fin.last (gap j)) = idx j := fun j ↦
    Fin.ext (by dsimp [chain]; exact (hgap_spec j).2.2)
  have hchain_step : ∀ j (r : Fin (gap j)),
      chain j r.succ = cycNextFin hm0 (chain j r.castSucc) := fun j r ↦
    Fin.ext (by dsimp [chain, cycNextFin]; rw [Nat.mod_add_mod, add_assoc])
  have hchain_mid_zero : ∀ j (r : Fin (gap j + 1)), 1 ≤ r.1 → r.1 < gap j →
      S.θ (chain j r) t₁ = 0 := by
    intro j r hr1 hrg
    refine le_antisymm ?_ (hθ_nn _)
    by_contra hpos; push Not at hpos
    have hmem : chain j r ∈ keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    have hrange : Set.range idx = (keep : Set (Fin m)) := Finset.range_orderEmbOfFin keep rfl
    have hmem' : chain j r ∈ Set.range idx := hrange ▸ hmem
    obtain ⟨l, hl⟩ := hmem'
    have hval := congrArg Fin.val hl; dsimp [chain] at hval
    have hj_lt := j.2; have hl_lt := l.2
    have h1 := (idx j).2; have h2 := (idx (cycPrevFin hm'0 j)).2
    by_cases hj0 : j.1 = 0
    · have hp : cycPrevFin hm'0 j = ⟨m' - 1, by omega⟩ := Fin.ext (by
        dsimp [cycPrevFin]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)])
      have hgap0 : gap j = (idx j).1 + m - (idx (cycPrevFin hm'0 j)).1 := by
        simp only [gap, hj0, ↓reduceIte]
      have hle_j : j ≤ l := Fin.le_iff_val_le_val.mpr (by omega)
      have hle_p : l ≤ cycPrevFin hm'0 j := Fin.le_iff_val_le_val.mpr (by rw [hp]; dsimp; omega)
      have hidx_ge : (idx j).1 ≤ (idx l).1 := idx.monotone hle_j
      have hidx_le : (idx l).1 ≤ (idx (cycPrevFin hm'0 j)).1 := idx.monotone hle_p
      by_cases hltm : (idx (cycPrevFin hm'0 j)).1 + r.1 < m
      · rw [Nat.mod_eq_of_lt hltm] at hval; omega
      · rw [show (idx (cycPrevFin hm'0 j)).1 + r.1 =
          ((idx (cycPrevFin hm'0 j)).1 + r.1 - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have hp : cycPrevFin hm'0 j = ⟨j.1 - 1, by omega⟩ := Fin.ext (by
        dsimp [cycPrevFin]; rw [show j.1 + m' - 1 = (j.1 - 1) + m' by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      have hgapj : gap j = (idx j).1 - (idx (cycPrevFin hm'0 j)).1 := by
        simp only [gap, hj0, ↓reduceIte]
      have hlt_idx : (idx (cycPrevFin hm'0 j)).1 < (idx j).1 :=
        idx.strictMono (by rw [hp]; exact Fin.mk_lt_mk.mpr (by omega))
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      have hlt_v1 : idx (cycPrevFin hm'0 j) < idx l := Fin.lt_def.mpr (by omega)
      have hlt_v2 : idx l < idx j := Fin.lt_def.mpr (by omega)
      have hv1 : (cycPrevFin hm'0 j).1 < l.1 := idx.lt_iff_lt.mp hlt_v1
      have hv2 : l.1 < j.1 := idx.lt_iff_lt.mp hlt_v2
      rw [hp] at hv1; dsimp at hv1; omega
  have hcl : ∀ j : Fin m',
      (∀ r : Fin (gap j + 1), 1 ≤ r.1 → S.vtx (chain j r) t₁ = S.vtx (idx j) t₁) ∧
      (∀ r : Fin (gap j + 1), ⟪S.vtx (idx j) t₁, S.n (chain j r)⟫ = Real.sin t₁) ∧
      |⟪S.n (idx (cycPrevFin hm'0 j)), S.n (idx j)⟫| < 1 ∧
      Real.sin t₁ < Real.cos (Real.arccos ⟪S.n (idx (cycPrevFin hm'0 j)), S.n (idx j)⟫ / 2) ∧
      bfVertexVec (S.n (idx (cycPrevFin hm'0 j))) (S.n (idx j)) t₁ = S.vtx (idx j) t₁ ∧
      bfPsi (Real.arccos ⟪S.n (idx (cycPrevFin hm'0 j)), S.n (idx j)⟫) t₁ =
        ∑ r : Fin (gap j), bfPsi (S.ψ₀ (chain j r.succ)) t₁ := by
    intro j
    have h := S.edge_drop_cluster ht₀_lt ht₁_lt hxm_u hxm_lt hsin_lt hend_t₁
      (hgap_spec j).1 (chain j) (hchain_step j) (hchain_mid_zero j)
    rw [hchain_0 j, hchain_last j] at h
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  let n' : Fin m' → Euc 3 := fun j ↦ S.n (idx j)
  let ψ' : Fin m' → ℝ := fun j ↦ Real.arccos ⟪n' (cycPrevFin hm'0 j), n' j⟫
  let θ₀' : Fin m' → ℝ := fun j ↦ S.θ (idx j) t₁ + bfBeta (ψ' j) t₁ +
    bfBeta (ψ' (cycNextFin hm'0 j)) t₁
  have hθ'_eq : ∀ j, θ₀' j - bfBeta (Real.arccos ⟪n' (cycPrevFin hm'0 j), n' j⟫) t₁ -
      bfBeta (Real.arccos ⟪n' j, n' (cycNextFin hm'0 j)⟫) t₁ = S.θ (idx j) t₁ := fun j ↦ by
    dsimp [θ₀', ψ']; rw [(cycNextFin_cycPrevFin hm'0 j).2]; ring
  have harc'_eq : ∀ j α, bfArcPt (n' (cycPrevFin hm'0 j)) (n' j) t₁ α = S.arc (idx j) t₁ α := by
    intro j α; dsimp [bfArcPt, ConvexCapState.arc, n']; rw [(hcl j).2.2.2.2.1]; rfl
  let S' : ConvexCapState m' :=
    { hm := hkeep_ge2
      t₀ := t₁
      ht₀_nn := ht₁_nn
      ht₀_lt := ht₁_lt
      n := n'
      hn_unit := fun j ↦ S.hn_unit (idx j)
      hn_inj := S.hn_inj.comp idx.injective
      hpairs := fun j ↦ (hcl j).2.2.1
      hsin0 := fun j ↦ (hcl j).2.2.2.1
      θ₀ := θ₀'
      hθ_pos := fun j ↦ by rw [hθ'_eq j]; exact hidx_pos j
      hθ_lt_pi := fun j ↦ by rw [hθ'_eq j]; exact hθ_lt_pi (idx j)
      harc_end := fun j ↦ by
        rw [hθ'_eq j, harc'_eq j]
        have he := hend_t₁ (idx j)
        have h1 : cycNextFin hm0 (idx j) = chain (cycNextFin hm'0 j) ⟨1, by
            have := (hgap_spec (cycNextFin hm'0 j)).1; omega⟩ := by
          apply Fin.ext; dsimp [chain]
          rw [(cycNextFin_cycPrevFin hm'0 j).2]; rfl
        have hv1 : S.vtx (cycNextFin hm0 (idx j)) t₁ = S.vtx (idx (cycNextFin hm'0 j)) t₁ := by
          rw [h1]; exact (hcl (cycNextFin hm'0 j)).1 _ le_rfl
        have hv2 : bfVertexVec (n' j) (n' (cycNextFin hm'0 j)) t₁ =
            S.vtx (idx (cycNextFin hm'0 j)) t₁ := by
          have := (hcl (cycNextFin hm'0 j)).2.2.2.2.1
          rwa [(cycNextFin_cycPrevFin hm'0 j).2] at this
        rw [he, hv1, ← hv2]
      hvert_strict := fun j l hlp hlj ↦ by
        rw [(hcl j).2.2.2.2.1]
        refine lt_of_le_of_ne (hv_ge (idx j) (idx l)) fun heq ↦ ?_
        set a := idx (cycPrevFin hm'0 j)
        set b := idx j
        have hka : S.n (idx l) ≠ S.n a := fun h ↦ hlp (idx.injective (S.hn_inj h))
        have hkb : S.n (idx l) ≠ S.n b := fun h ↦ hlj (idx.injective (S.hn_inj h))
        have hend_a : S.arc a t₁ (S.θ a t₁) = bfVertexVec (S.n a) (S.n b) t₁ := by
          rw [hend_t₁ a, (hcl j).2.2.2.2.1]
          have h1 : cycNextFin hm0 a = chain j ⟨1, by have := (hgap_spec j).1; omega⟩ :=
            Fin.ext (by dsimp [chain, cycNextFin, a])
          rw [h1]; exact (hcl j).1 _ le_rfl
        have hge_b : ∀ α ∈ Set.Icc (0 : ℝ) (S.θ b t₁),
            Real.sin t₁ ≤ ⟪bfArcPt (S.n a) (S.n b) t₁ α, S.n (idx l)⟫ := fun α hα ↦ by
          have : bfArcPt (S.n a) (S.n b) t₁ α = S.arc b t₁ α := harc'_eq j α
          rw [this]; exact ha_ge b (idx l) α hα.1 hα.2
        have hθl_pos : 0 < S.θ (idx l) t₁ := hidx_pos l
        have hy₁_b := bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs (idx l)) ht₁_nn ht₁_lt
          (hsin_lt (idx l)).le 0
        have hy₂_b := bfArcPt_basic (S.hn_unit _) (S.hn_unit _) (S.hpairs (idx l)) ht₁_nn ht₁_lt
          (hsin_lt (idx l)).le (S.θ (idx l) t₁)
        have hy_ne : S.arc (idx l) t₁ 0 ≠ S.arc (idx l) t₁ (S.θ (idx l) t₁) := fun heq_y ↦
          bfArcPt_ne_zero_of_Ioo (S.hn_unit _) (S.hn_unit _) (S.hpairs (idx l)) ht₁_nn ht₁_lt
            (hsin_lt (idx l)).le hθl_pos (by linarith [hθ_lt_pi (idx l)])
            (heq_y.symm.trans hy₁_b.1)
        exact bf_vertex_touch_impossible (S.hn_unit _) (S.hn_unit _) (S.hn_unit _) (S.hn_unit _)
          hka hkb (S.hpairs a) (hcl j).2.2.1 ht₁_nn ht₁_lt (hsin_lt a).le (hcl j).2.2.2.1
          (hidx_pos (cycPrevFin hm'0 j)) (hidx_pos j) hend_a
          (fun α hα ↦ ha_ge a (idx l) α hα.1 hα.2) hge_b
          ((hcl j).2.2.2.2.1.symm ▸ heq.symm) hy₁_b.2.1 hy₂_b.2.1 hy_ne hy₁_b.2.2.1 hy₂_b.2.2.1
          (ha_ge (idx l) a 0 le_rfl hθl_pos.le) (ha_ge (idx l) b 0 le_rfl hθl_pos.le)
          (ha_ge (idx l) a (S.θ (idx l) t₁) hθl_pos.le le_rfl)
          (ha_ge (idx l) b (S.θ (idx l) t₁) hθl_pos.le le_rfl)
          (fun h0 ↦ absurd h0 ht₁_pos.ne')
      harc_strict := fun j l α hlj hα0 hαlt ↦ by
        rw [hθ'_eq j] at hαlt
        rw [harc'_eq j α]
        refine lt_of_le_of_ne (ha_ge (idx j) (idx l) α hα0.le hαlt.le) fun heq ↦ ?_
        exact bf_interior_touch_impossible (S.hn_unit _) (S.hn_unit _) (S.hn_unit _) hxm_u
          (fun h ↦ hlj (idx.injective (S.hn_inj h))) (S.hpairs (idx j)) ht₁_nn ht₁_lt
          (hsin_lt (idx j)).le (hxm_lt (idx j)) (hxm_lt (idx l)) hα0 hαlt
          (fun γ hγ ↦ ha_ge (idx j) (idx l) γ hγ.1 hγ.2) heq.symm
      x_star := x_max
      hx_unit := hxm_u
      hx_strict := fun j ↦ hxm_lt (idx j) }
  have hlen_eq : bfLen S'.hm0 S'.ψ₀ S'.θ₀ S'.t₀ = bfLen S.hm0 S.ψ₀ S.θ₀ t₁ := by
    dsimp [bfLen]
    congr 1
    have h1 : ∑ j : Fin m', (S'.θ₀ j - bfBeta (S'.ψ₀ j) S'.t₀ -
        bfBeta (S'.ψ₀ (cycNextFin S'.hm0 j)) S'.t₀) = ∑ j : Fin m', S.θ (idx j) t₁ :=
      Finset.sum_congr rfl fun j _ ↦ by
        have := hθ'_eq j; simpa [S', ConvexCapState.ψ₀, (cycNextFin_cycPrevFin hm'0 j).2] using this
    have h2 : ∑ j : Fin m', S.θ (idx j) t₁ = ∑ i ∈ keep, S.θ i t₁ := by
      refine Finset.sum_nbij idx (fun j _ ↦ hidx_mem j) (fun _ _ _ _ h ↦ idx.injective h) ?_
        (fun _ _ ↦ rfl)
      intro i hi
      have hrange : Set.range idx = (keep : Set (Fin m)) := Finset.range_orderEmbOfFin keep rfl
      obtain ⟨j, rfl⟩ := hrange ▸ hi
      exact ⟨j, Finset.mem_univ j, rfl⟩
    have h3 : ∑ i ∈ keep, S.θ i t₁ = ∑ i : Fin m, S.θ i t₁ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
      refine le_antisymm ?_ (hθ_nn i)
      by_contra hpos; push Not at hpos
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    rw [h1, h2, h3]; rfl
  have hpsi_sum_eq : ∑ j : Fin m', bfPsi (S'.ψ₀ j) S'.t₀ = ∑ i : Fin m, bfPsi (S.ψ₀ i) t₁ := by
    have hlhs : ∑ j : Fin m', bfPsi (S'.ψ₀ j) S'.t₀ =
        ∑ p : Σ j : Fin m', Fin (gap j), bfPsi (S.ψ₀ (chain p.1 p.2.succ)) t₁ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ (hcl j).2.2.2.2.2
    rw [hlhs]
    let f : (Σ j : Fin m', Fin (gap j)) → Fin m := fun p ↦ chain p.1 p.2.succ
    have hf_surj : Function.Surjective f := by
      intro i
      by_cases hi_ge : (idx ⟨m' - 1, by omega⟩).1 < i.1 ∨ i.1 ≤ (idx ⟨0, hm'0⟩).1
      · let j0 : Fin m' := ⟨0, hm'0⟩
        have hj0_eq : j0 = ⟨0, hm'0⟩ := rfl
        have hp0 : cycPrevFin hm'0 j0 = ⟨m' - 1, by omega⟩ := Fin.ext (by
          dsimp [cycPrevFin, j0]; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
        have hgap0 : gap j0 = (idx j0).1 + m - (idx (cycPrevFin hm'0 j0)).1 := by
          simp only [gap, j0, ↓reduceIte]
        have hlt_i := i.2; have h1 := (idx j0).2; have h2 := (idx (cycPrevFin hm'0 j0)).2
        rcases hi_ge with hgt | hle
        · refine ⟨⟨j0, ⟨i.1 - (idx (cycPrevFin hm'0 j0)).1 - 1, by rw [hp0] at *; omega⟩⟩, ?_⟩
          apply Fin.ext; dsimp [f, chain]; rw [hp0] at *
          rw [show (idx ⟨m' - 1, by omega⟩).1 + (i.1 - (idx ⟨m' - 1, by omega⟩).1 - 1 + 1) =
            i.1 by omega, Nat.mod_eq_of_lt hlt_i]
        · refine ⟨⟨j0, ⟨i.1 + m - (idx (cycPrevFin hm'0 j0)).1 - 1, by
              rw [hp0, hj0_eq] at *; omega⟩⟩, ?_⟩
          apply Fin.ext; dsimp [f, chain]; rw [hp0] at *
          rw [show (idx ⟨m' - 1, by omega⟩).1 + (i.1 + m - (idx ⟨m' - 1, by omega⟩).1 - 1 + 1) =
            i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_i]
      · push Not at hi_ge
        let S_ge : Finset (Fin m') := Finset.univ.filter (fun j ↦ i.1 ≤ (idx j).1)
        have hS_ne : S_ge.Nonempty := ⟨⟨m' - 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi_ge.1⟩⟩
        set j := S_ge.min' hS_ne
        have hj_ge : i.1 ≤ (idx j).1 := (Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ne)).2
        have hj_ne0 : j.1 ≠ 0 := by
          intro h0; have : j = ⟨0, hm'0⟩ := Fin.ext h0; rw [this] at hj_ge; omega
        have hpj : cycPrevFin hm'0 j = ⟨j.1 - 1, by omega⟩ := Fin.ext (by
          dsimp [cycPrevFin]; rw [show j.1 + m' - 1 = (j.1 - 1) + m' by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)])
        have hpj_lt : (idx (cycPrevFin hm'0 j)).1 < i.1 := by
          by_contra hge; push Not at hge
          have hmem : cycPrevFin hm'0 j ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hle := Finset.min'_le S_ge _ hmem
          have hval : j.1 ≤ (cycPrevFin hm'0 j).1 := hle
          rw [hpj] at hval; dsimp at hval; omega
        have hgapj : gap j = (idx j).1 - (idx (cycPrevFin hm'0 j)).1 := by
          simp only [gap, hj_ne0, ↓reduceIte]
        refine ⟨⟨j, ⟨i.1 - (idx (cycPrevFin hm'0 j)).1 - 1, by omega⟩⟩, ?_⟩
        apply Fin.ext; dsimp [f, chain]
        rw [show (idx (cycPrevFin hm'0 j)).1 + (i.1 - (idx (cycPrevFin hm'0 j)).1 - 1 + 1) =
          i.1 by omega, Nat.mod_eq_of_lt i.2]
    have hcard_eq : Fintype.card (Σ j : Fin m', Fin (gap j)) = Fintype.card (Fin m) := by
      rw [Fintype.card_sigma, Fintype.card_fin]
      simp only [Fintype.card_fin]
      have htel : ∀ k : ℕ, (hk : k < m') →
          ∑ j ∈ Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ k), gap j =
            (idx ⟨k, hk⟩).1 - (idx ⟨0, hm'0⟩).1 := by
        intro k; induction k with
        | zero =>
          intro _; have : Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ 0) = ∅ := by
            ext j; simp; omega
          rw [this, Finset.sum_empty, Nat.sub_self]
        | succ k ihk =>
          intro hk
          let jk : Fin m' := ⟨k + 1, hk⟩
          have hjk_eq : jk = ⟨k + 1, hk⟩ := rfl
          have hfilt : Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ k + 1) =
              insert jk (Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jk]; omega
          have hnot : jk ∉ Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
            simp [jk]
          have hpk : cycPrevFin hm'0 jk = ⟨k, by omega⟩ := Fin.ext (by
            dsimp [cycPrevFin, jk]; rw [show k + 1 + m' - 1 = k + m' by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)])
          have hgk : gap jk = (idx jk).1 - (idx ⟨k, by omega⟩).1 := by
            dsimp [gap, jk]; rw [hpk]
          have hmono1 : (idx ⟨0, hm'0⟩).1 ≤ (idx ⟨k, by omega⟩).1 :=
            idx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
          have hmono2 : (idx ⟨k, by omega⟩).1 ≤ (idx jk).1 :=
            idx.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
          rw [hfilt, Finset.sum_insert hnot, ihk (by omega), hgk, ← hjk_eq]; omega
      have hall : (Finset.univ : Finset (Fin m')) =
          insert ⟨0, hm'0⟩ (Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ m' - 1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff]; have := j.2; omega
      have h0not : (⟨0, hm'0⟩ : Fin m') ∉
          Finset.univ.filter (fun j : Fin m' ↦ 1 ≤ j.1 ∧ j.1 ≤ m' - 1) := by simp
      have hp0 : cycPrevFin hm'0 ⟨0, hm'0⟩ = ⟨m' - 1, by omega⟩ := Fin.ext (by
        dsimp [cycPrevFin]; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
      have hg0 : gap ⟨0, hm'0⟩ = (idx ⟨0, hm'0⟩).1 + m - (idx ⟨m' - 1, by omega⟩).1 := by
        dsimp [gap]; rw [hp0]
      have hle_ends : (idx ⟨0, hm'0⟩).1 ≤ (idx ⟨m' - 1, by omega⟩).1 :=
        idx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hlt_m : (idx ⟨m' - 1, by omega⟩).1 < m := (idx ⟨m' - 1, by omega⟩).2
      rw [hall, Finset.sum_insert h0not, htel (m' - 1) (by omega), hg0]; omega
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf_surj, hcard_eq⟩
    exact Fintype.sum_bijective f hf_bij _ _ (fun _ ↦ rfl)
  have hdef_eq : bfDeficit S'.hm0 S'.ψ₀ S'.θ₀ S'.t₀ = bfDeficit S.hm0 S.ψ₀ S.θ₀ t₁ := by
    dsimp [bfDeficit, bfArea]; rw [hlen_eq, hpsi_sum_eq]
  exact ⟨m', hkeep_lt, S', hdef_eq⟩

-- tier: T1
/-- **Bol–Fiala Nonnegativity for Any `ConvexCapState m` (`m ≥ 2`)**, proved by strong induction on
the number of active caps `m`. -/
theorem ConvexCapState.deficit_nonneg : ∀ (m : ℕ) (S : ConvexCapState m),
    0 ≤ bfDeficit S.hm0 S.ψ₀ S.θ₀ S.t₀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S
    by_cases hm2 : m = 2
    · exact S.deficit_nonneg_of_eq_two hm2
    · have hm3 : 3 ≤ m := by have := S.hm; omega
      obtain ⟨r_in, x_max, ht₀_lt_r, hr_lt, hxm_u, hxm_in, hxm_uniq, hcos_ge⟩ := S.exists_inradius
      have hcos_pos : ∀ t ∈ Set.Icc S.t₀ r_in, 0 < Real.cos t := fun t ht ↦
        Real.cos_pos_of_mem_Ioo ⟨by linarith [S.ht₀_nn, ht.1, Real.pi_pos],
          lt_of_le_of_lt ht.2 hr_lt⟩
      have hcont_tan : ContinuousOn Real.tan (Set.Icc S.t₀ r_in) :=
        fun t ht ↦ (Real.continuousAt_tan.mpr (hcos_pos t ht).ne').continuousWithinAt
      have hcont_θ : ∀ i, ContinuousOn (S.θ i) (Set.Icc S.t₀ r_in) := fun i ↦
        (continuousOn_const.sub (Real.continuous_arcsin.comp_continuousOn
          (hcont_tan.mul continuousOn_const))).sub
          (Real.continuous_arcsin.comp_continuousOn (hcont_tan.mul continuousOn_const))
      let Z : Set ℝ := insert r_in {t ∈ Set.Icc S.t₀ r_in | ∃ i : Fin m, S.θ i t ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨r_in, Or.inl rfl⟩
      have hZ_bdd : BddBelow Z := ⟨S.t₀, fun t ht ↦ by
        rcases ht with rfl | ht'
        · exact ht₀_lt_r.le
        · exact ht'.1.1⟩
      have hZ_closed : IsClosed Z := by
        have hfin : {t ∈ Set.Icc S.t₀ r_in | ∃ i : Fin m, S.θ i t ≤ 0} =
            ⋃ i : Fin m, (Set.Icc S.t₀ r_in ∩ S.θ i ⁻¹' Set.Iic 0) := by
          ext t; simp [and_comm]
        rw [show Z = {r_in} ∪ {t ∈ Set.Icc S.t₀ r_in | ∃ i : Fin m, S.θ i t ≤ 0} from rfl, hfin]
        refine isClosed_singleton.union (isClosed_iUnion_of_finite fun i ↦ ?_)
        exact (hcont_θ i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set t₁ := sInf Z
      have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have ht₁_le_r : t₁ ≤ r_in := csInf_le hZ_bdd (Or.inl rfl)
      have ht₀_le_t₁ : S.t₀ ≤ t₁ := le_csInf hZ_ne fun t ht ↦ by
        rcases ht with rfl | ht'
        · exact ht₀_lt_r.le
        · exact ht'.1.1
      have ht₀_lt_t₁ : S.t₀ < t₁ := by
        refine lt_of_le_of_ne ht₀_le_t₁ fun h0 ↦ ?_
        rw [← h0] at ht₁_mem
        rcases ht₁_mem with heq | ⟨_, i, hi⟩
        · linarith
        · have hpos := S.hθ_pos i
          dsimp [ConvexCapState.θ] at hi; rw [S.ψ₀_next_eq] at hi
          dsimp [ConvexCapState.ψ₀] at hi; linarith
      have hθ_pos_Ico : ∀ t ∈ Set.Ico S.t₀ t₁, ∀ i, 0 < S.θ i t := fun t ht i ↦ by
        by_contra hle; push Not at hle
        have hmem : t ∈ Z := Or.inr ⟨⟨ht.1, ht.2.le.trans ht₁_le_r⟩, i, hle⟩
        exact (not_le_of_gt ht.2) (csInf_le hZ_bdd hmem)
      have hθ_nn_Icc : ∀ t ∈ Set.Icc S.t₀ t₁, ∀ i, 0 ≤ S.θ i t := fun t ht i ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have htend : Filter.Tendsto (S.θ i) (nhdsWithin t₁ (Set.Ioo S.t₀ t₁)) (nhds (S.θ i t₁)) :=
            (hcont_θ i t₁ ⟨ht₀_lt_t₁.le, ht₁_le_r⟩).mono_left
              (nhdsWithin_mono t₁ fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_le_r⟩)
          have hne_f : (nhdsWithin t₁ (Set.Ioo S.t₀ t₁)).NeBot :=
            (nhdsWithin_Ioo_eq_nhdsLT ht₀_lt_t₁).symm ▸ inferInstance
          exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
            (hθ_pos_Ico s ⟨hs.1.le, hs.2⟩ i).le)
        · exact (hθ_pos_Ico t ⟨ht.1, hlt⟩ i).le
      obtain ⟨_, _, hv_ge, ha_ge⟩ := S.clopen_strict_on_Ico hm3 ht₀_lt_t₁ ht₁_le_r hr_lt hxm_u
        hxm_in hcos_ge hθ_pos_Ico hθ_nn_Icc
      rcases eq_or_lt_of_le ht₁_le_r with heq_r | ht₁_lt_r
      · exact S.deficit_nonneg_of_eq_inradius (heq_r ▸ ht₀_lt_t₁) hr_lt hxm_u hxm_uniq hcos_ge
          (heq_r ▸ hθ_nn_Icc) (heq_r ▸ hv_ge) (heq_r ▸ ha_ge)
      · have hdrop : ∃ i_drop, S.θ i_drop t₁ = 0 := by
          rcases ht₁_mem with heq | ⟨_, i, hi⟩
          · linarith
          · exact ⟨i, le_antisymm hi (hθ_nn_Icc t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩ i)⟩
        obtain ⟨m', hm'_lt, S', hdef_eq⟩ := S.reduce_at_edge_drop hm3 ht₀_lt_t₁ ht₁_lt_r hr_lt
          hxm_u hxm_in hcos_ge (hθ_nn_Icc t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩) hdrop hv_ge ha_ge
        have hF'_nn : 0 ≤ bfDeficit S'.hm0 S'.ψ₀ S'.θ₀ S'.t₀ := ih m' hm'_lt S'
        have hL_nn : ∀ t ∈ Set.Icc S.t₀ t₁, 0 ≤ bfLen S.hm0 S.ψ₀ S.θ₀ t := fun t ht ↦ by
          dsimp [bfLen]
          exact mul_nonneg (hcos_pos t ⟨ht.1, ht.2.trans ht₁_le_r⟩).le
            (Finset.sum_nonneg fun i _ ↦ hθ_nn_Icc t ht i)
        have hsin_le : ∀ i, Real.sin t₁ ≤ Real.cos (S.ψ₀ i / 2) := fun i ↦
          (Real.monotoneOn_sin ⟨by linarith [S.ht₀_nn, ht₀_lt_t₁, Real.pi_pos],
              (ht₁_lt_r.trans hr_lt).le⟩ ⟨by linarith [S.ht₀_nn, ht₀_lt_r, Real.pi_pos], hr_lt.le⟩
            ht₁_le_r).trans (hcos_ge i)
        have hstep := bol_fiala_step_antitone S.hm S.ht₀_nn ht₀_lt_t₁.le (ht₁_lt_r.trans hr_lt)
          S.ψ₀ S.θ₀ (fun i ↦ (S.ψ₀_Ioo i).1) (fun i ↦ (S.ψ₀_Ioo i).2) hsin_le hL_nn
        linarith

/-- Spherical perimeter `∑ arccos ⟪v i, v (i + 1)⟫` of a `ConvexHemiSpherePoly m`. -/
def ConvexHemiSpherePoly.perimeter {m : ℕ} (P : ConvexHemiSpherePoly m) : ℝ :=
  ∑ i : Fin m, Real.arccos ⟪(P.v i).coeEuc, (P.v (cycNextFin P.hm_pos i)).coeEuc⟫

-- tier: T1
/-- **Spherical Isoperimetric Inequality for Convex Hemispherical Polygons**: for any strictly
convex spherical `m`-gon `P` (`m ≥ 3`) lying in an open hemisphere,
`A * (4π - A) ≤ L^2`, where `A = Area(P.openInterior)` and `L = P.perimeter`. -/
theorem ConvexHemiSpherePoly.isoperimetric {m : ℕ} (P : ConvexHemiSpherePoly m) :
    let A := (roundSphereMeasure 2 (0 : Euc 3) 1 P.openInterior).toReal
    let L := P.perimeter
    A * (4 * Real.pi - A) ≤ L ^ 2 := by
  have hm0 : 0 < m := P.hm_pos
  have hm3 : 3 ≤ m := P.hm
  have hm2 : 2 ≤ m := by omega
  have hn_inj : Function.Injective P.inwardNormal := by
    intro i k heq
    by_contra hne
    have hci := P.cross_pos_and_unit i
    have hck := P.cross_pos_and_unit k
    by_cases hkn : k = cycNextFin hm0 i
    · have hnn_ne1 : cycNextFin hm0 k ≠ i := by
        intro h; have hval := congrArg Fin.val h; have hval2 := congrArg Fin.val hkn
        dsimp [cycNextFin] at hval hval2; have hi := i.2; have hk := k.2
        have h1 : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [show i.1 + 1 = m by omega, Nat.mod_self]
        have h2 : (k.1 + 1) % m = if k.1 + 1 < m then k.1 + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [show k.1 + 1 = m by omega, Nat.mod_self]
        rw [h1] at hval2; rw [h2] at hval; split_ifs at hval hval2 <;> omega
      have hnn_ne2 : cycNextFin hm0 k ≠ cycNextFin hm0 i := by
        rw [← hkn]; intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin] at hval
        have hk := k.2
        by_cases hlt : k.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show k.1 + 1 = m by omega, Nat.mod_self] at hval; omega
      have hpos := hci.2.2.2.2 (cycNextFin hm0 k) hnn_ne1 hnn_ne2
      rw [heq, hck.2.2.2.1] at hpos; exact lt_irrefl 0 hpos
    · have hpos := hci.2.2.2.2 k (Ne.symm hne) hkn
      rw [heq, hck.2.2.1] at hpos; exact lt_irrefl 0 hpos
  have hv_bf0 : ∀ i : Fin m,
      bfVertexVec (P.inwardNormal (cycPrevFin hm0 i)) (P.inwardNormal i) 0 = (P.v i).coeEuc := by
    intro i
    set ip := cycPrevFin hm0 i
    set inxt := cycNextFin hm0 i
    have hip_nxt : cycNextFin hm0 ip = i := (cycNextFin_cycPrevFin hm0 i).1
    have hcp := P.cross_pos_and_unit ip
    have hci := P.cross_pos_and_unit i
    have hlt := P.pair_inner_lt_one i
    have hsin0 : Real.sin 0 ≤ Real.cos (Real.arccos ⟪P.inwardNormal ip, P.inwardNormal i⟫ / 2) := by
      rw [Real.sin_zero]; exact (arccos_half_identities hlt).2.2.2.1.le
    have h0p : ⟪(P.v i).coeEuc, P.inwardNormal ip⟫ = Real.sin 0 := by
      rw [Real.sin_zero, ← hip_nxt]; exact hcp.2.2.2.1
    have h0i : ⟪(P.v i).coeEuc, P.inwardNormal i⟫ = Real.sin 0 := by
      rw [Real.sin_zero]; exact hci.2.2.1
    have hcr_pos : 0 ≤ ⟪cross3 (P.inwardNormal ip) (P.inwardNormal i), (P.v i).coeEuc⟫ := by
      have hinxt_ne1 : inxt ≠ ip := by
        intro h; have hval := congrArg Fin.val h; dsimp [inxt, ip, cycNextFin, cycPrevFin] at hval
        have hi := i.2
        have h1 : (i.1 + 1) % m = if i.1 + 1 < m then i.1 + 1 else 0 := by
          split_ifs with hlt'; exact Nat.mod_eq_of_lt hlt'
          rw [show i.1 + 1 = m by omega, Nat.mod_self]
        have h2 : (i.1 + m - 1) % m = if i.1 = 0 then m - 1 else i.1 - 1 := by
          split_ifs with h0'; rw [h0', zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hval; split_ifs at hval <;> omega
      have hinxt_ne2 : inxt ≠ i := by
        intro h; have hval := congrArg Fin.val h; dsimp [inxt, cycNextFin] at hval; have hi := i.2
        by_cases hlt' : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hval; omega
      have hdet := hcp.2.2.2.2 inxt hinxt_ne1 (hip_nxt.symm ▸ hinxt_ne2)
      set c := cross3 (P.v i).coeEuc (P.v inxt).coeEuc
      have hcr : cross3 (P.inwardNormal ip) (P.inwardNormal i) =
          (‖c‖⁻¹ * ⟪(P.v inxt).coeEuc, P.inwardNormal ip⟫) • (P.v i).coeEuc := by
        change cross3 (P.inwardNormal ip) (‖c‖⁻¹ • c) = _
        rw [cross3_smul_right, show c = cross3 (P.v i).coeEuc (P.v inxt).coeEuc from rfl,
          cross3_cross3, real_inner_comm (P.v inxt).coeEuc (P.inwardNormal ip)]
        have h0' : ⟪P.inwardNormal ip, (P.v i).coeEuc⟫ = 0 := by
          rw [real_inner_comm]; exact h0p.trans Real.sin_zero
        rw [h0', zero_smul, sub_zero, smul_smul]
      rw [hcr, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_coeEuc_unitSphere, one_pow,
        mul_one]
      exact (mul_pos (inv_pos.mpr hci.1) hdet).le
    exact ((bfVertexVec_spec hcp.2.1 hci.2.1 hlt le_rfl (by linarith [Real.pi_pos]) hsin0).2.2.2.2
      (P.v i).coeEuc (norm_coeEuc_unitSphere _) h0p h0i hcr_pos).symm
  let θ₀ : Fin m → ℝ := fun i ↦ Real.arccos ⟪(P.v i).coeEuc, (P.v (cycNextFin hm0 i)).coeEuc⟫
  have hθ₀_Ioo : ∀ i : Fin m, 0 < θ₀ i ∧ θ₀ i < Real.pi := fun i ↦ by
    have hci := P.cross_pos_and_unit i
    have hsq : 0 < 1 - ⟪(P.v i).coeEuc, (P.v (cycNextFin hm0 i)).coeEuc⟫ ^ 2 := by
      have h1 := norm_cross3_sq (P.v i).coeEuc (P.v (cycNextFin hm0 i)).coeEuc
      rw [norm_coeEuc_unitSphere, norm_coeEuc_unitSphere] at h1
      have hp : 0 < ‖cross3 (P.v i).coeEuc (P.v (cycNextFin hm0 i)).coeEuc‖ ^ 2 := pow_pos hci.1 2
      linarith
    have hlt1 : |⟪(P.v i).coeEuc, (P.v (cycNextFin hm0 i)).coeEuc⟫| < 1 :=
      abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    exact ⟨Real.arccos_pos.mpr (abs_lt.mp hlt1).2, Real.arccos_lt_pi.mpr (abs_lt.mp hlt1).1⟩
  have harc_formula : ∀ (i : Fin m) (α : ℝ),
      bfArcPt (P.inwardNormal (cycPrevFin hm0 i)) (P.inwardNormal i) 0 α =
        (Real.sin (θ₀ i - α) / Real.sin (θ₀ i)) • (P.v i).coeEuc +
          (Real.sin α / Real.sin (θ₀ i)) • (P.v (cycNextFin hm0 i)).coeEuc := by
    intro i α
    have hci := P.cross_pos_and_unit i
    set v_i := (P.v i).coeEuc
    set v_n := (P.v (cycNextFin hm0 i)).coeEuc
    have hsin_θ : 0 < Real.sin (θ₀ i) :=
      Real.sin_pos_of_pos_of_lt_pi (hθ₀_Ioo i).1 (hθ₀_Ioo i).2
    have hcos_θ : Real.cos (θ₀ i) = ⟪v_i, v_n⟫ := by
      have hle : |⟪v_i, v_n⟫| ≤ 1 := by
        calc |⟪v_i, v_n⟫| ≤ ‖v_i‖ * ‖v_n‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, mul_one]
      exact Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hnorm_cr : ‖cross3 v_i v_n‖ = Real.sin (θ₀ i) := by
      have hsq : ‖cross3 v_i v_n‖ ^ 2 = Real.sin (θ₀ i) ^ 2 := by
        rw [norm_cross3_sq, norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, ← hcos_θ]
        have hsc := Real.sin_sq_add_cos_sq (θ₀ i); linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hsin_θ.le).mp hsq
    have hcr_ni_vi : cross3 (P.inwardNormal i) v_i =
        (Real.sin (θ₀ i))⁻¹ • (v_n - Real.cos (θ₀ i) • v_i) := by
      change cross3 (‖cross3 v_i v_n‖⁻¹ • cross3 v_i v_n) v_i = _
      rw [hnorm_cr, cross3_smul_left,
        (cross3_cramer_and_wallJump v_i (cross3 v_i v_n) 0 0).2.2.1,
        cross3_cross3, real_inner_self_eq_norm_sq, norm_coeEuc_unitSphere, one_pow, one_smul,
        hcos_θ, neg_sub]
    dsimp [bfArcPt, rotAround]
    rw [hv_bf0 i, Real.sin_zero, Real.cos_zero, inv_one, one_smul, one_smul, zero_smul, zero_add,
      sub_zero, hcr_ni_vi, smul_smul, smul_sub, smul_smul, Real.sin_sub]
    have hc1 : Real.cos α - Real.sin α * (Real.sin (θ₀ i))⁻¹ * Real.cos (θ₀ i) =
        (Real.sin (θ₀ i) * Real.cos α - Real.cos (θ₀ i) * Real.sin α) / Real.sin (θ₀ i) := by
      field_simp [hsin_θ.ne']
    have hc2 : Real.sin α * (Real.sin (θ₀ i))⁻¹ = Real.sin α / Real.sin (θ₀ i) := by
      rw [div_eq_mul_inv]
    rw [← hc2, ← hc1]; module
  have hβ0 : ∀ ψ, bfBeta ψ 0 = 0 := fun ψ ↦ by dsimp [bfBeta]; simp
  set s_sum : Euc 3 := ∑ i : Fin m, (P.v i).coeEuc
  have hs_pos : 0 < ‖s_sum‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hdot := congrArg (⟪·, P.m₀⟫) h0
    rw [inner_zero_left, sum_inner] at hdot
    have hp : 0 < ∑ i : Fin m, ⟪(P.v i).coeEuc, P.m₀⟫ :=
      Finset.sum_pos (fun i _ ↦ P.hv_hemi i) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    linarith
  let x_star : Euc 3 := ‖s_sum‖⁻¹ • s_sum
  have hx_u : ‖x_star‖ = 1 := by
    dsimp [x_star]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
      inv_mul_cancel₀ hs_pos.ne']
  have hx_strict : ∀ k : Fin m, Real.sin 0 < ⟪x_star, P.inwardNormal k⟫ := by
    intro k; rw [Real.sin_zero]; dsimp [x_star, s_sum]
    rw [real_inner_smul_left, sum_inner]
    refine mul_pos (inv_pos.mpr hs_pos) ?_
    have hck := P.cross_pos_and_unit k
    have hnn : ∀ i : Fin m, 0 ≤ ⟪(P.v i).coeEuc, P.inwardNormal k⟫ := fun i ↦ by
      by_cases h1 : i = k
      · subst h1; exact hck.2.2.1.ge
      · by_cases h2 : i = cycNextFin hm0 k
        · subst h2; exact hck.2.2.2.1.ge
        · exact (hck.2.2.2.2 i h1 h2).le
    have hne_prev : cycPrevFin hm0 k ≠ k ∧ cycPrevFin hm0 k ≠ cycNextFin hm0 k := by
      have hk := k.2
      have h1 : (k.1 + 1) % m = if k.1 + 1 < m then k.1 + 1 else 0 := by
        split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
        rw [show k.1 + 1 = m by omega, Nat.mod_self]
      have h2 : (k.1 + m - 1) % m = if k.1 = 0 then m - 1 else k.1 - 1 := by
        split_ifs with h0; rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [show k.1 + m - 1 = (k.1 - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
        dsimp [cycPrevFin, cycNextFin] at hval
      · rw [h2] at hval; split_ifs at hval <;> omega
      · rw [h1, h2] at hval; split_ifs at hval <;> omega
    exact Finset.sum_pos' (fun i _ ↦ hnn i)
      ⟨cycPrevFin hm0 k, Finset.mem_univ _, hck.2.2.2.2 _ hne_prev.1 hne_prev.2⟩
  let S₀ : ConvexCapState m :=
    { hm := hm2
      t₀ := 0
      ht₀_nn := le_rfl
      ht₀_lt := by linarith [Real.pi_pos]
      n := P.inwardNormal
      hn_unit := fun i ↦ (P.cross_pos_and_unit i).2.1
      hn_inj := hn_inj
      hpairs := fun i ↦ P.pair_inner_lt_one i
      hsin0 := fun i ↦ by
        rw [Real.sin_zero]; exact (arccos_half_identities (P.pair_inner_lt_one i)).2.2.2.1
      θ₀ := θ₀
      hθ_pos := fun i ↦ by rw [hβ0, hβ0, sub_zero, sub_zero]; exact (hθ₀_Ioo i).1
      hθ_lt_pi := fun i ↦ by rw [hβ0, hβ0, sub_zero, sub_zero]; exact (hθ₀_Ioo i).2
      harc_end := fun i ↦ by
        rw [hβ0, hβ0, sub_zero, sub_zero, harc_formula i (θ₀ i), sub_self, Real.sin_zero,
          zero_div, zero_smul, zero_add, div_self
            (Real.sin_pos_of_pos_of_lt_pi (hθ₀_Ioo i).1 (hθ₀_Ioo i).2).ne', one_smul]
        have := hv_bf0 (cycNextFin hm0 i)
        rw [(cycNextFin_cycPrevFin hm0 i).2] at this
        exact this.symm
      hvert_strict := fun i k hk1 hk2 ↦ by
        rw [Real.sin_zero, hv_bf0 i]
        refine (P.cross_pos_and_unit k).2.2.2.2 i hk2.symm ?_
        intro heq; apply hk1
        have := congrArg (cycPrevFin hm0) heq
        rw [(cycNextFin_cycPrevFin hm0 k).2] at this; exact this.symm
      harc_strict := fun i k α hki hα0 hαlt ↦ by
        rw [hβ0, hβ0, sub_zero, sub_zero] at hαlt
        rw [Real.sin_zero, harc_formula i α, inner_add_left, real_inner_smul_left,
          real_inner_smul_left]
        have hsin_θ : 0 < Real.sin (θ₀ i) :=
          Real.sin_pos_of_pos_of_lt_pi (hθ₀_Ioo i).1 (hθ₀_Ioo i).2
        have hc1 : 0 < Real.sin (θ₀ i - α) / Real.sin (θ₀ i) :=
          div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hθ₀_Ioo i).2])) hsin_θ
        have hc2 : 0 < Real.sin α / Real.sin (θ₀ i) :=
          div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [(hθ₀_Ioo i).2])) hsin_θ
        have hck := P.cross_pos_and_unit k
        have hge_v : ∀ j : Fin m, 0 ≤ ⟪(P.v j).coeEuc, P.inwardNormal k⟫ := fun j ↦ by
          by_cases h1 : j = k
          · subst h1; exact hck.2.2.1.ge
          · by_cases h2 : j = cycNextFin hm0 k
            · subst h2; exact hck.2.2.2.1.ge
            · exact (hck.2.2.2.2 j h1 h2).le
        by_cases hi1 : i = cycNextFin hm0 k
        · have hne1 : cycNextFin hm0 i ≠ k := by
            rw [hi1]; intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin] at hval
            have hk := k.2
            have h1 : (k.1 + 1) % m = if k.1 + 1 < m then k.1 + 1 else 0 := by
              split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
              rw [show k.1 + 1 = m by omega, Nat.mod_self]
            rw [h1] at hval; split_ifs at hval
            · by_cases hlt2 : k.1 + 1 + 1 < m
              · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
              · rw [show k.1 + 1 + 1 = m by omega, Nat.mod_self] at hval; omega
            · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
          have hne2 : cycNextFin hm0 i ≠ cycNextFin hm0 k := by
            rw [← hi1]; intro h; have hval := congrArg Fin.val h; dsimp [cycNextFin] at hval
            have hi := i.2
            by_cases hlt : i.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hval; omega
          have hp2 := hck.2.2.2.2 (cycNextFin hm0 i) hne1 hne2
          have hp1 := hge_v i
          nlinarith only [hc1, hc2, hp1, hp2]
        · have hp1 := hck.2.2.2.2 i hki.symm hi1
          have hp2 := hge_v (cycNextFin hm0 i)
          nlinarith only [hc1, hc2, hp1, hp2]
      x_star := x_star
      hx_unit := hx_u
      hx_strict := hx_strict }
  have hF0 := ConvexCapState.deficit_nonneg m S₀
  have hL0 : bfLen S₀.hm0 S₀.ψ₀ S₀.θ₀ S₀.t₀ = P.perimeter := by
    dsimp [bfLen, S₀, ConvexHemiSpherePoly.perimeter]
    simp [hβ0, θ₀]
  have hA0 : bfArea S₀.hm0 S₀.ψ₀ S₀.θ₀ S₀.t₀ =
      (roundSphereMeasure 2 (0 : Euc 3) 1 P.openInterior).toReal := by
    rw [P.girard_area_and_hemi.2]
    have ht0_eq : S₀.t₀ = 0 := rfl
    rw [bfArea, ht0_eq, Real.tan_zero, mul_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hψ_eq : S₀.ψ₀ i = Real.arccos ⟪P.inwardNormal (cycPrevFin hm0 i), P.inwardNormal i⟫ := rfl
    rw [bfPsi, hψ_eq, Real.cos_zero, div_one]
    have hIoo := arccos_half_identities (P.pair_inner_lt_one i)
    rw [Real.arcsin_sin (by linarith [hIoo.1, Real.pi_pos]) (by linarith [hIoo.2.1])]
    ring
  dsimp [bfDeficit] at hF0
  rw [hL0, hA0] at hF0
  linarith

/-! ### 5. Hemisphere Containment, Gnomonic Convex Hull, 2-Opt Uncrossing & Main Theorem -/

/-! #### 5.1 Open Hemisphere Containment When `L < 2 * π` -/

-- tier: T1
/-- **Hemisphere Containment for Short Polygons (`L < 2π`)**: bisecting `Γ` at arclengths `0` and
`L / 2` yields a unit pole `m₀` and margin `δ > 0` such that `δ ≤ ⟪x, m₀⟫` on `Γ`, and any open
set `Ω ⊆ Γᶜ` with `frontier Ω ⊆ Γ` and `Area(Ω) ≤ 2π` also obeys `δ ≤ ⟪x, m₀⟫` on `Ω`. -/
theorem simpleSpherePolygon_hemisphere_of_perim_lt_two_pi {ℓ : ℕ}
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} (hv : IsSimpleSpherePolygon v)
    (hL_lt : spherePolygonPerim (by have := hv.hℓ; omega) v < 2 * Real.pi)
    {Ω : Set (RoundSphere 2 (0 : Euc 3) 1)} (hΩ_open : IsOpen Ω)
    (hΩ_fr : frontier Ω ⊆ spherePolygonTrace (by have := hv.hℓ; omega) v)
    (hA_le : (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤ 2 * Real.pi) :
    let hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
    ∃ (m₀ : Euc 3) (δ : ℝ), ‖m₀‖ = 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x ∈ spherePolygonTrace hℓ0 v, δ ≤ ⟪x.coeEuc, m₀⟫) ∧
      (∀ x ∈ Ω, δ ≤ ⟪x.coeEuc, m₀⟫) := by
  have hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
  set Γ := spherePolygonTrace hℓ0 v
  set L := spherePolygonPerim hℓ0 v
  have hL_pos : 0 < L := hv.perim_pos
  obtain ⟨γ, hγ_cont, hγ_closed, _, hγ_img, hγ_lip⟩ := spherePolygon_arclength_param hv
  set p := γ 0
  set q := γ (L / 2)
  have hsum_pos_all : ∀ x ∈ Γ, 0 < ⟪x.coeEuc, p.coeEuc + q.coeEuc⟫ := by
    intro x hx
    dsimp [Γ] at hx
    rw [← hγ_img] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hd_sum : dist p (γ s) + dist q (γ s) ≤ L / 2 := by
      by_cases hmid : s ≤ L / 2
      · have h1 := hγ_lip 0 ⟨le_rfl, hL_pos.le⟩ s hs
        have h2 := hγ_lip (L / 2) ⟨by linarith, by linarith⟩ s hs
        rw [abs_of_nonpos (by linarith [hs.1] : 0 - s ≤ 0)] at h1
        rw [abs_of_nonneg (by linarith : L / 2 - s ≥ 0)] at h2
        linarith
      · push Not at hmid
        have h1 : dist p (γ s) ≤ L - s := by
          rw [show p = γ L from hγ_closed]
          have h := hγ_lip L ⟨hL_pos.le, le_rfl⟩ s hs
          rwa [abs_of_nonneg (by linarith [hs.2] : L - s ≥ 0)] at h
        have h2 := hγ_lip (L / 2) ⟨by linarith, by linarith⟩ s hs
        rw [abs_of_nonpos (by linarith : L / 2 - s ≤ 0)] at h2
        linarith
    set α := dist p (γ s)
    set β := dist q (γ s)
    have hα0 : 0 ≤ α := dist_nonneg
    have hβ0 : 0 ≤ β := dist_nonneg
    have hadd_lt : α + β < Real.pi := hd_sum.trans_lt (by linarith)
    have hcos_p : ⟪(γ s).coeEuc, p.coeEuc⟫ = Real.cos α := by
      rw [real_inner_comm]; exact (cos_dist_unitSphere p (γ s)).symm
    have hcos_q : ⟪(γ s).coeEuc, q.coeEuc⟫ = Real.cos β := by
      rw [real_inner_comm]; exact (cos_dist_unitSphere q (γ s)).symm
    rw [inner_add_right, hcos_p, hcos_q, Real.cos_add_cos]
    have hc1 : 0 < Real.cos ((α + β) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hc2 : 0 < Real.cos ((α - β) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    positivity
  have hv0_mem : v ⟨0, hℓ0⟩ ∈ Γ :=
    Set.mem_iUnion.mpr ⟨⟨0, hℓ0⟩, left_mem_sphereGeodSeg _ _⟩
  have hpq_pos : 0 < ‖p.coeEuc + q.coeEuc‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h := hsum_pos_all (v ⟨0, hℓ0⟩) hv0_mem
    rw [h0, inner_zero_right] at h; exact lt_irrefl 0 h
  let m₀ : Euc 3 := ‖p.coeEuc + q.coeEuc‖⁻¹ • (p.coeEuc + q.coeEuc)
  have hm₀ : ‖m₀‖ = 1 := by
    dsimp [m₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpq_pos),
      inv_mul_cancel₀ hpq_pos.ne']
  have hΓ_pos : ∀ x ∈ Γ, 0 < ⟪x.coeEuc, m₀⟫ := fun x hx ↦ by
    dsimp [m₀]; rw [inner_smul_right]; exact mul_pos (inv_pos.mpr hpq_pos) (hsum_pos_all x hx)
  have hΓ_comp : IsCompact Γ := by
    dsimp [Γ]; rw [← hγ_img]; exact isCompact_Icc.image_of_continuousOn hγ_cont
  have hcont_m : Continuous (fun x : RoundSphere 2 (0 : Euc 3) 1 ↦ ⟪x.coeEuc, m₀⟫) :=
    (continuous_subtype_val.comp RoundSphere.continuous_toSphere).inner continuous_const
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    hΓ_comp.exists_isMinOn ⟨v ⟨0, hℓ0⟩, hv0_mem⟩ hcont_m.continuousOn
  set δ := ⟪x_min.coeEuc, m₀⟫
  have hδ_pos : 0 < δ := hΓ_pos x_min hx_min_mem
  have hδ_le1 : δ ≤ 1 := by
    calc δ ≤ |⟪x_min.coeEuc, m₀⟫| := le_abs_self _
      _ ≤ ‖x_min.coeEuc‖ * ‖m₀‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_coeEuc_unitSphere, hm₀, mul_one]
  have hΓ_ge : ∀ x ∈ Γ, δ ≤ ⟪x.coeEuc, m₀⟫ := fun x hx ↦ hx_min hx
  -- Prove `Ω` is disjoint from the connected southern cap `C_south = {⟪x, m₀⟫ < δ}`:
  let C_south : Set (RoundSphere 2 (0 : Euc 3) 1) := {x | ⟪x.coeEuc, m₀⟫ < δ}
  let s₀ : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere (-m₀) (by rwa [norm_neg])
  have hs₀_mem : s₀ ∈ C_south := by
    change ⟪-m₀, m₀⟫ < δ
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hm₀]; linarith
  have hC_conn : IsPreconnected C_south := by
    have hpc : IsPathConnected C_south := by
      refine ⟨s₀, hs₀_mem, fun x hx ↦ ?_⟩
      by_cases hxs : x = s₀
      · subst hxs; exact JoinedIn.refl hs₀_mem
      · have hd_pos : 0 < dist s₀ x := dist_pos.mpr (Ne.symm hxs)
        have hd_lt : dist s₀ x < Real.pi := by
          rw [dist_unitSphere_lt_pi_iff]; change -1 < ⟪-m₀, x.coeEuc⟫
          rw [inner_neg_left, real_inner_comm x.coeEuc m₀]
          change ⟪x.coeEuc, m₀⟫ < δ at hx; linarith
        let f : ℝ → RoundSphere 2 (0 : Euc 3) 1 := fun t ↦
          mkUnitSphere (sphereGeodCurve s₀ x (t * dist s₀ x))
            (norm_sphereGeodCurve hd_pos hd_lt _)
        have hf_cont : Continuous f := by
          have h1 : Continuous (fun t : ℝ ↦ sphereGeodCurve s₀ x (t * dist s₀ x)) := by
            dsimp [sphereGeodCurve]
            exact ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).smul
              continuous_const).add
              ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).smul
                continuous_const)
          refine (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp ?_
          exact Continuous.subtype_mk h1 _
        let path_sx : Path s₀ x :=
          { toFun := fun t ↦ f t.1
            continuous_toFun := hf_cont.comp continuous_subtype_val
            source' := RoundSphere.ext (Subtype.ext (by
              change sphereGeodCurve s₀ x (0 * dist s₀ x) = s₀.coeEuc
              rw [zero_mul]; exact (sphereGeodCurve_props hd_pos hd_lt).2.2.2.2.1))
            target' := RoundSphere.ext (Subtype.ext (by
              change sphereGeodCurve s₀ x (1 * dist s₀ x) = x.coeEuc
              rw [one_mul]; exact (sphereGeodCurve_props hd_pos hd_lt).2.2.2.2.2.1)) }
        refine ⟨path_sx, fun t ↦ ?_⟩
        change ⟪sphereGeodCurve s₀ x (t.1 * dist s₀ x), m₀⟫ < δ
        have hprops := sphereGeodCurve_props hd_pos hd_lt
        have hdt : dist s₀ (f t.1) = t.1 * dist s₀ x := by
          have h0_eq : s₀ = mkUnitSphere (sphereGeodCurve s₀ x 0)
              (norm_sphereGeodCurve hd_pos hd_lt 0) :=
            RoundSphere.ext (Subtype.ext hprops.2.2.2.2.1.symm)
          have hle_pi : |(0 : ℝ) - t.1 * dist s₀ x| ≤ Real.pi := by
            rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg t.2.1 hd_pos.le)]
            exact (mul_le_of_le_one_left hd_pos.le t.2.2).trans hd_lt.le
          have h := hprops.2.2.2.2.2.2 0 (t.1 * dist s₀ x) hle_pi
          rw [← h0_eq, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg t.2.1 hd_pos.le)] at h
          exact h
        have hcos_t : ⟪(f t.1).coeEuc, s₀.coeEuc⟫ = Real.cos (t.1 * dist s₀ x) := by
          rw [real_inner_comm, ← cos_dist_unitSphere, hdt]
        have hcos_x : ⟪x.coeEuc, s₀.coeEuc⟫ = Real.cos (dist s₀ x) := by
          rw [real_inner_comm, ← cos_dist_unitSphere]
        have hle_cos : Real.cos (dist s₀ x) ≤ Real.cos (t.1 * dist s₀ x) :=
          Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg t.2.1 hd_pos.le,
            (mul_le_of_le_one_left hd_pos.le t.2.2).trans hd_lt.le⟩
            ⟨hd_pos.le, hd_lt.le⟩ (mul_le_of_le_one_left hd_pos.le t.2.2)
        have hm_t : ⟪(f t.1).coeEuc, m₀⟫ = -⟪(f t.1).coeEuc, s₀.coeEuc⟫ := by
          change ⟪_, m₀⟫ = -⟪_, -m₀⟫; rw [inner_neg_right, neg_neg]
        have hm_x : ⟪x.coeEuc, m₀⟫ = -⟪x.coeEuc, s₀.coeEuc⟫ := by
          change ⟪_, m₀⟫ = -⟪_, -m₀⟫; rw [inner_neg_right, neg_neg]
        change ⟪x.coeEuc, m₀⟫ < δ at hx
        change ⟪(f t.1).coeEuc, m₀⟫ < δ
        linarith
    intro U V hU hV hcov ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
    obtain ⟨_, _, hjoin⟩ := hpc
    obtain ⟨γ, hγ⟩ := (hjoin hxC).symm.trans (hjoin hyC)
    let g : ℝ → RoundSphere 2 (0 : Euc 3) 1 := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
    have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
    obtain ⟨t, _, htU, htV⟩ := isPreconnected_Icc (g ⁻¹' U) (g ⁻¹' V)
      (hU.preimage hg_cont) (hV.preimage hg_cont)
      (fun t _ ↦ hcov (hγ (Set.projIcc 0 1 zero_le_one t)))
      ⟨0, ⟨le_rfl, zero_le_one⟩, by
        show g 0 ∈ U; dsimp [g]; rw [Set.projIcc_left]; simpa [γ.source] using hxU⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, by
        show g 1 ∈ V; dsimp [g]; rw [Set.projIcc_right]; simpa [γ.target] using hyV⟩
    exact ⟨g t, hγ (Set.projIcc 0 1 zero_le_one t), htU, htV⟩
  have hC_disj_fr : Disjoint C_south (frontier Ω) := Set.disjoint_left.mpr fun x hx hfr ↦ by
    have hge := hΓ_ge x (hΩ_fr hfr)
    change ⟪x.coeEuc, m₀⟫ < δ at hx; linarith
  have hC_disj_Ω : Disjoint C_south Ω := by
    by_contra hnot
    rw [Set.not_disjoint_iff] at hnot
    obtain ⟨y, hyC, hyΩ⟩ := hnot
    have hC_sub_Ω : C_south ⊆ Ω := by
      intro z hzC
      by_contra hz_not
      have hcov : C_south ⊆ Ω ∪ (closure Ω)ᶜ := fun w hw ↦ by
        by_cases hwΩ : w ∈ Ω
        · exact Or.inl hwΩ
        · refine Or.inr fun hcl ↦ Set.disjoint_left.mp hC_disj_fr hw ⟨hcl, ?_⟩
          rwa [hΩ_open.interior_eq]
      have hne1 : (C_south ∩ Ω).Nonempty := ⟨y, hyC, hyΩ⟩
      have hne2 : (C_south ∩ (closure Ω)ᶜ).Nonempty := ⟨z, hzC, fun hcl ↦
        Set.disjoint_left.mp hC_disj_fr hzC ⟨hcl, by rwa [hΩ_open.interior_eq]⟩⟩
      obtain ⟨w, _, hw1, hw2⟩ := hC_conn Ω (closure Ω)ᶜ hΩ_open isClosed_closure.isOpen_compl
        hcov hne1 hne2
      exact hw2 (subset_closure hw1)
    set r' := Real.arccos (-(δ / 2))
    have hr'_pos : 0 < r' := Real.arccos_pos.mpr (by linarith)
    have hr'_lt : r' < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
    have hball_sub : Metric.ball s₀ r' ⊆ C_south := by
      intro x hx
      rw [Metric.mem_ball] at hx
      have hcos_gt : -(δ / 2) < Real.cos (dist x s₀) := by
        have hlt := Real.strictAntiOn_cos ⟨dist_nonneg, hx.le.trans hr'_lt.le⟩
          ⟨hr'_pos.le, hr'_lt.le⟩ hx
        rwa [Real.cos_arccos (by linarith) (by linarith)] at hlt
      rw [cos_dist_unitSphere] at hcos_gt
      change -(δ / 2) < ⟪x.coeEuc, -m₀⟫ at hcos_gt
      rw [inner_neg_right] at hcos_gt
      change ⟪x.coeEuc, m₀⟫ < δ; linarith
    have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
      isFiniteMeasure_roundSphereMeasure 2 0 one_pos
    have hmeas_ball := roundSphereMeasure_ball_eq_sin_half_sq s₀ hr'_pos hr'_lt.le
    have hsin_sq : Real.sin (r' / 2) ^ 2 = (1 + δ / 2) / 2 := by
      have h1 := Real.cos_two_mul (r' / 2)
      have hsc := Real.sin_sq_add_cos_sq (r' / 2)
      rw [show 2 * (r' / 2) = r' by ring, Real.cos_arccos (by linarith) (by linarith)] at h1
      linarith
    have harea_ball : (roundSphereMeasure 2 (0 : Euc 3) 1 (Metric.ball s₀ r')).toReal =
        2 * Real.pi + Real.pi * δ := by
      rw [hmeas_ball, hsin_sq, ENNReal.toReal_ofReal (by positivity)]; ring
    have hle_meas : (roundSphereMeasure 2 (0 : Euc 3) 1 (Metric.ball s₀ r')).toReal ≤
        (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hball_sub.trans hC_sub_Ω))
    rw [harea_ball] at hle_meas
    nlinarith [Real.pi_pos, hδ_pos]
  exact ⟨m₀, δ, hm₀, hδ_pos, hδ_le1, hΓ_ge, fun x hx ↦ not_lt.mp fun hlt ↦
    Set.disjoint_left.mp hC_disj_Ω hlt hx⟩

/-! #### 5.2 Gnomonic Projection, Orientation Determinant & Segment Correspondence -/

/-- Gnomonic projection from the open hemisphere `{⟪x, m₀⟫ > 0}` onto `ℂ` in a right-handed
orthonormal frame `(e₁, e₂, m₀)`. -/
def gnomProj (e₁ e₂ m₀ x : Euc 3) : ℂ :=
  ⟨⟪x, e₁⟫ / ⟪x, m₀⟫, ⟪x, e₂⟫ / ⟪x, m₀⟫⟩

/-- Unnormalized lift `z.re • e₁ + z.im • e₂ + m₀` from `ℂ` back into `Euc 3`. -/
def gnomLift (e₁ e₂ m₀ : Euc 3) (z : ℂ) : Euc 3 :=
  z.re • e₁ + z.im • e₂ + m₀

/-- 2D signed orientation determinant `(b - a) × (c - a)` in `ℂ`. -/
def orient2D (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

-- tier: T1
theorem norm_sq_gnomLift {e₁ e₂ m₀ : Euc 3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0) (z : ℂ) :
    ‖gnomLift e₁ e₂ m₀ z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 + 1 ∧ 1 ≤ ‖gnomLift e₁ e₂ m₀ z‖ := by
  have hsq : ‖gnomLift e₁ e₂ m₀ z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 + 1 := by
    have hsm : ∀ (c₁ c₂ : ℝ) (u v : Euc 3), ⟪c₁ • u, c₂ • v⟫ = c₁ * c₂ * ⟪u, v⟫ :=
      fun c₁ c₂ u v ↦ by rw [real_inner_smul_left, inner_smul_right, mul_assoc]
    have h1n : ‖z.re • e₁‖ ^ 2 = z.re ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h1, one_pow, mul_one]
    have h2n : ‖z.im • e₂‖ ^ 2 = z.im ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h2, one_pow, mul_one]
    dsimp [gnomLift]
    rw [norm_add_sq_real, norm_add_sq_real, h1n, h2n, hm, inner_add_left, hsm,
      real_inner_smul_left, real_inner_smul_left, h12, h1m, h2m]
    ring
  refine ⟨hsq, ?_⟩
  have hge1 : 1 ≤ ‖gnomLift e₁ e₂ m₀ z‖ ^ 2 := by linarith [sq_nonneg z.re, sq_nonneg z.im]
  nlinarith [norm_nonneg (gnomLift e₁ e₂ m₀ z)]

/-- Inverse gnomonic projection `ℂ → RoundSphere 2 0 1` landing in `{⟪x, m₀⟫ > 0}`. -/
def gnomInv {e₁ e₂ m₀ : Euc 3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0) (z : ℂ) :
    RoundSphere 2 (0 : Euc 3) 1 :=
  mkUnitSphere (‖gnomLift e₁ e₂ m₀ z‖⁻¹ • gnomLift e₁ e₂ m₀ z) (by
    have hpos : 0 < ‖gnomLift e₁ e₂ m₀ z‖ :=
      lt_of_lt_of_le one_pos (norm_sq_gnomLift h1 h2 hm h12 h1m h2m z).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])

-- tier: T1
theorem gnomInv_props {e₁ e₂ m₀ : Euc 3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0) :
    Continuous (gnomInv h1 h2 hm h12 h1m h2m) ∧
    (∀ z : ℂ, ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, m₀⟫ = ‖gnomLift e₁ e₂ m₀ z‖⁻¹) ∧
    (∀ z : ℂ, 0 < ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, m₀⟫) ∧
    (∀ z : ℂ, gnomProj e₁ e₂ m₀ (gnomInv h1 h2 hm h12 h1m h2m z).coeEuc = z) ∧
    (∀ x : RoundSphere 2 (0 : Euc 3) 1, 0 < ⟪x.coeEuc, m₀⟫ →
      gnomInv h1 h2 hm h12 h1m h2m (gnomProj e₁ e₂ m₀ x.coeEuc) = x) := by
  have hlift_cont : Continuous (gnomLift e₁ e₂ m₀) := by
    change Continuous (fun z : ℂ ↦ z.re • e₁ + z.im • e₂ + m₀)
    exact ((Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)).add continuous_const
  have hinv_cont : Continuous (gnomInv h1 h2 hm h12 h1m h2m) := by
    refine (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    refine (hlift_cont.norm.inv₀ fun z ↦ ?_).smul hlift_cont
    exact (lt_of_lt_of_le one_pos (norm_sq_gnomLift h1 h2 hm h12 h1m h2m z).2).ne'
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have hm1 : ⟪m₀, e₁⟫ = 0 := (real_inner_comm e₁ m₀).trans h1m
  have hm2 : ⟪m₀, e₂⟫ = 0 := (real_inner_comm e₂ m₀).trans h2m
  have hm_eq : ∀ z : ℂ, ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, m₀⟫ =
      ‖gnomLift e₁ e₂ m₀ z‖⁻¹ := fun z ↦ by
    change ⟪‖gnomLift e₁ e₂ m₀ z‖⁻¹ • gnomLift e₁ e₂ m₀ z, m₀⟫ = _
    dsimp [gnomLift]
    rw [real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, h1m, h2m, real_inner_self_eq_norm_sq, hm]; ring
  have hm_pos : ∀ z : ℂ, 0 < ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, m₀⟫ := fun z ↦ by
    rw [hm_eq z]
    exact inv_pos.mpr (lt_of_lt_of_le one_pos (norm_sq_gnomLift h1 h2 hm h12 h1m h2m z).2)
  have hleft : ∀ z : ℂ, gnomProj e₁ e₂ m₀ (gnomInv h1 h2 hm h12 h1m h2m z).coeEuc = z := fun z ↦ by
    have hne : ‖gnomLift e₁ e₂ m₀ z‖⁻¹ ≠ 0 := (hm_eq z ▸ hm_pos z).ne'
    have he1 : ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, e₁⟫ = ‖gnomLift e₁ e₂ m₀ z‖⁻¹ * z.re := by
      change ⟪‖gnomLift e₁ e₂ m₀ z‖⁻¹ • gnomLift e₁ e₂ m₀ z, e₁⟫ = _
      dsimp [gnomLift]; rw [real_inner_smul_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1, h21, hm1]; ring
    have he2 : ⟪(gnomInv h1 h2 hm h12 h1m h2m z).coeEuc, e₂⟫ = ‖gnomLift e₁ e₂ m₀ z‖⁻¹ * z.im := by
      change ⟪‖gnomLift e₁ e₂ m₀ z‖⁻¹ • gnomLift e₁ e₂ m₀ z, e₂⟫ = _
      dsimp [gnomLift]; rw [real_inner_smul_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h2, h12, hm2]; ring
    apply Complex.ext
    · change ⟪_, e₁⟫ / ⟪_, m₀⟫ = z.re; rw [he1, hm_eq z, mul_div_cancel_left₀ _ hne]
    · change ⟪_, e₂⟫ / ⟪_, m₀⟫ = z.im; rw [he2, hm_eq z, mul_div_cancel_left₀ _ hne]
  have hright : ∀ x : RoundSphere 2 (0 : Euc 3) 1, 0 < ⟪x.coeEuc, m₀⟫ →
      gnomInv h1 h2 hm h12 h1m h2m (gnomProj e₁ e₂ m₀ x.coeEuc) = x := by
    intro x hxm
    have hdec := euc3_orthonormal_decomp h1 h2 hm h12 h1m h2m x.coeEuc
    have hlift_eq :
        gnomLift e₁ e₂ m₀ (gnomProj e₁ e₂ m₀ x.coeEuc) = ⟪x.coeEuc, m₀⟫⁻¹ • x.coeEuc := by
      dsimp [gnomLift, gnomProj]
      conv_rhs => arg 2; rw [hdec]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hxm.ne', one_smul,
        div_eq_inv_mul, div_eq_inv_mul]
    have hnorm_l : ‖gnomLift e₁ e₂ m₀ (gnomProj e₁ e₂ m₀ x.coeEuc)‖ = ⟪x.coeEuc, m₀⟫⁻¹ := by
      rw [hlift_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxm),
        norm_coeEuc_unitSphere, mul_one]
    apply RoundSphere.ext; apply Subtype.ext
    change ‖gnomLift e₁ e₂ m₀ (gnomProj e₁ e₂ m₀ x.coeEuc)‖⁻¹ •
        gnomLift e₁ e₂ m₀ (gnomProj e₁ e₂ m₀ x.coeEuc) = x.coeEuc
    rw [hnorm_l, hlift_eq, inv_inv, smul_smul, mul_inv_cancel₀ hxm.ne', one_smul]
  exact ⟨hinv_cont, hm_eq, hm_pos, hleft, hright⟩

-- tier: T1
theorem gnomProj_mem_segment_of_geodSeg {e₁ e₂ m₀ : Euc 3}
    {a b x : RoundSphere 2 (0 : Euc 3) 1}
    (ha : 0 < ⟪a.coeEuc, m₀⟫) (hb : 0 < ⟪b.coeEuc, m₀⟫) (hx : x ∈ sphereGeodSeg a b) :
    0 < ⟪x.coeEuc, m₀⟫ ∧
    gnomProj e₁ e₂ m₀ x.coeEuc ∈
      segment ℝ (gnomProj e₁ e₂ m₀ a.coeEuc) (gnomProj e₁ e₂ m₀ b.coeEuc) := by
  obtain ⟨t, ⟨ht0, ht1⟩, c, hc, hx_eq⟩ := hx
  have hxm : ⟪x.coeEuc, m₀⟫ = c * ((1 - t) * ⟪a.coeEuc, m₀⟫ + t * ⟪b.coeEuc, m₀⟫) := by
    rw [hx_eq, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hden_pos : 0 < (1 - t) * ⟪a.coeEuc, m₀⟫ + t * ⟪b.coeEuc, m₀⟫ := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos ht_pos hb)
  have hxm_pos : 0 < ⟪x.coeEuc, m₀⟫ := hxm ▸ mul_pos hc hden_pos
  refine ⟨hxm_pos, ?_⟩
  set w₁ := (1 - t) * ⟪a.coeEuc, m₀⟫ / ((1 - t) * ⟪a.coeEuc, m₀⟫ + t * ⟪b.coeEuc, m₀⟫)
  set w₂ := t * ⟪b.coeEuc, m₀⟫ / ((1 - t) * ⟪a.coeEuc, m₀⟫ + t * ⟪b.coeEuc, m₀⟫)
  refine ⟨w₁, w₂, div_nonneg (mul_nonneg (by linarith) ha.le) hden_pos.le,
    div_nonneg (mul_nonneg ht0 hb.le) hden_pos.le,
    by dsimp [w₁, w₂]; field_simp [hden_pos.ne'], ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, gnomProj]
    rw [hxm, hx_eq, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]; dsimp [w₁, w₂]; field_simp [ha.ne', hb.ne', hc.ne', hden_pos.ne']
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, gnomProj]
    rw [hxm, hx_eq, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]; dsimp [w₁, w₂]; field_simp [ha.ne', hb.ne', hc.ne', hden_pos.ne']

-- tier: T1
/-- Exact gnomonic orientation formula:
`⟪c, cross3 a b⟫ = ⟪a, m₀⟫ * ⟪b, m₀⟫ * ⟪c, m₀⟫ * orient2D (gnom a) (gnom b) (gnom c)`. -/
theorem inner_cross3_eq_gnom_orient2D {e₁ e₂ m₀ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0)
    (hc12 : cross3 e₁ e₂ = m₀) (hc2m : cross3 e₂ m₀ = e₁) (hcm1 : cross3 m₀ e₁ = e₂)
    {a b c : Euc 3} (ha : 0 < ⟪a, m₀⟫) (hb : 0 < ⟪b, m₀⟫) (hc : 0 < ⟪c, m₀⟫) :
    ⟪c, cross3 a b⟫ = ⟪a, m₀⟫ * ⟪b, m₀⟫ * ⟪c, m₀⟫ *
      orient2D (gnomProj e₁ e₂ m₀ a) (gnomProj e₁ e₂ m₀ b) (gnomProj e₁ e₂ m₀ c) := by
  have hda := euc3_orthonormal_decomp h1 h2 hm h12 h1m h2m a
  have hdb := euc3_orthonormal_decomp h1 h2 hm h12 h1m h2m b
  have hdc := euc3_orthonormal_decomp h1 h2 hm h12 h1m h2m c
  have hc21 : cross3 e₂ e₁ = -m₀ := by rw [(cross3_cramer_and_wallJump e₁ e₂ 0 0).2.2.1, hc12]
  have hcm2 : cross3 m₀ e₂ = -e₁ := by rw [(cross3_cramer_and_wallJump e₂ m₀ 0 0).2.2.1, hc2m]
  have hc1m : cross3 e₁ m₀ = -e₂ := by rw [(cross3_cramer_and_wallJump m₀ e₁ 0 0).2.2.1, hcm1]
  have hcr : cross3 a b =
      (⟪a, e₂⟫ * ⟪b, m₀⟫ - ⟪a, m₀⟫ * ⟪b, e₂⟫) • e₁ +
      (⟪a, m₀⟫ * ⟪b, e₁⟫ - ⟪a, e₁⟫ * ⟪b, m₀⟫) • e₂ +
      (⟪a, e₁⟫ * ⟪b, e₂⟫ - ⟪a, e₂⟫ * ⟪b, e₁⟫) • m₀ := by
    conv_lhs => rw [hda, hdb]
    simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, hc12, hc2m, hcm1, hc21, hcm2, hc1m, smul_zero, zero_add, add_zero, smul_neg]
    module
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have hm1 : ⟪m₀, e₁⟫ = 0 := (real_inner_comm e₁ m₀).trans h1m
  have hm2 : ⟪m₀, e₂⟫ = 0 := (real_inner_comm e₂ m₀).trans h2m
  have hlhs : ⟪c, cross3 a b⟫ =
      ⟪c, e₁⟫ * (⟪a, e₂⟫ * ⟪b, m₀⟫ - ⟪a, m₀⟫ * ⟪b, e₂⟫) +
      ⟪c, e₂⟫ * (⟪a, m₀⟫ * ⟪b, e₁⟫ - ⟪a, e₁⟫ * ⟪b, m₀⟫) +
      ⟪c, m₀⟫ * (⟪a, e₁⟫ * ⟪b, e₂⟫ - ⟪a, e₂⟫ * ⟪b, e₁⟫) := by
    rw [hcr]; conv_lhs => rw [hdc]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, h1, h2, hm, h12, h1m, h2m, h21, hm1, hm2]
    ring
  rw [hlhs]; dsimp [orient2D, gnomProj]
  field_simp [ha.ne', hb.ne', hc.ne']; ring

/-! #### 5.3 Minimum-Cardinality Extreme Set & Convex Hemispherical Hull -/

-- tier: T1
/-- **Minimal-Hull Elimination**: if `e ∈ E`, `z₀ ∈ convexHull ℝ E`, and `e` is a convex combination
`c₀ • z₀ + ∑_{x ∈ E.erase e} μ_x • x` with `c₀ < 1`, then `e ∈ convexHull ℝ (E.erase e)`. -/
theorem minimal_hull_not_mem_insert {E : Finset ℂ} {e z₀ : ℂ} (he : e ∈ E)
    (hz₀ : z₀ ∈ convexHull ℝ (E : Set ℂ))
    {c₀ : ℝ} {μ : ℂ → ℝ} (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hμ0 : ∀ x ∈ E.erase e, 0 ≤ μ x) (hsum : c₀ + ∑ x ∈ E.erase e, μ x = 1)
    (hcomb : c₀ • z₀ + ∑ x ∈ E.erase e, μ x • x = e) :
    e ∈ convexHull ℝ ((E.erase e : Finset ℂ) : Set ℂ) := by
  rw [Finset.convexHull_eq] at hz₀ ⊢
  obtain ⟨w, hw0, hw_sum, hz_eq⟩ := hz₀
  have hdecomp_sum : w e + ∑ x ∈ E.erase e, w x = 1 := by
    rw [Finset.add_sum_erase E w he]; exact hw_sum
  have hdecomp_z : w e • e + ∑ x ∈ E.erase e, w x • x = z₀ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hz_eq
    exact (Finset.add_sum_erase E (fun x ↦ w x • x) he).trans hz_eq
  have hwe_le1 : w e ≤ 1 := by
    have hnn : 0 ≤ ∑ x ∈ E.erase e, w x :=
      Finset.sum_nonneg fun x hx ↦ hw0 x (Finset.mem_of_mem_erase hx)
    linarith
  have hden_pos : 0 < 1 - c₀ * w e := by nlinarith [hw0 e he]
  let w' : ℂ → ℝ := fun x ↦ (c₀ * w x + μ x) / (1 - c₀ * w e)
  refine ⟨w', fun x hx ↦ div_nonneg
    (add_nonneg (mul_nonneg hc0 (hw0 x (Finset.mem_of_mem_erase hx)))
      (hμ0 x hx)) hden_pos.le, ?_, ?_⟩
  · dsimp [w']
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : c₀ * (∑ x ∈ E.erase e, w x) + ∑ x ∈ E.erase e, μ x = 1 - c₀ * w e := by
      have : ∑ x ∈ E.erase e, w x = 1 - w e := by linarith
      have : ∑ x ∈ E.erase e, μ x = 1 - c₀ := by linarith
      nlinarith
    rw [h1, div_self hden_pos.ne']
  · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
      dsimp [w']; rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hw1 : ∑ x ∈ E.erase e, w x = 1 - w e := by linarith
      have hμ1 : ∑ x ∈ E.erase e, μ x = 1 - c₀ := by linarith
      rw [hw1, hμ1, show c₀ * (1 - w e) + (1 - c₀) = 1 - c₀ * w e by ring, div_self hden_pos.ne'])]
    have hscaled : (1 - c₀ * w e) • e = ∑ x ∈ E.erase e, (c₀ * w x + μ x) • x := by
      rw [← hdecomp_z, smul_add, smul_smul, Finset.smul_sum] at hcomb
      have h2 : ∑ x ∈ E.erase e, (c₀ * w x + μ x) • x =
          (∑ x ∈ E.erase e, c₀ • (w x • x)) + ∑ x ∈ E.erase e, μ x • x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [add_smul, smul_smul]
      rw [h2, sub_smul, one_smul]
      rw [← sub_eq_zero] at hcomb ⊢
      calc e - (c₀ * w e) • e - ((∑ x ∈ E.erase e, c₀ • w x • x) + ∑ x ∈ E.erase e, μ x • x)
          = -((c₀ * w e) • e + (∑ x ∈ E.erase e, c₀ • w x • x) +
              (∑ x ∈ E.erase e, μ x • x) - e) := by module
        _ = 0 := by rw [hcomb, neg_zero]
    calc ∑ x ∈ E.erase e, w' x • x
        = ∑ x ∈ E.erase e, (1 - c₀ * w e)⁻¹ • ((c₀ * w x + μ x) • x) :=
            Finset.sum_congr rfl fun x _ ↦ by dsimp [w']; rw [div_eq_inv_mul]; push_cast; ring
      _ = (1 - c₀ * w e)⁻¹ • ∑ x ∈ E.erase e, (c₀ * w x + μ x) • x := (Finset.smul_sum).symm
      _ = (1 - c₀ * w e)⁻¹ • ((1 - c₀ * w e) • e) := by rw [← hscaled]
      _ = e := by rw [smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul]

-- tier: T1
/-- **Ray-to-`∞` Containment**: in gnomonic coordinates, `gnom '' Ω` lies in the interior of
`convexHull ℝ (V_pts : Set ℂ)`. -/
theorem gnom_image_subset_interior_convexHull {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} {e₁ e₂ m₀ : Euc 3} {δ : ℝ}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0)
    (hδ : 0 < δ)
    {Ω : Set (RoundSphere 2 (0 : Euc 3) 1)} (hΩ_open : IsOpen Ω)
    (hΩ_fr : frontier Ω ⊆ spherePolygonTrace hℓ0 v)
    (hΓ_ge : ∀ x ∈ spherePolygonTrace hℓ0 v, δ ≤ ⟪x.coeEuc, m₀⟫)
    (hΩ_ge : ∀ x ∈ Ω, δ ≤ ⟪x.coeEuc, m₀⟫) :
    let V_pts : Finset ℂ := Finset.univ.image (fun i : Fin ℓ ↦ gnomProj e₁ e₂ m₀ (v i).coeEuc)
    ∀ x ∈ Ω, gnomProj e₁ e₂ m₀ x.coeEuc ∈ interior (convexHull ℝ (V_pts : Set ℂ)) := by
  intro V_pts
  set H : Set ℂ := convexHull ℝ (V_pts : Set ℂ)
  have hH_conv : Convex ℝ H := convex_convexHull ℝ _
  have hH_comp : IsCompact H := V_pts.finite_toSet.isCompact_convexHull ℝ
  have hH_ne : H.Nonempty := ⟨gnomProj e₁ e₂ m₀ (v ⟨0, hℓ0⟩).coeEuc,
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨0, hℓ0⟩, Finset.mem_univ _, rfl⟩))⟩
  have hΓ_in_H : ∀ y ∈ spherePolygonTrace hℓ0 v, gnomProj e₁ e₂ m₀ y.coeEuc ∈ H := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    have hvi : δ ≤ ⟪(v i).coeEuc, m₀⟫ := hΓ_ge (v i)
      (Set.mem_iUnion.mpr ⟨i, left_mem_sphereGeodSeg _ _⟩)
    have hvn : δ ≤ ⟪(v (cycNextFin hℓ0 i)).coeEuc, m₀⟫ := hΓ_ge (v (cycNextFin hℓ0 i))
      (Set.mem_iUnion.mpr ⟨i, right_mem_sphereGeodSeg _ _⟩)
    have hseg := (gnomProj_mem_segment_of_geodSeg (e₁ := e₁) (e₂ := e₂) (hδ.trans_le hvi)
      (hδ.trans_le hvn) hi).2
    exact hH_conv.segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨cycNextFin hℓ0 i, Finset.mem_univ _, rfl⟩))) hseg
  obtain ⟨hinv_cont, hinv_m, _, hinv_left, hinv_right⟩ := gnomInv_props h1 h2 hm h12 h1m h2m
  let U : Set ℂ := gnomInv h1 h2 hm h12 h1m h2m ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage hinv_cont
  have hU_sub_H : U ⊆ H := by
    intro z₀ hz₀
    by_contra hz₀_not
    obtain ⟨q, hqH, hq_min⟩ := hH_comp.exists_isMinOn hH_ne
      (continuous_const.dist continuous_id).continuousOn
    set d : ℂ := z₀ - q
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hz₀_not (h ▸ hqH)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hdot_le : ∀ h ∈ H, d.re * (h - q).re + d.im * (h - q).im ≤ 0 := by
      intro h hhH
      by_contra hgt; push Not at hgt
      have hhq_ne : h - q ≠ 0 := fun h0 ↦ by rw [h0] at hgt; simp at hgt
      have hhq_pos : 0 < ‖h - q‖ ^ 2 := pow_pos (norm_pos_iff.mpr hhq_ne) 2
      set ε := min (1 : ℝ) ((d.re * (h - q).re + d.im * (h - q).im) / ‖h - q‖ ^ 2)
      have hε_pos : 0 < ε := lt_min one_pos (div_pos hgt hhq_pos)
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_mem : (1 - ε) • q + ε • h ∈ H := hH_conv hqH hhH (by linarith) hε_pos.le (by ring)
      have hmin_le : dist z₀ q ≤ dist z₀ ((1 - ε) • q + ε • h) := hq_min hε_mem
      have hsq_le : ‖d‖ ^ 2 ≤ ‖d - ε • (h - q)‖ ^ 2 := by
        have h1' : dist z₀ q = ‖d‖ := by rw [dist_eq_norm]
        have h2' : dist z₀ ((1 - ε) • q + ε • h) = ‖d - ε • (h - q)‖ := by
          rw [dist_eq_norm]; congr 1; dsimp [d]; push_cast; ring
        rw [h1', h2'] at hmin_le
        exact pow_le_pow_left₀ (norm_nonneg _) hmin_le 2
      have hnorm_d : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnorm_hq : ‖h - q‖ ^ 2 = (h - q).re ^ 2 + (h - q).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnorm_sub : ‖d - ε • (h - q)‖ ^ 2 =
          d.re ^ 2 + d.im ^ 2 - 2 * ε * (d.re * (h - q).re + d.im * (h - q).im) +
          ε ^ 2 * ((h - q).re ^ 2 + (h - q).im ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      have hε_le : ε ≤ (d.re * (h - q).re + d.im * (h - q).im) / ‖h - q‖ ^ 2 := min_le_right _ _
      have hmul : ε * ‖h - q‖ ^ 2 ≤ d.re * (h - q).re + d.im * (h - q).im :=
        (le_div_iff₀ hhq_pos).mp hε_le
      nlinarith only [hsq_le, hnorm_d, hnorm_hq, hnorm_sub, hmul, hε_pos, hgt]
    let ray : ℝ → RoundSphere 2 (0 : Euc 3) 1 := fun t ↦
      gnomInv h1 h2 hm h12 h1m h2m (z₀ + t • d)
    have hray_cont : Continuous ray :=
      hinv_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hray_avoids : ∀ t ≥ (0 : ℝ), ray t ∉ spherePolygonTrace hℓ0 v := by
      intro t ht hmem
      have hmemH := hΓ_in_H (ray t) hmem
      rw [hinv_left (z₀ + t • d)] at hmemH
      have hle := hdot_le (z₀ + t • d) hmemH
      have hsub : z₀ + t • d - q = (1 + t) • d := by
        dsimp [d]; push_cast; ring
      have hnorm_d : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsub] at hle
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hle
      have hval : d.re * ((1 + t) * d.re) + d.im * ((1 + t) * d.im) = (1 + t) * ‖d‖ ^ 2 := by
        rw [← hnorm_d]; ring
      have hpos : 0 < (1 + t) * ‖d‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hd_pos)
      linarith
    have hray_in_Ω : ∀ t ≥ (0 : ℝ), ray t ∈ Ω := by
      let S : Set ℝ := Set.Ici 0
      have hS_conn : IsPreconnected S := isPreconnected_Ici
      intro t ht
      by_contra hnot
      have hcov : S ⊆ ray ⁻¹' Ω ∪ ray ⁻¹' (closure Ω)ᶜ := fun s hs ↦ by
        by_cases hsΩ : ray s ∈ Ω
        · exact Or.inl hsΩ
        · refine Or.inr fun hcl ↦ hray_avoids s hs (hΩ_fr ⟨hcl, ?_⟩)
          rwa [hΩ_open.interior_eq]
      have h0_mem : ray 0 ∈ Ω := by simpa [ray, U] using hz₀
      have hne1 : (S ∩ ray ⁻¹' Ω).Nonempty := ⟨0, le_rfl, h0_mem⟩
      have hne2 : (S ∩ ray ⁻¹' (closure Ω)ᶜ).Nonempty :=
        ⟨t, ht, fun hcl ↦ hray_avoids t ht (hΩ_fr ⟨hcl, by rwa [hΩ_open.interior_eq]⟩)⟩
      obtain ⟨s, _, hs1, hs2⟩ := hS_conn (ray ⁻¹' Ω) (ray ⁻¹' (closure Ω)ᶜ)
        (hΩ_open.preimage hray_cont) (isClosed_closure.isOpen_compl.preimage hray_cont)
        hcov hne1 hne2
      exact hs2 (subset_closure hs1)
    set t_big := (‖z₀‖ + δ⁻¹ + 1) / ‖d‖
    have ht_big_nn : 0 ≤ t_big := by positivity
    have hge_δ := hΩ_ge (ray t_big) (hray_in_Ω t_big ht_big_nn)
    rw [hinv_m (z₀ + t_big • d)] at hge_δ
    have hnorm_z : δ⁻¹ < ‖z₀ + t_big • d‖ := by
      have htri : ‖t_big • d‖ - ‖z₀‖ ≤ ‖z₀ + t_big • d‖ := by
        have := norm_sub_norm_le (t_big • d) (-z₀)
        rw [norm_neg, sub_neg_eq_add, add_comm] at this; exact this
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_big_nn] at htri
      have hmul : t_big * ‖d‖ = ‖z₀‖ + δ⁻¹ + 1 := div_mul_cancel₀ _ hd_pos.ne'
      linarith
    have hnorm_lift : ‖z₀ + t_big • d‖ ≤ ‖gnomLift e₁ e₂ m₀ (z₀ + t_big • d)‖ := by
      have h1' := (norm_sq_gnomLift h1 h2 hm h12 h1m h2m (z₀ + t_big • d)).1
      have h2' : ‖z₀ + t_big • d‖ ^ 2 = (z₀ + t_big • d).re ^ 2 + (z₀ + t_big • d).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (z₀ + t_big • d), norm_nonneg (gnomLift e₁ e₂ m₀ (z₀ + t_big • d))]
    have hlt_δ : ‖gnomLift e₁ e₂ m₀ (z₀ + t_big • d)‖⁻¹ < δ := by
      have h1' : δ⁻¹ < ‖gnomLift e₁ e₂ m₀ (z₀ + t_big • d)‖ := hnorm_z.trans_le hnorm_lift
      have hinv := inv_strictAnti₀ (inv_pos.mpr hδ) h1'
      rwa [inv_inv] at hinv
    linarith
  have hU_sub_int : U ⊆ interior H := interior_maximal hU_sub_H hU_open
  intro x hx
  have hx_m : 0 < ⟪x.coeEuc, m₀⟫ := hδ.trans_le (hΩ_ge x hx)
  exact hU_sub_int (show gnomInv h1 h2 hm h12 h1m h2m (gnomProj e₁ e₂ m₀ x.coeEuc) ∈ Ω by
    rw [hinv_right x hx_m]; exact hx)

/-- Angle in `[0, 2π)` of a complex number `z : ℂ`. -/
def toAngle2pi (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

-- tier: T1
theorem toAngle2pi_props {z : ℂ} (hz : z ≠ 0) :
    toAngle2pi z ∈ Set.Ico 0 (2 * Real.pi) ∧
    z.re = ‖z‖ * Real.cos (toAngle2pi z) ∧
    z.im = ‖z‖ * Real.sin (toAngle2pi z) := by
  have hcos := Complex.cos_arg hz
  have hsin := Complex.sin_arg z
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hre : z.re = ‖z‖ * Real.cos (Complex.arg z) := by rw [hcos, mul_div_cancel₀ _ hzn]
  have him : z.im = ‖z‖ * Real.sin (Complex.arg z) := by rw [hsin, mul_div_cancel₀ _ hzn]
  dsimp [toAngle2pi]
  split_ifs with h0
  · exact ⟨⟨h0, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩, hre, him⟩
  · push Not at h0
    refine ⟨⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi]; exact hre
    · rw [Real.sin_add_two_pi]; exact him

-- tier: T1
/-- **Convex Hemispherical Hull Construction**: given a nonempty open set `Ω ⊆ Γᶜ` in the
hemisphere `{⟪x, m₀⟫ ≥ δ}` with `gnom '' Ω ⊆ interior H`, extracting a minimum-cardinality extreme
subset `E ⊆ V_pts` sorted by `toAngle2pi (· - z₀)` yields a `ConvexHemiSpherePoly m` (`3 ≤ m`)
whose vertices are a subset of `v`, whose open interior contains `Ω`, and whose gnomonic vertices
`u i` satisfy `u i ∉ convexHull ℝ ((E.erase (u i)) : Set ℂ)`. -/
theorem exists_convexHemiSpherePoly_of_hemisphere_polygon {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} {e₁ e₂ m₀ : Euc 3} {δ : ℝ}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (hm : ‖m₀‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, m₀⟫ = 0) (h2m : ⟪e₂, m₀⟫ = 0)
    (hc12 : cross3 e₁ e₂ = m₀) (hc2m : cross3 e₂ m₀ = e₁) (hcm1 : cross3 m₀ e₁ = e₂)
    (hδ : 0 < δ)
    {Ω : Set (RoundSphere 2 (0 : Euc 3) 1)} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_sub : Ω ⊆ (spherePolygonTrace hℓ0 v)ᶜ)
    (hΩ_fr : frontier Ω ⊆ spherePolygonTrace hℓ0 v)
    (hΓ_ge : ∀ x ∈ spherePolygonTrace hℓ0 v, δ ≤ ⟪x.coeEuc, m₀⟫)
    (hΩ_ge : ∀ x ∈ Ω, δ ≤ ⟪x.coeEuc, m₀⟫) :
    ∃ (m : ℕ) (K : ConvexHemiSpherePoly m) (orig : Fin m → Fin ℓ),
      K.m₀ = m₀ ∧
      Function.Injective orig ∧
      (∀ i : Fin m, K.v i = v (orig i)) ∧
      Ω ⊆ K.openInterior ∧
      (∀ i : Fin m, gnomProj e₁ e₂ m₀ (K.v i).coeEuc ∉
        convexHull ℝ (((Finset.univ.image (fun j : Fin m ↦
          gnomProj e₁ e₂ m₀ (K.v j).coeEuc)).erase
            (gnomProj e₁ e₂ m₀ (K.v i).coeEuc) : Finset ℂ) : Set ℂ)) := by
  let V_pts : Finset ℂ := Finset.univ.image (fun i : Fin ℓ ↦ gnomProj e₁ e₂ m₀ (v i).coeEuc)
  set H : Set ℂ := convexHull ℝ (V_pts : Set ℂ)
  have hΩ_int := gnom_image_subset_interior_convexHull hℓ0 h1 h2 hm h12 h1m h2m hδ hΩ_open hΩ_fr
    hΓ_ge hΩ_ge
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  set z₀ : ℂ := gnomProj e₁ e₂ m₀ x₀.coeEuc
  have hz₀_int : z₀ ∈ interior H := hΩ_int x₀ hx₀
  have hz₀_H : z₀ ∈ H := interior_subset hz₀_int
  obtain ⟨ρ, hρ_pos, hball_H⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
  obtain ⟨_, _, hinv_m_pos, hinv_left, hinv_right⟩ := gnomInv_props h1 h2 hm h12 h1m h2m
  have hz₀_notV : z₀ ∉ V_pts := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hxv : x₀ = v j := by
      have hvj_m : 0 < ⟪(v j).coeEuc, m₀⟫ := hδ.trans_le
        (hΓ_ge (v j) (Set.mem_iUnion.mpr ⟨j, left_mem_sphereGeodSeg _ _⟩))
      have hx0_m : 0 < ⟪x₀.coeEuc, m₀⟫ := hδ.trans_le (hΩ_ge x₀ hx₀)
      rw [← hinv_right x₀ hx0_m, ← hinv_right (v j) hvj_m]; exact congrArg _ hj.symm
    exact hΩ_sub hx₀ (hxv ▸ Set.mem_iUnion.mpr ⟨j, left_mem_sphereGeodSeg _ _⟩)
  -- Take a minimum-cardinality subset `E ⊆ V_pts` with `convexHull ℝ E = H`:
  have hex_k : ∃ k : ℕ, ∃ E : Finset ℂ, E ⊆ V_pts ∧ E.card = k ∧ convexHull ℝ (E : Set ℂ) = H :=
    ⟨V_pts.card, V_pts, Finset.Subset.rfl, rfl, rfl⟩
  classical
  set m := Nat.find hex_k
  obtain ⟨E, hE_sub, hE_card, hE_hull⟩ := Nat.find_spec hex_k
  have hE_min : ∀ e ∈ E, e ∉ convexHull ℝ ((E.erase e : Finset ℂ) : Set ℂ) := by
    intro e he hmem
    have hsub_hull : (E : Set ℂ) ⊆ convexHull ℝ ((E.erase e : Finset ℂ) : Set ℂ) := by
      intro x hx
      by_cases hxe : x = e
      · exact hxe ▸ hmem
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxe, hx⟩))
    have hEq : convexHull ℝ ((E.erase e : Finset ℂ) : Set ℂ) = H :=
      le_antisymm (hE_hull ▸ convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset e E)))
        (hE_hull ▸ convexHull_min hsub_hull (convex_convexHull ℝ _))
    have hlt : (E.erase e).card < m := by
      have hpos : 0 < E.card := Finset.card_pos.mpr ⟨e, he⟩
      rw [Finset.card_erase_of_mem he]; omega
    exact Nat.find_min hex_k hlt ⟨E.erase e, (Finset.erase_subset e E).trans hE_sub, rfl, hEq⟩
  -- Prove `3 ≤ m` (an affine line cannot contain `Metric.ball z₀ ρ`):
  have hm3 : 3 ≤ m := by
    by_contra hlt3
    have hm_le2 : E.card ≤ 2 := by omega
    have hex_line : ∃ a b : ℂ, ∀ e ∈ E, ∃ t : ℝ, e = a + t • b := by
      rcases Nat.le_succ_iff.mp hm_le2 with hle1 | hc2
      · rcases Nat.eq_zero_or_pos E.card with hc0 | hpos
        · rw [Finset.card_eq_zero] at hc0; rw [hc0] at hE_hull
          rw [Finset.coe_empty, convexHull_empty] at hE_hull
          have : z₀ ∈ (∅ : Set ℂ) := hE_hull ▸ hz₀_H; exact this.elim
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show E.card = 1 by omega)
          exact ⟨a, 0, fun e he ↦ ⟨0, by rw [ha, Finset.mem_singleton] at he; simp [he]⟩⟩
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc2
        exact ⟨a, b - a, fun e he ↦ by
          rw [hab, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩⟩
    obtain ⟨a, b, hline⟩ := hex_line
    let L_aff : Set ℂ := {w | ∃ t : ℝ, w = a + t • b}
    have hL_conv : Convex ℝ L_aff := by
      rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ c₁ c₂ _ _ hsum
      refine ⟨c₁ * t₁ + c₂ * t₂, ?_⟩
      simp only [smul_add, smul_smul, add_smul]
      have ha1 : c₁ • a + c₂ • a = a := by rw [← add_smul, hsum, one_smul]
      calc c₁ • a + (c₁ * t₁) • b + (c₂ • a + (c₂ * t₂) • b)
          = (c₁ • a + c₂ • a) + ((c₁ * t₁) • b + (c₂ * t₂) • b) := by abel
        _ = a + ((c₁ * t₁) • b + (c₂ * t₂) • b) := by rw [ha1]
    have hH_sub_L : H ⊆ L_aff := hE_hull ▸ convexHull_min (fun e he ↦ hline e he) hL_conv
    obtain ⟨t₀, ht₀⟩ := hH_sub_L hz₀_H
    let u_perp : ℂ := if b = 0 then 1 else (‖b‖⁻¹ : ℝ) • (⟨-b.im, b.re⟩ : ℂ)
    have hu_norm : ‖u_perp‖ = 1 := by
      dsimp [u_perp]; split_ifs with hb0
      · simp
      · have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have hsq : ‖(⟨-b.im, b.re⟩ : ℂ)‖ = ‖b‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hbn), hsq, inv_mul_cancel₀ hbn.ne']
    have hu_mem : z₀ + (ρ / 2 : ℝ) • u_perp ∈ H := hball_H (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm, mul_one]
      linarith)
    obtain ⟨t₁, ht₁⟩ := hH_sub_L hu_mem
    have hdiff : (ρ / 2 : ℝ) • u_perp = (t₁ - t₀) • b := by
      rw [ht₀] at ht₁
      have h1 : (ρ / 2 : ℝ) • u_perp = (a + t₁ • b) - (a + t₀ • b) := by
        rw [← ht₁]; abel
      rw [h1, add_sub_add_left_eq_sub, sub_smul]
    by_cases hb0 : b = 0
    · rw [hb0, smul_zero] at hdiff
      have h1 := congrArg norm hdiff
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu_norm, mul_one, norm_zero] at h1
      linarith
    · have hdot := congrArg (fun w : ℂ ↦ w.re * (-b.im) + w.im * b.re) hdiff
      have hrhs : ((t₁ - t₀) • b).re * (-b.im) + ((t₁ - t₀) • b).im * b.re = 0 := by
        simp [Complex.real_smul]; ring
      have hlhs : ((ρ / 2 : ℝ) • u_perp).re * (-b.im) + ((ρ / 2 : ℝ) • u_perp).im * b.re =
          (ρ / 2) * ‖b‖ := by
        have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have hsq : b.im ^ 2 + b.re ^ 2 = ‖b‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        simp only [u_perp, hb0, ↓reduceIte, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have : ρ / 2 * (‖b‖⁻¹ * -b.im) * -b.im + ρ / 2 * (‖b‖⁻¹ * b.re) * b.re =
            (ρ / 2) * ‖b‖⁻¹ * (b.im ^ 2 + b.re ^ 2) := by ring
        rw [this, hsq]; field_simp [hbn.ne']
      rw [hlhs, hrhs] at hdot
      exact (mul_pos (by positivity) (norm_pos_iff.mpr hb0)).ne' hdot
  have hm0 : 0 < m := by omega
  -- Distinct points of `E` have distinct angles `toAngle2pi (e - z₀)`:
  have hE_ne_z0 : ∀ e ∈ E, e - z₀ ≠ 0 := fun e he h0 ↦
    hz₀_notV (hE_sub (sub_eq_zero.mp h0 ▸ he))
  have hang_inj : Set.InjOn (fun e : ℂ ↦ toAngle2pi (e - z₀)) (E : Set ℂ) := by
    intro a ha b hb heq
    dsimp only at heq
    by_contra hne
    obtain ⟨_, ha_re, ha_im⟩ := toAngle2pi_props (hE_ne_z0 a ha)
    obtain ⟨_, hb_re, hb_im⟩ := toAngle2pi_props (hE_ne_z0 b hb)
    have hna : 0 < ‖a - z₀‖ := norm_pos_iff.mpr (hE_ne_z0 a ha)
    have hnb : 0 < ‖b - z₀‖ := norm_pos_iff.mpr (hE_ne_z0 b hb)
    have hcol : a - z₀ = (‖a - z₀‖ / ‖b - z₀‖) • (b - z₀) := by
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [ha_re, hb_re, heq]; field_simp [hnb.ne']
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        rw [ha_im, hb_im, heq]; field_simp [hnb.ne']
    have hne_norm : ‖a - z₀‖ ≠ ‖b - z₀‖ := fun hEq ↦ by
      rw [hEq, div_self hnb.ne', one_smul] at hcol
      exact hne (sub_left_injective hcol)
    rcases lt_or_gt_of_ne hne_norm with hlt | hgt
    · set c := ‖a - z₀‖ / ‖b - z₀‖
      have hc0 : 0 < c := div_pos hna hnb
      have hc1 : c < 1 := (div_lt_one hnb).mpr hlt
      have hcomb : (1 - c) • z₀ + ∑ x ∈ E.erase a, (if x = b then c else 0) • x = a := by
        have hb_mem : b ∈ E.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq' (E.erase a) b (fun x ↦ c • x), ite_eq_left hb_mem]
        have h1 : a = z₀ + c • (b - z₀) := eq_add_of_sub_eq' hcol
        rw [h1, sub_smul, one_smul, smul_sub]; abel
      exact hE_min a ha (minimal_hull_not_mem_insert ha (hE_hull.symm ▸ hz₀_H)
        (by linarith) (by linarith) (fun x _ ↦ by split_ifs <;> linarith)
        (by rw [Finset.sum_ite_eq' (E.erase a) b (fun _ ↦ c),
              ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩)]; ring) hcomb)
    · set c := ‖b - z₀‖ / ‖a - z₀‖
      have hc0 : 0 < c := div_pos hnb hna
      have hc1 : c < 1 := (div_lt_one hna).mpr hgt
      have hcol' : b - z₀ = c • (a - z₀) := by
        rw [hcol, smul_smul]; dsimp [c]; field_simp [hna.ne', hnb.ne']; simp
      have hcomb : (1 - c) • z₀ + ∑ x ∈ E.erase b, (if x = a then c else 0) • x = b := by
        have ha_mem : a ∈ E.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq' (E.erase b) a (fun x ↦ c • x), ite_eq_left ha_mem]
        have h1 : b = z₀ + c • (a - z₀) := eq_add_of_sub_eq' hcol'
        rw [h1, sub_smul, one_smul, smul_sub]; abel
      exact hE_min b hb (minimal_hull_not_mem_insert hb (hE_hull.symm ▸ hz₀_H)
        (by linarith) (by linarith) (fun x _ ↦ by split_ifs <;> linarith)
        (by rw [Finset.sum_ite_eq' (E.erase b) a (fun _ ↦ c),
              ite_eq_left (Finset.mem_erase.mpr ⟨hne, ha⟩)]; ring) hcomb)
  -- Sort `E` strictly increasingly by `toAngle2pi (e - z₀)`:
  let Ang : Finset ℝ := E.image (fun e ↦ toAngle2pi (e - z₀))
  have hAng_card : Ang.card = m := (Finset.card_image_of_injOn hang_inj).trans hE_card
  let φ_emb : Fin m ↪o ℝ := Ang.orderEmbOfFin hAng_card
  have hφ_mem : ∀ i : Fin m, ∃ e ∈ E, toAngle2pi (e - z₀) = φ_emb i := fun i ↦
    Finset.mem_image.mp (Ang.orderEmbOfFin_mem hAng_card i)
  choose u hu_mem hu_ang using hφ_mem
  have hu_inj : Function.Injective u := fun i j hij ↦
    φ_emb.injective (by rw [← hu_ang i, ← hu_ang j, hij])
  have hu_img : Finset.univ.image u = E := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem i
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hE_card]
  -- Consecutive cyclic angular gaps `Δ i ∈ (0, π)`:
  let Δ : Fin m → ℝ := fun i ↦
    if i.1 + 1 < m then φ_emb (cycNextFin hm0 i) - φ_emb i
    else φ_emb ⟨0, hm0⟩ + 2 * Real.pi - φ_emb i
  have hφ_Ico : ∀ i : Fin m, φ_emb i ∈ Set.Ico 0 (2 * Real.pi) := fun i ↦
    hu_ang i ▸ (toAngle2pi_props (hE_ne_z0 (u i) (hu_mem i))).1
  have hΔ_pos : ∀ i : Fin m, 0 < Δ i := fun i ↦ by
    dsimp [Δ]; split_ifs with hlt
    · have hlt_f : i < cycNextFin hm0 i := Fin.lt_def.mpr (by
        dsimp [cycNextFin]; rw [Nat.mod_eq_of_lt hlt]; omega)
      linarith [φ_emb.strictMono hlt_f]
    · linarith [(hφ_Ico ⟨0, hm0⟩).1, (hφ_Ico i).2]
  have hΔ_lt_pi : ∀ i : Fin m, Δ i < Real.pi := by
    intro i; by_contra hge; push Not at hge
    let n_p : ℂ := ⟨-Real.sin (φ_emb i), Real.cos (φ_emb i)⟩
    have hn_u : ‖n_p‖ = 1 := by
      have hsq : ‖n_p‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [n_p]
        linarith [Real.sin_sq_add_cos_sq (φ_emb i)]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg n_p])
    have hle_half : ∀ k : Fin m, (u k - z₀).re * n_p.re + (u k - z₀).im * n_p.im ≤ 0 := by
      intro k
      obtain ⟨_, hk_re, hk_im⟩ := toAngle2pi_props (hE_ne_z0 (u k) (hu_mem k))
      rw [hu_ang k] at hk_re hk_im
      have hval : (u k - z₀).re * n_p.re + (u k - z₀).im * n_p.im =
          ‖u k - z₀‖ * Real.sin (φ_emb k - φ_emb i) := by
        rw [hk_re, hk_im]; dsimp [n_p]; rw [Real.sin_sub]; ring
      rw [hval]
      refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
      dsimp [Δ] at hge; split_ifs at hge with hlt
      · have hnxt_val : (cycNextFin hm0 i).1 = i.1 + 1 := by
          dsimp [cycNextFin]; exact Nat.mod_eq_of_lt hlt
        by_cases hki : k.1 ≤ i.1
        · have hφ_le : φ_emb k ≤ φ_emb i := φ_emb.monotone (Fin.le_iff_val_le_val.mpr hki)
          have hφi_lt : φ_emb i < Real.pi := by linarith [(hφ_Ico (cycNextFin hm0 i)).2]
          have hsin_nn : 0 ≤ Real.sin (φ_emb i - φ_emb k) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hφ_Ico k).1])
          rw [show φ_emb k - φ_emb i = -(φ_emb i - φ_emb k) by ring, Real.sin_neg]; linarith
        · have hge_n : cycNextFin hm0 i ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
          have hφ_ge : φ_emb (cycNextFin hm0 i) ≤ φ_emb k := φ_emb.monotone hge_n
          have hsin_nn : 0 ≤ Real.sin (φ_emb k - φ_emb i - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [(hφ_Ico k).2, (hφ_Ico i).1])
          rw [Real.sin_sub_pi] at hsin_nn; linarith
      · have hi_last : i.1 = m - 1 := by have := i.2; omega
        have h0_le : φ_emb ⟨0, hm0⟩ ≤ φ_emb k :=
          φ_emb.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
        have hk_le : φ_emb k ≤ φ_emb i :=
          φ_emb.monotone (Fin.le_iff_val_le_val.mpr (by have := k.2; omega))
        have hsin_nn : 0 ≤ Real.sin (φ_emb i - φ_emb k) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [show φ_emb k - φ_emb i = -(φ_emb i - φ_emb k) by ring, Real.sin_neg]; linarith
    have hH_half : ∀ w ∈ H, (w - z₀).re * n_p.re + (w - z₀).im * n_p.im ≤ 0 := by
      have hconv_hp : Convex ℝ {w : ℂ | (w - z₀).re * n_p.re + (w - z₀).im * n_p.im ≤ 0} := by
        intro x hx y hy a b ha hb hab
        change ((a • x + b • y) - z₀).re * n_p.re + ((a • x + b • y) - z₀).im * n_p.im ≤ 0
        have heq : ((a • x + b • y) - z₀).re * n_p.re + ((a • x + b • y) - z₀).im * n_p.im =
            a * ((x - z₀).re * n_p.re + (x - z₀).im * n_p.im) +
            b * ((y - z₀).re * n_p.re + (y - z₀).im * n_p.im) := by
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          linear_combination (z₀.re * n_p.re + z₀.im * n_p.im) * hab
        rw [heq]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
          (mul_nonpos_of_nonneg_of_nonpos hb hy)
      refine hE_hull ▸ convexHull_min (fun e he ↦ ?_) hconv_hp
      rw [← hu_img] at he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hle_half k
    have hw_mem : z₀ + (ρ / 2 : ℝ) • n_p ∈ H := hball_H (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hn_u, mul_one]; linarith)
    have hle0 := hH_half _ hw_mem
    have hval : (z₀ + (ρ / 2 : ℝ) • n_p - z₀).re * n_p.re +
        (z₀ + (ρ / 2 : ℝ) • n_p - z₀).im * n_p.im = ρ / 2 := by
      rw [add_sub_cancel_left]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hsc := Real.sin_sq_add_cos_sq (φ_emb i); dsimp [n_p]; linear_combination (ρ / 2) * hsc
    linarith
  -- Strict convexity `0 < orient2D (u i) (u (cycNext i)) (u k)` for `k ≠ i, cycNext i`:
  have horient_strict : ∀ (i k : Fin m), k ≠ i → k ≠ cycNextFin hm0 i →
      0 < orient2D (u i) (u (cycNextFin hm0 i)) (u k) := by
    intro i k hki hkni
    set j := cycNextFin hm0 i
    set a := u i - z₀; set b := u j - z₀; set c := u k - z₀
    have ha_ne : a ≠ 0 := hE_ne_z0 (u i) (hu_mem i)
    have hb_ne : b ≠ 0 := hE_ne_z0 (u j) (hu_mem j)
    have hc_ne : c ≠ 0 := hE_ne_z0 (u k) (hu_mem k)
    obtain ⟨_, ha_re, ha_im⟩ := toAngle2pi_props ha_ne
    obtain ⟨_, hb_re, hb_im⟩ := toAngle2pi_props hb_ne
    obtain ⟨_, hc_re, hc_im⟩ := toAngle2pi_props hc_ne
    rw [hu_ang i] at ha_re ha_im; rw [hu_ang j] at hb_re hb_im; rw [hu_ang k] at hc_re hc_im
    set D := a.re * b.im - a.im * b.re
    have hD_eq : D = ‖a‖ * ‖b‖ * Real.sin (Δ i) := by
      dsimp [D, Δ]; rw [ha_re, ha_im, hb_re, hb_im]
      split_ifs with hlt
      · rw [Real.sin_sub]; ring
      · rw [show φ_emb ⟨0, hm0⟩ + 2 * Real.pi - φ_emb i =
          (φ_emb j - φ_emb i) + 2 * Real.pi by
            have hj0 : j = ⟨0, hm0⟩ := Fin.ext (by
              dsimp [j, cycNextFin]; rw [show i.1 + 1 = m by have := i.2; omega, Nat.mod_self])
            rw [hj0]; ring,
          Real.sin_add_two_pi, Real.sin_sub]; ring
    have hD_pos : 0 < D := by
      rw [hD_eq]
      exact mul_pos (mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne))
        (Real.sin_pos_of_pos_of_lt_pi (hΔ_pos i) (hΔ_lt_pi i))
    set α := (c.re * b.im - c.im * b.re) / D
    set β := (a.re * c.im - a.im * c.re) / D
    have hc_comb : c = α • a + β • b := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        dsimp [α, β]; field_simp [hD_pos.ne']; dsimp [D]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        dsimp [α, β]; field_simp [hD_pos.ne']; dsimp [D]; ring
    have hor_eq : orient2D (u i) (u j) (u k) = D * (1 - α - β) := by
      have hu1 : u j - u i = b - a := by dsimp [a, b]; abel
      have hu2 : u k - u i = c - a := by dsimp [a, c]; abel
      dsimp [orient2D]
      have hre1 : (u j).re - (u i).re = b.re - a.re := by simpa using congrArg Complex.re hu1
      have him1 : (u j).im - (u i).im = b.im - a.im := by simpa using congrArg Complex.im hu1
      have hre2 : (u k).re - (u i).re = c.re - a.re := by simpa using congrArg Complex.re hu2
      have him2 : (u k).im - (u i).im = c.im - a.im := by simpa using congrArg Complex.im hu2
      rw [hre1, him1, hre2, him2]; dsimp [α, β]; field_simp [hD_pos.ne']; dsimp [D]; ring
    have hnot_both_nn : ¬(0 ≤ α ∧ 0 ≤ β) := by
      rintro ⟨hα_nn, hβ_nn⟩
      have hsin1 : 0 ≤ Real.sin (φ_emb k - φ_emb i) := by
        have h1' : a.re * c.im - a.im * c.re = ‖a‖ * ‖c‖ * Real.sin (φ_emb k - φ_emb i) := by
          rw [ha_re, ha_im, hc_re, hc_im, Real.sin_sub]; ring
        have h2' : 0 ≤ a.re * c.im - a.im * c.re := (div_nonneg_iff.mp hβ_nn).elim
          (fun h ↦ h.1) (fun h ↦ absurd hD_pos (not_lt.mpr h.2))
        rw [h1'] at h2'
        exact nonneg_of_mul_nonneg_right h2'
          (mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hc_ne))
      have hsin2 : 0 ≤ Real.sin (φ_emb j - φ_emb k) := by
        have h1' : c.re * b.im - c.im * b.re = ‖c‖ * ‖b‖ * Real.sin (φ_emb j - φ_emb k) := by
          rw [hc_re, hc_im, hb_re, hb_im, Real.sin_sub]; ring
        have h2' : 0 ≤ c.re * b.im - c.im * b.re := (div_nonneg_iff.mp hα_nn).elim
          (fun h ↦ h.1) (fun h ↦ absurd hD_pos (not_lt.mpr h.2))
        rw [h1'] at h2'
        exact nonneg_of_mul_nonneg_right h2'
          (mul_pos (norm_pos_iff.mpr hc_ne) (norm_pos_iff.mpr hb_ne))
      let δ₁ := if φ_emb i ≤ φ_emb k then φ_emb k - φ_emb i else φ_emb k + 2 * Real.pi - φ_emb i
      let δ₂ := if φ_emb k ≤ φ_emb j then φ_emb j - φ_emb k else φ_emb j + 2 * Real.pi - φ_emb k
      have hδ₁_le_pi : δ₁ ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hlt2pi : δ₁ < 2 * Real.pi := by
          dsimp [δ₁]; split_ifs with hle
          · linarith [(hφ_Ico k).2, (hφ_Ico i).1]
          · linarith
        have hneg : Real.sin δ₁ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < δ₁ - Real.pi by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        have heq : Real.sin δ₁ = Real.sin (φ_emb k - φ_emb i) := by
          dsimp [δ₁]; split_ifs
          · rfl
          · rw [show φ_emb k + 2 * Real.pi - φ_emb i = (φ_emb k - φ_emb i) + 2 * Real.pi by ring,
              Real.sin_add_two_pi]
        linarith
      have hδ₂_le_pi : δ₂ ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hlt2pi : δ₂ < 2 * Real.pi := by
          dsimp [δ₂]; split_ifs with hle
          · linarith [(hφ_Ico j).2, (hφ_Ico k).1]
          · linarith
        have hneg : Real.sin δ₂ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < δ₂ - Real.pi by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        have heq : Real.sin δ₂ = Real.sin (φ_emb j - φ_emb k) := by
          dsimp [δ₂]; split_ifs
          · rfl
          · rw [show φ_emb j + 2 * Real.pi - φ_emb k = (φ_emb j - φ_emb k) + 2 * Real.pi by ring,
              Real.sin_add_two_pi]
        linarith
      have hsum_δ : δ₁ + δ₂ = Δ i + 2 * Real.pi := by
        dsimp [δ₁, δ₂, Δ]
        have hne_ik : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        have hne_jk : k.1 ≠ j.1 := fun h ↦ hkni (Fin.ext h)
        by_cases hlt : i.1 + 1 < m
        · rw [ite_eq_left hlt]
          have hjv : j.1 = i.1 + 1 := by dsimp [j, cycNextFin]; exact Nat.mod_eq_of_lt hlt
          by_cases hki_lt : k.1 < i.1
          · have h1' : ¬(φ_emb i ≤ φ_emb k) := not_le.mpr (φ_emb.strictMono (Fin.lt_def.mpr hki_lt))
            have h2' : φ_emb k ≤ φ_emb j := φ_emb.monotone (Fin.le_iff_val_le_val.mpr (by omega))
            rw [ite_eq_right h1', ite_eq_left h2']; ring
          · have hgt_j : j.1 < k.1 := by omega
            have h1' : φ_emb i ≤ φ_emb k := φ_emb.monotone (Fin.le_iff_val_le_val.mpr (by omega))
            have h2' : ¬(φ_emb k ≤ φ_emb j) := not_le.mpr (φ_emb.strictMono (Fin.lt_def.mpr hgt_j))
            rw [ite_eq_left h1', ite_eq_right h2']; ring
        · rw [ite_eq_right hlt]
          have hj0 : j = ⟨0, hm0⟩ := Fin.ext (by
            dsimp [j, cycNextFin]; rw [show i.1 + 1 = m by have := i.2; omega, Nat.mod_self])
          have hki_lt : k.1 < i.1 := by have := k.2; have := i.2; omega
          have h0_lt_k : (0 : ℕ) < k.1 := by
            have : k.1 ≠ 0 := by intro h0; exact hkni (Fin.ext (by rw [hj0]; exact h0))
            omega
          have h1' : ¬(φ_emb i ≤ φ_emb k) := not_le.mpr (φ_emb.strictMono (Fin.lt_def.mpr hki_lt))
          have h2' : ¬(φ_emb k ≤ φ_emb j) :=
            not_le.mpr (φ_emb.strictMono (Fin.lt_def.mpr (by rw [hj0]; exact h0_lt_k)))
          rw [ite_eq_right h1', ite_eq_right h2', hj0]; ring
      linarith [hΔ_pos i]
    by_contra hle; push Not at hle
    have hab_ge1 : 1 ≤ α + β := by
      rw [hor_eq] at hle; nlinarith only [hle, hD_pos]
    by_cases hα_neg : α < 0
    · have hβ_gt1 : 1 < β := by linarith
      have hj_ne_i : u j ≠ u i := fun h ↦ by
        have hij := hu_inj h; have hval := congrArg Fin.val hij
        dsimp [j, cycNextFin] at hval; have hi := i.2
        by_cases hlt : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hval; omega
      have hj_ne_k : u j ≠ u k := fun h ↦ hkni (hu_inj h).symm
      have hi_ne_k : u i ≠ u k := fun h ↦ hki (hu_inj h).symm
      let μ : ℂ → ℝ := fun x ↦ if x = u k then 1 / β else if x = u i then -α / β else 0
      have hμ_sum : ∑ x ∈ E.erase (u j), μ x = (1 - α) / β := by
        have hk_m : u k ∈ E.erase (u j) := Finset.mem_erase.mpr ⟨Ne.symm hj_ne_k, hu_mem k⟩
        have hi_m : u i ∈ (E.erase (u j)).erase (u k) :=
          Finset.mem_erase.mpr ⟨hi_ne_k, Finset.mem_erase.mpr ⟨Ne.symm hj_ne_i, hu_mem i⟩⟩
        rw [← Finset.add_sum_erase _ μ hk_m, ← Finset.add_sum_erase _ μ hi_m]
        have h0 : ∑ x ∈ ((E.erase (u j)).erase (u k)).erase (u i), μ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 : x ≠ u i := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ u k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [μ, hx1, hx2]
        rw [h0, add_zero]; simp only [μ, ↓reduceIte, hi_ne_k]; ring
      have hμ_comb : ((α + β - 1) / β) • z₀ + ∑ x ∈ E.erase (u j), μ x • x = u j := by
        have hk_m : u k ∈ E.erase (u j) := Finset.mem_erase.mpr ⟨Ne.symm hj_ne_k, hu_mem k⟩
        have hi_m : u i ∈ (E.erase (u j)).erase (u k) :=
          Finset.mem_erase.mpr ⟨hi_ne_k, Finset.mem_erase.mpr ⟨Ne.symm hj_ne_i, hu_mem i⟩⟩
        rw [← Finset.add_sum_erase _ (fun x ↦ μ x • x) hk_m,
          ← Finset.add_sum_erase _ (fun x ↦ μ x • x) hi_m]
        have h0 : ∑ x ∈ ((E.erase (u j)).erase (u k)).erase (u i), μ x • x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 : x ≠ u i := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ u k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [μ, hx1, hx2]
        rw [h0, add_zero]; simp only [μ, ↓reduceIte, hi_ne_k]
        have hb_eq : b = (1 / β) • c + (-α / β) • a := by
          have h1' := congrArg (fun w : ℂ ↦ (1 / β) • w) hc_comb
          rw [smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ (by linarith : β ≠ 0),
            one_smul] at h1'
          rw [← sub_eq_iff_eq_add'] at h1'
          rw [← h1', one_div, show -α / β = -(β⁻¹ * α) by ring, neg_smul, sub_eq_add_neg]
        have huj : u j = z₀ + b := by dsimp [b]; abel
        have huk : u k = z₀ + c := by dsimp [c]; abel
        have hui : u i = z₀ + a := by dsimp [a]; abel
        rw [huj, huk, hui, hb_eq, smul_add, smul_add]
        have hz_c : ((α + β - 1) / β) • z₀ + (1 / β) • z₀ + (-α / β) • z₀ = z₀ := by
          rw [← add_smul, ← add_smul]
          have : (α + β - 1) / β + 1 / β + -α / β = 1 := by
            field_simp [(by linarith : β ≠ 0)]; ring
          rw [this, one_smul]
        calc ((α + β - 1) / β) • z₀ + ((1 / β) • z₀ + (1 / β) • c + ((-α / β) • z₀ + (-α / β) • a))
            = (((α + β - 1) / β) • z₀ + (1 / β) • z₀ + (-α / β) • z₀) +
                ((1 / β) • c + (-α / β) • a) := by abel
          _ = z₀ + ((1 / β) • c + (-α / β) • a) := by rw [hz_c]
      exact hE_min (u j) (hu_mem j) (minimal_hull_not_mem_insert (hu_mem j)
        (hE_hull.symm ▸ hz₀_H) (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith))
        (fun x _ ↦ by
          dsimp [μ]; split_ifs
          · exact div_nonneg zero_le_one (by linarith)
          · exact div_nonneg (by linarith) (by linarith)
          · exact le_rfl)
        (by rw [hμ_sum]; field_simp [(by linarith : β ≠ 0)]; ring) hμ_comb)
    · have hβ_neg : β < 0 := by
        by_contra hge; push Not at hge; exact hnot_both_nn ⟨not_lt.mp hα_neg, hge⟩
      have hα_gt1 : 1 < α := by linarith
      have hi_ne_j : u i ≠ u j := fun h ↦ by
        have hij := hu_inj h; have hval := congrArg Fin.val hij
        dsimp [j, cycNextFin] at hval; have hi := i.2
        by_cases hlt : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hval; omega
      have hi_ne_k : u i ≠ u k := fun h ↦ hki (hu_inj h).symm
      have hj_ne_k : u j ≠ u k := fun h ↦ hkni (hu_inj h).symm
      let μ : ℂ → ℝ := fun x ↦ if x = u k then 1 / α else if x = u j then -β / α else 0
      have hμ_sum : ∑ x ∈ E.erase (u i), μ x = (1 - β) / α := by
        have hk_m : u k ∈ E.erase (u i) := Finset.mem_erase.mpr ⟨Ne.symm hi_ne_k, hu_mem k⟩
        have hj_m : u j ∈ (E.erase (u i)).erase (u k) :=
          Finset.mem_erase.mpr ⟨hj_ne_k, Finset.mem_erase.mpr ⟨Ne.symm hi_ne_j, hu_mem j⟩⟩
        rw [← Finset.add_sum_erase _ μ hk_m, ← Finset.add_sum_erase _ μ hj_m]
        have h0 : ∑ x ∈ ((E.erase (u i)).erase (u k)).erase (u j), μ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 : x ≠ u j := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ u k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [μ, hx1, hx2]
        rw [h0, add_zero]; simp only [μ, ↓reduceIte, hj_ne_k]; ring
      have hμ_comb : ((α + β - 1) / α) • z₀ + ∑ x ∈ E.erase (u i), μ x • x = u i := by
        have hk_m : u k ∈ E.erase (u i) := Finset.mem_erase.mpr ⟨Ne.symm hi_ne_k, hu_mem k⟩
        have hj_m : u j ∈ (E.erase (u i)).erase (u k) :=
          Finset.mem_erase.mpr ⟨hj_ne_k, Finset.mem_erase.mpr ⟨Ne.symm hi_ne_j, hu_mem j⟩⟩
        rw [← Finset.add_sum_erase _ (fun x ↦ μ x • x) hk_m,
          ← Finset.add_sum_erase _ (fun x ↦ μ x • x) hj_m]
        have h0 : ∑ x ∈ ((E.erase (u i)).erase (u k)).erase (u j), μ x • x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 : x ≠ u j := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ u k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [μ, hx1, hx2]
        rw [h0, add_zero]; simp only [μ, ↓reduceIte, hj_ne_k]
        have ha_eq : a = (1 / α) • c + (-β / α) • b := by
          have h1' := congrArg (fun w : ℂ ↦ (1 / α) • w) hc_comb
          rw [smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ (by linarith : α ≠ 0),
            one_smul] at h1'
          rw [← sub_eq_iff_eq_add] at h1'
          rw [← h1', one_div, show -β / α = -(α⁻¹ * β) by ring, neg_smul, sub_eq_add_neg]
        have hui : u i = z₀ + a := by dsimp [a]; abel
        have huk : u k = z₀ + c := by dsimp [c]; abel
        have huj : u j = z₀ + b := by dsimp [b]; abel
        rw [hui, huk, huj, ha_eq, smul_add, smul_add]
        have hz_c : ((α + β - 1) / α) • z₀ + (1 / α) • z₀ + (-β / α) • z₀ = z₀ := by
          rw [← add_smul, ← add_smul]
          have : (α + β - 1) / α + 1 / α + -β / α = 1 := by
            field_simp [(by linarith : α ≠ 0)]; ring
          rw [this, one_smul]
        calc ((α + β - 1) / α) • z₀ + ((1 / α) • z₀ + (1 / α) • c + ((-β / α) • z₀ + (-β / α) • b))
            = (((α + β - 1) / α) • z₀ + (1 / α) • z₀ + (-β / α) • z₀) +
                ((1 / α) • c + (-β / α) • b) := by abel
          _ = z₀ + ((1 / α) • c + (-β / α) • b) := by rw [hz_c]
      exact hE_min (u i) (hu_mem i) (minimal_hull_not_mem_insert (hu_mem i)
        (hE_hull.symm ▸ hz₀_H) (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith))
        (fun x _ ↦ by
          dsimp [μ]; split_ifs
          · exact div_nonneg zero_le_one (by linarith)
          · exact div_nonneg (by linarith) (by linarith)
          · exact le_rfl)
        (by rw [hμ_sum]; field_simp [(by linarith : α ≠ 0)]; ring) hμ_comb)
  -- Lift `u` to `K : ConvexHemiSpherePoly m` and verify `orig`, `Ω ⊆ K.openInterior`, minimality:
  have horig_ex : ∀ i : Fin m, ∃ j : Fin ℓ, gnomProj e₁ e₂ m₀ (v j).coeEuc = u i := fun i ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp (hE_sub (hu_mem i)); ⟨j, hj⟩
  choose orig horig using horig_ex
  have horig_inj : Function.Injective orig := fun i j hij ↦
    hu_inj (by rw [← horig i, ← horig j, hij])
  have hv_m_pos : ∀ i : Fin m, 0 < ⟪(v (orig i)).coeEuc, m₀⟫ := fun i ↦
    hδ.trans_le (hΓ_ge (v (orig i)) (Set.mem_iUnion.mpr ⟨orig i, left_mem_sphereGeodSeg _ _⟩))
  let K : ConvexHemiSpherePoly m :=
    { hm := hm3
      m₀ := m₀
      hm₀ := hm
      v := fun i ↦ v (orig i)
      hv_hemi := hv_m_pos
      hstrict := fun i k hki hkni ↦ by
        rw [inner_cross3_eq_gnom_orient2D h1 h2 hm h12 h1m h2m hc12 hc2m hcm1
          (hv_m_pos i) (hv_m_pos (cycNextFin hm0 i)) (hv_m_pos k), horig i, horig _, horig k]
        exact mul_pos (mul_pos (mul_pos (hv_m_pos i) (hv_m_pos _)) (hv_m_pos k))
          (horient_strict i k hki hkni) }
  have hΩ_sub_K : Ω ⊆ K.openInterior := by
    intro x hx i
    have hxm : 0 < ⟪x.coeEuc, m₀⟫ := hδ.trans_le (hΩ_ge x hx)
    have hzx_int : gnomProj e₁ e₂ m₀ x.coeEuc ∈ interior H := hΩ_int x hx
    obtain ⟨r_x, hr_x, hball_x⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzx_int)
    have hor_H : ∀ w ∈ H, 0 ≤ orient2D (u i) (u (cycNextFin hm0 i)) w := by
      have hconv_or : Convex ℝ {w : ℂ | 0 ≤ orient2D (u i) (u (cycNextFin hm0 i)) w} := by
        intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
        change 0 ≤ orient2D (u i) (u (cycNextFin hm0 i)) (c₁ • a + c₂ • b)
        have hlin : orient2D (u i) (u (cycNextFin hm0 i)) (c₁ • a + c₂ • b) =
            c₁ * orient2D (u i) (u (cycNextFin hm0 i)) a +
            c₂ * orient2D (u i) (u (cycNextFin hm0 i)) b := by
          dsimp [orient2D]
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          linear_combination ((u (cycNextFin hm0 i)).re * (u i).im -
            (u (cycNextFin hm0 i)).im * (u i).re) * hsum
        rw [hlin]; exact add_nonneg (mul_nonneg hc₁ ha) (mul_nonneg hc₂ hb)
      refine hE_hull ▸ convexHull_min (fun e he ↦ ?_) hconv_or
      rw [← hu_img] at he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      by_cases h1' : k = i
      · subst h1'; dsimp [orient2D]; ring_nf; exact le_rfl
      · by_cases h2' : k = cycNextFin hm0 i
        · subst h2'; dsimp [orient2D]; ring_nf; exact le_rfl
        · exact (horient_strict i k h1' h2').le
    set d_e : ℂ := u (cycNextFin hm0 i) - u i
    have hd_e_ne : d_e ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have heq := hu_inj h; have hval := congrArg Fin.val heq
      dsimp [cycNextFin] at hval; have hi := i.2
      by_cases hlt : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hval; omega
    have hd_e_pos : 0 < ‖d_e‖ := norm_pos_iff.mpr hd_e_ne
    let n_e : ℂ := (‖d_e‖⁻¹ : ℝ) • (⟨d_e.im, -d_e.re⟩ : ℂ)
    have hne_u : ‖n_e‖ = 1 := by
      have hsq : ‖(⟨d_e.im, -d_e.re⟩ : ℂ)‖ = ‖d_e‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; ring
      dsimp [n_e]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd_e_pos), hsq, inv_mul_cancel₀ hd_e_pos.ne']
    have hstep_mem : gnomProj e₁ e₂ m₀ x.coeEuc + (r_x / 2 : ℝ) • n_e ∈ H := hball_x (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hne_u, mul_one]; linarith)
    have hor_ge0 := hor_H _ hstep_mem
    have hor_shift : orient2D (u i) (u (cycNextFin hm0 i))
        (gnomProj e₁ e₂ m₀ x.coeEuc + (r_x / 2 : ℝ) • n_e) =
        orient2D (u i) (u (cycNextFin hm0 i)) (gnomProj e₁ e₂ m₀ x.coeEuc) - (r_x / 2) * ‖d_e‖ := by
      have hsq : d_e.re ^ 2 + d_e.im ^ 2 = ‖d_e‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      dsimp [orient2D, n_e]
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hre : (u (cycNextFin hm0 i)).re - (u i).re = d_e.re := rfl
      have him : (u (cycNextFin hm0 i)).im - (u i).im = d_e.im := rfl
      rw [hre, him]
      have h1' : d_e.re *
          ((gnomProj e₁ e₂ m₀ x.coeEuc).im + r_x / 2 * (‖d_e‖⁻¹ * -d_e.re) - (u i).im) -
          d_e.im * ((gnomProj e₁ e₂ m₀ x.coeEuc).re + r_x / 2 * (‖d_e‖⁻¹ * d_e.im) - (u i).re) =
          (d_e.re * ((gnomProj e₁ e₂ m₀ x.coeEuc).im - (u i).im) -
            d_e.im * ((gnomProj e₁ e₂ m₀ x.coeEuc).re - (u i).re)) -
          (r_x / 2) * ‖d_e‖⁻¹ * (d_e.re ^ 2 + d_e.im ^ 2) := by ring
      rw [h1', hsq]; field_simp [hd_e_pos.ne']
    have hor_pos : 0 < orient2D (u i) (u (cycNextFin hm0 i)) (gnomProj e₁ e₂ m₀ x.coeEuc) := by
      have hpos : 0 < (r_x / 2) * ‖d_e‖ := mul_pos (by positivity) hd_e_pos
      linarith
    have hci := K.cross_pos_and_unit i
    change 0 < ⟪x.coeEuc, ‖cross3 (K.v i).coeEuc (K.v (cycNextFin hm0 i)).coeEuc‖⁻¹ •
      cross3 (K.v i).coeEuc (K.v (cycNextFin hm0 i)).coeEuc⟫
    rw [inner_smul_right, inner_cross3_eq_gnom_orient2D h1 h2 hm h12 h1m h2m hc12 hc2m hcm1
      (hv_m_pos i) (hv_m_pos (cycNextFin hm0 i)) hxm,
      show (K.v i).coeEuc = (v (orig i)).coeEuc from rfl,
      show (K.v (cycNextFin hm0 i)).coeEuc = (v (orig (cycNextFin hm0 i))).coeEuc from rfl,
      horig i, horig _]
    exact mul_pos (inv_pos.mpr hci.1)
      (mul_pos (mul_pos (mul_pos (hv_m_pos i) (hv_m_pos _)) hxm) hor_pos)
  refine ⟨m, K, orig, rfl, horig_inj, fun _ ↦ rfl, hΩ_sub_K, fun i ↦ ?_⟩
  have himg_eq : Finset.univ.image (fun j : Fin m ↦ gnomProj e₁ e₂ m₀ (K.v j).coeEuc) = E := by
    rw [← hu_img]; exact Finset.image_congr fun j _ ↦ horig j
  rw [himg_eq, show gnomProj e₁ e₂ m₀ (K.v i).coeEuc = u i from horig i]
  exact hE_min (u i) (hu_mem i)

/-! #### 5.4 Strict Spherical Triangle Inequality & 2-Opt Uncrossing (`K.perimeter ≤ L`) -/

-- tier: T1
/-- **Strict Spherical Triangle Inequality**: if `x, q, y ∈ RoundSphere 2 0 1` do not lie on a
common great circle (`⟪y, cross3 x q⟫ ≠ 0`), then `dist x y < dist x q + dist q y`. -/
theorem dist_unitSphere_lt_add_of_cross3_ne_zero {x q y : RoundSphere 2 (0 : Euc 3) 1}
    (hcr : ⟪y.coeEuc, cross3 x.coeEuc q.coeEuc⟫ ≠ 0) :
    dist x y < dist x q + dist q y := by
  have hx : ‖x.coeEuc‖ = 1 := norm_coeEuc_unitSphere x
  have hq : ‖q.coeEuc‖ = 1 := norm_coeEuc_unitSphere q
  have hy : ‖y.coeEuc‖ = 1 := norm_coeEuc_unitSphere y
  set α := dist x q
  set β := dist q y
  have hα0 : 0 ≤ α := dist_nonneg
  have hβ0 : 0 ≤ β := dist_nonneg
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα0 fun h0 ↦ hcr ?_
    have hxq : x = q := dist_eq_zero.mp h0.symm
    rw [hxq, cross3_self, inner_zero_right]
  have hα_lt : α < Real.pi := by
    rw [dist_unitSphere_lt_pi_iff]
    have hge : -1 ≤ ⟪x.coeEuc, q.coeEuc⟫ := by
      have := (abs_le.mp (abs_real_inner_le_norm x.coeEuc q.coeEuc)).1
      rwa [hx, hq, mul_one] at this
    refine lt_of_le_of_ne hge fun hneg ↦ hcr ?_
    have hsq : ‖x.coeEuc + q.coeEuc‖ ^ 2 = 0 := by rw [norm_add_sq_real, hx, hq, ← hneg]; ring
    have heq : x.coeEuc = -q.coeEuc :=
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [heq, cross3_neg_left, cross3_self, neg_zero, inner_zero_right]
  by_cases hsum_gt : Real.pi < α + β
  · exact (show dist x y ≤ Real.pi by
      rw [dist_unitSphere_eq_arccos]; exact Real.arccos_le_pi _).trans_lt hsum_gt
  · push Not at hsum_gt
    have hβ_lt : β < Real.pi := by linarith
    have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
    have hcos_α : Real.cos α = ⟪q.coeEuc, x.coeEuc⟫ := by
      rw [real_inner_comm]; exact cos_dist_unitSphere x q
    have hcos_β : Real.cos β = ⟪q.coeEuc, y.coeEuc⟫ := cos_dist_unitSphere q y
    let u₁ : Euc 3 := (Real.sin α)⁻¹ • (x.coeEuc - Real.cos α • q.coeEuc)
    have hu₁_orth : ⟪q.coeEuc, u₁⟫ = 0 := by
      dsimp [u₁]; rw [inner_smul_right, inner_sub_right, ← hcos_α, inner_smul_right,
        real_inner_self_eq_norm_sq, hq]; ring
    have hu₁_norm : ‖u₁‖ = 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by
        dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_α), mul_pow,
          norm_sub_sq_real, hx, norm_smul, Real.norm_eq_abs, hq, mul_one, sq_abs,
          inner_smul_right, real_inner_comm q.coeEuc x.coeEuc, ← hcos_α]
        have hsc := Real.sin_sq_add_cos_sq α; field_simp [hsin_α.ne']; linarith
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₁])
    let u₂ : Euc 3 := cross3 q.coeEuc u₁
    have hu₂_norm : ‖u₂‖ = 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        dsimp [u₂]; rw [norm_cross3_sq, hq, hu₁_norm, hu₁_orth]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₂])
    have hqu₂ : ⟪q.coeEuc, u₂⟫ = 0 :=
      (real_inner_comm _ _).trans (cross3_cramer_and_wallJump q.coeEuc u₁ 0 0).1
    have hu₁₂ : ⟪u₁, u₂⟫ = 0 :=
      (real_inner_comm _ _).trans (cross3_cramer_and_wallJump q.coeEuc u₁ 0 0).2.1
    have hx_dec : x.coeEuc = Real.cos α • q.coeEuc + Real.sin α • u₁ := by
      dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hsin_α.ne', one_smul, add_sub_cancel]
    have hy_dec := euc3_orthonormal_decomp hq hu₁_norm hu₂_norm hu₁_orth hqu₂ hu₁₂ y.coeEuc
    have hy_sq : ⟪y.coeEuc, q.coeEuc⟫ ^ 2 + ⟪y.coeEuc, u₁⟫ ^ 2 + ⟪y.coeEuc, u₂⟫ ^ 2 = 1 := by
      have h := congrArg (fun z : Euc 3 ↦ ‖z‖ ^ 2) hy_dec
      have hsm : ∀ (c₁ c₂ : ℝ) (a b : Euc 3), ⟪c₁ • a, c₂ • b⟫ = c₁ * c₂ * ⟪a, b⟫ :=
        fun c₁ c₂ a b ↦ by rw [real_inner_smul_left, inner_smul_right, mul_assoc]
      have hn : ∀ (c : ℝ) (a : Euc 3), ‖a‖ = 1 → ‖c • a‖ ^ 2 = c ^ 2 := fun c a ha ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, one_pow, mul_one]
      rw [hy, one_pow, norm_add_sq_real, norm_add_sq_real, hn _ _ hq, hn _ _ hu₁_norm,
        hn _ _ hu₂_norm, inner_add_left, hsm, hsm, hsm, hu₁_orth, hqu₂, hu₁₂] at h
      linarith
    have hyu₂_ne : ⟪y.coeEuc, u₂⟫ ≠ 0 := by
      intro h0; apply hcr
      have hcr_eq : cross3 x.coeEuc q.coeEuc = (-Real.sin α) • u₂ := by
        rw [hx_dec, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, zero_add,
          cross3_smul_left, (cross3_cramer_and_wallJump q.coeEuc u₁ 0 0).2.2.1, smul_neg, neg_smul]
      rw [hcr_eq, inner_smul_right, h0, mul_zero]
    have hyu₁_sq_lt : ⟪y.coeEuc, u₁⟫ ^ 2 < Real.sin β ^ 2 := by
      have hyq : ⟪y.coeEuc, q.coeEuc⟫ = Real.cos β :=
        (real_inner_comm q.coeEuc y.coeEuc).trans hcos_β.symm
      have hsc := Real.sin_sq_add_cos_sq β
      have hpos2 : 0 < ⟪y.coeEuc, u₂⟫ ^ 2 := sq_pos_of_ne_zero hyu₂_ne
      rw [hyq] at hy_sq; linarith
    have hsin_β_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβ_lt.le
    have hyu₁_gt : -Real.sin β < ⟪y.coeEuc, u₁⟫ := by nlinarith
    have hxy_eq : ⟪x.coeEuc, y.coeEuc⟫ =
        Real.cos α * Real.cos β + Real.sin α * ⟪y.coeEuc, u₁⟫ := by
      rw [hx_dec, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos_β,
        real_inner_comm y.coeEuc u₁]
    have hxy_gt : Real.cos (α + β) < ⟪x.coeEuc, y.coeEuc⟫ := by
      rw [Real.cos_add, hxy_eq]; nlinarith [hsin_α, hyu₁_gt]
    have hle1 : ⟪x.coeEuc, y.coeEuc⟫ ≤ 1 := by
      calc ⟪x.coeEuc, y.coeEuc⟫ ≤ |⟪x.coeEuc, y.coeEuc⟫| := le_abs_self _
        _ ≤ ‖x.coeEuc‖ * ‖y.coeEuc‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hx, hy, mul_one]
    rw [dist_unitSphere_eq_arccos, ← Real.arccos_cos (by linarith) hsum_gt]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hxy_gt hle1

/-- Tour length `∑ r, dist (K.v (σ r)) (K.v (σ (r + 1)))` of a vertex permutation `σ`. -/
def polyTourLen {m : ℕ} (K : ConvexHemiSpherePoly m) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ r : Fin m, dist (K.v (σ r)) (K.v (σ (cycNextFin K.hm_pos r)))

-- tier: T1
/-- **2-Opt Uncrossing**: every shortest Hamiltonian tour `σ : Equiv.Perm (Fin m)` through the
vertices of a strictly convex hemispherical polygon `K` (whose gnomonic vertices are extreme)
traverses the boundary in cyclic CCW or CW order, hence `K.perimeter ≤ polyTourLen K σ₀` for every
permutation `σ₀`. -/
theorem ConvexHemiSpherePoly.perimeter_le_polyTourLen {m : ℕ} (K : ConvexHemiSpherePoly m)
    {e₁ e₂ : Euc 3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1m : ⟪e₁, K.m₀⟫ = 0) (h2m : ⟪e₂, K.m₀⟫ = 0)
    (hc12 : cross3 e₁ e₂ = K.m₀) (hc2m : cross3 e₂ K.m₀ = e₁) (hcm1 : cross3 K.m₀ e₁ = e₂)
    (hE_min : ∀ i : Fin m, gnomProj e₁ e₂ K.m₀ (K.v i).coeEuc ∉
      convexHull ℝ (((Finset.univ.image (fun j : Fin m ↦
        gnomProj e₁ e₂ K.m₀ (K.v j).coeEuc)).erase
          (gnomProj e₁ e₂ K.m₀ (K.v i).coeEuc) : Finset ℂ) : Set ℂ))
    (σ₀ : Equiv.Perm (Fin m)) :
    K.perimeter ≤ polyTourLen K σ₀ := by
  have hm0 : 0 < m := K.hm_pos
  have hm3 : 3 ≤ m := K.hm
  obtain ⟨σ, _, hσ_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (polyTourLen K) ⟨σ₀, Finset.mem_univ _⟩
  suffices hper : K.perimeter = polyTourLen K σ by
    rw [hper]; exact hσ_min σ₀ (Finset.mem_univ _)
  let u : Fin m → ℂ := fun i ↦ gnomProj e₁ e₂ K.m₀ (K.v i).coeEuc
  let E : Finset ℂ := Finset.univ.image u
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    obtain ⟨_, _, _, _, hinv_right⟩ := gnomInv_props h1 h2 K.hm₀ h12 h1m h2m
    have hveq : K.v i = K.v j := by
      rw [← hinv_right (K.v i) (K.hv_hemi i), ← hinv_right (K.v j) (K.hv_hemi j)]
      exact congrArg _ hij
    by_cases hjn : j = cycNextFin hm0 i
    · have h0 := (K.cross_pos_and_unit i).1
      rw [← hjn, ← hveq, cross3_self, norm_zero] at h0; exact lt_irrefl 0 h0
    · have hpos := K.hstrict i j (Ne.symm hne) hjn
      rw [← hveq, real_inner_comm, (cross3_cramer_and_wallJump _ _ 0 0).1] at hpos
      exact lt_irrefl 0 hpos
  have horient_strict : ∀ (i k : Fin m), k ≠ i → k ≠ cycNextFin hm0 i →
      0 < orient2D (u i) (u (cycNextFin hm0 i)) (u k) := by
    intro i k hki hkni
    have hpos := K.hstrict i k hki hkni
    rw [inner_cross3_eq_gnom_orient2D h1 h2 K.hm₀ h12 h1m h2m hc12 hc2m hcm1
      (K.hv_hemi i) (K.hv_hemi _) (K.hv_hemi k)] at hpos
    exact pos_of_mul_pos_right hpos
      (mul_pos (mul_pos (K.hv_hemi i) (K.hv_hemi _)) (K.hv_hemi k)).le
  -- No three distinct vertices of `u` are collinear:
  have horient_ne_zero : ∀ a b k : Fin m, a ≠ b → k ≠ a → k ≠ b →
      orient2D (u a) (u b) (u k) ≠ 0 := by
    intro a b k hab hka hkb h0
    have hd_ne : u b - u a ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (hu_inj h).symm
    have hex_t : ∃ t : ℝ, u k = (1 - t) • u a + t • u b := by
      set d := u b - u a
      have hdn : 0 < d.re ^ 2 + d.im ^ 2 := by
        have hsq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hsq]; exact pow_pos (norm_pos_iff.mpr hd_ne) 2
      set t := ((u k - u a).re * d.re + (u k - u a).im * d.im) / (d.re ^ 2 + d.im ^ 2)
      dsimp [d] at hdn
      refine ⟨t, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        dsimp [orient2D] at h0; dsimp [t, d]; field_simp [hdn.ne']
        linear_combination -((u b).im - (u a).im) * h0
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        dsimp [orient2D] at h0; dsimp [t, d]; field_simp [hdn.ne']
        linear_combination ((u b).re - (u a).re) * h0
    obtain ⟨t, ht⟩ := hex_t
    have hseg_contrad : ∀ (x y z : Fin m), x ≠ y → x ≠ z →
        u x ∈ segment ℝ (u y) (u z) → False := by
      intro x y z hxy hxz hseg
      have hy_m : u y ∈ E.erase (u x) := Finset.mem_erase.mpr
        ⟨fun h ↦ hxy (hu_inj h).symm, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
      have hz_m : u z ∈ E.erase (u x) := Finset.mem_erase.mpr
        ⟨fun h ↦ hxz (hu_inj h).symm, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩
      exact hE_min x ((convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy_m))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_m)) hseg)
    by_cases ht0 : t ≤ 0
    · refine hseg_contrad a k b (Ne.symm hka) hab ⟨1 / (1 - t), -t / (1 - t),
        div_nonneg zero_le_one (by linarith), div_nonneg (by linarith) (by linarith),
        by field_simp [(by linarith : 1 - t ≠ 0)]; ring, ?_⟩
      rw [ht, smul_add, smul_smul, smul_smul]
      have h1' : (1 / (1 - t)) * (1 - t) = 1 := by field_simp [(by linarith : 1 - t ≠ 0)]
      have h2' : (1 / (1 - t)) * t + (-t / (1 - t)) = 0 := by
        field_simp [(by linarith : 1 - t ≠ 0)]; ring
      calc (1 / (1 - t) * (1 - t)) • u a + (1 / (1 - t) * t) • u b + (-t / (1 - t)) • u b
          = (1 / (1 - t) * (1 - t)) • u a + ((1 / (1 - t) * t + -t / (1 - t)) • u b) := by
              rw [add_smul, add_assoc]
        _ = u a := by rw [h1', h2', one_smul, zero_smul, add_zero]
    · by_cases ht1 : t ≤ 1
      · exact hseg_contrad k a b hka hkb ⟨1 - t, t, by linarith, by linarith, by ring, ht.symm⟩
      · push Not at ht1
        refine hseg_contrad b k a (Ne.symm hkb) (Ne.symm hab) ⟨1 / t, (t - 1) / t,
          div_nonneg zero_le_one (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp [(by linarith : t ≠ 0)]; ring, ?_⟩
        rw [ht, smul_add, smul_smul, smul_smul]
        have h1' : (1 / t) * (1 - t) + (t - 1) / t = 0 := by
          field_simp [(by linarith : t ≠ 0)]; ring
        have h2' : (1 / t) * t = 1 := by field_simp [(by linarith : t ≠ 0)]
        calc (1 / t * (1 - t)) • u a + (1 / t * t) • u b + ((t - 1) / t) • u a
            = ((1 / t * (1 - t) + (t - 1) / t) • u a) + (1 / t * t) • u b := by
                rw [add_smul]; abel
          _ = u b := by rw [h1', h2', zero_smul, one_smul, zero_add]
  -- Every edge of the optimal tour `σ` must be a boundary edge of `K`:
  have hstep_bdry : ∀ r : Fin m, σ (cycNextFin hm0 r) = cycNextFin hm0 (σ r) ∨
      σ (cycNextFin hm0 r) = cycPrevFin hm0 (σ r) := by
    intro r₀
    by_contra hnot; push Not at hnot
    -- Cyclically shift `σ` so the diagonal sits at `(0, 1)`:
    let sh : Equiv.Perm (Fin m) :=
      { toFun := fun j ↦ ⟨(j.1 + r₀.1) % m, Nat.mod_lt _ hm0⟩
        invFun := fun j ↦ ⟨(j.1 + m - r₀.1) % m, Nat.mod_lt _ hm0⟩
        left_inv := fun j ↦ Fin.ext (by
          dsimp
          have hj := j.2; have hr := r₀.2
          rw [show (j.1 + r₀.1) % m + m - r₀.1 = (j.1 + r₀.1) % m + (m - r₀.1) by omega,
            Nat.mod_add_mod, show j.1 + r₀.1 + (m - r₀.1) = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj])
        right_inv := fun j ↦ Fin.ext (by
          dsimp; rw [Nat.mod_add_mod]
          have hj := j.2; have hr := r₀.2
          rw [show j.1 + m - r₀.1 + r₀.1 = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
    let τ : Equiv.Perm (Fin m) := sh.trans σ
    have hτ_len : polyTourLen K τ = polyTourLen K σ := by
      dsimp [polyTourLen]
      refine Fintype.sum_equiv sh _ _ fun j ↦ ?_
      have hnxt : sh (cycNextFin hm0 j) = cycNextFin hm0 (sh j) := Fin.ext (by
        dsimp [sh, cycNextFin]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega)
      simp [τ, hnxt]
    have hτ_min : ∀ τ' : Equiv.Perm (Fin m), polyTourLen K τ ≤ polyTourLen K τ' := fun τ' ↦ by
      rw [hτ_len]; exact hσ_min τ' (Finset.mem_univ _)
    set a := τ ⟨0, hm0⟩
    set b := τ ⟨1, by omega⟩
    have ha_eq : a = σ r₀ := by
      dsimp [a, τ, sh]; congr 1; apply Fin.ext; dsimp; rw [zero_add, Nat.mod_eq_of_lt r₀.2]
    have hb_eq : b = σ (cycNextFin hm0 r₀) := by
      dsimp [b, τ, sh]; congr 1; apply Fin.ext; dsimp [cycNextFin]; congr 1; omega
    have hab : a ≠ b := fun h ↦ by
      have := τ.injective h; have := congrArg Fin.val this; norm_num at this
    have hb_ne_n : b ≠ cycNextFin hm0 a := by rw [ha_eq, hb_eq]; exact hnot.1
    have hb_ne_p : b ≠ cycPrevFin hm0 a := by rw [ha_eq, hb_eq]; exact hnot.2
    -- `cycNext a` has negative `orient2D (u a) (u b)` and `cycPrev a` has positive:
    have hneg_next : orient2D (u a) (u b) (u (cycNextFin hm0 a)) < 0 := by
      have h1' := horient_strict a b (Ne.symm hab) hb_ne_n
      dsimp [orient2D] at h1' ⊢; linarith
    have hpos_prev : 0 < orient2D (u a) (u b) (u (cycPrevFin hm0 a)) := by
      have h1' := horient_strict (cycPrevFin hm0 a) b hb_ne_p
        (by rw [(cycNextFin_cycPrevFin hm0 a).1]; exact Ne.symm hab)
      rw [(cycNextFin_cycPrevFin hm0 a).1] at h1'
      dsimp [orient2D] at h1' ⊢; linarith
    -- Find a crossing tour edge `(τ k, τ (k + 1))` with `2 ≤ k ≤ m - 2`:
    have hex_cross : ∃ k : ℕ, ∃ hk2 : 2 ≤ k, ∃ hkm : k + 1 < m,
        orient2D (u a) (u b) (u (τ ⟨k, by omega⟩)) *
          orient2D (u a) (u b) (u (τ ⟨k + 1, hkm⟩)) < 0 := by
      let f_or : Fin m → ℝ := fun j ↦ orient2D (u a) (u b) (u (τ j))
      have hne_or : ∀ j : Fin m, 2 ≤ j.1 → f_or j ≠ 0 := fun j hj2 ↦
        horient_ne_zero a b (τ j) hab
          (fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega)
      have hm4 : 4 ≤ m := by
        have hnp : cycNextFin hm0 a ≠ cycPrevFin hm0 a := by
          intro h; have h1' := hneg_next; rw [h] at h1'; linarith
        have hcard : ({a, b, cycNextFin hm0 a, cycPrevFin hm0 a} : Finset (Fin m)).card = 4 := by
          have ha_n : a ≠ cycNextFin hm0 a := fun h ↦ by
            have hval := congrArg Fin.val h; dsimp [cycNextFin] at hval; have ha_lt := a.2
            by_cases hlt : a.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · rw [show a.1 + 1 = m by omega, Nat.mod_self] at hval; omega
          have ha_p : a ≠ cycPrevFin hm0 a := fun h ↦ by
            have := congrArg (cycNextFin hm0) h
            rw [(cycNextFin_cycPrevFin hm0 a).1] at this; exact ha_n this.symm
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnp]
          · simp [hb_ne_n, hb_ne_p]
          · simp [hab, ha_n, ha_p]
        have hle :=
          Finset.card_le_univ ({a, b, cycNextFin hm0 a, cycPrevFin hm0 a} : Finset (Fin m))
        rw [hcard, Fintype.card_fin] at hle; exact hle
      -- Every vertex in `{2, ..., m - 1}` has nonzero `f_or`, and BOTH signs appear:
      have hboth : ∃ j_opp : Fin m, 2 ≤ j_opp.1 ∧ f_or ⟨2, by omega⟩ * f_or j_opp < 0 := by
        rcases lt_or_gt_of_ne (hne_or ⟨2, by omega⟩ le_rfl) with h2neg | h2pos
        · let jp := τ.symm (cycPrevFin hm0 a)
          have hjp2 : 2 ≤ jp.1 := by
            by_contra hlt2; have : jp.1 = 0 ∨ jp.1 = 1 := by omega
            rcases this with h0 | h1'
            · have : jp = ⟨0, hm0⟩ := Fin.ext h0
              have := congrArg τ this; simp only [jp, Equiv.apply_symm_apply] at this
              have h1'' := hpos_prev; rw [this] at h1''; dsimp [orient2D] at h1''; linarith
            · have : jp = ⟨1, by omega⟩ := Fin.ext h1'
              have := congrArg τ this; simp only [jp, Equiv.apply_symm_apply] at this
              exact hb_ne_p this.symm
          refine ⟨jp, hjp2, mul_neg_of_neg_of_pos h2neg ?_⟩
          simpa [f_or, jp] using hpos_prev
        · let jn := τ.symm (cycNextFin hm0 a)
          have hjn2 : 2 ≤ jn.1 := by
            by_contra hlt2; have : jn.1 = 0 ∨ jn.1 = 1 := by omega
            rcases this with h0 | h1'
            · have : jn = ⟨0, hm0⟩ := Fin.ext h0
              have := congrArg τ this; simp only [jn, Equiv.apply_symm_apply] at this
              have h1'' := hneg_next; rw [this] at h1''; dsimp [orient2D] at h1''; linarith
            · have : jn = ⟨1, by omega⟩ := Fin.ext h1'
              have := congrArg τ this; simp only [jn, Equiv.apply_symm_apply] at this
              exact hb_ne_n this.symm
          refine ⟨jn, hjn2, mul_neg_of_pos_of_neg h2pos ?_⟩
          simpa [f_or, jn] using hneg_next
      let S_opp : Finset (Fin m) :=
        Finset.univ.filter (fun j ↦ 2 ≤ j.1 ∧ f_or ⟨2, by omega⟩ * f_or j < 0)
      have hS_ne : S_opp.Nonempty := let ⟨j, hj2, hneg⟩ := hboth; ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj2, hneg⟩⟩
      set j_first := S_opp.min' hS_ne
      have hjf_mem : j_first ∈ S_opp := Finset.min'_mem S_opp hS_ne
      rw [Finset.mem_filter] at hjf_mem
      have hjf_gt2 : 2 < j_first.1 := by
        refine lt_of_le_of_ne hjf_mem.2.1 fun h2 ↦ ?_
        have heq : j_first = ⟨2, by omega⟩ := Fin.ext h2.symm
        rw [heq] at hjf_mem
        linarith [sq_nonneg (f_or ⟨2, by omega⟩)]
      refine ⟨j_first.1 - 1, by omega, by have := j_first.2; omega, ?_⟩
      let j_prev : Fin m := ⟨j_first.1 - 1, by have := j_first.2; omega⟩
      have hjp_not : j_prev ∉ S_opp := fun hmem ↦ by
        have hle : j_first.1 ≤ j_prev.1 := Finset.min'_le S_opp j_prev hmem
        dsimp [j_prev] at hle; omega
      have hjp_pos : 0 < f_or ⟨2, by omega⟩ * f_or j_prev := by
        have hnn : 0 ≤ f_or ⟨2, by omega⟩ * f_or j_prev := not_lt.mp fun hlt ↦
          hjp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j_prev]; omega, hlt⟩)
        exact lt_of_le_of_ne hnn (mul_ne_zero (hne_or ⟨2, by omega⟩ le_rfl)
          (hne_or j_prev (by dsimp [j_prev]; omega))).symm
      have hjf_eq : (⟨j_first.1 - 1 + 1, by have := j_first.2; omega⟩ : Fin m) = j_first :=
        Fin.ext (by dsimp; omega)
      rw [hjf_eq]
      have hprod : (f_or ⟨2, by omega⟩ ^ 2) * (f_or j_prev * f_or j_first) < 0 := by
        have : (f_or ⟨2, by omega⟩ ^ 2) * (f_or j_prev * f_or j_first) =
            (f_or ⟨2, by omega⟩ * f_or j_prev) * (f_or ⟨2, by omega⟩ * f_or j_first) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg hjp_pos hjf_mem.2.2
      exact neg_of_mul_neg_right hprod (sq_nonneg _)
    obtain ⟨k, hk2, hkm, hcross_neg⟩ := hex_cross
    set c := τ ⟨k, by omega⟩
    set d := τ ⟨k + 1, hkm⟩
    have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have had : a ≠ d := fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have hbd : b ≠ d := fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have hcd : c ≠ d := fun h ↦ by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    -- Strict intersection `z = (1 - λ) • u c + λ • u d = (1 - μ) • u a + μ • u b`:
    set oc := orient2D (u a) (u b) (u c)
    set od := orient2D (u a) (u b) (u d)
    have hden_ne : oc - od ≠ 0 := by
      intro h0; have : oc = od := sub_eq_zero.mp h0
      rw [this] at hcross_neg; nlinarith [sq_nonneg od]
    set lam := oc / (oc - od)
    have hlam_Ioo : 0 < lam ∧ lam < 1 := by
      have hoc_ne : oc ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hcross_neg; exact lt_irrefl 0 hcross_neg
      rcases lt_or_gt_of_ne hoc_ne with hoc | hoc
      · have hod : 0 < od := pos_of_mul_neg_right hcross_neg hoc.le
        exact ⟨div_pos_of_neg_of_neg hoc (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
      · have hod : od < 0 := neg_of_mul_neg_right hcross_neg hoc.le
        exact ⟨div_pos hoc (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set z : ℂ := (1 - lam) • u c + lam • u d
    have hz_col : orient2D (u a) (u b) z = 0 := by
      dsimp [orient2D, z]
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hlin : ((u b).re - (u a).re) * ((1 - lam) * (u c).im + lam * (u d).im - (u a).im) -
          ((u b).im - (u a).im) * ((1 - lam) * (u c).re + lam * (u d).re - (u a).re) =
          (1 - lam) * oc + lam * od := by dsimp [oc, od, orient2D]; ring
      rw [hlin]; dsimp [lam]; field_simp [hden_ne]; ring
    have hex_mu : ∃ mu : ℝ, z = (1 - mu) • u a + mu • u b := by
      set d_ab := u b - u a
      have hdn : 0 < d_ab.re ^ 2 + d_ab.im ^ 2 := by
        have hsq : d_ab.re ^ 2 + d_ab.im ^ 2 = ‖d_ab‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hsq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hab (hu_inj h).symm)) 2
      set mu := ((z - u a).re * d_ab.re + (z - u a).im * d_ab.im) / (d_ab.re ^ 2 + d_ab.im ^ 2)
      dsimp [d_ab] at hdn
      refine ⟨mu, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        dsimp [orient2D] at hz_col; dsimp [mu, d_ab]; field_simp [hdn.ne']
        linear_combination -((u b).im - (u a).im) * hz_col
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        dsimp [orient2D] at hz_col; dsimp [mu, d_ab]; field_simp [hdn.ne']
        linear_combination ((u b).re - (u a).re) * hz_col
    obtain ⟨mu, hmu_eq⟩ := hex_mu
    have hmu_Ioo : 0 < mu ∧ mu < 1 := by
      have hz_in_hull : ∀ x : Fin m, x ≠ c → x ≠ d →
          z ∈ convexHull ℝ ((E.erase (u x) : Finset ℂ) : Set ℂ) := fun x hxc hxd ↦ by
        have hc_m : u c ∈ E.erase (u x) := Finset.mem_erase.mpr
          ⟨fun h ↦ hxc (hu_inj h).symm, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
        have hd_m : u d ∈ E.erase (u x) := Finset.mem_erase.mpr
          ⟨fun h ↦ hxd (hu_inj h).symm, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hc_m))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hd_m))
          ⟨1 - lam, lam, by linarith [hlam_Ioo.2], hlam_Ioo.1.le, by ring, rfl⟩
      constructor
      · by_contra hle; push Not at hle
        have hseg : u a ∈ segment ℝ z (u b) := ⟨1 / (1 - mu), -mu / (1 - mu),
          div_nonneg zero_le_one (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp [(by linarith : 1 - mu ≠ 0)]; ring, by
            rw [hmu_eq, smul_add, smul_smul, smul_smul]
            have h1' : (1 / (1 - mu)) * (1 - mu) = 1 := by field_simp [(by linarith : 1 - mu ≠ 0)]
            have h2' : (1 / (1 - mu)) * mu + (-mu / (1 - mu)) = 0 := by
              field_simp [(by linarith : 1 - mu ≠ 0)]; ring
            calc (1 / (1 - mu) * (1 - mu)) • u a + (1 / (1 - mu) * mu) • u b +
                  (-mu / (1 - mu)) • u b
                = (1 / (1 - mu) * (1 - mu)) • u a +
                    ((1 / (1 - mu) * mu + -mu / (1 - mu)) • u b) := by rw [add_smul, add_assoc]
              _ = u a := by rw [h1', h2', one_smul, zero_smul, add_zero]⟩
        have hb_m : u b ∈ E.erase (u a) := Finset.mem_erase.mpr
          ⟨fun h ↦ hab (hu_inj h).symm, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
        exact hE_min a ((convex_convexHull ℝ _).segment_subset (hz_in_hull a hac had)
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb_m)) hseg)
      · by_contra hge; push Not at hge
        have hseg : u b ∈ segment ℝ z (u a) := ⟨1 / mu, (mu - 1) / mu,
          div_nonneg zero_le_one (by linarith), div_nonneg (by linarith) (by linarith),
          by field_simp [(by linarith : mu ≠ 0)]; ring, by
            rw [hmu_eq, smul_add, smul_smul, smul_smul]
            have h1' : (1 / mu) * (1 - mu) + (mu - 1) / mu = 0 := by
              field_simp [(by linarith : mu ≠ 0)]; ring
            have h2' : (1 / mu) * mu = 1 := by field_simp [(by linarith : mu ≠ 0)]
            calc (1 / mu * (1 - mu)) • u a + (1 / mu * mu) • u b + ((mu - 1) / mu) • u a
                = ((1 / mu * (1 - mu) + (mu - 1) / mu) • u a) + (1 / mu * mu) • u b := by
                    rw [add_smul]; abel
              _ = u b := by rw [h1', h2', zero_smul, one_smul, zero_add]⟩
        have ha_m : u a ∈ E.erase (u b) := Finset.mem_erase.mpr
          ⟨fun h ↦ hab (hu_inj h), Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
        exact hE_min b ((convex_convexHull ℝ _).segment_subset (hz_in_hull b hbc hbd)
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha_m)) hseg)
    -- Lift `q := gnomInv z` and establish strict 2-opt decrease:
    set q := gnomInv h1 h2 K.hm₀ h12 h1m h2m z
    obtain ⟨_, _, hq_m_pos, hq_left, _⟩ := gnomInv_props h1 h2 K.hm₀ h12 h1m h2m
    have hdist_add : ∀ (x y : Fin m) (t : ℝ), x ≠ y → 0 < t → t < 1 →
        z = (1 - t) • u x + t • u y → dist (K.v x) (K.v y) = dist (K.v x) q + dist q (K.v y) := by
      intro x y t hxy ht0 ht1 hz_eq
      have hlift_x : gnomLift e₁ e₂ K.m₀ (u x) = ⟪(K.v x).coeEuc, K.m₀⟫⁻¹ • (K.v x).coeEuc := by
        dsimp [gnomLift, u, gnomProj]
        conv_rhs => arg 2; rw [euc3_orthonormal_decomp h1 h2 K.hm₀ h12 h1m h2m (K.v x).coeEuc]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ (K.hv_hemi x).ne',
          one_smul, div_eq_inv_mul, div_eq_inv_mul]
      have hlift_y : gnomLift e₁ e₂ K.m₀ (u y) = ⟪(K.v y).coeEuc, K.m₀⟫⁻¹ • (K.v y).coeEuc := by
        dsimp [gnomLift, u, gnomProj]
        conv_rhs => arg 2; rw [euc3_orthonormal_decomp h1 h2 K.hm₀ h12 h1m h2m (K.v y).coeEuc]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ (K.hv_hemi y).ne',
          one_smul, div_eq_inv_mul, div_eq_inv_mul]
      have hlift_z : gnomLift e₁ e₂ K.m₀ z =
          ((1 - t) * ⟪(K.v x).coeEuc, K.m₀⟫⁻¹) • (K.v x).coeEuc +
          (t * ⟪(K.v y).coeEuc, K.m₀⟫⁻¹) • (K.v y).coeEuc := by
        have hlin : gnomLift e₁ e₂ K.m₀ ((1 - t) • u x + t • u y) =
            (1 - t) • gnomLift e₁ e₂ K.m₀ (u x) + t • gnomLift e₁ e₂ K.m₀ (u y) := by
          dsimp [gnomLift]
          simp only [Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          module
        rw [hz_eq, hlin, hlift_x, hlift_y, smul_smul, smul_smul]
      have hln_pos : 0 < ‖gnomLift e₁ e₂ K.m₀ z‖ :=
        lt_of_lt_of_le one_pos (norm_sq_gnomLift h1 h2 K.hm₀ h12 h1m h2m z).2
      have hq_comb : q.coeEuc = (‖gnomLift e₁ e₂ K.m₀ z‖⁻¹ * ((1 - t) * ⟪(K.v x).coeEuc, K.m₀⟫⁻¹)) •
          (K.v x).coeEuc + (‖gnomLift e₁ e₂ K.m₀ z‖⁻¹ * (t * ⟪(K.v y).coeEuc, K.m₀⟫⁻¹)) •
          (K.v y).coeEuc := by
        change ‖gnomLift e₁ e₂ K.m₀ z‖⁻¹ • gnomLift e₁ e₂ K.m₀ z = _
        rw [hlift_z, smul_add, smul_smul, smul_smul]
      have hab_lt1 : |⟪(K.v x).coeEuc, (K.v y).coeEuc⟫| < 1 := by
        have hle : |⟪(K.v x).coeEuc, (K.v y).coeEuc⟫| ≤ 1 := by
          calc |⟪(K.v x).coeEuc, (K.v y).coeEuc⟫| ≤ ‖(K.v x).coeEuc‖ * ‖(K.v y).coeEuc‖ :=
                abs_real_inner_le_norm _ _
            _ = 1 := by rw [norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, mul_one]
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        rcases eq_or_eq_neg_of_abs_eq heq with h1' | hm1
        · have hsq : ‖(K.v x).coeEuc - (K.v y).coeEuc‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, h1']; ring
          have hveq : (K.v x).coeEuc = (K.v y).coeEuc :=
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
          exact hxy (hu_inj (show u x = u y by dsimp [u]; rw [hveq]))
        · have hsq : ‖(K.v x).coeEuc + (K.v y).coeEuc‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, hm1]; ring
          have hveq : (K.v x).coeEuc = -(K.v y).coeEuc :=
            eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
          have hpx := K.hv_hemi x; rw [hveq, inner_neg_left] at hpx; linarith [K.hv_hemi y]
      rw [dist_unitSphere_eq_arccos, dist_unitSphere_eq_arccos, dist_unitSphere_eq_arccos]
      exact arccos_inner_add_of_pos_cone (norm_coeEuc_unitSphere _) (norm_coeEuc_unitSphere _)
        (norm_coeEuc_unitSphere _) hab_lt1
        (mul_pos (inv_pos.mpr hln_pos) (mul_pos (by linarith) (inv_pos.mpr (K.hv_hemi x))))
        (mul_pos (inv_pos.mpr hln_pos) (mul_pos ht0 (inv_pos.mpr (K.hv_hemi y)))) hq_comb
    have hdist_ab := hdist_add a b mu hab hmu_Ioo.1 hmu_Ioo.2 hmu_eq
    have hdist_cd := hdist_add c d lam hcd hlam_Ioo.1 hlam_Ioo.2 rfl
    have hor_aqc : orient2D (u a) z (u c) = mu * oc := by
      rw [hmu_eq]; dsimp [orient2D, oc]
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have hor_bqd : orient2D (u b) z (u d) = -(1 - mu) * od := by
      rw [hmu_eq]; dsimp [orient2D, od]
      simp only [Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have hoc_ne : oc ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hcross_neg; exact lt_irrefl 0 hcross_neg
    have hod_ne : od ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hcross_neg; exact lt_irrefl 0 hcross_neg
    have hlt_ac : dist (K.v a) (K.v c) < dist (K.v a) q + dist q (K.v c) := by
      refine dist_unitSphere_lt_add_of_cross3_ne_zero ?_
      rw [inner_cross3_eq_gnom_orient2D h1 h2 K.hm₀ h12 h1m h2m hc12 hc2m hcm1
        (K.hv_hemi a) (hq_m_pos z) (K.hv_hemi c), hq_left z]
      change _ * orient2D (u a) z (u c) ≠ 0
      rw [hor_aqc]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (K.hv_hemi a).ne' (hq_m_pos z).ne')
        (K.hv_hemi c).ne') (mul_ne_zero hmu_Ioo.1.ne' hoc_ne)
    have hlt_bd : dist (K.v b) (K.v d) < dist (K.v b) q + dist q (K.v d) := by
      refine dist_unitSphere_lt_add_of_cross3_ne_zero ?_
      rw [inner_cross3_eq_gnom_orient2D h1 h2 K.hm₀ h12 h1m h2m hc12 hc2m hcm1
        (K.hv_hemi b) (hq_m_pos z) (K.hv_hemi d), hq_left z]
      change _ * orient2D (u b) z (u d) ≠ 0
      rw [hor_bqd]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (K.hv_hemi b).ne' (hq_m_pos z).ne')
        (K.hv_hemi d).ne') (mul_ne_zero (by linarith [hmu_Ioo.2]) hod_ne)
    have h2opt_lt : dist (K.v a) (K.v c) + dist (K.v b) (K.v d) <
        dist (K.v a) (K.v b) + dist (K.v c) (K.v d) := by
      rw [hdist_ab, hdist_cd, dist_comm q (K.v b), dist_comm (K.v c) q]; linarith
    -- Reverse slice `[1, k]` via involution `revPerm`:
    let revFun : Fin m → Fin m := fun j ↦
      if h : 1 ≤ j.1 ∧ j.1 ≤ k then ⟨k + 1 - j.1, by omega⟩ else j
    have hrev_inv : Function.Involutive revFun := fun j ↦ by
      dsimp [revFun]; split_ifs with h1' h2'
      · apply Fin.ext; dsimp; omega
      · exfalso; apply h2'; dsimp; omega
      · rfl
    let revPerm : Equiv.Perm (Fin m) :=
      { toFun := revFun, invFun := revFun, left_inv := hrev_inv, right_inv := hrev_inv }
    let τ' : Equiv.Perm (Fin m) := revPerm.trans τ
    have hτ'_app : ∀ j : Fin m, τ' j = τ (revFun j) := fun _ ↦ rfl
    have htour_lt : polyTourLen K τ' < polyTourLen K τ := by
      dsimp [polyTourLen]
      let f_old : Fin m → ℝ := fun j ↦ dist (K.v (τ j)) (K.v (τ (cycNextFin hm0 j)))
      let f_new : Fin m → ℝ := fun j ↦ dist (K.v (τ' j)) (K.v (τ' (cycNextFin hm0 j)))
      let S_mid : Finset (Fin m) := Finset.univ.filter (fun j ↦ 1 ≤ j.1 ∧ j.1 < k)
      let S_hi : Finset (Fin m) := Finset.univ.filter (fun j ↦ k + 1 ≤ j.1)
      have hpart : ∀ g : Fin m → ℝ, ∑ j : Fin m, g j =
          g ⟨0, hm0⟩ + g ⟨k, by omega⟩ + (∑ j ∈ S_mid, g j) + ∑ j ∈ S_hi, g j := fun g ↦ by
        have hdisj : Disjoint S_mid S_hi := Finset.disjoint_left.mpr fun j h1' h2' ↦ by
          simp only [S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega
        have hall : (Finset.univ : Finset (Fin m)) =
            insert ⟨0, hm0⟩ (insert ⟨k, by omega⟩ (S_mid ∪ S_hi)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_mid, S_hi,
            Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
        have h0n : (⟨0, hm0⟩ : Fin m) ∉ insert ⟨k, by omega⟩ (S_mid ∪ S_hi) := by
          simp only [Finset.mem_insert, Finset.mem_union, S_mid, S_hi, Finset.mem_filter,
            Finset.mem_univ, true_and, Fin.ext_iff]; omega
        have hkn : (⟨k, by omega⟩ : Fin m) ∉ S_mid ∪ S_hi := by
          simp only [Finset.mem_union, S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        conv_lhs => rw [hall, Finset.sum_insert h0n, Finset.sum_insert hkn, Finset.sum_union hdisj]
        ring
      have hmid_eq : ∑ j ∈ S_mid, f_new j = ∑ j ∈ S_mid, f_old j := by
        refine Finset.sum_nbij (fun j : Fin m ↦ (⟨k - j.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro j hj
          simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨k - j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j hj; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp [f_new, f_old]; rw [hτ'_app, hτ'_app]
          have hnxt_j : cycNextFin hm0 j = ⟨j.1 + 1, by omega⟩ := Fin.ext (by
            dsimp [cycNextFin]; exact Nat.mod_eq_of_lt (by omega))
          have hnxt_kj : cycNextFin hm0 ⟨k - j.1, by omega⟩ = ⟨k + 1 - j.1, by omega⟩ := Fin.ext (by
            dsimp [cycNextFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hrev1 : revFun j = ⟨k + 1 - j.1, by omega⟩ := by
            dsimp [revFun]; rw [dite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ k)]
          have hrev2 : revFun ⟨j.1 + 1, by omega⟩ = ⟨k - j.1, by omega⟩ := by
            dsimp [revFun]
            rw [dite_eq_left (by dsimp; omega : 1 ≤ (⟨j.1 + 1, by omega⟩ : Fin m).1 ∧
              (⟨j.1 + 1, by omega⟩ : Fin m).1 ≤ k)]
            exact Fin.ext (by dsimp; omega)
          rw [hnxt_j, hnxt_kj, hrev1, hrev2, dist_comm]
      have hhi_eq : ∑ j ∈ S_hi, f_new j = ∑ j ∈ S_hi, f_old j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp [f_new, f_old]; rw [hτ'_app, hτ'_app]
          have h1' : ¬(1 ≤ j.1 ∧ j.1 ≤ k) := by omega
          have h2' : ¬(1 ≤ (cycNextFin hm0 j).1 ∧ (cycNextFin hm0 j).1 ≤ k) := by
            dsimp [cycNextFin]; have hj_lt := j.2
            by_cases hlt : j.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show j.1 + 1 = m by omega, Nat.mod_self]; omega
          have hrev1 : revFun j = j := by dsimp [revFun]; rw [dite_eq_right h1']
          have hrev2 : revFun (cycNextFin hm0 j) = cycNextFin hm0 j := by
            dsimp [revFun]; rw [dite_eq_right h2']
          rw [hrev1, hrev2]
      have hn0 : cycNextFin hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := Fin.ext (by
        dsimp [cycNextFin]; exact Nat.mod_eq_of_lt (by omega))
      have hnk : cycNextFin hm0 ⟨k, by omega⟩ = ⟨k + 1, hkm⟩ := Fin.ext (by
        dsimp [cycNextFin]; exact Nat.mod_eq_of_lt hkm)
      have h0_new : f_new ⟨0, hm0⟩ = dist (K.v a) (K.v c) := by
        dsimp [f_new]; rw [hτ'_app, hτ'_app, hn0]
        have hr0 : revFun ⟨0, hm0⟩ = ⟨0, hm0⟩ := by dsimp [revFun]
        have hr1 : revFun ⟨1, by omega⟩ = ⟨k, by omega⟩ := by
          dsimp [revFun]; rw [dite_eq_left (by dsimp; omega : 1 ≤ (⟨1, by omega⟩ : Fin m).1 ∧
            (⟨1, by omega⟩ : Fin m).1 ≤ k)]
        rw [hr0, hr1]
      have hk_new : f_new ⟨k, by omega⟩ = dist (K.v b) (K.v d) := by
        dsimp [f_new]; rw [hτ'_app, hτ'_app, hnk]
        have hrk : revFun ⟨k, by omega⟩ = ⟨1, by omega⟩ := by
          dsimp [revFun]; rw [dite_eq_left (by dsimp; omega : 1 ≤ (⟨k, by omega⟩ : Fin m).1 ∧
            (⟨k, by omega⟩ : Fin m).1 ≤ k)]
          exact Fin.ext (by dsimp; omega)
        have hrk1 : revFun ⟨k + 1, hkm⟩ = ⟨k + 1, hkm⟩ := by
          dsimp [revFun]; rw [dite_eq_right (by omega)]
        rw [hrk, hrk1]
      have h0_old : f_old ⟨0, hm0⟩ = dist (K.v a) (K.v b) := by
        dsimp [f_old]; rw [hn0]
      have hk_old : f_old ⟨k, by omega⟩ = dist (K.v c) (K.v d) := by
        dsimp [f_old]; rw [hnk]
      change ∑ j : Fin m, f_new j < ∑ j : Fin m, f_old j
      rw [hpart f_new, hpart f_old, hmid_eq, hhi_eq, h0_new, hk_new, h0_old, hk_old]
      linarith
    linarith [hτ_min τ']
  -- Every step of `σ` is `cycNext` or `cycPrev`, so `σ` is a cyclic shift (±1):
  have h1_step := hstep_bdry ⟨0, hm0⟩
  have hnxt0 : cycNextFin hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := Fin.ext (by
    dsimp [cycNextFin]; exact Nat.mod_eq_of_lt (by omega))
  rw [hnxt0] at h1_step
  rcases h1_step with hfwd | hbwd
  · have hall_fwd : ∀ r : Fin m, σ (cycNextFin hm0 r) = cycNextFin hm0 (σ r) := by
      have hind : ∀ k : ℕ, (hk : k < m) →
          σ ⟨k, hk⟩ = ⟨((σ ⟨0, hm0⟩).1 + k) % m, Nat.mod_lt _ hm0⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro hk
          match k with
          | 0 => apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (σ _).2]
          | 1 => rw [hfwd]; apply Fin.ext; dsimp [cycNextFin]
          | k' + 2 =>
            have hst := hstep_bdry ⟨k' + 1, by omega⟩
            have hnk : cycNextFin hm0 ⟨k' + 1, by omega⟩ = ⟨k' + 2, hk⟩ := Fin.ext (by
              dsimp [cycNextFin]; exact Nat.mod_eq_of_lt hk)
            rw [hnk] at hst
            rcases hst with hplus | hminus
            · rw [hplus, ihk (k' + 1) (by omega) (by omega)]; apply Fin.ext; dsimp [cycNextFin]
              rw [Nat.mod_add_mod, add_assoc]
            · exfalso
              have hprev_eq : cycPrevFin hm0 (σ ⟨k' + 1, by omega⟩) = σ ⟨k', by omega⟩ := by
                rw [ihk (k' + 1) (by omega) (by omega), ihk k' (by omega) (by omega)]
                apply Fin.ext; dsimp [cycPrevFin]
                rw [show ((σ ⟨0, hm0⟩).1 + (k' + 1)) % m + m - 1 =
                  ((σ ⟨0, hm0⟩).1 + (k' + 1)) % m + (m - 1) by omega, Nat.mod_add_mod,
                  show (σ ⟨0, hm0⟩).1 + (k' + 1) + (m - 1) = (σ ⟨0, hm0⟩).1 + k' + m by omega,
                  Nat.add_mod_right]
              rw [hprev_eq] at hminus
              have := congrArg Fin.val (σ.injective hminus); dsimp at this; omega
      intro r
      have h1' := hind (cycNextFin hm0 r).1 (cycNextFin hm0 r).2
      have h2' := hind r.1 r.2
      rw [Fin.eta] at h1' h2'
      rw [h1', h2']; apply Fin.ext; dsimp [cycNextFin]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod, add_assoc]
    dsimp [ConvexHemiSpherePoly.perimeter, polyTourLen]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hall_fwd r, dist_unitSphere_eq_arccos]
  · have hall_bwd : ∀ r : Fin m, σ (cycNextFin hm0 r) = cycPrevFin hm0 (σ r) := by
      have hind : ∀ k : ℕ, (hk : k < m) →
          σ ⟨k, hk⟩ = ⟨((σ ⟨0, hm0⟩).1 + m - k) % m, Nat.mod_lt _ hm0⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro hk
          match k with
          | 0 => apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (σ _).2]
          | 1 => rw [hbwd]; apply Fin.ext; dsimp [cycPrevFin]
          | k' + 2 =>
            have hst := hstep_bdry ⟨k' + 1, by omega⟩
            have hnk : cycNextFin hm0 ⟨k' + 1, by omega⟩ = ⟨k' + 2, hk⟩ := Fin.ext (by
              dsimp [cycNextFin]; exact Nat.mod_eq_of_lt hk)
            rw [hnk] at hst
            rcases hst with hplus | hminus
            · exfalso
              have hnext_eq : cycNextFin hm0 (σ ⟨k' + 1, by omega⟩) = σ ⟨k', by omega⟩ := by
                rw [ihk (k' + 1) (by omega) (by omega), ihk k' (by omega) (by omega)]
                apply Fin.ext; dsimp [cycNextFin]
                rw [Nat.mod_add_mod]; congr 1; omega
              rw [hnext_eq] at hplus
              have := congrArg Fin.val (σ.injective hplus); dsimp at this; omega
            · rw [hminus, ihk (k' + 1) (by omega) (by omega)]; apply Fin.ext; dsimp [cycPrevFin]
              rw [show ((σ ⟨0, hm0⟩).1 + m - (k' + 1)) % m + m - 1 =
                ((σ ⟨0, hm0⟩).1 + m - (k' + 1)) % m + (m - 1) by omega, Nat.mod_add_mod,
                show (σ ⟨0, hm0⟩).1 + m - (k' + 1) + (m - 1) =
                  ((σ ⟨0, hm0⟩).1 + m - (k' + 2)) + m by omega, Nat.add_mod_right]
      intro r
      have h1' := hind (cycNextFin hm0 r).1 (cycNextFin hm0 r).2
      have h2' := hind r.1 r.2
      rw [Fin.eta] at h1' h2'
      rw [h1', h2']; apply Fin.ext; dsimp [cycNextFin, cycPrevFin]
      have hr := r.2
      by_cases hlt : r.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt,
          show ((σ ⟨0, hm0⟩).1 + m - r.1) % m + m - 1 =
            ((σ ⟨0, hm0⟩).1 + m - r.1) % m + (m - 1) by omega, Nat.mod_add_mod,
          show (σ ⟨0, hm0⟩).1 + m - r.1 + (m - 1) =
            ((σ ⟨0, hm0⟩).1 + m - (r.1 + 1)) + m by omega, Nat.add_mod_right]
      · rw [show r.1 + 1 = m by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
          show r.1 = m - 1 by omega,
          show ((σ ⟨0, hm0⟩).1 + m - (m - 1)) % m + m - 1 =
            ((σ ⟨0, hm0⟩).1 + m - (m - 1)) % m + (m - 1) by omega, Nat.mod_add_mod,
          show (σ ⟨0, hm0⟩).1 + m - (m - 1) + (m - 1) = (σ ⟨0, hm0⟩).1 + m by omega,
          Nat.add_mod_right]
    dsimp [ConvexHemiSpherePoly.perimeter, polyTourLen]
    have hcomp : ∑ r : Fin m, dist (K.v (σ r)) (K.v (σ (cycNextFin hm0 r))) =
        ∑ r : Fin m, dist (K.v (cycPrevFin hm0 (σ r))) (K.v (σ r)) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hall_bwd r, dist_comm]
    rw [hcomp]
    let e_all : Fin m ≃ Fin m := σ.trans (cycNextEquiv hm0).symm
    rw [← Equiv.sum_comp e_all]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have he1 : e_all r = cycPrevFin hm0 (σ r) := rfl
    have he2 : cycNextFin hm0 (e_all r) = σ r := (cycNextFin_cycPrevFin hm0 (σ r)).1
    rw [he2, he1, dist_unitSphere_eq_arccos]

-- tier: T1
/-- **Polygon Sub-Tour Upper Bound**: for any injective vertex subsequence `orig : Fin m → Fin ℓ`
(`3 ≤ m`) with `K.v i = v (orig i)`, ordering `orig` cyclically along `Fin ℓ` yields a tour
`σ₀ : Equiv.Perm (Fin m)` with `polyTourLen K σ₀ ≤ spherePolygonPerim hℓ0 v`. -/
theorem exists_polyTourLen_le_perim {ℓ m : ℕ} (hℓ0 : 0 < ℓ)
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} (K : ConvexHemiSpherePoly m)
    {orig : Fin m → Fin ℓ} (horig_inj : Function.Injective orig)
    (hv_eq : ∀ i : Fin m, K.v i = v (orig i)) :
    ∃ σ₀ : Equiv.Perm (Fin m), polyTourLen K σ₀ ≤ spherePolygonPerim hℓ0 v := by
  have hm0 : 0 < m := K.hm_pos
  have hm3 : 3 ≤ m := K.hm
  let S_idx : Finset (Fin ℓ) := Finset.univ.image orig
  have hS_card : S_idx.card = m := by
    rw [Finset.card_image_of_injective _ horig_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin m ↪o Fin ℓ := S_idx.orderEmbOfFin hS_card
  have hemb_ex : ∀ r : Fin m, ∃ i : Fin m, orig i = emb r := fun r ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (S_idx.orderEmbOfFin_mem hS_card r); ⟨i, hi⟩
  choose σ_fun hσ_fun using hemb_ex
  have hσ_inj : Function.Injective σ_fun := fun r₁ r₂ h ↦
    emb.injective (by rw [← hσ_fun r₁, ← hσ_fun r₂, h])
  let σ₀ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ₀_orig : ∀ r : Fin m, orig (σ₀ r) = emb r := hσ_fun
  let gap : Fin m → ℕ := fun r ↦
    if r.1 + 1 < m then (emb (cycNextFin hm0 r)).1 - (emb r).1
    else (emb ⟨0, hm0⟩).1 + ℓ - (emb r).1
  have hgap_spec : ∀ r : Fin m, 1 ≤ gap r ∧ gap r < ℓ ∧
      ((emb r).1 + gap r) % ℓ = (emb (cycNextFin hm0 r)).1 := by
    intro r
    have h1 := (emb r).2; have h2 := (emb (cycNextFin hm0 r)).2
    by_cases hlt : r.1 + 1 < m
    · have hr_lt : r < cycNextFin hm0 r := Fin.lt_def.mpr (by
        dsimp [cycNextFin]; rw [Nat.mod_eq_of_lt hlt]; omega)
      have he_lt : (emb r).1 < (emb (cycNextFin hm0 r)).1 := emb.strictMono hr_lt
      simp only [gap, hlt, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (emb r).1 + ((emb (cycNextFin hm0 r)).1 - (emb r).1) =
          (emb (cycNextFin hm0 r)).1 by omega,
        Nat.mod_eq_of_lt h2]
    · have hnxt0 : cycNextFin hm0 r = ⟨0, hm0⟩ := Fin.ext (by
        dsimp [cycNextFin]; rw [show r.1 + 1 = m by have := r.2; omega, Nat.mod_self])
      have h0_lt : (⟨0, hm0⟩ : Fin m) < r := Fin.lt_def.mpr (by dsimp; have := r.2; omega)
      have he_lt : (emb ⟨0, hm0⟩).1 < (emb r).1 := emb.strictMono h0_lt
      simp only [gap, hlt, ↓reduceIte, hnxt0]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (emb r).1 + ((emb ⟨0, hm0⟩).1 + ℓ - (emb r).1) = (emb ⟨0, hm0⟩).1 + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (emb ⟨0, hm0⟩).2]
  let step : ∀ r : Fin m, ℕ → Fin ℓ := fun r t ↦ ⟨((emb r).1 + t) % ℓ, Nat.mod_lt _ hℓ0⟩
  have hstep_tri : ∀ (r : Fin m) (d : ℕ),
      dist (v (emb r)) (v (step r d)) ≤
        ∑ t ∈ Finset.range d, dist (v (step r t)) (v (cycNextFin hℓ0 (step r t))) := by
    intro r d; induction d with
    | zero =>
      have h0 : step r 0 = emb r := Fin.ext (by dsimp [step]; exact Nat.mod_eq_of_lt (emb r).2)
      rw [h0, dist_self, Finset.range_zero, Finset.sum_empty]
    | succ d ihd =>
      rw [Finset.sum_range_succ]
      have hnxt : cycNextFin hℓ0 (step r d) = step r (d + 1) := Fin.ext (by
        dsimp [step, cycNextFin]; rw [Nat.mod_add_mod, add_assoc])
      rw [hnxt]; exact (dist_triangle _ (v (step r d)) _).trans (add_le_add ihd le_rfl)
  have hle_sum : polyTourLen K σ₀ ≤
      ∑ p : Σ r : Fin m, Fin (gap r),
        dist (v (step p.1 p.2.1)) (v (cycNextFin hℓ0 (step p.1 p.2.1))) := by
    rw [Fintype.sum_sigma]; dsimp [polyTourLen]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [hv_eq _, hv_eq _, hσ₀_orig r, hσ₀_orig (cycNextFin hm0 r)]
    have hend : step r (gap r) = emb (cycNextFin hm0 r) := Fin.ext (hgap_spec r).2.2
    rw [← hend, Fin.sum_univ_eq_sum_range (fun t ↦ dist (v (step r t))
      (v (cycNextFin hℓ0 (step r t)))) (gap r)]
    exact hstep_tri r (gap r)
  let f : (Σ r : Fin m, Fin (gap r)) → Fin ℓ := fun p ↦ step p.1 p.2.1
  have hf_surj : Function.Surjective f := by
    intro j
    by_cases hj_ge : (emb ⟨m - 1, by omega⟩).1 ≤ j.1 ∨ j.1 < (emb ⟨0, hm0⟩).1
    · let rlast : Fin m := ⟨m - 1, by omega⟩
      have hrl_eq : (emb rlast).1 = (emb ⟨m - 1, by omega⟩).1 := rfl
      have hgl : gap rlast = (emb ⟨0, hm0⟩).1 + ℓ - (emb rlast).1 := by
        simp only [gap, rlast, show ¬(m - 1 + 1 < m) by omega, ↓reduceIte]
      have hlt_j := j.2; have h1 := (emb ⟨0, hm0⟩).2; have h2 := (emb rlast).2
      rcases hj_ge with hge | hlt
      · refine ⟨⟨rlast, ⟨j.1 - (emb rlast).1, by rw [hgl]; omega⟩⟩, Fin.ext ?_⟩
        dsimp [f, step]; rw [show (emb rlast).1 + (j.1 - (emb rlast).1) = j.1 by omega,
          Nat.mod_eq_of_lt hlt_j]
      · refine ⟨⟨rlast, ⟨j.1 + ℓ - (emb rlast).1, by rw [hgl]; omega⟩⟩, Fin.ext ?_⟩
        dsimp [f, step]; rw [show (emb rlast).1 + (j.1 + ℓ - (emb rlast).1) = j.1 + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt_j]
    · push Not at hj_ge
      let S_le : Finset (Fin m) := Finset.univ.filter (fun r ↦ (emb r).1 ≤ j.1)
      have hS_ne : S_le.Nonempty := ⟨⟨0, hm0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge.2⟩⟩
      set r := S_le.max' hS_ne
      have hr_le : (emb r).1 ≤ j.1 := (Finset.mem_filter.mp (Finset.max'_mem S_le hS_ne)).2
      have hr_lt_last : r.1 + 1 < m := by
        by_contra hge
        have hreq : r = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := r.2; omega)
        rw [hreq] at hr_le; omega
      have hnxt_r : cycNextFin hm0 r = ⟨r.1 + 1, hr_lt_last⟩ := Fin.ext (by
        dsimp [cycNextFin]; exact Nat.mod_eq_of_lt hr_lt_last)
      have hnxt_gt : j.1 < (emb (cycNextFin hm0 r)).1 := by
        by_contra hle; push Not at hle
        have hmem : cycNextFin hm0 r ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hle_m : (cycNextFin hm0 r).1 ≤ r.1 := Finset.le_max' S_le _ hmem
        rw [hnxt_r] at hle_m; dsimp at hle_m; omega
      have hgr : gap r = (emb (cycNextFin hm0 r)).1 - (emb r).1 := by
        simp only [gap, hr_lt_last, ↓reduceIte]
      refine ⟨⟨r, ⟨j.1 - (emb r).1, by omega⟩⟩, Fin.ext ?_⟩
      dsimp [f, step]; rw [show (emb r).1 + (j.1 - (emb r).1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hcard_eq : Fintype.card (Σ r : Fin m, Fin (gap r)) = Fintype.card (Fin ℓ) := by
    rw [Fintype.card_sigma, Fintype.card_fin]; simp only [Fintype.card_fin]
    have htel : ∀ k : ℕ, (hk : k < m) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < k), gap r =
          (emb ⟨k, hk⟩).1 - (emb ⟨0, hm0⟩).1 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        let rk : Fin m := ⟨k, by omega⟩
        have hrk_eq : (emb rk).1 = (emb ⟨k, by omega⟩).1 := rfl
        have hfilt : Finset.univ.filter (fun r : Fin m ↦ r.1 < k + 1) =
            insert rk (Finset.univ.filter (fun r : Fin m ↦ r.1 < k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rk]; omega
        have hnot : rk ∉ Finset.univ.filter (fun r : Fin m ↦ r.1 < k) := by simp [rk]
        have hnk : cycNextFin hm0 rk = ⟨k + 1, hk⟩ := Fin.ext (by
          dsimp [cycNextFin, rk]; exact Nat.mod_eq_of_lt hk)
        have hgk : gap rk = (emb ⟨k + 1, hk⟩).1 - (emb rk).1 := by
          simp only [gap, rk, hk, ↓reduceIte]; rw [hnk]
        have hm1 : (emb ⟨0, hm0⟩).1 ≤ (emb rk).1 := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
        have hm2 : (emb rk).1 ≤ (emb ⟨k + 1, hk⟩).1 :=
          emb.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
        rw [hfilt, Finset.sum_insert hnot, ihk (by omega), hgk]; omega
    have hall : (Finset.univ : Finset (Fin m)) =
        insert ⟨m - 1, by omega⟩ (Finset.univ.filter (fun r : Fin m ↦ r.1 < m - 1)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]; have := r.2; omega
    have hln : (⟨m - 1, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun r : Fin m ↦ r.1 < m - 1) := by
      simp
    have hgl : gap ⟨m - 1, by omega⟩ = (emb ⟨0, hm0⟩).1 + ℓ - (emb ⟨m - 1, by omega⟩).1 := by
      simp only [gap, show ¬(m - 1 + 1 < m) by omega, ↓reduceIte]
    have hle_ends : (emb ⟨0, hm0⟩).1 ≤ (emb ⟨m - 1, by omega⟩).1 :=
      emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hlt_l : (emb ⟨m - 1, by omega⟩).1 < ℓ := (emb ⟨m - 1, by omega⟩).2
    rw [hall, Finset.sum_insert hln, htel (m - 1) (by omega), hgl]; omega
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hf_surj, hcard_eq⟩
  refine ⟨σ₀, hle_sum.trans_eq ?_⟩
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ ↦ rfl)

/-! #### 5.5 Headline Theorem: Unconditional Spherical Isoperimetric Inequality -/

-- tier: T2
/-- **Unconditional Spherical Isoperimetric Inequality for Simple Closed Geodesic Polygons**
(Osserman 1978 / Burago–Zalgaller Theorem 10.2.1, proved unconditionally with zero external GMT
axioms via hemisphere containment, gnomonic convex hull, 2-opt uncrossing, Girard's theorem, and
the Bol–Fiala inner parallel flow):
for every simple closed spherical geodesic polygon `v : Fin ℓ → RoundSphere 2 0 1` (`ℓ ≥ 3`) with
trace `Γ = spherePolygonTrace hℓ0 v`, perimeter `L = spherePolygonPerim hℓ0 v`, and any open set
`Ω ⊆ Γᶜ` with `frontier Ω ⊆ Γ` (in particular either open Jordan component `Ω⁺, Ω⁻` of `Γᶜ`)
satisfying `A := (roundSphereMeasure 2 0 1 Ω).toReal ≤ 2 * Real.pi`, one has
`A * (4 * Real.pi - A) ≤ L ^ 2`. -/
theorem spherical_isoperimetric_polygon {ℓ : ℕ}
    {v : Fin ℓ → RoundSphere 2 (0 : Euc 3) 1} (hv : IsSimpleSpherePolygon v)
    {Ω : Set (RoundSphere 2 (0 : Euc 3) 1)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ (spherePolygonTrace (by have := hv.hℓ; omega) v)ᶜ)
    (hΩ_fr : frontier Ω ⊆ spherePolygonTrace (by have := hv.hℓ; omega) v)
    (hA_le : (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤ 2 * Real.pi) :
    let hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
    let A := (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal
    let L := spherePolygonPerim hℓ0 v
    A * (4 * Real.pi - A) ≤ L ^ 2 := by
  dsimp only
  have hℓ0 : 0 < ℓ := by have := hv.hℓ; omega
  set A := (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal
  set L := spherePolygonPerim hℓ0 v
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  by_cases hL_ge : 2 * Real.pi ≤ L
  · nlinarith [sq_nonneg (2 * Real.pi - A), Real.pi_pos]
  · push Not at hL_ge
    rcases Set.eq_empty_or_nonempty Ω with rfl | hΩ_ne
    · have hA0 : A = 0 := by simp [A]
      rw [hA0, zero_mul]; exact sq_nonneg L
    · obtain ⟨m₀, δ, hm₀, hδ_pos, _, hΓ_ge, hΩ_ge⟩ :=
        simpleSpherePolygon_hemisphere_of_perim_lt_two_pi hv hL_ge hΩ_open hΩ_fr hA_le
      obtain ⟨e₁, e₂, h1, h2, h12, h1m, h2m, hc12, hc2m, hcm1⟩ :=
        exists_orthonormal_right_basis hm₀
      obtain ⟨m, K, orig, hKm₀, horig_inj, hv_eq, hΩ_sub_K, hE_min⟩ :=
        exists_convexHemiSpherePoly_of_hemisphere_polygon hℓ0 h1 h2 hm₀ h12 h1m h2m
          hc12 hc2m hcm1 hδ_pos hΩ_open hΩ_ne hΩ_sub hΩ_fr hΓ_ge hΩ_ge
      have h1m' : ⟪e₁, K.m₀⟫ = 0 := hKm₀ ▸ h1m
      have h2m' : ⟪e₂, K.m₀⟫ = 0 := hKm₀ ▸ h2m
      have hc12' : cross3 e₁ e₂ = K.m₀ := hKm₀ ▸ hc12
      have hc2m' : cross3 e₂ K.m₀ = e₁ := hKm₀ ▸ hc2m
      have hcm1' : cross3 K.m₀ e₁ = e₂ := hKm₀ ▸ hcm1
      have hE_min' : ∀ i : Fin m, gnomProj e₁ e₂ K.m₀ (K.v i).coeEuc ∉
          convexHull ℝ (((Finset.univ.image (fun j : Fin m ↦
            gnomProj e₁ e₂ K.m₀ (K.v j).coeEuc)).erase
              (gnomProj e₁ e₂ K.m₀ (K.v i).coeEuc) : Finset ℂ) : Set ℂ) := by
        simpa [hKm₀] using hE_min
      obtain ⟨σ₀, hσ₀_le⟩ := exists_polyTourLen_le_perim hℓ0 K horig_inj hv_eq
      have hper_le : K.perimeter ≤ L :=
        (K.perimeter_le_polyTourLen h1 h2 h12 h1m' h2m' hc12' hc2m' hcm1' hE_min' σ₀).trans hσ₀_le
      have hper_nn : 0 ≤ K.perimeter :=
        Finset.sum_nonneg fun _ _ ↦ Real.arccos_nonneg _
      have : IsFiniteMeasure (roundSphereMeasure 2 (0 : Euc 3) 1) :=
        isFiniteMeasure_roundSphereMeasure 2 0 one_pos
      set A_K := (roundSphereMeasure 2 (0 : Euc 3) 1 K.openInterior).toReal
      have hA_le_AK : A ≤ A_K := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hΩ_sub_K)
      have hAK_le_2pi : A_K ≤ 2 * Real.pi := by
        let n₀ : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere K.m₀ K.hm₀
        have hsub_ball : K.openInterior ⊆ Metric.ball n₀ (Real.pi / 2) := by
          intro x hx
          rw [Metric.mem_ball, dist_unitSphere_eq_arccos]
          have hpos : 0 < ⟪x.coeEuc, n₀.coeEuc⟫ := K.girard_area_and_hemi.1 x hx
          rw [← Real.arccos_zero]
          exact Real.arccos_lt_arccos (by norm_num) hpos (by
            calc ⟪x.coeEuc, n₀.coeEuc⟫ ≤ |⟪x.coeEuc, n₀.coeEuc⟫| := le_abs_self _
              _ ≤ ‖x.coeEuc‖ * ‖n₀.coeEuc‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [norm_coeEuc_unitSphere, norm_coeEuc_unitSphere, mul_one])
        have hball_meas := roundSphereMeasure_ball_eq_sin_half_sq n₀ (α := Real.pi / 2)
          (by positivity) (by linarith [Real.pi_pos])
        have hsin_q : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
          have h1' := Real.cos_two_mul (Real.pi / 4)
          have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4)
          rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1'
          rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]; linarith
        have hball_toReal : (roundSphereMeasure 2 (0 : Euc 3) 1
            (Metric.ball n₀ (Real.pi / 2))).toReal = 2 * Real.pi := by
          rw [hball_meas, hsin_q, ENNReal.toReal_ofReal (by positivity)]; ring
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ball)).trans_eq
          hball_toReal
      have hquad_mono : A * (4 * Real.pi - A) ≤ A_K * (4 * Real.pi - A_K) := by
        nlinarith [hA_le_AK, hAK_le_2pi, hA_le]
      have hisop_K : A_K * (4 * Real.pi - A_K) ≤ K.perimeter ^ 2 := K.isoperimetric
      have hsq_le : K.perimeter ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hper_nn hper_le 2
      linarith

end RoughRicciPolytopes
