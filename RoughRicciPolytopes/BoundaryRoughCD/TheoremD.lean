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

public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryCDAndRCD
public import RoughRicciPolytopes.BoundaryRoughCD.JungVoronoi
public import RoughRicciPolytopes.Polytopes.SkeletonPathStretch
public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import RoughRicciPolytopes.RoughTransport.PerturbedWasserstein
public import RoughRicciPolytopes.RoughTransport.SharpCalibration

/-!
# Calibrated Rough Curvature on Polytopal Boundaries (`MainTheorem D`)

This module formalizes Section 6.1 (`thm:calibrated-rough-curvature` and
`cor:combinatorial-nonvacuity`, `AlexandrovSpectralPolytopes-2026.tex` L1884–1945):

1. **Dimensionless Weak and Strong Boundary Rough-Scale Ratios**:
   * `boundaryWeakRoughScale` ($h_0 := 4 R_{\partial P}(P)$),
   * `boundaryStrongRoughScale` ($h_s := \sqrt{8 D_V R_{\partial P}(P)}$),
   * `roughScaleRatioWeak` ($\kappa_0(P) := 4 R_{\partial P}(P) / D_V$),
   * `roughScaleRatioStrong` ($\kappa_s(P) := \sqrt{8 R_{\partial P}(P) / D_V}$).
2. **`thm_calibrated_rough_curvature` (`MainTheorem D`, L1886–1903)**:
   for every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$),
   the discretized boundary-vertex metric-measure space $(V, d_{\partial P}, m_V)$
   (`boundaryVertexMMS P`) satisfies:
   * (1) weak $h_0\text{-}\mathsf{CD}(0, d - 1)$ at $h_0 = 4 R_{\partial P}(P)$;
   * (2) strong $h_s\text{-}\mathsf{CD}^s(0, d - 1)$ at $h_s = \sqrt{8 D_V R_{\partial P}(P)}$;
   * (3) $h\text{-}\operatorname{Curv}(V, d_{\partial P}, m_V) \ge 0$ for all
     $h \ge 4 R_{\partial P}(P)$;
   * (4) $\mathbb{D}((V, d_{\partial P}, m_V), (\partial P, d_{\partial P}, \mu))
     \le R_{\partial P}(P)$;
   * exact sharp calibration equivalences relative to `thm_sharp_vacuity_calibration`:
     $\kappa_0(P) < 1 / 4 \iff 16 R_{\partial P}(P) < D_V$ and
     $\kappa_s(P) < 1 / 2 \iff 32 R_{\partial P}(P) < D_V$.
3. **`cor_combinatorial_nonvacuity` (`cor:combinatorial-nonvacuity`, L1919–1935)**:
   explicit combinatorial diameter and edge-aspect bounds on $\kappa_0(P)$ and $\kappa_s(P)$ for
   simplicial convex $d$-polytopes ($d \ge 3$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal BigOperators Topology

namespace RoughRicciPolytopes

/-! ### 1. Elementary `T0` Algebraic Helpers -/

-- tier: T0
theorem rough_scale_strong_sq_eq (D R : ℝ) :
    8 * D * R = 2 * D * (4 * R) :=
  by
  field_simp
  ring

-- tier: T0
theorem rough_scale_nonvacuous_iff_mul {D R : ℝ} (hD : 0 < D) :
    4 * R / D < 1 ↔ 4 * R < D := by
  rw [div_lt_one hD]

-- tier: T0
theorem v3_calibrated_weak_iff {R D : ℝ} (hD : 0 < D) :
    4 * R / D < 1 / 4 ↔ 16 * R < D := by
  rw [div_lt_iff₀ hD]
  constructor <;> intro h <;> linarith

-- tier: T0
theorem v3_calibrated_strong_iff {R D : ℝ} (hD : 0 < D) :
    8 * R / D < 1 / 4 ↔ 32 * R < D := by
  rw [div_lt_iff₀ hD]
  constructor <;> intro h <;> linarith

-- tier: T0
theorem strong_scale_ratio_eq_sqrt {D R : ℝ} (hD : 0 < D) (hR : 0 ≤ R) :
    Real.sqrt (8 * D * R) / D = Real.sqrt (2 * (4 * R / D)) := by
  have h1 : 8 * D * R / D ^ 2 = 2 * (4 * R / D) := by
    field_simp [hD.ne']
    ring
  calc Real.sqrt (8 * D * R) / D
      = Real.sqrt (8 * D * R) / Real.sqrt (D ^ 2) := by rw [Real.sqrt_sq hD.le]
    _ = Real.sqrt (8 * D * R / D ^ 2) := (Real.sqrt_div (by positivity) (D ^ 2)).symm
    _ = Real.sqrt (2 * (4 * R / D)) := by rw [h1]

-- tier: T0
theorem comb_nonvacuity_ratio_bound {D_V l lam diam h₀ : ℝ}
    (hDV : 0 < D_V) (hl : 0 < l) (hlam : 0 < lam) (hdiam : 0 < diam)
    (hh0 : 0 ≤ h₀) (hbd : l * diam / lam ≤ D_V) :
    h₀ / D_V ≤ h₀ * lam / (l * diam) := by
  have hld_pos : 0 < l * diam := mul_pos hl hdiam
  have hfrac_pos : 0 < l * diam / lam := div_pos hld_pos hlam
  have _ := hDV
  calc h₀ / D_V
      ≤ h₀ / (l * diam / lam) := div_le_div_of_nonneg_left hh0 hfrac_pos hbd
    _ = h₀ * lam / (l * diam) := by field_simp [hl.ne', hdiam.ne', hlam.ne']

/-! ### 2. Boundary Roughness Scales, Ratios, and Support Diameter -/

/-- Weak boundary roughness scale $h_0(P) := 4 R_{\partial P}(P)$ (`L1890`). -/
def boundaryWeakRoughScale {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) : ℝ :=
  4 * boundaryVoronoiRadius P hd

/-- Strong boundary roughness scale $h_s(P) := \sqrt{8 D_V R_{\partial P}(P)}$ (`L1891`). -/
def boundaryStrongRoughScale {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) : ℝ :=
  Real.sqrt (8 * vertexBoundaryDiam P hd * boundaryVoronoiRadius P hd)

/-- Dimensionless weak boundary rough-scale ratio
$\kappa_0(P) := 4 R_{\partial P}(P) / D_V$ (`L1897`). -/
def roughScaleRatioWeak {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) : ℝ :=
  4 * boundaryVoronoiRadius P hd / vertexBoundaryDiam P hd

/-- Dimensionless strong boundary rough-scale ratio
$\kappa_s(P) := \sqrt{8 R_{\partial P}(P) / D_V}$ (`L1901`). -/
def roughScaleRatioStrong {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) : ℝ :=
  Real.sqrt (8 * boundaryVoronoiRadius P hd / vertexBoundaryDiam P hd)

/-- The range of `vertexBoundaryEmbedding P hd` coincides with `vertexBoundarySet P hd`. -/
theorem range_vertexBoundaryEmbedding_eq {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    Set.range (vertexBoundaryEmbedding P hd) = vertexBoundarySet P hd := by
  ext x
  simp only [Set.mem_range, vertexBoundaryEmbedding, Function.Embedding.coeFn_mk,
    vertexBoundarySet]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(Fintype.equivFin P.Vertex).symm i, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Fintype.equivFin P.Vertex v, ?_⟩
    simp

/-- The metric diameter of `(boundaryVoronoiDiscretization P hd).NetCarrier` equals
`vertexBoundaryDiam P hd` (`1 ≤ d`). -/
theorem diam_univ_boundaryNetCarrier_eq {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    Metric.diam (Set.univ : Set (boundaryVoronoiDiscretization P hd).NetCarrier) =
      vertexBoundaryDiam P hd := by
  let D := boundaryVoronoiDiscretization P hd
  have himg : (Subtype.val : D.NetCarrier → BoundaryPoint P) ''
      (Set.univ : Set D.NetCarrier) = vertexBoundarySet P hd := by
    rw [Set.image_univ, Subtype.range_val]
    exact range_vertexBoundaryEmbedding_eq P hd
  have hisom : Isometry (Subtype.val : D.NetCarrier → BoundaryPoint P) := fun _ _ ↦ rfl
  calc Metric.diam (Set.univ : Set D.NetCarrier)
      = Metric.diam ((Subtype.val : D.NetCarrier → BoundaryPoint P) '' Set.univ) :=
        (hisom.diam_image Set.univ).symm
    _ = vertexBoundaryDiam P hd := by rw [himg]; rfl

/-- For every full-dimensional polytope `P : ConvexPolytope d` (`2 ≤ d`), the support diameter of
`boundaryVertexMMS P` equals `vertexBoundaryDiam P` ($\operatorname{diam}(\operatorname{supp}[m_V],
d_{\partial P}) = D_V$, `L1916`). -/
theorem diam_support_boundaryVertexMMS_eq {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d) :
    Metric.diam (boundaryVertexMMS P (by omega)).support = vertexBoundaryDiam P (by omega) := by
  rw [support_boundaryVertexMMS_eq_univ P hd, diam_univ_boundaryNetCarrier_eq P (by omega)]

/-- Every full-dimensional polytope `P : ConvexPolytope d` (`1 ≤ d`) has strictly positive
combinatorial diameter $\Delta(P) \ge 1$. -/
theorem combDiam_pos_of_one_le {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    0 < P.combDiam := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.pos_of_ne_zero
    (SimpleGraph.connected_iff_diam_ne_zero.mp P.oneSkeleton_connected)

/-- Exact identity $\kappa_s(P) = h_s(P) / D_V = \sqrt{2\,\kappa_0(P)}$ (`L1901`, `L1927`). -/
theorem roughScaleRatioStrong_eq_sqrt_two_mul_weak {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d) :
    roughScaleRatioStrong P (by omega) =
        boundaryStrongRoughScale P (by omega) / vertexBoundaryDiam P (by omega) ∧
      roughScaleRatioStrong P (by omega) =
        Real.sqrt (2 * roughScaleRatioWeak P (by omega)) := by
  have hDV : 0 < vertexBoundaryDiam P (by omega) := vertexBoundaryDiam_pos P hd
  have hR : 0 ≤ boundaryVoronoiRadius P (by omega) := boundaryVoronoiRadius_nonneg P (by omega)
  have hrat : boundaryStrongRoughScale P (by omega) / vertexBoundaryDiam P (by omega) =
      Real.sqrt (2 * roughScaleRatioWeak P (by omega)) := by
    unfold boundaryStrongRoughScale roughScaleRatioWeak
    exact strong_scale_ratio_eq_sqrt hDV hR
  have hinner : 8 * boundaryVoronoiRadius P (by omega) / vertexBoundaryDiam P (by omega) =
      2 * roughScaleRatioWeak P (by omega) := by
    unfold roughScaleRatioWeak
    ring
  refine ⟨?_, ?_⟩
  · rw [roughScaleRatioStrong, hinner, hrat]
  · rw [roughScaleRatioStrong, hinner]

/-! ### 3. MainTheorem D: Calibrated Rough Curvature on Polytopal Boundaries -/

/-- **MainTheorem D (`thm_calibrated_rough_curvature`, `thm:calibrated-rough-curvature`,
`AlexandrovSpectralPolytopes-2026.tex` L1886–1903)**:
let $P \subset \mathbb{R}^d$ ($3 \le d$) be a full-dimensional compact convex $d$-polytope with
intrinsic boundary metric $d_{\partial P}$, boundary Voronoi measure $m_V$, covering radius
$R_{\partial P}(P) = \text{`boundaryVoronoiRadius P`}$, and vertex diameter
$D_V = \text{`vertexBoundaryDiam P`}$. Then $(V, d_{\partial P}, m_V)$
(`boundaryVertexMMS P`) satisfies:
1. weak $h_0\text{-}\mathsf{CD}(0, d - 1)$ at scale $h_0 := 4 R_{\partial P}(P)$;
2. strong $h_s\text{-}\mathsf{CD}^s(0, d - 1)$ at scale $h_s := \sqrt{8 D_V R_{\partial P}(P)}$;
3. $h\text{-}\operatorname{Curv}(V, d_{\partial P}, m_V) \ge 0$ for every
   $h \ge 4 R_{\partial P}(P)$;
4. $\mathbb{D}((V, d_{\partial P}, m_V), (\partial P, d_{\partial P}, \mu))
   \le R_{\partial P}(P)$;
and, relative to the exact $K = 0$ vacuity calibration of `thm_sharp_vacuity_calibration`:
* $\kappa_0(P) < 1 / 4 \iff 4 R_{\partial P}(P) < \operatorname{diam}(\operatorname{supp}[m_V]) / 4
  \iff 16 R_{\partial P}(P) < D_V$;
* $\kappa_s(P) < 1 / 2 \iff \sqrt{8 D_V R_{\partial P}(P)} <
  \operatorname{diam}(\operatorname{supp}[m_V]) / 2 \iff 32 R_{\partial P}(P) < D_V$. -/
theorem thm_calibrated_rough_curvature {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    let hd1 : 1 ≤ d := by omega
    let M_V := boundaryVertexMMS P hd1
    let R := boundaryVoronoiRadius P hd1
    let D_V := vertexBoundaryDiam P hd1
    -- (1) Weak `h₀-CD(0, d - 1)` at `h₀ = 4 R_∂P(P)`
    RoughCD M_V (4 * R) 0 ((d : ℝ) - 1) ∧
    -- (2) Strong `h_s-CD^s(0, d - 1)` at `h_s = √(8 D_V R_∂P(P))`
    RoughCDs M_V (Real.sqrt (8 * D_V * R)) 0 ((d : ℝ) - 1) ∧
    -- (3) `h-Curv(V, d_∂P, m_V) ≥ 0` for all `h ≥ 4 R_∂P(P)`
    (∀ {h : ℝ}, 4 * R ≤ h → RoughCurv M_V h 0) ∧
    -- (4) Sturm transportation distance bound `D((V, d_∂P, m_V), (∂P, d_∂P, μ)) ≤ R_∂P(P)`
    (TauCeti.sturmEDist 2 M_V.reference (BoundaryPolytopeMMS P).reference).toReal ≤ R ∧
    -- Exact support diameter identity `diam(supp[m_V]) = D_V`
    Metric.diam M_V.support = D_V ∧
    -- Sharp weak calibration equivalences relative to `D_V / 4` (`κ₀(P) < 1/4 ↔ 16 R_∂P < D_V`)
    ((roughScaleRatioWeak P hd1 < 1 / 4 ↔ 4 * R < Metric.diam M_V.support / 4) ∧
      (roughScaleRatioWeak P hd1 < 1 / 4 ↔ 16 * R < D_V)) ∧
    -- Sharp strong calibration equivalences relative to `D_V / 2` (`κ_s(P) < 1/2 ↔ 32 R_∂P < D_V`)
    ((roughScaleRatioStrong P hd1 < 1 / 2 ↔
        Real.sqrt (8 * D_V * R) < Metric.diam M_V.support / 2) ∧
      (roughScaleRatioStrong P hd1 < 1 / 2 ↔ 32 * R < D_V)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set M_V := boundaryVertexMMS P hd1
  set R := boundaryVoronoiRadius P hd1
  set D_V := vertexBoundaryDiam P hd1
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hR_nn : 0 ≤ R := boundaryVoronoiRadius_nonneg P hd1
  have hDV_pos : 0 < D_V := vertexBoundaryDiam_pos P hd2
  have : (BoundaryPolytopeMMS P).reference.IsOpenPosMeasure :=
    isOpenPosMeasure_boundaryPolytopeMMS P hd2
  have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference :=
    isProbabilityMeasure_boundaryPolytopeMMS P hd2
  -- Part (1): `thm_boundary_curvatureDimension_zero` + `roughCD_of_voronoiDiscretization`
  have hpart1 : RoughCD M_V (4 * R) 0 ((d : ℝ) - 1) :=
    roughCD_of_voronoiDiscretization hN_ge1 (thm_boundary_curvatureDimension_zero P hd)
      (boundaryVoronoiDiscretization P hd1) le_rfl
  -- Support diameter and sharp vacuity calibration package on `M_V`
  have hsupp_diam : Metric.diam M_V.support = D_V :=
    diam_support_boundaryVertexMMS_eq P hd2
  have hsupp_bdd : Bornology.IsBounded M_V.support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hsupp_pos : 0 < Metric.diam M_V.support := hsupp_diam ▸ hDV_pos
  have hcalib := thm_sharp_vacuity_calibration M_V hsupp_bdd hsupp_pos
  -- Part (2): Case split `4 R ≤ D_V / 8` (Bonciocat Remark 3.3) vs `D_V / 8 < 4 R`
  -- (`thm_sharp_vacuity_calibration` Part (2), L1914–1916)
  have hpart2 : RoughCDs M_V (Real.sqrt (8 * D_V * R)) 0 ((d : ℝ) - 1) := by
    rcases le_or_gt (4 * R) (D_V / 8) with hle_eight | hgt_eight
    · have _ := hle_eight
      have hstrong := roughCDs_of_roughCD_of_diam_le hDV_pos.le (by positivity) le_rfl hN_ge1
        (diam_univ_boundaryNetCarrier_eq P hd1).le hpart1
      rwa [← rough_scale_strong_sq_eq D_V R] at hstrong
    · have hhalf_le : Metric.diam M_V.support / 2 ≤ Real.sqrt (8 * D_V * R) := by
        rw [hsupp_diam]
        have hsq_lt : (D_V / 2) ^ 2 < 8 * D_V * R := by nlinarith
        calc D_V / 2
            = Real.sqrt ((D_V / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (8 * D_V * R) := Real.sqrt_le_sqrt hsq_lt.le
      exact hcalib.2.1.2.2 hN_ge1 hhalf_le
  -- Part (3): `thm_boundary_curvatureDimensionInfinity_zero` + `thm_BS_Stability`
  have hpart3 : ∀ {h : ℝ}, 4 * R ≤ h → RoughCurv M_V h 0 := by
    intro h hh
    have hR_le_div : (boundaryVoronoiDiscretization P hd1).radius ≤ h / 4 := by
      change R ≤ h / 4
      linarith
    exact thm_BS_Stability (BoundaryPolytopeMMS P) (by linarith)
      (thm_boundary_curvatureDimensionInfinity_zero P hd)
      (boundaryVoronoiDiscretization P hd1) hR_le_div
  -- Part (4): `sturmDist_boundaryVertexMMS_le`
  have hpart4 :
      (TauCeti.sturmEDist 2 M_V.reference (BoundaryPolytopeMMS P).reference).toReal ≤ R :=
    sturmDist_boundaryVertexMMS_le P hd2
  -- Calibration equivalences:
  have hweak_iff2 : roughScaleRatioWeak P hd1 < 1 / 4 ↔ 16 * R < D_V :=
    v3_calibrated_weak_iff hDV_pos
  have hweak_iff1 :
      roughScaleRatioWeak P hd1 < 1 / 4 ↔ 4 * R < Metric.diam M_V.support / 4 := by
    rw [hweak_iff2, hsupp_diam]
    constructor <;> intro h <;> linarith
  have hstrong_sq_iff : roughScaleRatioStrong P hd1 < 1 / 2 ↔ 8 * R / D_V < 1 / 4 := by
    unfold roughScaleRatioStrong
    have hnn : 0 ≤ 8 * R / D_V := div_nonneg (by positivity) hDV_pos.le
    constructor
    · intro hlt
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt hnn] at hsq
      linarith
    · intro hlt
      calc Real.sqrt (8 * R / D_V)
          < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hnn (by linarith)
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hstrong_iff2 : roughScaleRatioStrong P hd1 < 1 / 2 ↔ 32 * R < D_V :=
    hstrong_sq_iff.trans (v3_calibrated_strong_iff hDV_pos)
  have hstrong_iff1 :
      roughScaleRatioStrong P hd1 < 1 / 2 ↔
        Real.sqrt (8 * D_V * R) < Metric.diam M_V.support / 2 := by
    rw [hstrong_iff2, hsupp_diam]
    constructor
    · intro hlt
      have hsq_lt : 8 * D_V * R < (D_V / 2) ^ 2 := by nlinarith
      calc Real.sqrt (8 * D_V * R)
          < Real.sqrt ((D_V / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = D_V / 2 := Real.sqrt_sq (by positivity)
    · intro hlt
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (by positivity)] at hsq
      nlinarith
  exact ⟨hpart1, hpart2, hpart3, hpart4, hsupp_diam,
    ⟨hweak_iff1, hweak_iff2⟩, ⟨hstrong_iff1, hstrong_iff2⟩⟩

/-! ### 4. Simplicial Combinatorial Non-Vacuity Corollary -/

/-- **Corollary (`cor_combinatorial_nonvacuity`, `cor:combinatorial-nonvacuity`,
`AlexandrovSpectralPolytopes-2026.tex` L1919–1935)**:
for every simplicial convex $d$-polytope $P \subset \mathbb{R}^d$ ($3 \le d$) with combinatorial
diameter $\Delta = \text{`P.combDiam`}$, edge-length bounds
$\ell_T = \text{`minEdgeLength P`}$ and $L_T = \text{`maxEdgeLength P`}$, and skeleton stretch
factor $\varsigma_{\partial P}(P) = \text{`boundaryStretchFactor P`}$:
1. $\kappa_0(P) \le 4 \sqrt{\frac{d - 1}{2 d}}\,\varsigma_{\partial P}(P)\,\frac{L_T}{\ell_T}\,
   \frac{1}{\Delta} \le 2 \sqrt{2}\,\varsigma_{\partial P}(P)\,\frac{L_T}{\ell_T}\,
   \frac{1}{\Delta}$;
2. $\kappa_s(P) = \sqrt{2\,\kappa_0(P)} \le 2 \cdot 2^{1 / 4}
   \left(\varsigma_{\partial P}(P)\,\frac{L_T}{\ell_T}\,\frac{1}{\Delta}\right)^{1 / 2}$;
3. $\Delta > 16 \sqrt{\frac{d - 1}{2 d}}\,\varsigma_{\partial P}(P)\,\frac{L_T}{\ell_T}
   \implies \kappa_0(P) < 1 / 4$, and
   $\Delta > 32 \sqrt{\frac{d - 1}{2 d}}\,\varsigma_{\partial P}(P)\,\frac{L_T}{\ell_T}
   \implies \kappa_s(P) < 1 / 2$. -/
theorem cor_combinatorial_nonvacuity {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (hS : IsSimplicialPolytope P) :
    let hd1 : 1 ≤ d := by omega
    let jFactor := Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ)))
    let combFactor :=
      boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) * (1 / (P.combDiam : ℝ))
    (roughScaleRatioWeak P hd1 ≤ 4 * jFactor * combFactor ∧
      4 * jFactor * combFactor ≤ 2 * Real.sqrt 2 * combFactor) ∧
    (roughScaleRatioStrong P hd1 = Real.sqrt (2 * roughScaleRatioWeak P hd1) ∧
      roughScaleRatioStrong P hd1 ≤
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * combFactor ^ ((1 : ℝ) / 2)) ∧
    (16 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) <
        (P.combDiam : ℝ) →
      roughScaleRatioWeak P hd1 < 1 / 4) ∧
    (32 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) <
        (P.combDiam : ℝ) →
      roughScaleRatioStrong P hd1 < 1 / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set jFactor := Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ)))
  set combFactor :=
    boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) * (1 / (P.combDiam : ℝ))
  have hl_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hL_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hlam_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  have hlam_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hlam_ge1
  have hdiam_pos : 0 < (P.combDiam : ℝ) := Nat.cast_pos.mpr (combDiam_pos_of_one_le P hd1)
  have hDV_pos : 0 < vertexBoundaryDiam P hd1 := vertexBoundaryDiam_pos P hd2
  have hR_nn : 0 ≤ boundaryVoronoiRadius P hd1 := boundaryVoronoiRadius_nonneg P hd1
  -- Step 1: `ℓ_T Δ / ς_∂P ≤ D_V` from `lem_comb_vs_vertexBoundaryDiam`
  have hDV_lb :
      minEdgeLength P * (P.combDiam : ℝ) / boundaryStretchFactor P ≤
        vertexBoundaryDiam P hd1 := by
    rw [div_le_iff₀ hlam_pos]
    linarith [lem_comb_vs_vertexBoundaryDiam P hd2]
  -- Step 2: Jung upper bound `R_∂P ≤ jFactor * L_T ≤ L_T / √2`
  obtain ⟨hR_jung, hjung_sqrt2⟩ := lem_jung_voronoi_radius_simplicial P hd2 hS
  -- Step 3: Weak scale ratio upper bounds
  have hκ0_step1 :
      roughScaleRatioWeak P hd1 ≤
        (4 * boundaryVoronoiRadius P hd1) * boundaryStretchFactor P /
          (minEdgeLength P * (P.combDiam : ℝ)) := by
    unfold roughScaleRatioWeak
    exact comb_nonvacuity_ratio_bound hDV_pos hl_pos hlam_pos hdiam_pos
      (mul_nonneg (by norm_num) hR_nn) hDV_lb
  have hκ0_ub1 : roughScaleRatioWeak P hd1 ≤ 4 * jFactor * combFactor := by
    calc roughScaleRatioWeak P hd1
        ≤ (4 * boundaryVoronoiRadius P hd1) * boundaryStretchFactor P /
            (minEdgeLength P * (P.combDiam : ℝ)) := hκ0_step1
      _ ≤ (4 * (jFactor * maxEdgeLength P)) * boundaryStretchFactor P /
            (minEdgeLength P * (P.combDiam : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hl_pos hdiam_pos).le
          exact mul_le_mul_of_nonneg_right (by linarith [hR_jung]) hlam_pos.le
      _ = 4 * jFactor * combFactor := by
          dsimp [combFactor]
          field_simp [hl_pos.ne', hdiam_pos.ne']
  have hcomb_pos : 0 < combFactor := by
    dsimp [combFactor]
    positivity
  have h4_div_sqrt2 : 4 / Real.sqrt 2 = 2 * Real.sqrt 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [div_eq_iff hs2]
    nlinarith
  have hκ0_ub2 : 4 * jFactor * combFactor ≤ 2 * Real.sqrt 2 * combFactor := by
    have hjL : 4 * (jFactor * maxEdgeLength P) ≤ 2 * Real.sqrt 2 * maxEdgeLength P := by
      calc 4 * (jFactor * maxEdgeLength P)
          ≤ 4 * (maxEdgeLength P / Real.sqrt 2) := by linarith [hjung_sqrt2]
        _ = (4 / Real.sqrt 2) * maxEdgeLength P := by ring
        _ = 2 * Real.sqrt 2 * maxEdgeLength P := by rw [h4_div_sqrt2]
    have hj_le : 4 * jFactor ≤ 2 * Real.sqrt 2 :=
      le_of_mul_le_mul_right (by linarith [hjL]) hL_pos
    exact mul_le_mul_of_nonneg_right hj_le hcomb_pos.le
  -- Step 4: Strong scale ratio identity and `2 * 2^(1/4)` bound
  have hκs_eq : roughScaleRatioStrong P hd1 = Real.sqrt (2 * roughScaleRatioWeak P hd1) :=
    (roughScaleRatioStrong_eq_sqrt_two_mul_weak P hd2).2
  have hconst_sqrt :
      Real.sqrt (4 * Real.sqrt 2) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hrhs_nn : 0 ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) hrhs_nn).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hκs_ub :
      roughScaleRatioStrong P hd1 ≤
        2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * combFactor ^ ((1 : ℝ) / 2) := by
    rw [hκs_eq]
    have hmul_le : 2 * roughScaleRatioWeak P hd1 ≤ (4 * Real.sqrt 2) * combFactor := by
      linarith [hκ0_ub1.trans hκ0_ub2]
    calc Real.sqrt (2 * roughScaleRatioWeak P hd1)
        ≤ Real.sqrt ((4 * Real.sqrt 2) * combFactor) := Real.sqrt_le_sqrt hmul_le
      _ = Real.sqrt (4 * Real.sqrt 2) * Real.sqrt combFactor :=
          Real.sqrt_mul (by positivity) combFactor
      _ = 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * combFactor ^ ((1 : ℝ) / 2) := by
          rw [hconst_sqrt, Real.sqrt_eq_rpow]
  -- Step 5: Sufficient combinatorial diameter thresholds for `κ₀ < 1/4` and `κ_s < 1/2`
  have hweak_suff :
      16 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) <
        (P.combDiam : ℝ) → roughScaleRatioWeak P hd1 < 1 / 4 := by
    intro hgt
    have hlt_comb : 4 * jFactor * combFactor < 1 / 4 := by
      dsimp [combFactor]
      have hdiv :
          4 * jFactor * (boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) *
            (1 / (P.combDiam : ℝ))) =
          (4 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P)) /
            (P.combDiam : ℝ) := by ring
      rw [hdiv, div_lt_iff₀ hdiam_pos]
      linarith
    exact hκ0_ub1.trans_lt hlt_comb
  have hstrong_suff :
      32 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) <
        (P.combDiam : ℝ) → roughScaleRatioStrong P hd1 < 1 / 2 := by
    intro hgt
    have hlt_comb : 4 * jFactor * combFactor < 1 / 8 := by
      dsimp [combFactor]
      have hdiv :
          4 * jFactor * (boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P) *
            (1 / (P.combDiam : ℝ))) =
          (4 * jFactor * boundaryStretchFactor P * (maxEdgeLength P / minEdgeLength P)) /
            (P.combDiam : ℝ) := by ring
      rw [hdiv, div_lt_iff₀ hdiam_pos]
      linarith
    have hκ0_lt : roughScaleRatioWeak P hd1 < 1 / 8 := hκ0_ub1.trans_lt hlt_comb
    rw [hκs_eq]
    calc Real.sqrt (2 * roughScaleRatioWeak P hd1)
        < Real.sqrt ((1 / 2 : ℝ) ^ 2) := by
          refine Real.sqrt_lt_sqrt ?_ (by linarith)
          unfold roughScaleRatioWeak
          positivity
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  exact ⟨⟨hκ0_ub1, hκ0_ub2⟩, ⟨hκs_eq, hκs_ub⟩, hweak_suff, hstrong_suff⟩

end RoughRicciPolytopes

end
