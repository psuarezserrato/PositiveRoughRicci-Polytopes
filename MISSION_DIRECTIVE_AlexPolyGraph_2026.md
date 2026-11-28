# MISSION DIRECTIVE: Unconditional Lean 4 Formalization of *Rough Ricci Curvature and Alexandrov Comparison of Polytopal Graphs* (`RoughRicciAlexPolyGraph-2026.tex`)

- **Target Repository**: `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes` (branch `feat/alexandrov-polytopal-2026` extending audited baseline `9174d02` additively; Lean library root `RoughRicciPolytopes` + `Checks`)
- **Source Manuscript (Read-Only)**: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/RoughRicciAlexPolyGraph-2026.tex` (Pablo Suárez-Serrato, *"Rough Ricci curvature and Alexandrov comparison of polytopal graphs"*, SHA-256 `b46e26543f624f875fa3438c25cf278829ec98ed1213512898f1a72f9f8d105e`)
- **Benchmark Reference Data (Read-Only)**: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/data/benchmarks.json`
- **Toolchain & Locked Dependency Pins**:
  - `lean-toolchain`: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
  - `TauCeti`: `https://github.com/TauCetiProject/TauCeti` @ `v4.36.0` (`rev = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"`)
  - `mathlib`: `https://github.com/leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (inherited from `TauCeti`)
- **Non-Negotiable Formalization Mandate**:
  - **`0 sorry`, `0 admit`, `0` custom `axiom`s, `0 unsafe`, `0 implemented_by`, `0 native_decide`, `0 opaque`, `0 maxHeartbeats`**.
  - **`0` uninstantiated geometric typeclasses or hidden hypothesis wrappers on Theorems A, B, C, or Proposition 2.1**:
    - **Pillar B (Intrinsic Polytope Boundary Alexandrov / Synthetic Curvature, Bishop–Gromov & Sharp $\pi^2 / D_{\partial P}^2$ Poincaré)**: $(\partial P, d_{\partial P}, \mu)$ satisfying $\mathsf{CD}(0, d-1)$, $\mathsf{RCD}(0, d-1)$, relative and absolute Bishop–Gromov volume bounds (including the tangent-cone spherical Crofton link inequality $\mathcal{H}^{d-2}(\Sigma_v(\partial P)) \le \mathcal{H}^{d-2}(S^{d-2})$), and sharp spectral gap $\lambda_1(\partial P, d_{\partial P}, \mu) \ge \pi^2 / D_{\partial P}^2$ MUST all be proved **100% unconditionally** in Lean 4 for every full-dimensional `P : ConvexPolytope d` (`3 ≤ d`).
    - **Pillar J (Jung's Theorem & Pulling Triangulations)**: Euclidean Jung enclosing-ball theorem in $\mathbf{R}^{d-1}$ ($r_{\mathrm{enc}}(S) \le \sqrt{\frac{d-1}{2d}}\,\operatorname{diam}(S)$) and vertex-preserving pulling triangulations of arbitrary convex $d$-polytopes MUST be proved **100% unconditionally**.
    - **Pillar S & Pillar K (Retained from `9174d02`)**: Unconditional round-sphere $\mathsf{CD}((N-1)/r^2, N)$ and $\mathsf{CD}((N-1)/r^2, \infty)$ (`SphereCD/`) and unconditional geometric Steinitz (`thm_Steinitz_geometric`) are inherited intact; `CanonicalMidsphere3 P` remains the **sole** explicit witness structure in the repository, used exclusively on §6 Theorem D (`thm_pos_roughBS_3polyhedra_sharp`), leaving Koebe–Andreev–Thurston circle packing as documented future work.
  - Every headline theorem in `RoughRicciPolytopes/MainAlexandrov2026.lean` (re-exported from `RoughRicciPolytopes.lean`) must pass `#print axioms` showing strictly a subset of `{propext, Classical.choice, Quot.sound}`, replay cleanly under `lake env leanchecker`, and link into a `100%` green `leanblueprint` DAG accompanied by a `<= 6`-page executive audit report (`<= 5` pages main text + `1` portrait blueprint-DAG page).

---

## §0. Pre-Formalization Reuse Audit (`PositiveRoughRicci-Polytopes` @ `9174d02` & `TauCeti v4.36.0`)

### 0.1 Verified Baseline Inherited In-Place (`PositiveRoughRicci-Polytopes` @ `9174d02`)

All `18` existing `.lean` files (`21,622` LOC, `1,946` audited declarations, `0 sorryAx`) remain intact for backward compatibility (including Appendix A's historical reference `prop_polytope_facet_positive_roughRicci`), providing immediate foundations:

| Existing Module (`RoughRicciPolytopes/`) | Verified Declarations Reused Directly |
|---|---|
| `Interfaces.lean` | `Euc`, `ConvexPolytope`, `ConvexPolytope.{vertices,Vertex,oneSkeleton,combDiam}`, `IsRoughIntermediate`, `IsRoughGeodesicSpace`, `IsStrongRoughIntermediate`, `perturbedWassersteinPlus/Minus`, `IsBoundedSupportAbsCont`, `isBoundedSupportAbsCont_iff_absCont_of_boundedSpace`, `roughTheta`, `RoughCurv`, `RoughCD`, `RoughCDs`, `voronoiCell`, `VoronoiDiscretization` (with `IsOpenPosMeasure` full support) |
| `RoughTransport/PerturbedWasserstein.lean` | BS09 Lemma 3.6 ($d_W^{+h} \le d_W \le d_W^{+h}+h$, $d_W \le d_W^{-h} \le d_W+h$), `distortionTau_mono_theta`, Bon14 Remark 3.3 bridge `roughCDs_of_roughCD_of_diam_le` |
| `RoughTransport/DiscretizationStability.lean` | BS09 Thm 4.1(iii) (`thm_BS_Stability`), Bon14 Thm 6.1 (`roughCD_of_voronoiDiscretization`, `roughCD_of_metricCoupling_partition`) |
| `RoughTransport/RoughBonnetMyers.lean` | Bon14 Cor 4.5 (`thm_Bonciocat_BM`) for all $N \ge 1, K > 0, h > 0$ |
| `Polytopes/{SkeletonAndFaces,RadialAndSchlegel}.lean` | Weyl–Minkowski facets (`P.facets`, `F.carrier_eq_convexHull_vertices`), `radialBoundaryHomeomorph`, `schlegelEmbedding` (`lem_G_hyperplane_embedding` for $d \ge 3$), `lem_comb_vs_met_diam`, `rem_transversal_strip_sturmEDist_ge` |
| `SphereCD/{SphericalMetricMeasure,CircleCD,McCannSphereCD}.lean` | `SphereMMS`, `sphere_curvatureDimension`, `sphere_curvatureDimensionInfinity` |
| `Midsphere3/{PlanarThreeConnected,PolarMidsphereAndBalancing}.lean` | `thm_Steinitz_geometric`, `CanonicalMidsphere3`, `canonicalSkeletonSphereSpace`, `maxVoronoiRadius` |
| `Main.lean` & `Checks/PolytopeChecks.lean` | `thm_pos_roughBS_3polyhedra`, `Cube3`, `cube3CanonicalMidsphere`, `rem_cube_sphericalDiam_lt_combDiam`, `Hypercube4`, `Square2` |

### 0.2 Direct Upstream Imports Available in `TauCeti v4.36.0` & `Mathlib4`

A full module audit of `.lake/packages/TauCeti/TauCeti` confirms the following high-leverage building blocks are **already compiled** in the `TauCeti` cache:

| Manuscript Concept (`RoughRicciAlexPolyGraph-2026.tex`) | Exact `TauCeti v4.36.0` / `Mathlib4` Module | Exact Reusable Declarations |
|---|---|---|
| Intrinsic boundary length metric $d_{\partial P}$ (BBI §2.3) & proper geodesic spaces | `TauCeti.Topology.MetricSpace.Intrinsic.Basic`, `TauCeti.Topology.MetricSpace.Length.{Proper,Lipschitz}`, `TauCeti.Topology.MetricSpace.GeodesicPath` | `TauCeti.intrinsicEDist`, `intrinsicEMetricSpace`, `edist_le_intrinsicEDist`, `isLengthSpace_iff_edist_eq_intrinsicEDist`, `geodesicPaths` |
| Non-branching spaces & Ohta–Sturm $\mathsf{MCP}(K, N)$ | `TauCeti.Topology.MetricSpace.Nonbranching`, `TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.{Nonbranching,MeasureContraction}` | `EssentiallyNonbranching`, `MetricMeasureSpace.MeasureContraction` |
| Cheeger energy $\operatorname{Ch}(f)$, local slope $|\nabla u|(x)$, and $\mathsf{RCD}$ Hilbertianity | `TauCeti.MeasureTheory.Function.{LocalLipschitzConstant,CheegerEnergy.Basic,CheegerEnergy.Sobolev}` | `TauCeti.localLipschitzConstant`, `TauCeti.cheegerEnergy`, `cheegerEnergy_le_lintegral`, `lowerSemicontinuous_cheegerEnergy` |
| Wasserstein compactness, mixtures & pushforwards | `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.{Compactness,Mixture.Basic,Pushforward}` | Prokhorov/Wasserstein compactness, convex measure mixtures $(1-t)\nu_0 + t\nu_1$ |
| Polyhedral complexes, boundary facets & tangent cones | `TauCeti.Analysis.Convex.Polyhedron.{Boundary,Face,TangentCone,Simplex}`, `TauCeti.Geometry.Convex.PolyhedralComplex.{Basic,OfPolyhedron,Skeleton}` | `IsConvexPolyhedron`, `intrinsicFrontier_eq_iUnion_active`, polyhedral tangent cones |
| Exact Dirichlet $(1,\dots,1)$ barycentric moments on $(d-1)$-simplices (§5 Lemma `lem:simplex-fem-mass-grad`) | `TauCeti.Probability.Distributions.Dirichlet.{Basic,Moments,ReferenceMeasure}`, `TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic`, `TauCeti.MeasureTheory.Integral.FullSimplex` | `dirichletMeasure`, `integral_eval_dirichletMeasure`, `variance_eval_dirichletMeasure`, `covariance_eval_dirichletMeasure_of_ne` |
| Smooth Riemannian geodesics, 2nd variation of length, Gauss/polar Jacobian & Laplacian | `TauCeti.Geometry.Manifold.Riemannian.Geodesic.{HopfRinow,Minimizing,Normal.Parallel,Gauss.Polar.JacobiEquation,Gauss.Polar.Jacobian}`, `TauCeti.Geometry.Manifold.Riemannian.{FirstVariation.Length,Laplacian,Poincare}` | Smooth minimizing geodesics, parallel frames, 2nd variation of arc length, polar volume Jacobian |
| Carathéodory convex hull, Hilbert nearest-point projection & Hermitian Rayleigh–Ritz | `Mathlib.Analysis.Convex.Caratheodory`, `Mathlib.Analysis.InnerProductSpace.Projection`, `TauCeti.Analysis.InnerProductSpace.{RayleighRitz,Variational.Rayleigh}` | `convexHull_eq_union` (Carathéodory), 1-Lipschitz `orthogonalProjection` / metric projection onto convex sets, Hermitian eigenvalue variational characterization |

### 0.3 Resolution of Coupling Semantics (`RoughCD` vs. `RoughCDOpt`)

In `RoughRicciAlexPolyGraph-2026.tex` `def:h-CD-KN`, rough curvature-dimension is written with $q \in \Pi_{\mathrm{opt}}(\nu_0, \nu_1)$, whereas Sturm (2006, Definition 1.3) and Bonciocat (2014, Definition 3.1 & Theorem 6.1) quantify over $q \in \Pi(\nu_0, \nu_1)$ because cell-wise projection $q^h(v_i, v_j) := q(A_i \times A_j)$ of an optimal coupling on $S^2$ ($K > 0$) lies in $\Pi(\nu_0^h, \nu_1^h)$ rather than $\Pi_{\mathrm{opt}}(\nu_0^h, \nu_1^h)$. To certify **both** formulations cleanly with zero loss of strength:
1. Retain `RoughCD` / `RoughCDs` (`∃ q, TauCeti.IsCoupling q ...`) in `Interfaces.lean` so `thm_Bonciocat_discretization`, `thm_Bonciocat_BM` (stronger with `IsCoupling` in the hypothesis!), and §6 Theorem D (`K = 1/r_{\mathrm{mid}}^2 > 0`) apply directly.
2. Define `RoughCDOpt` / `RoughCDsOpt` (`∃ q, TauCeti.IsOptimalCoupling ...`) in `RoughTransport/VacuityAndCouplings.lean` and prove:
   - `RoughCDOpt M h K N → RoughCD M h K N` and `RoughCDsOpt M h K N → RoughCDs M h K N`,
   - **`roughCDOpt_iff_roughCD_of_zero`**: at $K = 0$, `RoughCDOpt M h 0 N ↔ RoughCD M h 0 N` and `RoughCDsOpt M h 0 N ↔ RoughCDs M h 0 N` on every complete separable bounded space (because $\tau_{0, N'}^{(s)}(\theta) = s$ depends only on the marginals $\nu_0, \nu_1$, so any optimal coupling $q_{\mathrm{opt}} \in \Pi_{\mathrm{opt}}(\nu_0, \nu_1)$ witnesses the exact same right-hand side!),
   - Prove **Proposition `prop:vacuity-threshold`** ($h \ge D, K \ge 0$) and **Theorem A (`thm:boundary-rough-CD`)** ($K = 0$) for **both** `RoughCDOpt`/`RoughCDsOpt` and `RoughCD`/`RoughCDs`!

---

## §1. Complete Manuscript-to-Lean Traceability Matrix (`RoughRicciAlexPolyGraph-2026.tex`)

Every single definition, lemma, proposition, theorem, corollary, remark, and benchmark family in `RoughRicciAlexPolyGraph-2026.tex` maps to an explicit Lean 4 declaration and `leanblueprint` node:

| Manuscript Item (`RoughRicciAlexPolyGraph-2026.tex`) | Blueprint Label | Target Lean Module & Exported Declaration(s) | Milestone |
|---|---|---|---|
| **§2.1 Defs 1–5 & Classical Rough Stability**: `def:h-rough-geodesic-space`, `def:h-Wasserstein-distance`, `def:curv`, `def:h-curv`, `def:h-CD-KN`, `def:standard-discretization`, `thm:BS_Stability`, `thm:Bonciocat-discretization`, Remark 3.3, `thm:Bonciocat-BM` | `def:h-rough-geodesic-space` .. `thm:Bonciocat-BM` | `Interfaces.lean`, `RoughTransport/{PerturbedWasserstein,DiscretizationStability,RoughBonnetMyers,VacuityAndCouplings}.lean`: `RoughCDOpt`, `RoughCDsOpt`, `roughCDOpt_iff_roughCD_of_zero`, `sturmDist_standardDiscretization_le` ($\mathbb{D} \le R$) | `M0`, `M1` |
| **§2.2 Prop (`prop:vacuity-threshold`)**: $h \ge D \implies h\text{-}\mathsf{CD}(K,N)$, $h\text{-}\mathsf{CD}^s(K,N)$, $\operatorname{h-Curv} \ge K$ ($\forall K \ge 0, N \ge 1$); scale ratio $\kappa(h) = h/D$ | `prop:vacuity-threshold` | `RoughTransport/VacuityAndCouplings.lean`: `prop_vacuity_threshold`, `prop_vacuity_threshold_opt`, `roughScaleRatio`, `IsNonVacuousRoughScale` | `M1` |
| **§2.3 Polytope Geometry, Edge Scales $\ell_T, L_T$, `lem:G-hyperplane-embedding`, `lem:comb-vs-met-diam`** | `lem:G-hyperplane-embedding`, `lem:comb-vs-met-diam` | `Polytopes/IntrinsicBoundary.lean`: `minEdgeLength` ($\ell_T$), `maxEdgeLength` ($L_T$), `euclideanSkeletonPathMetric` ($d_G^{\mathrm{path}}$), `lem_comb_vs_euclideanPath_diam` ($\ell_T \Delta \le \operatorname{diam}(V, d_G^{\mathrm{path}})$), `edge_intrinsicDist_eq_norm` | `M2` |
| **§2.3 Theorem (`thm:boundary-alexandrov-cd`)**: $(\partial P, d_{\partial P}, \mu)$ is proper geodesic, essentially non-branching, $\mathsf{CD}(0, d-1)$, $\operatorname{Curv} \ge 0$, and $\mathsf{RCD}(0, d-1)$ | `thm:boundary-alexandrov-cd` | `BoundaryAlexandrov/{SmoothApproximation,SmoothHypersurfaceCD,BoundaryCDAndRCD}.lean`: `BoundaryPolytopeMMS`, `thm_boundary_geodesic_proper`, `thm_boundary_curvatureDimension_zero`, `thm_boundary_rcd_zero` | `M3` |
| **§3 Boundary Voronoi Space & Lemma (`lem:jung-voronoi-radius`)**: $(V, d_{\partial P}, m_V)$, $\operatorname{supp}[m_V] = V$, $R_{\partial P}(P) \le \max_F r_{\mathrm{enc}}(F)$, simplicial Jung bound $R_{\partial P}(P) \le \sqrt{\frac{d-1}{2d}}\,L_T \le L_T/\sqrt{2}$ ($L_T/\sqrt{3}$ for $d=3$), equilateral & $Q_3$ remarks | `lem:jung-voronoi-radius` | `BoundaryRoughCD/JungVoronoi.lean`: `thm_Jung_enclosing_radius`, `boundaryVoronoiDiscretization`, `boundaryVoronoiRadius`, `lem_jung_voronoi_radius`, `lem_jung_voronoi_radius_simplicial`, `equilateralTriangle_voronoiRadius_eq` | `M2`, `M4` |
| **§3 Theorem A (`thm:boundary-rough-CD`)**: Weak $h_0\text{-}\mathsf{CD}(0, d-1)$ ($h_0 = 4 R_{\partial P}$), strong $h\text{-}\mathsf{CD}^s(0, d-1)$ ($h = \sqrt{8 D_V R_{\partial P}}$), $\operatorname{h-Curv} \ge 0$ ($h \ge 4 R_{\partial P}$), $\mathbb{D} \le R_{\partial P}$, non-vacuity $\kappa(h_0), \kappa(h) < 1$ | `thm:boundary-rough-CD` | `BoundaryRoughCD/TheoremA.lean`: `thm_boundary_rough_CD`, `thm_boundary_rough_CD_opt` | `M4` |
| **§3 Corollary (`cor:combinatorial-nonvacuity`)**: Simplicial $h_0/D_V \le 4\sqrt{\frac{d-1}{2d}}\,\lambda_{\partial P}\frac{L_T/\ell_T}{\Delta}$, $h/D_V = \sqrt{2h_0/D_V}$, combinatorial non-vacuity criterion, and $\Delta \to \infty$ vanishing | `cor:combinatorial-nonvacuity` | `BoundaryRoughCD/TheoremA.lean`: `cor_combinatorial_nonvacuity`, `tendsto_roughScaleRatio_zero_of_combDiam_atTop` | `M4` |
| **§3 Proposition (`prop:asymptotic-vanishing`)**: $\varepsilon_n$-net spherical hulls $P_n = \operatorname{conv}(X_n)$ & geodesic icosahedra $I_k$: $R_{\partial P_n} = O(\varepsilon_n)$, $D_{\partial P_n} \to \pi$, $\kappa(h_0), \kappa(h) \to 0$, $\mathbb{D} \to 0$ | `prop:asymptotic-vanishing` | `BoundaryRoughCD/AsymptoticNets.lean`: `prop_asymptotic_vanishing_epsNet`, `geodesicIcosahedron` ($I_k$), `prop_geodesicIcosahedron_vanishing` | `M4`, `M7` |
| **§3 Remarks (`rem:transversal-strip`, `rem:cube-dS-vs-dpath`, `rem:path-metric-sphere-curvature-fails`, `rem:comparison-retired-constructions`)** | `rem:transversal-strip` .. `rem:comparison-retired-constructions` | `BoundaryRoughCD/Section3Remarks.lean`: `rem_transversal_strip_tau` ($\tau_{\mathrm{strip}} > 0$), `rem_cube_stretch_eq_sqrt_two` ($\lambda_{\partial P}(Q_3) = \sqrt{2}$), `rem_icosahedron_I4_sphericalPath_refutes_BM` ($D_{\mathrm{path}}(I_4) > \pi + 2L_T^{\mathrm{sph}}(I_4)$), `rem_retired_schlegel_box_vacuous` ($C_G \ge \Delta$), `rem_retired_sphere_path_dominated` ($\rho_0\pi + \delta \ge \rho_0\pi + 2\eta_P \ge \Delta$) | `M4`, `M7` |
| **§4 Theorem B (`thm:bishop-gromov-polytopal`) & Remark (`rem:bonciocat-bm-comparison`)**: All 4 doubling / combinatorial vertex-ball bounds + spherical Crofton link $\theta_v \le 1$ | `thm:bishop-gromov-polytopal`, `rem:bonciocat-bm-comparison` | `BoundaryAlexandrov/BoundaryBishopGromov.lean`, `Doubling/TheoremB.lean`: `thm_tangentCone_crofton_link`, `thm_boundary_bishopGromov`, `thm_bishop_gromov_polytopal` (Parts 1–4), `rem_bonciocat_bm_comparison` | `M3`, `M4` |
| **§5 Lemmas (`lem:simplex-fem-mass-grad`, `lem:lip-extension-slope`) & Pulling Triangulations** | `lem:simplex-fem-mass-grad`, `lem:lip-extension-slope` | `Spectral/SimplexFEM.lean`, `Spectral/PullingTriangulation.lean`: `lem_simplex_fem_mass_grad`, `lem_lip_extension_slope`, `PullingTriangulation`, `exists_pullingTriangulation` | `M5` |
| **§5 Theorem C (`thm:poincare-spectral-gap`) & `rem:orbit-averaging-pulling`** | `thm:poincare-spectral-gap`, `rem:orbit-averaging-pulling` | `BoundaryAlexandrov/BoundaryPoincare.lean`, `Spectral/TheoremC.lean`: `thm_boundary_poincare_pi_sq`, `thm_poincare_spectral_gap_simplicial`, `thm_poincare_spectral_gap_general`, `rem_orbit_averaging_pulling` | `M3`, `M5` |
| **§5 Corollaries (`cor:cheeger-conductance`, `cor:mixing-time`, `cor:quasi-uniform-scaling`)** | `cor:cheeger-conductance`, `cor:mixing-time`, `cor:quasi-uniform-scaling` | `Spectral/CheegerAndMixing.lean`: `uniformizedWalk` ($P_{\mathrm{std}}$), `lazyWalk` ($P_{\mathrm{lazy}}$), `cor_cheeger_conductance`, `cor_mixing_time`, `cor_quasi_uniform_scaling` | `M5` |
| **§6 Theorem D (`thm:pos-roughBS-3polyhedra`) & `rem:midsphere-vs-boundary`**: Sharp $\varepsilon = 0$ midsphere rough $\mathsf{CD}$, $|V| \ge 7$ / $|V| \ge 27$ non-vacuity thresholds, Platonic vacuity, triangulated $r_{\max}$ bound | `thm:pos-roughBS-3polyhedra`, `rem:midsphere-vs-boundary` | `Midsphere3/NonVacuityThresholds.lean`: `thm_pos_roughBS_3polyhedra_sharp`, `thm_midsphere3_weak_nonvacuous_card_ge_seven`, `thm_midsphere3_strong_nonvacuous_card_ge_twentyseven`, `rem_cube3_midsphere_strong_vacuous` | `M6` |
| **§7 Families, Benchmarks & §7.3 Realization-Independent Invariants (`prop:realization-similarity`)**: $\Delta_d, \beta_d, Q_d$ ($\lambda_1(Q_d) = \frac{2(d-1)(d^2-1)}{3}$), $I_k, C_d(n), KM_d(\varepsilon)$, similarity invariance of $\rho_{\mathrm{rough}}, \lambda_\partial^*, \Lambda_1^*$ | `prop:realization-similarity`, `sec:families-benchmarks` | `Families/{SimplexCrossHypercube,CyclicKleeMinty,RealizationInvariants}.lean`: `regularSimplex`, `crossPolytope`, `unitHypercube_orbit_spectralGap`, `cyclicPolytope_twoNeighborly`, `kleeMintyCube`, `prop_realization_similarity`, `combSpectralInvariant_ge` | `M6`, `M7` |

---

## §2. Technical Blueprints & Unconditional Proof Architectures (`M0`–`M8`)

### `M1`: Scale Vacuity Threshold, Optimal-Coupling Equivalence & Sharp $\mathbb{D}$-Discretization (`RoughTransport/VacuityAndCouplings.lean`)

1. **Sharp Standard-Discretization $\mathbb{D}$-Bound (`sturmDist_standardDiscretization_le`)**:
   - Upgrade the $2R$ bound to the manuscript's sharp $\mathbb{D}((M_h, d, m_h), (M, d, m)) \le R$ when $m(M) = 1$ by coupling $q := (\pi, \mathrm{id}_M)_\# m$ with the ambient metric $\hat{d} = d$ on $M_h \sqcup M$, since $\hat{d}(\pi(x), x) = d(x_i, x) \le R$ for every $x \in A_i$.
2. **Scale Vacuity Threshold (`prop_vacuity_threshold`, `prop:vacuity-threshold`)**:
   - Given `(M : TauCeti.MetricMeasureSpace X)` with $D := \operatorname{diam}(\operatorname{supp}[M.\mathrm{reference}]) < \infty$ and $h \ge D$:
     - For $\nu_0, \nu_1 \in \mathcal{P}_\infty(M)$ and $t \in [0, 1]$, set $\eta_t := (1 - t)\nu_0 + t\nu_1$ and pick $q \in \Pi_{\mathrm{opt}}(\nu_0, \nu_1)$.
     - Construct $q_0 := (1 - t)(\mathrm{id} \times \mathrm{id})_\# \nu_0 + t q \in \Pi(\nu_0, \eta_t)$ and $q_1 := (1 - t) q + t(\mathrm{id} \times \mathrm{id})_\# \nu_1 \in \Pi(\eta_t, \nu_1)$ to prove $d_W(\nu_0, \eta_t)^2 \le t\,d_W(\nu_0, \nu_1)^2 \le D^2$ and $d_W(\eta_t, \nu_1)^2 \le (1 - t)\,d_W(\nu_0, \nu_1)^2 \le D^2$, yielding both `IsRoughIntermediate h` and `IsStrongRoughIntermediate h` ($(1-t)d_W(\nu_0,\eta_t)^2 + t d_W(\eta_t,\nu_1)^2 \le \frac{1}{2}D^2 \le h^2$).
     - Since $d(x_0, x_1) \le D \le h$ $q$-a.e., $\theta_h \equiv 0$, $\tau_{K, N'}^{(s)}(0) = s$, and $d_W^{+h}(\nu_0, \nu_1) = 0$. Conclude `RoughCDOpt M h K N`, `RoughCDsOpt M h K N`, `RoughCD M h K N`, `RoughCDs M h K N`, and `RoughCurv M h K` for every $K \ge 0$ and $N \ge 1$ (covering both $N' > 1$ via convexity of $-r^{1-1/N'}$ and $N' = 1$ via support union $\{\rho_t > 0\} = \{\rho_0 > 0\} \cup \{\rho_1 > 0\}$).

---

### `M2`: Intrinsic Polytope Boundary Metric & Unconditional Jung's Theorem (`Polytopes/IntrinsicBoundary.lean`, `BoundaryRoughCD/JungVoronoi.lean`)

1. **Intrinsic Boundary Space `BoundaryPolytopeMMS P` (`d ≥ 3`)**:
   - Define `BoundaryCarrier P := ↥(frontier P.carrier)` equipped with `d_∂P(x, y) := (TauCeti.intrinsicEDist x y).toReal`.
   - **Explicit Radial Bi-Lipschitz Equivalence**: Fix $c \in \operatorname{interior}(P)$ with $\overline{B}(c, r_{\mathrm{in}}) \subseteq P \subseteq \overline{B}(c, R_{\max})$. On each facet $F = \{x \in P : \langle n_F, x - c\rangle = h_F\}$ ($h_F \ge r_{\mathrm{in}}$), the inverse radial map $\Psi_F(u) = c + \frac{h_F}{\langle n_F, u\rangle} u$ from $\Pi_c(F) \subset S^{d-1}(c, 1)$ has derivative norm $\|D\Psi_F(u)\| \le R_{\max}\sqrt{1 + R_{\max}^2 / r_{\mathrm{in}}^2}$. Pushing great-circle arcs on $S^{d-1}(c, 1)$ across the finitely many spherical facets proves $\|x - y\|_2 \le d_{\partial P}(x, y) \le C_P \|x - y\|_2$.
   - Deduce: `d_∂P` induces the subspace topology on `frontier P.carrier` (hence compact, complete, second-countable), and by Arzelà–Ascoli (`TauCeti.Topology.MetricSpace.Length.Proper`), `(BoundaryCarrier P, d_∂P)` is a **proper geodesic metric space**.
   - Prove straight segments $[x, y] \subset F \subset \partial P$ have $d_{\partial P}(x, y) = \|x - y\|_2$; in particular, every $1$-skeleton edge $e = \{u, v\}$ satisfies $d_{\partial P}(u, v) = \|u - v\|_2$, locking $\ell_T := \min_{e \in E}\|e\|_2$, $L_T := \max_{e \in E}\|e\|_2$, $d_G^{\mathrm{path}}$, and $\lambda_{\partial P}(P) \ge 1$.
   - Define $\mu := (\mathcal{H}^{d-1}(\partial P))^{-1}\,\mathcal{H}^{d-1}\llcorner \partial P$, proving $0 < \mathcal{H}^{d-1}(\partial P) = \sum_{F \in \mathcal{F}(P)} \mathcal{H}^{d-1}(F) < \infty$ (codimension-$2$ ridges have $\mathcal{H}^{d-1} = 0$) and `IsOpenPosMeasure μ`.
2. **Unconditional Jung's Theorem (`thm_Jung_enclosing_radius` & `lem_jung_voronoi_radius`)**:
   - **30-Line Carathéodory Proof of Jung's Theorem**: Let $S$ be a nonempty compact set of diameter $D$ in an $m$-dimensional real inner-product space $E$ ($m = d - 1$). The strictly convex continuous function $z \mapsto \max_{v \in S}\|v - z\|_2^2$ attains its unique minimum $r^2 = r_{\mathrm{enc}}(S)^2$ at $z^* \in \operatorname{conv}(S)$. By optimality (Hahn–Banach separation on $A := \{v \in S : \|v - z^*\|_2 = r\}$), $z^* \in \operatorname{conv}(A)$. By `Mathlib.Analysis.Convex.Caratheodory` (`finrank ℝ E = m`), $z^* = \sum_{j=0}^k \lambda_j v_j$ with $k \le m$, $\lambda_j \ge 0$, $\sum \lambda_j = 1$, and $\|v_j - z^*\|_2 = r$. Expanding $\sum_{i,j=0}^k \lambda_i \lambda_j \|v_i - v_j\|_2^2 = 2 r^2$ and bounding the left-hand side by $D^2(1 - \sum_{j=0}^k \lambda_j^2) \le D^2(1 - \frac{1}{k+1}) \le \frac{m}{m+1} D^2$ yields $r_{\mathrm{enc}}(S) \le \sqrt{\frac{m}{2(m+1)}}\,D$.
   - Combine with the 2-line facet convex-combination identity $\sum_{v \in V(F)} \alpha_v \|x - v\|_2^2 = \sum_{v \in V(F)} \alpha_v \|v - z\|_2^2 - \|x - z\|_2^2 \le r^2$ to prove `lem_jung_voronoi_radius` ($R_{\partial P}(P) \le \max_{F \in \mathcal{F}(P)} r_{\mathrm{enc}}(F)$ and, for simplicial $P$, $R_{\partial P}(P) \le \sqrt{\frac{d-1}{2d}}\,L_T \le \frac{L_T}{\sqrt{2}}$).

---

### `M3`: Unconditional Pillar B — Continuum Alexandrov / Smooth Convex Hypersurface Bridge on $\partial P$ (`BoundaryAlexandrov/`)

Rather than formalizing general singular Alexandrov gluing + Petrunin (2011) semiconcave gradient flows + Cavalletti–Mondino (2017) $L^1$-needle localization (>25,000 LOC), prove all three continuum properties on $(\partial P, d_{\partial P}, \mu)$ **100% unconditionally** via the classical BBI Theorem 10.2.6 **Smooth Log-Sum-Exp Strictly Convex Hypersurface Approximation** ($M_\beta \to \partial P$):

1. **`SmoothApproximation.lean` (Log-Sum-Exp Smooth Convex Bodies $K_\beta \to P$)**:
   - Translate so $0 \in B(0, r_{\mathrm{in}}) \subset P = \bigcap_{j=1}^n \{x \in \mathbf{R}^d : \langle u_j, x\rangle \le b_j\} \subset B(0, R_{\max})$ ($\|u_j\|_2 = 1$, $b_j \ge r_{\mathrm{in}} > 0$).
   - For $\beta > 0$, set $\Phi_\beta(x) := \frac{1}{\beta}\log\bigl(\sum_{j=1}^n e^{\beta(\langle u_j, x\rangle - b_j)}\bigr) + \frac{1}{2\beta^2}(\|x\|_2^2 - R_{\max}^2)$ and $K_\beta := \{x \in \mathbf{R}^d : \Phi_\beta(x) \le -\frac{\log n}{\beta}\}$.
   - Prove:
     1. $(1 - \varepsilon_\beta) P \subseteq K_\beta \subseteq P$ with $\varepsilon_\beta = O(\beta^{-1}\log n) \to 0$.
     2. $\Phi_\beta \in C^\infty(\mathbf{R}^d, \mathbf{R})$ with $\operatorname{Hess}\Phi_\beta(x) \succeq \beta^{-2} I_d \succ 0$ and $\langle \nabla\Phi_\beta(x), x\rangle > 0$ on $M_\beta := \partial K_\beta$, so radial projection $\Psi_\beta : S^{d-1} \xrightarrow{\sim} M_\beta$, $u \mapsto \rho_\beta(u) u$, is a global $C^\infty$ diffeomorphism equipping $S^{d-1}$ with a smooth Riemannian pullback metric $g_\beta$.
     3. **Gauss Equation Positivity**: Because $\operatorname{Hess}\Phi_\beta \succ 0$, the shape operator $S_x$ of $M_\beta \subset \mathbf{R}^d$ is symmetric positive definite everywhere, so $\langle R_{M_\beta}(X, Y)Y, X\rangle = \langle S_x X, X\rangle\langle S_x Y, Y\rangle - \langle S_x X, Y\rangle^2 > 0$, yielding $\operatorname{Sec}(M_\beta) > 0$ and $\operatorname{Ric}_{M_\beta} > 0$ everywhere!
     4. **5-Line Hilbert Projection Metric Convergence**: Using `Mathlib`'s 1-Lipschitz nearest-point projections $\pi_{K_\beta} : \partial P \to M_\beta$ ($d_{M_\beta}(\pi_{K_\beta}(x), \pi_{K_\beta}(y)) \le d_{\partial P}(x, y)$) and $\pi_P : (1 - \varepsilon_\beta)^{-1} M_\beta \to \partial P$ ($d_{\partial P}(\pi_P(x'), \pi_P(y')) \le (1 - \varepsilon_\beta)^{-1} d_{M_\beta}(x, y)$) plus the radial Lipschitz bound $d_{\partial P} \le C_P \|\cdot\|_2$, prove uniform intrinsic metric convergence:
        $$\sup_{u, v \in S^{d-1}} \bigl|d_{M_\beta}(\Psi_\beta(u), \Psi_\beta(v)) - d_{\partial P}(\Psi_P(u), \Psi_P(v))\bigr| \xrightarrow{\beta \to \infty} 0.$$
     5. **$L^1$ Surface-Area Jacobian Convergence**: In radial coordinates over $S^{d-1}$, $\rho_\beta \to \rho_P$ uniformly, $\nabla_{S^{d-1}}\rho_\beta \to \nabla_{S^{d-1}}\rho_P$ uniformly on compact subsets of each open spherical facet $\Pi_0(\operatorname{relint}(F))$ (whose union has full $\mathcal{H}^{d-1}$-measure on $S^{d-1}$), and $\|\nabla_{S^{d-1}}\rho_\beta\|$ is uniformly bounded, so $J_\beta \to J_P$ in $L^1(S^{d-1})$ by Dominated Convergence!

2. **`SmoothHypersurfaceCD.lean` & `BoundaryCDAndRCD.lean` (`thm:boundary-alexandrov-cd`)**:
   - Generalize `SphereCD/McCannSphereCD.lean` from constant-curvature spheres to smooth closed Riemannian hypersurfaces $(M_\beta, g_\beta)$ with $\operatorname{Ric}_{M_\beta} \ge 0$ (`TauCeti`'s Kantorovich duality `Duality/Compact.lean` + McCann cut-locus exclusion + `TauCeti.ae_existsUnique_isPositive_isLittleO` + Jacobi determinant concavity $(\det dT_t)^{1/(d-1)} \ge (1-t) + t(\det dT_1)^{1/(d-1)}$ from `Gauss/Polar/JacobiEquation.lean`), proving `CurvatureDimension M_β 0 (d - 1)`.
   - Pass $\beta \to \infty$ to `BoundaryPolytopeMMS P`: since $K = 0$ has constant distortion $\tau_{0, N'}^{(s)}(\theta) = s$, Prokhorov/Wasserstein compactness (`Wasserstein/Compactness.lean`) + weak lower semicontinuity of Rényi entropy $S_{N'}$ (and $L^\infty$ density preservation + monotone truncation) yields **`thm_boundary_curvatureDimension_zero`** (`CurvatureDimension (BoundaryPolytopeMMS P) 0 (d - 1)`) and **`thm_boundary_curvatureDimensionInfinity_zero`** (`CurvatureDimensionInfinity (BoundaryPolytopeMMS P) 0`).
   - Prove **`thm_boundary_rcd_zero`**: identify `TauCeti.cheegerEnergy μ f` on $\partial P$ with the facet-sum Euclidean Sobolev Dirichlet quadratic form $\frac{1}{2\,\mathcal{H}^{d-1}(\partial P)} \sum_{F \in \mathcal{F}(P)} \int_{\operatorname{relint}(F)} \|\nabla(f|_F)\|_2^2\,d\mathcal{H}^{d-1}$, proving the parallelogram law (`InfinitesimallyHilbertian (BoundaryPolytopeMMS P)`), hence $\mathsf{RCD}(0, d - 1)$! Also prove `EssentiallyNonbranching (BoundaryPolytopeMMS P)` (or geodesic non-branching inside facets + smooth limit).

3. **`BoundaryBishopGromov.lean` (Bishop–Gromov & Spherical Crofton Link Density)**:
   - On smooth $(M_\beta, g_\beta)$ with $\operatorname{Ric}_{M_\beta} > 0$, `TauCeti`'s polar geodesic volume comparison (`Gauss/Polar/Jacobian.lean`) gives $\frac{\operatorname{vol}_{M_\beta}(B(x, R))}{\operatorname{vol}_{M_\beta}(B(x, r))} \le (R/r)^{d-1}$ ($0 < r \le R$) and $\operatorname{vol}_{M_\beta}(B(x, \rho)) \le \omega_{d-1}\rho^{d-1}$ ($\forall \rho > 0$).
   - Passing $\beta \to \infty$ (sandwiching balls at radii $r - \delta_\beta$ and $R + \delta_\beta$, then $\varepsilon \downarrow 0$ via outer regularity on closed balls) proves **`thm_boundary_bishopGromov`**:
     $$\frac{\mu(B_{\partial P}(x, R))}{\mu(B_{\partial P}(x, r))} \le \left(\frac{R}{r}\right)^{d-1} \quad \text{and} \quad \mathcal{H}^{d-1}(B_{\partial P}(x, \rho)) \le \omega_{d-1}\,\rho^{d-1}.$$
   - In addition, formalize the manuscript's geometric tangent-cone link bound **`thm_tangentCone_crofton_link`**: for every $v \in V(P)$, the spherical link $\Sigma_v(\partial P) = \partial C_v \cap S^{d-1}$ (a finite union of $(d-2)$-dimensional spherical facets bounding a spherically convex cap inside a hemisphere) satisfies $\mathcal{H}^{d-2}(\Sigma_v(\partial P)) \le \mathcal{H}^{d-2}(S^{d-2}) = (d-1)\omega_{d-1}$ via $O(d)$-invariant integration over great circles on $S^{d-1}$ (almost every great circle meets $\partial(C_v \cap S^{d-1})$ in $\le 2$ points vs. $2$ points on an equator $S^{d-2}$).

4. **`BoundaryPoincare.lean` (Cut-Locus-Free Andrews–Clutterbuck Proof of $\lambda_1 \ge \pi^2 / D_{\partial P}^2$)**:
   - **Smooth Step on $(M_\beta, g_\beta)$ ($\operatorname{Ric}_{M_\beta} > 0, D_\beta := \operatorname{diam}(M_\beta)$)**:
     Prove $\int_{M_\beta} \|\nabla_{M_\beta} u\|_2^2\,d\mu_\beta \ge \frac{\pi^2}{D_\beta^2}\,\operatorname{Var}_{\mu_\beta}(u)$ for all $u \in C^\infty(M_\beta)$ via the **cut-locus-free Andrews–Clutterbuck two-point maximum principle**:
     - Let $u \in C^\infty(M_\beta)$ be a non-constant eigenfunction $\Delta_{M_\beta} u = -\lambda_1 u$ (existing by compact elliptic Rayleigh–Ritz on $(S^{d-1}, g_\beta)$) with Lipschitz constant $L = \max_{M_\beta}\|\nabla u\| > 0$.
     - Fix $\delta, \varepsilon > 0$, set $\mu_\delta := \frac{\pi^2}{(D_\beta + \delta)^2}$, $\Phi(r) := \sin\bigl(\frac{\pi r}{2(D_\beta + \delta)}\bigr)$, and $C := L(D_\beta + \delta) + \varepsilon$. By Jordan's inequality ($\sin\theta \ge \frac{2}{\pi}\theta$ on $[0, \pi/2]$), $W(x, y, t) := e^{-\lambda_1 t}(u(x) - u(y)) - C e^{-\mu_\delta t}\Phi(d_{M_\beta}(x, y))$ satisfies $W(\cdot, \cdot, 0) \le 0$ and $W(x, x, t) = 0$.
     - At a hypothetical first interior maximum $(x_0, y_0, t_0)$ ($x_0 \neq y_0$, $r_0 = d_{M_\beta}(x_0, y_0) \in (0, D_\beta]$) of $e^{-\eta t} W$, pick any minimizing unit-speed geodesic $\gamma : [0, r_0] \to M_\beta$ and parallel orthonormal frame $\{e_1 = \gamma', e_2, \dots, e_{d-1}\}$:
       - Along the **reflection curve** $\tau \mapsto (\exp_{x_0}(\tau e_1(0)), \exp_{y_0}(-\tau e_1(r_0)))$, triangle inequality gives $d_{M_\beta}(\alpha_1(\tau), \beta_1(\tau)) \le r_0 - 2\tau$ for all $|\tau| \le r_0/2$ with equality at $\tau = 0$; since $\Phi'(r_0) > 0$, 1D second-derivative test at $\tau = 0$ gives $\operatorname{Hess} u(x_0)(e_1, e_1) - \operatorname{Hess} u(y_0)(e_1, e_1) \le 4 C e^{(\lambda_1 - \mu_\delta)t_0}\Phi''(r_0) = -\mu_\delta C e^{(\lambda_1 - \mu_\delta)t_0}\Phi(r_0)$ (**zero cut-locus smoothness needed!**).
       - Along the **parallel synchronous curves** $\tau \mapsto (\exp_{x_0}(\tau e_i(0)), \exp_{y_0}(\tau e_i(r_0)))$ ($2 \le i \le d-1$), second variation of arc length (`FirstVariation/Length.lean`) gives smooth upper barriers $L_i(\tau) \ge d_{M_\beta}(\alpha_i(\tau), \beta_i(\tau))$ with $L_i(0) = r_0, L_i'(0) = 0$, and $\sum_{i=2}^{d-1} L_i''(0) = -\int_0^{r_0} \operatorname{Ric}_{M_\beta}(\gamma', \gamma')\,ds \le 0$.
       - Summing $i = 1, \dots, d-1$ yields $-\lambda_1(u(x_0) - u(y_0)) = \Delta u(x_0) - \Delta u(y_0) \le -\mu_\delta C e^{(\lambda_1 - \mu_\delta)t_0}\Phi(r_0)$, contradicting $\partial_t(e^{-\eta t} W) \ge 0$!
     - Letting $t \to \infty$ at $u(x^*) > u(y^*)$ gives $\lambda_1 \ge \mu_\delta$, and $\delta \downarrow 0$ yields $\lambda_1(M_\beta) \ge \pi^2 / D_\beta^2$.
   - **Polyhedral Limit ($\beta \to \infty$)**: Pull any piecewise-affine (or general Lipschitz) function $f$ on $\partial P$ back to $M_\beta$ via radial projection (mollifying on $M_\beta$ at scale $\eta \downarrow 0$); because $M_\beta \to F$ in $C^2$ on compact subsets of each open facet $\operatorname{relint}(F)$ while the $\delta_\beta$-collar of the $(d-2)$-skeleton has surface area $O(\delta_\beta) \to 0$, Dominated Convergence passes the Rayleigh quotient directly to **`thm_boundary_poincare_pi_sq`** on $(\partial P, d_{\partial P}, \mu)$!

---

### `M4`: Section 3 & Section 4 Discrete Theorems (`BoundaryRoughCD/`, `Doubling/`)

1. **`BoundaryRoughCD/TheoremA.lean`**:
   - Prove **`thm_boundary_rough_CD`** and **`thm_boundary_rough_CD_opt`** (all 4 parts of Theorem A + non-vacuity characterizations), handling both $h_0 \le D_V$ (quadratic expansion) and $h_0 > D_V$ (`prop_vacuity_threshold`) cleanly.
   - Prove **`cor_combinatorial_nonvacuity`** (`cor:combinatorial-nonvacuity`) for all simplicial `P : ConvexPolytope d` (`3 ≤ d`).
2. **`BoundaryRoughCD/AsymptoticNets.lean` & `Section3Remarks.lean`**:
   - Prove **`prop_asymptotic_vanishing_epsNet`** for arbitrary $\varepsilon_n$-nets $X_n \subset S^{d-1}$ with $\varepsilon_n \to 0$, plus the inductive `geodesicIcosahedron k` ($I_k$) sequence.
   - Prove all 4 remarks of §3: `rem_transversal_strip_tau`, `rem_cube_stretch_eq_sqrt_two` ($\lambda_{\partial P}([0,1]^3) = \sqrt{2}$), `rem_icosahedron_I4_sphericalPath_refutes_BM` (certified real-interval / spherical-trigonometry proof that $D_{\mathrm{path}}(I_4) > \pi + 2 L_T^{\mathrm{sph}}(I_4)$ without `native_decide`, hence `¬ RoughCDs ... (2 * L_T) 1 2` by `thm_Bonciocat_BM`!), `rem_retired_schlegel_box_vacuous`, and `rem_retired_sphere_path_dominated`.
3. **`Doubling/TheoremB.lean`**:
   - Prove all 4 parts of **`thm_bishop_gromov_polytopal`** using closed balls (`Metric.closedBall`) and `thm_boundary_bishopGromov`, including the $5^{d-1}$ doubling constant at $r \ge 2 R_{\partial P}$, plus `rem_bonciocat_bm_comparison`.

---

### `M5`: Section 5 Simplicial FEM, Pulling Triangulations, Spectral Gap & Mixing (`Spectral/`)

1. **`SimplexFEM.lean`**:
   - Prove **`lem_simplex_fem_mass_grad`** directly from `TauCeti.Probability.dirichletMeasure` (`a = fun _ : Fin d ↦ (1 : ℝ)`), affine simplex pushforward (`MeasureTheory.Integral.FullSimplex`), and $\nabla \lambda_i = -n_i / h_i(\sigma)$ (`0 < h_i(\sigma)` proved for every non-degenerate $(d-1)$-simplex!).
   - Prove **`lem_lip_extension_slope`** for any finite triangulation $\mathcal{T}$ of $\partial P$ with vertex set $V(P)$, identifying `TauCeti.localLipschitzConstant \tilde{f} x = ‖∇(\tilde{f}|_σ)‖₂` on $\operatorname{relint}(\sigma)$ (open in $\partial P$ and locally isometric to $\mathbf{R}^{d-1}$).
2. **`PullingTriangulation.lean`**:
   - Prove **`exists_pullingTriangulation`** by strong induction on face dimension $k$: pick $v_0 \in V(F)$, inductively triangulate every $(k-1)$-facet $G$ of $F$ with $v_0 \notin G$, and cone from $v_0$ (`convexHull ℝ (insert v₀ τ)`), proving vertex preservation $V(\mathcal{T}) = V(P)$, disjoint relative interiors, covering $\bigcup_{\sigma \in \mathcal{T}} \sigma = \partial P$, and that every $1$-skeleton edge $e \in E(P)$ appears as a $1$-face of $\mathcal{T}$!
3. **`TheoremC.lean` & `CheegerAndMixing.lean`**:
   - Prove **`thm_poincare_spectral_gap_simplicial`** and **`thm_poincare_spectral_gap_general`** (routing non-edge simplex pairs along shortest paths in $G(F(\sigma))$ of length $\le \Delta_{\mathrm{facet}}(P)$ via Cauchy–Schwarz, with proved strict positivity `0 < m_bar v` and `0 < c_uv` on $E(G)$), plus **`rem_orbit_averaging_pulling`**.
   - Define `uniformizedWalk` ($P_{\mathrm{std}}$) and `lazyWalk` ($P_{\mathrm{lazy}} = \frac{1}{2}I + \frac{1}{2}P_{\mathrm{std}}$), prove exact detailed balance for $m_{\mathrm{bar}}$, prove **`cor_cheeger_conductance`** via indicator test $f = \mathbf{1}_S - m_{\mathrm{bar}}(S)$, prove **`cor_mixing_time`** via symmetric conjugation $D^{1/2} P_{\mathrm{lazy}} D^{-1/2}$ (`Matrix.IsHermitian.spectral_theorem` in Mathlib + Cauchy–Schwarz TV-to-$L^2$ bound), and prove **`cor_quasi_uniform_scaling`**.

---

### `M6` & `M7`: Section 6 Sharp Midsphere Thresholds, Section 7 Families / Invariants & Top-Level Assembly (`Midsphere3/NonVacuityThresholds.lean`, `Families/`, `MainAlexandrov2026.lean`, `Checks/AlexandrovChecks.lean`)

1. **`Midsphere3/NonVacuityThresholds.lean`**:
   - Prove **`thm_pos_roughBS_3polyhedra_sharp`** at exact $\varepsilon = 0$ ($h_0 = 4 r_{\max}$, $h = \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}$), **`thm_midsphere3_weak_nonvacuous_card_ge_seven`** ($r_{\max} < \frac{\pi}{4}r_{\mathrm{mid}} \implies |V| \ge 7$), **`thm_midsphere3_strong_nonvacuous_card_ge_twentyseven`** ($r_{\max} < \frac{\pi}{8}r_{\mathrm{mid}} \implies |V| \ge 27$, using spherical cap area $\operatorname{Area}(B_{S^2}(x, \alpha)) = 2\pi r_{\mathrm{mid}}^2(1 - \cos\alpha)$), and **`rem_cube3_midsphere_strong_vacuous`** on `cube3CanonicalMidsphere`.
2. **`Families/`**:
   - `SimplexCrossHypercube.lean`: Parametric `regularSimplex d`, `crossPolytope d`, and `[0, 1]^d` hypercube (`unitHypercube d`), proving exact $R_{\partial \Delta_d} = \sqrt{\frac{d-1}{2d}}$, $R_{\partial Q_d} = \frac{\sqrt{d-1}}{2}$, $D_{\partial Q_3} = \sqrt{5}$, and the corrected orbit-averaged Kuhn-triangulation formulas $\bar{c}_{uv} = \frac{(d-1)(d^2-1)}{6\cdot 2^{d-1}}$ and $\lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}}) = \frac{2(d-1)(d^2-1)}{3}$ ($\lambda_1(Q_3) = 16/3$, $\lambda_1(Q_4) = 30$).
   - `CyclicKleeMinty.lean`: Moment-curve cyclic polytopes `cyclicPolytope d n` (proving $2$-neighborliness $\Delta = 1$ for $d \ge 4$ via quadratic polynomial sign changes) and `kleeMintyCube d ε` ($\varepsilon \in (0, 1/2)$).
   - `RealizationInvariants.lean`: Combinatorial equivalence class $\mathcal{R}(P)$, infimized/supremized invariants $\rho_{\mathrm{rough}}, \lambda_\partial^*, \Lambda_1^*$, similarity invariance **`prop_realization_similarity`** under $x \mapsto s R x + b$ ($s > 0, R \in O(d)$), and universal positive lower bound $\Lambda_1^*(P) \ge \frac{\pi^2}{d+1}$ (via a realizing polytope normalized inside the unit ball or circumsphere!).
3. **`MainAlexandrov2026.lean` & `Checks/AlexandrovChecks.lean`**:
   - Re-export Proposition 2.1, Lemma 3.1, Theorems A–D, all Corollaries, all §3–§7 Remarks/Propositions, and concrete anti-vacuity checks (`I_2` / `I_3` non-vacuous $\kappa_0, \kappa_s < 1$; `I_4` spherical path Bonnet–Myers refutation; `Q_3` & `Q_4` exact spectral gap check `π^2 / ((d+1) D_∂P^2) < λ_1`).

---

## §3. Swarm Roster, Exclusive File Ownership & 24 GB Unified RAM / `gemma4:12B` Guardrails

### 3.1 Non-Negotiable Hardware & Integrity Rules (`.agents/rules/lean-integrity.md`)

- **Pre-Flight Check Before Every `lake` / Lean Command**:
  ```bash
  python3 tools/workflow_control.py check-pause && sysctl vm.swapusage && (ollama ps || true)
  ```
  Halt immediately and notify `@coordinator` if `vm.swapusage used >= 10240M`.
- **Build Command**: Always run `LEAN_NUM_THREADS=2 lake build --wfail` (Lake `5.0.0` has no `-j` flag).
- **Single Active Frontier Lean Slot (24 GB RAM Anti-Swap)**:
  - Keep at most **1 active frontier Lean worker** + **1 `gemma4:12B` daemon check slot** (`tools/gemma_loop.py`: `num_ctx=4096`, `max_prompt_chars=4000`, `keep_alive=0`, `OLLAMA_NUM_PARALLEL=1`, `temperature=1.0`, `top_p=0.95`, `top_k=64`, `think=false`) running concurrently; all other swarm workers MUST remain parked (`waiting`) until `@coordinator` activates their wave.
- **Tiered Routing & 5-Retry Escalation**:
  - Tag discrete/algebraic helpers (`-- tier: T0`: finite sum identities, Carathéodory algebra, `SimpleGraph` walk/cut bounds, finite Markov matrix algebra, similarity scaling) and route through `tools/gemma_loop.py` first (`python3 tools/check_gemma_provenance.py` enforces Gate G8).
  - Keep `BoundaryAlexandrov/`, `MainAlexandrov2026.lean`, and Verifiers on **Gemini 4 Carbon**.
  - **5-Retry Rule**: Escalate any subgoal failing `>5` `gemma4:12B` cycles immediately to **Gemini 4 Carbon**.
- **Worktree Isolation**: Spawn author workers with `workspace: "share"` (running `bash tools/sync_lake_cache.sh` before building so `.lake` `.olean`s are shared without recompiling `TauCeti` or `Mathlib`!) and verifiers with `workspace: "inherit"`. Merge `--no-ff` onto `feat/alexandrov-polytopal-2026` (and `main` at final sign-off) only after verifier PASS.

### 3.2 Swarm Roster & Disjoint Module Boundaries

| Roster Name | Role & Workspace | Exclusive Owned Files (`RoughRicciPolytopes/` & `Checks/`) | Milestones |
|---|---|---|---|
| `@coordinator` | Swarm Coordinator & Integrator (`inherit`) | `RoughRicciPolytopes.lean`, `Checks.lean`, `RoughRicciPolytopes/MainAlexandrov2026.lean`, `blueprint/`, `report/`, `AUDIT_2026.md`, `README.md` | `M0`, `M8` |
| `@worker-vacuity-jung` | Vacuity, Boundary Metric & Jung Author (`share`) | `RoughTransport/VacuityAndCouplings.lean`, `Polytopes/IntrinsicBoundary.lean`, `BoundaryRoughCD/JungVoronoi.lean` | `M1`, `M2` |
| `@worker-alexandrov-bridge` | Smooth Convex Approximation & Continuum $\partial P$ Author (`share`) | `BoundaryAlexandrov/{SmoothApproximation,SmoothHypersurfaceCD,BoundaryCDAndRCD,BoundaryBishopGromov,BoundaryPoincare}.lean` | `M3` (Pillar B) |
| `@worker-rough-doubling` | Theorem A, Asymptotic Nets & Theorem B Author (`share`) | `BoundaryRoughCD/{TheoremA,AsymptoticNets,Section3Remarks}.lean`, `Doubling/TheoremB.lean` | `M4` |
| `@worker-spectral-mixing` | Simplicial FEM, Pulling Triangulation, Theorem C & Mixing Author (`share`) | `Spectral/{SimplexFEM,PullingTriangulation,TheoremC,CheegerAndMixing}.lean` | `M5` |
| `@worker-families-midsphere` | Sharp Midsphere Thresholds, Polytope Families & Invariants Author (`share`) | `Midsphere3/NonVacuityThresholds.lean`, `Families/{SimplexCrossHypercube,CyclicKleeMinty,RealizationInvariants}.lean`, `Checks/AlexandrovChecks.lean` | `M6`, `M7` |
| `@verifier-analytic` | Adversarial Analytic / Transport / Spectral Verifier (`inherit`) | Read-only + scratch refutation scripts on `VacuityAndCouplings`, `BoundaryAlexandrov/`, `Spectral/` | Audits `M1`, `M3`, `M5`, `M8` |
| `@verifier-geometric` | Adversarial Polytope / Kernel / Blueprint Verifier (`inherit`) | Read-only + `leanchecker` + `#audit_wiring` on `IntrinsicBoundary`, `BoundaryRoughCD/`, `Doubling/`, `Midsphere3/`, `Families/`, `Checks/` | Audits `M2`, `M4`, `M6`, `M7`, `M8` |

### 3.3 Sequential-Slot Execution Waves (Zero Swap Contention, Zero Merge Conflicts)

1. **Wave 0 (`M0` — Branch Bootstrap & Interface Skeleton)**: `@coordinator` creates `feat/alexandrov-polytopal-2026` from `9174d02`, locks shared signatures in `Polytopes/IntrinsicBoundary.lean` (or `Interfaces2026.lean`), and verifies `LEAN_NUM_THREADS=2 lake build --wfail`.
2. **Wave 1 (`M1` + `M2` — Vacuity Threshold, Intrinsic $\partial P$ Metric & Unconditional Jung)**: Active slot `@worker-vacuity-jung` -> audited by `@verifier-analytic` & `@verifier-geometric` -> merge.
3. **Wave 2 (`M3` — Pillar B: Smooth Log-Sum-Exp Approximation, Continuum $\partial P$ $\mathsf{CD}/\mathsf{RCD}$, Bishop–Gromov & Andrews–Clutterbuck $\pi^2/D_{\partial P}^2$ Poincaré)**: Active slot `@worker-alexandrov-bridge` -> audited by `@verifier-analytic` -> merge.
4. **Wave 3 (`M4` — Theorem A, Combinatorial Non-Vacuity, $\varepsilon_n$-Nets / $I_k$, §3 Remarks & Theorem B)**: Active slot `@worker-rough-doubling` -> audited by `@verifier-geometric` -> merge.
5. **Wave 4 (`M5` — Simplicial FEM, Pulling Triangulation, Theorem C & Cheeger/Mixing Corollaries)**: Active slot `@worker-spectral-mixing` -> audited by `@verifier-analytic` -> merge.
6. **Wave 5 (`M6` + `M7` — Sharp Theorem D $|V| \ge 27$ Thresholds, Explicit Families $\Delta_d, \beta_d, Q_d, I_k, C_d(n), KM_d$, Realization Invariants & Concrete Checks)**: Active slot `@worker-families-midsphere` -> audited by `@verifier-geometric` -> merge.
7. **Wave 6 (`M8` — `MainAlexandrov2026.lean` Export, `100%` Green `leanblueprint`, `leanchecker` Replay & `5+1`-Page Executive Report)**: `@coordinator` + dual verifier sign-off across Gates `G1`–`G10`.

---

## §4. Verification Gates (`G1`–`G10`) & Adversarial Anti-Vacuity Rubric

No wave merges and final sign-off is blocked unless every gate passes with `0` failures:

1. **G1 (Build, Header & Column Hygiene)**: `LEAN_NUM_THREADS=2 lake build --wfail` exits `0` with `0` warnings; every `.lean` file begins with the exact 9-line AGPLv3 non-commercial header + `module` + `public import ...` + `public section` and `<= 100` columns.
2. **G2 (Kernel Axioms & `leanchecker` Replay)**: `LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh` confirms `0` forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `opaque`, `maxHeartbeats`), `#print axioms` on **every** exported declaration in `RoughRicciPolytopes/MainAlexandrov2026.lean` is strictly a subset of `{propext, Classical.choice, Quot.sound}`, and `lake env leanchecker` exits `0` across every concrete module.
3. **G3 (Junk-Value & Support Positivity Vigilance)**:
   - Every division (`D_V`, `D_∂P`, `ℓ_T`, `h_w(σ)`, `m_V({v})`, `m_bar({v})`, `M_deg`, `r_mid`, `mathcal{H}^{d-1}(∂P)`) is accompanied by a proved strict positivity theorem (`0 < ...`), never relying on `x / 0 = 0`.
   - `Measure.support m_V = V` and `Measure.support m_bar = V` (plus `0 < c_uv` on every edge of $G(P)$) are proved unconditionally for every `P : ConvexPolytope d` (`3 ≤ d`).
4. **G4 (Pruned Proof-Term Wiring `#audit_wiring` — Anti-Facade Gate)**:
   - `thm_boundary_rough_CD` transitively depends on `thm_boundary_curvatureDimension_zero` (blocking trivial `h ≥ D_V` mixture proofs!).
   - `cor_combinatorial_nonvacuity` transitively depends on `thm_Jung_enclosing_radius`, `lem_jung_voronoi_radius_simplicial`, and `lem_comb_vs_euclideanPath_diam`.
   - `thm_bishop_gromov_polytopal` transitively depends on `thm_boundary_bishopGromov` (and Part 3 connects to `thm_tangentCone_crofton_link`).
   - `thm_poincare_spectral_gap_general` transitively depends on `thm_boundary_poincare_pi_sq`, `lem_simplex_fem_mass_grad`, `lem_lip_extension_slope`, and `exists_pullingTriangulation`.
   - `cor_mixing_time` transitively depends on `thm_poincare_spectral_gap_general` and Hermitian spectral decomposition.
5. **G5 (Adversarial Concrete Witnesses & Non-Vacuity Checks in `Checks/AlexandrovChecks.lean`)**:
   - **G5.1 (Genuine Non-Vacuity Witness $\kappa_0 < 1$ & $\kappa_s < 1$)**: Instantiate subdivided geodesic icosahedra (`I_2` / `I_3`) and prove in Lean that `roughScaleRatio h₀ D_V < 1` and `roughScaleRatio h D_V < 1` hold strictly, certifying that Theorem A and Corollary `cor:combinatorial-nonvacuity` inhabit the **strictly non-vacuous** regime (`h < D_V`)!
   - **G5.2 (Spherical Path Bonnet–Myers Refutation on $I_4$)**: Instantiate `rem_icosahedron_I4_sphericalPath_refutes_BM` proving $D_{\mathrm{path}}(I_4) > \pi + 2 L_T^{\mathrm{sph}}(I_4)$ and hence `¬ RoughCDs (sphericalPathMMS I_4 m) (2 * L_T) 1 2` for every full-support probability measure $m$.
   - **G5.3 (Exact Hypercube Spectral & Intrinsic Diameter Check on $Q_3, Q_4$)**: Prove on `unitHypercube 3` and `unitHypercube 4` that $D_{\partial Q_3} = \sqrt{5} > \sqrt{3}$, $\lambda_{\partial Q_3} = \sqrt{2}$, $\lambda_1(G(Q_3), \bar{c}, \bar{m}_{\mathrm{bar}}) = 16/3$, $\lambda_1(G(Q_4), \bar{c}, \bar{m}_{\mathrm{bar}}) = 30$, and verify strictly $\frac{\pi^2}{(d+1) D_{\partial Q_d}^2} < \lambda_1(G(Q_d), \bar{c}, \bar{m}_{\mathrm{bar}})$.
   - **G5.4 (Midsphere Threshold Separation)**: Prove $|V(Q_3)| = 8 < 27$ and $r_{\max}(Q_3) / r_{\mathrm{mid}}(Q_3) = \arccos(1/\sqrt{3}) > \pi/4 > \pi/8$ (Theorem D vacuous on $Q_3$), whereas Theorem C yields a strictly positive spectral gap $\ge \frac{\pi^2}{20}$ on $Q_3$.
6. **G6 (Manuscript Equation-by-Equation Alignment)**: Every theorem signature and docstring in `MainAlexandrov2026.lean` matches `RoughRicciAlexPolyGraph-2026.tex` (`d ≥ 3`, $N = d - 1$, $\ell_T, L_T, \tau_{\mathrm{strip}}$), and read-only `shasum -a 256` of `RoughRicciAlexPolyGraph-2026.tex` remains `b46e26543f624f875fa3438c25cf278829ec98ed1213512898f1a72f9f8d105e`.
7. **G7 (Zero Uninstantiated Geometric Typeclasses)**: AST/grep check confirms `MainAlexandrov2026.lean` has **zero** `[class]` or `variable [...]` geometric assumptions on Proposition 2.1 or Theorems A, B, C (`CanonicalMidsphere3 P` appears solely on §6 Theorem D).
8. **G8 (Local-Model `gemma4:12B` Provenance)**: `python3 tools/check_gemma_provenance.py` exits `0` across all `-- tier: T0` declarations.
9. **G9 (`100%` Green `leanblueprint` DAG)**: Using the `lean-blueprint-autoformalization` and `leanblueprint-dep-graph` skills, `verify_blueprint.py audit --repo-root . --require-all-green` and `build_dep_graph.py full --pdf-out report/blueprint_dep_graph_2026.pdf --require-all-green` pass with `100%` `#1CAC78` / `#B0ECA3` nodes, `0` `#A3D6FF` unproved nodes, and `0` `plasTeX` unresolved `\uses` labels.
10. **G10 (`5+1`-Page Executive Report)**: Using the `lean-executive-report` skill, `report_tool.py compile-and-verify --tex-path report/executive_report_2026.tex --max-total-pages 6` compiles cleanly (`<= 5` pages main text + `1` portrait blueprint-DAG page, `0` `Overfull \hbox > 10pt`, visually verified via Ghostscript PNG renders).
