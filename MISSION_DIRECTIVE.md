# MISSION DIRECTIVE: Unconditional Lean 4 Formalization of *Positive Rough Ricci Curvature on Polytopal Graphs*

- **Target Repository**: `/Users/pablosuarez/Desktop/PositiveRoughRicci Polytopes` (Lean library root `RoughRicciPolytopes`)
- **Source Manuscript**: Pablo Suárez-Serrato, *"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`, November 2026)
- **Toolchain & Dependency Pin**:
  - `lean-toolchain`: `leanprover/lean4:v4.36.0`
  - `TauCeti`: `https://github.com/TauCetiProject/TauCeti` @ `v4.36.0` (`rev = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"`)
  - `mathlib`: `https://github.com/leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (inherited automatically from `TauCeti`)
- **Mandate (Full Unconditional Sound & Complete Formalization)**:
  - **`0 sorry`, `0 admit`, `0` custom `axiom`s, `0 unsafe`, `0 implemented_by`, `0 native_decide`, `0 opaque`**.
  - **`0` uninstantiated external geometric typeclasses on headline theorems**: both external classical pillars invoked in the paper — **(Pillar S)** Lott–Villani / Sturm / McCann $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on round $N$-spheres $S^N(c, r)$, and **(Pillar K)** Steinitz's Theorem + the Koebe–Andreev–Thurston / Ziegler Canonical $3$-Polytope Midsphere Theorem — MUST be proved unconditionally in Lean 4.
  - Every headline theorem in `RoughRicciPolytopes/Main.lean` must pass `#print axioms` showing strictly a subset of `{propext, Classical.choice, Quot.sound}`, replay cleanly under `lake env leanchecker`, and link into a `100%` green `leanblueprint` DAG accompanied by a `<= 6`-page executive audit report.

---

## §0. Cross-Repository Reuse Audit (`TauCeti`, `RCDcurrents`, `DifferentialGeometry`, `Mathlib4`)

A pre-formalization audit across `TauCeti v4.36.0`, `Mathlib4`, the `RCDcurrents` repositories (`/Users/pablosuarez/Desktop/BCG-formal/rcd-entropy-degree-rigidity` and `alexandrov-entropy-degree-applications`), and `qinz1yang/differential-geometry@v0.1.5` (`/Users/pablosuarez/Desktop/BCG-formal/DifferentialGeometry`) establishes the exact reuse architecture below.

> **Toolchain Isolation Rule**: `BCG-formal` (`rcd-entropy-degree-rigidity`, `alexandrov-entropy-degree-applications`, `BCG`) and `DifferentialGeometry` target Lean `v4.35.0` / `v4.35.0-rc3`, whereas `TauCeti v4.36.0` targets `leanprover/lean4:v4.36.0` with Lean's `module` / `public import` system. **Never** add `BCG-formal` or `DifferentialGeometry` to `lakefile.toml`; import `TauCeti` + `Mathlib` directly and port only self-contained proof idioms as documented in §0.2.

### 0.1 Direct Upstream Imports (`TauCeti v4.36.0` & `Mathlib4`)

| Paper / Proof Concept | Upstream Module | Exact Reusable Declarations |
|---|---|---|
| Metric-measure spaces $(M, d, m)$, $\mathrm{supp}[m]$, measure-preserving isometries | `TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic` | `TauCeti.MetricMeasureSpace`, `supportSpace`, `MeasurePreservingIsometry` |
| Sturm distortion coefficients $\sigma_{K, N}^{(t)}(\theta)$ and $\tau_{K, N}^{(t)}(\theta)$ (including $N = 1$!) | `TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.DistortionCoefficient` | `TauCeti.distortionSigma`, `TauCeti.distortionTau`, `distortionSigma_mono`, `distortionTau_left_monotone`, `distortionTau_zero_left`, `distortionTau_eq_top_of_lt` |
| Rényi entropy $S_N(\nu \mid m)$, Boltzmann entropy $\mathrm{Ent}(\nu \mid m)$, and $N' \to \infty$ limit | `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.{RenyiEntropy,BoltzmannEntropy}` | `TauCeti.renyiEntropy`, `TauCeti.distortedRenyiEntropy`, `renyiEntropy_ne_bot`, `renyiEntropy_smul_restrict`, `neg_rpow_mul_rpow_le_renyiEntropy`, `TauCeti.boltzmannEntropy`, `tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy` |
| Couplings $q \in \Pi(\nu_0, \nu_1)$, $2$-Wasserstein space $(\mathcal{P}_2, d_W)$, partition transport cost | `TauCeti.MeasureTheory.OptimalTransport.{Coupling,Cost.Partition}` | `TauCeti.IsCoupling`, `TauCeti.WassersteinSpace`, `TauCeti.wassersteinEDist`, `TauCeti.transportCost_le_sum_of_partition` |
| Metric couplings $\hat{d}$ on $M_1 \sqcup M_2$ and Sturm's transportation distance $\mathbb{D}$ | `TauCeti.Topology.EMetricSpace.MetricCoupling`, `TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance` | `TauCeti.IsMetricCoupling`, `TauCeti.sturmEDist` |
| Voronoi / nearest-point quantization & finite measure partitions | `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization`, `TauCeti.MeasureTheory.Measure.Restrict.Partition` | `TauCeti.exists_map_wassersteinEDist_eq_eLpNorm_infEDist`, `MeasureTheory.Measure.eq_sum_smul_restrict_add_sum_one_sub_smul_restrict` |
| Exact synthetic $CD(K, N)$, $CD(K, \infty)$, Bonnet–Myers on exact $CD$, and Euclidean $CD(0, d)$ | `TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.{Basic,Dynamic,Finite}` | `TauCeti.MetricMeasureSpace.CurvatureDimension`, `CurvatureDimensionInfinity`, `CurvatureDimension.dist_le`, `DynamicCurvatureDimension`, `dynamicCurvatureDimension_of_nonpos_of_finrank_le` |
| Kantorovich duality, $c$-exponential, Alexandrov 2nd-order a.e. differentiability, Minkowski determinant, area formula | `TauCeti.MeasureTheory.OptimalTransport.{Duality.Compact,Twist.CExponential}`, `TauCeti.Analysis.{Convex.Alexandrov,Matrix.MinkowskiDeterminant}`, `TauCeti.MeasureTheory.Integral.AreaFormula.Basic` | `TauCeti.isLUB_kantorovichDualValue_continuous`, `TauCeti.cExp`, `TauCeti.ae_existsUnique_isPositive_isLittleO`, `MinkowskiDeterminant` (`det_add_rpow_ge`), `lintegral_image_eq_lintegral_abs_det_fderiv_mul` |
| Convex polyhedra, exposed faces, extreme points, boundary union of facets, radial push, skeleta | `TauCeti.Analysis.Convex.{Polyhedron.Basic,Polyhedron.Face,Polyhedron.Extreme,Polyhedron.Boundary,RadialPush}`, `TauCeti.Geometry.Convex.PolyhedralComplex.{OfPolyhedron,Skeleton}` | `TauCeti.IsConvexPolyhedron`, `IsExposed.eq_setOf_active`, `finite_setOf_isExposed`, `mem_extremePoints_polyhedron_iff`, `intrinsicFrontier_eq_iUnion_active`, `Convex.exists_homotopyRel_frontier`, `FinitePolyhedralComplex.codimensionGE` |
| Round spheres $S^N(c, r)$, geodesics, Ricci tensor, Riemannian distance, spherical Hausdorff/Haar volume, stereographic non-hitting | `TauCeti.Geometry.Manifold.Riemannian.{Distance,Sphere.Basic,Sphere.Geodesic,Sphere.Curvature,Sphere.Radius}`, `TauCeti.Geometry.Euclidean.Volume.Sphere`, `TauCeti.Topology.Sphere.Stereographic` | `TauCeti.sphereRoundMetric`, `sphereRoundMetricOfRadius`, `sphereGreatCircle`, `coe_riemannianExp_sphere`, `ricciTensor_sphere`, `Manifold.riemannianEDist`, `roundSphereVolume`, `euclideanHausdorffMeasure_restrict_sphere_eq_smul_map`, `exists_continuous_injective_subset_image_ball` |
| Combinatorial graphs $G=(V,E)$, walks, shortest-path distance, combinatorial diameter $\Delta$ | `Mathlib.Combinatorics.SimpleGraph.{Basic,Walk,Metric,Diam}` | `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.ediam`, `SimpleGraph.diam` |
| Convex hulls, Minkowski gauge, cell-wise Jensen inequality, sphere pole/polar duality | `Mathlib.Analysis.Convex.{Hull,Gauge,Jensen}`, `Mathlib.Geometry.Euclidean.Sphere.PolePolar`, `Mathlib.MeasureTheory.Constructions.HaarToSphere` | `convexHull`, `gauge`, `ConvexOn.map_sum_le`, `ConvexOn.map_integral_le`, `EuclideanGeometry.Sphere.pole`, `EuclideanGeometry.Sphere.polar`, `Measure.toSphere`, `IsOpenPosMeasure` |

### 0.2 Reusable Idioms Adapted from `RCDcurrents` & `DifferentialGeometry`

1. **From `rcd-entropy-degree-rigidity` & `alexandrov-entropy-degree-applications` (AGPLv3, Pablo Suárez-Serrato)**:
   - *Homothetic metric-measure scaling* (`RCD/MetricMeasure/VolumeEntropy.lean`: `homothetic_normalization`, `ball_subset_ball_add_dist`): cleanly reduces `CurvatureDimension`, `CurvatureDimensionInfinity`, `RoughCurv`, `RoughCD`, and `RoughCDs` under metric scaling $d \mapsto r \cdot d$ and positive measure scaling $m \mapsto c \cdot m$ ($K \mapsto K / r^2$, $h \mapsto r \cdot h$), reducing arbitrary spheres $S^N(c, r)$ to the unit sphere $S^N(0, 1)$.
   - *Squared-distance semi-parallelogram / finite-weight variance algebra* (`RCD/MetricMeasure/SturmBarycenter.lean`: `sturmSummand`, `IsCATZeroMidpoint`, `sturmFunctional_midpoint_le`): mirrors the weighted squared-distance algebra in Bonciocat's strong rough $t$-intermediate point `IsStrongRoughIntermediate` and cell-wise coupling bounds.
   - *Eventually-plus-$\varepsilon$ filter closure* (`AlexandrovConsequences/GromovHausdorffStability.lean`: `limit_entropy_pow_le_of_eventually_add_eps`): closes $\forall \varepsilon > 0$ rough diameter bounds (`cor:BM-roughBS-diam-bd`) to the sharp $\varepsilon = 0$ bound $\mathrm{diam}_{\mathrm{met}}(G) \le r_{\mathrm{mid}}\pi + \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}$.
2. **From `DifferentialGeometry` (`qinz1yang/differential-geometry@v0.1.5`, Apache-2.0)**:
   - Smooth Bonnet–Myers and round-sphere Ricci curvature in `DifferentialGeometry` are superseded natively in `v4.36.0` by `TauCeti.ricciTensor_sphere` and `TauCeti.MetricMeasureSpace.CurvatureDimension.dist_le`.
   - Its pure-calculus 1D/matrix Riccati and sine-ratio monotonicity lemmas (`Analysis/Calculus/{MatrixRiccati,RatioMonotonicity}.lean`) serve as mathematical blueprints for the spherical Jacobian determinant concavity inequality in `SphereCD/McCannSphereCD.lean`. (If any lines are adapted from `DifferentialGeometry`, preserve its Apache-2.0 notice in `NOTICE.md`.)

---

## §1. Paper-to-Lean Traceability Matrix

Every numbered definition, lemma, proposition, theorem, corollary, and mathematical remark in `RoughRicciPolytopal-Nov26.tex` maps to a dedicated Lean target and `leanblueprint` label:

| Paper Item (`RoughRicciPolytopal-Nov26.tex`) | Blueprint Label | Target Lean Module & Declaration | Milestone |
|---|---|---|---|
| Convex $N$-polytope $P \subset \mathbb{R}^N$, $1$-skeleton $G(P)=(V,E)$, $\Delta = \mathrm{diam}(G)$ (§1) | `def:convex-polytope-skeleton` | `Interfaces.lean`: `ConvexPolytope`, `ConvexPolytope.oneSkeleton`, `ConvexPolytope.combDiam` | `M0`, `M2` |
| **Def. 1**: $h$-rough geodesic space & strong $h$-rough $t$-intermediate points (`def:h-rough-geodesic-space`) | `def:h-rough-geodesic-space` | `Interfaces.lean`: `IsRoughIntermediate`, `IsRoughGeodesicSpace`, `IsStrongRoughIntermediate` | `M0` |
| **Def. 2** & BS Lemma 3.6: Perturbed Wasserstein distances $d_W^{\pm h}$ (`def:h-Wasserstein-distance`) | `def:h-Wasserstein-distance` | `Interfaces.lean`: `perturbedWassersteinPlus`, `perturbedWassersteinMinus`; `RoughTransport/PerturbedWasserstein.lean`: `perturbedWassersteinPlus_le`, `le_perturbedWassersteinPlus_add` | `M0`, `M1` |
| **Def. 3**: Rough Boltzmann curvature $\mathrm{h\text{-}Curv}(M,d,m) \ge K$ | `def:h-curv` | `Interfaces.lean`: `RoughCurv` | `M0` |
| **Def. 4**: Weak $h\text{-}CD(K,N)$ & strong $h\text{-}CD^s(K,N)$ (`def:h-CDs-KN`) | `def:h-CDs-KN` | `Interfaces.lean`: `roughTheta`, `RoughCD`, `RoughCDs` (domain $\mathcal{P}_\infty(M,d,m)$, proved equal to $\mathcal{P}_2$ on compact/finite spaces) | `M0`, `M1` |
| **Def. 5** & **Theorem 2**: Sturm $\mathbb{D}$-distance & Voronoi stability (`thm:BS_Stability`, BS Thm. 4.1(iii) + Bonciocat Thm. 6.1) | `def:voronoi-discretization`, `thm:BS_Stability` | `Interfaces.lean`: `VoronoiDiscretization`; `RoughTransport/DiscretizationStability.lean`: `thm_BS_Stability`, `roughCD_of_metricCoupling_partition` | `M0`, `M1` |
| **Theorem (`thm:Bonciocat-BM`)**: Rough Bonnet–Myers $\mathrm{diam}(\mathrm{supp}[m]) \le \sqrt{(N-1)/K}\,\pi + h$ | `thm:Bonciocat-BM` | `RoughTransport/RoughBonnetMyers.lean`: `thm_Bonciocat_BM` | `M1` |
| **Lemma (`lem:G-hyperplane-embedding`)**: Radial + stereographic non-crossing embedding of $G(P)$ into $\mathbb{R}^{N-1}$ | `lem:G-hyperplane-embedding` | `Polytopes/RadialAndSchlegel.lean`: `radialBoundaryHomeomorph`, `schlegelEmbedding`, `lem_G_hyperplane_embedding` | `M2` |
| **Lemma (`lem:comb-vs-met-diam`)**: $\ell \cdot \Delta \le \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$ | `lem:comb-vs-met-diam` | `Polytopes/RadialAndSchlegel.lean`: `sphericalGraphPathMetric`, `lem_comb_vs_met_diam` | `M2` |
| **Remark 7 (`rem:transversal-strip-motivation`)**: Transversal strip $\mathbb{D} \ge \ell_T > 0$ non-convergence | `rem:transversal-strip-motivation` | `Polytopes/RadialAndSchlegel.lean`: `rem_transversal_strip_sturmEDist_ge` | `M2` |
| **Pillar S (Unconditional)**: $S^N(c,r)$ satisfies $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ | `thm:sphere-CD` | `SphereCD/{SphericalMetricMeasure,CircleCD,McCannSphereCD}.lean`: `sphere_curvatureDimension`, `sphere_curvatureDimensionInfinity` | `M3` |
| **Theorem (`thm:Steinitz`)** & **Pillar K (Unconditional)**: Steinitz's Theorem & Canonical $3$-Polytope Midsphere Theorem | `thm:Steinitz`, `thm:canonical-midsphere` | `Midsphere3/{PlanarThreeConnected,VariationalCirclePacking,PolarMidsphereAndBalancing}.lean`: `thm_Steinitz`, `CanonicalMidsphere3`, `exists_canonicalMidsphere3` | `M4` |
| **Lemma (`lem:3polytopal-graph-nonnegBS`)** & **Lemma (`lem:Npolytopal-graph-nonnegBS`)**: Non-negative rough curvature $C_G\text{-}CD^s(0, N-1)$ on polytopal graphs | `lem:3polytopal-graph-nonnegBS`, `lem:Npolytopal-graph-nonnegBS` | `Curvature/NonnegPolytopalGraphs.lean`: `lem_threePolytopal_graph_nonnegBS`, `lem_nPolytopal_graph_nonnegBS` | `M5` |
| **Lemma (`lem:G-hCDsKN`)**: Projected skeleton $(V', d_S, m_h)$ on $S^N$ satisfies $h'\text{-}CD^s(N-1, N)$ | `lem:G-hCDsKN` | `Curvature/SphericalSkeletonAndFacets.lean`: `lem_G_hCDsKN` | `M5` |
| **Lemma (Consistent Scale)** & **Proposition (§2.4)**: Facet-centroid discretization $\mathscr{D}_P$ satisfies $\mathrm{h\text{-}Curv}(\mathscr{D}_P) \ge N-2 > 0$ for $N \ge 3, h \ge 4R_0$ | `lem:consistent-scale`, `prop:polytope-facet-rough-ricci` | `Curvature/SphericalSkeletonAndFacets.lean`: `lem_consistent_scale`, `prop_polytope_facet_positive_roughRicci` | `M5` |
| **Theorem 1 (`thm:pos-roughBS-3polyhedra`)**: Positive rough $h_0\text{-}CD(1/r_{\mathrm{mid}}^2, 2)$ & $h\text{-}CD^s(1/r_{\mathrm{mid}}^2, 2)$ on $3$-polytopal graphs | `thm:pos-roughBS-3polyhedra` | `Main.lean`: `thm_pos_roughBS_3polyhedra` | `M6` |
| **Corollary 2 (`cor:BM-roughBS-diam-bd`)**: Rough Bonnet–Myers diameter bound on $3$-polytopal graphs (+ sharp $\varepsilon = 0$ form) | `cor:BM-roughBS-diam-bd` | `Main.lean`: `cor_BM_roughBS_diam_bd`, `cor_BM_roughBS_diam_bd_sharp` | `M6` |
| **Theorem 3 (`thm:LinearHirsch-BS`)**: General $(N+1)$-polytope combinatorial diameter bound $\Delta \le \rho_0\pi + \delta$ ($N \ge 1$) and curvature form ($N \ge 2$) | `thm:LinearHirsch-BS` | `Main.lean`: `thm_LinearHirsch_BS`, `thm_LinearHirsch_BS_curvatureForm` | `M6` |
| **Remarks 11, 12, 13**: Cube $d_S < \Delta$ gap, multiplicative stretch $\lambda_P$, and $N$-asymptotics | `rem:path-vs-spherical-metric`, `rem:multiplicative-stretch`, `rem:asymptotics` | `Main.lean`: `rem_cube_sphericalDiam_lt_combDiam`, `rem_LinearHirsch_multiplicativeStretch`, `rem_asymptotic_scaling` | `M6` |

---

## §2. Technical Specifications, Exact Target Signatures & Proof Blueprints (`M0`–`M7`)

### 2.0 Repository Bootstrap & Lean `v4.36.0` Module Conventions

1. **Workspace Setup**:
   - Initialize git (`main` branch), copy `RoughRicciPolytopal-Nov26.tex` to the repo root, write `lean-toolchain` (`leanprover/lean4:v4.36.0`), `LICENSE.md` (AGPLv3 non-commercial), `.agents/rules/lean-integrity.md`, and `lakefile.toml`:
     ```toml
     name = "RoughRicciPolytopes"
     version = "0.1.0"
     defaultTargets = ["RoughRicciPolytopes", "Checks"]

     [leanOptions]
     pp.unicode.fun = true
     autoImplicit = false
     relaxedAutoImplicit = false

     [[require]]
     name = "TauCeti"
     git = "https://github.com/TauCetiProject/TauCeti"
     rev = "v4.36.0"

     [[lean_lib]]
     name = "RoughRicciPolytopes"

     [[lean_lib]]
     name = "Checks"
     ```
   - Copy `lake-manifest.json` package pins (`TauCeti` @ `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, `mathlib` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and run `lake exe cache get` once before any build so Mathlib + TauCeti `.olean`s are fetched without local recompilation.
2. **File Header & Module System**:
   - Every `.lean` file MUST start with the exact 9-line AGPLv3 non-commercial header followed by `module`, `public import ...`, and `public section`:
     ```lean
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
     ```
   - Maximum line length: `<= 100` columns. Only `set_option linter.concreteInstances false` may be disabled where concrete `EuclideanSpace ℝ (Fin N)` instances trigger Mathlib's concrete-instance linter.

---

### `M0`: Shared Type Contracts (`RoughRicciPolytopes/Interfaces.lean`)

Freeze all core definitions in `RoughRicciPolytopes/Interfaces.lean` before spawning parallel proof waves:

1. **Full-Dimensional Convex $N$-Polytopes & $1$-Skeleton**:
   ```lean
   abbrev Euc (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

   structure ConvexPolytope (N : ℕ) where
     /-- Underlying compact convex polytope `P ⊆ ℝ^N`. -/
     carrier : Set (Euc N)
     /-- Witnessing finite spanning set with `carrier = convexHull ℝ ↑pts`. -/
     pts : Finset (Euc N)
     carrier_eq_convexHull : carrier = convexHull ℝ (pts : Set (Euc N))
     /-- Full-dimensionality: `interior P ≠ ∅` (so `P` has dimension `N`). -/
     interior_nonempty : (interior carrier).Nonempty
   ```
   - Define `P.vertices : Set (Euc N) := P.carrier.extremePoints ℝ` (proved `Set.Finite` via Krein–Milman / `convexHull_finite`, yielding `P.Vertex : Type := ↥P.vertices` with `Fintype P.Vertex` and `DecidableEq P.Vertex`).
   - Define `P.oneSkeleton : SimpleGraph P.Vertex` where distinct vertices `u ≠ v` are adjacent iff `segment ℝ u.1 v.1` is an exposed (equivalently extreme, on polyhedra via `TauCeti.IsConvexPolyhedron`) $1$-face of `P.carrier`.
   - Define `P.combDiam : ℕ := P.oneSkeleton.diam` ($\Delta$ in the paper).

2. **Weak & Strong $h$-Rough Intermediate Points (Def. 1, `def:h-rough-geodesic-space`)**:
   ```lean
   def IsRoughIntermediate {X : Type*} [PseudoMetricSpace X]
       (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
     dist x₀ xₜ ≤ t * dist x₀ x₁ + h ∧ dist xₜ x₁ ≤ (1 - t) * dist x₀ x₁ + h

   def IsRoughGeodesicSpace (X : Type*) [PseudoMetricSpace X] (h : ℝ) : Prop :=
     ∀ (x₀ x₁ : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ xₜ : X, IsRoughIntermediate h x₀ x₁ t xₜ

   def IsStrongRoughIntermediate {X : Type*} [PseudoMetricSpace X]
       (h : ℝ) (x₀ x₁ : X) (t : ℝ) (xₜ : X) : Prop :=
     (1 - t) * (dist x₀ xₜ) ^ 2 + t * (dist xₜ x₁) ^ 2 ≤
       t * (1 - t) * (dist x₀ x₁) ^ 2 + h ^ 2
   ```

3. **Perturbed Wasserstein Distances $d_W^{\pm h}$ (Def. 2, `def:h-Wasserstein-distance`)**:
   - Define `perturbedWassersteinPlus` and `perturbedWassersteinMinus` on probability measures $\nu_0, \nu_1$ with finite second moment via `⨅ q ∈ couplings ν₀ ν₁, (∫⁻ p, ENNReal.ofReal ((max (dist p.1 p.2 - h) 0) ^ 2) ∂q) ^ (1/2 : ℝ)` (and `(max (dist p.1 p.2 + h) 0) ^ 2` for $d_W^{-h}$), providing both `ENNReal` and `ℝ` (`toReal`) interfaces aligned with `TauCeti.wassersteinEDist`.

4. **Bounded-Support Domain $\mathcal{P}_\infty(X)$ & Rough Curvature Conditions (`RoughCurv`, `RoughCD`, `RoughCDs`, Defs. 3–4)**:
   - Define `IsBoundedSupportAbsCont (X : TauCeti.MetricMeasureSpace) (ν : Measure X)` requiring `IsProbabilityMeasure ν`, `ν ≪ X.volume`, and `Bornology.IsBounded (Function.support (ν.rnDeriv X.volume))` (or `Bornology.IsBounded (Measure.support ν)`), matching Sturm's $\mathcal{P}_\infty(M, d, m)$ and `TauCeti.MetricMeasureSpace.CurvatureDimension`. Prove `isBoundedSupportAbsCont_iff_absCont_of_boundedSpace` confirming $\mathcal{P}_\infty = \mathcal{P}_2^{\mathrm{ac}}$ identically on every compact or finite space ($S^N$, boxes $B \subset \mathbb{R}^{N-1}$, finite graphs $V'$).
   - Define `roughTheta (K h θ : ℝ) : ℝ := if 0 ≤ K then max (θ - h) 0 else θ + h`.
   - Define **`RoughCurv X h K`** (Def. 3): for all $\nu_0, \nu_1 \in \mathcal{P}_\infty(X)$ with finite Boltzmann entropy and $t \in [0, 1]$, there exists $\eta_t \in \mathcal{P}_\infty(X)$ which is an `IsRoughIntermediate h` in $(\mathcal{P}_2(X), d_W)$ satisfying
     $$\mathrm{Ent}(\eta_t \mid m) \le (1 - t)\,\mathrm{Ent}(\nu_0 \mid m) + t\,\mathrm{Ent}(\nu_1 \mid m) - \frac{K}{2}\,t(1 - t)\,d_W^{\pm h}(\nu_0, \nu_1)^2$$
     (using $d_W^{+h}$ when $K \ge 0$ and $d_W^{-h}$ when $K < 0$).
   - Define **`RoughCD X h K N`** (weak $h\text{-}CD(K, N)$, Def. 4) and **`RoughCDs X h K N`** (strong $h\text{-}CD^s(K, N)$, Def. 4): for all $\nu_0 = \rho_0 m, \nu_1 = \rho_1 m \in \mathcal{P}_\infty(X)$ and $t \in (0, 1)$, there exist an optimal coupling $q$ of $(\nu_0, \nu_1)$ and an `IsRoughIntermediate h` (resp. `IsStrongRoughIntermediate h` for `RoughCDs`) $\eta_t \in \mathcal{P}_\infty(X)$ in $(\mathcal{P}_2(X), d_W)$ such that for **all** real $N' \ge N$ ($N \ge 1$),
     $$S_{N'}(\eta_t \mid m) \le -\int_{X \times X} \left[\tau_{K, N'}^{(1-t)}(\theta_h(x_0, x_1))\,\rho_0(x_0)^{-1/N'} + \tau_{K, N'}^{(t)}(\theta_h(x_0, x_1))\,\rho_1(x_1)^{-1/N'}\right] dq(x_0, x_1),$$
     expressed via `TauCeti.renyiEntropy` and `TauCeti.distortionTau` so `N = 1` ($N' = 1$ limit / extended real $\tau_{K, 1}^{(s)}$) works seamlessly alongside $N' > 1$.

5. **Tie-Broken Disjoint Borel Voronoi Discretization (`VoronoiDiscretization`, Def. 5)**:
   - Given `(X : TauCeti.MetricMeasureSpace)` with `IsFiniteMeasure X.volume` and an injective finite net `pts : Fin k ↪ X` (`k ≥ 1`), define the **canonical tie-broken Borel Voronoi partition**:
     $$A_i := \{x \in X \mid (\forall j,\; d(x, x_i) \le d(x, x_j)) \land (\forall j < i,\; d(x, x_i) < d(x, x_j))\}.$$
   - Package `MeasurableSet (A i)`, `Pairwise (Disjoint on A)`, `⋃ i, A i = Set.univ`, discrete measure $m_h := \sum_i m(A_i)\,\delta_{x_i}$ on `Fin k` (or `Set.range pts`), cell radius bound `∀ i, ∀ x ∈ A i, dist (pts i) x ≤ R`, and **full-support theorem**: whenever `IsOpenPosMeasure X.volume`, `m(A_i) > 0` for every $i$ (since $B(x_i, \delta_{\min}/2) \subseteq A_i$ where $\delta_{\min} = \min_{i \neq j} d(x_i, x_j) > 0$), hence `Measure.support m_h = Set.range pts`.

---

### `M1`: Rough Optimal Transport, Discretization Stability & Rough Bonnet–Myers (`RoughRicciPolytopes/RoughTransport/`)

1. **`PerturbedWasserstein.lean`**:
   - Prove Bonciocat–Sturm Lemma 3.6: $d_W^{+h}(\nu_0, \nu_1) \le d_W(\nu_0, \nu_1) \le d_W^{+h}(\nu_0, \nu_1) + h$ and $d_W(\nu_0, \nu_1) \le d_W^{-h}(\nu_0, \nu_1) \le d_W(\nu_0, \nu_1) + h$ for $h \ge 0$ via Minkowski's inequality in $L^2(q)$.
   - Prove **`distortionTau_mono_theta`**: for $K \ge 0$, $N' \ge 1$, $s \in [0, 1]$, and $0 \le \theta_1 \le \theta_2$, $\tau_{K, N'}^{(s)}(\theta_1) \le \tau_{K, N'}^{(s)}(\theta_2)$ (15 lines directly from `TauCeti.distortionSigma_mono` in `DistortionCoefficient.lean:247`, since $K\theta_1^2/(N'-1) \le K\theta_2^2/(N'-1)$; used in Theorem 3 line 767).
   - Prove the **Unconditional Weak-to-Strong Rough Geodesic Bridge** (`isStrongRoughIntermediate_of_isRoughIntermediate`, Bonciocat 2014 Remark 3.3, valid for **all** $h_0 \ge 0$ even when $h_0 > D$!):
     - *Proof blueprint*: In any metric space of diameter $\le D$ (in particular $(\mathcal{P}_2(Y), d_W)$ when $\mathrm{diam}(Y) \le D$), let $a = d(x_0, x_t) \le D$, $b = d(x_t, x_1) \le D$, $d = d(x_0, x_1) \le D$. If $a \le t d + h_0$, either $a \le t d$ (so $a^2 \le t^2 d^2$) or $a > t d$, in which case $a^2 - t^2 d^2 = (a - t d)(a + t d) \le h_0(D + t d)$. Similarly $b^2 - (1-t)^2 d^2 \le h_0(D + (1-t)d)$. Adding $(1-t)$- and $t$-multiples yields
       $$(1-t)a^2 + t b^2 \le t(1-t)d^2 + h_0(D + 2t(1-t)d) \le t(1-t)d^2 + \tfrac{3}{2} D h_0 \le t(1-t)d^2 + (\sqrt{2 D h_0})^2.$$
     - Deduce **`roughCDs_of_roughCD_of_diam_le`**: on any bounded space with $\mathrm{diam}(Y) \le D$ and $h_0 \ge 0$, `RoughCD Y h₀ K N → RoughCDs Y (Real.sqrt (2 * D * h₀)) K N`.

2. **`DiscretizationStability.lean`**:
   - Prove **Theorem 2 (`thm_BS_Stability`, Bonciocat–Sturm Thm. 4.1(iii))**: if `CurvatureDimensionInfinity M K` ($CD(K, \infty)$) holds on $(M, d, m)$ and `VoronoiDiscretization` has cell radius $R \le h / 4$, then `RoughCurv M_h h K` holds on the discretized space $(M_h, d, m_h)$, plus Sturm distance convergence $\mathbb{D}(M_h, M) \le 2 R$ (`TauCeti.sturmEDist`).
   - Prove the **Master Metric-Coupling Rényi Stability Theorem (`roughCD_of_metricCoupling_partition`)** generalizing Bonciocat (2014, Thm. 6.1):
     - *Statement*: Suppose $(M, d_M, m)$ satisfies `CurvatureDimension M K N` ($N \ge 1$), $(Y, d_Y, m_Y)$ is a finite discrete space $Y = \{y_1, \dots, y_k\}$ with $m_Y(\{y_i\}) = m(A_i) > 0$ for a measurable partition $M = \bigsqcup_i A_i$, and $\Phi : M \to Y$ sends $A_i \mapsto y_i$ such that:
       1. **(Spread / Cell Diameter Defect)**: for all $i$ and $x \in A_i$, $d_M(x, x')$ / coupling defect satisfies:
          - *Wasserstein pushforward/lift error*: spreading $\nu \in \mathcal{P}(Y)$ to $\tilde{\nu} := \sum_i \frac{\nu(\{y_i\})}{m(A_i)} m|_{A_i}$ and pushing back $\Phi_\# \tilde{\eta}_t$ distorts $d_W$ along $t$-midpoints by at most $h_{\mathrm{mid}}$, and
          - *Pairwise distance comparison*: for all $i, j$ and $(z_0, z_1) \in A_i \times A_j$,
            - if $K \ge 0$: $d_M(z_0, z_1) \ge d_Y(y_i, y_j) - h_{\mathrm{dist}}$ (so $d_M(z_0, z_1) \ge (d_Y(y_i, y_j) - h_0)_+$ whenever $h_0 \ge h_{\mathrm{dist}}$),
            - if $K < 0$: $d_M(z_0, z_1) \le d_Y(y_i, y_j) + h_0$.
     - *Proof blueprint*: Spread $\nu_0, \nu_1$ uniformly across $A_i$, pick the exact $CD(K, N)$ midpoint $\tilde{\eta}_t$ on $M$, push forward $\eta_t := \Phi_\# \tilde{\eta}_t$, apply Jensen's inequality (`ConvexOn.map_integral_le` for $u \mapsto -u^{1 - 1/N'}$ on $[0, \infty)$) on each cell $A_i$ (`S_{N'}(\Phi_\# \tilde{\eta}_t \mid m_Y) \le S_{N'}(\tilde{\eta}_t \mid m)`), and compare $\tau_{K, N'}^{(s)}(d_M(z_0, z_1)) \ge \tau_{K, N'}^{(s)}(\theta_{h_0}(y_i, y_j))$ via `distortionTau_mono_theta` ($K \ge 0$).
     - *Unified payoff*:
       - Setting $Y \subset M$ with restricted metric $d_Y = d_M|_Y$ and Voronoi radius $R$ gives $h_0 = 4 R + \varepsilon$ (or $4 R$ when $M$ is compact, hence $4 R + \varepsilon$ for all $\varepsilon > 0$), proving **`lem:G-hCDsKN`** and **`thm:pos-roughBS-3polyhedra`**!
       - Setting $M = S^N(c^*, \rho_0)$, $Y = V'$ equipped with $d_Y = d_{G'}^{\mathrm{path}}$, Voronoi radius $\le W$, and defect $\eta_P = \max_{u, v \in V'}(d_{G'}^{\mathrm{path}}(u, v) - d_S(u, v))$ gives $d_S(z_0, z_1) \ge d_S(u, v) - 2W \ge d_{G'}^{\mathrm{path}}(u, v) - (2W + \eta_P)$ and midpoint Wasserstein shift $\tilde{\delta}_0 = 4W + 2\eta_P$ (rescaled by $(1 + \eta_P / (\rho_0 \pi))$ under $d_S \le d_{G'}^{\mathrm{path}} \le d_S + \eta_P$), proving **Theorem 3 (`thm:LinearHirsch-BS`)** cleanly!
       - Setting $M = B \subset \mathbb{R}^{N-1}$ (compact Euclidean box containing $G'' = \Pi_S(G')$) and $Y = V(G)$ equipped with combinatorial graph metric $d_G$ gives bounded distortion $C_G$, proving **Lemmas 5 & 6 (`lem:3polytopal-graph-nonnegBS`, `lem:Npolytopal-graph-nonnegBS`)**!

3. **`RoughBonnetMyers.lean`**:
   - Prove **`thm_Bonciocat_BM`** (Bonciocat 2014 Cor. 4.5):
     ```lean
     theorem thm_Bonciocat_BM (X : TauCeti.MetricMeasureSpace)
         {h K N : ℝ} (hh : 0 < h) (hK : 0 < K) (hN : 1 ≤ N)
         (hCDs : RoughCDs X h K N) :
         Metric.diam (MeasureTheory.Measure.support X.volume) ≤
           Real.sqrt ((N - 1) / K) * Real.pi + h
     ```
   - *Proof blueprint*: Suppose $x_0, x_1 \in \mathrm{supp}(m)$ had $d(x_0, x_1) > \sqrt{(N-1)/K}\,\pi + h + 3\delta$ ($\delta > 0$). Take normalized uniform measures $\nu_0, \nu_1 \in \mathcal{P}_\infty(X)$ on bounded balls $B(x_0, \delta)$ and $B(x_1, \delta)$ ($0 < m(B(x_i, \delta)) < \infty$ by local finiteness + support membership). Every pair $(z_0, z_1) \in B(x_0, \delta) \times B(x_1, \delta)$ satisfies $\theta_h(z_0, z_1) = d(z_0, z_1) - h > \sqrt{(N-1)/K}\,\pi + \delta$.
     - If $N > 1$: pick $N' = N > 1$; by `TauCeti.distortionTau_eq_top_of_lt`, $\tau_{K, N}^{(1/2)}(\theta_h(z_0, z_1)) = \infty$, forcing $S_N(\eta_{1/2} \mid m) = -\infty$, contradicting `TauCeti.renyiEntropy_ne_bot` (where bounded support of $\eta_{1/2} \in \mathcal{P}_\infty(X)$ guarantees $m(\mathrm{supp}\,\eta_{1/2}) < \infty$!).
     - If $N = 1$: pick $N' = 1 + \varepsilon > 1$ small enough that $\sqrt{((1+\varepsilon)-1)/K}\,\pi < d(x_0, x_1) - h - 2\delta$, triggering the exact same `distortionTau_eq_top_of_lt` contradiction! (Note how `∀ N' ≥ N` in Def. 4 makes $N = 1$, where $\sqrt{(1-1)/K}\,\pi + h = h$, follow without a separate spherical differential equation!)

---

### `M2`: Convex Polytopes, Radial/Schlegel Projections & Metric-Combinatorial Geometry (`RoughRicciPolytopes/Polytopes/`)

1. **`SkeletonAndFaces.lean`**:
   - Prove every `P : ConvexPolytope N` is compact, convex, and satisfies `TauCeti.IsConvexPolyhedron P.carrier` (Weyl–Minkowski dual half-space representation of `convexHull ℝ ↑P.pts`, reusing `TauCeti.Analysis.Convex.Polyhedron.*` or proving dual facet hyperplanes directly).
   - Establish:
     - `P.carrier = convexHull ℝ (Set.range (Subtype.val : P.Vertex → Euc N))`,
     - `frontier P.carrier = ⋃ F ∈ P.facets, F.carrier` (`TauCeti.IsConvexPolyhedron.intrinsicFrontier_eq_iUnion_active`), where each facet $F$ is the convex hull of its incident vertices $V(F) \subseteq P.Vertex$ and misses every interior point $c \in \mathrm{interior}(P.carrier)$,
     - `P.oneSkeleton.Connected` for $N \ge 2$ (and `Fintype.card P.Vertex = 2` with $\Delta = 1$ for $N = 1$, where $P = [a, b] \subset \mathbb{R}^1$ with $a < b$).

2. **`RadialAndSchlegel.lean`**:
   - **Radial Projection Homeomorphism**: For any $c \in \mathrm{interior}(P.carrier)$ and $R > 0$, prove $\Pi_{c, R}(x) := c + R \frac{x - c}{\|x - c\|}$ restricts to a homeomorphism `radialBoundaryHomeomorph P c R : frontier P.carrier ≃ₜ Metric.sphere c R` whose inverse is parameterized explicitly via the Minkowski gauge `gauge (P.carrier -ᵥ {c})` (`Mathlib.Analysis.Convex.Gauge`).
   - **Spherical Projected $1$-Skeleton $G'$ & Schlegel Embedding (`lem_G_hyperplane_embedding`)**:
     - Prove each edge $e = \{u, v\}$ of $P$ (which lies in $\partial P$, hence misses $c$) projects under $\Pi_{c, R}$ to the unique shorter great-circle geodesic segment joining $\Pi_{c, R}(u)$ and $\Pi_{c, R}(v)$ on $S^{N-1}(c, R)$ (central angle $\theta_c(e) \in (0, \pi)$ since $c \in \mathrm{interior}(P)$ cannot lie on the segment $[u, v]$!), and distinct edges intersect only at shared endpoints because distinct boundary rays from $c$ meet $\partial P$ in at most one point.
     - **Dimension-Exact Schlegel Pole Guard (`3 ≤ N` vs. `N = 2`)**: For $N \ge 3$, $\dim S^{N-1} = N - 1 \ge 2 > 1 = \dim G'$ (a finite union of $1$-dimensional great-circle arcs), so $S^{N-1}(c, R) \setminus G'$ is dense and nonempty (provable via Hausdorff measure or `TauCeti.exists_continuous_injective_subset_image_ball`); choosing $p_N \in S^{N-1}(c, R) \setminus G'$ gives a topological non-crossing Schlegel embedding $\Pi_S \circ \Pi_{c, R} : G' \hookrightarrow \mathbb{R}^{N-1}$ (`lem_G_hyperplane_embedding` guarded by `3 ≤ N`). At $N = 2$, $P \subset \mathbb{R}^2$ is a convex $k$-gon ($k \ge 3$) whose projected boundary is the entire circle $G' = S^1(c, R)$ (so $S^1 \setminus G' = \emptyset$ and $C_k$ cannot embed injectively as a $1$-complex in $\mathbb{R}^1$), while `lem_nPolytopal_graph_nonnegBS` still holds for **all $N \ge 2$** by coupling $V(C_k)$ directly with a compact interval $B \subset \mathbb{R}^1$ satisfying $CD(0, 1)$!
   - **Shortest-Path Spherical Graph Metric & `lem_comb_vs_met_diam`**:
     - Define $d_{G'}^{\mathrm{path}}(u, v)$ as the infimum (attained minimum, since $G$ is finite!) of spherical edge-length sums $\sum_{k} d_S(v_k, v_{k+1})$ over walks in `P.oneSkeleton` from $u$ to $v$.
     - Prove `(V', d_{G'}^{\mathrm{path}})` is a `MetricSpace`, `d_S(u, v) ≤ d_{G'}^{\mathrm{path}}(u, v)`, and **`lem_comb_vs_met_diam`**: if $\ell := \min_{e \in E} \mathrm{length}_{S}(e) > 0$, then $\ell \cdot \Delta \le \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$ (every shortest spherical-path walk between combinatorially antipodal vertices $u, v$ with $d_G(u, v) = \Delta$ has at least $\Delta$ edges, each of length $\ge \ell$).
   - **Optimal Center $c^*$ & 4-Line Cauchy–Schwarz Facet Circumradius Bound (`Theorem 3` Geometry)**:
     - For an $(N+1)$-polytope $P \subset \mathbb{R}^{N+1}$ ($N \ge 1$), define $\varepsilon_0 = \frac{1}{2} \sup\{r > 0 \mid \exists c,\, \overline{B}(c, r) \subseteq P\} > 0$ (`inradius / 2`), prove $P_{\varepsilon_0} := \{c \in P \mid \mathrm{dist}(c, P^c) \ge \varepsilon_0\}$ is compact and nonempty, and prove $c \mapsto \min_{e \in E} \theta_c(e)$ is continuous and strictly positive on $P_{\varepsilon_0}$, attaining its maximum $\theta^* \in (0, \pi)$ at $c^* \in P_{\varepsilon_0}$ with $\rho_0 := (\theta^*)^{-1} > 0$ so every projected edge on $S^N(c^*, \rho_0)$ has length $\rho_0 \theta_{c^*}(e) \ge 1$.
     - Prove **`voronoiRadius_le_maxFacetCircumradius`** ($\sup_{x \in A_j} d_S(x_j, x) \le W$):
       - *4-line proof*: Every facet $F$ lies in an open half-space $\{y \mid \langle n_F, y - c^* \rangle > 0\}$, so its radial projection $\Pi(F) \subset S^N(c^*, \rho_0)$ is compact inside an open hemisphere; thus its spherical circumradius $W_F := \inf_{z \in S^N(c^*, \rho_0)} \max_{v \in V(F)} d_S(z, \Pi(v))$ is attained at $z_F$ with $W_F < \frac{\pi}{2}\rho_0$, so $c := \cos(W_F / \rho_0) > 0$ and $\langle u_{z_F}, u_v \rangle \ge c$ for all $v \in V(F)$ (unit vectors $u_x := (x - c^*)/\rho_0$). Any $x \in \Pi(F)$ has $u_x = y / \|y\|$ for $y = \sum_{v \in V(F)} \alpha_v u_v$ ($\alpha_v \ge 0, \sum \alpha_v = 1$). Then $\|y\| \ge \langle u_{z_F}, y \rangle = \sum_v \alpha_v \langle u_{z_F}, u_v \rangle \ge c > 0$, hence $\sum_v \alpha_v \langle u_x, u_v \rangle = \langle u_x, y \rangle = \|y\| \ge c$, so at least one $v \in V(F)$ satisfies $\langle u_x, u_v \rangle \ge c$, i.e. $d_S(x, \Pi(v)) \le W_F \le W := \max_F W_F$!
   - **Remark 7 (`rem_transversal_strip_sturmEDist_ge`)**:
     - Construct an explicit transversal strip subdivision family on the boundary of the unit square/cube and prove $\mathbb{D}((P_h, d_G, m_h), (\partial P, d, \mathcal{H}_{N-1})) \ge \ell_T > 0$ uniformly in $h$, formally witnessing why naive edge-subdivision strip measures fail Sturm $\mathbb{D}$-convergence.

---

### `M3`: Unconditional Pillar S — Synthetic $CD((N-1)/r^2, N)$ & $CD((N-1)/r^2, \infty)$ on Round Spheres (`RoughRicciPolytopes/SphereCD/`)

Headline theorems MUST NOT assume `[CurvatureDimension (Sphere N r) ...]` as an axiom or typeclass hypothesis. Prove both theorems unconditionally:

1. **`SphericalMetricMeasure.lean`**:
   - Define `SphereMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) : TauCeti.MetricMeasureSpace` on `Metric.sphere c r` with:
     - intrinsic distance $d_S(x, y) := r \cdot \mathrm{arccos}\,\langle \frac{x - c}{r}, \frac{y - c}{r} \rangle$ (clamped to $[-1, 1]$ so triangle inequality and `MetricSpace` hold cleanly; prove equality with `TauCeti.Manifold.riemannianEDist` on `sphereRoundMetricOfRadius`),
     - standard round spherical measure (`Measure.toSphere` / `TauCeti.roundSphereVolume`, proved `IsFiniteMeasure`, `IsOpenPosMeasure`, and invariant under `LinearIsometryEquiv`).
   - Prove **Homothetic Scaling of `CurvatureDimension` & `CurvatureDimensionInfinity`** (adapting `rcd-entropy-degree-rigidity`'s `homothetic_normalization`): if `SphereMMS N 0 1` satisfies $CD(K, N)$, then `SphereMMS N c r` satisfies $CD(K / r^2, N)$ and $CD(K / r^2, \infty)$.

2. **`CircleCD.lean` ($N = 1$, $K = 0$)**:
   - Prove `CurvatureDimension (SphereMMS 1 0 1) 0 1` directly: for $\nu_0, \nu_1 \in \mathcal{P}^{\mathrm{ac}}(S^1)$, unroll $S^1 \cong \mathbb{R} / 2\pi\mathbb{Z}$ across a point of zero/minimal transport flux (or push forward the monotone optimal rearrangement on $[-\pi, \pi)$ realizing $W_2$ on $S^1$), where arcwise convexity of $r \mapsto -r^{1 - 1/N'}$ (`TauCeti.dynamicCurvatureDimension_of_nonpos_of_finrank_le` on $\mathbb{R}^1$) immediately yields $S_{N'}(\eta_t \mid m) \le (1-t) S_{N'}(\nu_0 \mid m) + t S_{N'}(\nu_1 \mid m)$ ($\tau_{0, N'}^{(s)}(\theta) = s$).

3. **`McCannSphereCD.lean` ($N \ge 2$, $K = N - 1$)**:
   - Prove **`unitSphere_curvatureDimension`** (`CurvatureDimension (SphereMMS N 0 1) (N - 1) N` for $N \ge 2$) via **McCann (2001, *GAFA* 11, Thms. 8–10 & Lemma 10)** + **Cordero-Erausquin–McCann–Schmuckenschläger (2001)** directly in ambient Euclidean coordinates, leveraging `TauCeti`:
     1. *Kantorovich Duality & $c$-Concave Potential*: Apply `TauCeti.isLUB_kantorovichDualValue_continuous` (`Duality/Compact.lean`) on compact $S^N$ with cost $c(x, y) = \frac{1}{2} d_S(x, y)^2$ to obtain a $c$-concave maximizer $\varphi : S^N \to \mathbb{R}$ ($\varphi = \psi^c$).
     2. *Lipschitz Regularity & Antipodal Cut-Locus Exclusion*: Because $d_S^2 / 2$ is Lipschitz on compact $S^N \times S^N$, $\varphi$ is Lipschitz (`Rademacher` differentiable a.e.). By McCann (2001, Lemma 10), at any point $x_0$ where $\varphi$ is differentiable, $-x_0$ cannot lie in the $c$-superdifferential $\partial^c \varphi(x_0)$ (since $y \mapsto \frac{1}{2} d_S(x_0, y)^2$ has an upward conical singularity of slope $-\pi$ in every direction away from $-x_0$, violating superdifferentiability of smooth/differentiable $\varphi$ at $x_0$!). Hence $\nu_0$-a.e. $x$ has unique optimal target $T_1(x) = \exp_x(-\nabla \varphi(x)) \neq -x$ with $\theta(x) := \|\nabla \varphi(x)\| = d_S(x, T_1(x)) \in [0, \pi)$ (`TauCeti.coe_riemannianExp_sphere`: $T_t(x) = \cos(t\theta(x)) x - \frac{\sin(t\theta(x))}{\theta(x)} \nabla \varphi(x)$).
     3. *Alexandrov Second Derivatives & Spherical Jacobian Concavity*: Pull $\varphi$ into stereographic charts (`Mathlib.Geometry.Manifold.Instances.Sphere`), apply `TauCeti.ae_existsUnique_isPositive_isLittleO` (`Analysis/Convex/Alexandrov.lean`) to obtain the symmetric Alexandrov Hessian $H(x)$ $\nu_0$-a.e. with $I - \mathrm{Hess}_x(c(\cdot, T_1(x))) \succeq 0$ causing $T_t$ to be injective on the full-measure Alexandrov locus. Differentiating $T_t(x) = \cos(t\theta) x + \sin(t\theta) u$ orthogonally along $\mathbb{R} u \oplus u^\perp$ decomposes $dT_t(x)$ into radial stretch $1 - t \alpha_1$ along $u$ and spherical Jacobi block $\frac{\sin(t\theta)}{\theta} ((1 - t \cot\theta \cdot \theta)\dots)$ on $u^\perp$, whose eigenvalues satisfy 1D sine-ratio concavity, yielding via `MinkowskiDeterminant` / AM-GM on positive-definite matrices:
        $$(\det dT_t(x))^{1/N} \ge \tau_{N-1, N}^{(1-t)}(\theta(x)) + \tau_{N-1, N}^{(t)}(\theta(x))\,(\det dT_1(x))^{1/N} \quad \text{for } \nu_0\text{-a.e. } x.$$
     4. *Change-of-Variables to Rényi Entropy*: Apply `TauCeti`'s Jacobian area formula (`MeasureTheory/Integral/AreaFormula/Basic.lean`) on the full-measure injective Alexandrov set (handling any singular part of $\eta_t$ by monotonicity of $S_{N'}$ when dropping singular mass, since $-(\rho_{\mathrm{ac}})^{1 - 1/N'}$ integrates only the absolutely continuous part — or approximate $\nu_0, \nu_1$ by smooth strictly positive densities if needed and pass to the limit) plus Hölder/Jensen for $N' \ge N$ (`distortionTau` monotonicity in dimension).
   - Deduce **`sphere_curvatureDimension`** for all $N \ge 1, r > 0$ (`CD((N-1)/r^2, N)`) and **`sphere_curvatureDimensionInfinity`** (`CD((N-1)/r^2, \infty)`) via `TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy`.

---

### `M4`: Unconditional Pillar K — Steinitz's Theorem & Canonical $3$-Polytope Midsphere Theorem (`RoughRicciPolytopes/Midsphere3/`)

Both `thm:Steinitz` and the Canonical $3$-Polytope Midsphere Theorem (Ziegler *Lectures on Polytopes* Thm. 4.13 / Brightwell–Scheinerman 1993 / Bobenko–Springborn 2004 / Springborn 2005) MUST be proved unconditionally:

1. **`PlanarThreeConnected.lean`**:
   - Define abstract finite 3-connected graphs (`SimpleGraph.IsThreeConnected G`: `Fintype.card V ≥ 4` and removing any $\le 2$ vertices leaves a connected graph) and combinatorial planar maps / polygonal disk decompositions (`PlanarPolyhedralMap`, bridging `TauCeti.Combinatorics.PolygonalComplex.TriangulatedDisc` where convenient: cyclic half-edge rotation system with Euler characteristic $|V| - |E| + |F| = 2$, simple face cycles of length $\ge 3$, and every two vertices/faces sharing at most one edge in 3-connected maps).
   - Prove the **Easy Direction of Steinitz**: for every `P : ConvexPolytope 3`, `P.oneSkeleton` is planar (via `lem_G_hyperplane_embedding` at $N = 3$) and $3$-connected (Balinski's theorem in $\mathbb{R}^3$: given $u, v \notin \{w_1, w_2\}$, project along or generic to the line $\mathrm{aff}\{w_1, w_2\}$ so extreme linear-functional paths avoid $\{w_1, w_2\}$), and its vertex-edge-facet incidence lattice forms a 3-connected `PlanarPolyhedralMap` with $|V| - |E| + |F| = 2$.

2. **`VariationalCirclePacking.lean` (Bobenko–Springborn / Brightwell–Scheinerman Variational Principle)**:
   - Given any 3-connected `PlanarPolyhedralMap` $M = (V, E, F)$ with distinguished outer face $f_\infty \in F$, construct an **orthogonal primal-dual Euclidean circle representation** via unconstrained strictly convex optimization:
     1. Fix outer log-radius $u_{f_\infty} = 0$ and define on $u \in \mathbb{R}^{(V \sqcup (F \setminus \{f_\infty\}))}$ the $C^\infty$ Bobenko–Springborn functional built from the Milnor/Lobachevsky primitive
        $$\Lambda(t) := \int_0^t 2\arctan(e^s)\,ds, \qquad \Lambda'(t) = 2\arctan(e^t) \in (0, \pi), \qquad \Lambda''(t) = \frac{1}{\cosh t} > 0.$$
        Each flag $(v, e, f)$ represents two congruent right triangles of primal radius $r_v = e^{u_v}$ and dual radius $r_f = e^{u_f}$, contributing primal angle $2\arctan(e^{u_f - u_v})$ at $v$ and dual angle $2\arctan(e^{u_v - u_f}) = \pi - 2\arctan(e^{u_f - u_v})$ at $f$. Define
        $$\mathcal{E}(u) := \sum_{(v, f) \in \mathrm{Flags}} \Big[\Lambda(u_f - u_v) + (\pi - 2\arctan 1)(u_v)\Big] \quad \text{(adjusted so } \frac{\partial \mathcal{E}}{\partial u_v} = 2\pi - \sum_{f \sim v} 2\arctan(e^{u_f - u_v}),\; \frac{\partial \mathcal{E}}{\partial u_f} = 2\pi - \sum_{v \sim f} 2\arctan(e^{u_v - u_f})\text{)}.$$
     2. *Strict Convexity & Coercivity*: The Hessian $D^2 \mathcal{E}(u)$ is the positive-weighted graph Laplacian on the connected bipartite vertex-face incidence graph $B(M)$ with grounded node $u_{f_\infty} = 0$, hence **strictly positive definite** everywhere! Prove **coercivity** ($\mathcal{E}(u) \to +\infty$ as $\|u\| \to \infty$) from 3-connectivity + Euler's formula $|V| - |E| + |F| = 2$ (Brightwell–Scheinerman 1993, Lemma 3.2 / Ziegler Ch. 4: any cut separating diverging log-radii from bounded ones violates the angle-sum capacity inequality $2\pi(|S_V| + |S_F|) > \pi |\mathrm{Flags}(S_V, S_F^c)|$).
     3. *Global Non-Overlapping Development*: At the unique critical point $\nabla \mathcal{E}(u^*) = 0$, interior angle sums around every $v \in V$ and $f \in F \setminus \{f_\infty\}$ equal $2\pi$ (and around $f_\infty$ equal $(deg(f_\infty) - 2)\pi$ as exterior polygon angles). Develop the Euclidean right-kite complex across the simply connected topological disk $D = S^2 \setminus \mathrm{int}(f_\infty)$: zero local curvature gives trivial monodromy, local angle sums $2\pi$ give a local homeomorphism at every interior vertex/face center, and boundary winding number $1$ around the convex outer polygon $\partial D$ implies (via covering-space / degree-1 proper local homeomorphism on a convex polygon) a **global embedding** into $\mathbb{R}^2$!

3. **`PolarMidsphereAndBalancing.lean`**:
   - Lift the primal-dual orthogonal circle pattern in $\mathbb{R}^2$ via inverse stereographic projection (`stereographic'`) to orthogonal spherical caps on $S^2(0, 1)$, where primal and dual circles meet orthogonally at one tangency point $\hat{p}_e \in S^2(0, 1)$ per edge $e \in E$.
   - Apply **Springborn's (2005) Strictly Convex Möbius Centroid-Balancing Theorem**: minimize the strictly convex coercive potential $\Psi(w) := -\sum_{e \in E} \log\big(\frac{1 - \|w\|^2}{\|w - \hat{p}_e\|^2}\big)$ (equivalently Klein-ball hyperbolic barycenter potential $-\frac{1}{2}\sum_{e \in E} \log(1 - \langle w, \hat{p}_e \rangle_{\mathrm{lor}})$ on $\{w \in \mathbb{R}^3 \mid \|w\| < 1\}$, coercive because 3-connectivity prevents $\ge |E|/2$ edge tangency points from concentrating at one point on $S^2$ since every vertex degree $\ge 3 \implies |E| \ge 3$ and no point lies on $> 2$ mutually tangent caps!). Applying the hyperbolic isometry / Möbius map of $S^2$ moving the unique minimizer $w^*$ to $0$ yields balanced tangency points $p_e \in S^2(0, 1)$ with $\sum_{e \in E} p_e = 0$.
   - Apply spherical polar duality (`Mathlib.Geometry.Euclidean.Sphere.PolePolar`: each primal cap boundary circle lies in a plane $\langle n_v, x \rangle = d_v \in (-1, 1)$ missing $0$ after ensuring $0$ lies strictly inside the intersection of dual half-spaces via balanced tangency points $\sum p_e = 0$!) so dual facet planes $\{x \in \mathbb{R}^3 \mid \langle z_f, x \rangle \le 1\}$ ($z_f = n_f / d_f$ outside $S^2$) carve out a compact full-dimensional `P_can : ConvexPolytope 3` with:
     1. Combinatorial isomorphism `P_can.oneSkeleton ≃g G` (completing **`thm_Steinitz`** unconditionally!), and
     2. Every edge line of `P_can` tangent to $S^2(0, 1)$ (or scaled $S^2(0, r_{\mathrm{mid}})$ for any $r_{\mathrm{mid}} > 0$) at $p_e$ with $\frac{1}{|E|}\sum_{e \in E} p_e = 0$, completing **`exists_canonicalMidsphere3`** unconditionally!
   - Also provide explicit closed-form `CanonicalMidsphere3` instances in `PlatonicWitnesses.lean` for the **Cube `[-1, 1]^3`** ($r_{\mathrm{mid}} = \sqrt{2}$, $8$ vertices, $12$ edges, $\Delta = 3$), **Regular Tetrahedron**, and **Regular Octahedron**.

---

### `M5`: Non-Negative & Positive Polytopal Curvature Lemmas (`RoughRicciPolytopes/Curvature/`)

1. **`NonnegPolytopalGraphs.lean`**:
   - Prove **`lem_threePolytopal_graph_nonnegBS`** (`lem:3polytopal-graph-nonnegBS`) and **`lem_nPolytopal_graph_nonnegBS`** (`lem:Npolytopal-graph-nonnegBS`): for any $N \ge 2$ and `P : ConvexPolytope N`, equip $V(G)$ with combinatorial shortest-path distance $d_G$ and positive Voronoi box weights $m_h$ inherited from a compact Euclidean box $B \subset \mathbb{R}^{N-1}$ containing the Schlegel embedding $G'' = \Pi_S(\Pi_R(G))$ (using `TauCeti.dynamicCurvatureDimension_of_nonpos_of_finrank_le` for $CD(0, N-1)$ on $B$ + `roughCD_of_metricCoupling_partition`). Conclude there exists an explicit geometric distortion constant $C_G > 0$ (built directly from the bi-Lipschitz / additive distortion between $d_G$ and Euclidean distance on $G'' \subset B$) such that $(V, d_G, m_h)$ satisfies $C_G\text{-}CD^s(0, N - 1)$ and $\mathrm{RoughCurv}(V, d_G, m_h, h, 0)$ for all $h > C_G$.
   - **Anti-Facade Rule**: Never prove `lem_nPolytopal_graph_nonnegBS` via trivial linear measure mixing $\eta_t = (1-t)\nu_0 + t\nu_1$ with $C_G = 2\mathrm{diam}(G)$! Gate G4 (`#audit_wiring`) verifies that `lem_threePolytopal_graph_nonnegBS` and `lem_nPolytopal_graph_nonnegBS` transitively depend on `schlegelEmbedding` (for $N \ge 3$) and `TauCeti.dynamicCurvatureDimension_of_nonpos_of_finrank_le`.

2. **`SphericalSkeletonAndFacets.lean`**:
   - Prove **`lem_G_hCDsKN`** (`lem:G-hCDsKN`): for any `P : ConvexPolytope (N + 1)` ($N \ge 1$), interior point $p_0 \in \mathrm{interior}(P)$, projected vertices $V' \subset S^N(p_0, 1)$ equipped with restricted spherical metric $d_S$ and Voronoi weights $m_h$ of max cell radius $R_0$, and any $\varepsilon > 0$, $(V', d_S, m_h)$ satisfies weak $(4R_0 + \varepsilon)\text{-}CD(N - 1, N)$ and strong $h'\text{-}CD^s(N - 1, N)$ with $h' = \sqrt{2 D (4R_0 + \varepsilon)} \le \sqrt{2\pi(4R_0 + \varepsilon)}$ ($D = \mathrm{diam}(V', d_S) \le \pi$).
   - Prove **`lem_consistent_scale`** and **`prop_polytope_facet_positive_roughRicci`** (§2.4): for $N \ge 3$ and `P : ConvexPolytope N` ($0 \in \mathrm{interior}(P)$), radial projection of facet centroids $\{x_i\}_{i=1}^k \subset S^{N-1}$ with Voronoi cell radius $R_0 := \max_i \sup_{y \in A_i} d_{S^{N-1}}(x_i, y) < \pi$ satisfies $4R_0 < 4\pi$ and, via `sphere_curvatureDimensionInfinity` ($CD(N-2, \infty)$ on $S^{N-1}$) + `thm_BS_Stability`, satisfies `RoughCurv 𝒟_P h (N - 2)` with strictly positive curvature $N - 2 > 0$ for all $h \ge 4 R_0$.

---

### `M6`: Headline Theorems & Remarks (`RoughRicciPolytopes/Main.lean`)

Export all headline results in `RoughRicciPolytopes/Main.lean` with clean docstrings and **zero** conditional geometric typeclass binders:

1. **Theorem 1 (`thm_pos_roughBS_3polyhedra`, `thm:pos-roughBS-3polyhedra`)**:
   - Given any $3$-polytopal graph $G$ (or `P : ConvexPolytope 3`), construct its canonical midsphere representation `C : CanonicalMidsphere3 P` on $S^2(0, r_{\mathrm{mid}})$ ($r_{\mathrm{mid}} > 0$), radial vertex projection $V' \subset S^2(0, r_{\mathrm{mid}})$, Voronoi weights $m_h$ (`supp m_h = V'`), and max spherical Voronoi radius $r_{\max} > 0$. For every $\varepsilon > 0$, setting $h_0 := 4 r_{\max} + \varepsilon$ and $h := \sqrt{2\pi r_{\mathrm{mid}}(4 r_{\max} + \varepsilon)}$, prove:
     ```lean
     RoughCD (canonicalSkeletonSphereSpace C) h₀ (1 / C.r_mid ^ 2) 2 ∧
     RoughCDs (canonicalSkeletonSphereSpace C) h (1 / C.r_mid ^ 2) 2
     ```

2. **Corollary 2 (`cor_BM_roughBS_diam_bd` & `cor_BM_roughBS_diam_bd_sharp`, `cor:BM-roughBS-diam-bd`)**:
   - Combining `thm_pos_roughBS_3polyhedra`, full support `supp m_h = V'`, and `thm_Bonciocat_BM` ($N = 2, K = 1/r_{\mathrm{mid}}^2 > 0 \implies \sqrt{(2-1)/K}\,\pi = r_{\mathrm{mid}}\pi$), prove for all $\varepsilon > 0$:
     $$\mathrm{diam}(V', d_S) \le r_{\mathrm{mid}}\pi + \sqrt{2\pi r_{\mathrm{mid}}(4 r_{\max} + \varepsilon)},$$
     and pass to the $\varepsilon \downarrow 0$ limit (`cor_BM_roughBS_diam_bd_sharp`):
     $$\mathrm{diam}(V', d_S) \le r_{\mathrm{mid}}\pi + \sqrt{8\pi r_{\mathrm{mid}} r_{\max}}.$$

3. **Theorem 3 (`thm_LinearHirsch_BS` & `thm_LinearHirsch_BS_curvatureForm`, `thm:LinearHirsch-BS`)**:
   - **All dimensions $N \ge 1$ (`thm_LinearHirsch_BS`)**: For every `P : ConvexPolytope (N + 1)` with `1 ≤ N`, optimal interior center $c^* \in P_{\varepsilon_0}$, $\rho_0 = (\min_{e \in E} \theta_{c^*}(e))^{-1} > 0$, spherical path defect $\eta_P = \max_{u, v \in V'}(d_{G'}^{\mathrm{path}}(u, v) - d_S(u, v)) \ge 0$, max projected facet spherical circumradius $W > 0$, $\tilde{\delta}_0 = 4W + 2\eta_P$, $\delta_0 = (1 + \frac{\eta_P}{\rho_0 \pi})(4W + 2\eta_P)$, and $\delta = \sqrt{2\rho_0\pi\delta_0}$:
     - Prove $(V', d_{G'}^{\mathrm{path}}, m_h)$ satisfies strong $\delta\text{-}CD^s((N - 1)/\rho_0^2, N)$ (with $\varepsilon > 0$ absorbed by compactness / $\varepsilon \downarrow 0$ in `thm_Bonciocat_BM`).
     - Prove **`(P.combDiam : ℝ) ≤ ρ₀ * Real.pi + δ`** for **all $N \ge 1$**:
       - For $N \ge 2$: $K = (N - 1)/\rho_0^2 > 0$, so `thm_Bonciocat_BM` + `supp m_h = V'` + `lem_comb_vs_met_diam` ($\ell \ge 1$) yields $\Delta \le \mathrm{diam}(V', d_{G'}^{\mathrm{path}}) \le \sqrt{(N-1)/K}\,\pi + \delta = \rho_0\pi + \delta$.
       - For $N = 1$: $P \subset \mathbb{R}^2$ is a convex polygon whose projected boundary $G'$ *is* $S^1(c^*, \rho_0)$, so every shorter circular arc between vertices $u, v \in V'$ is realized by one of the two boundary walks in $G'$, giving $d_{G'}^{\mathrm{path}}(u, v) = d_{S^1}(u, v) \le \rho_0\pi \le \rho_0\pi + \delta$ directly!
   - **Strictly positive curvature rewriting for $N \ge 2$ (`thm_LinearHirsch_BS_curvatureForm`)**: Guarding `2 ≤ N` (so $K := (N - 1) / \rho_0^2 > 0$ avoids $0/0$ at $N = 1$), prove:
     $$(P.\mathrm{combDiam} : \mathbb{R}) \le \sqrt{\frac{N - 1}{K}}\,\pi + \sqrt{2\pi\delta_0}\left(\frac{N - 1}{K}\right)^{1/4}.$$

4. **Remarks 11, 12, 13 (`Main.lean`)**:
   - **Remark 11 (`rem_cube_sphericalDiam_lt_combDiam`)**: On the standard $3$-cube $P = [-1, 1]^3$ centered at $c = 0$, prove $\theta_0(e) = \arccos(1/3)$, $\rho_0 = (\arccos(1/3))^{-1}$, $\mathrm{diam}(V', d_S) = \pi / \arccos(1/3) < 3 = P.\mathrm{combDiam}$, whereas $\mathrm{diam}(V', d_{G'}^{\mathrm{path}}) = 3$, formally proving why $d_{G'}^{\mathrm{path}}$ is indispensable in Theorem 3!
   - **Remark 12 (`rem_LinearHirsch_multiplicativeStretch`)**: With multiplicative $1$-skeleton stretch $\lambda_P := \max_{u \neq v \in V'} \frac{d_{G'}^{\mathrm{path}}(u, v)}{d_S(u, v)} \ge 1$, prove $\Delta \le \lambda_P(\rho_0\pi + \sqrt{8\rho_0\pi W})$.
   - **Remark 13 (`rem_asymptotic_scaling`)**: Formalize the exact algebraic scaling identities showing that under $K = \Theta(N), \delta_0 = \Theta(1)$ (unit sphere), $\sqrt{(N-1)/K}\,\pi + \sqrt{2\pi\delta_0}((N-1)/K)^{1/4} = \Theta(1)$, under $K = \Theta(1)$ (fixed sectional curvature) it scales as $\Theta(\sqrt{N})$, and under $K = \Theta(N^2), \delta_0 = \Theta(N^{-1/2})$ (unit-diameter sphere) it scales as $\Theta(N^{-1/2})$.

---

### `M7`: Adversarial Checks, `100%` Green Blueprint & `5+1`-Page Executive Report (`Checks/`, `blueprint/`, `report/`)

1. **`Checks/GeoTransportChecks.lean` & `Checks/PolytopeChecks.lean`**: Implement all anti-vacuity and concrete evaluation witnesses listed in Gate G5 (§4).
2. **`blueprint/` (`leanblueprint` + `leanblueprint-dep-graph` skill)**:
   - Populate `blueprint/src/content.tex` mirroring `RoughRicciPolytopal-Nov26.tex` with `\lean{...}`, `\leanok`, and `\uses{...}` tags on every definition, lemma, proposition, theorem, and corollary.
   - Run `build_dep_graph.py full --pdf-out report/blueprint_dep_graph.pdf --require-all-green` and `verify_blueprint.py audit --require-all-green` (`100%` `#1CAC78` proved theorems / `#B0ECA3` definitions, `0` unproved `#A3D6FF` nodes, `0` unresolved `\uses`).
3. **`report/final_executive_report.tex` (`lean-executive-report` skill)**:
   - Compile a `<= 5`-page main-text + `1`-page portrait blueprint-DAG appendix PDF (`<= 6` pages total, `0 Overfull \hbox`) documenting kernel/axiom metrics, exact reuse from `TauCeti v4.36.0`, unconditional proofs of Pillar S and Pillar K, semantic alignment with `RoughRicciPolytopal-Nov26.tex` (including the $N=1$ vs $N \ge 2$ Theorem 3 guard and Cube $d_S < \Delta$ separation), and multi-agent audit verification.

---

## §3. Swarm Roster, Exclusive Worktree Ownership & 24 GB Unified RAM / `gemma4:12B` Guardrails

### 3.1 Non-Negotiable Hardware & Local-Model Rules (`.agents/rules/lean-integrity.md`)

- **Build Command**: Always run `LEAN_NUM_THREADS=2 lake build --wfail` (Lake 5.0.0 has no `-j` flag).
- **Pre-Flight Check Before Every `lake` / Lean Invocation**:
  ```bash
  python3 tools/workflow_control.py check-pause && sysctl vm.swapusage && (ollama ps || true)
  ```
  Halt immediately and notify `@coordinator` if `vm.swapusage used >= 10240M`.
- **Single Active Frontier Lean Slot (24 GB Unified RAM Anti-Swap)**:
  - Keep at most **1 active frontier Lean worker** + **1 `gemma4:12B` daemon check slot** (`tools/gemma_loop.py`, locked to `num_ctx=4096`, `max_prompt_chars=4000`, `keep_alive=0`, `OLLAMA_NUM_PARALLEL=1`, `temperature=1.0`, `top_p=0.95`, `top_k=64`, `think=false`) running concurrently. All other swarm members MUST remain parked (`waiting`) until `@coordinator` schedules their wave.
- **Tiered Model Routing & 5-Retry Escalation Rule**:
  - Tag discrete/algebraic helpers (`SimpleGraph` walk/diameter inequalities, finite Voronoi tie-breaking set algebra, `roughTheta` case splits, `IsStrongRoughIntermediate` polynomial inequalities, finite sum rearrangements, Euler-formula counting lemmas) with `-- tier: T0` and route through `tools/gemma_loop.py` first (`python3 tools/check_gemma_provenance.py` enforces Gate G8).
  - Keep `Interfaces.lean`, `SphereCD/McCannSphereCD.lean`, `Midsphere3/VariationalCirclePacking.lean`, `Main.lean`, and both Verifiers on **Gemini 4 Carbon**.
  - **5-Retry Rule**: Escalate any subgoal failing `>5` `lean_multi_attempt` or `gemma4:12B` tactic cycles immediately to **Gemini 4 Carbon**.
- **Worktree Isolation**: Spawn author workers with `workspace: "share"` and verifiers with `workspace: "inherit"`. Merge `--no-ff` onto `main` only after verifier sign-off.

### 3.2 Swarm Roster & Exclusive File Boundaries

| Roster Name | Role | Exclusive Owned Module Boundary | Milestone |
|---|---|---|---|
| `@coordinator` | Swarm Coordinator & Integrator | `lakefile.toml`, `RoughRicciPolytopes/Interfaces.lean` (`M0`), `RoughRicciPolytopes.lean`, merges on `main`, `blueprint/`, `report/`, `AUDIT.md`, `README.md` | `M0`, `M7` |
| `@worker-transport` | Rough Optimal Transport Author (`workspace: "share"`) | `RoughRicciPolytopes/RoughTransport/{PerturbedWasserstein,DiscretizationStability,RoughBonnetMyers}.lean` | `M1` |
| `@worker-polytope` | Convex Polytope & Schlegel Author (`workspace: "share"`) | `RoughRicciPolytopes/Polytopes/{SkeletonAndFaces,RadialAndSchlegel}.lean` | `M2` |
| `@worker-sphere-cd` | Spherical Optimal Transport Author (`workspace: "share"`) | `RoughRicciPolytopes/SphereCD/{SphericalMetricMeasure,CircleCD,McCannSphereCD}.lean` | `M3` (Pillar S) |
| `@worker-midsphere` | Circle Packing & Midsphere Author (`workspace: "share"`) | `RoughRicciPolytopes/Midsphere3/{PlanarThreeConnected,VariationalCirclePacking,PolarMidsphereAndBalancing,PlatonicWitnesses}.lean` | `M4` (Pillar K) |
| `@worker-main` | Polytopal Curvature & Main Assembly Author (`workspace: "share"`) | `RoughRicciPolytopes/Curvature/{NonnegPolytopalGraphs,SphericalSkeletonAndFacets}.lean`, `RoughRicciPolytopes/Main.lean`, `Checks/{GeoTransportChecks,PolytopeChecks}.lean` | `M5`, `M6`, `M7` (`Checks`) |
| `@verifier-transport` | Adversarial Metric-Measure Verifier (`workspace: "inherit"`) | Read-only + scratch refutation tests on `RoughTransport/`, `SphereCD/`, `GeoTransportChecks.lean` | Audits `M1`, `M3`, `M6` |
| `@verifier-geom` | Adversarial Polytope & Kernel Verifier (`workspace: "inherit"`) | Read-only + scratch refutation tests on `Polytopes/`, `Midsphere3/`, `Curvature/`, `Main.lean`, `leanchecker`, `#audit_wiring` | Audits `M2`, `M4`, `M5`, `M6`, `M7` |

### 3.3 Sequential-Slot Execution Waves (Zero Merge Conflicts, Zero Swap Contention)

```
Wave 0 (M0 — Repo Bootstrap, TauCeti v4.36.0 Cache & Interfaces.lean Freeze, ~350 LOC)
  Active slot: @coordinator
  Gate: `lake exe cache get && LEAN_NUM_THREADS=2 lake build --wfail` passes cleanly on `M0`.
        │
        ▼
Wave 1 (M1 — Perturbed Wasserstein, Metric-Coupling Rényi Stability & Rough Bonnet–Myers, ~900 LOC)
  Active slot: @worker-transport (+ gemma4:12B on T0 algebraic/partition lemmas)
  Gate: @verifier-transport verifies `thm_BS_Stability`, `roughCD_of_metricCoupling_partition`,
        `thm_Bonciocat_BM` (including N=1 & P_∞ bounded-support check) -> Merge to `main`.
        │
        ▼
Wave 2 (M2 — Convex Polytope Faces, Radial/Schlegel Projection & Facet Circumradius Bound, ~1,000 LOC)
  Active slot: @worker-polytope (+ gemma4:12B on T0 SimpleGraph walk/diameter & Voronoi lemmas)
  Gate: @verifier-geom verifies `lem_G_hyperplane_embedding`, `lem_comb_vs_met_diam`, optimal c*,
        `voronoiRadius_le_maxFacetCircumradius`, and Remark 7 strip lower bound -> Merge to `main`.
        │
        ▼
Wave 3 (M3 — Pillar S: Unconditional Sphere CD((N-1)/r^2, N) & CD((N-1)/r^2, ∞), ~1,300 LOC)
  Active slot: @worker-sphere-cd
  Gate: @verifier-transport verifies homothetic scaling, S^1 CD(0,1), McCann S^N CD(N-1,N)
        (antipodal cut-locus handling + Alexandrov Jacobian concavity), and CD((N-1)/r^2, ∞) -> Merge to `main`.
        │
        ▼
Wave 4 (M4 — Pillar K: Unconditional Steinitz & Canonical 3-Polytope Midsphere Theorem, ~1,600 LOC)
  Active slot: @worker-midsphere (+ gemma4:12B on T0 Euler-characteristic & bipartite graph counting)
  Gate: @verifier-geom verifies Bobenko–Springborn strict convexity/coercivity, global disk embedding,
        Springborn Möbius centroid=0 balancing, polar duality, `thm_Steinitz`, `exists_canonicalMidsphere3`,
        and Cube/Tetrahedron/Octahedron witnesses -> Merge to `main`.
        │
        ▼
Wave 5 (M5 + M6 — Non-Negative/Positive Polytopal Curvature & Unconditional Main Theorems 1–3, ~1,100 LOC)
  Active slot: @worker-main (rebases on `main` with M1–M4)
  Gate: @verifier-geom + @verifier-transport verify Lemmas 5, 6, 8, §2.4 Prop, Theorem 1, Corollary 2
        (+ sharp ε=0 limit), Theorem 3 (all N ≥ 1 + N ≥ 2 K-form), Remarks 11–13, and Gates G4–G5 -> Merge to `main`.
        │
        ▼
Wave 6 (M7 — 100% Green Blueprint, Full `leanchecker` Replay & 5+1 Page Executive Report, ~400 LOC)
  Active slot: @coordinator + independent sign-off by @verifier-geom & @verifier-transport
  Gate: All Gates G1–G10 pass with zero caveats; audit verdict "Sound and Complete".
```

**Estimated Total Project Size**: `~6,650` LOC across 17 modular `.lean` files (leveraging `~15,000+` LOC of optimal transport, polyhedral convexity, and Riemannian sphere geometry already verified in `TauCeti v4.36.0`).

---

## §4. Verification Gates (`G1`–`G10`) & Adversarial Anti-Vacuity Rubric

No milestone may merge onto `main` unless every applicable gate below passes with zero failures:

1. **G1 Build & Hygiene**: `LEAN_NUM_THREADS=2 lake build --wfail` exits `0` with `0` warnings; every `.lean` file carries the 9-line AGPLv3 non-commercial header, `module`, and `<= 100` column width.
2. **G2 Kernel Axioms & Replay**: `LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh` confirms `0` forbidden tokens (`sorryAx`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `opaque`) and `#print axioms` on **every** theorem in `RoughRicciPolytopes/Main.lean` is strictly a subset of `{propext, Classical.choice, Quot.sound}`. Run `lake env leanchecker` sequentially across all leaf modules (`0` failures).
3. **G3 Junk-Value & Domain Vigilance**:
   - Division by $\rho_0$, $r_{\mathrm{mid}}$, $K$, or $m(A_i)$ is guarded everywhere by proved strict positivity (`0 < ρ₀`, `0 < r_mid`, `0 < K` via `2 ≤ N`, `0 < m (A i)` via `IsOpenPosMeasure`), never relying on Lean's `x / 0 = 0` junk convention.
   - `Measure.support m_h = V'` is proved unconditionally for every Voronoi discretization on $S^N$ and $B \subset \mathbb{R}^{N-1}$ so `thm_Bonciocat_BM` bounds the **entire** vertex set $V'$, never a singleton or empty subset.
4. **G4 Pruned Proof-Term Wiring (`#audit_wiring`)**:
   - `thm_pos_roughBS_3polyhedra` and `cor_BM_roughBS_diam_bd` transitively depend on `exists_canonicalMidsphere3`, `sphere_curvatureDimension`, `roughCD_of_metricCoupling_partition`, and (`cor_BM_roughBS_diam_bd` only) `thm_Bonciocat_BM`.
   - `thm_LinearHirsch_BS` transitively depends on `sphere_curvatureDimension`, `voronoiRadius_le_maxFacetCircumradius`, `lem_comb_vs_met_diam`, `roughCD_of_metricCoupling_partition`, and `thm_Bonciocat_BM`.
   - `lem_threePolytopal_graph_nonnegBS` and `lem_nPolytopal_graph_nonnegBS` transitively depend on `schlegelEmbedding` (for $N \ge 3$) and `TauCeti.dynamicCurvatureDimension_of_nonpos_of_finrank_le` (blocking trivial $h = 2\mathrm{diam}(G)$ linear-mixture bypasses!).
   - `prop_polytope_facet_positive_roughRicci` transitively depends on `sphere_curvatureDimensionInfinity` and `thm_BS_Stability`.
5. **G5 Adversarial Anti-Vacuity & Separation Witnesses (`Checks/GeoTransportChecks.lean`, `Checks/PolytopeChecks.lean`)**:
   - **G5.1 (Discrete Non-Geodesic Separation: Necessity of $h > 0$)**: Prove that on the discrete two-point metric-measure space $X = (\{0, 1\}, d, \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1)$ with $d(0, 1) = 1$, exact `TauCeti.MetricMeasureSpace.CurvatureDimensionInfinity X K` fails for **every** $K \in \mathbb{R}$ (since $\mathcal{P}_2(X) \cong [0, 1]$ has $2$-Wasserstein metric $d_W(p, q) = \sqrt{|p - q|}$, which admits zero non-constant exact $W_2$-geodesics), whereas `RoughCDs` **holds** with explicit $K > 0, h > 0$ on polytopal graphs via Theorem 1.
   - **G5.2 (Cube $d_S$ vs. $d_{G'}^{\mathrm{path}}$ Separation — Remark 11)**: Instantiate `Cube3 : ConvexPolytope 3` (`[-1, 1]^3`), verify `(interior Cube3.carrier).Nonempty`, `Fintype.card Cube3.Vertex = 8`, `Cube3.combDiam = 3`, prove $\mathrm{diam}(V', d_S) = \pi / \arccos(1/3) < 3 = \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$, and verify all hypotheses and conclusions of Theorem 1, Corollary 2, and Theorem 3 concretely on `Cube3` (`r_mid = √2`).
   - **G5.3 ($N = 1$ Polygon vs. $N \ge 2$ Polytope Witness)**: Instantiate an explicit triangle/square `ConvexPolytope 2` ($N = 1$, verifying `thm_LinearHirsch_BS` at $N = 1$) AND a $4$-simplex / $4$-hypercube `ConvexPolytope 4` ($N = 3$, verifying `thm_LinearHirsch_BS_curvatureForm` with $K = 2/\rho_0^2 > 0$ and `prop_polytope_facet_positive_roughRicci` with curvature $4 - 2 = 2 > 0$).
   - **G5.4 (Transversal Strip Non-Convergence — Remark 7)**: Instantiate `rem_transversal_strip_sturmEDist_ge` on `[0, 1]^2` with explicit positive lower bound $\ell_T > 0$.
6. **G6 Statement & Docstring Alignment**: Every exported theorem statement and docstring in `RoughRicciPolytopes/Main.lean` matches `RoughRicciPolytopal-Nov26.tex` equation-by-equation, explicitly documenting the `2 ≤ N` guard on the $(N-1)/K$ rewriting in Theorem 3 and the $\mathcal{P}_\infty = \mathcal{P}_2^{\mathrm{ac}}$ coincidence on compact/finite spaces.
7. **G7 Zero Conditional Escape Hatches**: `grep` / AST audit confirms `RoughRicciPolytopes/Main.lean` defines zero `class` hypotheses or `variable [...]` assumptions encoding sphere curvature, Steinitz, or midsphere existence.
8. **G8 Local-Model Provenance**: `python3 tools/check_gemma_provenance.py` reports `0` violations across all `-- tier: T0` lemmas.
9. **G9 Blueprint `100%` Green**: `build_dep_graph.py full --pdf-out report/blueprint_dep_graph.pdf --require-all-green` and `verify_blueprint.py audit --require-all-green` pass (`0` open nodes, `0 sorryAx`, `0` `plasTeX` warnings/errors).
10. **G10 Executive Audit Report**: `report_tool.py compile-and-verify --tex-path report/final_executive_report.tex --max-total-pages 6` passes (`<= 5` pages main text + `1` portrait DAG page, `0 Overfull \hbox`, visually inspected page-by-page).

---

## References

- **Bal61**: M. L. Balinski, *On the graph structure of convex polyhedra in $n$-space*, Pacific J. Math. **11** (1961), 431–434.
- **BS04**: A. I. Bobenko, B. A. Springborn, *Variational principles for circle patterns and Koebe's theorem*, Trans. Amer. Math. Soc. **356**(2) (2004), 659–689.
- **Bon14**: A.-I. Bonciocat, *Curvature-dimension conditions on rough metric measure spaces*, Publ. Mat. **58**(1) (2014), 239–268 (Remark 3.3, Corollary 4.5, Theorem 6.1).
- **BS09**: A.-I. Bonciocat, K.-T. Sturm, *Mass transportation and rough curvature bounds for discrete spaces*, J. Funct. Anal. **256**(9) (2009), 2944–2966 (Lemma 3.6, Theorem 4.1).
- **BrS93**: G. R. Brightwell, E. R. Scheinerman, *Representations of planar graphs*, SIAM J. Discrete Math. **6**(2) (1993), 214–229.
- **CMS01**: D. Cordero-Erausquin, R. J. McCann, M. Schmuckenschläger, *A Riemannian interpolation inequality à la Borell, Brascamp and Lieb*, Invent. Math. **146**(2) (2001), 219–257.
- **LV09**: J. Lott, C. Villani, *Ricci curvature for metric-measure spaces via optimal transport*, Ann. of Math. (2) **169**(3) (2009), 903–991.
- **McC01**: R. J. McCann, *Polar factorization of maps on Riemannian manifolds*, Geom. Funct. Anal. **11**(3) (2001), 589–608 (Theorems 8–10, Lemma 10).
- **San10**: F. Santos, *A counterexample to the Hirsch conjecture*, Ann. of Math. (2) **176**(1) (2012), 383–412.
- **Sch86**: V. Schlegel, *Theorie der homogen zusammengesetzten Raumgebilde*, Nova Acta Leop. Carol. **44** (1883/1886), 343–459.
- **Spr05**: B. A. Springborn, *A unique representation of polyhedral types: Centering via Möbius transformations*, Math. Z. **249**(3) (2005), 513–517.
- **Ste22**: E. Steinitz, *Polyeder und Raumeinteilungen*, Encykl. Math. Wiss. **3** (Geometrie), Teil 3AB12 (1922), 1–139.
- **Stu06**: K.-T. Sturm, *On the geometry of metric measure spaces. I, II*, Acta Math. **196**(1) (2006), 65–131 & 133–177.
- **SS26**: P. Suárez-Serrato, *Positive rough Ricci curvature on polytopal graphs*, Manuscript (`RoughRicciPolytopal-Nov26.tex`, November 2026).
- **Zie95**: G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics **152**, Springer-Verlag, New York, 1995 (Chapter 4: Steinitz's Theorem & Canonical Polytopes).

---

## License

Licensed under the **GNU Affero General Public License v3.0 (AGPLv3)** for non-commercial use — see `LICENSE.md` for details:

> This project is licensed under non-commercial use. If you wish to use this software in a commercial product, service, or enterprise environment, please contact the developer to purchase a commercial license or negotiate royalty terms.

Authored by Pablo Suárez-Serrato (November 2026).
