# MISSION DIRECTIVE: Unconditional Lean 4 Formalization of *Alexandrov Comparison and Spectral Geometry of Polytopal Graphs* (`AlexandrovSpectralPolytopes-2026.tex`)

- **Target Lean Repository**: `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`
  - **Base Branch & Verified Checkpoint**: `feat/alexandrov-polytopal-2026` at commit `ce40626` (`24` `.lean` files, `42,092` LOC, `0 sorryAx`), extending audited `main` (`9174d02`) with already-verified Wave 1 (`VacuityAndCouplings`, `IntrinsicBoundary`, `JungVoronoi`) and Wave 2 (`SmoothApproximation`, `SmoothHypersurfaceCD`, `BoundaryCDAndRCD`).
  - **Target Working Branch**: `feat/alexandrov-spectral-v3-2026` branched cleanly from `ce40626` (`git checkout -b feat/alexandrov-spectral-v3-2026 ce40626`), preserving all `24` existing modules intact and adding V3 leaf/pillar modules additively.
- **Source Manuscript (Read-Only)**: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/AlexandrovSpectralPolytopes-2026.tex` (Pablo Suárez-Serrato, *"Alexandrov comparison and spectral geometry of polytopal graphs"*, `2,866` lines, SHA-256 `1fee87448c32739ed86f7c4137c01f8a4c27adc0d99fab90c3253bcccaac3013`) and compiled dark-preview PDF `AlexandrovSpectralPolytopes-2026.pdf` (SHA-256 `5e404cef56fc328527352349041e045fdedd05d4ae975678ee5cbe3f529288ac`).
- **Certified Benchmark Reference Dataset (Read-Only)**: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/data/benchmarks_v3.json` (file SHA-256 `b9a83c28a8a1f07c21da848eca4c00eb4c46d5d72532b4b902f3b9a89a16aa8b`, canonical `payload_sha256` `11cac789e570f92fb56b2773d4d6f1b4067275f5312a8ffc293c62bf124068cf`) and `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/scripts/compute_polytope_benchmarks_v3.py` (SHA-256 `1b521c2b020ea8069ba35ce9bbd1d9b09f0c1e3b1917ffec3850ba0b17d442c4`).
- **Toolchain & Locked Dependency Pins (Do Not Upgrade or Unpin)**:
  - `lean-toolchain`: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
  - `TauCeti`: `https://github.com/TauCetiProject/TauCeti` @ `v4.36.0` (`rev = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"`)
  - `mathlib`: `https://github.com/leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (inherited from `TauCeti`)
- **Non-Negotiable Formalization Mandate (`.agents/rules/lean-integrity.md`)**:
  - **`0 sorry`, `0 admit`, `0` custom `axiom`s, `0 unsafe`, `0 implemented_by`, `0 native_decide`, `0 opaque`, `0 maxHeartbeats`**.
  - **Zero Uninstantiated Geometric Typeclasses & Mandatory Kernel Witnesses**:
    - **Headline Theorems A, C, and D** (`thm_poincare_spectral_gap`, `thm_bishop_gromov_polytopal`, `thm_calibrated_rough_curvature`), together with `thm_boundary_alexandrov_cd`, `thm_sharp_vacuity_calibration`, `prop_bounded_ratio_calibration`, `lem_jung_voronoi_radius`, `prop_dimension_optimality_nets`, `prop_hypercube_d5_loss`, and `thm_realization_invariants`, MUST be proved **100% unconditionally** in Lean 4 without `[class]` or `variable [...]` escape hatches.
    - **Explicit Scoped Geometric Structures & Mandatory Non-Vacuity Instantiation Witnesses**:
      1. `CanonicalMidsphere3 P` (inherited from `Midsphere3/PolarMidsphereAndBalancing.lean`) is passed explicitly on **Theorem B** (`thm_3d_canonical_spectral_sandwich`) and **Proposition `prop:pos-roughBS-3polyhedra`** (`prop_pos_roughBS_3polyhedra_sharp`), leaving Koebe–Andreev–Thurston circle-packing existence as documented future work. It MUST be instantiated unconditionally in the Lean kernel on `Cube3`, `canonicalBipyramid q` ($q \ge 4$), **and** the 42-vertex closed-form strong-regime polyhedron `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$ over $\mathbf{Q}(\sqrt{5})$ with nested radicals).
      2. `IntrinsicDeltaComplex P` / `IntrinsicDelaunay3 P` (finite intrinsic Euclidean $(d-1)$-triangulations allowing geodesic cells across ridges, multi-edges, and self-loops as in Bobenko–Springborn) MUST be instantiated unconditionally by every pulling triangulation (`exists_pullingTriangulation` for all $d \ge 3$) **and**, for acute/non-obtuse $d = 3$ Delaunay non-negative conductances, by `Cube3`, `geodesicIcosahedron k` ($I_k$, $0 \le k \le 4$), and `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$).
      3. Every theorem carrying quantitative geometric hypotheses — including intermediate-scale boundary ball-volume comparability (`prop_dimension_optimality_nets`), bounded degree + canonical circumradius Ring-Lemma comparability (`thm_3d_canonical_spectral_sandwich`), and uniform-measure separation (`prop_bounded_ratio_calibration`, `prop_pos_roughBS_3polyhedra`) — MUST come with a **kernel-checked concrete witness** in `Checks/AlexandrovSpectralChecks.lean` proving its hypothesis class is inhabited and non-vacuous (eliminating any possibility of vacuous premises).
  - Every exported theorem in `RoughRicciPolytopes/MainAlexandrovSpectral2026.lean` (re-exported from `RoughRicciPolytopes.lean`) must pass `#print axioms` showing strictly a subset of `{propext, Classical.choice, Quot.sound}`, replay cleanly on all concrete modules under `LEAN_NUM_THREADS=2 lake env leanchecker`, link into a `100%` green `leanblueprint` DAG, and be summarized in a `<= 6`-page executive report (`<= 5` pages main text + `1` portrait blueprint-DAG appendix page).

---

## §0. Mandatory Skills, Repository Tooling & Hardware Guardrails

Every agent participating in this workflow (Coordinator, Explorer, Isolated Worktree Author, Adversarial Challenger, and Forensic Kernel Auditor) MUST load and follow the relevant skills and repository rules below **before** running builds, editing `blueprint/`, or compiling reports.

### 0.1 Required Agent Skills & Exact CLI Pipelines

1. **`lean-blueprint-autoformalization`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/skills/lean-blueprint-autoformalization/SKILL.md`
   - **Reference Guides (Read Before Coding)**:
     - `/Users/pablosuarez/.gemini/config/skills/lean-blueprint-autoformalization/references/lean4_mathlib_gotchas.md` — mandatory fixes for `TangentSpace` `mfderiv_const` transparency, `ChartedSpace.chartAt` `k = 0` basepoint discontinuity, `Finite.of_injective` on `Subtype`, avoiding `TopologicalSpace`/`MetricSpace` diamonds, `tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)`, ambient continuous-linear sphere map restrictions, componentwise proofs without `[ConnectedSpace M]`, Lean `v4.36.0` `leanchecker` empty barrel-root `SIGSEGV` (`exit 139`), `@[expose] public section` under the Lean 4 `module` system, and 1-field wrapper structures for intrinsic subspace metrics.
     - `/Users/pablosuarez/.gemini/config/skills/lean-blueprint-autoformalization/references/multi_agent_harness.md` — mandatory 4-role pipeline (`Explorer → Worker → Challenger → Kernel Auditor`), 24 GB unified-RAM single-slot scheduling, `-- tier: T0` + `--infer-t0` provenance auditing, pruned `#audit_wiring`, concrete-module `leanchecker`, and semantic anti-vacuity checks.
   - **CLI Gate Commands**:
     ```bash
     PATH="$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 python3 ~/.gemini/config/skills/lean-blueprint-autoformalization/scripts/verify_blueprint.py colors \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --require-all-green \
       --output /tmp/v3_blueprint_colors.json

     PATH="$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 python3 ~/.gemini/config/skills/lean-blueprint-autoformalization/scripts/verify_blueprint.py axioms \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --extra-imports RoughRicciPolytopes.MainAlexandrovSpectral2026 Checks.AlexandrovSpectralChecks \
       --output /tmp/v3_blueprint_axioms.json

     PATH="$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 python3 ~/.gemini/config/skills/lean-blueprint-autoformalization/scripts/verify_blueprint.py audit \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --report-tex report/executive_report_v3_2026.tex \
       --output /tmp/v3_blueprint_audit.json
     ```

2. **`leanblueprint-dep-graph`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/skills/leanblueprint-dep-graph/SKILL.md`
   - **Purpose**: Pre-validates `\label{...}` and `\uses{...}` in `blueprint/src/content.tex` (catching `plasTeX` silent label drops and cycles), builds `blueprint/web/dep_graph_document.html` with offline inline-SVG rendering, exports publication-styled `blueprint/dep_graph.dot` and portrait-ready `report/blueprint_dep_graph_v3.pdf` (`nodesep=0.08, ranksep=1.15, fontsize=20`), and compiles two-pass `blueprint/print/print.pdf`.
   - **CRITICAL Sequencing Rule (`leanblueprint-dep-graph/SKILL.md` Common Mistake #4)**: Always run `build_dep_graph.py full` **after** `verify_blueprint.py audit` (because `verify_blueprint.py audit` runs raw `leanblueprint web`, overwriting the offline SVG patch), and re-run `report_tool.py compile-and-verify` afterwards so `executive_report_v3_2026.pdf` embeds the latest `blueprint_dep_graph_v3.pdf`:
     ```bash
     PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     uv run python3 ~/.gemini/config/skills/leanblueprint-dep-graph/scripts/build_dep_graph.py full \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --pdf-out report/blueprint_dep_graph_v3.pdf \
       --nodesep 0.08 \
       --ranksep 1.15 \
       --fontsize 20 \
       --require-all-green \
       --output /tmp/v3_dep_graph_full.json
     ```
     *(If `blueprint/web/` is gitignored while `blueprint/web/dep_graph_document.html` is tracked, stage updates with `git add -f blueprint/web/dep_graph_document.html`.)*

3. **`lean-executive-report`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/skills/lean-executive-report/SKILL.md`
   - **Purpose**: Collects live kernel/LOC/blueprint metrics (`report_tool.py metrics`), initializes from `resources/executive_report_template.tex` (`report_tool.py init-tex`), compiles in two passes enforcing `<= 6` total pages (`<= 5` pages main body + `1` portrait appendix page embedding `report/blueprint_dep_graph_v3.pdf`) and `0` `Overfull \hbox` (`report_tool.py compile-and-verify`), followed by mandatory page-by-page visual PNG inspection via `read_file`:
     ```bash
     PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 uv run python3 ~/.gemini/config/skills/lean-executive-report/scripts/report_tool.py metrics \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --test-files Checks/GeoTransportChecks.lean Checks/PolytopeChecks.lean Checks/AlexandrovSpectralChecks.lean \
       --output /tmp/v3_report_metrics.json

     PATH="$HOME/.local/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     uv run python3 ~/.gemini/config/skills/lean-executive-report/scripts/report_tool.py compile-and-verify \
       --tex-path /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes/report/executive_report_v3_2026.tex \
       --max-total-pages 6 \
       --output /tmp/v3_report_verify.json
     ```

4. **`uv`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/plugins/chemistry/skills/uv/SKILL.md`
   - **Purpose**: Verifies `uv --version` (or exports `PATH="$HOME/.local/bin:$PATH"`) before running `leanblueprint-dep-graph` and `lean-executive-report` CLI scripts.

5. **Multi-Agent Swarm & Dynamic Workflow Skills (Active Session Orchestration)**:
   - **`swarm_pane`** (`/Users/pablosuarez/.gemini/antigravity/builtin/skills/swarm_pane/SKILL.md`): Loaded **only** by the `/swarm` coordinator before adding workers to maintain `<appDataDir>/brain/<conversation-id>/.system_generated/swarm/plan.json`.
   - **`swarm_monitor`** (`/Users/pablosuarez/.gemini/antigravity/builtin/skills/swarm_monitor/SKILL.md`): Loaded **only** by the dedicated `monitor` worker in `/swarm` sessions.
   - **`run-workflow`** (`/Users/pablosuarez/.gemini/antigravity/builtin/skills/run-workflow/SKILL.md`): Used when orchestrating parallel read-only `Explorer` surveys (`parallel(...)` with `model="flash"`) or strictly sequential build/verification stages (`pipeline(...)` respecting the single-Lean-slot 24 GB RAM rule).

### 0.2 Non-Negotiable 24 GB Unified-RAM, Anti-Swap & `gemma4:12B` Rules (`.agents/rules/lean-integrity.md`)

1. **Mandatory Pre-Flight Check Before Every `lake` or `lean` Invocation**:
   ```bash
   python3 tools/workflow_control.py check-pause && sysctl vm.swapusage && (ollama ps || true)
   ```
   Halt immediately and notify `@coordinator` if `vm.swapusage used >= 10240M`.
2. **Thread Cap & Zero Warnings**:
   - Always run `LEAN_NUM_THREADS=2 lake build --wfail` (or `LEAN_NUM_THREADS=2 lake build <Module.Name> --wfail` for incremental leaf builds; Lake `5.0.0` has no `-j` flag).
3. **Single Active Frontier Lean Slot**:
   - At most **1 active frontier Lean build worker** + **1 `gemma4:12B` daemon check slot** may run concurrently; all other swarm workers MUST stay parked on `swarm_wait` until `@coordinator` activates their wave. Never run two `lake build` processes concurrently against shared `.lake` artifacts, and stagger verifiers sequentially (`@verifier-analytic` $\to$ `@verifier-geometric`).
4. **Tiered `gemma4:12B` (`T0`) Routing & 5-Retry Escalation**:
   - Tag discrete, finite-sum, trigonometric-polynomial, Carathéodory, `SimpleGraph`, and finite-matrix algebraic helpers with `-- tier: T0` and route them through `tools/gemma_loop.py` (`num_ctx=4096`, `max_prompt_chars=4000`, `keep_alive=0`, `OLLAMA_NUM_PARALLEL=1`, `temperature=1.0`, `top_p=0.95`, `top_k=64`, `think=false`).
   - Escalate any subgoal failing `> 5` `gemma4:12B` attempts immediately to the frontier model, recording provenance in `.agents/gemma_usage.jsonl` and verifying with `python3 tools/check_gemma_provenance.py` (including heuristic untagged-`T0` inspection).
5. **File Header, Module System & Column Hygiene**:
   - Every `.lean` file MUST start with the exact 9-line AGPLv3 non-commercial header followed by `module`, `public import ...`, and `public section` (or `@[expose] public section` on shared definition interfaces), keeping every line `<= 100` columns.

---

## §1. Audit of Inherited Checkpoint (`ce40626`) vs. New V3 Delta

### 1.1 Already Verified & Compiled in `feat/alexandrov-polytopal-2026` (`ce40626` — DO NOT REWRITE)

All `24` modules below (`42,092` LOC, `0 sorryAx`) are already proved and cached in `.lake/build` and MUST be reused in place without modifying root geometry hubs (minimizing `lake build` blast radius per `lean-blueprint-autoformalization`):

| Existing Module (`RoughRicciPolytopes/`) | Verified Declarations Ready to Import |
|---|---|
| `Interfaces.lean` & `RoughTransport/{PerturbedWasserstein,DiscretizationStability,RoughBonnetMyers,VacuityAndCouplings}.lean` | `ConvexPolytope`, `RoughCurv`, `RoughCD`, `RoughCDs`, `RoughCDOpt`, `RoughCDsOpt`, `roughCDOpt_iff_roughCD_of_zero`, `roughCDsOpt_iff_roughCDs_of_zero`, `thm_BS_Stability`, `roughCD_of_voronoiDiscretization`, `thm_Bonciocat_BM`, `sturmDist_standardDiscretization_le`, `prop_vacuity_threshold`, `prop_vacuity_threshold_opt` |
| `Polytopes/{SkeletonAndFaces,RadialAndSchlegel,IntrinsicBoundary}.lean` | `P.facets`, `schlegelEmbedding` (`lem:G-hyperplane-embedding`), `lem_comb_vs_met_diam`, `rem_transversal_strip_sturmEDist_ge`, `BoundaryPoint P`, `BoundaryPolytopeMMS P`, `thm_boundary_geodesic_proper`, `edge_intrinsicDist_eq_norm`, `boundaryHausdorffMeasure_apply_eq_sum_facets`, `isOpenPosMeasure_boundaryMeasure` |
| `BoundaryRoughCD/JungVoronoi.lean` | `thm_Jung_enclosing_radius`, `boundaryVoronoiRadius`, `boundaryVertexMMS`, `support_boundaryVertexMMS_eq_univ`, `sturmDist_boundaryVertexMMS_le`, `IsSimplicialPolytope`, `lem_jung_voronoi_radius`, `lem_jung_voronoi_radius_simplicial`, `lem_jung_voronoi_radius_dim3`, `equilateralTriangle_voronoiRadius_eq` |
| `BoundaryAlexandrov/{SmoothApproximation,SmoothHypersurfaceCD,BoundaryCDAndRCD}.lean` | Smooth log-sum-exp strictly convex hypersurfaces $M_\beta \to \partial P$ ($\operatorname{Ric}_{M_\beta} > 0$, uniform intrinsic metric convergence, $L^1$ Jacobian convergence), `thm_boundary_curvatureDimension_zero`, `thm_boundary_curvatureDimensionInfinity_zero`, `boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets`, `boundary_infinitesimallyHilbertian`, `thm_boundary_rcd_zero`, `thm_boundary_alexandrov_cd` |
| `SphereCD/*`, `Midsphere3/{PlanarThreeConnected,PolarMidsphereAndBalancing}.lean`, `Main.lean`, `Checks/*` | `sphere_curvatureDimension`, `sphere_curvatureDimensionInfinity`, `thm_Steinitz_geometric`, `CanonicalMidsphere3`, `thm_pos_roughBS_3polyhedra`, `Cube3`, `cube3CanonicalMidsphere`, `Hypercube4`, `Square2` |

### 1.2 Complete V3 Manuscript-to-Lean Traceability Matrix (`AlexandrovSpectralPolytopes-2026.tex`)

Every theorem, proposition, lemma, corollary, example, table, and anti-vacuity witness in `AlexandrovSpectralPolytopes-2026.tex` (`1fee8744...`) maps 1-to-1 to a target Lean 4 module and `leanblueprint` node:

| V3 Manuscript Section & Label | Mathematical Statement in `AlexandrovSpectralPolytopes-2026.tex` | Target Lean 4 Module & Exported Declarations | Wave |
|---|---|---|---|
| **§2.1** `lem:G-hyperplane-embedding`, `lem:comb-vs-met-diam`, `thm:boundary-alexandrov-cd` | Schlegel hyperplane embedding, $\ell_{\min}\Delta \le \operatorname{diam}(V, d_G^{\mathrm{path}})$, proper geodesic non-branching $\mathsf{CD}(0, d-1)$, $\operatorname{Curv} \ge 0$, $\mathsf{RCD}(0, d-1)$ on $(\partial P, d_{\partial P}, \mu)$ | *Already proved in `RadialAndSchlegel.lean`, `IntrinsicBoundary.lean`, `BoundaryCDAndRCD.lean`* + add `thm_boundary_essentiallyNonbranching` & `lem_comb_vs_euclideanPath_diam` in `Polytopes/SkeletonPathStretch.lean` | `W1` |
| **§2.2** `lem:simplex-fem-mass-grad`, `lem:lip-extension-slope` ($\Delta$-complex) | Exact Dirichlet mass-lumping $\frac{1}{d(d+1)}\sum_{i<j}(g_i - g_j)^2$, cotangent stiffness `eq:simplex-exact-stiffness`, altitude bound `eq:simplex-altitude-bound`; global Lipschitz & local-slope identity on arbitrary finite **intrinsic Euclidean $(d-1)$-triangulations ($\Delta$-complexes)** (`IntrinsicDeltaComplex P`, multi-edges summed into $W_{uv}^{\mathrm{Del}}$, self-loops zero) | `Spectral/SimplexFEM.lean`, `Spectral/IntrinsicDeltaComplex.lean`, `Spectral/PullingTriangulation.lean`: `lem_simplex_fem_mass_grad`, `IntrinsicDeltaComplex`, `IntrinsicDelaunay3`, `lem_lip_extension_slope_deltaComplex`, `exists_pullingTriangulation` | `W2` |
| **§2.2–2.3 MainTheorem A** (`thm:poincare-spectral-gap`), `prop:spectral-convergence`, `rem:orbit-averaging-pulling` | Continuum sharp gap $\lambda_1(\partial P) \ge \pi^2/D_{\partial P}^2$; (1) lossless $P_1$ bound; (2) lumped cotangent bound $(1 + \frac{d-1}{2(d+1)} L_T^2 \lambda_1^{P_1})^{-1}\lambda_1^{P_1}$ + $d=3$ Delaunay $W_{uv}^{\mathrm{Del}} \ge 0$; (3) altitude-routed conductances $c^{\mathcal{T}} > 0$ on $G(P)$ with $M_{\mathrm{deg}} \le d(d-1)\nu_{\mathrm{route}}/a_{\min}^2$; (4) refinement spectral convergence $\lambda_1^{P_1}, \lambda_1^{\mathrm{cot}} \to \lambda_1(\partial P)$ | `BoundaryAlexandrov/BoundaryPoincare.lean`, `Spectral/TheoremA.lean`: `thm_boundary_poincare_pi_sq`, `thm_poincare_spectral_gap` (Parts 1–4), `prop_spectral_convergence`, `rem_orbit_averaging_pulling` | `W1`, `W2` |
| **§2.4** `cor:cheeger-conductance`, `prop:hypercube-d5-loss`, `cor:mixing-time`, `cor:chung-diameter`, `cor:quasi-uniform-scaling` | Cheeger $\Phi(K_{\mathrm{std}}) \ge \frac{1}{2}\gamma(K_{\mathrm{std}})$; **explicit continuum gap sandwich** $(8/9 + \pi^{-2})^{-1} \le \lambda_1(\partial Q_d) \le \frac{12(d-1)}{d+2} < 12$, exact Kuhn-averaged $Q_d$ gap $\frac{2(d-1)(d^2-1)}{3}$, $\gamma(K_{\mathrm{std}}) = 2/d$, and $\Theta(d^5)$ cut loss; reversible $\ell^2$ mixing bound; Chung diameter bound $\Delta \le 1 + \lfloor \frac{2}{\gamma(K_{\mathrm{std}})}\log(1/m_{\min}) \rfloor$ | `Spectral/CheegerMixingAndChung.lean`, `Spectral/HypercubeSpectralLoss.lean`: `cor_cheeger_conductance`, `thm_hypercube_boundary_lambda1_sandwich`, `prop_hypercube_d5_loss`, `cor_mixing_time`, `cor_chung_diameter`, `cor_quasi_uniform_scaling` | `W2`, `W5` |
| **§3.1** `prop:canonical-I1-witness` | Unnumbered geometric Steinitz background + **closed-form 42-vertex canonical polyhedron $P_{\mathrm{can}}(I_1)$** over $\mathbf{Q}(\sqrt{5})$ with nested radicals ($R_2 = \sec(\pi/10)$, $R_1 = \sec(\alpha - \pi/10)$, exact edge tangency $\|p_e\|_2 = 1$, exact Springborn barycenter $0$, strict acute angles $< 90^\circ$, $r_{\max}/r_{\mathrm{mid}} = \arccos(\varphi/\sqrt{3}) < \pi/8$) | `Midsphere3/CanonicalI1Witness.lean`: `canonicalIcosahedronI1`, `canonicalIcosahedronI1_midsphere` (`CanonicalMidsphere3`), `canonicalIcosahedronI1_delaunay3` (`IntrinsicDelaunay3`), `prop_canonical_I1_witness` | `W4` |
| **§3.2 MainTheorem B** (`thm:3d-canonical-spectral-sandwich`), `ex:canonical-bipyramid-and-antiprism` | (1) Planar-slice Cauchy bound $D_{\partial P} \le \pi R_{\mathrm{out}}(P)$ ($\forall d \ge 3$); (2) canonical spectral bounds + **unconditional Spherical Ring-Lemma homogeneous degree-$0$ conductance comparability** ($c_0(\delta_0, R_0) \le \mathcal{H}^2(\partial P_{\mathrm{can}}) c_{uv}^{\mathrm{can}} \le C_0(\delta_0, R_0)$) + centered unit-sphere Rayleigh upper bound; (3) **pairwise disjoint open dual facet caps $\{D_F^\circ\}$** $\implies \sum t_v^2 = \Theta_{\delta_0, R_0}(1)$ and $\Theta(N_V^{-1})$ under $\tau_0$; exact $K_{\mathrm{RW}}(B_q)$ spectrum $\{1, 0, -1/2, \frac{1}{2}\cos(2\pi r/q)\}$, $\lambda_1^{P_1,\mathrm{can}}(B_q) = \Theta(q^{-2})$, and $\delta_{\max}=6$ stacked antiprism $A_L$ with $\gamma(K_{\mathrm{RW}}(A_L)) = \Theta(N_V^{-2})$ | `Midsphere3/SphericalRingLemma.lean`, `Midsphere3/DualCapsAndSandwich.lean`, `Midsphere3/BipyramidAndAntiprism.lean`: `lem_cauchy_planar_slice_diam`, `thm_spherical_ring_lemma`, `lem_dual_facet_caps_disjoint`, `thm_3d_canonical_spectral_sandwich`, `canonicalBipyramid_spectrum`, `canonicalBipyramid_p1_gap_theta`, `stackedAntiprism_rw_gap_theta` | `W4` |
| **§3.3** `prop:pos-roughBS-3polyhedra` | Sharp $\varepsilon = 0$ midsphere $h_0\text{-}\mathsf{CD}(1/r_{\mathrm{mid}}^2, 2)$ and $h_s\text{-}\mathsf{CD}^s(1/r_{\mathrm{mid}}^2, 2)$, $|V| \ge 7$ / $|V| \ge 27$ cap thresholds, **plus fixed-$(K=1/r_{\mathrm{mid}}^2, N=2, D=\pi r_{\mathrm{mid}})$, $\rho_{\mathrm{vol}}=1$ equatorial separation witness $E_{2q} \subset S^2(0, r_{\mathrm{mid}})$** ($E_2$ thresholds $\pi/3, \pi/2$ and arbitrary-$q$ Cauchy–Schwarz $c = 0.1$ / $c = 0.01$ + `thm_BS_Stability` failure) | `Midsphere3/EquatorialSeparation.lean`: `prop_pos_roughBS_3polyhedra_sharp`, `thm_midsphere3_card_thresholds`, `prop_equatorial_fixedKND_separation` | `W4` |
| **§4 MainTheorem C** (`thm:bishop-gromov-polytopal`), `rem:bonciocat-bm-comparison` | Boundary & Voronoi doubling ($\rho_{\mathrm{vol}}$-free Parts 1–2), exact conical ball $\mathcal{H}^{d-1}(B_{\partial P}(v, r)) = \omega_{d-1}\theta_v r^{d-1}$ + spherical Crofton link $\theta_v \le 1$ (Part 3), $\rho_{\mathrm{vol}}$-dependent combinatorial vertex-ball doubling (Part 4), and comparison with additive rough Brunn–Minkowski | `BoundaryAlexandrov/BoundaryBishopGromov.lean`, `Doubling/TheoremC.lean`: `thm_boundary_bishopGromov`, `thm_tangentCone_crofton_link`, `lem_exact_conical_ball`, `thm_bishop_gromov_polytopal` (Parts 1–4), `rem_bonciocat_bm_comparison` | `W1`, `W3` |
| **§5.1** `def:lambda-h-CD`, `thm:sharp-vacuity-calibration`, `prop:bounded-ratio-calibration` | $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ & same-scale strong-to-weak; exact thresholds $D$ ($K > 0$ unfixed), $D/(4\Lambda)$ weak ($K=0$), $D/2$ strong ($K=0$) + two-point sharpness ($X_2, X_{2,\varepsilon}$); **unit-ratio ($\rho_{\mathrm{vol}} = 1$) uniform $2$-point threshold $\kappa_{\mathrm{unif}}^{(2)} = (\sqrt{2}-1)/2$ and connected uniform-measure broom graph $\mathrm{Br}_{2q, M}$** refuting $\operatorname{h-Curv} \ge 0$ and weak $h\text{-}\mathsf{CD}(0, N)$ for all $0 < h < D/4$ | `RoughTransport/SharpCalibration.lean`: `RoughLambdaCD`, `RoughLambdaCDs`, `roughLambdaCDs_implies_roughLambdaCD_same_scale`, `thm_sharp_vacuity_calibration` (Parts 1–4), `broomGraph`, `prop_bounded_ratio_calibration` (Parts 1–2) | `W3` |
| **§5.2–5.5 MainTheorem D** (`thm:calibrated-rough-curvature`), `cor:combinatorial-nonvacuity`, `lem:geodesic-icosahedron-acuteness` (`tab:icosahedron-half-chords`), `prop:asymptotic-vanishing`, `prop:dimension-optimality-nets`, `cor:graph-multiplicative-rough-cd` (Parts 1–2), `lem:strip-sturm-defect` | Calibrated $\kappa_0 < 1/4, \kappa_s < 1/2$ boundary rough $\mathsf{CD}$; $I_k$ acuteness ($\ell_{\max}/\ell_{\min} < 4/3$, $\cos\theta > 1/12$) + certified `j = 0..4` half-chord table; $\varepsilon_n$-net vanishing; **non-vacuous intermediate-scale dimension optimality $N \ge d - 1$ instantiated unconditionally on $\varepsilon_n$-net hulls AND concrete finite $I_{32}$** ($c_{32}^3$ radial Jacobian bound, $< 7.23 \times 10^{-7}$, $< 0.04368 < 0.04416$); multiplicative transfer to $d_G^{\mathrm{path}}$ and $d_G$ (Parts 1–2 only); $L^2$ strip defect $(3/2 - \sqrt{2})/256$ | `BoundaryRoughCD/TheoremD.lean`, `BoundaryRoughCD/IcosahedronAndNets.lean`, `BoundaryRoughCD/DimensionOptimality.lean`, `BoundaryRoughCD/GraphTransfer.lean`: `thm_calibrated_rough_curvature`, `cor_combinatorial_nonvacuity`, `lem_geodesic_icosahedron_acuteness`, `thm_icosahedron_half_chord_table`, `prop_asymptotic_vanishing`, `prop_dimension_optimality_nets`, `thm_I32_dimension_optimality_witness`, `cor_graph_multiplicative_rough_cd`, `lem_strip_sturm_defect_const` | `W3` |
| **§6** `thm:realization-invariants` & Benchmark Families (`tab:benchmarks-calibration`, `tab:benchmarks-spectral`) | Similarity invariance of $\rho_{\mathrm{rough}}, \varsigma_\partial^*, \Gamma_{\mathrm{std}}^*, \mathcal{C}_{\mathrm{spec}}^*$; universal $\Gamma_{\mathrm{std}}^* \le 1$ ($\Delta \ge 2$) & $\mathcal{C}_{\mathrm{spec}}^* \ge \pi^2/(d+1)$; exact $\beta_d$ ($\Gamma_{\mathrm{std}}^* = 1$); **exact simplex extremum $\Gamma_{\mathrm{std}}^*(T_d) = (d+1)/d$ & $\mathcal{C}_{\mathrm{spec}}^*(T_d) \ge d\pi^2/(d+1)^2$**; symmetric $Q_d$ ($\Gamma_{\mathrm{std}}^{\mathrm{sym}} = 2/d$); **complete zero-skip exterior-algebra altitude cancellation on $P_{\mathrm{trig}}(2q)$**; certified interval checks matching `benchmarks_v3.json` | `Families/AnalyticalFamilies.lean`, `Families/Trigonometric4Polytope.lean`, `Families/RealizationInvariants.lean`, `Checks/AlexandrovSpectralChecks.lean`: `thm_realization_invariants` (Parts 1–4), `lem_ptrig_exterior_altitude_identity`, `Checks.AlexandrovSpectralChecks` | `W5` |

---

## §2. Detailed Proof Architectures for the New V3 Modules (`W1`–`W6`)

### Wave `W1`: Remaining Continuum $\partial P$ Pillar (`BoundaryBishopGromov.lean`, `BoundaryPoincare.lean`, `SkeletonPathStretch.lean`)

1. **`BoundaryAlexandrov/BoundaryBishopGromov.lean` (`thm_boundary_bishopGromov` & `thm_tangentCone_crofton_link`)**:
   - Import `BoundaryAlexandrov.SmoothApproximation` (which already constructs $M_\beta = \partial K_\beta \to \partial P$ with $\operatorname{Ric}_{M_\beta} > 0$, uniform intrinsic metric error $\delta_\beta \to 0$, and $L^1(S^{d-1})$ area-Jacobian convergence).
   - Apply `TauCeti`'s smooth polar volume comparison (`TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Jacobian`) on $(M_\beta, g_\beta)$ to obtain $\operatorname{vol}_{M_\beta}(B(x, r_2)) / \operatorname{vol}_{M_\beta}(B(x, r_1)) \le (r_2 / r_1)^{d-1}$ ($0 < r_1 \le r_2$) and $\operatorname{vol}_{M_\beta}(B(x, r)) \le \omega_{d-1} r^{d-1}$, then pass $\beta \to \infty$ on closed balls via radial bi-Lipschitz sandwiching $r_1 - \delta_\beta, r_2 + \delta_\beta$ and outer measure regularity.
   - Prove the spherical Crofton link inequality $\theta_v := \mathcal{H}^{d-2}(\Sigma_v(\partial P)) / \mathcal{H}^{d-2}(S^{d-2}) \le 1$ by integrating great-circle intersection counts over $O(d)$ (every spherically convex cap $C_v \cap S^{d-1}$ has boundary crossed at most twice by a.e. great circle, with equality $2$ on an equator $S^{d-2}$).
   - Prove `lem_exact_conical_ball`: for $0 < r \le \min(\delta_V / 2, r_{\mathrm{star}}(v))$, radial dilation inside the vertex star identifies $B_{\partial P}(v, r)$ isometrically with the truncated Euclidean cone over $\Sigma_v(\partial P)$, giving $\mathcal{H}^{d-1}(B_{\partial P}(v, r)) = \omega_{d-1}\theta_v r^{d-1}$.

2. **`BoundaryAlexandrov/BoundaryPoincare.lean` (`thm_boundary_poincare_pi_sq`)**:
   - Prove $\int_{M_\beta} \|\nabla_{M_\beta} u\|_2^2\,d\mu_\beta \ge \frac{\pi^2}{D_\beta^2}\,\operatorname{Var}_{\mu_\beta}(u)$ on smooth $(M_\beta, g_\beta)$ ($\operatorname{Ric}_{M_\beta} > 0$, $D_\beta = \operatorname{diam}(M_\beta)$) via the **cut-locus-free Andrews–Clutterbuck two-point barrier**:
     - Let $u \in C^\infty(M_\beta)$ be a first nonconstant eigenfunction ($\Delta_{M_\beta} u = -\lambda_1 u$) and test $W(x, y, t) = e^{-\lambda_1 t}(u(x) - u(y)) - C e^{-\mu_\delta t}\sin\bigl(\frac{\pi d_{M_\beta}(x, y)}{2(D_\beta + \delta)}\bigr)$ with $\mu_\delta = \frac{\pi^2}{(D_\beta + \delta)^2}$.
     - At an interior maximum $(x_0, y_0, t_0)$ ($x_0 \neq y_0$, minimizing geodesic $\gamma : [0, r_0] \to M_\beta$), evaluate second derivatives along the 1D reflection curve $(\exp_{x_0}(\tau \gamma'(0)), \exp_{y_0}(-\tau \gamma'(r_0)))$ (`d <= r_0 - 2\tau` by triangle inequality — zero cut-locus smoothness needed) and the $d - 2$ parallel synchronous curves (`FirstVariation/Length.lean`, $\sum_{i=2}^{d-1} L_i''(0) \le -\int_0^{r_0} \operatorname{Ric}(\gamma', \gamma') \le 0$), contradicting $\partial_t(e^{-\eta t} W) \ge 0$.
   - Pass $\beta \to \infty$ for Lipschitz functions $f$ on $\partial P$ by radial pullback + smooth mollification on $M_\beta$ and $C^2$ convergence on compact subsets of open facets (using `boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets` already proved in `BoundaryCDAndRCD.lean`).

---

### Wave `W2`: Geodesic $\Delta$-Complex FEM, Pulling Triangulations & Theorem A (`Spectral/`)

1. **`Spectral/IntrinsicDeltaComplex.lean` & `Spectral/SimplexFEM.lean`**:
   - Define `IntrinsicDeltaComplex P` for `P : ConvexPolytope d` (`3 ≤ d`): a finite index type `Cell` of model Euclidean $(d-1)$-simplices $\hat{\sigma}_i \subset \mathbf{R}^{d-1}$, vertex boundary map `cellVertex : Cell → Fin d → P.Vertex` (not required injective on a single cell, allowing self-loops and parallel edges!), and continuous maps $\iota_i : \hat{\sigma}_i \to \mathrm{BoundaryPoint}\,P$ restricting to local isometries $\hat{\sigma}_i^\circ \to \sigma_i^\circ \subset \partial P$ with pairwise disjoint open cells whose closures cover $\partial P$ up to $\mathcal{H}^{d-1}$-null $(d-2)$-skeletons.
   - Prove `lem_simplex_fem_mass_grad` using `TauCeti.Probability.dirichletMeasure` (`Fin d → 1`): exact barycentric Gram matrix $\frac{1 + \delta_{ij}}{d(d+1)}$, exact mass-lumping deficit $\frac{1}{d(d+1)}\sum_{i<j}(g_i - g_j)^2$, exact cotangent stiffness `eq:simplex-exact-stiffness`, and altitude gradient bound $\|\nabla g\|_2^2 \le \sum_{i=0}^{d-1} a_i(\hat{\sigma})^{-2}(g_i - \bar{g})^2$ (with `0 < a_i(\hat{\sigma})` proved for every nondegenerate $(d-1)$-simplex).
   - Prove **generalized `lem_lip_extension_slope_deltaComplex`**: given `f : P.Vertex → ℝ`, the cellwise affine map $\tilde{f}(\iota_i(\hat{x})) := \sum_{k=0}^{d-1} f(\mathrm{cellVertex}\,i\,k)\hat{\beta}_k(\hat{x})$ glues consistently across shared $(d-2)$-faces, is globally $L$-Lipschitz on $(\mathrm{BoundaryPoint}\,P, d_{\partial P})$ ($L = \max_i \|\nabla(\tilde{f}\circ \iota_i)\|_2$ via piecewise geodesic subdivision on $\partial P$), and satisfies `TauCeti.localLipschitzConstant \tilde{f} x = ‖∇(\tilde{f} ∘ ι_i)‖₂` on $\sigma_i^\circ$. Show explicitly that summing edge energies over distinct vertex pairs $\{u, v\}$ aggregates parallel edges into $W_{uv}^{\mathrm{Del}} = \sum_{e \sim \{u,v\}} w_e^{\mathrm{Del}}$ while any self-loop ($u = v$) contributes $w_e(f(u) - f(u))^2 = 0$.
   - Define `IntrinsicDelaunay3 (P : ConvexPolytope 3)` extending `IntrinsicDeltaComplex P` with the Bobenko–Springborn opposite-angle sum condition $\theta_e^+ + \theta_e^- \le \pi$ on every interior edge $e$, and prove unconditionally that $w_e^{\mathrm{Del}} = \frac{1}{2}(\cot\theta_e^+ + \cot\theta_e^-) \ge 0$.

2. **`Spectral/PullingTriangulation.lean`, `Spectral/TheoremA.lean` & `Spectral/CheegerMixingAndChung.lean`**:
   - Prove `exists_pullingTriangulation` by strong induction on face dimension $k$, showing every pulling triangulation canonically induces an `IntrinsicDeltaComplex P` whose cells lie inside facets of $P$ and preserve $V(\mathcal{T}) = V(P)$.
   - Prove all 4 parts of **Theorem A (`thm_poincare_spectral_gap`)**, `prop_spectral_convergence`, `rem_orbit_averaging_pulling`, `cor_cheeger_conductance`, `cor_mixing_time` (via Hermitian spectral decomposition of $D^{1/2} K_{\mathrm{lazy}} D^{-1/2}$), **`cor_chung_diameter`** (showing $(K_{\mathrm{lazy}}^t)_{u,v} = 0$ for $t = \Delta(P) - 1 < d_G(u, v)$ while spectral decomposition forces $(K_{\mathrm{lazy}}^t)_{u,v} > 0$ whenever $(1 - \gamma(K_{\mathrm{lazy}}))^t < \sqrt{m_{\mathrm{bar}}(u) m_{\mathrm{bar}}(v)}$), and `cor_quasi_uniform_scaling`.

---

### Wave `W3`: Theorem C, Sharp $K = 0$ Calibration, Unit-Ratio Broom & Rescued Dimension Optimality (`Doubling/`, `RoughTransport/SharpCalibration.lean`, `BoundaryRoughCD/`)

1. **`Doubling/TheoremC.lean`**:
   - Combine `thm_boundary_bishopGromov`, `lem_exact_conical_ball`, and `thm_tangentCone_crofton_link` to prove all 4 parts of **Theorem C (`thm_bishop_gromov_polytopal`)** plus `rem_bonciocat_bm_comparison`.

2. **`RoughTransport/SharpCalibration.lean`**:
   - Formalize `RoughLambdaCD` / `RoughLambdaCDs` (`def:lambda-h-CD`), prove `roughLambdaCDs_implies_roughLambdaCD_same_scale` ($|a - t w| \le h$ from $(1-t)a^2 + t b^2 \le t(1-t)w^2 + h^2$ and $a + b \ge w$), and prove all 4 parts of **`thm_sharp_vacuity_calibration`** (`thm:sharp-vacuity-calibration`, including exact two-point Boltzmann bound $8\log 2/(D - h)^2$, $D/(4\Lambda)$ weak mixture proof, $D/2$ strong mixture proof, and $X_2$ / $X_{2,\varepsilon}$ sharpness).
   - Formalize **`prop_bounded_ratio_calibration`** (`prop:bounded-ratio-calibration`, $\rho_{\mathrm{vol}} = 1$):
     - Part (1): Exact uniform $2$-point weak threshold $\kappa_{\mathrm{unif}}^{(2)} = \frac{\sqrt{2}-1}{2}$ (`2 * (1/2 + κ)^2 < 1` for $\kappa < (\sqrt{2}-1)/2 \implies \mathrm{Mid}_w(\delta_{x_0}, \delta_{x_1}; 1/2, h) = \emptyset$).
     - Part (2): Define `broomGraph (q M : ℕ)` ($\mathrm{Br}_{2q, M}$, path $0, \dots, 2q$ of length $D = 2q + 1$ with $M \ge 1$ leaves attached at $2q$, uniform probability measure $m_{\mathrm{unif}}$, so $\rho_{\mathrm{vol}} = 1$ identically). Prove unconditionally that for every $\kappa \in (0, 1/4)$, choosing $q$ with $\frac{1/4 + \kappa}{1 - 1/(2q+1)} < \frac{1}{2}$ and $M$ large forces leaf mass $p \le \bigl(\frac{1/4 + \kappa}{1 - 1/(2q+1)}\bigr)^2 < \frac{1}{4}$ for every $\eta \in \mathrm{Mid}_w(\delta_0, \nu_{\mathrm{leaves}}; 1/4, \kappa D)$, sending $(1/4 - p)\log M \to +\infty$ and refuting both $\operatorname{h-Curv} \ge 0$ and weak $h\text{-}\mathsf{CD}(0, N)$ within $\rho_{\mathrm{vol}} = 1$.

3. **`BoundaryRoughCD/{TheoremD,IcosahedronAndNets,DimensionOptimality,GraphTransfer}.lean`**:
   - Prove **Theorem D (`thm_calibrated_rough_curvature`)** and `cor_combinatorial_nonvacuity` (`\kappa_0 < 1/4`, `\kappa_s < 1/2`, `\kappa_s^2 = 2\kappa_0`).
   - Construct `geodesicIcosahedron (k : ℕ) : ConvexPolytope 3` inductively by dyadic midpoint projection onto $S^2(0, 1)$, prove **`lem_geodesic_icosahedron_acuteness`** ($\ell_{\max}/\ell_{\min} < 4/3$, $\cos\theta > 1/12$, hence `IntrinsicDelaunay3 (geodesicIcosahedron k)` for every $k$!) and **`thm_icosahedron_half_chord_table`** (`j = 0..4` certified bounds via rational/real interval arithmetic without `native_decide`), plus `prop_asymptotic_vanishing`.
   - Prove **`prop_dimension_optimality_nets`** (`prop:dimension-optimality-nets`):
     - State the clean intermediate-scale Euclidean ball-volume comparability predicate `HasIntermediateEuclideanBallGrowth P x₀ ρ₁ c₀ ϑ` on $[\frac{1}{4}\rho_1, 2\rho_1]$ and prove $R_{\partial P}(P)/\rho_1 \le \eta_*(d, N, \vartheta) \implies \neg\,\mathrm{RoughCD}\,(\mathrm{boundaryVertexMMS}\,P)\,(4 R_{\partial P}(P))\,0\,N$ for every $1 \le N < d - 1$.
     - **Prove BOTH instantiation theorems unconditionally**:
       1. `prop_epsNet_satisfies_dimension_optimality`: for any sequence of spherical $\varepsilon_n$-nets $X_n \subset S^{d-1}$ with $\varepsilon_n \to 0$, $P_n = \operatorname{conv}(X_n)$ satisfies the hypothesis for all sufficiently large $n$.
       2. **`thm_I32_dimension_optimality_witness`**: `geodesicIcosahedron 32` ($I_{32}$) satisfies the exact radial-projection area bounds $c_{32}^3 \sin^2(c_{32} r / 2) \le \mu_{32}(B_{\partial I_{32}}(x_0, r)) \le c_{32}^{-4}\sin^2(r / (2 c_{32}))$ and the numerical margin $< 7.23 \times 10^{-7}$ and $< 0.04368 < 0.04416$ at $N = 3/2 < 2 = d - 1$, proving `¬ RoughCD (boundaryVertexMMS (geodesicIcosahedron 32)) (4 * boundaryVoronoiRadius ...) 0 (3/2)` on a concrete finite polytope with bounded $\rho_{\mathrm{vol}} < 8.2$!
   - Prove `cor_graph_multiplicative_rough_cd` Parts (1)–(2) and `lem_strip_sturm_defect_const` ($\tau_{\mathrm{strip}} = (3/2 - \sqrt{2})/256$).

---

### Wave `W4`: 3D Canonical Midsphere Witness $P_{\mathrm{can}}(I_1)$, Spherical Ring Lemma, Theorem B & Equatorial Separation (`Midsphere3/`)

1. **`Midsphere3/CanonicalI1Witness.lean` (`prop_canonical_I1_witness`)**:
   - Construct `canonicalIcosahedronI1 : ConvexPolytope 3` explicitly from the two icosahedral vertex orbits (`12` vertices at radius $R_1 = \sec(\alpha - \pi/10)$ and `30` edge-midpoint vertices at radius $R_2 = \sec(\pi/10)$ where $\cos\alpha = \varphi/\sqrt{3}$, $\varphi = (1+\sqrt{5})/2$).
   - Verify in exact real radical arithmetic (zero `native_decide`!): `42` vertices, `80` triangular facets, `120` edges all at exact Euclidean distance $1$ from $0$, exact Springborn balancing $\sum_{v \in V'} v = 0$ by icosahedral antipodal symmetry, strict outer dihedral convexity, strict acuteness (maximum angle $< \pi/2$, instantiating `IntrinsicDelaunay3`), and exact spherical covering radius $r_{\max}/r_{\mathrm{mid}} = \arccos(\varphi/\sqrt{3}) < \pi/8$ (instantiating **both** weak and strong regimes of `prop_pos_roughBS_3polyhedra_sharp`!).

2. **`Midsphere3/SphericalRingLemma.lean` & `Midsphere3/DualCapsAndSandwich.lean` (`thm_3d_canonical_spectral_sandwich`)**:
   - Prove `lem_cauchy_planar_slice_diam`: for every `P : ConvexPolytope d` (`3 ≤ d`) and $x, y \in \partial P$, slicing $P$ by a $2$-plane through $x, y$ and the circumcenter $c_{\mathrm{out}}$ yields a convex polygon inscribed in a disk of radius $\le R_{\mathrm{out}}(P)$, whose shorter boundary arc has length $\le \pi R_{\mathrm{out}}(P)$, proving $D_{\partial P} \le \pi R_{\mathrm{out}}(P)$.
   - Prove **`thm_spherical_ring_lemma`** unconditionally: stereographic projection from $-v/\|v\|$ maps the disjoint open tangent caps around $v$ (when $\delta_{\max} \le \delta_0$ and $R_{\mathrm{can}} \le R_0 \implies \alpha_u \le \arctan\sqrt{R_0^2 - 1} < \pi/2$) to an externally tangent Euclidean disk flower, where elementary triangle-angle lower bounds yield $\max_{uv \in E} t_u/t_v \le \kappa_{\mathrm{ring}}(\delta_0, R_0) < \infty$. Combine with the exact homogeneous degree-$0$ identity
     $$\mathcal{H}^2(\sigma)\sum_{z \in V(\sigma)} a_z(\sigma)^{-2} = \frac{(t_u+t_v)^2 + (t_v+t_w)^2 + (t_w+t_u)^2}{4\sqrt{(t_u+t_v+t_w)\,t_u t_v t_w}} \in \bigl[\sqrt{3},\, C(\kappa_{\mathrm{ring}})\bigr]$$
     to prove uniform edgewise conductance comparability $c_0(\delta_0, R_0) \le \mathcal{H}^2(\partial P_{\mathrm{can}})\,c_{uv}^{\mathrm{can}} \le C_0(\delta_0, R_0)$.
   - Prove **`lem_dual_facet_caps_disjoint`**: for every `C : CanonicalMidsphere3 P`, the open dual facet caps $\{D_F^\circ\}_{F \in \mathcal{F}(P)}$ on $S^2(c, r_{\mathrm{mid}})$ are pairwise disjoint (if $x \in D_F^\circ$, the radial segment $[c, x]$ exits $P$ through a unique boundary point lying in $\operatorname{relint}(F)$), implying overlap multiplicity $\le \delta_{\max}$ for vertex caps $\{D_v\}$, $\sum_{v \in V} t_v^2 = \Theta_{\delta_0, R_0}(1)$, and $\Theta(N_V^{-1})$ scaling under global tangent quasi-uniformity $\tau_0$.

3. **`Midsphere3/BipyramidAndAntiprism.lean` & `Midsphere3/EquatorialSeparation.lean`**:
   - Formalize `canonicalBipyramid (q : ℕ)` ($q \ge 4$), proving exact `K_RW` eigenvalues $\{1, 0, -1/2, \frac{1}{2}\cos(2\pi r/q)\}$ ($\gamma = 1 - \frac{1}{2}\cos(2\pi/q) > 1/2$) and two-sided $\lambda_1^{P_1,\mathrm{can}}(B_q) = \Theta(q^{-2})$; formalize `stackedAntiprism (L : ℕ)` ($\delta_{\max} = 6$, $N_V = 3L$) proving $\gamma(K_{\mathrm{RW}}(A_L)) = \Theta(N_V^{-2})$ alongside the universal resistance lower bound $\gamma(K_{\mathrm{RW}}(G)) \ge \frac{1}{2\delta_{\max}|E|\Delta}$.
   - Formalize `prop_pos_roughBS_3polyhedra_sharp` and **`prop_equatorial_fixedKND_separation`** on $E_{2q} \subset S^2(0, r_{\mathrm{mid}})$ (exact $E_2$ failure for $h < \frac{\pi}{3}r_{\mathrm{mid}}$ weak and $h < \frac{\pi}{2}r_{\mathrm{mid}}$ strong; arbitrary-$q$ strong failure for $0 < h < \frac{\pi}{12}r_{\mathrm{mid}}$ using $c = 0.1$ for $1 \le q \le 24$ and $c = 0.01$ for $q \ge 25$; and weak small-$h$ failure via `thm_BS_Stability` + flat-circle Myers contradiction).

---

### Wave `W5`: Hypercube $\lambda_1(\partial Q_d) = \Theta(1)$ Proof, Analytical Families, Sharpened Realization Invariants & $P_{\mathrm{trig}}(2q)$ Exterior Algebra (`Spectral/HypercubeSpectralLoss.lean`, `Families/`, `Checks/AlexandrovSpectralChecks.lean`)

1. **`Spectral/HypercubeSpectralLoss.lean` (`prop_hypercube_d5_loss`)**:
   - Prove the explicit dimension-free continuum gap sandwich on $\partial Q_d$ ($\forall d \ge 3$):
     $$\frac{1}{\frac{8}{9} + \pi^{-2}} \le \lambda_1(\partial Q_d, d_{\partial Q_d}, \mu) \le \frac{12(d - 1)}{d + 2} < 12$$
     using $u(x) = x_1 - 1/2$ for the upper bound and single-facet $[0,1]^{d-1}$ Neumann Poincaré ($\pi^{-2}$) + perpendicular-facet ridge-trace Cauchy–Schwarz $(a_{i,\varepsilon} - a_{j,\eta})^2 \le \frac{8}{9}(E_{i,\varepsilon} + E_{j,\eta})$ summed over $K_{2d} \setminus M_d$ (algebraic connectivity $2d - 2$) for the lower bound.
   - Prove the exact $\operatorname{Aut}(Q_d)$-averaged Kuhn-triangulation discrete quantities $\lambda_1(Q_d) = \frac{2(d-1)(d^2-1)}{3}$, $M_{\mathrm{deg}}(Q_d) = \frac{d(d-1)(d^2-1)}{3}$, $\gamma(K_{\mathrm{std}}(Q_d)) = \frac{2}{d}$, and the $\Theta(d^5)$ cut loss ratio $\frac{3\pi^2}{2(d+1)(d+2)(d-1)(d^2-1)}$.

2. **`Families/{AnalyticalFamilies,Trigonometric4Polytope,RealizationInvariants}.lean` (`thm_realization_invariants`)**:
   - Construct $T_d$, $\beta_d$, $Q_d$, $C_d(n)$ ($2$-neighborly $\Delta = 1$ for $d \ge 4$), $KM_d(\varepsilon)$, and $P_{\mathrm{trig}}(2q) \subset \mathbf{R}^4$.
   - Prove **`thm_realization_invariants`**:
     1. Similarity invariance of $\rho_{\mathrm{rough}}(\mathcal{L})$, $\varsigma_\partial^*(\mathcal{L})$, $\Gamma_{\mathrm{std}}^*(\mathcal{L})$, $\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L})$; universal $\Gamma_{\mathrm{std}}^*(\mathcal{L}) \le 1$ when $\Delta(\mathcal{L}) \ge 2$ and $\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}) \ge \frac{\pi^2}{d+1}$;
     2. Exact cross-polytope $\Gamma_{\mathrm{std}}^*(\mathcal{L}(\beta_d)) = 1$;
     3. **Exact regular-simplex extremum** $\Gamma_{\mathrm{std}}^*(\mathcal{L}(T_d)) = \frac{d+1}{d}$ via $\operatorname{tr}(I - K_{\mathrm{std}}) = N_V \ge (N_V - 1)\gamma(K_{\mathrm{std}})$ on $N_V = d + 1$ vertices with zero diagonal, giving $\mathcal{C}_{\mathrm{spec}}^*(\mathcal{L}(T_d)) \ge \frac{d\,\pi^2}{(d+1)^2}$, plus symmetric $\Gamma_{\mathrm{std}}^{\mathrm{sym}}(\mathcal{L}(Q_d)) = \frac{2}{d}$ and $\mathcal{C}_{\mathrm{spec}}^{\mathrm{sym}}(\mathcal{L}(Q_d)) \ge \frac{d\,\pi^2}{2(d+1)}$;
     4. **Complete exterior-algebra identity on $P_{\mathrm{trig}}(2q)$ (`lem_ptrig_exterior_altitude_identity`)**: prove $u_2 \perp \operatorname{span}(u_1, u_3)$, $\mathcal{H}^3(\sigma) = \frac{1}{6}\|u_2\|_2\,\|u_1 \wedge u_3\|_2$, all four opposite $2$-face areas, the exact identity
        $$\mathcal{H}^3(\sigma)\sum_{w \in V(\sigma)} a_w(\sigma)^{-2} = \frac{\|u_2\|_2\bigl(\|u_1\|_2^2 + \|u_3\|_2^2\bigr)}{3\,\|u_1 \wedge u_3\|_2} + \frac{\|u_1 \wedge u_3\|_2}{3\,\|u_2\|_2},$$
        exact cancellation of $\sin\eta\sin\psi$, and explicit uniform constants $C_1, c_0$ across all $q \ge 3$.

3. **`Checks/AlexandrovSpectralChecks.lean` (Mandatory Anti-Vacuity & Certified Benchmark Suite)**:
   - Kernel-checked concrete witnesses exercising **every** scoped or hypothesis-bearing theorem:
     - `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$): inhabits `CanonicalMidsphere3`, `IntrinsicDelaunay3`, Theorem B, and **strict strong non-vacuity** $h_s < \pi r_{\mathrm{mid}}$ (`r_max / r_mid = arccos(φ/√3) < π/8`).
     - `geodesicIcosahedron 2`, `geodesicIcosahedron 3`, and `geodesicIcosahedron 4`: inhabit **strict calibrated weak & strong non-vacuity** ($\kappa_0 < 1/4$, $\kappa_s < 1/2$, and $\kappa_0(I_3), \kappa_0(I_4) < \kappa_{\mathrm{unif}}^{(2)} = (\sqrt{2}-1)/2$).
     - `geodesicIcosahedron 32`: inhabits `HasIntermediateEuclideanBallGrowth` and refutes $N = 3/2 < 2$ rough curvature (`thm_I32_dimension_optimality_witness`).
     - `broomGraph q M` and `equatorialCycle q`: inhabit $\rho_{\mathrm{vol}} = 1$ sharp separation below $D/4$ ($K=0$) and at fixed $(K=1/r_{\mathrm{mid}}^2, N=2, D=\pi r_{\mathrm{mid}})$.
     - `unitHypercube 3` and `unitHypercube 4`, `regularSimplex 3..5`, `crossPolytope 3..4`, `canonicalBipyramid q`, `stackedAntiprism L`: exact rational/radical identities cross-checked against SHA-256-pinned `benchmarks_v3.json` (`b9a83c28...`).

---

### Wave `W6`: Top-Level Barrel Export, `100%` Green `leanblueprint` DAG & `5+1`-Page Executive Report

1. **`RoughRicciPolytopes/MainAlexandrovSpectral2026.lean`, `RoughRicciPolytopes.lean`, & `Checks.lean`**:
   - Export **MainTheorems A–D** (`thm_poincare_spectral_gap`, `thm_3d_canonical_spectral_sandwich`, `thm_bishop_gromov_polytopal`, `thm_calibrated_rough_curvature`) alongside all supporting theorems, propositions, lemmas, corollaries, examples, and instantiation witnesses with exact V3 manuscript docstrings.
2. **`blueprint/src/content.tex`, `blueprint/web/`, `blueprint/dep_graph.dot`, `report/blueprint_dep_graph_v3.pdf`, `blueprint/print/print.pdf`**:
   - Synchronize `blueprint/src/content.tex` to cover both the baseline `9174d02` declarations and every new V3 node (`\lean{...}`, `\leanok`, acyclic resolved `\uses{...}`).
   - Execute `verify_blueprint.py audit` followed **immediately** by `build_dep_graph.py full --pdf-out report/blueprint_dep_graph_v3.pdf --require-all-green` (`lean-blueprint-autoformalization` + `leanblueprint-dep-graph`).
3. **`report/executive_report_v3_2026.tex` & `report/executive_report_v3_2026.pdf`**:
   - Generate and compile using `lean-executive-report` (`report_tool.py metrics` $\to$ `init-tex` $\to$ customize Sections 1–4 with exact V3 Theorems A–D, architectural table separating unconditional proofs from explicit `CanonicalMidsphere3 P` scope, and multi-agent verification diagram $\to$ `compile-and-verify --max-total-pages 6`), then visually inspect every rendered page as 150-DPI PNGs via `read_file`.
4. **`AUDIT_V3_2026.md` & `README.md` Sync**:
   - Record full `#print axioms` census, concrete-module `leanchecker` output, `#audit_wiring` transitive closure verification, `gemma4:12B` `T0` provenance table, and SHA-256 checksums of read-only `AlexandrovSpectralPolytopes-2026.tex` and `benchmarks_v3.json`.

---

## §3. Swarm Roster, Exclusive Module Boundaries & Sequential-Slot Wave Schedule

### 3.1 Disjoint Swarm Roster (`workspace: "share"` for Authors, `"inherit"` for Coordinator & Verifiers)

| Roster Name | Role & Workspace | Exclusive Owned Paths in `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes/` | Active Wave(s) |
|---|---|---|---|
| `@coordinator` | Swarm Coordinator, Integrator & Blueprint/Report Owner (`inherit`) | `RoughRicciPolytopes.lean`, `Checks.lean`, `RoughRicciPolytopes/MainAlexandrovSpectral2026.lean`, `blueprint/`, `report/`, `AUDIT_V3_2026.md`, `README.md` | `W0`, `W6` |
| `@explorer-v3` | Read-Only `TauCeti` / `Mathlib` Lemma Mapper (`inherit`, fast read-only survey) | None (posts exact `TauCeti` / `Mathlib` signatures to board before `W1`–`W5`) | `W0` |
| `@worker-pillar-b-v3` | Continuum $\partial P$ Bishop–Gromov & Poincaré Author (`share`) | `Polytopes/SkeletonPathStretch.lean`, `BoundaryAlexandrov/{BoundaryBishopGromov,BoundaryPoincare}.lean` | `W1` |
| `@worker-spectral-v3` | $\Delta$-Complex FEM, Pulling Triangulation & Theorem A Author (`share`) | `Spectral/{IntrinsicDeltaComplex,SimplexFEM,PullingTriangulation,TheoremA,CheegerMixingAndChung}.lean` | `W2` |
| `@worker-rough-doubling-v3` | Theorem C, Sharp Calibration, Broom & Dimension Optimality Author (`share`) | `Doubling/TheoremC.lean`, `RoughTransport/SharpCalibration.lean`, `BoundaryRoughCD/{TheoremD,IcosahedronAndNets,DimensionOptimality,GraphTransfer}.lean` | `W3` |
| `@worker-canonical-3d-v3` | $P_{\mathrm{can}}(I_1)$, Spherical Ring Lemma, Theorem B, $B_q/A_L$ & $E_{2q}$ Author (`share`) | `Midsphere3/{CanonicalI1Witness,SphericalRingLemma,DualCapsAndSandwich,BipyramidAndAntiprism,EquatorialSeparation}.lean` | `W4` |
| `@worker-families-checks-v3` | $\partial Q_d$ Gap, $P_{\mathrm{trig}}(2q)$ Exterior Algebra, Invariants & Checks Author (`share`) | `Spectral/HypercubeSpectralLoss.lean`, `Families/{AnalyticalFamilies,Trigonometric4Polytope,RealizationInvariants}.lean`, `Checks/AlexandrovSpectralChecks.lean` | `W5` |
| `@verifier-analytic-v3` | Adversarial Analytic / Spectral / Continuum Challenger & Auditor (`inherit`) | Read-only + scratch refutation tests on `W1`, `W2`, `HypercubeSpectralLoss` | After `W1`, `W2`, `W5`, `W6` |
| `@verifier-geometric-v3` | Adversarial Polytope / Midsphere / Witness / Kernel Auditor (`inherit`) | Read-only + `#audit_wiring` + concrete-module `leanchecker` on `W3`, `W4`, `W5`, `W6` | After `W3`, `W4`, `W5`, `W6` |
| `monitor` | Stall Monitor (`inherit`, loads `swarm_monitor` skill ONLY) | None | Continuous |

### 3.2 Anti-Swap Sequential Wave Execution Protocol

1. **Worktree Cache Sync**: Every `workspace: "share"` worker runs `bash tools/sync_lake_cache.sh` immediately upon activation so `.lake` `.olean` caches from `ce40626` are reused without recompiling `Mathlib` or `TauCeti`.
2. **Strict One-Slot Discipline**: `@coordinator` activates **one** author wave at a time (`W1` $\to$ verify & `--no-ff` merge & warm cache $\to$ `W2` $\to$ verify & merge $\to$ `W3` $\to$ verify & merge $\to$ `W4` $\to$ verify & merge $\to$ `W5` $\to$ verify & merge $\to$ `W6` final blueprint/report/kernel sign-off). All non-active workers remain in `swarm_wait` consuming zero RAM and zero tokens.

---

## §4. Twelve Zero-Trust Verification Gates (`L1`–`L12`)

Final sign-off is blocked unless **every** gate below passes with `0` defects:

1. **L1 (Zero-Warning Build, Header & Column Gate)**:
   - `LEAN_NUM_THREADS=2 lake build --wfail` builds `RoughRicciPolytopes` and `Checks` with `0` errors and `0` warnings; every `.lean` file has the exact 9-line AGPLv3 header + `module` + `public import ...` + `public section` and line width `<= 100`.
2. **L2 (Zero Sorry / Zero Custom Axioms & Full Constant Census)**:
   - `LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh` and `verify_blueprint.py axioms` confirm `0` forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `opaque`, `maxHeartbeats`), and every constant (including `private` helpers) under `RoughRicciPolytopes.*` and `Checks.*` depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`.
3. **L3 (Concrete-Module `leanchecker` Kernel Replay)**:
   - Sequential execution of `LEAN_NUM_THREADS=2 lake env leanchecker <Concrete.Module>` exits `0` across **every** concrete `.lean` module in `RoughRicciPolytopes/` and `Checks/` (skipping empty barrel roots `RoughRicciPolytopes.lean` and `Checks.lean` per `lean4_mathlib_gotchas.md` §10).
4. **L4 (Junk-Value & Support Positivity Vigilance)**:
   - Every denominator (`D_V`, `D_{\partial P}`, `\ell_{\min}`, `a_w(\sigma)`, `m_V(\{v\})`, `m_{\mathrm{bar}}(\{v\})`, `M_{\mathrm{deg}}`, `r_{\mathrm{mid}}`, `\mathcal{H}^{d-1}(\partial P)`, `\|u_1 \wedge u_3\|_2`, `\|u_2\|_2`) is paired with a proved strict positivity theorem (`0 < ...`), and `Measure.support m_V = univ` / `Measure.support m_bar = univ` are proved unconditionally.
5. **L5 (Pruned Proof-Term Wiring `#audit_wiring` — Anti-Facade Gate)**:
   - `thm_poincare_spectral_gap` transitively depends on `thm_boundary_poincare_pi_sq`, `lem_simplex_fem_mass_grad`, `lem_lip_extension_slope_deltaComplex`, and `exists_pullingTriangulation`.
   - `thm_3d_canonical_spectral_sandwich` transitively depends on `lem_cauchy_planar_slice_diam`, `thm_spherical_ring_lemma`, `lem_dual_facet_caps_disjoint`, and `thm_poincare_spectral_gap`.
   - `thm_bishop_gromov_polytopal` transitively depends on `thm_boundary_bishopGromov`, `lem_exact_conical_ball`, and `thm_tangentCone_crofton_link`.
   - `thm_calibrated_rough_curvature` transitively depends on `thm_boundary_curvatureDimension_zero`, `roughCD_of_voronoiDiscretization`, and `thm_sharp_vacuity_calibration` (blocking trivial `h >= D_V` mixture facades).
6. **L6 (Zero Uninstantiated Geometric Typeclasses & Binder Audit)**:
   - Standalone meta-check (`lean4_mathlib_gotchas.md` §9) confirms **zero** `[class]` or hidden geometric hypothesis binders on Theorems A, C, D, `thm_sharp_vacuity_calibration`, `prop_bounded_ratio_calibration`, `prop_dimension_optimality_nets`, `prop_hypercube_d5_loss`, or `thm_realization_invariants`, with `CanonicalMidsphere3 P` restricted strictly to §3 results.
7. **L7 (Mandatory Kernel-Checked Instantiation & Separation Witnesses in `Checks/AlexandrovSpectralChecks.lean`)**:
   - Kernel-checked proofs that: (i) `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$) inhabits `CanonicalMidsphere3`, `IntrinsicDelaunay3`, and strong midsphere non-vacuity ($r_{\max}/r_{\mathrm{mid}} < \pi/8$); (ii) `geodesicIcosahedron 2..4` inhabit calibrated $K=0$ non-vacuity ($\kappa_0 < 1/4, \kappa_s < 1/2$, and $\kappa_0(I_3), \kappa_0(I_4) < (\sqrt{2}-1)/2$); (iii) `geodesicIcosahedron 32` inhabits `prop_dimension_optimality_nets` refuting $N = 3/2 < 2$; (iv) `broomGraph q M` and `equatorialCycle q` inhabit $\rho_{\mathrm{vol}} = 1$ sharp separation; and (v) `T_3..T_5`, `\beta_3..\beta_4`, `Q_3..Q_4`, `B_q`, `A_L`, and `P_{\mathrm{trig}}(2q)` match `benchmarks_v3.json`.
8. **L8 (Read-Only Manuscript & Benchmark Dataset Integrity)**:
   - `shasum -a 256` confirms `AlexandrovSpectralPolytopes-2026.tex` (`1fee87448c32739ed86f7c4137c01f8a4c27adc0d99fab90c3253bcccaac3013`), `AlexandrovSpectralPolytopes-2026.pdf` (`5e404cef56fc328527352349041e045fdedd05d4ae975678ee5cbe3f529288ac`), `benchmarks_v3.json` (`b9a83c28a8a1f07c21da848eca4c00eb4c46d5d72532b4b902f3b9a89a16aa8b`), and both `RoughRicciPolytopal-Nov26.tex` baselines remain untouched.
9. **L9 (`gemma4:12B` `T0` Provenance & Anti-Swap Compliance)**:
   - `python3 tools/check_gemma_provenance.py` exits `0` across all `-- tier: T0` lemmas, and swap usage never exceeded `10240M` during any wave.
10. **L10 (`100%` Green `leanblueprint` Website, DOT & Print PDF)**:
    - `verify_blueprint.py audit` followed by `build_dep_graph.py full --pdf-out report/blueprint_dep_graph_v3.pdf --require-all-green` exits `0` with `100%` `#1CAC78` (proved) / `#B0ECA3` (definition) nodes, `0` `#A3D6FF` / `#9CEC8B` unproved nodes, and `0` `plasTeX` `ERROR:` lines.
11. **L11 (`5+1`-Page Executive Report & Visual Inspection)**:
    - `report_tool.py compile-and-verify --tex-path report/executive_report_v3_2026.tex --max-total-pages 6` exits `0` (`<= 5` pages main text + `1` portrait `blueprint_dep_graph_v3.pdf` appendix page, `0` `Overfull \hbox`, `0` undefined refs), with every page visually inspected as PNGs via `read_file`.
12. **L12 (Formalization-to-Paper Triage Log in `AUDIT_V3_2026.md`)**:
    - Per `multi_agent_harness.md` §5, document any subtle formalization-vs-manuscript finding under the 3-tier rubric (*informal proof gap*, *missing guard*, or *harmless modeling convention*) so when Appendix A (`sections_v3/09_appendix_lean.tex`) is later uncommented in `AlexandrovSpectralPolytopes-2026.tex`, its Lean commit hash, LOC, declaration count, and coverage table drop in with 100% precision.
