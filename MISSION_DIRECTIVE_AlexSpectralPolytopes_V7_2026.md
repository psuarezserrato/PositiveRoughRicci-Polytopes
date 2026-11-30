# MISSION DIRECTIVE (V7): Unconditional Lean 4 Formalization of *Alexandrov Comparison and Spectral Geometry of Polytopal Graphs* (`AlexandrovSpectralPolytopes-V7-2026.tex`)

- **Target Lean Repository**: `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`
  - **Inherited Verified Checkpoints**:
    1. `feat/alexandrov-polytopal-2026` (`ce40626`, `24` `.lean` files, `42,092` LOC, `0 sorryAx`): foundational `RoughTransport`, `Polytopes`, `BoundaryRoughCD/JungVoronoi`, `BoundaryAlexandrov/{SmoothApproximation,SmoothHypersurfaceCD,BoundaryCDAndRCD}`, `SphereCD`, and `Midsphere3/{PlanarThreeConnected,PolarMidsphereAndBalancing}`.
    2. `feat/alexandrov-spectral-v3-2026` (`b50bde4`, `43` `.lean` files, `115,188` LOC, `0 sorryAx` on landed Waves `W1`–`W4`, with V3 `W5` in progress): already lands `BoundaryBishopGromov`, `BoundaryPoincare`, `SkeletonPathStretch`, `Spectral/{IntrinsicDeltaComplex,SimplexFEM,PullingTriangulation,TheoremA,CheegerMixingAndChung}`, `Doubling/TheoremC`, `RoughTransport/SharpCalibration`, `BoundaryRoughCD/{TheoremD,IcosahedronAndNets,DimensionOptimality,GraphTransfer}`, and `Midsphere3/{CanonicalI1Witness,SphericalRingLemma,DualCapsAndSandwich,BipyramidAndAntiprism,EquatorialSeparation}`.
  - **Target V7 Working Branch**: `feat/alexandrov-spectral-v7-2026` branched cleanly from the completed V3 checkpoint on `feat/alexandrov-spectral-v3-2026` (`git checkout -b feat/alexandrov-spectral-v7-2026 feat/alexandrov-spectral-v3-2026`), preserving all verified modules intact and adding the V4–V7 mathematical upgrades additively in leaf/extension modules to keep `lake build` blast radius minimal.
- **Source V7 Manuscript (Read-Only)**:
  - Standalone LaTeX: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/AlexandrovSpectralPolytopes-V7-2026.tex` (Pablo Suárez-Serrato, *"Alexandrov comparison and spectral geometry of polytopal graphs"*, `2,957` lines, `286,944` bytes, SHA-256 `d58d28b2b45bcfc89fa12677b569eac7ee1efdbdd31c8fa77ee82e7ee3276c7b`).
  - Compiled Dark-Preview PDF: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/AlexandrovSpectralPolytopes-V7-2026.pdf` (`73` pages, `1,343,926` bytes, SHA-256 `bb87dd1a9582fe76254a606567dfe4864375a277053de9ce22b6bcc5533b9b58`).
  - V7 Verification Ledger & Gate Script (Read-Only): `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/SWARM_AUDIT_V7.md` (`fa0c3c9b333c99b0232f8a5d9b6d8bd5cb074e1ca65cda762105f66627b66dad`) and `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/scripts/audit_manuscript_v7.py` (`a42822e106ba699caf305a3790c75b7f18859da68fa6d1db184b880faf04fd54`).
- **Certified V7 Benchmark Reference Dataset (`32` Polytopes, Read-Only)**:
  - Dataset JSON: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/data/benchmarks_v7.json` (file SHA-256 `6c1ea2808227c35f07c0e79e937e41b2e419a57585641fe72a59a5e5712b7cc7`, canonical `payload_sha256` `f511d279e072af1365a97a56146fb7a9c2dfb3a3124671c1542d59ce0b7e4621`).
  - Generator Script: `/Users/pablosuarez/.gemini/antigravity/scratch/rough-ricci-polytopal-graphs/scripts/compute_polytope_benchmarks_v7.py` (SHA-256 `adabd56c277521c9f8c275836f006a2a922033ad07b2597c2c83ecc54e7d71b3`).
- **Toolchain & Locked Dependency Pins (Do Not Upgrade or Unpin)**:
  - `lean-toolchain`: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
  - `TauCeti`: `https://github.com/TauCetiProject/TauCeti` @ `v4.36.0` (`rev = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"`)
  - `mathlib`: `https://github.com/leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (inherited from `TauCeti`)
- **Non-Negotiable Formalization Mandate (`.agents/rules/lean-integrity.md`)**:
  - **`0 sorry`, `0 admit`, `0` custom `axiom`s, `0 unsafe`, `0 implemented_by`, `0 native_decide`, `0 opaque`, `0 maxHeartbeats`**.
  - **Zero Uninstantiated Geometric Typeclasses & Mandatory Kernel Witnesses**:
    - **V7 Headline MainTheorems B and C** (`thm_calibrated_rough_curvature_v7` Parts 1–5, `thm_realization_invariants` Parts 1–4), together with `prop_poincare_spectral_gap` (Proposition 11), `prop_bishop_gromov_polytopal` (Proposition 18), `lem_radial_bilipschitz` (Lemma 3), `lem_bilipschitz_rough_cd_transfer` (Lemma 5), `thm_BS_B_positive_consequences` (Theorem 8), `thm_sharp_vacuity_calibration` (Theorem 19), `prop_bounded_ratio_calibration` (Proposition 20), `lem_jung_voronoi_radius_v7` (Lemma 22, Euclidean & Spherical Jung), `cor_spherical_proj_consequences` (Corollary 23), `cor_combinatorial_nonvacuity` (Corollary 24), `cor_graph_multiplicative_rough_cd_v7` (Corollary 25, Parts 1–3: non-negative **and** positive rough curvature transfer to $G(P)$), `prop_rough_cd_median_shell_expander` (Proposition 26), `prop_dimension_optimality_nets` (Proposition 29), and `prop_hypercube_d5_loss` (Proposition 14), MUST be proved **100% unconditionally** in Lean 4 without `[class]` or `variable [...]` escape hatches.
    - **Explicit Scoped Geometric Structures & Mandatory Non-Vacuity Instantiation Witnesses**:
      1. `CanonicalMidsphere3 P` is passed explicitly on **V7 MainTheorem A** (`thm_3d_canonical_spectral_sandwich_v7`), **Proposition 16** (`prop_pos_roughBS_3polyhedra_v7`), and **Corollary 17** (`cor_pos_roughBS_consequences`), leaving Koebe–Andreev–Thurston circle-packing existence as documented future work. It MUST be instantiated unconditionally in the Lean kernel on `Cube3`, `canonicalBipyramid q` ($q \ge 4$), `canonicalStackedAntiprism L` ($P_{\mathrm{can}}(A_L)$ for all $L \ge 3$), **and** the 42-vertex closed-form strong-regime witness `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$ over $\mathbf{Q}(\sqrt{5})$).
      2. `IntrinsicDeltaComplex P` / `IntrinsicDelaunay3 P` MUST be instantiated unconditionally by every pulling triangulation (`exists_pullingTriangulation` for all $d \ge 3$) **and**, for acute/non-obtuse $d = 3$ Delaunay non-negative conductances, by `Cube3`, `geodesicIcosahedron k` ($I_k$), `geodesicOctahedron k` ($O_k$), and `canonicalIcosahedronI1`.
      3. Every theorem carrying quantitative geometric hypotheses — including intermediate-scale ball growth (`prop_dimension_optimality_nets`), bounded degree + canonical circumradius conformal Poincaré comparison (`thm_3d_canonical_spectral_sandwich_v7` Part 2), $\tau(G)$-only triangulation walk bounds & moderate-distortion Diaconis–Stroock dominance (`thm_3d_canonical_spectral_sandwich_v7` Part 3 & `rem_diaconis_stroock_comparison`), antiprism-tentacle $\Theta(N_V^{-1})$ walk gap at $\tau \to \infty$ (`antiprismTentacle H_{n, s}`), positive rough-curvature graph non-vacuity $\Delta(P) > \Lambda_G^S h_{G, 0}^S$ (`cor_graph_multiplicative_rough_cd_v7` Part 3), median-shell concentration (`prop_rough_cd_median_shell_expander`), and high-diameter non-vacuity in dimensions $3$ and $4$ (`geodesicOctahedron 3..4`, `prolateSpheroidHex3`, `prolateSpheroidIco4`) — MUST come with **kernel-checked concrete witnesses** in `Checks/AlexandrovSpectralV7Checks.lean` proving its hypothesis class is inhabited and non-vacuous.
  - Every exported theorem in `RoughRicciPolytopes/MainAlexandrovSpectralV7_2026.lean` (re-exported from `RoughRicciPolytopes.lean`) must pass `#print axioms` showing strictly a subset of `{propext, Classical.choice, Quot.sound}`, replay cleanly on all concrete modules under `LEAN_NUM_THREADS=2 lake env leanchecker`, link into a `100%` green `leanblueprint` DAG, and be summarized in a `<= 6`-page executive report (`<= 5` pages main text + `1` portrait blueprint-DAG appendix page).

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
       --output /tmp/v7_blueprint_colors.json

     PATH="$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 python3 ~/.gemini/config/skills/lean-blueprint-autoformalization/scripts/verify_blueprint.py axioms \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --extra-imports RoughRicciPolytopes.MainAlexandrovSpectralV7_2026 Checks.AlexandrovSpectralV7Checks \
       --output /tmp/v7_blueprint_axioms.json

     PATH="$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 python3 ~/.gemini/config/skills/lean-blueprint-autoformalization/scripts/verify_blueprint.py audit \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --report-tex report/executive_report_v7_2026.tex \
       --output /tmp/v7_blueprint_audit.json
     ```

2. **`leanblueprint-dep-graph`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/skills/leanblueprint-dep-graph/SKILL.md`
   - **Purpose**: Pre-validates `\label{...}` and `\uses{...}` in `blueprint/src/content.tex` (catching `plasTeX` silent label drops and cycles), builds `blueprint/web/dep_graph_document.html` with offline inline-SVG rendering, exports publication-styled `blueprint/dep_graph.dot` and portrait-ready `report/blueprint_dep_graph_v7.pdf` (`nodesep=0.08, ranksep=1.15, fontsize=20`), and compiles two-pass `blueprint/print/print.pdf`.
   - **CRITICAL Sequencing Rule (`leanblueprint-dep-graph/SKILL.md` Common Mistake #4)**: Always run `build_dep_graph.py full` **after** `verify_blueprint.py audit` (because `verify_blueprint.py audit` runs raw `leanblueprint web`, overwriting the offline SVG patch), and re-run `report_tool.py compile-and-verify` afterwards so `executive_report_v7_2026.pdf` embeds the latest `blueprint_dep_graph_v7.pdf`:
     ```bash
     PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     uv run python3 ~/.gemini/config/skills/leanblueprint-dep-graph/scripts/build_dep_graph.py full \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --pdf-out report/blueprint_dep_graph_v7.pdf \
       --nodesep 0.08 \
       --ranksep 1.15 \
       --fontsize 20 \
       --require-all-green \
       --output /tmp/v7_dep_graph_full.json
     ```
     *(If `blueprint/web/` is gitignored while `blueprint/web/dep_graph_document.html` is tracked, stage updates with `git add -f blueprint/web/dep_graph_document.html`.)*

3. **`lean-executive-report`**
   - **Skill Path**: `/Users/pablosuarez/.gemini/config/skills/lean-executive-report/SKILL.md`
   - **Purpose**: Collects live kernel/LOC/blueprint metrics (`report_tool.py metrics`), initializes from `resources/executive_report_template.tex` (`report_tool.py init-tex`), compiles in two passes enforcing `<= 6` total pages (`<= 5` pages main body + `1` portrait appendix page embedding `report/blueprint_dep_graph_v7.pdf`) and `0` `Overfull \hbox` (`report_tool.py compile-and-verify`), followed by mandatory page-by-page visual PNG inspection via `read_file`:
     ```bash
     PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     LEAN_NUM_THREADS=2 uv run python3 ~/.gemini/config/skills/lean-executive-report/scripts/report_tool.py metrics \
       --repo-root /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes \
       --test-files Checks/GeoTransportChecks.lean Checks/PolytopeChecks.lean Checks/AlexandrovSpectralChecks.lean Checks/AlexandrovSpectralV7Checks.lean \
       --output /tmp/v7_report_metrics.json

     PATH="$HOME/.local/bin:/Library/TeX/texbin:/opt/homebrew/bin:$PATH" \
     uv run python3 ~/.gemini/config/skills/lean-executive-report/scripts/report_tool.py compile-and-verify \
       --tex-path /Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes/report/executive_report_v7_2026.tex \
       --max-total-pages 6 \
       --output /tmp/v7_report_verify.json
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
   - At most **1 active frontier Lean build worker** + **1 `gemma4:12B` daemon check slot** may run concurrently; all other swarm workers MUST stay parked on `swarm_wait` until `@coordinator` activates their wave. Never run two `lake build` processes concurrently against shared `.lake` artifacts, and stagger verifiers sequentially (`@verifier-analytic-v7` -> `@verifier-geometric-v7`).
4. **Tiered `gemma4:12B` (`T0`) Routing & 5-Retry Escalation**:
   - Tag discrete, finite-sum, trigonometric-polynomial, rational-orthogonal ($Q_{\mathrm{rot}} \in SO(3)$), Carathéodory, `SimpleGraph`, and finite-matrix algebraic helpers with `-- tier: T0` and route them through `tools/gemma_loop.py` (`num_ctx=4096` or repository-configured `T0` budget, `keep_alive=0`, `OLLAMA_NUM_PARALLEL=1`, `temperature=1.0`, `top_p=0.95`, `top_k=64`).
   - Escalate any subgoal failing `> 5` `gemma4:12B` attempts immediately to the frontier model, recording provenance in `.agents/gemma_usage.jsonl` and verifying with `python3 tools/check_gemma_provenance.py`.
5. **File Header, Module System & Column Hygiene**:
   - Every `.lean` file MUST start with the exact 9-line AGPLv3 non-commercial header followed by `module`, `public import ...`, and `public section` (or `@[expose] public section` on shared definition interfaces), keeping every line `<= 100` columns.

---

## §1. Audit of Inherited V3 Checkpoint vs. New V4–V7 Mathematical Progress

### 1.1 Already Verified & Compiled in `feat/alexandrov-spectral-v3-2026` (`b50bde4` + V3 `W5` — DO NOT REWRITE)

All `43` modules (`115,188` LOC, `0 sorryAx`) already compiled in `.lake/build` on `feat/alexandrov-spectral-v3-2026` (together with V3 `W5` `HypercubeSpectralLoss`, `AnalyticalFamilies`, `Trigonometric4Polytope`, `RealizationInvariants`, and `Checks/AlexandrovSpectralChecks`) MUST be reused in place without editing foundational hub files:

| Inherited Layer (`RoughRicciPolytopes/`) | Verified Declarations Ready to Import |
|---|---|
| `Interfaces.lean` & `RoughTransport/{PerturbedWasserstein,DiscretizationStability,RoughBonnetMyers,VacuityAndCouplings,SharpCalibration}.lean` | `ConvexPolytope`, `RoughCurv`, `RoughCD`, `RoughCDs`, `RoughLambdaCD` ($K = 0$), `RoughLambdaCDs` ($K = 0$), `thm_BS_Stability`, `roughCD_of_voronoiDiscretization`, `thm_Bonciocat_BM`, `thm_sharp_vacuity_calibration`, `broomGraph`, `prop_bounded_ratio_calibration` |
| `Polytopes/{SkeletonAndFaces,RadialAndSchlegel,IntrinsicBoundary,SkeletonPathStretch}.lean` & `BoundaryAlexandrov/*` | `schlegelEmbedding`, `lem_comb_vs_met_diam`, `BoundaryPolytopeMMS P`, `thm_boundary_alexandrov_cd` (`CD(0, d-1)`, `RCD(0, d-1)`, essentially nonbranching), `thm_boundary_bishopGromov`, `thm_tangentCone_crofton_link`, `lem_exact_conical_ball`, `thm_boundary_poincare_pi_sq` |
| `Spectral/{IntrinsicDeltaComplex,SimplexFEM,PullingTriangulation,TheoremA,CheegerMixingAndChung,HypercubeSpectralLoss}.lean` | `IntrinsicDeltaComplex`, `IntrinsicDelaunay3`, `lem_simplex_fem_mass_grad`, `lem_lip_extension_slope_deltaComplex`, `exists_pullingTriangulation`, `thm_poincare_spectral_gap` (V7 Prop. 11), `prop_spectral_convergence` (V7 Prop. 12), `cor_cheeger_conductance`, `cor_mixing_time`, `cor_chung_diameter`, `cor_quasi_uniform_scaling` (V7 Cor. 13), `prop_hypercube_d5_loss` (V7 Prop. 14) |
| `Doubling/TheoremC.lean` & `BoundaryRoughCD/{JungVoronoi,TheoremD,IcosahedronAndNets,DimensionOptimality,GraphTransfer}.lean` | `thm_bishop_gromov_polytopal` (V7 Prop. 18), `lem_jung_voronoi_radius` (Euclidean part), `thm_calibrated_rough_curvature` ($K = 0$ Parts 1–4), `cor_combinatorial_nonvacuity` (V7 Cor. 24), `geodesicIcosahedron`, `lem_geodesic_icosahedron_acuteness` (V7 Lem. 27), `thm_icosahedron_half_chord_table` (V7 Tab. 1), `prop_asymptotic_vanishing` (V7 Prop. 28), `prop_dimension_optimality_nets` & `thm_I32_dimension_optimality_witness` (V7 Prop. 29), `cor_graph_multiplicative_rough_cd` ($K = 0$ Parts 1–2) |
| `SphereCD/*`, `Midsphere3/{PlanarThreeConnected,PolarMidsphereAndBalancing,CanonicalI1Witness,SphericalRingLemma,DualCapsAndSandwich,BipyramidAndAntiprism,EquatorialSeparation}.lean`, `Families/*` | `sphere_curvatureDimension`, `sphere_curvatureDimensionInfinity`, `thm_Steinitz_geometric`, `CanonicalMidsphere3`, `canonicalIcosahedronI1` & `prop_canonical_I1_witness` (V7 Prop. 15), `lem_cauchy_planar_slice_diam`, `thm_spherical_ring_lemma`, `canonicalBipyramid`, `stackedAntiprism`, `thm_realization_invariants` (V7 MainTheorem C) & `lem_ptrig_exterior_altitude_identity` |

### 1.2 Summary of V4–V7 Advancements Beyond V3 (Target V7 Formalization Delta)

Across manuscript revisions V4, V5, V6, and V7 (`AlexandrovSpectralPolytopes-V7-2026.tex`, `d58d28b2...`), six major mathematical pillars were added or sharpened beyond V3:

1. **Radial Bi-Lipschitz Geometry & General-$K$ Multiplicative-Additive Rough Curvature Transfer (§2.1–2.2)**:
   - **Lemma 3 (`lem:radial-bilipschitz`)**: Exact radial-projection bi-Lipschitz sandwich $\frac{r_{\mathrm{in}}}{\rho} d_S \le d_{\partial P} \le \frac{R_{\mathrm{out}}^2}{\rho r_{\mathrm{in}}} d_S$ for any interior center $p_0 \in \operatorname{int}(P)$ with $B_{\mathbf{R}^d}(p_0, r_{\mathrm{in}}) \subset P \subset B_{\mathbf{R}^d}(p_0, R_{\mathrm{out}})$, plus spherical path diameter $\ell_S \cdot \Delta(P) \le \operatorname{diam}(V', d_{G'}^{\mathrm{path}})$ in **Lemma 2 (`lem:comb-vs-met-diam`)**.
   - **Definition 6 (`def:lambda-h-CD`) & Lemma 5 (`lem:bilipschitz-rough-cd-transfer`)**: Full general-$K \in \mathbf{R}$ weak and strong $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ formulation via $\theta_{\Lambda, h}(x_0, x_1)$, together with the general-$K \ge 0$ bi-Lipschitz transfer lemma proving that $\alpha d_1 \le d_2 \le \beta d_1$ on $(V, d_1, m)$ ($\operatorname{supp} m = V$) transfers weak/strong $h_1\text{-}\mathsf{CD}(K_1, N)$ to weak/strong $(\beta/\alpha, \beta h_1)\text{-}\mathsf{CD}(K_1/\alpha^2, N)$ on $(V, d_2, m)$ and yields the strict finite-space rough Bonnet–Myers bound $\operatorname{diam}(V, d_2) < \Lambda(\pi\sqrt{(N-1)/K_2} + h_2)$ for $K_2 > 0, N > 1$.
   - **Remark 1 (`rem:edge-length-scale-2L`)**: Edge-midpoint $2 L$ scale calibration and the 2562-vertex $I_4$ projected-path-metric counterexample ($\operatorname{diam}(V', d_{G'}^{\mathrm{path}}) > \pi + 2 L_S$, refuting pure additive $\Lambda = 1$ strong $(2 L_S)\text{-}\mathsf{CD}^s(1, 2)$).
2. **Complete Bonciocat–Sturm & Bonciocat Positive Rough-Curvature Toolkit (§2.2 & §4.3)**:
   - **Theorem 8 (`thm:BS-B-positive-consequences`)**: Unconditional formalization of all five consequences of positive rough curvature: (1) $h$-Talagrand inequality (`[BS:09]`, Prop. 6.1), (2) Marton-coupling sub-Gaussian measure concentration (`[BS:09]`, Prop. 6.2), (3) Bobkov–Götze Lipschitz exponential integrability (`[BS:09]`, Thm. 6.3, parameter $\xi > 0$), (4) scale-covariant rough Brunn–Minkowski inequality (`[B:14]`, Thm. 4.3, slack $\zeta > h$, $K \in \mathbf{R}$), and (5) rough Bonnet–Myers (`[B:14]`, Cor. 4.5).
   - **Corollary 17 (`cor:pos-roughBS-consequences`)**: Instantiation of all five inequalities on 3D canonical midspheres $(V', d_S, m_V)$ at $K = 1/r_{\mathrm{mid}}^2, N = 2$, with verified non-vacuity thresholds on $P_{\mathrm{can}}(I_1), P_{\mathrm{can}}(I_2), P_{\mathrm{can}}(I_3), P_{\mathrm{can}}(I_4)$.
3. **Sharpened 3D Canonical Spectral Theory, Diaconis–Stroock Crossover & Tentacle Triangulations (§4.2–4.3)**:
   - **MainTheorem A (`thm:3d-canonical-spectral-sandwich`)**: Compactness zero-block proof of the Spherical Ring Lemma + **two-sided $t_v^2$-conformal Poincaré comparison** (`eq:canonical-conformal-poincare`); degree packing bound $\deg_G(v) < \pi(1 + \tau(G))$ (removing $\delta_0$ under $\tau_0$), canonical circumradius bound $R_{\mathrm{can}}(G)^2 \le 1 + 12\tau(G)^2/N_V$, Cauchy–Binet stiffness bound $\le \frac{\sqrt{3}}{2}\tau(G)$, and sharpened **$\tau(G)^{-3}$** random-walk lower bound (`eq:canonical-tau-rw-lb`):
     $$\gamma\bigl(K_{\mathrm{RW}}(G)\bigr) \ge \frac{\pi^2\,t_{\min}(G)^2}{4\,D_{\mathrm{can}}(G)^2\,\tau(G)} \ge \frac{3}{(7 N_V - 8)\,\tau(G)^3\,\bigl(1 + 12\,\tau(G)^2 / N_V\bigr)}.$$
   - **Remark 3 (`rem:diaconis-stroock-comparison`)**: Universal shortest-path Diaconis–Stroock bound $\gamma(K_{\mathrm{RW}}(G)) \ge (|E|\Delta)^{-1} > 2/(\delta_{\max} N_V^2)$ (`> (3 N_V^2)^{-1}` on planar triangulations) and exact two-branch moderate-distortion dominance $\tau(G)^3(1 + 12\tau(G)^2/N_V) \ll \delta_{\max} N_V \iff \tau(G) \ll \min\{(\delta_{\max} N_V)^{1/3}, (\delta_{\max} N_V^2)^{1/5}\}$.
   - **Example 1 (`ex:canonical-bipyramid-and-antiprism` Parts 2–3 & `tab:antiprism-distortion`)**: Closed-form canonical stacked antiprisms $P_{\mathrm{can}}(A_L)$ on $\frac{1}{4}(x^2 + y^2) + z^2 = 1$ (even-$L$ $R_{\mathrm{can}} = \sqrt{2}$, odd-$L$ $R_{\mathrm{can}} = 2$, exact hyperbolic-cosine $\tau(A_L)$ formula) **and** bounded-degree antiprism-tentacle triangulations $H_{n, s}$ ($\delta_{\max} = 8$, $\gamma(K_{\mathrm{RW}}(H_{n, s})) = \Theta(N_V^{-1})$ while $\tau(H_{n, s}) \to \infty$).
   - **Proposition 16 (`prop:pos-roughBS-3polyhedra` Part 5)**: Streamlined $E_2$ strong/weak separation + `thm_BS_Stability` / $S^1$ Sturm characterization refutation along $E_{2q}$.
4. **General-Dimension Spherical Jung Bound & Positive Rough Curvature in Every $d \ge 3$ (§5.3)**:
   - **Lemma 22(2) (`lem:jung-voronoi-radius`(2))**: Unconditional $0 < R_S(P; p_0, \rho) < \frac{\pi}{2}\rho$ and simplicial **Spherical Jung Bound** $R_S(P; p_0, \rho) \le \rho\arcsin\bigl(\sqrt{\frac{2(d-1)}{d}}\sin\frac{L_S}{2\rho}\bigr)$.
   - **MainTheorem B(5) (`thm:calibrated-rough-curvature`(5)) & Corollary 23 (`cor:spherical-proj-consequences`)**: Strictly positive rough curvature $K_S = (d - 2)/\rho^2 > 0$ at dimension $d - 1$ on $(V', d_S, m_V^S) \subset S^{d-1}(p_0, \rho)$ ($D_{V'}^S \ge \pi\rho - R_S$), yielding all five `[BS, B]` positive-curvature inequalities in every dimension $d \ge 3$ (and linear-objective $O(d^{-1/2})$ sub-Gaussian concentration on centered well-rounded polytopes, formalized alongside §1's simplex-method connection!).
5. **Positive Rough Curvature Transfer to $G(P)$ & Intrinsic Median-Shell Expander Exclusion (§5.3)**:
   - **Corollary 25(3) (`cor:graph-multiplicative-rough-cd`(3))**: Pulling $m_V^S$ back to $V$ transfers `MainTheorem B(5)` via `lem:radial-bilipschitz` and `lem:bilipschitz-rough-cd-transfer` to strictly positive rough Ricci curvature $K_{\mathrm{path}}^S = (d - 2)/r_{\mathrm{in}}^2 > 0$ on $(V, d_G^{\mathrm{path}}, m_V^S)$ and $K_G^S = (d - 2)\ell_{\max}^2 / r_{\mathrm{in}}^2 > 0$ on $(V, d_G, m_V^S)$, with combinatorial rough Bonnet–Myers $\Delta(P) < \Lambda_G^S(\pi r_{\mathrm{in}}/\ell_{\max} + h_{G, 0}^S)$ and asymptotic non-vacuity on $I_k, O_k$.
   - **Proposition 26 (`prop:rough-cd-median-shell-expander`)**: Intrinsic median-shell lower bound $m(B(x_0, R_{1/2}/2)) \ge c_*(\Lambda, N) = \frac{1}{2}(t_0/2)^{N'}$ (`c_*(1, 4) = 2^{-39}`) under weak $(\Lambda, h)\text{-}\mathsf{CD}(0, N)$ for $h \le t_0\Lambda R_{1/2}$, two-point sharpness, and intrinsic exclusion of bounded-degree $\phi_0$-vertex expanders under bounded $\rho_{\mathrm{vol}}$.
6. **Balanced 32-Polytope Certified Benchmarks Across $d = 3$ and $d = 4$ (Appendix A)**:
   - Formalization of acute dyadic geodesic octahedra `geodesicOctahedron k` ($O_3$ `Weak only`, $O_4$ `Weak+Strong` $\dagger$), 3D prolate-spheroid hexagonal hulls `prolateSpheroidHex3` ($E_3(8, 23), E_3(20, 59)$), and 4D rational-$SO(3)$ prolate-spheroid icosahedral hulls `prolateSpheroidIco4` ($E_4(10, 29), E_4(24, 71)$ — concrete kernel-checked non-vacuous $K = 0$ rough-curvature witnesses in dimension $d = 4$!), synchronized against `benchmarks_v7.json` (`6c1ea280...`).

### 1.3 Complete V7 Manuscript-to-Lean Traceability Matrix (`AlexandrovSpectralPolytopes-V7-2026.tex`)

| V7 Manuscript Section & Label | Mathematical Statement in `AlexandrovSpectralPolytopes-V7-2026.tex` | Target Lean 4 Module & Exported Declarations | Status / Wave |
|---|---|---|---|
| **§1** (`sec:intro`, simplex-method paragraph) | Lipschitz pullback bound $\|\langle c, \Pi_{p_0, \rho}^{-1}(\cdot)\rangle\|_{\mathrm{Lip}(d_S)} \le \frac{R_{\mathrm{out}}^2}{\rho r_{\mathrm{in}}}\|c\|_2$ & $O(d^{-1/2})$ sub-Gaussian linear-objective concentration on $(V', d_S, m_V^S)$ | `BoundaryRoughCD/SphericalProjectionCD.lean`: `cor_linear_objective_subgaussian_concentration` | `V7-W3` |
| **§2.1** `lem:G-hyperplane-embedding` (Lem. 1), `lem:comb-vs-met-diam` (Lem. 2), `lem:radial-bilipschitz` (Lem. 3), `thm:boundary-alexandrov-cd` (Thm. 4) | Schlegel embedding; $\ell_{\min}\Delta \le \operatorname{diam}(V, d_G^{\mathrm{path}})$ & $\ell_S\Delta \le \operatorname{diam}(V', d_{G'}^{\mathrm{path}})$; **radial bi-Lipschitz bounds** $\frac{r_{\mathrm{in}}}{\rho} d_S \le d_{\partial P} \le \frac{R_{\mathrm{out}}^2}{\rho r_{\mathrm{in}}} d_S$; Alexandrov $\mathsf{CD}(0, d-1)$ & $\mathsf{RCD}(0, d-1)$ | *Inherited* + new `Polytopes/RadialBiLipschitz.lean`: `lem_comb_vs_sphericalPath_diam`, `lem_radial_bilipschitz` | `V7-W1` |
| **§2.2** `def:h-rough-geodesic-space`..`def:lambda-h-CD` (Defs. 1–7), `lem:bilipschitz-rough-cd-transfer` (Lem. 5), `thm:BS_Stability` (Thm. 6), `thm:Bonciocat-discretization` (Thm. 7), `rem:edge-length-scale-2L` (Rem. 1), `thm:BS-B-positive-consequences` (Thm. 8) | **General-$K \in \mathbf{R}$ weak/strong $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$**; **general-$K \ge 0$ bi-Lipschitz rough-$\mathsf{CD}$ transfer & finite Bonnet–Myers**; $2 L$ edge scale & $I_4$ projected-path counterexample; **all 5 `[BS:09, B:14]` positive rough-curvature consequences** ($h$-Talagrand, Marton concentration, Lipschitz MGF, scale-covariant rough Brunn–Minkowski, rough Bonnet–Myers) | *Inherited* + new `RoughTransport/GeneralLambdaRoughCD.lean`, `RoughTransport/PositiveRoughConsequences.lean`: `RoughLambdaCDGen`, `RoughLambdaCDsGen`, `lem_bilipschitz_rough_cd_transfer`, `thm_BS_rough_talagrand`, `thm_BS_rough_concentration`, `thm_BS_rough_lipschitz_mgf`, `thm_Bonciocat_rough_brunn_minkowski`, `thm_BS_B_positive_consequences` | `V7-W1` |
| **§3.1–3.2** `lem:simplex-fem-mass-grad` (Lem. 9), `lem:lip-extension-slope` (Lem. 10), `prop:poincare-spectral-gap` (Prop. 11), `prop:spectral-convergence` (Prop. 12), `cor:cheeger-mixing-chung` (Cor. 13), `prop:hypercube-d5-loss` (Prop. 14) | Conforming $\Delta$-complex spectral transfer, refinement convergence, Cheeger/mixing/Chung/quasi-uniform scaling, continuum $\Theta(1)$ gap & $\Theta(d^5)$ cut loss on $Q_d$ | *Inherited in `Spectral/*` (`b50bde4` + V3 `W5`)* | Inherited |
| **§4.1–4.2** `prop:canonical-I1-witness` (Prop. 15), **`MainTheorem A`** (`thm:3d-canonical-spectral-sandwich`), `rem:diaconis-stroock-comparison` (Rem. 3), `ex:canonical-bipyramid-and-antiprism` (Ex. 1, Parts 1–3, `tab:antiprism-distortion`) | Closed-form $P_{\mathrm{can}}(I_1)$; **upgraded MainTheorem A**: $t_v^2$-conformal Poincaré (`eq:canonical-conformal-poincare`), $\deg_G < \pi(1+\tau)$, $R_{\mathrm{can}}^2 \le 1 + 12\tau^2/N_V$, Cauchy–Binet $\le \frac{\sqrt{3}}{2}\tau$, **$\tau^{-3}$ walk bound (`eq:canonical-tau-rw-lb`)** & $\Theta_{\tau_0}(N_V^{-1})$ under $\tau_0$ alone; **Diaconis–Stroock crossover `rem_diaconis_stroock_comparison`**; **exact canonical $P_{\mathrm{can}}(A_L)$** & **antiprism-tentacle triangulations $H_{n, s}$** ($\gamma = \Theta(N_V^{-1})$, $\tau \to \infty$) | *Inherited `Midsphere3/*`* + new `Midsphere3/CanonicalTauAndTentacles.lean`: `thm_3d_canonical_spectral_sandwich_v7`, `rem_diaconis_stroock_comparison`, `canonicalStackedAntiprism`, `antiprismTentacle`, `thm_antiprism_tentacle_fast_mixing_unbounded_tau` | `V7-W2` |
| **§4.3** `prop:pos-roughBS-3polyhedra` (Prop. 16), `cor:pos-roughBS-consequences` (Cor. 17), `rem:midsphere-vs-boundary` (Rem. 4) | Positive midsphere rough curvature, cap thresholds, streamlined $E_2$ / $E_{2q}$ $S^1$-stability separation; **all 5 functional/geometric consequences on canonical midspheres** + $P_{\mathrm{can}}(I_1..I_4)$ non-vacuity thresholds | *Inherited `EquatorialSeparation.lean`* + new `Midsphere3/MidsphereConsequences.lean`: `prop_pos_roughBS_3polyhedra_v7`, `cor_pos_roughBS_consequences`, `thm_I4_projected_path_fails_pure_additive` | `V7-W2` |
| **§5.1–5.2** `prop:bishop-gromov-polytopal` (Prop. 18), `thm:sharp-vacuity-calibration` (Thm. 19), `prop:bounded-ratio-calibration` (Prop. 20) | Boundary & Voronoi volume doubling, sharp vacuity calibration ($D$, $D/(4\Lambda)$, $D/2$), uniform two-point $\kappa_{\mathrm{unif}}^{(2)}$ & broom $\mathrm{Br}_{2q, M}$ | *Inherited in `Doubling/TheoremC.lean`, `RoughTransport/SharpCalibration.lean`* | Inherited |
| **§5.3** `lem:voronoi-radius-facet` (Lem. 21), `lem:jung-voronoi-radius` (Lem. 22, Parts 1–2), **`MainTheorem B`** (`thm:calibrated-rough-curvature`, Parts 1–5), `cor:spherical-proj-consequences` (Cor. 23), `cor:combinatorial-nonvacuity` (Cor. 24), `cor:graph-multiplicative-rough-cd` (Cor. 25, Parts 1–3), `prop:rough-cd-median-shell-expander` (Prop. 26) | **Spherical Jung Bound** $R_S \le \rho\arcsin(\sqrt{\frac{2(d-1)}{d}}\sin\frac{L_S}{2\rho})$; **MainTheorem B(5)** ($K_S = (d-2)/\rho^2 > 0$ on $(V', d_S, m_V^S)$) & **Corollary 23** (all 5 `[BS, B]` inequalities in $d \ge 3$); **Corollary 25(3)** (positive rough curvature transfer to $(V, d_G^{\mathrm{path}}, m_V^S)$ & $(V, d_G, m_V^S)$ + combinatorial Bonnet–Myers); **Proposition 26** (intrinsic median-shell concentration $c_*(\Lambda, N)$ & rough-$\mathsf{CD}$ expander exclusion) | *Inherited `BoundaryRoughCD/*`* + new `BoundaryRoughCD/SphericalProjectionCD.lean`, `BoundaryRoughCD/PositiveGraphTransfer.lean`, `RoughTransport/MedianShellExpander.lean`: `lem_spherical_jung_voronoi_radius`, `thm_calibrated_rough_curvature_v7`, `cor_spherical_proj_consequences`, `cor_graph_multiplicative_rough_cd_v7`, `prop_rough_cd_median_shell_expander` | `V7-W3` |
| **§5.4** `lem:geodesic-icosahedron-acuteness` (Lem. 27), `prop:asymptotic-vanishing` (Prop. 28), `prop:dimension-optimality-nets` (Prop. 29) | $I_k$ acuteness & half-chord table, $\varepsilon_n$-net vanishing, sub-dimensional failure for all $1 \le N < d - 1$ (contrasted explicitly with unconditional $N = d - 1$) & analytic $I_{32}$ witness | *Inherited in `IcosahedronAndNets.lean`, `DimensionOptimality.lean`* | Inherited |
| **§6 & Appendix A** **`MainTheorem C`** (`thm:realization-invariants`), `tab:benchmarks-calibration` (Tab. 2, `32` rows), `tab:benchmarks-spectral` (Tab. 3, `32` rows) | Realization-space invariants & $P_{\mathrm{trig}}(2q)$ exterior algebra; **6 new non-vacuous benchmark families**: `geodesicOctahedron 3..4` ($O_3, O_4$), `prolateSpheroidHex3` ($E_3(8, 23), E_3(20, 59)$), and 4D rational-$SO(3)$ `prolateSpheroidIco4` ($E_4(10, 29), E_4(24, 71)$) synced against `benchmarks_v7.json` | *Inherited `Families/*`* + new `Families/NonVacuousBenchmarksV7.lean`, `Checks/AlexandrovSpectralV7Checks.lean` | `V7-W4` |

---

## §2. Detailed Proof Architectures for the New V7 Extension Waves (`V7-W1`–`V7-W5`)

### Wave `V7-W1`: Radial Bi-Lipschitz Bounds, General-$K$ $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ Transfer & Positive Rough-Curvature Toolkit

1. **`Polytopes/RadialBiLipschitz.lean` (`lem_radial_bilipschitz` & `lem_comb_vs_sphericalPath_diam`)**:
   - Prove `lem_comb_vs_sphericalPath_diam`: for `p₀ ∈ interior (P : Set (EuclideanSpace ℝ (Fin d)))` and `0 < ρ`, every edge path of length $\ge \Delta(P)$ in $G(P)$ has projected spherical length $\ge \ell_S \cdot \Delta(P)$ on $S^{d-1}(p_0, \rho)$.
   - Prove `lem_radial_bilipschitz`: given `0 < r_in ≤ R_out` with `Metric.closedBall p₀ r_in ⊆ P` and `P ⊆ Metric.closedBall p₀ R_out`:
     - Lower bound `(r_in / ρ) * d_S (Π x) (Π y) ≤ d_{∂P} x y`: along any piecewise-affine facet path $\gamma : [0, L] \to \partial P$ parameterized by Euclidean arc length, $\|(\Pi_{p_0, \rho} \circ \gamma)'(s)\|_2 \le \rho / \|\gamma(s) - p_0\|_2 \le \rho / r_{\mathrm{in}}$ on each open facet piece.
     - Upper bound `d_{∂P} x y ≤ (R_out^2 / (ρ * r_in)) * d_S (Π x) (Π y)`: lift the minimizing great-circle arc $\sigma(s) = p_0 + \rho u(s)$ ($\|u(s)\|_2 = 1, \|u'(s)\|_2 = 1/\rho, \langle u(s), u'(s)\rangle = 0$) to $\tilde{\sigma}(s) = p_0 + \frac{s_F}{\langle u(s), n_F\rangle} u(s) \in \partial P$; on each facet sector, Bessel's inequality $\langle u(s), n_F\rangle^2 + \langle \rho u'(s), n_F\rangle^2 \le \|n_F\|_2^2 = 1$ gives $\|\tilde{\sigma}'(s)\|_2 = \frac{r(s)}{\rho}\sqrt{1 + \frac{\langle \rho u'(s), n_F\rangle^2}{\langle u(s), n_F\rangle^2}} \le \frac{r(s)^2}{\rho s_F} \le \frac{R_{\mathrm{out}}^2}{\rho r_{\mathrm{in}}}$.

2. **`RoughTransport/GeneralLambdaRoughCD.lean` (`RoughLambdaCDGen`, `RoughLambdaCDsGen`, `lem_bilipschitz_rough_cd_transfer`)**:
   - Define `thetaLambda (K Λ h d_xy : ℝ) : ℝ := if 0 ≤ K then max 0 (Λ⁻¹ * d_xy - h) else Λ * d_xy + h`, and formalize `RoughLambdaCDGen` / `RoughLambdaCDsGen` matching V7 Definition 6 (`def:lambda-h-CD`), proving equivalence with `RoughCD` at `Λ = 1`, with `TauCeti`'s `CurvatureDimension` at `(Λ, h) = (1, 0)`, and with `RoughLambdaCD` (`SharpCalibration.lean`) at `K = 0`.
   - Prove `lem_bilipschitz_rough_cd_transfer` on any finite type `V` with `[Fintype V]`, `Measure.support m = Set.univ`, `0 < m Set.univ < ∞`, and metrics `d₁, d₂` obeying `∀ u v, α * d₁ u v ≤ d₂ u v ∧ d₂ u v ≤ β * d₁ u v` (`0 < α ≤ β`):
     - Set `Λ := β / α ≥ 1`. Pointwise bounds lift to $L^2$-Wasserstein distances `α * d_W₁ ≤ d_W₂ ≤ β * d_W₁`, giving weak `(Λ, β * h₁)`-roughness and strong `(Λ, β * h_{1,s})`-roughness under `d₂`.
     - For `0 ≤ K₁`, verify `Λ⁻¹ * d₂ u v - β * h₁ = (α / β) * d₂ u v - β * h₁ ≤ α * (d₁ u v - h₁)`, whence `thetaLambda (K₁ / α^2) Λ (β * h₁) (d₂ u v) ≤ α * max 0 (d₁ u v - h₁)`. Combine non-decreasing monotonicity of $\tau_{K, N'}^{(s)}$ for $K \ge 0$ with the exact dimensionless scaling identity `tauDistortion (K₁ / α^2) N' s (α * θ) = tauDistortion K₁ N' s θ` (`0 < α`).
     - For `0 < K₂` and `1 < N`, test Dirac masses `δ_u, δ_v ∈ P_∞(V, m)` at `t = 1/2` (unique coupling `δ_{(u, v)}`): finiteness `S_N(η_{1/2} | m) ≥ -m(V)^{1/N} > -∞` forces `thetaLambda K₂ Λ h₂ (d₂ u v) < π * Real.sqrt ((N - 1) / K₂)`, yielding `d₂ u v < Λ * (π * Real.sqrt ((N - 1) / K₂) + h₂)`.

3. **`RoughTransport/PositiveRoughConsequences.lean` (`thm_BS_B_positive_consequences`)**:
   - Formalize all five parts of V7 Theorem 8 (`thm:BS-B-positive-consequences`):
     1. **Part (1) (`thm_BS_rough_talagrand`)**: Test `h-Curv ≥ K > 0` between `ν₀ = ν = ρ m` and `ν₁ = m` (`Ent(m | m) = 0`): for `t ∈ (0, 1)`, `Ent(η_t | m) ≥ 0` implies `0 ≤ (1 - t) Ent(ν | m) - (K / 2) t (1 - t) (d_W^{+h}(ν, m))^2`; divide by `1 - t > 0` and let `t → 1⁻`.
     2. **Part (2) (`thm_BS_rough_concentration`)**: Apply Part (1) to `ν_A := m(A)⁻¹ (m.restrict A)` (`Ent(ν_A | m) = -log m(A) ≤ log 2` for `m(A) ≥ 1/2`) and `ν_B := m(B)⁻¹ (m.restrict B)` for `B := M \ B_r°(A)` (`d(x, y) ≥ r` on `A × B`, so `(d - h)_+ ≥ r - h` and triangle-type coupling gluing `d_W^{+2h}(ν_A, ν_B) ≤ d_W^{+h}(ν_A, m) + d_W^{+h}(m, ν_B)` gives `r - 2h ≤ √(2 log 2 / K) + √(-2 log m(B) / K)`).
     3. **Part (3) (`thm_BS_rough_lipschitz_mgf`)**: Follow `[BS:09, Proof of Theorem 6.3]` on bounded truncations `φ_n := max (-n) (min n φ)`: normalizing to `∫ ψ dm = 0` with `‖ψ‖_Lip ≤ 1` and setting `H(s) := log ∫ e^{s ψ} dm` and `dν_s := e^{s ψ - H(s)} dm`, apply Part (1) (`Ent(ν_s | m) = s H'(s) - H(s)`) together with `H'(s) = ∫ ψ dν_s ≤ d_W^{+h}(ν_s, m) + h` to obtain `(H'(s) - h)_+^2 ≤ (2 / K) * (s H'(s) - H(s))`. Integrating the resulting ODE inequality for `u(s) := H(s) / s` (`s u'(s) = H'(s) - u(s)`) from `0⁺` to `ξ` proves `H(ξ) ≤ ξ^2 / (2 K) + h ξ`, and rescaling `ψ = (φ_n - ∫ φ_n dm) / ‖φ‖_Lip` followed by monotone/dominated convergence as `n → ∞` yields the full bound for every `ξ > 0`.
     4. **Part (4) (`thm_Bonciocat_rough_brunn_minkowski`)**: Follow V7 `02_preliminaries.tex:297–306` verbatim (`ν_i := m(A_i)⁻¹ m.restrict A_i`, glue `q₀ ∈ Π_opt(ν₀, η_t)` and `q₁ ∈ Π_opt(η_t, ν₁)` via measurable disintegration/gluing in `RoughBonnetMyers.lean`, non-negativity `(1 - t)a^2 + t b^2 - t(1 - t)w^2 ≥ (a - t w)^2 ≥ 0`, Markov `η_t(M \ A_t^ζ) ≤ (h / ζ)^2`, and Hölder on `A_t^ζ` and `M \ A_t^ζ`).
     5. **Part (5)**: Re-export `thm_Bonciocat_BM` from `RoughBonnetMyers.lean`.

---

### Wave `V7-W2`: Upgraded 3D Canonical Spectral Theory (`MainTheorem A`), Diaconis–Stroock Crossover, $P_{\mathrm{can}}(A_L)$, Tentacle Triangulations $H_{n, s}$ & Midsphere Consequences

1. **`Midsphere3/CanonicalTauAndTentacles.lean`**:
   - Prove all V5–V7 upgrades to **`MainTheorem A` (`thm_3d_canonical_spectral_sandwich_v7`)**:
     - Two-sided $t_v^2$-conformal Poincaré inequality (`eq:canonical-conformal-poincare`) against `μ_conf({v}) = t_v^2 / S_2(G)`;
     - Stereographic disk-flower angle packing `deg_G(v) < π * (1 + τ(G))` (eliminating separate `δ₀` when `τ(G) ≤ τ₀`), vertex-cap area bound `R_can(G)^2 ≤ 1 + 12 * τ(G)^2 / N_V` (`N_V ≥ 4`), exact `2 × 2`/`3 × 3` Cauchy–Binet local stiffness eigenvalue bound `≤ (√3 / 2) * τ(G)`, and the sharpened **$\tau(G)^{-3}$** random-walk spectral gap lower bound (`eq:canonical-tau-rw-lb`).
   - Prove **`rem_diaconis_stroock_comparison`** (V7 Remark 3): shortest-path Cauchy–Schwarz `γ(K_RW(G)) ≥ (|E| * Δ)⁻¹ > 2 / (δ_max * N_V^2)` (`> 1 / (3 * N_V^2)` on planar triangulations) and the exact algebraic dominance implication showing `eq:canonical-tau-rw-lb` strictly exceeds `2 / (δ_max * N_V^2)` whenever `3 * δ_max * N_V > 2 * (7 * N_V - 8) * τ(G)^3 * (1 + 12 * τ(G)^2 / N_V)` (asymptotically `τ(G) ≪ min((δ_max * N_V)^{1/3}, (δ_max * N_V^2)^{1/5})`).
   - Construct **`canonicalStackedAntiprism (L : ℕ)`** ($L \ge 3$) explicitly on the spheroid $\frac{1}{4}(x^2 + y^2) + z^2 = 1$ (`z_ℓ = tanh((ℓ - (L-1)/2) * arccosh 5)`, `arccosh 5 = 2 * log(√3 + √2)`), instantiating `CanonicalMidsphere3` unconditionally (`‖p_e‖₂ = 1`, Springborn centroid `0`, strict dihedral convexity) and proving exact even-$L$ (`R_can = √2`) and odd-$L$ (`R_can = 2`, `τ(A_L) = cosh((L - 1) * log(√3 + √2))`) formulas matching V7 Table 4 (`tab:antiprism-distortion`).
   - Construct **`antiprismTentacle (n s : ℕ)`** ($H_{n, s}$, $2 \le s \le n$, splicing $s$ nested triangular antiprism layers into one facet of the $n$-subdivided regular octahedron $H_n$), proving both `(84 * n^2)⁻¹ ≤ γ(K_RW(H_{n, s})) ≤ 64 / (3 * N_V)` (`Θ(N_V⁻¹)`) **and** the recursive spherical-cap geometric decay `τ(H_{n, s})^2 > 9 / (2 * (7 * N_V - 8)) * (5 / 4)^{⌊s / 2⌋}`!

2. **`Midsphere3/MidsphereConsequences.lean`**:
   - Combine `prop_pos_roughBS_3polyhedra` with `thm_BS_B_positive_consequences` (`V7-W1`) to prove **`cor_pos_roughBS_consequences`** (V7 Corollary 17, Parts 1–5) and concrete non-vacuity bounds on `canonicalIcosahedronI1` (and numerical/radical witnesses for $I_2, I_3, I_4$).
   - Prove **`thm_I4_projected_path_fails_pure_additive`** (V7 Remark 1): on `geodesicIcosahedron 4` ($I_4$, $N_V = 2562$), the projected spherical path diameter exceeds $\pi + 2 L_S$, refuting pure additive $\Lambda = 1$ strong $(2 L_S)\text{-}\mathsf{CD}^s(1, 2)$ by `thm_Bonciocat_BM`.

---

### Wave `V7-W3`: Spherical Jung Bound, `MainTheorem B(5)`, Positive Graph Transfer (`Corollary 25(3)`) & Median-Shell Expander Exclusion (`Proposition 26`)

1. **`BoundaryRoughCD/SphericalProjectionCD.lean`**:
   - Prove **`lem_spherical_jung_voronoi_radius`** (V7 Lemma 22(2)):
     - For any `p₀ ∈ interior (P : Set _)` and `0 < ρ`, `sphericalVertexMMS P p₀ ρ` (`(V', d_S, m_V^S)`) is a standard discretization of `S^{d-1}(p₀, ρ)` with `Measure.support m_V^S = Set.univ` and `0 < R_S(P; p₀, ρ) < (π / 2) * ρ` (by compactness of $S^{d-1}$ + `p₀ ∈ int(P)` separation).
     - When `IsSimplicialPolytope P` and `L_S < (π / 2) * ρ`, apply Euclidean `thm_Jung_enclosing_radius` (`JungVoronoi.lean`) to the $d$ unit vectors $u^{(k)} = (v_{i_k} - p_0)/\|v_{i_k} - p_0\|_2 \in S^{d-1}$ of the facet pierced by ray $p_0 + \mathbf{R}_{>0} q$ (`‖u^{(j)} - u^{(k)}‖₂ ≤ 2 * sin(L_S / (2 * ρ))`), obtaining `1 - ‖w‖₂^2 ≤ r_Euc^2` and `R_S(P; p₀, ρ) ≤ ρ * Real.arcsin (Real.sqrt (2 * (d - 1) / d) * Real.sin (L_S / (2 * ρ)))`.
   - Combine `sphere_curvatureDimension` & `sphere_curvatureDimensionInfinity` (`SphereCD/*`) with `roughCD_of_voronoiDiscretization` to prove **`MainTheorem B` Part (5) (`thm_calibrated_rough_curvature_v7`)**, **`cor_spherical_proj_consequences`** (V7 Corollary 23, Parts 1–5 + $\varepsilon_n$-net vanishing), and **`cor_linear_objective_subgaussian_concentration`** (formalizing §1's simplex-method application: `φ(u) := ⟨c, Π_{p₀, ρ}⁻¹(u) - p₀⟩` is `(R_out^2 / (ρ * r_in)) * ‖c‖₂`-Lipschitz on `(V', d_S)` by `lem_radial_bilipschitz`, yielding $O((d - 2)^{-1/2})$ sub-Gaussian concentration and exponential integrability under $m_V^S$).

2. **`BoundaryRoughCD/PositiveGraphTransfer.lean` (`cor_graph_multiplicative_rough_cd_v7`)**:
   - Combine `MainTheorem B` Parts (1) and (5) with `lem_radial_bilipschitz` and `lem_bilipschitz_rough_cd_transfer` (`V7-W1`) to prove all three parts of V7 Corollary 25 (`cor:graph-multiplicative-rough-cd`):
     - Parts (1)–(2): non-negative `K = 0` transfer to `(V, d_G^{path}, m_V)` and `(V, d_G, m_V)`;
     - **Part (3)**: strictly positive rough Ricci curvature `K_path^S = (d - 2) / r_in^2 > 0` on `(V, d_G^{path}, m_V^S)` and `K_G^S = (d - 2) * ℓ_max^2 / r_in^2 > 0` on `(V, d_G, m_V^S)`, together with `Δ(P) < Λ_G^S * (π * r_in / ℓ_max + h_{G, 0}^S)` and asymptotic non-vacuity `Δ(P) > Λ_G^S * h_{G, 0}^S` on quasi-uniform spherical net hulls (`geodesicIcosahedron k` and `geodesicOctahedron k`).

3. **`RoughTransport/MedianShellExpander.lean` (`prop_rough_cd_median_shell_expander`)**:
   - Formalize V7 Proposition 26 (`prop:rough-cd-median-shell-expander`) in full generality for `RoughLambdaCD 0 N Λ h` (`N' := max N 4`, `t₀(Λ, N') = 2^{-(5 N' - 3)/(N' - 2)} * Λ^{-2(N' - 1)/(N' - 2)}`, `c_*(Λ, N) = (1/2) * (t₀ / 2)^{N'}`, exact evaluation `c_*(1, 4) = 2^{-39}`):
     - Part (1): Median-shell lower bound `m(B(x₀, R_{1/2} / 2)) ≥ c_*(Λ, N)` when `h ≤ t₀ * Λ * R_{1/2}(x₀)` via Markov on `{y : d(x₀, y) > R_{1/2}/2}` + Hölder;
     - Part (2): Skewed two-point sharpness `X = {x₀, x₁}` for `ε ∈ (0, c_*(Λ, N))`;
     - Part (3): Exponential decay `m(B_G(x₀, R_{1/2}/2)) ≤ ρ₀^2 * (1 + φ₀)^{1 - ⌈R_{1/2}/2⌉}` on `φ₀`-vertex expanders with `ρ_vol(m) ≤ ρ₀`, refuting `RoughLambdaCD 0 N Λ h_n` along bounded-degree expander sequences once `R_{1/2} → ∞` and `h_n ≤ t₀ * Λ * R_{1/2}`.

---

### Wave `V7-W4`: Balanced 32-Polytope Non-Vacuous Benchmark Families ($d = 3, 4$) & Mandatory V7 Kernel Witness Suite

1. **`Families/NonVacuousBenchmarksV7.lean`**:
   - Construct **`geodesicOctahedron (k : ℕ) : ConvexPolytope 3`** ($O_k$, dyadic spherical midpoint subdivisions of $\beta_3$), proving strict acuteness ($\implies$ `IntrinsicDelaunay3 (geodesicOctahedron k)` and exact circumradius $R_{\partial O_k}$), bounded $\varsigma_{\partial P}$ and $\ell_{\max}/\ell_{\min}$, and kernel-checked calibrated non-vacuity on `geodesicOctahedron 3` (`κ₀ < 1/4`, `Weak only`) and `geodesicOctahedron 4` (`κ₀ < (√2 - 1)/2`, `κ_s < 1/2`, `Weak+Strong` $\dagger$), plus positive graph rough-$\mathsf{CD}$ non-vacuity `Δ(O_k) > Λ_G^S * h_{G, 0}^S` for $k \ge 3$!
   - Construct **`prolateSpheroidHex3 (a : ℝ) (L : ℕ) : ConvexPolytope 3`** ($E_3(a, L)$ on $x^2 + y^2 + (z/a)^2 = 1$) and **`prolateSpheroidIco4 (a : ℝ) (L : ℕ) : ConvexPolytope 4`** ($E_4(a, L)$ on $x_1^2 + x_2^2 + x_3^2 + (x_4/a)^2 = 1$ using progressive powers $Q_{\mathrm{rot}}^\ell V(I_0)$ of the exact rational matrix $Q_{\mathrm{rot}} = \frac{1}{9}\begin{pmatrix}1 & 8 & -4 \\ -4 & 4 & 7 \\ 8 & 1 & 4\end{pmatrix} \in SO(3)$):
     - Prove in exact arithmetic (`-- tier: T0` rational/algebraic lemmas, zero `native_decide`!) that $Q_{\mathrm{rot}}^T Q_{\mathrm{rot}} = I_3$, $\det Q_{\mathrm{rot}} = 1$, every generating point is strictly exposed by the ellipsoid normal (`V(conv(X)) = X`), and verify non-vacuity `κ₀ < (√2 - 1)/2` on `E_3(8, 23)` and `E_4(10, 29)` (`Weak only` $\dagger$) and `κ_s < 1/2` on `E_3(20, 59)` and `E_4(24, 71)` (`Weak+Strong` $\dagger$ — **first concrete 4D non-vacuous $K = 0$ rough-curvature witnesses in the Lean kernel**!).

2. **`Checks/AlexandrovSpectralV7Checks.lean`**:
   - Kernel-checked concrete witnesses exercising **every** new V7 theorem and cross-checking certified bounds against `benchmarks_v7.json` (`6c1ea280...`).

---

### Wave `V7-W5`: Top-Level V7 Barrel Export, `100%` Green `leanblueprint` DAG, `5+1`-Page V7 Executive Report & Commented Manuscript Appendix Sync

1. **`RoughRicciPolytopes/MainAlexandrovSpectralV7_2026.lean`, `RoughRicciPolytopes.lean`, & `Checks.lean`**:
   - Export **V7 MainTheorems A, B, and C** (`thm_3d_canonical_spectral_sandwich_v7`, `thm_calibrated_rough_curvature_v7`, `thm_realization_invariants`) alongside all 29 numbered V7 theorems/propositions/lemmas/corollaries, remarks, examples, and instantiation witnesses with exact V7 manuscript docstrings and section references.
2. **`blueprint/src/content.tex`, `blueprint/web/`, `blueprint/dep_graph.dot`, `report/blueprint_dep_graph_v7.pdf`, `blueprint/print/print.pdf`**:
   - Synchronize `blueprint/src/content.tex` with the 6-section V7 architecture (`§1`–`§6` + Appendix A witnesses), ensuring every `\label{...}` and `\uses{...}` resolves cleanly.
   - Run `verify_blueprint.py audit` followed **immediately** by `build_dep_graph.py full --pdf-out report/blueprint_dep_graph_v7.pdf --require-all-green` (`lean-blueprint-autoformalization` + `leanblueprint-dep-graph`).
3. **`report/executive_report_v7_2026.tex` & `report/executive_report_v7_2026.pdf`**:
   - Generate and compile via `lean-executive-report` (`report_tool.py metrics` -> `init-tex` -> customize Sections 1–4 with V7 MainTheorems A–C, positive spherical & graph rough-curvature transfers, `[BS, B]` toolkit, median-shell expander obstruction, and 3D/4D non-vacuous witnesses -> `compile-and-verify --max-total-pages 6`), visually inspecting all rendered pages as PNGs via `read_file`.
4. **`AUDIT_V7_2026.md` & `README.md` Sync**:
   - Record full `#print axioms` census, concrete-module `leanchecker` replay log, `#audit_wiring` transitive-closure checks, `gemma4:12B` `T0` provenance table, formalization-to-paper triage log (ready for uncommenting `09_appendix_lean.tex` when formalization is unveiled), and verified SHA-256 digests of read-only `AlexandrovSpectralPolytopes-V7-2026.tex` and `benchmarks_v7.json`.

---

## §3. Swarm Roster, Exclusive Module Boundaries & Sequential-Slot Wave Schedule

### 3.1 Disjoint Swarm Roster (`workspace: "share"` for Authors, `"inherit"` for Coordinator & Verifiers; All Names `<= 24` Chars)

| Roster Name | Role & Workspace | Exclusive Owned Paths in `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes/` | Active Wave(s) |
|---|---|---|---|
| `@coordinator` | Swarm Coordinator, Integrator & Blueprint/Report Owner (`inherit`) | `RoughRicciPolytopes.lean`, `Checks.lean`, `RoughRicciPolytopes/MainAlexandrovSpectralV7_2026.lean`, `blueprint/`, `report/`, `AUDIT_V7_2026.md`, `README.md` | `V7-W0`, `V7-W5` |
| `@explorer-v7` | Read-Only `TauCeti` / `Mathlib` & V3 Repo Mapper (`inherit`) | None (posts exact existing declarations from `b50bde4` + V3 `W5` to board) | `V7-W0` |
| `@worker-prelims-bs-v7` | Radial Bi-Lipschitz, General-$K$ $(\Lambda, h)$-CD & `[BS, B]` Toolkit Author (`share`) | `Polytopes/RadialBiLipschitz.lean`, `RoughTransport/{GeneralLambdaRoughCD,PositiveRoughConsequences}.lean` | `V7-W1` |
| `@worker-canonical3d-v7` | Upgraded MainTheorem A, Diaconis–Stroock, $P_{\mathrm{can}}(A_L)$, $H_{n, s}$ & Midsphere Cor. 17 Author (`share`) | `Midsphere3/{CanonicalTauAndTentacles,MidsphereConsequences}.lean` | `V7-W2` |
| `@worker-spherical-cd-v7` | Spherical Jung, MainTheorem B(5), Cor. 23, Positive Graph Transfer Cor. 25(3) & Median-Shell Prop. 26 Author (`share`) | `BoundaryRoughCD/{SphericalProjectionCD,PositiveGraphTransfer}.lean`, `RoughTransport/MedianShellExpander.lean` | `V7-W3` |
| `@worker-benchmarks-v7` | $O_3, O_4$, 3D/4D Prolate Spheroid Hulls $E_3, E_4$ & V7 Checks Author (`share`) | `Families/NonVacuousBenchmarksV7.lean`, `Checks/AlexandrovSpectralV7Checks.lean` | `V7-W4` |
| `@verifier-analytic-v7` | Adversarial Optimal-Transport / `[BS, B]` / Spectral Challenger & Auditor (`inherit`) | Read-only + scratch refutation tests on `V7-W1`, `V7-W2`, `V7-W3` | After `V7-W1`–`W3`, `W5` |
| `@verifier-geometric-v7` | Adversarial Polytope / Spherical Jung / 3D–4D Witness / Kernel Auditor (`inherit`) | Read-only + `#audit_wiring` + concrete-module `leanchecker` on `V7-W2`–`W5` | After `V7-W2`–`W5` |
| `monitor` | Stall Monitor (`inherit`, loads `swarm_monitor` skill ONLY) | None | Continuous |

### 3.2 Anti-Swap Sequential Wave Execution Protocol

1. **Worktree Cache Sync**: Every `workspace: "share"` worker runs `bash tools/sync_lake_cache.sh` immediately upon activation so `.lake` `.olean` caches from `feat/alexandrov-spectral-v3-2026` are reused without recompiling `Mathlib`, `TauCeti`, or V3 Waves `W1`–`W5`.
2. **Strict One-Slot Discipline**: `@coordinator` activates **one** author wave at a time (`V7-W1` -> verify & `--no-ff` merge & warm cache -> `V7-W2` -> verify & merge -> `V7-W3` -> verify & merge -> `V7-W4` -> verify & merge -> `V7-W5` final blueprint/report/kernel sign-off). All non-active workers remain in `swarm_wait` consuming zero RAM and zero tokens.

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
   - Every denominator (`D_V`, `D_{\partial P}`, `\ell_{\min}`, `\ell_S`, `r_{\mathrm{in}}`, `R_{\mathrm{out}}`, `\rho`, `K_S`, `\zeta`, `a_w(\sigma)`, `m_V(\{v\})`, `m_V^S(\{v'\})`, `m_{\mathrm{bar}}(\{v\})`, `\mu_{\mathrm{conf}}(\{v\})`, `M_{\mathrm{deg}}`, `r_{\mathrm{mid}}`, `\tau(G)`, `R_{1/2}(x_0)`) is paired with a proved strict positivity theorem (`0 < ...`), and `Measure.support m_V = univ`, `Measure.support m_V^S = univ`, and `Measure.support m_bar = univ` are proved unconditionally.
5. **L5 (Pruned Proof-Term Wiring `#audit_wiring` — Anti-Facade Gate)**:
   - `thm_3d_canonical_spectral_sandwich_v7` transitively depends on `lem_cauchy_planar_slice_diam`, `thm_spherical_ring_lemma`, `lem_dual_facet_caps_disjoint`, and `thm_poincare_spectral_gap`.
   - `thm_calibrated_rough_curvature_v7` transitively depends on `thm_boundary_curvatureDimension_zero`, `sphere_curvatureDimension`, `lem_spherical_jung_voronoi_radius`, `roughCD_of_voronoiDiscretization`, and `thm_sharp_vacuity_calibration`.
   - `cor_graph_multiplicative_rough_cd_v7` transitively depends on `thm_calibrated_rough_curvature_v7`, `lem_radial_bilipschitz`, and `lem_bilipschitz_rough_cd_transfer` (blocking trivial mixture facades on $G(P)$).
   - `cor_pos_roughBS_consequences` and `cor_spherical_proj_consequences` transitively depend on `thm_BS_B_positive_consequences` (`thm_BS_rough_talagrand`, `thm_BS_rough_concentration`, `thm_BS_rough_lipschitz_mgf`, `thm_Bonciocat_rough_brunn_minkowski`, `thm_Bonciocat_BM`).
6. **L6 (Zero Uninstantiated Geometric Typeclasses & Binder Audit)**:
   - Standalone meta-check (`lean4_mathlib_gotchas.md` §9) confirms **zero** `[class]` or hidden geometric hypothesis binders on V7 MainTheorems B and C, `prop_poincare_spectral_gap`, `prop_bishop_gromov_polytopal`, `lem_radial_bilipschitz`, `lem_bilipschitz_rough_cd_transfer`, `thm_BS_B_positive_consequences`, `cor_spherical_proj_consequences`, `cor_graph_multiplicative_rough_cd_v7`, `prop_rough_cd_median_shell_expander`, `prop_dimension_optimality_nets`, or `prop_hypercube_d5_loss`, with `CanonicalMidsphere3 P` restricted strictly to §4 results.
7. **L7 (Mandatory Kernel-Checked V7 Instantiation & Separation Witnesses in `Checks/AlexandrovSpectralV7Checks.lean`)**:
   - Kernel-checked proofs that:
     (i) `canonicalIcosahedronI1` ($P_{\mathrm{can}}(I_1)$) and `canonicalStackedAntiprism L` ($P_{\mathrm{can}}(A_L)$) inhabit `CanonicalMidsphere3` and `thm_3d_canonical_spectral_sandwich_v7`;
     (ii) `antiprismTentacle n s` ($H_{n, s}$) inhabits fast $\Theta(N_V^{-1})$ walk mixing with $\tau(H_{n, s}) \to \infty$;
     (iii) `geodesicIcosahedron 4` ($I_4$) refutes pure additive $\Lambda = 1$ strong $(2 L_S)\text{-}\mathsf{CD}^s(1, 2)$ under $d_{G'}^{\mathrm{path}}$ (`rem:edge-length-scale-2L`);
     (iv) `geodesicIcosahedron 3..4` and `geodesicOctahedron 3..4` ($O_3, O_4$) inhabit calibrated $K = 0$ non-vacuity **and** positive graph rough-$\mathsf{CD}$ non-vacuity `Δ(P) > Λ_G^S * h_{G, 0}^S` in `cor_graph_multiplicative_rough_cd_v7`(3);
     (v) `prolateSpheroidHex3` ($E_3(8, 23), E_3(20, 59)$ in $d = 3$) and `prolateSpheroidIco4` ($E_4(10, 29), E_4(24, 71)$ in $d = 4$) inhabit `Weak only` $\dagger$ and `Weak+Strong` $\dagger$ calibrated non-vacuity matching `benchmarks_v7.json`;
     (vi) `geodesicIcosahedron 32` refutes sub-dimensional $N = 3/2 < 2$ rough curvature while satisfying `weak h_0-CD(0, 2)` by `MainTheorem B(1)`.
8. **L8 (Read-Only V7 Manuscript, Benchmark & Prior Baseline Integrity)**:
   - `shasum -a 256` confirms `AlexandrovSpectralPolytopes-V7-2026.tex` (`d58d28b2b45bcfc89fa12677b569eac7ee1efdbdd31c8fa77ee82e7ee3276c7b`), `AlexandrovSpectralPolytopes-V7-2026.pdf` (`bb87dd1a9582fe76254a606567dfe4864375a277053de9ce22b6bcc5533b9b58`), `benchmarks_v7.json` (`6c1ea2808227c35f07c0e79e937e41b2e419a57585641fe72a59a5e5712b7cc7`), `compute_polytope_benchmarks_v7.py` (`adabd56c277521c9f8c275836f006a2a922033ad07b2597c2c83ecc54e7d71b3`), V3 directive `MISSION_DIRECTIVE_AlexSpectralPolytopes_2026.md` (`f5ceeaf55f04f6a34f319e9b5b0edfd05244f46b28f70931433af8400e25e5ce`), and all 27 V1–V6 manuscript baselines remain untouched.
9. **L9 (`gemma4:12B` `T0` Provenance & Anti-Swap Compliance)**:
   - `python3 tools/check_gemma_provenance.py` exits `0` across all `-- tier: T0` lemmas, and swap usage never exceeded `10240M` during any wave.
10. **L10 (`100%` Green `leanblueprint` Website, DOT & Print PDF)**:
    - `verify_blueprint.py audit` followed by `build_dep_graph.py full --pdf-out report/blueprint_dep_graph_v7.pdf --require-all-green` exits `0` with `100%` `#1CAC78` (proved) / `#B0ECA3` (definition) nodes, `0` `#A3D6FF` / `#9CEC8B` unproved nodes, and `0` `plasTeX` `ERROR:` lines.
11. **L11 (`5+1`-Page V7 Executive Report & Visual Inspection)**:
    - `report_tool.py compile-and-verify --tex-path report/executive_report_v7_2026.tex --max-total-pages 6` exits `0` (`<= 5` pages main text + `1` portrait `blueprint_dep_graph_v7.pdf` appendix page, `0` `Overfull \hbox`, `0` undefined refs), with every page visually inspected as PNGs via `read_file`.
12. **L12 (Formalization-to-Paper Triage Log in `AUDIT_V7_2026.md`)**:
    - Per `multi_agent_harness.md` §5, document any subtle formalization-vs-manuscript finding under the 3-tier rubric (*informal proof gap*, *missing guard*, or *harmless modeling convention*) so when the commented formalization appendix (`sections_v7/09_appendix_lean.tex`) is later unveiled in `AlexandrovSpectralPolytopes-V7-2026.tex`, its Lean commit hash, LOC, declaration count, and V7 coverage table drop in with 100% precision.
