# Independent Workflow & Formalization Audit — `PositiveRoughRicci-Polytopes`

- **Audited Repository**: `psuarezserrato/PositiveRoughRicci-Polytopes`
- **Audited Commit (`M7` baseline)**: `0ebf072` (`main`, 2026-11-25)
- **Reference Specification & Manuscript**:
  - [MISSION_DIRECTIVE.md](MISSION_DIRECTIVE.md) (post-`a2abdd3` streamlined Pillar K scope)
  - `RoughRicciPolytopal-Nov26.tex` (*"Positive rough Ricci curvature on polytopal graphs"*, November 2026; local source manuscript excluded from GitHub upload)
- **Toolchain & Pinned Dependencies**:
  - Lean: `leanprover/lean4:v4.36.0`
  - `TauCeti`: `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (`v4.36.0`)
  - `mathlib`: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

---

## 1. Executive Summary & Overall Verdict

This independent audit re-examined **both** the multi-agent `/swarm` engineering workflow (git topology, worktree isolation, swarm message board timeline, hardware/swap guardrails, `gemma4:12B` local-model usage logs, escalation artifacts, and audit scripts) **and** the mathematical results (kernel soundness, axiom closure, `leanchecker` replay, proof-term wiring, non-vacuity, and line-by-line fidelity against `RoughRicciPolytopal-Nov26.tex`) without trusting prior worker or verifier reports.

| Audit Dimension | Independent Verdict | Summary of Findings |
| :--- | :--- | :--- |
| **Kernel & Axiom Soundness** | **PASS (Unconditional)** | All `18` `.lean` files (`21,426` LOC, `1,922` declarations) compile with `0` warnings, `0 sorryAx`, `0` custom axioms (`⊆ {propext, Classical.choice, Quot.sound}`), `0` forbidden tokens, and **`0` `set_option` overrides** across the entire codebase. All `16` concrete modules replay with `exit=0` under sequential `lake env leanchecker`. |
| **Proof-Term Wiring & Anti-Facade** | **PASS** | Independent execution of `tools/audit_axioms.lean` (`pruneDecorativeBindings` + `getProofTransitiveClosure`) confirmed genuine transitive proof-term dependence for all 6 Gate G4 targets (`thm_pos_roughBS_3polyhedra`, `cor_BM_roughBS_diam_bd`, `thm_LinearHirsch_BS`, `lem_nPolytopal_graph_nonnegBS`, `lem_threePolytopal_graph_nonnegBS`, `prop_polytope_facet_positive_roughRicci`). |
| **Mathematical Fidelity & Non-Vacuity** | **PASS with Nuances** | Core definitions, Pillar S ($CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on $S^N(c, r)$), geometric Steinitz (`thm_Steinitz_geometric`), and Theorem 3 (`1 ≤ N` and `2 ≤ N`) are 100% unconditional and faithful. Five mathematical/modeling nuances were uncovered (Section 3), and an uninstantiated gap in `Checks/` (`CanonicalMidsphere3 P`) was independently closed via a machine-checked `Cube3` witness (`r_mid = √2`). |
| **Swarm Workflow & Hardware Guardrails** | **PASS with Governance Notes** | Strict sequential single-slot execution (`0` overlapping Lean worker/verifier turns across 40 board messages), strict per-worker file ownership, and authentic `gemma4:12B` execution (`236` logged trials). However, `check_gemma_provenance.py` relies on opt-in `-- tier: T0` comments (`50` tagged vs. `800` unclassified), barrel `leanchecker` segfaults (`exit=139`), and minor workspace/prose artifacts remain (Section 4). |
| **Blueprint & Executive Report** | **PASS with 2 Prose Nits** | `25/25` green DAG nodes (`19` `#1CAC78` + `6` `#B0ECA3`), `78` resolved Lean declarations, `0` cycles, `4/6`-page PDF with `0 Overfull \hbox`. Two minor non-blocking prose discrepancies exist in `blueprint/src/content.tex` (Section 5). |

---

## 2. Independent Kernel, Replay, & Proof-Wiring Verification

All checks below were re-executed from scratch on `main` (`0ebf072`):

1. **Hygiene, Header, Width, & Linter-Option Scan**:
   - `bash tools/collect_axioms.sh` confirmed every `.lean` file (`18/18`) starts with the exact 9-line AGPLv3 non-commercial header + `module`, satisfies `<= 100` columns, and contains `0` occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `opaque`, or `maxHeartbeats` outside comments.
   - An independent scan for `set_option` across all `18` `.lean` files returned **`0` occurrences** — not even `set_option linter.concreteInstances false` (which `MISSION_DIRECTIVE.md` §2.0 permitted) was needed.
2. **Exhaustive Environment Axiom Audit**:
   - `tools/audit_axioms.lean` inspected all `1,922` declarations in `RoughRicciPolytopes.*` and `Checks.*` via `Lean.collectAxioms`. Every declaration uses strictly a subset of `{propext, Classical.choice, Quot.sound}`.
   - *Audit of `tools/audit_axioms.lean` itself*: Verified lines `179–210` of [tools/audit_axioms.lean](tools/audit_axioms.lean#L179-L210) — `shouldAuditDecl` covers every constant whose module starts with `RoughRicciPolytopes` or `Checks` (excluding only the `RoughRicciPolytopes.Audit` metaprogramming namespace), including `private` lemmas (`_private.*`) compiled inside those modules. No declaration blind spot exists.
3. **Module-by-Module `leanchecker` Kernel Replay & Barrel Segfault Root Cause**:
   - Running `LEAN_NUM_THREADS=2 lake env leanchecker <Module>` sequentially across **all `16` non-barrel modules** (`RoughRicciPolytopes.Interfaces`, `RoughTransport.{PerturbedWasserstein,DiscretizationStability,RoughBonnetMyers}`, `Polytopes.{SkeletonAndFaces,RadialAndSchlegel}`, `SphereCD.{SphericalMetricMeasure,CircleCD,McCannSphereCD}`, `Midsphere3.{PlanarThreeConnected,PolarMidsphereAndBalancing}`, `Curvature.{NonnegPolytopalGraphs,SphericalSkeletonAndFacets}`, `RoughRicciPolytopes.Main`, `Checks.{GeoTransportChecks,PolytopeChecks}`) exited `0` on **all `16/16` modules**.
   - **Finding (`leanchecker` Barrel `SIGSEGV`)**: Invoking `lake env leanchecker RoughRicciPolytopes` or `lake env leanchecker Checks` exits with code **`139` (`SIGSEGV`)**. Under Lean `v4.36.0`'s `module` system, `leanchecker <Prefix>` treats single-segment library names as prefix-wide batch replays over empty `public import`-only barrel files ([RoughRicciPolytopes.lean](RoughRicciPolytopes.lean), [Checks.lean](Checks.lean)) and all child environments simultaneously, exhausting memory/stack in `leanchecker`. While [README.md](README.md#L64-L70) and [AUDIT.md](AUDIT.md#L13) properly prescribe leaf-module `leanchecker` loops, this `exit=139` failure mode on barrel targets was previously undocumented.
4. **Independent `#audit_wiring` Verification**:
   - Re-ran `pruneDecorativeBindings` + `getProofTransitiveClosure` on all 6 headline targets:
     - `thm_pos_roughBS_3polyhedra` $\to$ `{CanonicalMidsphere3, canonicalSkeletonSphereSpace, sphere_curvatureDimension, roughCD_of_metricCoupling_partition}` (**PASS**)
     - `cor_BM_roughBS_diam_bd` $\to$ above $\cup$ `{thm_Bonciocat_BM}` (**PASS**)
     - `thm_LinearHirsch_BS` $\to$ `{sphere_curvatureDimension, voronoiRadius_le_maxFacetCircumradius, lem_comb_vs_met_diam, roughCD_of_metricCoupling_partition, thm_Bonciocat_BM}` (**PASS**)
     - `lem_nPolytopal_graph_nonnegBS` & `lem_threePolytopal_graph_nonnegBS` $\to$ `{schlegelEmbedding, TauCeti.MetricMeasureSpace.dynamicCurvatureDimension_of_nonpos_of_finrank_le, roughCD_of_metricCoupling_partition}` (**PASS**)
     - `prop_polytope_facet_positive_roughRicci` $\to$ `{sphere_curvatureDimensionInfinity, thm_BS_Stability}` (**PASS**)

---

## 3. Deep Mathematical & Specification Fidelity Audit

### 3.1 Core Definitions & Headline Theorems vs. `RoughRicciPolytopal-Nov26.tex`

- **Foundational Definitions ([Interfaces.lean](RoughRicciPolytopes/Interfaces.lean))**:
  - `ConvexPolytope N` (`lines 63–129`): Full-dimensional (`(interior carrier).Nonempty`) convex hull of a finite `Finset (Euc N)`, vertices defined as `P.carrier.extremePoints ℝ`, `oneSkeleton` adjacency via `u ≠ v ∧ IsExposed ℝ P.carrier (segment ℝ u.1 v.1)` (proved equivalent to extreme 1-faces via Weyl–Minkowski polyhedrality in `SkeletonAndFaces.lean`), and `combDiam := P.oneSkeleton.diam`. Exact match to §1 (`lines 305–310` of the paper).
  - `IsRoughIntermediate`, `IsRoughGeodesicSpace`, `IsStrongRoughIntermediate` (`lines 136–150`): Exact match to Definition 1 and Eq. (430).
  - `perturbedWassersteinPlus` / `Minus` (`lines 156–182`): Exact $L^2(q)$ infima of $((d(x_0, x_1) \mp h)_+)^2$ over `TauCeti.IsCoupling q ν₀ ν₁`, matching Definition 2.
  - `RoughCurv`, `RoughCD`, `RoughCDs` (`lines 219–291`): Formulated over bounded-support absolutely continuous probability laws in `TauCeti.WassersteinSpace 2 X` (`P_∞(M)`, proved identical to `P_2^{ac}(M)` on bounded/compact/finite spaces in `isBoundedSupportAbsCont_iff_absCont_of_boundedSpace`), quantifying `∀ N' ≥ N` using `TauCeti.renyiEntropy` and `TauCeti.distortionTau`. Exact match to Definitions 3 & 4, and cleanly supports `N = 1` in `thm_Bonciocat_BM` ([RoughBonnetMyers.lean](RoughRicciPolytopes/RoughTransport/RoughBonnetMyers.lean#L94-L110)) by testing at `N' = 1 + ε > 1`.
  - `VoronoiDiscretization` (`lines 394–516`): Tie-broken Borel Voronoi partition with unconditional proof of `D.discreteMMS.support = Set.univ` whenever `[M.reference.IsOpenPosMeasure]`, preventing singleton/empty-support degeneration in Bonnet–Myers bounds.
- **Unconditional Pillar S ([SphereCD/](RoughRicciPolytopes/SphereCD/))**:
  - `SphereMMS N c r hr` wraps `Metric.sphere c r` in `RoundSphere N c r` so its intrinsic great-circle metric `r * angle (x - c) (y - c)` never collides with Mathlib's ambient Euclidean chordal `MetricSpace` instance, and proves equality with `TauCeti.Manifold.riemannianEDist` ([SphericalMetricMeasure.lean](RoughRicciPolytopes/SphereCD/SphericalMetricMeasure.lean#L641-L646)).
  - `circle_curvatureDimension` ($CD(0, 1)$ on $S^1$), `unitSphere_curvatureDimension` ($CD(N-1, N)$ on $S^N$, $N \ge 2$, proved in `6,346` LOC via ambient radial-cone Kantorovich duality, McCann antipodal exclusion, Alexandrov second-order differentiability, Sard's theorem, and Minkowski determinant concavity), `sphere_curvatureDimension`, and `sphere_curvatureDimensionInfinity` carry **zero** external geometric typeclasses.
- **Theorem 3 ([Main.lean](RoughRicciPolytopes/Main.lean#L912-L1060))**:
  - `thm_LinearHirsch_BS` proves `(P.combDiam : ℝ) ≤ ρ₀ * Real.pi + δ` unconditionally for **all `1 ≤ N`** (handling `N = 1` convex polygons by proving `polygon_sphericalGraphPathDist_eq_vertexSphericalDist` via 2D monotone circular-arc walks, and `2 ≤ N` via `thm_Bonciocat_BM`), while `thm_LinearHirsch_BS_curvatureForm` properly guards the $(N-1)/K$ rewriting with `2 ≤ N` (`0 < K` strictly proved, avoiding `0 / 0 = 0` junk division at `N = 1`).

### 3.2 Independent Non-Vacuity Verification of `CanonicalMidsphere3`

- **Audit Observation**: Following the streamlined `M4` scope (`a2abdd3`), Theorem 1 (`thm_pos_roughBS_3polyhedra`) and Corollary 2 (`cor_BM_roughBS_diam_bd`, `cor_BM_roughBS_diam_bd_sharp`) take an explicit `(C : CanonicalMidsphere3 P)` witness ([PolarMidsphereAndBalancing.lean](RoughRicciPolytopes/Midsphere3/PolarMidsphereAndBalancing.lean#L92-L123)), leaving Koebe–Andreev–Thurston circle packing as future work. However, because `a2abdd3` also dropped Platonic witness files, **no concrete `CanonicalMidsphere3 P` instance was constructed anywhere in `RoughRicciPolytopes/` or `Checks/`**, leaving a potential audit question: *could the 9 fields of `CanonicalMidsphere3 P` contain a subtle sign, normalization, or indexing inconsistency making the structure uninhabited?*
- **Independent Machine-Checked Resolution**: During this audit, we authored and typechecked a standalone 190-line Lean 4 verification script (`IndepAudit.cube3CanonicalMidsphere : CanonicalMidsphere3 Cube3` and `IndepAudit.check_cube3_thm1_and_cor2`) against the compiled library (`LEAN_NUM_THREADS=2 lake env lean`), setting `P_can := Cube3`, `c := 0`, `r_mid := Real.sqrt 2`, and `tangencyPoint := Sym2.lift (midpoint)`, proving edge-line orthogonality and antipodal centroid balance $\sum_{e \in E} p_e = 0$, and instantiating both Theorem 1 (`K = 1/2, N = 2`) and sharp Corollary 2 with `#print axioms` reporting strictly `[propext, Classical.choice, Quot.sound]`. **This confirms with kernel certainty that `CanonicalMidsphere3 P` is consistent and non-vacuous.**

### 3.3 Five Subtle Mathematical & Modeling Nuances Identified

1. **Informal Proof Gap in Manuscript Lemmas 5 & 6 Repaired in Lean ([NonnegPolytopalGraphs.lean](RoughRicciPolytopes/Curvature/NonnegPolytopalGraphs.lean#L1093-L1203))**:
   - In `RoughRicciPolytopal-Nov26.tex` (`lines 587–588`), the informal proof of Lemma `lem:3polytopal-graph-nonnegBS` states: *"Let $r$ be the maximal length of an edge of $G'$ in $\mathbf{R}^2$. Observe that, for $x$ and $y$ in $G'$, we have that $|d_{G'}(x,y) - d(x,y)| \le r$."* For non-adjacent vertices on general planar embeddings (or unweighted combinatorial $d_G$), that pairwise bound does not hold globally in terms of $r$ alone.
   - `NonnegPolytopalGraphs.lean` repairs this cleanly without weakening the lemma statement (*"$C_G$ is a constant that depends on the projection of $G$ to $\mathbf{R}^{N-1}$"*): it embeds $V(G)$ via `schlegelVertexEmbedding` ($N \ge 3$) or `circleUnwrap` ($N = 2$) into `BoxMMS (N - 1) R_B`, constructs genuine Euclidean Voronoi cells `combGraphBoxCell`, transfers `CD(0, N - 1)` from `BoxMMS`, and defines `polytopeGraphWeakScale` (`lines 1093–1103`) using the box diameter `R_vor = 2√(N-1) R_B` plus the finite maxima `D_lift` and `D_push` of $|d_G(u, v) - \|p_u - p_v\||$.
2. **Proof Shortcut in Remark 12 (`rem_LinearHirsch_multiplicativeStretch`, [Main.lean](RoughRicciPolytopes/Main.lean#L1807-L1815)) & Triviality of Restricted Spherical Diameter Bounds**:
   - In Remark 12, the paper motivates $\Delta \le \lambda_P (\rho_0 \pi + \sqrt{8\rho_0\pi W})$ via strong rough curvature `RoughCDs` and `thm_Bonciocat_BM` on $(V', d_S, m_h)$. In [Main.lean](RoughRicciPolytopes/Main.lean#L1807-L1815), `rem_LinearHirsch_multiplicativeStretch` proves the exact target inequality by combining `vertexSphericalDist ≤ ρ₀ * π` (elementary inclusion in $S^N(c^*, \rho_0)$) with `0 ≤ √(8 * ρ₀ * π * W)` (`linarith`), without invoking `RoughCDs` or `thm_Bonciocat_BM`.
   - Likewise, as noted in Remark 11 of the manuscript itself (`line 801`), on $(V', d_S)$ the sharper bound $\mathrm{diam}(V', d_S) \le r_{\mathrm{mid}}\pi$ already holds trivially by sphere inclusion ([PolarMidsphereAndBalancing.lean](RoughRicciPolytopes/Midsphere3/PolarMidsphereAndBalancing.lean#L477-L481)), although `cor_BM_roughBS_diam_bd` genuinely routes through `thm_pos_roughBS_3polyhedra` and `thm_Bonciocat_BM`. By contrast, **Theorem 3 (`thm_LinearHirsch_BS`) is genuinely non-trivial** because $d_{G'}^{\mathrm{path}}$ can strictly exceed $\rho_0\pi$ (`Cube3` has $\mathrm{diam}(V', d_S) = \pi/\arccos(1/3) \approx 2.552 < 3 = \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$).
3. **2D Single-Facet Model in Remark 7 (`rem_transversal_strip_sturmEDist_ge`, [RadialAndSchlegel.lean](RoughRicciPolytopes/Polytopes/RadialAndSchlegel.lean#L2464-L2675))**:
   - Manuscript Remark 7 (`lines 629–635`) discusses edge-subdivision strip measures on the $(N-1)$-dimensional boundary $\partial P$ of an $N$-polytope. Following Gate G5.4 ([MISSION_DIRECTIVE.md](MISSION_DIRECTIVE.md#L443)), `RadialAndSchlegel.lean` formalizes the concrete 2D single-facet model `unitSquare2 = [0, 1]^2` (`unitSquareMeasure`) vs. $4n$ inward radial sectors indexed by boundary $1/n$-subdivision points (`StripSubdivIndex n` with boundary cycle metric). Note that its lower bound $\ell_T = (3/2 - \sqrt{2})/32768 > 0$ is extracted from the metric gap between boundary perimeter distance ($\ge 3/2$) and 2D chordal Euclidean distance ($\le \sqrt{2}$) across opposite boundary collars `R_bot` and `R_top` (`lines 2481–2484`, `2608–2615`).
4. **Unnormalized vs. Probability-Normalized Spherical Reference Measure ([SphericalMetricMeasure.lean](RoughRicciPolytopes/SphereCD/SphericalMetricMeasure.lean#L710-L712), [DiscretizationStability.lean](RoughRicciPolytopes/RoughTransport/DiscretizationStability.lean#L918-L971))**:
   - While the manuscript (`lines 666, 727, 750`) writes normalized volume $\mathrm{vol}_N$, `SphereMMS N c r hr` uses unnormalized $N$-dimensional Hausdorff surface measure $\mu_H^N$. Mathematically, `CurvatureDimension`, `CurvatureDimensionInfinity`, `RoughCurv`, `RoughCD`, and `RoughCDs` are **invariant** under positive constant scaling $m \mapsto c \cdot m$ ($-\log c$ cancels across $(1-t) + t = 1$ in Boltzmann entropy, and $c^{1/N'}$ factors out of both sides of Rényi entropy). For Sturm's $\mathbb{D}$-distance, `DiscretizationStability.lean` properly includes the mass factor $m(X)^{1/2}$ in `sturmEDist_voronoiDiscretization_le_mul` (`𝔻 ≤ R · m(X)^{1/2}`) alongside the normalized corollary `sturmEDist_voronoiDiscretization_le` (`𝔻 ≤ R`).
5. **Codebase Size Expansion (`3.22x` Initial Estimate)**:
   - Total Lean LOC reached `21,426` across `18` files vs. `~6,650` LOC estimated in `MISSION_DIRECTIVE.md` §3.3. The growth is concentrated in `SphereCD/` (`10,058` LOC vs. `~1,300` estimated — `McCannSphereCD.lean` alone is `6,346` LOC) and `Polytopes/` (`3,687` LOC vs. `~1,000` estimated), reflecting the substantial analytical work required to discharge McCann's spherical optimal transport theorem and Weyl–Minkowski / Balinski / Schlegel geometry unconditionally without custom axioms.

---

## 4. Multi-Agent Workflow, Hardware Guardrails, & `gemma4:12B` Provenance Audit

### 4.1 Git Commit Topology, Worktree Isolation, & Sequential Slot Discipline

- **Exclusive Module Boundaries**: Inspection of `git show --name-only` across all five worker commits (`b43843b` `worker-transport`, `411f74a` `worker-polytope`, `fef6ebe` `worker-sphere-cd`, `f8c5b37` `worker-midsphere`, `6e045bf` `worker-main`) confirmed **zero out-of-boundary edits**. Root barrel exports (`RoughRicciPolytopes.lean`, `Checks.lean`), `Interfaces.lean` (`M0`, including the `d84fe2a` `@[expose] public section` fix), `--no-ff` merges, `blueprint/`, `report/`, `README.md`, and `AUDIT.md` were handled solely by `@coordinator` on `main`.
- **Single-Active-Slot Timeline**: Parsing all `40` messages on the swarm board (`2026-11-24 14:19:40` through `2026-11-25 08:02:04`, ~`17.7` hours wall-clock across two user pause intervals documented in `.agents/checkpoints/`) confirmed strict non-overlapping handoffs:
  `M0` $\to$ `worker-transport` $\to$ `verifier-transport` $\to$ `worker-polytope` $\to$ `verifier-geom` $\to$ `worker-sphere-cd` $\to$ `verifier-transport` $\to$ `worker-midsphere` $\to$ `verifier-geom` $\to$ `worker-main` $\to$ `verifier-transport` $\to$ `verifier-geom` $\to$ `M7` $\to$ `verifier-transport` $\to$ `verifier-geom`. At no point were two Lean workers or both verifiers active concurrently.

### 4.2 Local-Model (`gemma4:12B`) Telemetry & Provenance Gate (`G8`)

Independent analysis of `.agents/gemma_usage.jsonl` (`236` JSONL records), `.agents/gemma_accepted/` (`11` `.lean` files), and `.agents/gemma_escalations/` (`39` `.json` files) confirmed:

| Milestone | Logged `gemma4:12B` Trials | Accepted (`T0`) | Escalated after 5 Retries | Rejected Attempts | Forbidden-Token Rejects |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `M1` (`RoughTransport`) | 90 | 2 | 17 | 84 | 4 |
| `M2` (`Polytopes`) | 36 | 3 | 6 | 33 | 0 |
| `M3` (`SphereCD`) | 15 | 1 | 2 | 14 | 0 |
| `M4` (`Midsphere3`) | 59 | 4 | 7 | 55 | 0 |
| `M5`–`M6` (`Curvature`/`Main`) | 36 | 1 | 7 | 35 | 0 |
| **Total** | **236** | **11** | **39** | **221** | **4** |

- **Exact Trial Accounting**: `39` escalated declarations $\times\ 5$ failed attempts $= 195$ attempts, plus `41` attempts across the `11` accepted declarations (`11` accepted + `30` prior failed retries) $= \mathbf{236}$ logged calls (`0` missing usage records, `0` empty candidate proofs, `0` zero-latency entries).
- **Resource & Error Profile**: Inference latency ranged from `15.3s` to `69.5s` (median `27.8s`, cumulative `7,099.1s` $\approx 1.97\text{ h}$); Lean check time had median `7.0s` (cumulative `1,722.6s` $\approx 28.7\text{ min}$); total output tokens $= 40,508$ (median `118`). Compiler rejections broke down into `other` (`81`), `unsolved goals` (`46`), `syntax` (`42`), `unknown identifier` (`41`), and `type mismatch` (`15`).
- **Governance Limitation (`Opt-In Tier Tagging`)**: Inspection of [tools/check_gemma_provenance.py](tools/check_gemma_provenance.py#L60-L76) shows `determine_declaration_tier` checks **only** for an explicit `-- tier: T0` comment (`PRIMREC_OR_LIST_RE` carried over from `S4TuringPoisson` on line 29 is unused, and unannotated declarations return `None`). Consequently, `T0` tagging density dropped from `26.0%` (`19/73` in `M1`) and `10.0%` (`11/110` in `M4`) to `1.8%`–`2.0%` (`9/449` in `M2`, `8/439` in `M5+M6`), leaving `800` declarations unclassified.

### 4.3 Workspace & Legacy-Script Hygiene Findings

1. **Untracked External Symlink in `.worktrees/`**: `.worktrees/` contains an untracked symlink `.worktrees/Turing-recursive -> ../../Turing-recursive` (timestamp `2026-11-25 05:21`, gitignored) pointing to an unrelated sibling repository (`391` additional `gemma_usage.jsonl` entries exist in that external directory). It did not affect git history or root telemetry, but should be removed.
2. **Residual `S4TuringPoisson` Naming & Pre-Bootstrap `PREREQUISITES.md`**:
   - `tools/` retains legacy names from `S4TuringPoisson` (`tools/s4tp_index.py`, `S4TP_ROOT` in [tools/workflow_control.py](tools/workflow_control.py#L103), and `docs/cmpp/routing.md` docstring reference in `check_gemma_provenance.py`; the first pause checkpoint `ckpt_20261124T222149Z_pause.json` also caught `Smoothing/CMPP/*.lean` contract paths before commit `f5a40e8` fixed them).
   - A stale pre-bootstrap diagnostic (`PREREQUISITES.md`, recording `Verdict: MISSING` for the unused `leap-cli` / LEMMA path before `M0` initialized the `TauCeti` Lake project) was present in `0ebf072` and removed during GitHub upload preparation.

---

## 5. Blueprint, Executive Report, & Documentation Audit

- **Automated & Visual Checks**:
  - `build_dep_graph.py check-labels`: `30` labels, `0` unresolved `\uses`, `0` cycles, `0` duplicates.
  - `blueprint/lean_decls`: `78` unique declarations, all `78/78` present and sorry-free in the compiled Lean environment.
  - `blueprint/dep_graph.dot` & [report/blueprint_dep_graph.pdf](report/blueprint_dep_graph.pdf): `25/25` green nodes (`19` `#1CAC78` proved + `6` `#B0ECA3` definitions).
  - [report/final_executive_report.pdf](report/final_executive_report.pdf): `4` pages (`3` main-body pages + `1` portrait DAG appendix, well within `<= 6` pages), `0 Overfull \hbox`, `0` undefined references. Module counts, LOC (`21,426`), declaration counts (`1,922` total, `78` blueprint), and theorem signatures in Listing 1 match the codebase verbatim.
  - [README.md](README.md) and [AUDIT.md](AUDIT.md): Module line counts and descriptions match `wc -l` across all `18` files (`21,426` total).
- **Two Minor Non-Blocking Prose Nits in [blueprint/src/content.tex](blueprint/src/content.tex)**:
  1. `blueprint/src/content.tex:244`: The proof prose for `rem_transversal_strip_motivation` cites `\texttt{RoughRicciPolytopes/Curvature/NonnegPolytopalGraphs.lean}`, whereas `rem_transversal_strip_sturmEDist_ge` is actually proved in [RoughRicciPolytopes/Polytopes/RadialAndSchlegel.lean](RoughRicciPolytopes/Polytopes/RadialAndSchlegel.lean#L2464) (the formal `\lean{RoughRicciPolytopes.rem_transversal_strip_sturmEDist_ge}` tag itself is accurate).
  2. `blueprint/src/content.tex:137`: States $\mathbb{D}(M_h, M) \le R$ without noting the $m(M)^{1/2}$ factor required when the reference measure $m$ is unnormalized (`sturmEDist_voronoiDiscretization_le_mul`).

---

## 6. Prioritized Recommendations (All 4 Resolved & Verified Post-Audit)

1. **Add Concrete `CanonicalMidsphere3 Cube3` Check to `Checks/PolytopeChecks.lean`** — **DONE**: Added `cube3CanonicalMidsphere : CanonicalMidsphere3 Cube3` (`c = 0`, `r_mid = √2`, edge midpoints) and `check_cube3_thm1_and_cor2` to [Checks/PolytopeChecks.lean](Checks/PolytopeChecks.lean) (`357` LOC); verified via `LEAN_NUM_THREADS=2 lake build --wfail`, `bash tools/collect_axioms.sh` (`1,946` audited declarations, `21,622` total LOC, `80` tracked blueprint declarations), and `LEAN_NUM_THREADS=2 lake env leanchecker Checks.PolytopeChecks` (`exit 0`).
2. **Document Barrel `leanchecker` `SIGSEGV` (`exit=139`)** — **DONE**: Added explicit concrete-module vs. barrel-root warning to [README.md](README.md#L62-L64).
3. **Tighten `check_gemma_provenance.py` Tier Detection** — **DONE**: Added `is_heuristic_t0_candidate`, `untagged_t0_candidates` reporting, and `--infer-t0` flag in [tools/check_gemma_provenance.py](tools/check_gemma_provenance.py); running `--diff d84fe2a..main` passes (`50` explicit T0 decls, `0` violations) while flagging `35` historical untagged short algebraic/arithmetic candidates when `--infer-t0` is enabled for future workflows.
4. **Clean Minor Prose & Workspace Artifacts** — **DONE**: Updated [blueprint/src/content.tex](blueprint/src/content.tex) lines `137`, `244`, and `prop_adversarial_checks`, removed `.worktrees/Turing-recursive` and `PREREQUISITES.md`, and rebuilt both `leanblueprint` (`25/25` green, `80` decls) and [report/final_executive_report.pdf](report/final_executive_report.pdf) (`4/6` pages, `0 Overfull \hbox`).
