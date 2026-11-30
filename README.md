# Positive Rough Ricci Curvature & Spectral Geometry of Polytopal Graphs (Lean 4)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Pablo Suárez-Serrato's manuscripts:
- **V1**: *"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`, `RoughRicciPolytopes/Main.lean`)
- **V3 (2026)**: *"Alexandrov Comparison and Spectral Geometry of Polytopal Graphs"* (`AlexandrovSpectralPolytopes-2026.tex`, `RoughRicciPolytopes/MainAlexandrovSpectral2026.lean`)

## Summary Status

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib4 + `TauCeti v4.36.0`, Lake 5.0.0)
- **Modules & Scale**: `49` Lean 4 source files (`136,806` LOC across `RoughRicciPolytopes/` and `Checks/`), `50` `leanblueprint` dependency nodes (`41` proved `#1CAC78` + `9` definition `#B0ECA3` = **100% green**), `183` tracked blueprint declarations, and `9,576` audited repository declarations total
- **Axioms**: `0 sorryAx`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` — strictly `{propext, Classical.choice, Quot.sound}`
- **Unconditional Pillars & Main Theorems**:
  - **Pillar S** (`SphereCD/*`): unconditional synthetic $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on every round sphere $S^N(c, r)$ ($N \ge 1$, $r > 0$).
  - **Pillar B** (`BoundaryAlexandrov/*`, `Polytopes/SkeletonPathStretch.lean`): unconditional $\mathrm{RCD}(0, d-1)$, Alexandrov $\mathrm{CBB}(0)$, essential non-branching, Bishop--Gromov volume comparison, spherical Crofton link $\theta_v \le 1$, exact conical balls, and sharp $\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$ Poincaré inequality on every convex $d$-polytope boundary ($d \ge 3$).
  - **Geometric Steinitz** (`Midsphere3/PlanarThreeConnected.lean`): unconditional planar non-crossing Schlegel embedding and Balinski $3$-connectivity for all convex $3$-polytopes.
  - **MainTheorem A** (`thm_poincare_spectral_gap`, `Spectral/*`): geodesic $\Delta$-complex FEM, pulling triangulations, $P_1$/cotangent/routed spectral gaps, refinement convergence ($\to \lambda_1(\partial P)$ and $\to 2$ on inscribed polyhedra), Cheeger/mixing/Chung/quasi-uniform corollaries, and the explicit $\partial Q_d$ continuum sandwich with $\Theta(d^5)$ Kuhn cut loss (`prop_hypercube_d5_loss`).
  - **MainTheorem B** (`thm_3d_canonical_spectral_sandwich`, `Midsphere3/*`): Cauchy planar-slice diameter ($d \ge 3$), Spherical Ring Lemma, disjoint dual facet caps, canonical spectral sandwich ($\Theta(N_V^{-1})$ scaling), closed-form 42-vertex witness $P_{\mathrm{can}}(I_1)$, bipyramid $B_q$ / stacked antiprism $A_L$ spectra, and fixed-$(K, N, D)$ equatorial separation $E_{2q}$.
  - **MainTheorem C** (`thm_bishop_gromov_polytopal`, `Doubling/TheoremC.lean`): $\rho_{\mathrm{vol}}$-free Voronoi/path doubling ($\le 5^{d-1}$), conical vertex-ball bounds, and combinatorial doubling.
  - **MainTheorem D & Calibration** (`RoughTransport/SharpCalibration.lean`, `BoundaryRoughCD/*`): sharp $K = 0$ vacuity thresholds ($D/(4\Lambda)$ weak, $D/2$ strong), $\rho_{\mathrm{vol}} = 1$ connected broom-graph separation $\mathrm{Br}_{2q, M}$, calibrated boundary rough $CD(0, d-1)$, geodesic icosahedra $I_k$ acuteness & half-chord table ($I_2..I_4$ calibrated non-vacuity), intermediate-scale dimension optimality on $\varepsilon_n$-nets and concrete finite $I_{32}$ ($N = 3/2 < 2$ refutation), multiplicative graph transfer, and sharpened $L^2$ strip defect $(3/2 - \sqrt{2})/256$.
  - **Analytical Families & Realization Invariants** (`Families/*`): $T_d$, $\beta_d$, $Q_d$, $C_d(n)$, $KM_d(\varepsilon)$, $P_{\mathrm{trig}}(2q)$ exterior-algebra altitude cancellation, and `thm_realization_invariants`.
- **Explicit Witness Scoping (Theorem 1, Corollary 2, MainTheorem B)**: Canonical midsphere realizations are passed explicitly via `CanonicalMidsphere3 P` (plus `HasEdgeSegmentTangency` where edge-segment tangency enters), leaving Koebe–Andreev–Thurston circle-packing existence as future work; `Cube3`, `canonicalIcosahedronI1`, and `canonicalBipyramid q` provide kernel-checked concrete instances in `Checks/AlexandrovSpectralChecks.lean`.

## Repository Layout

```text
PositiveRoughRicci-Polytopes/
├── RoughRicciPolytopes.lean                       # Root library exports
├── Checks.lean                                    # Root adversarial check imports
├── RoughRicciPolytopes/
│   ├── Interfaces.lean                            # Shared MMS, rough CD, polytope & Voronoi contracts
│   ├── RoughTransport/                            # Perturbed W_2, BS stability, Bonnet-Myers, vacuity & sharp calibration + broom
│   ├── Polytopes/                                 # Facets, Schlegel, intrinsic boundary & CBB(0) / stretch
│   ├── BoundaryAlexandrov/                        # Smooth approximation, RCD(0, d-1), Bishop-Gromov & pi^2 Poincare
│   ├── SphereCD/                                  # Unconditional Pillar S: CD((N-1)/r^2, N) & CD((N-1)/r^2, infty)
│   ├── Spectral/                                  # SimplexFEM, IntrinsicDeltaComplex, Pulling, Theorem A, Cheeger/Mixing/Chung, Qd loss
│   ├── Midsphere3/                                # Steinitz, CanonicalMidsphere3, P_can(I_1), Ring Lemma, Theorem B, B_q/A_L, E_{2q}
│   ├── Doubling/                                  # MainTheorem C (polytopal Bishop-Gromov doubling)
│   ├── BoundaryRoughCD/                           # Jung-Voronoi, MainTheorem D, I_k acuteness, I_32 dim-opt, graph transfer
│   ├── Curvature/                                 # V1 polytopal & facet-centroid rough curvature
│   ├── Families/                                  # T_d, beta_d, C_d(n), KM_d, P_trig(2q), RealizationInvariants
│   ├── Main.lean                                  # V1 headline theorems (Theorem 1, Corollary 2, Theorem 3, Remarks 11-13)
│   └── MainAlexandrovSpectral2026.lean            # V3 master entry point (MainTheorems A-D & V3 results)
├── Checks/
│   ├── GeoTransportChecks.lean                    # V1 transport & strip separation checks
│   ├── PolytopeChecks.lean                        # V1 Cube3, Square2, Hypercube4 witnesses
│   └── AlexandrovSpectralChecks.lean              # V3 Gate L7 anti-vacuity & benchmarks_v3.json suite
├── blueprint/                                     # 50-node 100%-green leanblueprint web DAG, DOT & print PDF
├── report/                                        # V1 & V3 executive audit reports (5+1 pages) & portrait dep graphs
├── tools/                                         # collect_axioms.sh, audit_axioms.lean, 24k gemma4:12B loop & provenance checker
├── AUDIT.md                                       # V1 Gate G1-G10 audit ledger
├── AUDIT_V3_2026.md                               # V3 Gate L1-L12 audit ledger & 3-tier triage log
└── LICENSE.md                                     # Non-commercial AGPLv3 license
```

## Build & Verification Commands

```bash
# Strict full library & check build (24 GB RAM-safe thread cap)
LEAN_NUM_THREADS=2 lake build --wfail

# Header, <=100-col width, forbidden-token scan & full 9,576-declaration #print axioms audit
LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh

# Replay concrete modules sequentially in the Lean kernel checker
# Note: in Lean v4.36.0, invoke leanchecker on concrete modules rather than empty barrel roots
# RoughRicciPolytopes or Checks (which exit 139 / SIGSEGV).
for mod in \
  RoughRicciPolytopes.Main \
  RoughRicciPolytopes.MainAlexandrovSpectral2026 \
  Checks.GeoTransportChecks \
  Checks.PolytopeChecks \
  Checks.AlexandrovSpectralChecks; do
  LEAN_NUM_THREADS=2 lake env leanchecker --verbose "$mod"
done
```

## License

Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use; see [LICENSE.md](LICENSE.md) for details.
