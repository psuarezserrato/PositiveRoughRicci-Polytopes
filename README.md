# Positive Rough Ricci Curvature & Spectral Geometry of Polytopal Graphs (Lean 4)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Pablo Suárez-Serrato's manuscripts:
- **V1**: *"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`, `RoughRicciPolytopes/Main.lean`)
- **V3 (2026)**: *"Alexandrov Comparison and Spectral Geometry of Polytopal Graphs"* (`AlexandrovSpectralPolytopes-2026.tex`, `RoughRicciPolytopes/MainAlexandrovSpectral2026.lean`)
- **V7 (2026)**: *"Alexandrov comparison and spectral geometry of polytopal graphs"* (`AlexandrovSpectralPolytopes-V7-2026.tex`, `RoughRicciPolytopes/MainAlexandrovSpectralV7_2026.lean`)
- **Complete 2026 Release + Audit-§4**: Unconditional intrinsic Delaunay existence, compact Sturm $\mathbf{D}$-stability, explicit Fibonacci Ring Lemma & uniform $R_{\max}(\delta_0)$, Bol–Fiala spherical isoperimetry, combinatorial $\log\tau(G)$ theory, unconditional conformal Poincaré bounds, exact all-$d$ regular polytope diameters, and zero-`native_decide` Banach–Krawczyk certification of $P_{\mathrm{can}}(I_2)$ & $P_{\mathrm{can}}(I_3)$ (`RoughRicciPolytopes/MainAlexandrovSpectral2026Complete.lean`)
- **PositiveRoughRicci-2026 Release** (*"Positive rough Ricci curvature and optimal-transport inequalities on polytopal graphs"*, `PositiveRoughRicciPolytopes-2026.tex`): Strictly additive release adding general-$\Lambda$ Bonciocat–Sturm/Bonciocat consequences, weak & finite-$\arcsin$ Bonnet–Myers, logarithmic Bonnet–Myers & Gaussian quantile sharpness, anisotropic spindle-sphere sharpness, unconditional positive-Ricci $\mathsf{CD}(K, n)$ & inradius-free gnomonic hemisphere lift, and transfer / local-to-global no-go remarks (`RoughRicciPolytopes/MainPositiveRoughRicci2026.lean`, `Checks/PositiveRoughRicci2026Checks.lean`, [AUDIT_POSITIVE_ROUGH_RICCI_2026.md](AUDIT_POSITIVE_ROUGH_RICCI_2026.md), [positive_rough_ricci_2026_report.pdf](report/positive_rough_ricci_2026_report.pdf))

## Summary Status

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib4 + `TauCeti v4.36.0`, Lake 5.0.0)
- **Modules & Scale**: `79` Lean 4 source files (`269,969` LOC across `RoughRicciPolytopes/` and `Checks/`), `90` `leanblueprint` dependency nodes across 13 chapters (`79` proved `#1CAC78` + `11` definition `#B0ECA3` = **100% green**), `343` tracked blueprint declarations, and `19,714` audited repository declarations total
- **Axioms**: `0 sorryAx`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` — strictly `{propext, Classical.choice, Quot.sound}`
- **Unconditional Pillars & Headline Theorems**:
  - **Pillar S** (`SphereCD/*`): unconditional synthetic $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on every round sphere $S^N(c, r)$ ($N \ge 1$, $r > 0$).
  - **Pillar B** (`BoundaryAlexandrov/*`, `Polytopes/SkeletonPathStretch.lean`): unconditional $\mathrm{RCD}(0, d-1)$, Alexandrov $\mathrm{CBB}(0)$, essential non-branching, Bishop–Gromov volume comparison, spherical Crofton link $\theta_v \le 1$, exact conical balls, and sharp $\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$ Poincaré inequality on every convex $d$-polytope boundary ($d \ge 3$).
  - **Radial Bi-Lipschitz, General-$K$ $(\Lambda, h)$-CD & Positive Rough-Curvature Toolkit** (`Polytopes/RadialBiLipschitz.lean`, `RoughTransport/{GeneralLambdaRoughCD,PositiveRoughConsequences}.lean`): radial bi-Lipschitz sandwich, general-$K \ge 0$ bi-Lipschitz rough-`CD` transfer + finite Bonnet–Myers, and all five Bonciocat–Sturm/Bonciocat inequalities ($h$-Talagrand, Marton concentration, Bobkov–Götze Lipschitz MGF, scale-covariant rough Brunn–Minkowski, rough Bonnet–Myers).
  - **Conforming $\Delta$-Complex Spectral Transfer & $\partial Q_d$ Loss** (`Spectral/*`): geodesic $\Delta$-complex FEM, pulling triangulations, $P_1$/cotangent/routed spectral gaps, refinement convergence, Cheeger/mixing/Chung/quasi-uniform corollaries, and $\partial Q_d$ continuum sandwich with $\Theta(d^5)$ Kuhn cut loss.
  - **V7 MainTheorem A & 3D Canonical Midspheres** (`Midsphere3/*`): geometric Steinitz, closed-form $42$-vertex $P_{\mathrm{can}}(I_1)$, Cauchy planar-slice diameter, Spherical Ring Lemma, disjoint dual caps, conformal Poincaré, sharpened $\tau^{-3}$ walk lower bound & Diaconis–Stroock crossover, closed-form $P_{\mathrm{can}}(A_L)$ on $(x^2+y^2)/4 + z^2 = 1$, antiprism-tentacle triangulations $H_{n,s}$ ($\gamma = \Theta(N_V^{-1})$, $\tau \to \infty$), all five midsphere positive-curvature inequalities, equatorial $E_{2q}$ separation, and $I_4$ projected-path pure-additive counterexample.
  - **V7 MainTheorem B, Positive Graph Transfer & Expander Exclusion** (`Doubling/TheoremC.lean`, `RoughTransport/{SharpCalibration,MedianShellExpander}.lean`, `BoundaryRoughCD/*`): polytopal Bishop–Gromov doubling, sharp $K = 0$ vacuity calibration + broom $\mathrm{Br}_{2q,M}$, Spherical Jung bound, strictly positive spherical rough curvature $K_S = (d-2)/\rho^2 > 0$ ($d \ge 3$) with linear-objective $O((d-2)^{-1/2})$ sub-Gaussian concentration, positive rough-curvature transfer to $G(P)$, intrinsic median-shell concentration ($c_*(1, 4) = 2^{-39}$) & $\phi_0$-expander exclusion, $I_k$ acuteness, and $I_{32}$ dimension optimality ($N = 3/2 < 2$ refutation).
  - **V7 MainTheorem C & 3D/4D Non-Vacuous Benchmarks** (`Families/*`, `Checks/AlexandrovSpectralV7Checks.lean`): $T_d$, $\beta_d$, $Q_d$, $C_d(n)$, $KM_d(\varepsilon)$, $P_{\mathrm{trig}}(2q)$ exterior-algebra altitude cancellation, realization invariants, acute geodesic octahedra $O_3, O_4$, 3D prolate-spheroid hulls $E_3(8, 23), E_3(20, 59)$, and 4D rational-$SO(3)$ prolate-spheroid hulls $E_4(10, 29), E_4(24, 71)$ verified against `benchmarks_v7.json`.
  - **Complete 2026 Theory, Audit-§4 & Krawczyk $P_{\mathrm{can}}(I_2), P_{\mathrm{can}}(I_3)$** (`Spectral/BobenkoSpringbornExistence.lean`, `RoughTransport/V7AuditCompletions.lean`, `Families/RegularDiametersAndV7Refinements.lean`, `Midsphere3/{ExplicitRingAndCircumradius,SphericalIsoperimetry,CombinatorialLogTau,KrawczykIntervalCert,CanonicalI2I3Witness}.lean`, `Checks/AlexandrovSpectralCompleteChecks.lean`): unconditional Bobenko–Springborn intrinsic Delaunay existence (`exists_intrinsicDelaunay3`), compact Sturm $\mathbf{D}$-limit stability, exact all-$d$ intrinsic diameters $D_{\partial Q_d}, D_{\partial \beta_d}, D_{\partial T_d}$ ($d \ge 3$), sharp Hansen–Aharonov Fibonacci Ring Lemma & unconditional uniform $R_{\mathrm{can}}(G) \le R_{\max}(\delta_0)$ (MainTheorem A), unconditional Bol–Fiala spherical polygonal isoperimetry & two-sided combinatorial $\log\tau(G)$ theory (MainTheorem B), unconditional bounded-degree conformal Poincaré bounds (MainTheorem C), and pure-kernel zero-`native_decide` Banach–Krawczyk realizations $P_{\mathrm{can}}(I_2)$ ($d_2 = 6$, $162\text{V}/480\text{E}/320\text{F}$) and $P_{\mathrm{can}}(I_3)$ ($d_3 = 20$, $642\text{V}/1920\text{E}/1280\text{F}$) certified to $< 10^{-14}$.
  - **PositiveRoughRicci-2026 Release (Waves `P2-W1`–`P2-W4`)** (`RoughTransport/{LambdaPositiveConsequences,WeakAndLogBonnetMyers}.lean`, `SphereCD/SpindleSharpness.lean`, `BoundaryAlexandrov/SphericalSmoothHypersurfaceCD.lean`, `BoundaryRoughCD/{GnomonicHemisphereCD,BonnetMyersNoGo}.lean`, `Checks/PositiveRoughRicci2026Checks.lean`): general-$\Lambda \ge 1$ perturbed Wasserstein distances & `RoughLambdaCurv`, bi-Lipschitz `Curv` transfer, complete-separable Bonciocat–Sturm/Bonciocat consequences (including $m \in \mathcal{P}_2^{\mathrm{ac}}$), weak-roughness $(\Lambda, h)$ and finite-space $\arcsin$ Bonnet–Myers, locally-finite infinite-measure counterexample, optimal-$t$ logarithmic Bonnet–Myers with 1D truncated Gaussian quantile $\sqrt{8}$ sharpness & crossover, unconditional anisotropic spindle-sphere sharpness ($N = 1$, integer $N \ge 2$, and finite Voronoi discretizations), unconditional positive-Ricci $\mathsf{CD}(K, n)$ & inradius-free gnomonic hemisphere lift, synced `RoughLambdaCurv` graph bounds & $2 R_S$ pushforward comparison, transfer/support-ODE no-go, local-to-global convex $3$-polytopal prism family $P_L$, and $\Lambda h < 1$ unweighted-graph phase transition.
- **Explicit Witness Scoping (Theorem 1, Corollary 2, V7 MainTheorem A, MainTheorems A–C, Prop. 16, Cor. 17)**: Canonical midsphere realizations are passed explicitly via `CanonicalMidsphere3 P` (plus `HasEdgeSegmentTangency`), leaving Koebe–Andreev–Thurston circle-packing existence as future work; `Cube3`, `canonicalIcosahedronI1`, `canonicalIcosahedronI2`, `canonicalIcosahedronI3`, `canonicalBipyramid q`, and `canonicalStackedAntiprism L` provide kernel-checked concrete instances.

## Build & Verification Commands

```bash
# Strict full library & check build (24 GB RAM-safe thread cap)
LEAN_NUM_THREADS=2 lake build --wfail

# Header, <=100-col width, forbidden-token scan & full 19,714-declaration #print axioms audit
LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh

# Replay concrete modules sequentially in the Lean kernel checker
# Note: in Lean v4.36.0, invoke leanchecker on concrete modules rather than empty barrel roots
# RoughRicciPolytopes or Checks (which exit 139 / SIGSEGV).
for mod in \
  RoughRicciPolytopes.Main \
  RoughRicciPolytopes.MainAlexandrovSpectral2026 \
  RoughRicciPolytopes.MainAlexandrovSpectralV7_2026 \
  RoughRicciPolytopes.MainAlexandrovSpectral2026Complete \
  RoughRicciPolytopes.MainPositiveRoughRicci2026 \
  Checks.GeoTransportChecks \
  Checks.PolytopeChecks \
  Checks.AlexandrovSpectralChecks \
  Checks.AlexandrovSpectralV7Checks \
  Checks.AlexandrovSpectralCompleteChecks \
  Checks.PositiveRoughRicci2026Checks; do
  LEAN_NUM_THREADS=2 lake env leanchecker --verbose "$mod"
done
```

## License

Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use; see [LICENSE.md](LICENSE.md) for details.
