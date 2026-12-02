# Positive Rough Ricci Curvature & Spectral Geometry of Polytopal Graphs (Lean 4)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Pablo Suárez-Serrato's manuscripts:
- **V1**: *"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`, `RoughRicciPolytopes/Main.lean`)
- **V3 (2026)**: *"Alexandrov Comparison and Spectral Geometry of Polytopal Graphs"* (`AlexandrovSpectralPolytopes-2026.tex`, `RoughRicciPolytopes/MainAlexandrovSpectral2026.lean`)
- **V7 (2026)**: *"Alexandrov comparison and spectral geometry of polytopal graphs"* (`AlexandrovSpectralPolytopes-V7-2026.tex`, `RoughRicciPolytopes/MainAlexandrovSpectralV7_2026.lean`)

## Summary Status

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib4 + `TauCeti v4.36.0`, Lake 5.0.0)
- **Modules & Scale**: `61` Lean 4 source files (`170,546` LOC across `RoughRicciPolytopes/` and `Checks/`), `60` `leanblueprint` dependency nodes (`50` proved `#1CAC78` + `10` definition `#B0ECA3` = **100% green**), `239` tracked blueprint declarations, and `12,775` audited repository declarations total
- **Axioms**: `0 sorryAx`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` — strictly `{propext, Classical.choice, Quot.sound}`
- **Unconditional Pillars & Headline Theorems**:
  - **Pillar S** (`SphereCD/*`): unconditional synthetic $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on every round sphere $S^N(c, r)$ ($N \ge 1$, $r > 0$).
  - **Pillar B** (`BoundaryAlexandrov/*`, `Polytopes/SkeletonPathStretch.lean`): unconditional $\mathrm{RCD}(0, d-1)$, Alexandrov $\mathrm{CBB}(0)$, essential non-branching, Bishop–Gromov volume comparison, spherical Crofton link $\theta_v \le 1$, exact conical balls, and sharp $\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$ Poincaré inequality on every convex $d$-polytope boundary ($d \ge 3$).
  - **Radial Bi-Lipschitz, General-$K$ $(\Lambda, h)$-CD & Positive Rough-Curvature Toolkit** (`Polytopes/RadialBiLipschitz.lean`, `RoughTransport/{GeneralLambdaRoughCD,PositiveRoughConsequences}.lean`): radial bi-Lipschitz sandwich, general-$K \ge 0$ bi-Lipschitz rough-`CD` transfer + finite Bonnet–Myers, and all five Bonciocat–Sturm/Bonciocat inequalities ($h$-Talagrand, Marton concentration, Bobkov–Götze Lipschitz MGF, scale-covariant rough Brunn–Minkowski, rough Bonnet–Myers).
  - **Conforming $\Delta$-Complex Spectral Transfer & $\partial Q_d$ Loss** (`Spectral/*`): geodesic $\Delta$-complex FEM, pulling triangulations, $P_1$/cotangent/routed spectral gaps, refinement convergence, Cheeger/mixing/Chung/quasi-uniform corollaries, and $\partial Q_d$ continuum sandwich with $\Theta(d^5)$ Kuhn cut loss.
  - **V7 MainTheorem A & 3D Canonical Midspheres** (`Midsphere3/*`): geometric Steinitz, closed-form $42$-vertex $P_{\mathrm{can}}(I_1)$, Cauchy planar-slice diameter, Spherical Ring Lemma, disjoint dual caps, conformal Poincaré, sharpened $\tau^{-3}$ walk lower bound & Diaconis–Stroock crossover, closed-form $P_{\mathrm{can}}(A_L)$ on $(x^2+y^2)/4 + z^2 = 1$, antiprism-tentacle triangulations $H_{n,s}$ ($\gamma = \Theta(N_V^{-1})$, $\tau \to \infty$), all five midsphere positive-curvature inequalities, equatorial $E_{2q}$ separation, and $I_4$ projected-path pure-additive counterexample.
  - **V7 MainTheorem B, Positive Graph Transfer & Expander Exclusion** (`Doubling/TheoremC.lean`, `RoughTransport/{SharpCalibration,MedianShellExpander}.lean`, `BoundaryRoughCD/*`): polytopal Bishop–Gromov doubling, sharp $K = 0$ vacuity calibration + broom $\mathrm{Br}_{2q,M}$, Spherical Jung bound, strictly positive spherical rough curvature $K_S = (d-2)/\rho^2 > 0$ ($d \ge 3$) with linear-objective $O((d-2)^{-1/2})$ sub-Gaussian concentration, positive rough-curvature transfer to $G(P)$, intrinsic median-shell concentration ($c_*(1, 4) = 2^{-39}$) & $\phi_0$-expander exclusion, $I_k$ acuteness, and $I_{32}$ dimension optimality ($N = 3/2 < 2$ refutation).
  - **V7 MainTheorem C & 3D/4D Non-Vacuous Benchmarks** (`Families/*`, `Checks/AlexandrovSpectralV7Checks.lean`): $T_d$, $\beta_d$, $Q_d$, $C_d(n)$, $KM_d(\varepsilon)$, $P_{\mathrm{trig}}(2q)$ exterior-algebra altitude cancellation, realization invariants, acute geodesic octahedra $O_3, O_4$, 3D prolate-spheroid hulls $E_3(8, 23), E_3(20, 59)$, and 4D rational-$SO(3)$ prolate-spheroid hulls $E_4(10, 29), E_4(24, 71)$ verified against `benchmarks_v7.json`.
- **Explicit Witness Scoping (Theorem 1, Corollary 2, V7 MainTheorem A, Prop. 16, Cor. 17)**: Canonical midsphere realizations are passed explicitly via `CanonicalMidsphere3 P` (plus `HasEdgeSegmentTangency`), leaving Koebe–Andreev–Thurston circle-packing existence as future work; `Cube3`, `canonicalIcosahedronI1`, `canonicalBipyramid q`, and `canonicalStackedAntiprism L` provide kernel-checked concrete instances.

## Build & Verification Commands

```bash
# Strict full library & check build (24 GB RAM-safe thread cap)
LEAN_NUM_THREADS=2 lake build --wfail

# Header, <=100-col width, forbidden-token scan & full 12,775-declaration #print axioms audit
LEAN_NUM_THREADS=2 bash tools/collect_axioms.sh

# Replay concrete modules sequentially in the Lean kernel checker
# Note: in Lean v4.36.0, invoke leanchecker on concrete modules rather than empty barrel roots
# RoughRicciPolytopes or Checks (which exit 139 / SIGSEGV).
for mod in \
  RoughRicciPolytopes.Main \
  RoughRicciPolytopes.MainAlexandrovSpectral2026 \
  RoughRicciPolytopes.MainAlexandrovSpectralV7_2026 \
  Checks.GeoTransportChecks \
  Checks.PolytopeChecks \
  Checks.AlexandrovSpectralChecks \
  Checks.AlexandrovSpectralV7Checks; do
  LEAN_NUM_THREADS=2 lake env leanchecker --verbose "$mod"
done
```

## License

Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use; see [LICENSE.md](LICENSE.md) for details.
