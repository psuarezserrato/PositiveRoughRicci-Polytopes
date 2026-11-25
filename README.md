# Positive Rough Ricci Curvature on Polytopal Graphs (Lean 4)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Pablo Suárez-Serrato's manuscript *"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`).

## Summary Status

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib v4.35 / Lake 5.0.0)
- **Modules & Scale**: `18` Lean 4 source files (`21,622` LOC across `RoughRicciPolytopes/` and `Checks/`), plus `25` `leanblueprint` dependency nodes (`19` proved `#1CAC78` + `6` definition `#B0ECA3`, `80` tracked blueprint declarations, `1,946` audited declarations total)
- **Axioms**: `0 sorryAx`, `0` custom axioms — strictly `{propext, Classical.choice, Quot.sound}`
- **Unconditional Pillars**:
  - **Pillar S** (`RoughRicciPolytopes.sphere_curvatureDimension` and `RoughRicciPolytopes.sphere_curvatureDimensionInfinity`): unconditional synthetic $CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on every round sphere $S^N(c, r)$ ($N \ge 1$, $r > 0$), proved with zero uninstantiated external geometric typeclasses.
  - **Geometric Steinitz** (`RoughRicciPolytopes.thm_Steinitz_geometric`): every convex $3$-polytope has a closed non-crossing planar Schlegel embedding in $\mathbb{R}^2$ and a $3$-connected $1$-skeleton.
  - **Theorem 3** (`RoughRicciPolytopes.thm_LinearHirsch_BS` and `RoughRicciPolytopes.thm_LinearHirsch_BS_curvatureForm`): unconditional rough curvature-dimension and combinatorial diameter bounds for all convex $(N+1)$-polytopes ($N \ge 1$).
- **Explicit Witness Scoping (Theorem 1 & Corollary 2)**: Theorem 1 (`thm_pos_roughBS_3polyhedra`) and Corollary 2 (`cor_BM_roughBS_diam_bd`, `cor_BM_roughBS_diam_bd_sharp`) accept an explicit canonical midsphere witness `C : CanonicalMidsphere3 P` and construct the full-support spherical Voronoi discretization unconditionally in `PolarMidsphereAndBalancing.lean`. Constructing a canonical midsphere from an arbitrary abstract planar $3$-connected graph (Koebe–Andreev–Thurston circle packing) is left as future work.

## Repository Layout

```text
PositiveRoughRicci-Polytopes/
├── RoughRicciPolytopes.lean                  # Root library exports
├── Checks.lean                               # Root adversarial check imports
├── RoughRicciPolytopes/
│   ├── Interfaces.lean                       # M0 shared metric-measure, rough CD, polytope & Voronoi contracts
│   ├── RoughTransport/
│   │   ├── PerturbedWasserstein.lean         # h-perturbed Wasserstein bounds & weak-to-strong CDs bridge
│   │   ├── DiscretizationStability.lean      # Bonciocat–Sturm discretization stability (thm_BS_Stability)
│   │   └── RoughBonnetMyers.lean             # Rough Bonnet–Myers diameter theorem
│   ├── Polytopes/
│   │   ├── SkeletonAndFaces.lean             # Weyl–Minkowski facets, 1-skeleton connectivity & N=1 polygon case
│   │   └── RadialAndSchlegel.lean            # Radial homeomorphism, Schlegel, c*/rho_0, circumradius & strip bound
│   ├── SphereCD/
│   │   ├── SphericalMetricMeasure.lean       # Intrinsic round sphere metric-measure space SphereMMS
│   │   ├── CircleCD.lean                     # Unconditional CD(0, 1) on S^1(0, 1)
│   │   └── McCannSphereCD.lean               # Unconditional CD(N-1, N), CD((N-1)/r^2, N), CD((N-1)/r^2, infty)
│   ├── Midsphere3/
│   │   ├── PlanarThreeConnected.lean         # Balinski 3-connectivity & thm_Steinitz_geometric
│   │   └── PolarMidsphereAndBalancing.lean   # CanonicalMidsphere3 witness & full-support Voronoi net
│   ├── Curvature/
│   │   ├── NonnegPolytopalGraphs.lean        # Non-negative rough curvature (lem_nPolytopal_graph_nonnegBS)
│   │   └── SphericalSkeletonAndFacets.lean   # Unit-sphere skeleton rough CD & positive facet-centroid curvature
│   └── Main.lean                             # Theorem 1, Corollary 2, Theorem 3, Remarks 11–13
├── Checks/
│   ├── GeoTransportChecks.lean               # G5.1 & G5.4 anti-vacuity / separation checks
│   └── PolytopeChecks.lean                   # G5.2 & G5.3 Cube3, Square2, Hypercube4 witnesses
├── blueprint/                                # leanblueprint LaTeX, web dependency graph, print PDF
├── report/                                   # Executive audit report PDF & portrait dependency graph PDF
├── tools/                                    # Collect axioms, #audit_wiring, gemma4:12B loop & provenance checker
├── AUDIT.md                                  # Gate G1–G10 audit ledger and traceability table
├── INDEPENDENT_AUDIT.md                      # Zero-trust independent workflow & mathematical audit report
└── LICENSE.md                                # Non-commercial AGPLv3 license
```

## Build & Verification Commands

```bash
# Strict full library & check build (24 GB RAM-safe thread cap)
LEAN_NUM_THREADS=2 lake build --wfail

# Header, <=100-col width, forbidden-token scan & #print axioms audit
bash tools/collect_axioms.sh

# Replay concrete modules sequentially in the Lean kernel checker
# Note: in Lean v4.36.0, invoke leanchecker per concrete module (16/16 pass with exit 0)
# rather than on empty barrel roots RoughRicciPolytopes or Checks (which exit 139 / SIGSEGV).
for mod in \
  RoughRicciPolytopes.Main \
  Checks.GeoTransportChecks \
  Checks.PolytopeChecks; do
  LEAN_NUM_THREADS=2 lake env leanchecker "$mod"
done

# Blueprint web/PDF & executive report verification
leanblueprint web
leanblueprint pdf
```

## License

Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use; see [LICENSE.md](LICENSE.md) for details.
