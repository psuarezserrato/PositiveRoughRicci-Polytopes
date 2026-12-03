---
trigger: always_on
description: "Mandatory Lean 4 kernel, axiom, anti-vacuity, and 24GB Unified RAM swap-prevention invariants for PositiveRoughRicci-Polytopes."
---

# PositiveRoughRicci-Polytopes Non-Negotiable Formalization & Hardware Rules

- **Zero Sorry / Zero Custom Axioms**: No merged file may contain `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `opaque`, or `maxHeartbeats`. Every headline theorem in `RoughRicciPolytopes/Main.lean` must pass `#print axioms` showing strictly a subset of `{propext, Classical.choice, Quot.sound}` and replay cleanly under `lake env leanchecker`.
- **Zero Uninstantiated External Geometric Typeclasses**: Pillar S ($CD((N-1)/r^2, N)$ and $CD((N-1)/r^2, \infty)$ on $S^N(c, r)$) and the geometric direction of Steinitz's Theorem ($3$-polytope $\implies$ planar + $3$-connected) MUST be proved unconditionally in Lean 4 without `[class]` or `variable [...]` escape hatches on headline theorems; canonical midsphere realizations are passed explicitly via `CanonicalMidsphere3 P` on Theorem 1 and Corollary 2 (leaving the hard direction of Steinitz / Koebe–Andreev–Thurston circle packing as future work).
- **File Header & Module System**: Every `.lean` file MUST begin with the exact 9-line AGPLv3 non-commercial header followed by `module`, `public import ...`, and `public section`, and keep line width `<= 100` columns.
- **24GB Unified RAM & `gemma4:12B` Guardrails (Anti-Swap)**:
  - Before every `lake` or Lean invocation, run:
    `python3 tools/workflow_control.py check-pause && sysctl vm.swapusage && (ollama ps || true)`
    Halt immediately and notify `@coordinator` if `vm.swapusage used >= 10240M`.
  - Always run `LEAN_NUM_THREADS=2 lake build --wfail` (Lake 5.0.0 has no `-j` flag).
  - Keep at most **1 active frontier Lean worker** + **1 `gemma4:12B` daemon check slot** running concurrently; all other swarm members MUST remain parked (`waiting`).
  - Tag discrete/algebraic helpers (`-- tier: T0`) and route through `tools/gemma_loop.py` (`locked_num_ctx=24576`, `max_prompt_chars=24000`, `keep_alive=0`, `OLLAMA_NUM_PARALLEL=1`, `temperature=1.0`, `top_p=0.95`, `top_k=64`, adaptive think from attempt `4`). Enforce provenance with `python3 tools/check_gemma_provenance.py`.
  - **5-Retry Escalation Rule**: Escalate any subgoal failing `>5` `gemma4:12B` cycles immediately to **Gemini 4 Carbon**.
- **Junk-Value & Anti-Facade Vigilance**:
  - Guard all divisions (`ρ₀`, `r_mid`, `K`, `m(A_i)`) with proved strict positivity (`0 < ρ₀`, `0 < r_mid`, `2 ≤ N` for `K`, `IsOpenPosMeasure` for `m(A_i)`).
  - Prove `Measure.support m_h = V'` unconditionally for every Voronoi discretization.
  - Never prove `lem_nPolytopal_graph_nonnegBS` via trivial linear measure mixing (`#audit_wiring` enforces genuine dependence on `schlegelEmbedding` and `TauCeti.dynamicCurvatureDimension_of_nonpos_of_finrank_le`).
- **Exclusive File Ownership**: Edit only files inside your assigned module boundary (`MISSION_DIRECTIVE.md` §3.2). Propose any cross-module signature updates to `@coordinator` on the board.
- **Zero Journal-Tag (`dcg`/`DCG`) Naming, Docstring & Filename Rule**: No Lean lemma, theorem, definition, abbrev, section, variable name, docstring, comment, module filename, report/blueprint/audit filename, or `.agents/gemma_escalations/*.json` key/filename may contain `dcg` / `DCG` (case-insensitive). Enforce a mandatory zero-`dcg` grep/filename gate across all `.lean`, `report/`, `blueprint/`, `AUDIT_*.md`, and `.agents/gemma_escalations/` artifacts before every wave merge and final sign-off.
