# Prerequisites & Environment Audit (`MISSING` — Updated Run Folder & Sibling Workflow Check)

**Target Execution Path**: Formal Math / Lean 4 (LEMMA) (`teamwork_lean`)  
**Updated Workspace**: `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`  
**Verdict**: `MISSING`  
**What Was Installed**: Nothing (shell execution in this session is blocked because the session working directory `/Users/pablosuarez/Desktop/PositiveRoughRicci Polytopes` no longer exists after renaming to `PositiveRoughRicci-Polytopes`, and the LEMMA `REQ` pin `f81ebec994884aba7dd78f903e403e3716b33787c` is an invalid 41-character commit hash).  
**Status**: The request was not started and can be resent (or dispatched directly as a `S4TuringPoisson`/`BCG-formal`-style multi-module Lean 4 project from `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`).

---

## 1. Findings from `S4TuringPoisson` and `BCG-formal`

Inspection of `/Users/pablosuarez/Desktop/S4TuringPoisson` and `/Users/pablosuarez/Desktop/BCG-formal` confirms:

1. **Neither project uses `leap-tools` / LEMMA** (`leap`, `state_manager_bin`, `lean_verifier_tool_bin`, `lean_search_tool_bin`).
   - `S4TuringPoisson` uses `uvx lean-lsp-mcp` (`.mcp.json`), `LEAN_NUM_THREADS=2 lake build --wfail`, `lake env leanchecker`, `tools/collect_axioms.sh` + `tools/audit_axioms.lean`, `tools/gemma_loop.py` (`ollama` + `gemma4:12B`), `tools/bootstrap_worktree.sh` (APFS `cp -Rc` for `.lake/packages` and `.lake/build`), `build_dep_graph.py`, `verify_blueprint.py`, and `report_tool.py`.
   - `BCG-formal` uses `lake exe cache get`, `lake build`, and `blueprint/export_dep_graph.sh`.
2. **Blueprint / Graphviz `PATH` pattern (`BCG-formal/blueprint/export_dep_graph.sh`)**:
   - Rather than modifying the global shell `PATH`, `BCG-formal` prepends the `leanblueprint` conda environment explicitly when building blueprints:
     ```bash
     export PATH="$HOME/anaconda3/envs/leanblueprint/bin:/Library/TeX/texbin:/opt/homebrew/bin:/usr/local/bin:$PATH"
     ```
     This resolves `leanblueprint`, `plasTeX` (`3.1`), and `dot` without extra installation.

---

## 2. Why the LEMMA (`leap-tools`) Route Still Reports `MISSING`

1. **Broken Pinned `REQ` Commit in LEMMA Specification**:
   - The previous install attempt ran:
     ```bash
     uv tool uninstall leap-cli; pipx uninstall leap-cli; python3 -m pip uninstall -y leap-cli; true
     uv tool install --force "git+https://github.com/billkunghappy/LEAP-CLI@f81ebec994884aba7dd78f903e403e3716b33787c#subdirectory=packaging/leap-tools"
     ```
   - Failed with exit code `2` because `f81ebec994884aba7dd78f903e403e3716b33787c` is 41 hex characters and does not resolve in `LEAP-CLI` (`git rev-parse` exit `128`: `unknown revision or path not in the working tree`).
   - Because `leap` is absent, `state_manager_bin`, `lean_verifier_tool_bin`, `lean_search_tool_bin`, `leap doctor`, and `leap lean --yes --no-global` remain unconfigured.
2. **Session Working Directory Mismatch**:
   - Renaming `/Users/pablosuarez/Desktop/PositiveRoughRicci Polytopes` to `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes` removed the space from the folder name (fixing the character check), but this audit session's active workspace path still points to the old name, so `run_command` fails with `no such directory` before spawning a shell. A fresh dispatch from `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes` is needed to run shell commands.
3. **Missing LEMMA Single-Theorem Inputs**:
   - Even with `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`, the LEMMA validator still requires:
     - A clean/empty LEMMA run `folder` (without non-LEMMA files like `MISSION_DIRECTIVE.md` / `RoughRicciPolytopal-Nov26.tex`),
     - A readable `.lean` `problem` file (`missing: problem: no text in its file`),
     - A single plain `root` theorem name (`[A-Za-z_][A-Za-z0-9_]*`).

---

## 3. Readiness for `S4TuringPoisson` / `BCG-formal` Multi-Module Lean 4 Workflow

If running as a multi-module `S4TuringPoisson`-style Lean 4 formalization (`v4.36.0` + `TauCeti`) rather than single-theorem LEMMA:
- **All host toolchain, verifier, blueprint, LaTeX, local-LLM (`ollama` + `gemma4:12B`), sibling reference repos, helper scripts, and GitHub upstream pins (`TauCeti` @ `v4.36.0`, `mathlib4` @ `fc4f59e5`) are ALREADY PRESENT and verified.**
- Only Wave 0 (`M0`) repository initialization inside `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes` (`git init`, `lean-toolchain`, `lakefile.toml`, `lake exe cache get`, `RoughRicciPolytopes/Interfaces.lean`, `LICENSE.md`, `.agents/rules/lean-integrity.md`, and copying `tools/` from `S4TuringPoisson/tools/`) remains, performed in a session rooted at `/Users/pablosuarez/Desktop/PositiveRoughRicci-Polytopes`.
