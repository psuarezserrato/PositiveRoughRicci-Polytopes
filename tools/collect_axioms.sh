#!/usr/bin/env bash
# tools/collect_axioms.sh — Gate G1/G2 Axiom, Header, Width & Forbidden-Token Audit + Gate G4 Wiring
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

WIRING_ROOT=""
WIRING_REQ=""
SKIP_LEAN=0
CUSTOM_FILES=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root)
      REPO_ROOT="$(cd "$2" && pwd)"
      shift 2
      ;;
    --wiring)
      WIRING_ROOT="$2"
      WIRING_REQ="${3:-}"
      shift 3
      ;;
    --scan-only|--no-lean)
      SKIP_LEAN=1
      shift
      ;;
    *)
      CUSTOM_FILES+=("$1")
      shift
      ;;
  esac
done

export PATH="${HOME}/.elan/bin:${PATH}"
export LEAN_NUM_THREADS=2

python3 - "${REPO_ROOT}" "${CUSTOM_FILES[@]+"${CUSTOM_FILES[@]}"}" <<'PY'
import re
import sys
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
custom_files = sys.argv[2:]

tools_dir = repo_root / "tools"
sys.path.insert(0, str(tools_dir))
from workflow_control import strip_lean_comments

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|opaque|maxHeartbeats)\b"
)

EXPECTED_HEADER = """/-
Copyright (c) 2026 Pablo Suárez-Serrato. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPLv3) for non-commercial use;
see LICENSE.md for details.
This project is licensed under non-commercial use. If you wish to use this software in a
commercial product, service, or enterprise environment, please contact the developer to purchase
a commercial license or negotiate royalty terms.
Authored by Pablo Suárez-Serrato (November 2026).
-/
module"""

target_files = []
if custom_files:
    for cf in custom_files:
        p = Path(cf)
        if not p.is_absolute():
            p = repo_root / p
        if p.is_file():
            target_files.append(p)
        elif p.is_dir():
            target_files.extend(sorted(p.rglob("*.lean")))
else:
    for stem in ("RoughRicciPolytopes", "Checks"):
        rf = repo_root / f"{stem}.lean"
        if rf.is_file():
            target_files.append(rf)
        rd = repo_root / stem
        if rd.is_dir():
            target_files.extend(sorted(rd.rglob("*.lean")))

violations = []
for fpath in target_files:
    raw = fpath.read_text(encoding="utf-8", errors="replace")
    try:
        rel = fpath.relative_to(repo_root)
    except ValueError:
        rel = fpath
    if not raw.startswith(EXPECTED_HEADER):
        violations.append((str(rel), 1, "header", "Missing exact 9-line AGPLv3 header + `module`"))
    for line_no, raw_line in enumerate(raw.splitlines(), 1):
        if len(raw_line) > 100:
            violations.append((str(rel), line_no, "line_width", f"Line length {len(raw_line)} > 100"))
    stripped = strip_lean_comments(raw)
    for line_no, line in enumerate(stripped.splitlines(), 1):
        for m in FORBIDDEN_RE.finditer(line):
            violations.append((str(rel), line_no, m.group(1), line.strip()))

if violations:
    print(f"[FAIL] Hygiene & forbidden-token scan found {len(violations)} violation(s):", file=sys.stderr)
    for rel, lno, tok, snippet in violations:
        print(f"  {rel}:{lno}: [{tok}] -> {snippet}", file=sys.stderr)
    sys.exit(1)

print(f"[OK] Header, <=100-col width, and forbidden-token scan clean across {len(target_files)} file(s).")
PY

if [[ "${SKIP_LEAN}" -eq 1 ]]; then
  exit 0
fi

cd "${REPO_ROOT}"
lake build RoughRicciPolytopes Checks >/dev/null
if [[ -n "${WIRING_ROOT}" ]]; then
  AUDIT_WIRING_ROOT="${WIRING_ROOT}" AUDIT_WIRING_REQUIRED="${WIRING_REQ}" \
    lake env lean "${REPO_ROOT}/tools/audit_axioms.lean"
else
  lake env lean "${REPO_ROOT}/tools/audit_axioms.lean"
fi
