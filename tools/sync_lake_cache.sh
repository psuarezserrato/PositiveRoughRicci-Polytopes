#!/usr/bin/env bash
# tools/sync_lake_cache.sh — Fast APFS CoW `.lake` sync for `workspace: "share"` swarm worktrees
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MAIN_REPO="$(cd "${SCRIPT_DIR}/.." && pwd)"
TARGET_DIR="${1:-$(pwd)}"

if [[ "$(cd "$TARGET_DIR" && pwd)" == "$MAIN_REPO" ]]; then
  echo "[sync_lake_cache] Already in MAIN_REPO ($MAIN_REPO); nothing to copy."
  exit 0
fi

mkdir -p "$TARGET_DIR/.lake"
if [[ ! -d "$TARGET_DIR/.lake/packages/TauCeti" ]]; then
  echo "[sync_lake_cache] Cloning .lake/packages via APFS CoW into $TARGET_DIR/.lake/packages ..."
  rm -rf "$TARGET_DIR/.lake/packages"
  cp -Rc "$MAIN_REPO/.lake/packages" "$TARGET_DIR/.lake/packages"
fi
if [[ -d "$MAIN_REPO/.lake/build" ]] && [[ ! -d "$TARGET_DIR/.lake/build" ]]; then
  echo "[sync_lake_cache] Cloning .lake/build via APFS CoW into $TARGET_DIR/.lake/build ..."
  cp -Rc "$MAIN_REPO/.lake/build" "$TARGET_DIR/.lake/build"
fi
echo "[sync_lake_cache] Ready in $TARGET_DIR"
