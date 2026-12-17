#!/usr/bin/env bash
# Portable, non-mutating offline verification runner for the Cartesian-square disproof.
# Pins the Lean toolchain from ./lean-toolchain (leanprover/lean4:v4.34.1) so elan shims
# never silently switch versions or download toolchains in the temporary build directory.
#
# Usage:
#   bash verify_all.sh [OUT_DIR]
# Optional environment overrides:
#   LEAN_BIN=/path/to/lean
#   LEANCHECKER_BIN=/path/to/leanchecker
#   LEAN_SYSROOT=/path/to/toolchain
#   PYTHON_BIN=python3
#   ALLOW_ANY_LEAN_VERSION=1

set -euo pipefail

SRC_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_DIR="${1:-}"
PYTHON_BIN="${PYTHON_BIN:-python3}"

PINNED_TC="$(tr -d '[:space:]' < "$SRC_DIR/lean-toolchain")"
PINNED_VER="${PINNED_TC##*:v}"
TC_DIR_NAME="${PINNED_TC//\//--}"
TC_DIR_NAME="${TC_DIR_NAME//:/---}"

resolve_lean() {
  if [[ -n "${LEAN_BIN:-}" ]]; then
    echo "$LEAN_BIN"
    return 0
  fi
  local pinned_bin="${ELAN_HOME:-$HOME/.elan}/toolchains/$TC_DIR_NAME/bin/lean"
  if [[ -x "$pinned_bin" ]]; then
    echo "$pinned_bin"
    return 0
  fi
  if command -v lean >/dev/null 2>&1; then
    command -v lean
    return 0
  fi
  echo "ERROR: Lean $PINNED_VER binary not found. Install $PINNED_TC or set LEAN_BIN." >&2
  return 1
}

LEAN_EXE="$(resolve_lean)"
LEAN_DIR="$(cd "$(dirname "$LEAN_EXE")" && pwd)"
LEANCHECKER_EXE="${LEANCHECKER_BIN:-$LEAN_DIR/leanchecker}"
if [[ ! -x "$LEANCHECKER_EXE" ]]; then
  if command -v leanchecker >/dev/null 2>&1; then
    LEANCHECKER_EXE="$(command -v leanchecker)"
  else
    echo "ERROR: leanchecker binary not found alongside $LEAN_EXE. Set LEANCHECKER_BIN." >&2
    exit 1
  fi
fi

# Only set LEAN_SYSROOT when pointing at an actual toolchain bin/ (not an elan shim).
if [[ -z "${LEAN_SYSROOT:-}" && -d "$LEAN_DIR/../lib/lean" ]]; then
  LEAN_SYSROOT="$(cd "$LEAN_DIR/.." && pwd)"
  export LEAN_SYSROOT
fi
export LEAN_NUM_THREADS=1

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/gpc_verify.XXXXXX")"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

cp "$SRC_DIR/lean-toolchain" "$WORK_DIR/"
cp "$SRC_DIR/IncidenceSquare.lean" "$WORK_DIR/"
cp "$SRC_DIR/CheckAxioms.lean" "$WORK_DIR/"
cp "$SRC_DIR/SemanticBridge.lean" "$WORK_DIR/"

echo "=== Toolchain ==="
VERSION_STR="$(cd "$WORK_DIR" && "$LEAN_EXE" --version)"
echo "$VERSION_STR" | tee "$WORK_DIR/version.log"
if [[ "${ALLOW_ANY_LEAN_VERSION:-0}" != "1" && "$VERSION_STR" != *"$PINNED_VER"* ]]; then
  echo "ERROR: Expected Lean $PINNED_VER (from lean-toolchain: $PINNED_TC), got: $VERSION_STR" >&2
  echo "       Set LEAN_BIN to the pinned toolchain or ALLOW_ANY_LEAN_VERSION=1 to override." >&2
  exit 1
fi

echo "=== 1. Fresh single-threaded elaboration (lean -j1 -M1536) ==="
(cd "$WORK_DIR" && "$LEAN_EXE" -j1 -M1536 -o IncidenceSquare.olean IncidenceSquare.lean > core.log 2> core.stderr.log)
if [[ -s "$WORK_DIR/core.stderr.log" ]]; then
  cat "$WORK_DIR/core.stderr.log" >&2
  echo "ERROR: Non-empty stderr during IncidenceSquare.lean elaboration." >&2
  exit 1
fi
echo "[OK] IncidenceSquare.lean elaborated cleanly with zero warnings/errors."

echo "=== 2. Fresh kernel replay (leanchecker --fresh -v) ==="
(cd "$WORK_DIR" && LEAN_PATH="$WORK_DIR" "$LEANCHECKER_EXE" --fresh -v IncidenceSquare > replay.log 2> replay.stderr.log)
if [[ -s "$WORK_DIR/replay.stderr.log" ]]; then
  cat "$WORK_DIR/replay.stderr.log" >&2
  echo "ERROR: Non-empty stderr during leanchecker replay." >&2
  exit 1
fi
echo "[OK] leanchecker --fresh -v IncidenceSquare succeeded."

echo "=== 3. Statement & 62-declaration axiom check (CheckAxioms.lean) ==="
(cd "$WORK_DIR" && LEAN_PATH="$WORK_DIR" "$LEAN_EXE" -j1 -M1536 CheckAxioms.lean > check.log 2> check.stderr.log)
if [[ -s "$WORK_DIR/check.stderr.log" ]]; then
  cat "$WORK_DIR/check.stderr.log" >&2
  echo "ERROR: Non-empty stderr during CheckAxioms.lean." >&2
  exit 1
fi
echo "[OK] CheckAxioms.lean succeeded."

echo "=== 4. Auxiliary semantic bridge (SemanticBridge.lean) ==="
(cd "$WORK_DIR" && LEAN_PATH="$WORK_DIR" "$LEAN_EXE" -j1 -M1536 SemanticBridge.lean > bridge.log 2> bridge.stderr.log)
if [[ -s "$WORK_DIR/bridge.stderr.log" ]]; then
  cat "$WORK_DIR/bridge.stderr.log" >&2
  echo "ERROR: Non-empty stderr during SemanticBridge.lean." >&2
  exit 1
fi
echo "[OK] SemanticBridge.lean succeeded."

echo "=== 5. Strict allowlist axiom check, keyword scan & numerical certificates (python3 -O) ==="
"$PYTHON_BIN" -O "$SRC_DIR/verify_certificates.py" \
  --src-dir "$SRC_DIR" \
  --core-log "$WORK_DIR/core.log" \
  --check-log "$WORK_DIR/check.log" \
  --bridge-log "$WORK_DIR/bridge.log" \
  --test-negative-controls | tee "$WORK_DIR/certificates.log"

if [[ -n "$OUT_DIR" ]]; then
  mkdir -p "$OUT_DIR"
  cp "$WORK_DIR"/*.log "$OUT_DIR/"
  echo "Saved logs to $OUT_DIR"
fi

echo "=== ALL VERIFICATION CHECKS PASSED ==="
