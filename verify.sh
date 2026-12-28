#!/usr/bin/env bash
# Run from any directory. With --local, reuse this workspace's Lean and mathlib.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
if [[ "${1:-}" == "--local" ]]; then
  work="$(cd "$root/../work" && pwd)"
  distribution="$work/lean-4.24.0-darwin_aarch64"
  [[ -x "$distribution/bin/lake" && -d "$work/mathlib/.lake/packages" ]] || {
    echo 'Local toolchain unavailable. Run bash verify.sh with Lean installed.' >&2
    exit 1
  }
  export PATH="$distribution/bin:$PATH"
  export MATHLIB_CACHE_DIR="$work/cache"
  build="$(mktemp -d "$work/recheck.XXXXXXXX")"
  mkdir -p "$build/.lake/packages"
  cp -R PrimeFactors PrimeFactors.lean Audit.lean Replay.lean lakefile.toml lake-manifest.json lean-toolchain "$build/"
  ln -s "$work/mathlib" "$build/.lake/packages/mathlib"
  for p in "$work"/mathlib/.lake/packages/*; do
    ln -s "$p" "$build/.lake/packages/"
  done
  cd "$build"
else
  if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    modules=$(awk '/^import Mathlib\./ { print $2 }' PrimeFactors/*.lean | sort -u)
    # Each line is a single mathlib module name from an import.
    lake exe cache get $modules
  fi
fi
lean --version
lake --version
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
