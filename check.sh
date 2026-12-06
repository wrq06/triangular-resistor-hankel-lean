#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
modules=(SchurTransport FiniteGridBridge Jets MomentEquation CircuitMoments JacobiHankel JacobiMoments JacobiBridge MainTheorem PrintedCounterexample)
if grep -nE '(^|[^[:alpha:]])(sorry|admit|axiom)([^[:alpha:]]|$)' "$src"/*.lean; then
  echo 'Unexpected proof placeholder or axiom declaration.' >&2
  exit 1
fi
for module in "${modules[@]}"; do
  LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$src" \
    -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
grep -F "'CircuitArray.original_grid_Hankel_det' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/MainTheorem.log"
grep -F "'CircuitArray.printed_conjecture_at_two' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/MainTheorem.log"
