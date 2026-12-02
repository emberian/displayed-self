#!/usr/bin/env bash
set -euo pipefail

REPRO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== Running pi_sigma_self OCaml Reproducers ==="

perl -e 'alarm 2; exec @ARGV' ocaml -I "$REPRO_DIR" "$REPRO_DIR/repro_deadlock.ml"
perl -e 'alarm 2; exec @ARGV' ocaml -I "$REPRO_DIR" "$REPRO_DIR/repro_inconsistency.ml"
perl -e 'alarm 2; exec @ARGV' ocaml -I "$REPRO_DIR" "$REPRO_DIR/repro_divergence.ml"
perl -e 'alarm 2; exec @ARGV' ocaml -I "$REPRO_DIR" "$REPRO_DIR/repro_oct12_pair.ml"

echo "=== All 4 OCaml reproducers verified ==="
