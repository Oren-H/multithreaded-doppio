#!/bin/bash
# checker/par/layer.sh [--theorem | --write]: Lean's kernel checks that checker/par/bin/doppio-par holds the texts of the proofs.
#
# As checker/bytes-layer.sh for the release. Run checker/par/build.sh first.
#
#   1. layer.py data      the bytes, the sections, the symbols, the statement, into par/DoppioParBinary (not tracked by git)
#   2. lake build         these files, and the texts as Lean reads them
#   3. layer.py parts     one theorem for each part of the texts
#   4. lake build         Lean's kernel checks every theorem (Doppio.Par.binaryLayer), and computes the SHA-256
#
# --write stops after 3. --theorem also builds doppio_par_sound (par/DoppioParTheorem), and with it the release's whole proof if that
# is not built: many hours, and 15 GB of memory with 24 GB of swap (PLAN-parallel.md, step 6c). Nothing that is written here is trusted.
set -euo pipefail
cd "$(dirname "$0")/../.."
command -v lake > /dev/null || PATH=$HOME/.elan/bin:$PATH
mode=${1:-}
case "$mode" in ''|--theorem|--write) ;; *) echo "usage: layer.sh [--theorem | --write]" >&2; exit 2;; esac
bin=checker/par/bin/doppio-par
out=par/DoppioParBinary
test -s "$bin" || { echo "run checker/par/build.sh first" >&2; exit 2; }
new=$(mktemp -d); trap 'rm -rf "$new"' EXIT
python3 -I -B checker/par/layer.py data "$bin" "$out" > "$new/log" || { cat "$new/log" >&2; exit 1; }
python3 -I -B checker/par/layer.py parts "$new/parts.lean"
cd par
lake build Doppio.Bytes.Fast DoppioParBinary.Data DoppioParBinary.Symbols DoppioParBinary.Texts DoppioParBinary.Routines
mkdir "$new/Parts"
DOPPIO_PARTS_OUT="$new/Parts" lake env lean "$new/parts.lean"
python3 -I -B ../checker/par/layer.py plain "$new/Parts"
# a file that has not changed keeps its place in Lake's cache
mkdir -p DoppioParBinary/Parts
for f in "$new"/Parts/*.lean; do cmp -s "$f" "DoppioParBinary/Parts/${f##*/}" || cp "$f" DoppioParBinary/Parts/; done
[ "$mode" != --write ] || exit 0
lake build DoppioParBinary.Layer DoppioParBinary.Sha DoppioParBinary.Headers
# two files of the release's proof read con-leche's pins from .lake/packages at the top of the repository
[ -e ../.lake/packages ] || { mkdir -p ../.lake; ln -sfn ../par/.lake/packages ../.lake/packages; }
[ "$mode" != --theorem ] || lake build DoppioParTheorem
echo "layer.sh: PASS"
