#!/bin/bash
# checker/bytes-layer.sh [--check]
#
# Makes the Lean files that tie the theorem to the bytes of the checker's binary (Doppio/Bytes/Binary/) from the binary
# that checker/bin/LAYER.json names, and builds them. For another binary: put it at its place, write its sha256 (and
# the names of its two texts, if they changed) into LAYER.json, and run this script.
#
#   1. checker/maker/bytes_layer.py     the bytes, the sections, the symbols, the statement of the layer
#   2. lake build                       these files, and the two texts as Lean reads them
#   3. checker/maker/bytes_parts.lean   one theorem for each part of the texts
#   4. lake build                       Lean's kernel checks every theorem; the SHA-256 among them
#
# With --check nothing is written into the repository: the files are made again into a new folder and compared with the
# files as they are.
#
# LAKE names the command that runs Lake (default: lake). Exit 0 and a last line "bytes-layer: PASS"; 1 when a file
# differs or a theorem fails; 2 on a usage error.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
read -r -a lake <<< "${LAKE:-lake}"
check=
case "${1:-}" in '') ;; --check) check=--check ;; *) echo "bytes-layer: usage: bytes-layer.sh [--check]"; exit 2 ;; esac
fail() { echo "bytes-layer: FAILED: $*"; exit 1; }
base=(Doppio.Bytes.Fast Doppio.Bytes.Binary.Data Doppio.Bytes.Binary.Symbols Doppio.Bytes.Binary.Texts Doppio.Bytes.Binary.Routines)
python3 -I -B checker/maker/bytes_layer.py $check || fail "checker/maker/bytes_layer.py"
"${lake[@]}" build "${base[@]}" || fail "the build of the data"
if [ -n "$check" ]; then
  new=$(mktemp -d "${TMPDIR:-/tmp}/doppio-parts.XXXXXX") || exit 2
  "${lake[@]}" env env DOPPIO_PARTS_OUT="$new" lean checker/maker/bytes_parts.lean || fail "checker/maker/bytes_parts.lean"
  diff -r -q "$new" Doppio/Bytes/Binary/Parts || fail "the files of Doppio/Bytes/Binary/Parts differ from those in $new"
else
  "${lake[@]}" env lean checker/maker/bytes_parts.lean || fail "checker/maker/bytes_parts.lean"
fi
"${lake[@]}" build Doppio.Bytes.Binary.Layer Doppio.Bytes.Binary.Sha Doppio.Bytes.Binary.Headers || fail "the build of the theorems"
echo "bytes-layer: PASS"
