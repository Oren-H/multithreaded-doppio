#!/bin/bash
# checker/file.sh [--quick]
#
# Checks the theorems that the data files of Leap/Bytes/Binary hold the bytes of the binary of record
# (Leap/Bytes/FILE.md): the bytes Lean holds have the SHA-256 of checker/bin/leap, and each of the two written
# sections is a loaded segment of that file, by the file's own headers.
#   1. The files Leap/Bytes/Binary/File.lean, FileSha.lean, FileSha/ and FileTheorems.lean are what
#      checker/maker/file_lean.py writes from checker/bin/leap, and the binary has the sha256 of
#      checker/bin/SHA256SUMS.
#   2. The SHA-256 that the theorem file_sha256 states is the one `sha256sum` gives the binary.
#   3. No Lean file of these declares an axiom or uses native evaluation or a hole.
#   4. `lake build Leap.Bytes.Binary.FileTheorems`: Lean's kernel runs SHA-256 over the whole file and reads the
#      headers.
#   5. The axioms of the theorems are among propext, Quot.sound and Classical.choice.
# With --quick only steps 1 to 3 (no Lean, a few seconds).
# Last line "file: PASS" (exit 0) or "file: FAILED" (exit 1); exit 2 on a usage or tool error.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
quick=0
for a in "$@"; do
  case "$a" in
    --quick) quick=1 ;;
    *) echo "file: unknown option $a (the only option is --quick)"; exit 2 ;;
  esac
done
cd "$top" || exit 2
for tool in python3 sha256sum; do
  command -v "$tool" > /dev/null || { echo "file: $tool is not on PATH"; exit 2; }
done
lean_files="Leap/Bytes/Sha256.lean Leap/Bytes/File.lean Leap/Bytes/Binary/File.lean Leap/Bytes/Binary/FileSha.lean
Leap/Bytes/Binary/FileSha Leap/Bytes/Binary/FileTheorems.lean"

# 1. the written files
python3 -I -B checker/maker/file_lean.py --check || { echo "file: FAILED"; exit 1; }

# 2. the sha256 of the theorem is the sha256 of the file
have=$(sha256sum checker/bin/leap | cut -d' ' -f1)
if grep -q "file.sha256 = 0x$have ∧" Leap/Bytes/Binary/FileTheorems.lean; then
  echo "file: file_sha256 states the sha256 of checker/bin/leap: $have"
else
  echo "file: checker/bin/leap has the sha256 $have, and file_sha256 states another"; echo "file: FAILED"; exit 1
fi

# 3. the words that must not be there
# shellcheck disable=SC2086
bad=$(grep -rlwE --include='*.lean' 'sorry|native_decide|ofReduceBool|implemented_by|extern' $lean_files)
# shellcheck disable=SC2086
decl=$(grep -rlE --include='*.lean' '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]' $lean_files)
if [ -n "$bad$decl" ]; then
  echo "file: a hole, native evaluation or an axiom in: $bad $decl"; echo "file: FAILED"; exit 1
fi
# shellcheck disable=SC2086
echo "file: no hole, no native evaluation, no axiom in $(find $lean_files -name '*.lean' | wc -l) Lean files"
if [ "$quick" = "1" ]; then echo "file: PASS (steps 1 to 3 only)"; exit 0; fi

# 4. the build
command -v lake > /dev/null || { echo "file: lake is not on PATH"; exit 2; }
t0=$(date +%s)
lake build Leap.Bytes.Binary.FileTheorems > "${TMPDIR:-/tmp}/leap-file.$$.log" 2>&1
rc=$?
echo "file: lake build Leap.Bytes.Binary.FileTheorems: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { tail -n 20 "${TMPDIR:-/tmp}/leap-file.$$.log"; echo "file: FAILED"; exit 1; }
rm -f "${TMPDIR:-/tmp}/leap-file.$$.log"

# 5. the axioms
names="Leap.Bytes.Binary.file_sha256 Leap.Bytes.Binary.file_elf Leap.Bytes.Binary.file_segments
Leap.Bytes.Binary.text_is_segment Leap.Bytes.Binary.rodata_is_segment Leap.Bytes.Sha256.sha256_empty
Leap.Bytes.Sha256.sha256_abc Leap.Bytes.Sha256.sha256_two_blocks Leap.Bytes.Sha256.sha256_a1024
Leap.Bytes.Sha256.sha256_a3000"
ax=$( { echo "import Leap.Bytes.Binary.FileTheorems"; for n in $names; do echo "#print axioms $n"; done; } \
      | lake env lean --stdin 2>&1 | tr '\n' ' ' | sed "s/'Leap/\n'Leap/g" | grep . )
n_ok=0; n_all=0
while IFS= read -r line; do
  n_all=$((n_all + 1))
  rest=$(printf '%s' "$line" | sed -e 's/.*depends on axioms: \[//' -e 's/\].*//' -e 's/,/ /g')
  case "$line" in
    *"does not depend on any axioms"*) n_ok=$((n_ok + 1)); echo "file: axioms: $line" ;;
    *"depends on axioms: ["*)
      other=$(for x in $rest; do case "$x" in propext|Quot.sound|Classical.choice) ;; *) echo "$x" ;; esac; done)
      if [ -z "$other" ]; then n_ok=$((n_ok + 1)); echo "file: axioms: $line"; else echo "file: axioms: NOT ALLOWED: $line"; fi ;;
    *) echo "file: axioms: not understood: $line" ;;
  esac
done <<< "$ax"
# shellcheck disable=SC2086
want=$(echo $names | wc -w)
[ "$n_ok" = "$want" ] && [ "$n_all" = "$want" ] || { echo "file: axioms: $n_ok of $want theorems pass"; echo "file: FAILED"; exit 1; }
echo "file: PASS"
