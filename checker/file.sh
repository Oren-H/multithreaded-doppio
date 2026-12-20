#!/bin/bash
# checker/file.sh [--quick]
#
# Checks the theorems that the data files of Leap/Bytes/Binary and Leap/Bytes/LeapAsm hold the bytes of the two
# binaries (Leap/Bytes/FILE.md): the bytes Lean holds of checker/bin/leap, the binary of record, and of
# checker/bin/leap-asm have the SHA-256 of the file, and each section that Lean holds is a loaded segment of its
# file, by the file's own headers.
#   1. For each binary, the files File.lean, FileSha.lean, FileSha/ and FileTheorems.lean of its folder are what
#      checker/maker/file_lean.py writes from the binary, and the binary has the sha256 that is pinned for it
#      (checker/bin/SHA256SUMS, checker/maker/BYTES-SHA256SUMS).
#   2. The SHA-256 that the theorem file_sha256 of each binary states is the one `sha256sum` gives the binary.
#   3. No Lean file of these declares an axiom or uses native evaluation or a hole.
#   4. `lake build` of the two FileTheorems modules and of Leap.Bytes.FileSegment: Lean's kernel runs SHA-256 over
#      each whole file, reads the headers, and checks that a byte of a section that is a segment is the byte of
#      the file.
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
# The binaries: the file, the folder of its Lean files, the namespace of its theorems, and the theorems that say
# each of its sections is a segment (with file_entry where the binary has one).
binaries="checker/bin/leap|Leap/Bytes/Binary|Leap.Bytes.Binary|text_is_segment rodata_is_segment
checker/bin/leap-asm|Leap/Bytes/LeapAsm|Leap.Bytes.LeapAsm|file_entry startText_is_segment startRodata_is_segment text_is_segment rodata_is_segment"
lean_files="Leap/Bytes/Sha256.lean Leap/Bytes/File.lean Leap/Bytes/FileSegment.lean"
modules="Leap.Bytes.FileSegment"
while IFS='|' read -r _ dir ns _; do
  lean_files="$lean_files $dir/File.lean $dir/FileSha.lean $dir/FileSha $dir/FileTheorems.lean"
  modules="$modules $ns.FileTheorems"
done <<< "$binaries"

# 1. the written files
python3 -I -B checker/maker/file_lean.py --check || { echo "file: FAILED"; exit 1; }

# 2. the sha256 of each theorem is the sha256 of its file
while IFS='|' read -r bin dir _ _; do
  have=$(sha256sum "$bin" | cut -d' ' -f1)
  if grep -q "file.sha256 = 0x$have ∧" "$dir/FileTheorems.lean"; then
    echo "file: file_sha256 of $dir states the sha256 of $bin: $have"
  else
    echo "file: $bin has the sha256 $have, and file_sha256 of $dir states another"; echo "file: FAILED"; exit 1
  fi
done <<< "$binaries"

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
# shellcheck disable=SC2086
lake build $modules > "${TMPDIR:-/tmp}/leap-file.$$.log" 2>&1
rc=$?
echo "file: lake build $modules: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { tail -n 20 "${TMPDIR:-/tmp}/leap-file.$$.log"; echo "file: FAILED"; exit 1; }
rm -f "${TMPDIR:-/tmp}/leap-file.$$.log"

# 5. the axioms
names="Leap.Bytes.Sha256.sha256_empty Leap.Bytes.Sha256.sha256_abc Leap.Bytes.Sha256.sha256_two_blocks
Leap.Bytes.Sha256.sha256_a1024 Leap.Bytes.Sha256.sha256_a3000 Leap.Bytes.File.sliceRows_chunk"
for n in chunk_eq chunk_lt num_eq byte_eq bytewise; do names="$names Leap.Bytes.Section.IsSegment.$n"; done
while IFS='|' read -r _ _ ns theorems; do
  for n in file_sha256 file_elf file_segments $theorems; do names="$names $ns.$n"; done
done <<< "$binaries"
# shellcheck disable=SC2086
ax=$( { for m in $modules; do echo "import $m"; done; for n in $names; do echo "#print axioms $n"; done; } \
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
