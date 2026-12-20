#!/bin/bash
# checker/bytes.sh [--quick]
#
# Checks the theorems of Leap/Bytes (Leap/Bytes/README.md): the sections of the two binaries, read back, are the
# programs the other theorems are about. For the binary of record, checker/bin/leap: its two written sections are
# the text of version 5. For checker/bin/leap-asm: the same two sections, and its sections .text and .rodata are
# the start code, its tables and the six system-call routines.
#   1. The data files under Leap/Bytes/Binary/ and Leap/Bytes/LeapAsm/ are what checker/maker/bytes_lean.py writes
#      from the two binaries, and each binary has the sha256 that is pinned for it (checker/bin/SHA256SUMS,
#      checker/maker/BYTES-SHA256SUMS).
#   2. No Lean file of Leap/Bytes declares an axiom or uses native evaluation or a hole.
#   3. `lake build Leap.Bytes`: Lean's kernel checks the theorems.
#   4. The axioms of the theorems are among propext, Quot.sound and Classical.choice.
#   5. The theorem files (Leap/Bytes/Version5/ and Version5.lean; Leap/Bytes/LeapAsm/Parts/ and Parts.lean) are
#      what checker/maker/bytes_theorems.lean writes (into a temporary folder, from the built project).
# With --quick only steps 1 and 2 (no Lean, a few seconds).
# Last line "bytes: PASS" (exit 0) or "bytes: FAILED" (exit 1); exit 2 on a usage or tool error.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
quick=0
for a in "$@"; do
  case "$a" in
    --quick) quick=1 ;;
    *) echo "bytes: unknown option $a (the only option is --quick)"; exit 2 ;;
  esac
done
cd "$top" || exit 2
command -v python3 > /dev/null || { echo "bytes: python3 is not on PATH"; exit 2; }

# 1. the data files
python3 -I -B checker/maker/bytes_lean.py --check || { echo "bytes: FAILED"; exit 1; }

# 2. the words that must not be there
bad=$(grep -rlwE --include='*.lean' 'sorry|native_decide|ofReduceBool|implemented_by|extern' Leap/Bytes Leap/Bytes.lean)
decl=$(grep -rlE --include='*.lean' '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]' Leap/Bytes Leap/Bytes.lean)
if [ -n "$bad$decl" ]; then
  echo "bytes: a hole, native evaluation or an axiom in: $bad $decl"; echo "bytes: FAILED"; exit 1
fi
echo "bytes: no hole, no native evaluation, no axiom in $(find Leap/Bytes Leap/Bytes.lean -name '*.lean' | wc -l) Lean files"
if [ "$quick" = "1" ]; then echo "bytes: PASS (steps 1 and 2 only)"; exit 0; fi

# 3. the build
command -v lake > /dev/null || { echo "bytes: lake is not on PATH"; exit 2; }
t0=$(date +%s)
lake build Leap.Bytes > "${TMPDIR:-/tmp}/leap-bytes.$$.log" 2>&1
rc=$?
echo "bytes: lake build Leap.Bytes: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { tail -n 20 "${TMPDIR:-/tmp}/leap-bytes.$$.log"; echo "bytes: FAILED"; exit 1; }
rm -f "${TMPDIR:-/tmp}/leap-bytes.$$.log"

# 4. the axioms
names="Leap.Bytes.text_is_code Leap.Bytes.rodata_is_image Leap.Bytes.binary_is_text Leap.Bytes.symbols_keys
Leap.Bytes.same_binary Leap.Bytes.resolve_meaning Leap.Bytes.decode_pos"
for n in text_is_code rodata_is_image start_is_code start_rodata_is_image os_routines os_exit_end symbols_keys \
         same_binary; do
  names="$names Leap.Bytes.LeapAsm.$n"
done
# the six routines of os.s: the symbol's offset and one equation for each instruction
for r in openat fstat mmap madvise write exit; do
  last=ret; [ "$r" = "exit" ] && last=jmp
  for e in at mov syscall $last; do names="$names Leap.Bytes.LeapAsm.os_${r}_$e"; done
done
ax=$( { echo "import Leap.Bytes"; for n in $names; do echo "#print axioms $n"; done; } \
      | lake env lean --stdin 2>&1 | tr '\n' ' ' | sed "s/'Leap/\n'Leap/g" | grep . )
n_ok=0; n_all=0
while IFS= read -r line; do
  n_all=$((n_all + 1))
  rest=$(printf '%s' "$line" | sed -e 's/.*depends on axioms: \[//' -e 's/\].*//' -e 's/,/ /g')
  case "$line" in
    *"does not depend on any axioms"*) n_ok=$((n_ok + 1)); echo "bytes: axioms: $line" ;;
    *"depends on axioms: ["*)
      other=$(for x in $rest; do case "$x" in propext|Quot.sound|Classical.choice) ;; *) echo "$x" ;; esac; done)
      if [ -z "$other" ]; then n_ok=$((n_ok + 1)); echo "bytes: axioms: $line"; else echo "bytes: axioms: NOT ALLOWED: $line"; fi ;;
    *) echo "bytes: axioms: not understood: $line" ;;
  esac
done <<< "$ax"
want=$(echo $names | wc -w)
[ "$n_ok" = "$want" ] && [ "$n_all" = "$want" ] || { echo "bytes: axioms: $n_ok of $want theorems pass"; echo "bytes: FAILED"; exit 1; }

# 5. the theorem files
work=$(mktemp -d "${TMPDIR:-/tmp}/leap-bytes.XXXXXX") || exit 2
LEAP_BYTES_OUT=$work lake env lean checker/maker/bytes_theorems.lean || { echo "bytes: the theorem writer failed"; echo "bytes: FAILED"; exit 1; }
for d in Leap/Bytes/Version5 Leap/Bytes/LeapAsm/Parts; do
  if diff -r -q "$work/$d" "$d" > /dev/null && cmp -s "$work/$d.lean" "$d.lean"; then
    echo "bytes: the $(ls "$d" | wc -l) files of $d/ and $d.lean: SAME"
  else
    echo "bytes: the theorem files of $d DIFFER from what the writer writes (its folder: $work)"; echo "bytes: FAILED"; exit 1
  fi
done
rm -rf "$work"
echo "bytes: PASS"
