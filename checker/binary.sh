#!/bin/bash
# checker/binary.sh [--quick]
#
# Checks the theorems at the bytes of the two binaries (Leap/Binary/README.md) and the theorems they stand on:
#   1. No Lean file of Leap/Binary, Leap/Start, Leap/Sound.lean or Leap/Bytes/Place*.lean declares an axiom or
#      uses native evaluation or a hole.
#   2. `lake build Proved`: Lean's kernel checks every theorem that is proved in this repository as Lean source.
#   3. The axioms of the theorems are among propext, Quot.sound and Classical.choice.
# With --quick only step 1 (no Lean, a second).
# Last line "binary: PASS" (exit 0) or "binary: FAILED" (exit 1); exit 2 on a usage or tool error.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
quick=0
for a in "$@"; do
  case "$a" in
    --quick) quick=1 ;;
    *) echo "binary: unknown option $a (the only option is --quick)"; exit 2 ;;
  esac
done
cd "$top" || exit 2
lean_files="Leap/Binary Leap/Start Leap/Sound.lean $(ls Leap/Bytes/Place*.lean | tr '\n' ' ')"

# 1. the words that must not be there
# shellcheck disable=SC2086
bad=$(grep -rlwE --include='*.lean' 'sorry|native_decide|ofReduceBool|implemented_by|extern' $lean_files)
# shellcheck disable=SC2086
decl=$(grep -rlE --include='*.lean' '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]' $lean_files)
if [ -n "$bad$decl" ]; then
  echo "binary: a hole, native evaluation or an axiom in: $bad $decl"; echo "binary: FAILED"; exit 1
fi
# shellcheck disable=SC2086
echo "binary: no hole, no native evaluation, no axiom in $(find $lean_files -name '*.lean' | wc -l) Lean files"
if [ "$quick" = "1" ]; then echo "binary: PASS (step 1 only)"; exit 0; fi

# 2. the build
command -v lake > /dev/null || { echo "binary: lake is not on PATH"; exit 2; }
t0=$(date +%s)
lake build Proved > "${TMPDIR:-/tmp}/leap-binary.$$.log" 2>&1
rc=$?
echo "binary: lake build Proved: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { tail -n 20 "${TMPDIR:-/tmp}/leap-binary.$$.log"; echo "binary: FAILED"; exit 1; }
rm -f "${TMPDIR:-/tmp}/leap-binary.$$.log"

# 3. the axioms
names="Leap.Machine.leap_asm_runs Leap.Machine.leap_asm_sound Leap.Machine.leap_asm_text
Leap.Machine.asm_fetch_unique Leap.Machine.asm_entry_exists Leap.Machine.asm_entry_exists_of
Leap.Machine.leap_accept Leap.Machine.leap_two_step Leap.Machine.leap_accept_sound Leap.Machine.leap_two_step_sound
Leap.Machine.leap_accept_text Leap.Machine.leap_two_step_text
ConLecheX86.Start.start_ends ConLecheX86.Check.Strong.version5_accept_sound
ConLecheX86.Check.Strong.version5_two_step_sound ConLecheX86.Check.Strong.version5_accept_text
ConLecheX86.Check.Strong.version5_two_step_text"
# shellcheck disable=SC2086
ax=$( { echo "import Leap.Binary.Leap"; echo "import Leap.Binary.LeapAsmProof"; echo "import Leap.Binary.LeapAsmWitness"
        echo "import Leap.Sound"; for n in $names; do echo "#print axioms $n"; done; } \
      | lake env lean --stdin 2>&1 | tr '\n' ' ' | sed -e "s/'Leap/\n'Leap/g" -e "s/'ConLeche/\n'ConLeche/g" | grep . )
n_ok=0; n_all=0
while IFS= read -r line; do
  n_all=$((n_all + 1))
  rest=$(printf '%s' "$line" | sed -e 's/.*depends on axioms: \[//' -e 's/\].*//' -e 's/,/ /g')
  case "$line" in
    *"does not depend on any axioms"*) n_ok=$((n_ok + 1)); echo "binary: axioms: $line" ;;
    *"depends on axioms: ["*)
      other=$(for x in $rest; do case "$x" in propext|Quot.sound|Classical.choice) ;; *) echo "$x" ;; esac; done)
      if [ -z "$other" ]; then n_ok=$((n_ok + 1)); echo "binary: axioms: $line"; else echo "binary: axioms: NOT ALLOWED: $line"; fi ;;
    *) echo "binary: axioms: not understood: $line" ;;
  esac
done <<< "$ax"
# shellcheck disable=SC2086
want=$(echo $names | wc -w)
[ "$n_ok" = "$want" ] && [ "$n_all" = "$want" ] || { echo "binary: axioms: $n_ok of $want theorems pass"; echo "binary: FAILED"; exit 1; }
echo "binary: PASS"
