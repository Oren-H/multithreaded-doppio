#!/bin/bash
# proof/source-checkers.sh [--leap] [--jobs=N] [--keep=<file>]
#
# The theorems that are proved in this repository as Lean source (Leap/Binary/README.md, Leap/Bytes/FILE.md) are
# checked by the Lean kernel when Lake builds them (`lake build Proved`). This script has a second checker go
# through them, one that shares no code with the Lean kernel:
#   1. `lake build Proved`, then `leanexport`: the theorems named below and everything their proofs use, as one
#      export (the format of proof.ndjson).
#   2. con-leche at the commit that lakefile.toml pins, built here from the package Lake fetched:
#      `con-leche --verified` checks every declaration of that export. The proofs by evaluation (the bytes of the
#      sections, SHA-256 over the files) are evaluated again by con-leche's own kernel.
#   3. With --leap: Leap, the binary of this repository (checker/bin/leap), checks the export as well. It runs on
#      one thread, and the proofs by evaluation make this run long.
# --jobs=N is passed to con-leche. --keep=<file> keeps the export there (it is about 650 MB).
# Exit 0: every checker that ran accepts. 1: one of them rejects. 3: neither rejects, and one did not accept.
# 2: a usage or tool error.
set -uo pipefail
caller=$PWD
top=$(cd "$(dirname "$0")/.." && pwd)
leap=0; jobs=(); keep=""
for a in "$@"; do
  case "$a" in
    --leap) leap=1 ;;
    --jobs=*) jobs=("$a") ;;
    --keep=*) keep=${a#--keep=}; case "$keep" in /*) ;; *) keep=$caller/$keep ;; esac ;;
    *) echo "source-checkers: unknown option $a"; exit 2 ;;
  esac
done
cd "$top" || exit 2
for tool in lake sha256sum; do
  command -v "$tool" > /dev/null || { echo "source-checkers: $tool is not on PATH"; exit 2; }
done
names="Leap.Machine.leap_asm_runs Leap.Machine.leap_asm_sound Leap.Machine.leap_asm_text
Leap.Machine.asm_fetch_unique Leap.Machine.asm_entry_exists Leap.Machine.asm_entry_exists_of
Leap.Machine.leap_accept Leap.Machine.leap_two_step Leap.Machine.leap_accept_sound Leap.Machine.leap_two_step_sound
Leap.Machine.leap_accept_text Leap.Machine.leap_two_step_text
Leap.Bytes.LeapAsm.file_sha256 Leap.Bytes.LeapAsm.file_elf Leap.Bytes.LeapAsm.file_entry
Leap.Bytes.LeapAsm.file_segments Leap.Bytes.LeapAsm.startText_is_segment Leap.Bytes.LeapAsm.startRodata_is_segment
Leap.Bytes.LeapAsm.text_is_segment Leap.Bytes.LeapAsm.rodata_is_segment
Leap.Bytes.Binary.file_sha256 Leap.Bytes.Binary.file_elf Leap.Bytes.Binary.file_segments
Leap.Bytes.Binary.text_is_segment Leap.Bytes.Binary.rodata_is_segment"
rejected=0; unsure=0

# 1. the export
lake build Proved > /dev/null 2>&1 || { echo "source-checkers: could not build Proved"; exit 2; }
x=$(mktemp) || exit 2
[ -z "$keep" ] || x=$keep
# shellcheck disable=SC2086
LEAN_PATH=$(lake env printenv LEAN_PATH) "$(dirname "$(lake env which lean)")/leanexport" \
  Leap.Binary.LeapAsmProof Leap.Binary.LeapAsmWitness Leap.Binary.Leap Leap.Bytes -- $names > "$x" \
  || { echo "source-checkers: could not export the theorems"; [ -n "$keep" ] || rm -f "$x"; exit 2; }
# shellcheck disable=SC2086
echo "source-checkers: the export of $(echo $names | wc -w) theorems and what their proofs use: $(wc -c < "$x") bytes, sha256 $(sha256sum "$x" | cut -d' ' -f1)"
ax=$(grep -c '^{"axiom"' "$x")
echo "source-checkers: axioms in the export: $ax (propext, Quot.sound and Classical.choice are three)"
[ "$ax" -le 3 ] || { echo "source-checkers: more than three axioms"; rejected=1; }

# 2. con-leche at the pinned commit
if ! lake build @con-leche/con-leche > /dev/null 2>&1; then
  echo "source-checkers: could not build con-leche from the fetched package (lake build @con-leche/con-leche)"; exit 2
fi
cl=.lake/packages/con-leche/.lake/build/bin/con-leche
[ -x "$cl" ] || { echo "source-checkers: no $cl after the build"; exit 2; }
log=$(mktemp) || exit 2
t0=$(date +%s)
"$cl" --verified "${jobs[@]}" -- "$x" > "$log" 2>&1; rc=$?
grep -v '^con-leche: stats' "$log" | tail -3 | cut -c1-400
echo "source-checkers: con-leche at the pinned commit, --verified: exit $rc, $(( $(date +%s) - t0 )) s"
case "$rc" in
  0) echo "source-checkers: con-leche accepts the export" ;;
  1) echo "source-checkers: con-leche REJECTS the export"; rejected=1 ;;
  *) echo "source-checkers: con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
esac
rm -f "$log"

# 3. Leap
if [ "$leap" = "1" ]; then
  want=$(awk '$2 == "leap" {print $1}' checker/bin/SHA256SUMS)
  have=$(sha256sum checker/bin/leap | cut -d' ' -f1)
  if [ "$have" != "$want" ]; then
    echo "source-checkers: checker/bin/leap has the sha256 $have, checker/bin/SHA256SUMS names $want"; exit 2
  fi
  t0=$(date +%s)
  out=$(checker/bin/leap "$x" 2>&1); rc=$?
  echo "source-checkers: Leap (checker/bin/leap, one thread): '$(printf '%s' "$out" | tail -1)', exit $rc, $(( $(date +%s) - t0 )) s"
  case "$rc" in
    0) [ "$(printf '%s' "$out" | tail -1)" = "verdict 0" ] || { echo "source-checkers: Leap: exit 0 without 'verdict 0'"; unsure=1; } ;;
    1) echo "source-checkers: Leap REJECTS the export"; rejected=1 ;;
    *) echo "source-checkers: Leap did not accept (2 is DECLINE, 3 NO_CLAIM, an out-of-memory end; anything else: it could not run): not a rejection"; unsure=1 ;;
  esac
fi
[ -n "$keep" ] || rm -f "$x"
[ "$rejected" = "0" ] || exit 1
[ "$unsure" = "0" ] || exit 3
exit 0
