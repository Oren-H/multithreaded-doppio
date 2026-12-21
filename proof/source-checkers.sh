#!/bin/bash
# proof/source-checkers.sh [--leap] [--jobs=N] [--keep=<directory>]
#
# The theorems that are proved in this repository as Lean source (Leap/Binary/README.md, Leap/Bytes/FILE.md) are
# checked by the Lean kernel when Lake builds them (`lake build Proved`). This script has a second checker go
# through them, one that shares no code with the Lean kernel:
#   1. `lake build Proved`, then `leanexport`: the theorems named below and everything their proofs use, in three
#      exports (the format of proof.ndjson): the theorems about a run of the process and a call of the checker,
#      the theorems about the file checker/bin/leap-asm, and the theorems about the file checker/bin/leap.
#   2. con-leche at the commit that lakefile.toml pins, built here from the package Lake fetched:
#      `con-leche --verified` checks every declaration of each export. The proofs by evaluation (the bytes of the
#      sections, SHA-256 over the files) are evaluated again by con-leche's own kernel.
#   3. With --leap: Leap, the binary of this repository (checker/bin/leap), checks each export as well, on one
#      thread, with its smallest work region (--work-gib 14).
# Why three exports and the smallest region: Leap empties its tables between two declarations, when its working
# memory or one of the tables is more than about half full, and the sizes of the tables grow with the length of
# its input. It keeps the results of its reductions in a table of a fixed size that is emptied at those moments
# and at no other; a result that finds the table full is dropped. In one export of all these theorems (650 MB),
# with the default region, the evaluations of SHA-256 fill the table of results long before anything is emptied,
# and Leap then repeats the same reductions without end (VERIFY.md, "The theorems proved in source"). A short
# input has small tables and a small region fills soon, so Leap empties them often.
# --jobs=N is passed to con-leche. --keep=<directory> keeps the three exports there (about 670 MB).
# Exit 0: every checker that ran accepts every export. 1: one of them rejects. 3: none rejects, and one did not
# accept. 2: a usage or tool error.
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
# the groups: a tag, the modules to load, the theorems
g_tag=(process file-leap-asm file-leap)
g_what=("a run of the process and a call of the checker" "the file checker/bin/leap-asm" "the file checker/bin/leap")
g_mods=("Leap.Binary.LeapAsmProof Leap.Binary.LeapAsmWitness Leap.Binary.Leap" "Leap.Bytes" "Leap.Bytes")
g_names=(
"Leap.Machine.leap_asm_runs Leap.Machine.leap_asm_sound Leap.Machine.leap_asm_text
Leap.Machine.asm_fetch_unique Leap.Machine.asm_entry_exists Leap.Machine.asm_entry_exists_of
Leap.Machine.leap_accept Leap.Machine.leap_two_step Leap.Machine.leap_accept_sound Leap.Machine.leap_two_step_sound
Leap.Machine.leap_accept_text Leap.Machine.leap_two_step_text"
"Leap.Bytes.LeapAsm.file_sha256 Leap.Bytes.LeapAsm.file_elf Leap.Bytes.LeapAsm.file_entry
Leap.Bytes.LeapAsm.file_segments Leap.Bytes.LeapAsm.startText_is_segment Leap.Bytes.LeapAsm.startRodata_is_segment
Leap.Bytes.LeapAsm.text_is_segment Leap.Bytes.LeapAsm.rodata_is_segment"
"Leap.Bytes.Binary.file_sha256 Leap.Bytes.Binary.file_elf Leap.Bytes.Binary.file_segments
Leap.Bytes.Binary.text_is_segment Leap.Bytes.Binary.rodata_is_segment")
rejected=0; unsure=0

lake build Proved > /dev/null 2>&1 || { echo "source-checkers: could not build Proved"; exit 2; }
if ! lake build @con-leche/con-leche > /dev/null 2>&1; then
  echo "source-checkers: could not build con-leche from the fetched package (lake build @con-leche/con-leche)"; exit 2
fi
cl=.lake/packages/con-leche/.lake/build/bin/con-leche
[ -x "$cl" ] || { echo "source-checkers: no $cl after the build"; exit 2; }
if [ "$leap" = "1" ]; then
  want=$(awk '$2 == "leap" {print $1}' checker/bin/SHA256SUMS)
  have=$(sha256sum checker/bin/leap | cut -d' ' -f1)
  if [ "$have" != "$want" ]; then
    echo "source-checkers: checker/bin/leap has the sha256 $have, checker/bin/SHA256SUMS names $want"; exit 2
  fi
fi
if [ -n "$keep" ]; then dir=$keep; mkdir -p "$dir" || exit 2; else dir=$(mktemp -d) || exit 2; fi
lean_path=$(lake env printenv LEAN_PATH)
leanexport=$(dirname "$(lake env which lean)")/leanexport
total=0
for i in 0 1 2; do
  tag=${g_tag[$i]}; x=$dir/$tag.ndjson
  # shellcheck disable=SC2086
  n=$(echo ${g_names[$i]} | wc -w); total=$((total + n))

  # 1. the export
  # shellcheck disable=SC2086
  LEAN_PATH=$lean_path "$leanexport" ${g_mods[$i]} -- ${g_names[$i]} > "$x" \
    || { echo "source-checkers: could not export the theorems about ${g_what[$i]}"; [ -n "$keep" ] || rm -rf "$dir"; exit 2; }
  echo "source-checkers: $tag: the export of the $n theorems about ${g_what[$i]} and what their proofs use: $(wc -c < "$x") bytes, sha256 $(sha256sum "$x" | cut -d' ' -f1)"
  ax=$(grep -c '^{"axiom"' "$x")
  echo "source-checkers: $tag: axioms in the export: $ax (propext, Quot.sound and Classical.choice are three)"
  [ "$ax" -le 3 ] || { echo "source-checkers: $tag: more than three axioms"; rejected=1; }

  # 2. con-leche at the pinned commit
  log=$(mktemp) || exit 2
  t0=$(date +%s)
  "$cl" --verified "${jobs[@]}" -- "$x" > "$log" 2>&1; rc=$?
  grep -v '^con-leche: stats' "$log" | tail -1 | cut -c1-400
  echo "source-checkers: $tag: con-leche at the pinned commit, --verified: exit $rc, $(( $(date +%s) - t0 )) s"
  case "$rc" in
    0) ;;
    1) echo "source-checkers: $tag: con-leche REJECTS the export"; rejected=1 ;;
    *) echo "source-checkers: $tag: con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
  esac
  rm -f "$log"

  # 3. Leap
  if [ "$leap" = "1" ]; then
    t0=$(date +%s)
    out=$(checker/bin/leap "$x" --work-gib 14 2>&1); rc=$?
    echo "source-checkers: $tag: Leap (checker/bin/leap --work-gib 14, one thread): '$(printf '%s' "$out" | tail -1)', exit $rc, $(( $(date +%s) - t0 )) s"
    case "$rc" in
      0) [ "$(printf '%s' "$out" | tail -1)" = "verdict 0" ] || { echo "source-checkers: $tag: Leap: exit 0 without 'verdict 0'"; unsure=1; } ;;
      1) echo "source-checkers: $tag: Leap REJECTS the export"; rejected=1 ;;
      *) echo "source-checkers: $tag: Leap did not accept (2 is DECLINE, 3 NO_CLAIM, an out-of-memory end; anything else: it could not run): not a rejection"; unsure=1 ;;
    esac
  fi
done
[ -n "$keep" ] || rm -rf "$dir"
[ "$rejected" = "0" ] || { echo "source-checkers: REJECTED"; exit 1; }
[ "$unsure" = "0" ] || { echo "source-checkers: no rejection, and not every checker accepted"; exit 3; }
if [ "$leap" = "1" ]; then echo "source-checkers: con-leche and Leap accept the three exports ($total theorems)"
else echo "source-checkers: con-leche accepts the three exports ($total theorems)"; fi
exit 0
