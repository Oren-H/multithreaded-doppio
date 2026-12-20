#!/bin/bash
# proof/more-checkers.sh <export of the proofs: proof.ndjson> [<export of the challenge>] [--jobs=N]
#
# Two more checkers on the export of the proofs, beside the Lean kernel that `check.sh` runs. Neither shares code
# with the Lean kernel or with the other.
#   1. Leap, the binary of this repository (checker/bin/leap; its sha256 is compared with checker/bin/SHA256SUMS
#      first): every declaration of the export.
#   2. con-leche at the commit that lakefile.toml pins, built here from the package Lake fetched:
#      `con-leche --verified --compare <challenge> <export>` checks every declaration of the export and then each
#      theorem of the challenge against the export: the theorem of that name has the challenge's statement, over
#      the same definitions. So it is a second comparator as well as a second kernel.
# Without a second file the challenge is exported here, from this project's build: the six theorems of
# Challenge.lean and everything their statements reach (`lake build Challenge`, then `leanexport`). This build runs
# outside the sandbox of `lake comparator`.
# --jobs=N is passed to con-leche (its default is one worker thread per hardware thread).
# Exit 0: both accept. 1: one of them rejects. 3: neither rejects, and one did not accept (it gave up, declined or
# could not run). 2: a usage or tool error.
set -uo pipefail
caller=$PWD
top=$(cd "$(dirname "$0")/.." && pwd)
x=""; ch=""; jobs=()
for a in "$@"; do
  case "$a" in
    --jobs=*) jobs=("$a") ;;
    -*) echo "more-checkers: unknown option $a"; exit 2 ;;
    *)
      case "$a" in /*) f=$a ;; *) f=$caller/$a ;; esac
      if [ -z "$x" ]; then x=$f; elif [ -z "$ch" ]; then ch=$f; else echo "more-checkers: too many files"; exit 2; fi ;;
  esac
done
[ -n "$x" ] && [ -f "$x" ] || { echo "more-checkers: no export of the proofs (first argument)"; exit 2; }
cd "$top" || exit 2
for tool in lake sha256sum; do
  command -v "$tool" > /dev/null || { echo "more-checkers: $tool is not on PATH"; exit 2; }
done
rejected=0; unsure=0

# 1. Leap
want=$(awk '$2 == "leap" {print $1}' checker/bin/SHA256SUMS)
have=$(sha256sum checker/bin/leap | cut -d' ' -f1)
if [ "$have" != "$want" ]; then
  echo "more-checkers: checker/bin/leap has the sha256 $have, checker/bin/SHA256SUMS names $want"; exit 2
fi
t0=$(date +%s)
out=$(checker/bin/leap "$x" 2>&1); rc=$?
echo "more-checkers: Leap (checker/bin/leap, one thread): '$(printf '%s' "$out" | tail -1)', exit $rc, $(( $(date +%s) - t0 )) s"
case "$rc" in
  0) [ "$(printf '%s' "$out" | tail -1)" = "verdict 0" ] || { echo "more-checkers: Leap: exit 0 without 'verdict 0'"; unsure=1; } ;;
  1) echo "more-checkers: Leap REJECTS the export"; rejected=1 ;;
  *) echo "more-checkers: Leap did not accept (2 is DECLINE, 3 NO_CLAIM, an out-of-memory end; anything else: it could not run): not a rejection"; unsure=1 ;;
esac

# 2. con-leche at the pinned commit, as a kernel and as a comparator
if ! lake build @con-leche/con-leche > /dev/null 2>&1; then
  echo "more-checkers: could not build con-leche from the fetched package (lake build @con-leche/con-leche)"; exit 2
fi
cl=.lake/packages/con-leche/.lake/build/bin/con-leche
[ -x "$cl" ] || { echo "more-checkers: no $cl after the build"; exit 2; }
made=""
if [ -z "$ch" ]; then
  lake build Challenge > /dev/null 2>&1 || { echo "more-checkers: could not build Challenge"; exit 2; }
  names=$(python3 -I -c 'import json; print(" ".join(json.load(open("proof/comparator.json"))["theorem_names"]))') || exit 2
  ch=$(mktemp) || exit 2; made=$ch
  # shellcheck disable=SC2086
  LEAN_PATH=$(lake env printenv LEAN_PATH) "$(dirname "$(lake env which lean)")/leanexport" Challenge -- $names > "$ch" \
    || { echo "more-checkers: could not export the challenge"; rm -f "$made"; exit 2; }
fi
log=$(mktemp) || exit 2
t0=$(date +%s)
"$cl" --verified "${jobs[@]}" --compare "$ch" "$x" > "$log" 2>&1; rc=$?
grep -v '^con-leche: stats' "$log" | tail -8 | cut -c1-400
echo "more-checkers: con-leche at the pinned commit, --verified --compare: exit $rc, $(( $(date +%s) - t0 )) s"
case "$rc" in
  0)
    n=$(grep -c '^con-leche: theorem .* justified by the solution$' "$log")
    echo "more-checkers: con-leche accepts the export; theorems of the challenge justified by it: $n"
    # shellcheck disable=SC2086
    if [ -n "$made" ] && [ "$n" != "$(printf '%s\n' $names | grep -c .)" ]; then
      echo "more-checkers: that is not the number of theorems that proof/comparator.json names"; unsure=1
    fi ;;
  1) echo "more-checkers: con-leche REJECTS (the export, or a theorem of the challenge against it)"; rejected=1 ;;
  *) echo "more-checkers: con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
esac
rm -f "$log" ${made:+"$made"}
[ "$rejected" = "0" ] || exit 1
[ "$unsure" = "0" ] || exit 3
exit 0
