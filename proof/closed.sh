#!/bin/bash
# proof/closed.sh <export of the proofs: proof.ndjson> [<where to write the joined export>]
#                 [--more-checkers] [--leap] [--jobs=N]
#
# Makes and checks the export that proves the theorems of Capstone.lean without a hole: the theorems at the bytes
# of the two binaries, with no premise about the checker left (VERIFY.md, "One export for the theorems at the
# bytes").
#   1. `lake build Capstone`, then `leanexport`: the nine theorems of Capstone.lean and everything their proofs
#      use. In this export the six theorems of Challenge.lean are holes.
#   2. proof/link.py joins the export of the proofs with it: the export of the proofs byte for byte, then what the
#      nine theorems add to it. The six theorems are those of the export of the proofs, and the axiom of a hole is
#      left out. The export of the proofs has the sha256 of proof/SHA256SUMS.
#   3. `lake comparator --config=proof/closed.json`: each of the nine names has in the joined export a theorem of
#      the type stated in Capstone.lean, over the same definitions, from propext, Quot.sound and Classical.choice
#      alone, and the Lean kernel accepts every declaration of the joined export.
#   4. with --more-checkers: con-leche at the pinned commit checks the export of step 1 with its six holes
#      justified by the export of the proofs (`con-leche --verified --compare`): a second kernel on the nine
#      theorems, which does not use the joined file or proof/link.py.
#   5. with --leap: Leap (checker/bin/leap) checks a joined export too. It takes at most 134,217,728 expressions
#      in one file, the export of the proofs has 129.6 million, and the nine theorems add 5.8 million (most of
#      them con-leche's proof that what it accepts holds no proof of False, which six of the nine use). So Leap is
#      given the joined export of the three theorems that say that con-leche accepts (leap_asm_runs, leap_accept,
#      leap_two_step), which add 0.6 million: steps 1 and 2 again for these three, then `leap --work-gib 18` on
#      the file (why 18: VERIFY.md). With --more-checkers con-leche checks that this second joined export proves
#      the three theorems as Capstone.lean states them (`--compare`).
# Without a second file the joined export is written beside the first as closed.ndjson (about 7.4 GB); with --leap
# the one for Leap is written beside it as closed-accept.ndjson (about 7.1 GB).
# --jobs=N is passed to con-leche.
# Exit 0 and a last line "CLOSED n of n" when all of this passes; 1 when a check fails; 3 when con-leche or Leap
# did not accept and did not reject; 2 on a usage or tool error.
set -uo pipefail
caller=$PWD
top=$(cd "$(dirname "$0")/.." && pwd)
x=""; out=""; more=0; leap=0; jobs=()
for a in "$@"; do
  case "$a" in
    --more-checkers) more=1 ;;
    --leap) leap=1 ;;
    --jobs=*) jobs=("$a") ;;
    -*) echo "closed: unknown option $a (the options are --more-checkers, --leap and --jobs=N)"; exit 2 ;;
    *)
      case "$a" in /*) f=$a ;; *) f=$caller/$a ;; esac
      if [ -z "$x" ]; then x=$f; elif [ -z "$out" ]; then out=$f; else echo "closed: too many files"; exit 2; fi ;;
  esac
done
[ -n "$x" ] && [ -f "$x" ] || { echo "closed: no export of the proofs (first argument: proof.ndjson)"; exit 2; }
[ -n "$out" ] || out=$(dirname "$x")/closed.ndjson
cd "$top" || exit 2
for tool in lake git bwrap sha256sum python3; do
  command -v "$tool" > /dev/null || { echo "closed: $tool is not on PATH"; exit 2; }
done
want=$(awk '$2 == "proof.ndjson" {print $1}' proof/SHA256SUMS)
have=$(sha256sum "$x" | cut -d' ' -f1)
[ "$have" = "$want" ] || { echo "closed: $x has the sha256 $have, proof/SHA256SUMS names $want"; exit 1; }
echo "closed: the export of the proofs: sha256 $have, as proof/SHA256SUMS names it"
if [ "$leap" = "1" ]; then
  want=$(awk '$2 == "leap" {print $1}' checker/bin/SHA256SUMS)
  have=$(sha256sum checker/bin/leap | cut -d' ' -f1)
  [ "$have" = "$want" ] || { echo "closed: checker/bin/leap has the sha256 $have, checker/bin/SHA256SUMS names $want"; exit 2; }
fi
names=$(python3 -I -c 'import json; print(" ".join(json.load(open("proof/closed.json"))["theorem_names"]))') || exit 2
# shellcheck disable=SC2086
n=$(echo $names | wc -w)

# 1. the nine theorems, with the six as holes
t0=$(date +%s)
lake build Capstone > /dev/null 2>&1 || { echo "closed: could not build Capstone"; exit 2; }
src=$(mktemp) || exit 2
# shellcheck disable=SC2086
LEAN_PATH=$(lake env printenv LEAN_PATH) "$(dirname "$(lake env which lean)")/leanexport" Capstone -- $names > "$src" \
  || { echo "closed: could not export the theorems of Capstone.lean"; rm -f "$src"; exit 2; }
echo "closed: the export of the $n theorems of Capstone.lean and what their proofs use: $(wc -c < "$src") bytes ($(( $(date +%s) - t0 )) s)"

# 2. joined with the export of the proofs
python3 -I proof/link.py "$x" "$src" "$out" || { echo "closed: proof/link.py failed"; rm -f "$src"; exit 2; }
ax=$(grep -c '^{"axiom"' "$out")
echo "closed: the joined export: $out, $(wc -c < "$out") bytes, sha256 $(sha256sum "$out" | cut -d' ' -f1), axioms $ax"

# 3. the comparator
log=$(mktemp) || exit 2
t0=$(date +%s)
lake comparator --config=proof/closed.json --solution-from-export="$out" 2>&1 | tee "$log" | grep -v '^✔\|^ℹ\|^⚠'
rc=${PIPESTATUS[0]}
echo "closed: lake comparator: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { echo "FAILED"; rm -f "$src" "$log"; exit 1; }
grep -q '^Your solution is okay!$' "$log" || { echo "closed: lake comparator did not print its verdict"; echo "FAILED"; rm -f "$src" "$log"; exit 1; }
rm -f "$log"

# 4. con-leche: the nine theorems with the six holes justified by the export of the proofs
unsure=0
if [ "$more" = "1" ]; then
  if ! lake build @con-leche/con-leche > /dev/null 2>&1; then
    echo "closed: could not build con-leche from the fetched package (lake build @con-leche/con-leche)"; rm -f "$src"; exit 2
  fi
  cl=.lake/packages/con-leche/.lake/build/bin/con-leche
  [ -x "$cl" ] || { echo "closed: no $cl after the build"; rm -f "$src"; exit 2; }
  log=$(mktemp) || exit 2
  t0=$(date +%s)
  "$cl" --verified "${jobs[@]}" --compare "$src" "$x" > "$log" 2>&1; rc=$?
  grep -v '^con-leche: stats' "$log" | tail -8 | cut -c1-400
  echo "closed: con-leche at the pinned commit, --verified --compare: exit $rc, $(( $(date +%s) - t0 )) s"
  case "$rc" in
    0)
      k=$(grep -c '^con-leche: theorem .* justified by the solution$' "$log")
      echo "closed: con-leche accepts the $n theorems; holes justified by the export of the proofs: $k"
      [ "$k" = "2" ] || { echo "closed: that is not the two theorems the nine are applied to"; unsure=1; } ;;
    1) echo "closed: con-leche REJECTS"; echo "FAILED"; rm -f "$src" "$log"; exit 1 ;;
    *) echo "closed: con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
  esac
  rm -f "$log"
fi
rm -f "$src"

# 5. Leap: the joined export of the three theorems that fit its capacity
if [ "$leap" = "1" ]; then
  names3="Leap.Closed.leap_asm_runs Leap.Closed.leap_accept Leap.Closed.leap_two_step"
  out3=$(dirname "$out")/closed-accept.ndjson
  src3=$(mktemp) || exit 2
  # shellcheck disable=SC2086
  LEAN_PATH=$(lake env printenv LEAN_PATH) "$(dirname "$(lake env which lean)")/leanexport" Capstone -- $names3 > "$src3" \
    || { echo "closed: could not export the three theorems for Leap"; rm -f "$src3"; exit 2; }
  python3 -I proof/link.py "$x" "$src3" "$out3" || { echo "closed: proof/link.py failed"; rm -f "$src3"; exit 2; }
  ax=$(grep -c '^{"axiom"' "$out3")
  echo "closed: the joined export for Leap (leap_asm_runs, leap_accept, leap_two_step): $out3, $(wc -c < "$out3") bytes, sha256 $(sha256sum "$out3" | cut -d' ' -f1), axioms $ax"
  [ "$ax" -le 3 ] || { echo "closed: more than three axioms"; echo "FAILED"; rm -f "$src3"; exit 1; }
  t0=$(date +%s)
  res=$(checker/bin/leap "$out3" --work-gib 18 2>&1); rc=$?
  echo "closed: Leap (checker/bin/leap --work-gib 18, one thread): '$(printf '%s' "$res" | tail -1)', exit $rc, $(( $(date +%s) - t0 )) s"
  case "$rc" in
    0) [ "$(printf '%s' "$res" | tail -1)" = "verdict 0" ] || { echo "closed: Leap: exit 0 without 'verdict 0'"; unsure=1; } ;;
    1) echo "closed: Leap REJECTS"; echo "FAILED"; rm -f "$src3"; exit 1 ;;
    *) echo "closed: Leap did not accept (2 is DECLINE, 3 NO_CLAIM, an out-of-memory end; anything else: it could not run): not a rejection"; unsure=1 ;;
  esac
  if [ "$more" = "1" ]; then
    log=$(mktemp) || exit 2
    t0=$(date +%s)
    "$cl" --verified "${jobs[@]}" --compare "$src3" "$out3" > "$log" 2>&1; rc=$?
    grep -v '^con-leche: stats' "$log" | tail -4 | cut -c1-400
    echo "closed: con-leche, the three theorems against the joined export for Leap: exit $rc, $(( $(date +%s) - t0 )) s"
    case "$rc" in
      0) ;;
      1) echo "closed: con-leche REJECTS"; echo "FAILED"; rm -f "$src3" "$log"; exit 1 ;;
      *) echo "closed: con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
    esac
    rm -f "$log"
  fi
  rm -f "$src3"
fi
[ "$unsure" = "0" ] || exit 3
echo "CLOSED $n of $n"
