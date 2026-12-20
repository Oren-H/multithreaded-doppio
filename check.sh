#!/bin/bash
# check.sh [<export of the proofs: proof.ndjson or proof.ndjson.zst>] [--paranoid] [--more-checkers]
#
# Checks that the export of the proofs proves every theorem stated in Challenge.lean (VERIFY.md).
#   1. the export file has the sha256 that proof/SHA256SUMS names (a .zst file is checked and unpacked first);
#   2. every `sorry` of the project is one of the holes of Challenge.lean, and every hole is a theorem that
#      proof/comparator.json names: the number of holes equals the number of named theorems;
#   3. `lake comparator` builds the statements in a sandbox, compares each named theorem of the export with its
#      statement, allows only the axioms propext, Quot.sound and Classical.choice, and has Lean's kernel check
#      every declaration of the export. The declarations that Lean reports as using `sorry` in that build are
#      counted again: they are the holes of Challenge.lean and nothing else.
#   4. with --more-checkers, two checkers that share no code with the Lean kernel run on the export as well
#      (proof/more-checkers.sh): Leap, the binary of this repository, and con-leche at the pinned commit, which also
#      compares each named theorem with its statement a second time. A rejection by either fails the check; a
#      checker that gives up does not (the verdict of record is the Lean kernel's), and the run says so.
# Without an argument the export is proof/proof.ndjson, or proof/proof.ndjson.zst when only that is there.
# The only option passed on to `lake comparator` is --paranoid (every checker bundled with Lean).
# Exit 0 and a last line "PROVED n of n" when all of this passes; 1 when a check fails; 2 on a usage or tool error.
set -uo pipefail
caller=$PWD
top=$(cd "$(dirname "$0")" && pwd)
x=""; paranoid=(); more=0
for a in "$@"; do
  case "$a" in
    --paranoid) paranoid=(--paranoid) ;;
    --more-checkers) more=1 ;;
    -*) echo "check: unknown option $a (the options are --paranoid and --more-checkers)"; exit 2 ;;
    *)
      [ -z "$x" ] || { echo "check: one export file is expected, a second was given: $a"; exit 2; }
      case "$a" in /*) x=$a ;; *) x=$caller/$a ;; esac ;;
  esac
done
cd "$top" || exit 2
if [ -z "$x" ]; then
  x=$top/proof/proof.ndjson
  if [ ! -f "$x" ] && [ -f "$x.zst" ]; then x=$x.zst; fi
fi
for tool in lake git bwrap sha256sum python3; do
  command -v "$tool" > /dev/null || { echo "check: $tool is not on PATH (VERIFY.md, 'In short')"; exit 2; }
done
[ -f "$x" ] || { echo "check: no export at $x (VERIFY.md says where to get it)"; exit 2; }

# 1. the export
case "$x" in
  *.zst)
    command -v zstd > /dev/null || { echo "check: zstd is not on PATH"; exit 2; }
    want=$(awk '$2 == "proof.ndjson.zst" {print $1}' proof/SHA256SUMS)
    have=$(sha256sum "$x" | cut -d' ' -f1)
    [ "$have" = "$want" ] || { echo "check: $x has the sha256 $have, proof/SHA256SUMS names $want"; exit 1; }
    unpacked=${x%.zst}
    if [ -e "$unpacked" ]; then
      # a file of that name is there: it is used only if it is this export, and never written over
      if [ "$(sha256sum "$unpacked" | cut -d' ' -f1)" = "$(awk '$2 == "proof.ndjson" {print $1}' proof/SHA256SUMS)" ]; then
        echo "check: $unpacked is there already, with the sha256 of this export: not unpacked again"
      else
        echo "check: $unpacked exists and is not this export (another sha256): move it away, or put the .zst file elsewhere"
        exit 2
      fi
    else
      echo "check: unpacking $x"
      zstd -d -q --long=27 -o "$unpacked" "$x" || exit 2
    fi
    x=$unpacked ;;
esac
want=$(awk '$2 == "proof.ndjson" {print $1}' proof/SHA256SUMS)
have=$(sha256sum "$x" | cut -d' ' -f1)
if [ "$have" = "$want" ]; then
  echo "check: export: sha256 $have, as proof/SHA256SUMS names it"
else
  echo "check: export: sha256 $have, proof/SHA256SUMS names $want"; exit 1
fi

# 2. the holes, as the files spell them
named=$(python3 -I -c 'import json,sys; print(len(json.load(open("proof/comparator.json"))["theorem_names"]))') || exit 2
holes=$(grep -c ':= sorry$' Challenge.lean)
others=$(grep -rlw --include='*.lean' 'sorry' Leap 2> /dev/null | wc -l)
echo "check: holes in Challenge.lean: $holes; theorems named in proof/comparator.json: $named; other files with the word sorry: $others"
[ "$holes" = "$named" ] || { echo "check: the two counts differ"; exit 1; }
[ "$others" = "0" ] || { grep -rlw --include='*.lean' 'sorry' Leap; exit 1; }
missing=$(python3 -I - << 'EOF'
import json, re
names = json.load(open("proof/comparator.json"))["theorem_names"]
text = open("Challenge.lean", encoding="utf-8").read()
space, stated = "", set()
for line in text.split("\n"):
    m = re.match(r"namespace\s+(\S+)", line)
    if m:
        space = m.group(1)
    m = re.match(r"theorem\s+(\S+)", line)
    if m:
        stated.add(space + "." + m.group(1) if space else m.group(1))
print(" ".join(sorted(set(names) ^ stated)))
EOF
)
[ -z "$missing" ] || { echo "check: stated in Challenge.lean or named in proof/comparator.json, not both: $missing"; exit 1; }

# 3. the comparator
log=$(mktemp) || exit 2
t0=$(date +%s)
lake comparator --config=proof/comparator.json --solution-from-export="$x" "${paranoid[@]}" 2>&1 | tee "$log"
rc=${PIPESTATUS[0]}
echo "check: lake comparator: exit $rc after $(( $(date +%s) - t0 )) s"
[ "$rc" = "0" ] || { echo "FAILED"; exit 1; }
grep -q '^Your solution is okay!$' "$log" || { echo "check: lake comparator did not print its verdict"; echo "FAILED"; exit 1; }
# the holes, as Lean elaborated them: every declaration that uses `sorry` is reported by the build
uses=$(grep -o 'warning: [^ ]*: declaration uses `sorry`' "$log" | sort -u)
n_uses=$(printf '%s\n' "$uses" | grep -c . || true)
n_else=$(printf '%s\n' "$uses" | grep . | grep -vc '^warning: Challenge\.lean:' || true)
echo "check: declarations that use sorry, as the build reports them: $n_uses, of them outside Challenge.lean: $n_else"
if [ "$n_uses" != "$named" ] || [ "$n_else" != "0" ]; then
  echo "check: the build's count of declarations with a hole is not the number of named theorems"; echo "FAILED"; exit 1
fi

# 4. two more checkers
if [ "$more" = "1" ]; then
  bash proof/more-checkers.sh "$x"
  case "$?" in
    0) echo "check: Leap and con-leche accept the export as well; con-leche compared the $named theorems again" ;;
    1) echo "check: another checker rejects what the Lean kernel accepts"; echo "FAILED"; exit 1 ;;
    3) echo "check: another checker did not accept and did not reject; the verdict of record is the Lean kernel's" ;;
    *) echo "check: proof/more-checkers.sh could not run"; exit 2 ;;
  esac
fi
echo "PROVED $named of $named"
