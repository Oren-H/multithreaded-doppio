#!/bin/bash
# checker/build-asm.sh [<out file, default ./leap-asm at the top of the repository>]
#
# Builds the checker with the assembly start code (checker/start) in the place of the C harness (checker/harness):
# the maker's command of the make record with --harness checker/start. The maker assembles the two files of the
# start code with GNU as, as it assembles the checker's files, so this build needs no gcc and compiles no C.
#
# It compares two things. The sections .hand.text and .hand.rodata (the written code and the written tables, which
# the theorems of Challenge.lean are about) must be byte for byte those of the binary of record, checker/bin/leap.
# The whole file is compared with checker/bin/leap-asm: the same sha256 is expected with the versions of GNU as and
# GNU ld that checker/start/README.md names, and is reported, not required.
#
# Every assembly file is first checked against its line of its MANIFEST (checker/asm/MANIFEST for the checker,
# checker/start/MANIFEST for the start code that Lean reads). The maker works in a fresh temporary folder; only
# <out file> and <out file>.make.log are written beside it.
# Exit 0 and a last line "build-asm: ... SAME" when the file is built and the two sections are the same; 1 otherwise.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
out=$(realpath -m "${1:-$top/leap-asm}")
rec=$top/checker/bin/MADE-FROM.tsv
start=checker/start
for tool in python3 as ld llvm-objdump objcopy sha256sum; do
  command -v "$tool" > /dev/null || { echo "build-asm: $tool is not on PATH"; exit 1; }
done
IFS=$'\t' read -r bin want set setsha commit asm lnk recipe objs patch cmd < <(sed -n 2p "$rec")
[ -f "$top/$set/MANIFEST" ] || { echo "build-asm: no assembly folder $set"; exit 1; }
have_set=$(sha256sum "$top/$set/MANIFEST" | cut -d' ' -f1)
[ "$have_set" = "$setsha" ] || { echo "build-asm: the MANIFEST of $set has the sha256 $have_set, the make record names $setsha"; exit 1; }
( cd "$top/$set" && sha256sum --quiet --strict -c MANIFEST ) \
  || { echo "build-asm: a file of $set does not have the sha256 that its MANIFEST names"; exit 1; }
( cd "$top/$start" && sha256sum --quiet --strict -c MANIFEST ) \
  || { echo "build-asm: a file of $start does not have the sha256 that its MANIFEST names"; exit 1; }
files=()
while read -r sha f rest; do
  [ -n "${f:-}" ] || continue
  files+=("$set/$f")
done < "$top/$set/MANIFEST"
work=$(mktemp -d "${TMPDIR:-/tmp}/leap-build-asm.XXXXXX") || exit 1
args=()
prev=
for w in $cmd; do
  case "$w" in
    '<texts>') args+=("${files[@]}") ;;
    '<out>') args+=("$work/leap-asm") ;;
    *) if [ "$prev" = "--harness" ]; then args+=("$start"); else args+=("$w"); fi ;;
  esac
  prev=$w
done
echo "build-asm: ${#files[@]} files of $set and the start code of $start; $(as --version | head -n 1); $(ld --version | head -n 1)"
( cd "$top" && "${args[@]}" ) > "$out.make.log" 2>&1
rc=$?
[ "$rc" = "0" ] && [ -f "$work/leap-asm" ] || { tail -n 5 "$out.make.log"; echo "build-asm: the maker's exit $rc, no binary"; exit 1; }
same=1
for s in .hand.text .hand.rodata; do
  objcopy -O binary --only-section="$s" "$work/leap-asm" "$work/new$s" \
    && objcopy -O binary --only-section="$s" "$top/$bin" "$work/old$s" \
    || { echo "build-asm: objcopy failed on section $s"; exit 1; }
  if [ -s "$work/new$s" ] && cmp -s "$work/new$s" "$work/old$s"; then
    echo "build-asm: section $s: $(stat -c %s "$work/new$s") bytes, the same as in $bin"
  else
    echo "build-asm: section $s DIFFERS from $bin"; same=0
  fi
done
have=$(sha256sum "$work/leap-asm" | cut -d' ' -f1)
kept=$(sha256sum "$top/checker/bin/leap-asm" 2> /dev/null | cut -d' ' -f1)
if [ "$have" = "$kept" ]; then
  echo "build-asm: sha256 of the whole file: $have, the same as checker/bin/leap-asm"
else
  echo "build-asm: sha256 of the whole file: $have (checker/bin/leap-asm: ${kept:-no such file})"
fi
if [ "$same" != "1" ]; then echo "build-asm: DIFFERENT (nothing written to $out; the maker's folder: $work)"; exit 1; fi
cp "$work/leap-asm" "$out.new" && chmod 755 "$out.new" && mv -f "$out.new" "$out" || { echo "build-asm: cannot write $out"; exit 1; }
echo "build-asm: the maker's records: $work/leap-asm.made"
echo "build-asm: $out: written code and tables SAME"
