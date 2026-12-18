#!/bin/bash
# assembly/build.sh [<out file, default ./checker at the top of the repository>]
#
# Builds the checker from the pinned assembly text with the tools at hand: the maker checks the syntax and the
# instruction forms of every file, assembles the text unchanged with GNU as, compiles the harness with gcc, links
# with GNU ld and reads every written instruction back from the disassembly (llvm-objdump).
#
# It differs from assembly/remake.sh in what it compares. remake.sh asks for the sha256 of the whole file, which holds
# only with the tool versions of the make record: the harness is C, and another gcc compiles it to other bytes. This
# script compares what the theorems are about: the sections .hand.text and .hand.rodata (the written code and the
# written tables, alone in their own segments) must be byte for byte those of the binary of record under programs/.
# The harness is under no theorem in either binary.
#
# Every file of the text is first checked against its line of the MANIFEST (the Lean reader does the same, so a file
# that this script accepts is one the statements are about). The maker works in a fresh temporary folder, so the
# script can be run again; only <out file> and <out file>.make.log are written beside it.
# Exit 0 and a last line "build: ... SAME" when the file is built and the two sections are the same; 1 otherwise.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
out=$(realpath -m "${1:-$top/checker}")
rec=$top/assembly/MADE-FROM.tsv
for tool in python3 gcc as ld llvm-objdump objcopy sha256sum; do
  command -v "$tool" > /dev/null || { echo "build: $tool is not on PATH"; exit 1; }
done
IFS=$'\t' read -r bin want set setsha commit asm lnk recipe objs patch cmd < <(sed -n 2p "$rec")
[ -f "$top/$set/MANIFEST" ] || { echo "build: no text set $set"; exit 1; }
have_set=$(sha256sum "$top/$set/MANIFEST" | cut -d' ' -f1)
[ "$have_set" = "$setsha" ] || { echo "build: the MANIFEST of $set has the sha256 $have_set, the make record names $setsha"; exit 1; }
( cd "$top/$set" && sha256sum --quiet --strict -c MANIFEST ) \
  || { echo "build: a file of $set does not have the sha256 that its MANIFEST names"; exit 1; }
files=()
while read -r sha f rest; do
  [ -n "${f:-}" ] || continue
  files+=("$set/$f")
done < "$top/$set/MANIFEST"
work=$(mktemp -d "${TMPDIR:-/tmp}/leap-build.XXXXXX") || exit 1
args=()
for w in $cmd; do
  case "$w" in
    '<texts>') args+=("${files[@]}") ;;
    '<out>') args+=("$work/checker") ;;
    *) args+=("$w") ;;
  esac
done
echo "build: ${#files[@]} files of $set; $(gcc --version | head -n 1); $(as --version | head -n 1)"
( cd "$top" && "${args[@]}" ) > "$out.make.log" 2>&1
rc=$?
[ "$rc" = "0" ] && [ -f "$work/checker" ] || { tail -n 5 "$out.make.log"; echo "build: the maker's exit $rc, no binary"; exit 1; }
same=1
for s in .hand.text .hand.rodata; do
  objcopy -O binary --only-section="$s" "$work/checker" "$work/new$s" \
    && objcopy -O binary --only-section="$s" "$top/$bin" "$work/old$s" \
    || { echo "build: objcopy failed on section $s"; exit 1; }
  if [ -s "$work/new$s" ] && cmp -s "$work/new$s" "$work/old$s"; then
    echo "build: section $s: $(stat -c %s "$work/new$s") bytes, the same as in $bin"
  else
    echo "build: section $s DIFFERS from $bin"; same=0
  fi
done
echo "build: sha256 of the whole file: $(sha256sum "$work/checker" | cut -d' ' -f1) (the binary of record: $want)"
if [ "$same" != "1" ]; then echo "build: DIFFERENT (nothing written to $out; the maker's folder: $work)"; exit 1; fi
cp "$work/checker" "$out.new" && chmod 755 "$out.new" && mv -f "$out.new" "$out" || { echo "build: cannot write $out"; exit 1; }
echo "build: the maker's records: $work/checker.made"
echo "build: $out: written code and tables SAME"
