#!/bin/bash
# assembly/build.sh [<out file, default ./checker>]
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
files=()
while read -r sha f rest; do
  [ -n "${f:-}" ] || continue
  files+=("$set/$f")
done < "$top/$set/MANIFEST"
args=()
for w in $cmd; do
  case "$w" in
    '<texts>') args+=("${files[@]}") ;;
    '<out>') args+=("$out") ;;
    *) args+=("$w") ;;
  esac
done
echo "build: ${#files[@]} files of $set; $(gcc --version | head -n 1); $(as --version | head -n 1)"
( cd "$top" && "${args[@]}" ) > "$out.make.log" 2>&1
rc=$?
[ "$rc" = "0" ] && [ -f "$out" ] || { tail -n 5 "$out.make.log"; echo "build: the maker's exit $rc, no binary"; exit 1; }
tmp=$(mktemp -d) || exit 1
same=1
for s in .hand.text .hand.rodata; do
  objcopy -O binary --only-section="$s" "$out" "$tmp/new$s" && objcopy -O binary --only-section="$s" "$top/$bin" "$tmp/old$s" \
    || { echo "build: objcopy failed on section $s"; exit 1; }
  if [ -s "$tmp/new$s" ] && cmp -s "$tmp/new$s" "$tmp/old$s"; then
    echo "build: section $s: $(stat -c %s "$tmp/new$s") bytes, the same as in $bin"
  else
    echo "build: section $s DIFFERS from $bin"; same=0
  fi
done
echo "build: sha256 of the whole file: $(sha256sum "$out" | cut -d' ' -f1) (the binary of record: $want)"
if [ "$same" = "1" ]; then echo "build: $out: written code and tables SAME"; exit 0; fi
echo "build: $out: DIFFERENT"; exit 1
