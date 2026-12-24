#!/bin/bash
# checker/build-start.sh <text folder> <out file> [--layout <folder>] [--allowed <list>] [--maker <mkbin.py>] [--once]
#
# Links the start code (checker/start: _start.s, os.s, link.ld; assembly, no C) with a text of the checker into the
# binary <out file>.
#
#   <text folder>   the checker's assembly files and their MANIFEST: one line "<sha256>  <file>" per file, in link
#                   order. The text must define cl_parse and cl_fold; it needs no cl_check.
#   --layout        the folder with R0.tsv and tmpl/ that the text's files were made from; the maker checks that they
#                   are. Default: <text folder>/../layout, or checker/maker/layout when that folder does not exist.
#                   `--layout none` leaves this one check out; the bytes of the binary do not depend on it.
#   --allowed       the list of allowed instruction forms that the maker holds the text against. Default: the list of
#                   the reader of the assembly text in this repository, Doppio/AsmReader/allowed-instructions.tsv or
#                   tools/asmread/allowed-instructions.tsv.
#   --maker         another copy of the maker than checker/maker/mkbin.py. It must assemble a harness file named *.s.
#   --once          make it once. Without it the binary is made twice, each in a fresh folder, and the two files must
#                   be the same bytes.
#
# Every file of the text is first checked against its line of the MANIFEST, and the files of the start code against
# checker/start/SHA256SUMS. The maker assembles with GNU as, links with GNU ld and reads the code back with
# llvm-objdump; this script refuses a make in which gcc was called. The bytes depend on the versions of as and ld,
# which are printed. Needs python3, as, ld, llvm-objdump, objcopy, sha256sum.
#
# Writes <out file>, <out file>.made/ (the maker's records) and <out file>.make.log; none of them may exist.
# Exit 0 and a last line "build-start: MADE <sha256> <bytes> <out file>"; 1 when the make fails or is refused; 2 on
# a usage error.
set -uo pipefail
top=$(cd "$(dirname "$0")/.." && pwd)
say() { echo "build-start: $*"; }
usage() { say "usage: build-start.sh <text folder> <out file> [--layout <folder>] [--allowed <list>] [--maker <mkbin.py>] [--once]"; exit 2; }
text= out= layout= allowed= maker=$top/checker/maker/mkbin.py once=0
while [ $# -gt 0 ]; do
  case "$1" in
    --layout) [ $# -ge 2 ] || usage; layout=$2; shift 2 ;;
    --allowed) [ $# -ge 2 ] || usage; allowed=$2; shift 2 ;;
    --maker) [ $# -ge 2 ] || usage; maker=$2; shift 2 ;;
    --once) once=1; shift ;;
    -*) usage ;;
    *) if [ -z "$text" ]; then text=$1; elif [ -z "$out" ]; then out=$1; else usage; fi; shift ;;
  esac
done
[ -n "$text" ] && [ -n "$out" ] || usage
for tool in python3 as ld llvm-objdump objcopy sha256sum; do
  command -v "$tool" > /dev/null || { say "$tool is not on PATH"; exit 2; }
done
text=$(cd "$text" 2> /dev/null && pwd) || { say "no text folder"; exit 2; }
[ -f "$text/MANIFEST" ] || { say "no MANIFEST in $text"; exit 2; }
if [ -z "$layout" ]; then
  if [ -d "$text/../layout/tmpl" ]; then layout=$(cd "$text/../layout" && pwd); else layout=$top/checker/maker/layout; fi
fi
if [ "$layout" = none ]; then
  lay=(--no-template-check); say "the text is not compared with its templates (--layout none)"
else
  [ -f "$layout/R0.tsv" ] && [ -d "$layout/tmpl" ] || { say "no R0.tsv and tmpl/ in $layout (or give --layout none)"; exit 2; }
  lay=(--layout-from "$layout")
fi
if [ -z "$allowed" ]; then
  for f in Doppio/AsmReader/allowed-instructions.tsv tools/asmread/allowed-instructions.tsv; do
    if [ -s "$top/$f" ]; then allowed=$top/$f; break; fi
  done
fi
[ -s "$allowed" ] || { say "no list of allowed instruction forms (--allowed <list>)"; exit 2; }
say "allowed forms: $allowed, sha256 $(sha256sum "$allowed" | cut -d' ' -f1)"
out=$(realpath -m "$out")
for f in "$out" "$out.made" "$out.make.log" "$out.again" "$out.again.made"; do
  [ ! -e "$f" ] || { say "$f exists; give a new name"; exit 2; }
done
start=$top/checker/start
( cd "$start" && sha256sum --quiet --strict -c SHA256SUMS && sha256sum --quiet --strict -c MANIFEST ) \
  || { say "a file of checker/start does not have its sha256"; exit 1; }
# the start code is these files and no other source
other=$(find "$start" -type f \( -name '*.c' -o -name '*.S' -o -name '*.s' -o -name 'BUILD-FLAGS' \) ! -name _start.s ! -name os.s)
[ -z "$other" ] || { say "checker/start holds another source file: $other"; exit 1; }
( cd "$text" && sha256sum --quiet --strict -c MANIFEST ) \
  || { say "a file of $text does not have the sha256 that its MANIFEST names"; exit 1; }
files=()
while read -r _ f; do
  if [ -n "${f:-}" ]; then files+=("$text/$f"); fi
done < "$text/MANIFEST"
say "text: ${#files[@]} files, MANIFEST sha256 $(sha256sum "$text/MANIFEST" | cut -d' ' -f1)"
say "tools: $(as --version | head -n 1); $(ld --version | head -n 1); $(llvm-objdump --version | grep -m 1 version | sed 's/^ *//')"
make_one() {
  python3 -I -B "$maker" "${files[@]}" -o "$1" --entry cl_parse \
    --allowed "$allowed" ${lay[@]+"${lay[@]}"} --harness "$start"
}
if [ "$once" = 1 ]; then
  make_one "$out" > "$out.make.log" 2>&1; rc=$?; rc2=0
else
  make_one "$out.again" > "$out.again.make.log" 2>&1 & second=$!
  make_one "$out" > "$out.make.log" 2>&1; rc=$?
  wait "$second"; rc2=$?
fi
[ "$rc" = 0 ] && [ "$rc2" = 0 ] && [ -f "$out" ] || { tail -n 5 "$out.make.log"; say "the maker's exit $rc $rc2"; exit 1; }
if grep -qE '(^| )(gcc|cc|clang)( |$)' "$out.made/commands.txt"; then say "a C compiler was called"; exit 1; fi
if [ "$once" = 0 ]; then
  cmp "$out" "$out.again" || { say "the two makes DIFFER"; exit 1; }
  say "made twice: the same bytes"
fi
for s in .text .rodata .hand.text .hand.rodata; do
  objcopy -O binary --only-section="$s" "$out" "$out.made/section$s" && [ -s "$out.made/section$s" ] \
    || { say "no section $s"; exit 1; }
  say "section $s: $(stat -c %s "$out.made/section$s") bytes, sha256 $(sha256sum "$out.made/section$s" | cut -d' ' -f1)"
done
say "MADE $(sha256sum "$out" | cut -d' ' -f1) $(stat -c %s "$out") $out"
