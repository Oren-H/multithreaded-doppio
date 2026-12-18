#!/bin/bash
# checker/remake.sh <top folder> <new out folder> [<assembly folder, e.g. checker/asm>]
#
# Makes every binary of record again from its pinned assembly and compares its sha256 with the make record
# (checker/bin/MADE-FROM.tsv), with checker/bin/SHA256SUMS and with the sha256 of the binary of record itself. One row of the make record per binary: the binary, its
# sha256, the assembly folder it is made from, and the maker's command (the maker, the harness, the layout table with its
# templates and the list of allowed instructions are files of this folder). With a third argument only the binary of that folder is made.
# The maker assembles the files unchanged with GNU as, compiles the harness with gcc, links with GNU ld and reads the
# written code back with llvm-objdump; the bytes depend on the versions of those tools (the make record names the
# versions each binary of record was made with). Writes only into <new out folder>.
# Per binary a line "remake: <binary>: SAME" or "... DIFFERENT"; last line "PASS <n> of <n>" (exit 0) or
# "FAIL <k> of <n>" (exit 1); exit 2 on an error.
set -uo pipefail
top=$(cd "${1:?example folder}" && pwd) || exit 2
out=$(realpath -m "${2:?new out folder}")
only=${3:-}
mkdir "$out" || { echo "remake: $out exists or cannot be made"; exit 2; }
rec=$top/checker/bin/MADE-FROM.tsv
[ -f "$rec" ] || { echo "remake: no make record $rec"; exit 2; }
echo "remake: tools: $(gcc --version | head -n 1); $(as --version | head -n 1); $(ld --version | head -n 1); $(llvm-objdump --version | grep -m 1 version | sed 's/^ *//')"
n=0; ok=0
while IFS=$'\t' read -r bin want set setsha commit asm lnk recipe objs patch cmd; do
  case "$bin" in ''|'#'*|binary) continue ;; esac
  [ -z "$only" ] || [ "${only%/}" = "${set%/}" ] || continue
  n=$((n + 1))
  name=$(basename "$bin")
  [ -d "$top/$set" ] || { echo "remake: $name: no assembly folder $set"; exit 2; }
  have_set=$(sha256sum "$top/$set/MANIFEST" | cut -d' ' -f1)
  [ "$have_set" = "$setsha" ] || { echo "remake: $name: the MANIFEST of $set has the sha256 $have_set, the make record names $setsha"; exit 2; }
  grep -q "^$want  $name\$" "$top/checker/bin/SHA256SUMS" || { echo "remake: $name: checker/bin/SHA256SUMS has no line '$want  $name'"; exit 2; }
  ( cd "$top/$set" && sha256sum --quiet --strict -c MANIFEST ) \
    || { echo "remake: $name: a file of $set does not have the sha256 that its MANIFEST names"; exit 2; }
  files=()
  while read -r sha f rest; do
    [ -n "${f:-}" ] || continue
    files+=("$set/$f")
  done < "$top/$set/MANIFEST"
  o=$out/$name
  args=()
  for w in $cmd; do
    case "$w" in
      '<texts>') args+=("${files[@]}") ;;
      '<out>') args+=("$o") ;;
      *) args+=("$w") ;;
    esac
  done
  echo "remake: $name: ${#files[@]} files of $set in MANIFEST order"
  ( cd "$top" && "${args[@]}" ) > "$o.make.log" 2>&1
  mrc=$?
  echo "remake: $name: the maker's exit $mrc"
  [ "$mrc" = "0" ] && [ -f "$o" ] || { tail -n 5 "$o.make.log"; echo "remake: $name: the maker failed or made no binary"; exit 2; }
  have=$(sha256sum "$o" | cut -d' ' -f1)
  echo "remade:   $have ($(stat -c %s "$o") bytes)"
  echo "expected: $want  $name"
  # the binary of record that a reader runs: the same sha256 too
  shipped=$(sha256sum "$top/$bin" 2> /dev/null | cut -d' ' -f1)
  echo "shipped:  ${shipped:-no file $bin}"
  if [ "$have" = "$want" ] && [ "$shipped" = "$want" ]; then echo "remake: $name: SAME"; ok=$((ok + 1)); else echo "remake: $name: DIFFERENT"; fi
done < "$rec"
[ "$n" -gt 0 ] || { echo "remake: no row of the make record was made (assembly folder '$only'?)"; exit 2; }
if [ "$ok" = "$n" ]; then echo "PASS $ok of $n"; exit 0; fi
echo "FAIL $((n - ok)) of $n"; exit 1
