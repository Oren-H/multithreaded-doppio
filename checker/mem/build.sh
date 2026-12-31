#!/bin/bash
# checker/mem/build.sh [--test] [--out <folder>]
#
# Builds the memory-lean experiment: doppio-mem (the command line of doppio) and doppio-par-mem (that of doppio-par), in
# checker/mem/bin or <folder>. THEY ARE NOT VERIFIED: no theorem speaks of their bytes.
#
# --test builds doppio-par-mem-test besides: doppio-par-mem that starts children for a file of any size, as
# checker/par/build.sh --test makes it from doppio-par.
#
# Nothing else is written: the script copies the assembly to a temporary folder, applies mem.patch there (every change
# to a file of the release and of checker/par), puts asm/mem_sizes.s behind the release's text, writes new checksums
# there, and runs the ordinary build scripts in the copy. So the maker makes the same checks as for the release.
set -euo pipefail
mem=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$mem/../.." && pwd)
test= out=$mem/bin
while [ $# -gt 0 ]; do
  case "$1" in
    --test) test=1; shift ;;
    --out) out=$(realpath -m "$2"); shift 2 ;;
    *) echo "usage: build.sh [--test] [--out <folder>]" >&2; exit 2 ;;
  esac
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/checker/par" "$tmp/tools" "$out"
cp -r "$top/checker/asm" "$top/checker/start" "$top/checker/maker" "$top/checker/build-start.sh" "$tmp/checker/"
cp -r "$top/checker/par/asm" "$top/checker/par/start" "$top/checker/par/build.sh" "$tmp/checker/par/"
cp -r "$top/tools/asmread" "$tmp/tools/"

# The files that the patch starts from are the ones that the checksums name.
for d in asm start par/asm par/start; do
  ( cd "$tmp/checker/$d" && sha256sum --quiet --strict -c MANIFEST ) || { echo "build.sh: checker/$d/MANIFEST is old" >&2; exit 1; }
done
patch --quiet --fuzz=0 --posix -d "$tmp/checker" -p1 < "$mem/mem.patch"
[ ! -e "$tmp/checker/asm/mem_sizes.s" ] || { echo "build.sh: the release has a file mem_sizes.s" >&2; exit 1; }
cp "$mem/asm/mem_sizes.s" "$tmp/checker/asm/"
echo "0  mem_sizes.s" >> "$tmp/checker/asm/MANIFEST"

renew() { # renew <folder> <list>: the same files in the same order, with new checksums
  ( cd "$1"; while read -r _ f; do sha256sum "$f"; done < "$2" > "$2.new"; mv "$2.new" "$2" )
}
for d in asm start par/asm par/start; do renew "$tmp/checker/$d" MANIFEST; done
renew "$tmp/checker/start" SHA256SUMS

bash "$tmp/checker/build-start.sh" "$tmp/checker/asm" "$tmp/doppio-mem" --layout none > "$tmp/log" 2>&1 & a=$!
bash "$tmp/checker/par/build.sh" "$tmp/doppio-par-mem" > "$tmp/log.par" 2>&1 & b=$!
names="doppio-mem doppio-par-mem"
if [ -n "$test" ]; then
  bash "$tmp/checker/par/build.sh" --test "$tmp/doppio-par-mem-test" > "$tmp/log.test" 2>&1 || { tail -5 "$tmp/log.test" >&2; exit 1; }
  names="$names doppio-par-mem-test"
fi
wait $a || { tail -5 "$tmp/log" >&2; exit 1; }
wait $b || { tail -5 "$tmp/log.par" >&2; exit 1; }
for n in $names; do
  cp "$tmp/$n" "$out/$n.new"
  mv -f "$out/$n.new" "$out/$n"
  echo "build.sh: $(sha256sum "$out/$n")"
done
