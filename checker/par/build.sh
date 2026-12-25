#!/bin/bash
# checker/par/build.sh [--test] [<out file>]
#
# Builds doppio-par: the checker of this repository with the few files of checker/par/asm and checker/par/start in
# the place of the originals. Default <out file>: checker/par/bin/doppio-par (an old one is replaced).
#
# --test builds the program for test.py instead, checker/par/bin/doppio-par-test by default. It differs in one number:
# it starts children for a file of any size, where doppio-par wants 2^17 words of expressions for each of them.
#
# Nothing outside <out file> is written: the script copies checker/asm, checker/start, checker/maker, the build
# script and the list of allowed instructions to a temporary folder, lays the changed files over the copy, writes
# new checksums there, and runs the ordinary checker/build-start.sh in the copy. So the maker makes the same checks
# as for the release (allowed instructions only, no writable data, built twice with equal bytes).
# Needs python3, as, ld, llvm-objdump, objcopy, sha256sum. A few seconds.
set -euo pipefail
par=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$par/../.." && pwd)
name=doppio-par
if [ "${1:-}" = --test ]; then name=doppio-par-test; shift; fi
out=$(realpath -m "${1:-$par/bin/$name}")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/checker" "$tmp/tools" "$tmp/new"
cp -r "$top/checker/asm" "$top/checker/start" "$top/checker/maker" "$top/checker/build-start.sh" "$tmp/checker/"
cp -r "$top/tools/asmread" "$tmp/tools/"
cp -r "$par/asm" "$par/start" "$tmp/new/"

if [ "$name" = doppio-par-test ]; then
  line='    shrq $17, %rax'
  [ "$(grep -cxF "$line" "$tmp/new/start/_start.s")" = 1 ] || { echo "build.sh: not one line '$line'" >&2; exit 1; }
  sed -i 's/^    shrq \$17, %rax$/    shrq $0, %rax/' "$tmp/new/start/_start.s"
  [ "$(diff "$par/start/_start.s" "$tmp/new/start/_start.s" | grep -c '^>')" = 1 ] || { echo "build.sh: test change failed" >&2; exit 1; }
fi

# replace <folder>: lay the new files of <folder> over the copy and update their lines in its checksum files.
# Only files that exist in the original may be replaced: the list of files and the link order stay as they are.
# build-start.sh compares every file with its checksum, so a line that was missed stops the build.
replace() {
  local dir=$1 path f sum list
  for path in "$tmp/new/$dir"/*.s; do
    f=$(basename "$path")
    [ -f "$tmp/checker/$dir/$f" ] || { echo "build.sh: checker/$dir has no $f" >&2; exit 1; }
    cp "$path" "$tmp/checker/$dir/$f"
    sum=$(sha256sum "$path" | cut -d' ' -f1)
    for list in MANIFEST SHA256SUMS; do
      [ ! -f "$tmp/checker/$dir/$list" ] ||
        sed -i -E "s/^[0-9a-f]{64}(  ${f//./\\.})\$/$sum\\1/" "$tmp/checker/$dir/$list"
    done
    echo "build.sh: changed file $dir/$f"
  done
}
replace asm
replace start

bash "$tmp/checker/build-start.sh" "$tmp/checker/asm" "$tmp/$name" --layout none
mkdir -p "$(dirname "$out")"
cp "$tmp/$name" "$out.new"
mv -f "$out.new" "$out"
echo "build.sh: $out"
