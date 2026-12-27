#!/bin/bash
# checker/par/build.sh [--test] [<out file>]
#
# Builds doppio-par: the checker of this repository with the few routines of checker/par/asm behind its own (no routine
# of the release is changed) and the files of checker/par/start in the place of the originals. Default <out file>: checker/par/bin/doppio-par (an old one is replaced).
#
# --test builds the program for test.py instead, checker/par/bin/doppio-par-test by default. It differs in one number:
# it starts children for a file of any size, where doppio-par wants 2^17 words of expressions for each of them.
#
# Nothing outside <out file> is written: the script copies checker/asm, checker/start, checker/maker, the build
# script and the list of allowed instructions to a temporary folder, adds the new files to the copy, writes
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

# The new routines go behind the release's text, in the order of checker/par/asm/MANIFEST, which is checked. The release's
# files and their order stay as they are: a name that the release has already stops the build.
( cd "$tmp/new/asm" && sha256sum --quiet --strict -c MANIFEST ) || { echo "build.sh: checker/par/asm/MANIFEST is old" >&2; exit 1; }
[ "$(ls "$tmp/new/asm"/*.s | wc -l)" = "$(wc -l < "$tmp/new/asm/MANIFEST")" ] ||
  { echo "build.sh: checker/par/asm/MANIFEST does not name every file" >&2; exit 1; }
while read -r _ f; do
  [ ! -e "$tmp/checker/asm/$f" ] || { echo "build.sh: checker/asm has a file $f" >&2; exit 1; }
  cp "$tmp/new/asm/$f" "$tmp/checker/asm/$f"
  echo "build.sh: new file asm/$f"
done < "$tmp/new/asm/MANIFEST"
cat "$tmp/new/asm/MANIFEST" >> "$tmp/checker/asm/MANIFEST"

# The start code: lay the new files over the copy and update their lines in its checksum files. Only files that exist in
# the original may be replaced. build-start.sh compares every file with its checksum, so a line that was missed stops
# the build.
for path in "$tmp/new/start"/*.s; do
  f=$(basename "$path")
  [ -f "$tmp/checker/start/$f" ] || { echo "build.sh: checker/start has no $f" >&2; exit 1; }
  cp "$path" "$tmp/checker/start/$f"
  sum=$(sha256sum "$path" | cut -d' ' -f1)
  for list in MANIFEST SHA256SUMS; do
    [ ! -f "$tmp/checker/start/$list" ] ||
      sed -i -E "s/^[0-9a-f]{64}(  ${f//./\\.})\$/$sum\\1/" "$tmp/checker/start/$list"
  done
  echo "build.sh: changed file start/$f"
done

bash "$tmp/checker/build-start.sh" "$tmp/checker/asm" "$tmp/$name" --layout none
mkdir -p "$(dirname "$out")"
cp "$tmp/$name" "$out.new"
mv -f "$out.new" "$out"
echo "build.sh: $out"
