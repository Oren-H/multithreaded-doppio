#!/bin/bash
# checker/par/build.sh [<out file>]
#
# Builds doppio-worker: the checker of this repository with the few files of checker/par/asm and checker/par/start
# in the place of the originals. Default <out file>: checker/par/bin/doppio-worker (an old one is replaced).
#
# Nothing outside <out file> is written: the script copies checker/asm, checker/start, checker/maker, the build
# script and the list of allowed instructions to a temporary folder, lays the changed files over the copy, writes
# new checksums there, and runs the ordinary checker/build-start.sh in the copy. So the maker makes the same checks
# as for the release (allowed instructions only, no writable data, built twice with equal bytes).
# Needs python3, as, ld, llvm-objdump, objcopy, sha256sum. A few seconds.
set -euo pipefail
par=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$par/../.." && pwd)
out=$(realpath -m "${1:-$par/bin/doppio-worker}")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/checker" "$tmp/tools"
cp -r "$top/checker/asm" "$top/checker/start" "$top/checker/maker" "$top/checker/build-start.sh" "$tmp/checker/"
cp -r "$top/tools/asmread" "$tmp/tools/"

# replace <folder> <checksum file>...: lay checker/par/<folder> over the copy and update the lines of those files.
# Only files that exist in the original may be replaced: the list of files and the link order stay as they are.
replace() {
  local dir=$1 path f sum list; shift
  for path in "$par/$dir"/*.s; do
    f=$(basename "$path")
    [ -f "$tmp/checker/$dir/$f" ] || { echo "build.sh: checker/$dir has no $f" >&2; exit 1; }
    cp "$path" "$tmp/checker/$dir/$f"
    sum=$(sha256sum "$path" | cut -d' ' -f1)
    for list in "$@"; do
      sed -i -E "s/^[0-9a-f]{64}(  ${f//./\\.})\$/$sum\\1/" "$tmp/checker/$dir/$list"
      grep -qxF "$sum  $f" "$tmp/checker/$dir/$list" || { echo "build.sh: $list does not name $f" >&2; exit 1; }
    done
    echo "build.sh: changed file $dir/$f"
  done
}
replace asm MANIFEST
replace start MANIFEST SHA256SUMS

bash "$tmp/checker/build-start.sh" "$tmp/checker/asm" "$tmp/doppio-worker" --layout none
mkdir -p "$(dirname "$out")"
cp "$tmp/doppio-worker" "$out.new"
mv -f "$out.new" "$out"
echo "build.sh: $out"
