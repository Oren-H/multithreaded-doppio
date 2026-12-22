#!/bin/bash
# start-tests/all.sh <binary> <tools folder> <exports folder> <new out folder> ['<other binary, {} for the file>']
#
# All groups of run.py, in five processes at the same time. SEED (default 1) chooses the random cases. Exit 0 and a last line "all: PASS" when every one passes.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 4 ] || { echo "usage: all.sh <binary> <tools folder> <exports folder> <new out folder> [<other binary>]"; exit 2; }
mkdir "$4" || exit 2
ulimit -c 0
pids=()
for g in answers cmdline kinds,entry short,filter replace,errors,sizes; do
  python3 -I -B "$here/run.py" --bin "$1" --tools "$2" --exports "$3" --out "$4/$g" --groups "$g" --seed "${SEED:-1}" \
    ${5:+--ref "$5"} > "$4/$g.log" 2>&1 &
  pids+=($!)
done
bad=0
for p in "${pids[@]}"; do wait "$p" || bad=1; done
cat "$4"/*.log
if [ "$bad" = 0 ]; then echo "all: PASS"; else echo "all: FAILED"; fi
exit "$bad"
