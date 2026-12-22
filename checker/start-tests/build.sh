#!/bin/bash
# start-tests/build.sh <new folder>: compiles the two test programs, trace.c and filter.c, with gcc. They are test
# programs: nothing of them is in the binary.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
gcc -O2 -Wall -Wextra -o "$1/trace" "$here/trace.c"
gcc -O2 -Wall -Wextra -o "$1/filter" "$here/filter.c"
