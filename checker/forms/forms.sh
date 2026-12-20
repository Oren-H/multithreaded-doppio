#!/bin/bash
# checker/forms/forms.sh [--write]
#
# Lists the instruction forms that the files of checker/asm/MANIFEST use (checker/forms/Forms.lean, with the
# reader's own functions) and compares the list with checker/forms/FORMS.tsv. With --write it writes that file
# instead. A passing run ends with "PASS" and the counts; exit 1 when the list differs, 2 on a tool error.
set -uo pipefail
top=$(cd "$(dirname "$0")/../.." && pwd)
cd "$top" || exit 2
command -v lake > /dev/null || { echo "forms: lake is not on PATH"; exit 2; }
lake build Leap.AsmReader.Lines > /dev/null 2>&1 || { echo "forms: could not build the reader (lake build Leap.AsmReader.Lines)"; exit 2; }
new=$(mktemp) || exit 2
counts=$(lake env lean --run checker/forms/Forms.lean checker/asm Leap/AsmReader/allowed-instructions.tsv 2>&1 > "$new") \
  || { echo "forms: $counts"; rm -f "$new"; exit 2; }
if [ "${1:-}" = "--write" ]; then
  mv "$new" checker/forms/FORMS.tsv; echo "forms: wrote checker/forms/FORMS.tsv: $counts"; exit 0
fi
if cmp -s "$new" checker/forms/FORMS.tsv; then
  rm -f "$new"; echo "PASS: checker/forms/FORMS.tsv is the list of the forms in use: $counts"
else
  diff "$new" checker/forms/FORMS.tsv | head -20; rm -f "$new"
  echo "forms: checker/forms/FORMS.tsv is not the list of the forms in use ($counts)"; exit 1
fi
