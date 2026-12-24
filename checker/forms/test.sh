#!/bin/bash
# checker/forms/test.sh [<cases per form, default 100>] [<seed, default 1>] [<new output folder>]
#
# Tests the two trusted definitions that say what the bytes of the binary do, on every instruction form that the binary
# checker/bin/doppio uses:
#   1. the list of the forms is made from the binary (forms_of_binary.py) and compared with FORMS.tsv;
#   2. the instruction semantics (Kraken) against this processor (processor_test.py);
#   3. the decoder (Doppio/Bytes/Decode.lean) against GNU as and Kraken's parser (DecoderTest.lean).
# It is a test: no proof and no other check takes anything from it.
#
# From the top of the repository, after `lake build`. Needs Python 3.12 or later (PYTHON names it), GNU as, ld, objcopy,
# objdump and llvm-objdump. LAKE names the command that runs Lake (default: lake), JOBS the number of cases at a time.
# With FORMS=write the list of step 1 is written instead of compared.
# Last line "forms: PASS" (exit 0) or "forms: FAILED" (exit 1); 2 when it could not run.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
read -r -a lake <<< "${LAKE:-lake}"
py=${PYTHON:-python3} cases=${1:-100} seed=${2:-1}
out=${3:-$(mktemp -d "${TMPDIR:-/tmp}/doppio-forms.XXXXXX")}
mkdir -p "$out/lines" "$out/tmp" && out=$(realpath "$out") || exit 2
export PYTHONDONTWRITEBYTECODE=1
stop() { echo "forms: could not run: $*"; exit 2; }
"$py" -c 'import sys; sys.exit(sys.version_info < (3, 12))' || stop "$py is older than Python 3.12"
echo "forms: $(grep -m 1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), Linux $(uname -r), $(as --version | head -n 1)"
echo "forms: checker/bin/doppio $(sha256sum checker/bin/doppio | cut -d' ' -f1)"
fail=0
"$py" checker/forms/forms_of_binary.py checker/bin/doppio > "$out/FORMS.tsv" || stop "forms_of_binary.py"
if [ "${FORMS:-}" = write ]; then cp "$out/FORMS.tsv" checker/forms/FORMS.tsv; fi
cmp "$out/FORMS.tsv" checker/forms/FORMS.tsv || { echo "forms: FORMS.tsv is not the list of the forms of checker/bin/doppio"; fail=1; }
"${lake[@]}" build @Kraken/krakenrunner_x64 Doppio.Bytes.Walk > "$out/build.log" 2>&1 || { tail -n 5 "$out/build.log"; stop "the build"; }
kraken_source=$("${lake[@]}" query +Kraken:lean) || stop "locating the Kraken package"
kraken_root=$(dirname -- "$kraken_source")
TMPDIR=$out/tmp "$py" checker/forms/processor_test.py "$kraken_root" "$out/FORMS.tsv" --cases "$cases" --seed "$seed" \
  --controls "$cases" --jobs "${JOBS:-$(nproc)}" --out "$out/processor.tsv" || fail=1
"$py" checker/forms/decoder_lines.py "$out/FORMS.tsv" "$cases" "$seed" "$out/lines" || stop "decoder_lines.py"
"${lake[@]}" env env FORMS_LINES="$out/lines" lean checker/forms/DecoderTest.lean > "$out/decoder.txt" 2>&1 || fail=1
grep "^decoder test\|DIFFERS\|error" "$out/decoder.txt"; grep -qx PASS "$out/decoder.txt" || fail=1
[ "$fail" = 0 ] && echo "forms: PASS" || echo "forms: FAILED"
exit "$fail"
