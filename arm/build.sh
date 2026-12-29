#!/bin/bash
# arm/build.sh: translate the checker of checker/asm and its start code to AArch64 and link them into
# arm/bin/doppio-arm. Needs Lean (elan) and the binutils for aarch64-linux-gnu. Not tracked by git: arm/bin, arm/out.
#
# The translator's output is what the theorem in X86Arm/ speaks of. The assembler, the linker, start/os.s and Kraken's
# reader and printer of assembly text are outside it.
set -euo pipefail
cd "$(dirname "$0")"
tool=${AARCH64:-aarch64-linux-gnu}
command -v lake > /dev/null || PATH=$HOME/.elan/bin:$PATH
lake build --quiet x86arm
rm -rf out && mkdir -p out/s out/o bin
ls ../checker/asm/*.s ../checker/start/_start.s |
  xargs -P "$(nproc)" -n 40 lake env .lake/build/bin/x86arm out/s
cp start/os.s out/s/os.s
# a jump to another file must go to a label where no flag is live
sed -n 's/^live //p' out/s/*.labels | sort -u > out/live
sed -n 's/^uses //p' out/s/*.labels | sort -u > out/uses
if [ -n "$(comm -12 out/live out/uses)" ]; then echo "flags live across files:"; comm -12 out/live out/uses; exit 1; fi
sed 's/^/.globl /' out/uses > out/globl.s
# the names tell the linker script what is start code (H_) and what is the checker (W_)
for f in _start os; do "$tool-as" -o "out/o/H_$f.o" out/globl.s "out/s/$f.s"; done
text=()
while read -r _ f; do
  [ -n "${f:-}" ] || continue
  "$tool-as" -o "out/o/W_${f%.s}.o" out/globl.s "out/s/$f"
  text+=("out/o/W_${f%.s}.o")
done < ../checker/asm/MANIFEST
"$tool-ld" -static -nostdlib --build-id=none -e _arm_start -T ../checker/start/link.ld -o bin/doppio-arm \
  out/o/H__start.o out/o/H_os.o "${text[@]}"
ls -l bin/doppio-arm
