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
rm -rf out && mkdir -p out bin
run() { lake env .lake/build/bin/x86arm "$@"; }
mapfile -t files < <(awk '{print "../checker/asm/" $2}' ../checker/asm/MANIFEST)
# the checker, as one program; the translator's recursion is as deep as the program is long
( ulimit -s unlimited; run --whole out/checker.s "${files[@]}" )
# the start code, which is a program of its own
run out ../checker/start/_start.s
if grep '^live ' out/_start.s.labels; then echo "flags live across programs"; exit 1; fi
# what the start code calls in the checker (the rest is in os.s) has to be an entry the theorem speaks of
for f in cl_parse cl_fold; do grep -qx "uses $f" out/_start.s.labels; grep -qx "clean $f" out/checker.s.labels; done
if sed -n 's/^uses //p' out/_start.s.labels | grep -vxE 'cl_parse|cl_fold|os_[a-z]+'; then
  echo "the start code uses another label"; exit 1
fi
printf '.globl cl_parse\n.globl cl_fold\n' > out/globl.s
# the names tell the linker script what is start code (H_) and what is the checker (W_)
"$tool-as" -o out/H__start.o out/_start.s
"$tool-as" -o out/H_os.o start/os.s
"$tool-as" -o out/W_checker.o out/globl.s out/checker.s
"$tool-ld" -static -nostdlib --build-id=none -e _arm_start -T ../checker/start/link.ld -o bin/doppio-arm \
  out/H__start.o out/H_os.o out/W_checker.o
# the read-only data is the same as in the release, byte for byte
for b in bin/doppio-arm ../checker/bin/doppio; do "$tool-objcopy" -I elf64-little -O binary -j .hand.rodata "$b" "out/$(basename "$b").ro"; done
cmp out/doppio-arm.ro out/doppio.ro
ls -l bin/doppio-arm
