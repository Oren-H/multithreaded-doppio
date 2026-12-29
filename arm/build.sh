#!/bin/bash
# arm/build.sh: translate the start code and the checker of the release to AArch64, as one program, and link it into
# arm/bin/doppio-arm. Needs Lean (elan) and the binutils for aarch64-linux-gnu. Not tracked by git: arm/bin, arm/out.
#
# The translator's output is what the theorem in X86Arm/Joint.lean speaks of. The last step computes whether the linked
# binary holds that program (X86Arm/Bytes/Check.lean), so nothing rests on the printer, the assembler and the linker.
set -euo pipefail
cd "$(dirname "$0")"
tool=${AARCH64:-aarch64-linux-gnu}
command -v lake > /dev/null || PATH=$HOME/.elan/bin:$PATH
lake build --quiet x86arm
rm -rf out && mkdir -p out bin
mapfile -t files < <(awk '{print "../checker/asm/" $2}' ../checker/asm/MANIFEST)
# the translator's recursion is as deep as the program is long
( ulimit -s unlimited; lake env .lake/build/bin/x86arm --whole out/doppio.s "${files[@]}" )
"$tool-as" -o out/doppio.o out/doppio.s
"$tool-ld" -static -nostdlib --build-id=none -T start/link.ld -o bin/doppio-arm out/doppio.o
# the linker has put in nothing: each part is as long as the assembler made it
sizes() { "$tool-size" -A "$1" | awk '/^\.(start|checker)\./{print $1, $2}'; }
[ "$(sizes bin/doppio-arm | wc -l)" = 4 ]
cmp <(sizes out/doppio.o) <(sizes bin/doppio-arm)
# the read-only data is the same as in the release, byte for byte
section() { "$tool-objcopy" -I elf64-little -O binary -j "$2" "$1" "$3"; test -s "$3"; }
section bin/doppio-arm .checker.rodata out/arm.ro; section ../checker/bin/doppio .hand.rodata out/x86.ro
section bin/doppio-arm .start.rodata out/arm.sro; section ../checker/bin/doppio .rodata out/x86.sro
cmp out/arm.ro out/x86.ro
cmp out/arm.sro out/x86.sro
# the binary holds the program: translated again, and compared with what the decoder reads from the bytes
( ulimit -s unlimited; lake env .lake/build/bin/x86arm --check bin/doppio-arm "${files[@]}" ) | tee out/check
grep -q "$(sha256sum < bin/doppio-arm | cut -c1-64)" out/check   # it was this file that was checked
ls -l bin/doppio-arm
