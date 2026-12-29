#!/bin/bash
# arm/kernel.sh: let Lean's kernel check that arm/bin/doppio-arm holds the translation of the release's text.
#
# build.sh runs that check as compiled code. This script writes it as theorems, one for each part of the program
# (X86Arm/Kernel/Write.lean), and the bytes of the binary as Lean data (kernel/bytes.py), and has Lean check them:
# X86Arm.Binary.holds (kernel/X86ArmBinary/All.lean) and X86Arm.Binary.file_sha256 (Sha.lean). Run build.sh first.
# Nothing that is written here is trusted.
#
#   bash arm/kernel.sh              the check, for a machine with 16 GB: the checker's text is read by kernel/CheckerText
#   bash arm/kernel.sh --theorem    and doppio_arm_of (release/X86ArmTheorem/Binary.lean), in the project arm/release
#   bash arm/kernel.sh --release    doppio_arm_sound (Final.lean): with the release's whole proof and its own module of the
#                                   text; hours, and tens of gigabytes of memory or swap (README.md, "The whole build")
#   bash arm/kernel.sh --write      write the files only
set -euo pipefail
cd "$(dirname "$0")"
command -v lake > /dev/null || PATH=$HOME/.elan/bin:$PATH
mode=${1:-}
case "$mode" in ''|--theorem|--release|--write) ;; *) echo "usage: kernel.sh [--theorem | --release | --write]" >&2; exit 2;; esac
modules=CheckerText.Version37,Doppio.Start.Text
if [ "$mode" = --release ]; then modules=ConLecheX86Text.Version37,Doppio.Start.Text; fi
test -s bin/doppio-arm || { echo "run arm/build.sh first" >&2; exit 2; }
lake build --quiet x86arm
new=$(mktemp -d); trap 'rm -rf "$new"' EXIT
mapfile -t files < <(awk '{print "../checker/asm/" $2}' ../checker/asm/MANIFEST)
python3 -I -B kernel/bytes.py bin/doppio-arm "$new" &
( ulimit -s unlimited; lake env .lake/build/bin/x86arm --kernel "$new" bin/doppio-arm \
    ConLecheX86.Text.Version37 ConLecheX86.Text.PinData_7dff9c53 "$modules" "${files[@]}" )
wait $!
# a file that has not changed keeps its place in Lake's cache
mkdir -p kernel/X86ArmBinary
for f in kernel/X86ArmBinary/*.lean; do if [ ! -e "$new/${f##*/}" ]; then rm -f "$f"; fi; done
for f in "$new"/*.lean; do cmp -s "$f" "kernel/X86ArmBinary/${f##*/}" || cp "$f" kernel/X86ArmBinary/; done
case "$mode" in
  --write) ;;
  --theorem) cd release; lake build X86ArmTheorem.Binary ;;
  --release)
    # some files of the release's proof read con-leche's files in the .lake of the release's own project
    if [ ! -e ../.lake/packages ]; then mkdir -p ../.lake; ln -sfn ../arm/release/.lake/packages ../.lake/packages; fi
    cd release; ulimit -s unlimited; lake build X86ArmTheorem X86ArmRelease ;;
  '') lake build X86ArmBinary ;;
esac
