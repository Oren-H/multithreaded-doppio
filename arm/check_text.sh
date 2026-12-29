#!/bin/bash
# arm/check_text.sh: is the text that x86arm translates the one of the release's theorem (ConLecheX86Text/Version37)?
#
# The theorem's text is what the release's reader (AsmRead) makes of the files of checker/asm. This runs that reader
# on the same files and compares its directives with those that x86arm translates, one by one. It is a comparison by a
# program and not a theorem. The one large table (pn_data.s) is read in pieces, so that a small machine can do it.
set -euo pipefail
cd "$(dirname "$0")"
command -v lake > /dev/null || PATH=$HOME/.elan/bin:$PATH
lake build --quiet x86arm AsmRead
asm=../checker/asm d=out/text jobs=${JOBS:-3} piece=20000
rm -rf $d; mkdir -p $d/asm $d/lean $d/text/blocks

# the files are those that Lean's text is pinned to
sha() { sha256sum "$1" | cut -d' ' -f1; }
(cd $asm && sha256sum --quiet -c MANIFEST)
grep -q "sha256 \"$(sha $asm/MANIFEST)\"" ../ConLecheX86Text/Version37.lean
grep -q "sha256 \"$(sha $asm/pn_data.s)\"" ../ConLecheX86Text/PinData_7dff9c53.lean

# what x86arm translates
mapfile -t files < <(awk '{print "../checker/asm/" $2}' $asm/MANIFEST)
lake env .lake/build/bin/x86arm --text out/x86arm.text "${files[@]}"

# the set (A.lean, the longest to read), with the first piece of the table in the place of the table
split -d -a 3 -l $piece $asm/pn_data.s $d/piece.
cp $asm/*.s $d/asm/; cp $d/piece.000 $d/asm/pn_data.s
awk -v h="$(sha $d/piece.000)" '$2=="pn_data.s"{print h "  " $2; next} {print}' $asm/MANIFEST > $d/asm/MANIFEST
cat > $d/lean/A.lean <<END
import Main
import AsmRead
asm_text T from "../asm/MANIFEST"
  sha256 "$(sha $d/asm/MANIFEST)"
  allowed "../../../../tools/asmread/allowed-instructions.tsv"
#eval writeText "$d/000.text" T.code T.rodata
END
# the other pieces, each a table of its own
for p in $d/piece.*; do
  k=${p##*.}; [ "$k" = 000 ] && continue
  (printf '.text\n.section .rodata\n.p2align 3\n'; cat "$p") > $d/pn_data.s
  h=$(sha $d/pn_data.s); mkdir -p "$d/text/blocks/${h:0:8}"; mv $d/pn_data.s "$d/text/blocks/${h:0:8}/"
  printf 'import Main\nimport AsmRead\nasm_file B from "../text/blocks/%s/pn_data.s"\n  sha256 "%s"\n#eval writeText "%s" [] B.body\n' \
    "${h:0:8}" "$h" "$d/$k.text" > "$d/lean/P$k.lean"
done
ls $d/lean/*.lean | LEAN_NUM_THREADS=1 xargs -P "$jobs" -n 1 lake env lean
cat $d/[0-9][0-9][0-9].text > out/theorem.text
cmp out/x86arm.text out/theorem.text
echo "the same $(wc -l < out/theorem.text) directives"

# and the text of kernel/CheckerText, with which kernel.sh works, if that is built
if [ -e .lake/build/lib/lean/CheckerText/Version37.olean ]; then
  printf 'import Main\nimport CheckerText.Version37\nopen ConLecheX86.Text\n#eval writeText "out/kernel.text" Version37.code Version37.rodata\n' > $d/lean/K.lean
  lake env lean $d/lean/K.lean
  cmp out/kernel.text out/theorem.text
  echo "and the same in kernel/CheckerText"
fi
