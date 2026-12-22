#!/usr/bin/env python3
"""decoder_lines.py <FORMS.tsv> <cases per form> <seed> <out folder>: instructions for the test of the decoder.

Writes lines.S (one instruction to a line: the instructions of the cases that processor_test.py makes, without the branches,
whose encoding holds a distance), assembles it with GNU as and writes the bytes of its .text to lines.bin, and where each
instruction begins (as GNU objdump says) to lines.off."""
import random
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import processor_test as pt

forms, cases, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4])
rng = random.Random(seed)
lines = []
for row in Path(forms).read_text().splitlines()[1:]:
    mn, kinds = row.split("\t")[:2]
    if mn == "syscall" or kinds == "label":
        continue
    for _ in range(cases):
        for l in pt.make_case(mn, kinds, rng).splitlines():
            if l.startswith("#") or l.endswith(":") or l.split()[0] in ("callq", "jmp"):
                continue
            if l.split()[0] == mn or not l.startswith(("movabsq", "movq", "cmpq")):
                lines.append(l)
(out / "lines.S").write_text("\n".join(lines) + "\n")
subprocess.run(["as", "-o", out / "lines.o", out / "lines.S"], check=True)
subprocess.run(["objcopy", "-O", "binary", "-j", ".text", out / "lines.o", out / "lines.bin"], check=True)
dis = subprocess.run(["objdump", "-d", "-w", out / "lines.o"], check=True, capture_output=True, text=True).stdout
at = [l.split(":")[0].strip() for l in dis.splitlines() if re.match(r"^\s*[0-9a-f]+:\t", l)]
assert len(at) == len(lines)
(out / "lines.off").write_text("\n".join(str(int(a, 16)) for a in at) + "\n")
print(len(lines), "instructions,", (out / "lines.bin").stat().st_size, "bytes")
