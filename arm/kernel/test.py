"""test.py: the kernel's checks must refuse a changed binary. Run arm/kernel.sh first.

usage: python3 arm/kernel/test.py [N] [SEED]

Takes N parts of the program at random (X86ArmBinary/), and for each a binary with one changed bit, at a place drawn at
random in the bytes of the part. Lean's kernel has to compute that the part's check answers `false` of that binary, and
`true` of the binary as it is.
"""
import glob
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PART = re.compile(r"theorem (\w+) : Laid file labels ⟨(⟨\d+, 0x\w+, \d+⟩), (?:\.none|liveOf (\d+))⟩\n    (\S+)\n    "
                  r"⟨(⟨\d+, 0x\w+, \d+⟩), (?:\.none|liveOf (\d+))⟩ :=\n  \.of_(code|data) file_wf (g\d)_\w+(?: \(G := (0x\w+)\))?")
SEGMENT = re.compile(r"def (g\d) : Doppio.Segment := ⟨\d+, \d+, (0x\w+), (0x\w+)")


def main(n=24, seed=1):
    random.seed(int(seed))
    read = lambda f: open(f, encoding="utf-8").read()
    segments = {g: (int(o, 16), int(a, 16)) for g, o, a in SEGMENT.findall(read(HERE + "/X86ArmBinary/Data.lean"))}
    by_kind = {k: PART.findall("".join(read(f) for f in sorted(glob.glob(HERE + "/X86ArmBinary/%s??.lean" % k))))
               for k in ("Start", "StartRodata", "Code", "Rodata")}
    imports = re.findall(r"^import .*$", read(HERE + "/X86ArmBinary/Code00.lean"), re.M)
    text = "\n".join(imports) + """

open X86Arm.Kernel X86Arm.Binary

/-- The file with the bit `b` of the byte `o` changed. -/
def flipped (o b : Nat) : Doppio.File :=
  { file with rows := file.rows.modify (o / 65536) fun r => r.modify (o / 1024 % 64) fun c => c ^^^ 2 ^ (8 * (o % 1024) + b) }

"""
    kinds = ["Code", "Rodata", "Code", "Start", "Code", "StartRodata"]
    done = 0
    for k in range(int(n)):
        parts = [p for p in by_kind[kinds[k % len(kinds)]] if p[1] != p[4]]
        name, s, gs, ds, u, gu, kind, g, live = random.choice(parts)
        offset, addr = segments[g]
        a, b = (int(re.search("0x(\\w+)", x).group(1), 16) for x in (s, u))
        byte, bit = offset + random.randrange(a, b) - addr, random.randrange(8)
        for f, answer in (("(flipped %d %d)" % (byte, bit), "false"), ("file", "true")):
            check = "codeCheck %s %s labels %s %s %s %s %s %s" % (f, g, s, gs, ds, live, u, gu) if kind == "code" else \
                "dataCheck %s %s labels %s %s %s" % (f, g, s, ds, u)
            text += "/- %s -/ example : %s = %s := by decide +kernel\n" % (name, check, answer)
        done += 1
    with tempfile.TemporaryDirectory() as d:
        with open(d + "/T.lean", "w", encoding="utf-8") as f:
            f.write(text)
        r = subprocess.run(["lake", "env", "lean", d + "/T.lean"], cwd=HERE + "/..")
    print("%d changed binaries: %s" % (done, "all refused, and the binary itself accepted" if r.returncode == 0 else "FAILED"))
    sys.exit(r.returncode)


if __name__ == "__main__":
    main(*sys.argv[1:])
