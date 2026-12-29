#!/usr/bin/env python3
"""decode_test.py: compare the decoder of X86Arm/Bytes/Decode.lean with the GNU assembler and disassembler.

For words of every pattern of the upper 11 bits, with fixed and with random lower bits: what the decoder reads is printed as assembly
text, and the assembler must give the same word back. (The printer is Kraken's; a word that comes back has been read
as the assembler writes it.) And the disassembler must know the word as an instruction. How many words the decoder
declines is only printed: declining is allowed.
Needs arm/build.sh to have run. Usage: python3 arm/decode_test.py [WORDS PER PATTERN] [SEED]. About 20 seconds."""
import collections, os, random, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
per = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
tool = os.environ.get("AARCH64", "aarch64-linux-gnu")
rnd = random.Random(seed)

def low():
    """The lower 21 bits: often with fields at their ends."""
    def field(n):
        return rnd.choice([0, 1, 2, 3, (1 << n) - 1, rnd.randrange(1 << n), rnd.randrange(1 << n), rnd.randrange(1 << n)]) % (1 << n)
    return field(5) << 16 | field(6) << 10 | field(5) << 5 | field(5)

words = {0xD4000001, 0xD503201F, 0xD65F03C0, 0xD4000021, 0xD503203F}
for top in range(1 << 11):
    for _ in range(per):
        words.add(top << 21 | low())
# the 11 patterns with a register or an operation field that random bits seldom hit
for sf in (0, 1):
    for op in range(64):
        for rm in (0, 1, 30, 31):
            words.add(sf << 31 | 0x1AC00000 | rm << 16 | op << 10 | rnd.randrange(1 << 10))   # two sources
            words.add(sf << 31 | 0x5AC00000 | rm << 16 | op << 10 | rnd.randrange(1 << 10))   # one source
for rn in range(32):
    words |= {0xD65F0000 | rn << 5, 0xD65F0000 | rn << 5 | rn}                                 # ret
words = sorted(words)

with tempfile.TemporaryDirectory() as d:
    path = lambda n: os.path.join(d, n)
    open(path("words"), "w").write("\n".join(map(str, words)) + "\n")
    text = subprocess.run([os.path.join(here, ".lake/build/bin/x86arm"), "--decode", path("words")], check=True,
                          capture_output=True, text=True).stdout.splitlines()
    assert len(text) == len(words), (len(text), len(words))
    known = [(w, t) for w, t in zip(words, text) if t != "none"]
    # a number as the target of a branch is a distance; the assembler takes it for an address
    dist = lambda t: re.sub(r"^(b|bl|b\.\w+|adrp? \w+,) *#?(-?\d+)$",
                            lambda m: f"{m[1]} .{int(m[2]):+d}", t)
    open(path("t.s"), "w").write("\n".join(dist(t.strip()) for _, t in known) + "\n")
    subprocess.run([f"{tool}-as", "-o", path("t.o"), path("t.s")], check=True)
    subprocess.run([f"{tool}-ld", "-Ttext=0x100000000000", "-e", "0", "-o", path("t"), path("t.o")], check=True)
    subprocess.run([f"{tool}-objcopy", "-O", "binary", "-j", ".text", path("t"), path("t.bin")], check=True)
    got = open(path("t.bin"), "rb").read()
    assert len(got) == 4 * len(known), (len(got), 4 * len(known))
    bad = 0
    for k, (w, t) in enumerate(known):
        g = int.from_bytes(got[4 * k:4 * k + 4], "little")
        if g != w:
            bad += 1
            if bad <= 20:
                print(f"{w:08x} is read as {t!r}, which the assembler writes as {g:08x}")
    # the disassembler knows every word that was read (it gives up on some of the others)
    open(path("all.bin"), "wb").write(b"".join(w.to_bytes(4, "little") for w, _ in known))
    dis = subprocess.run([f"{tool}-objdump", "-D", "-b", "binary", "-m", "aarch64", path("all.bin")], check=True,
                         capture_output=True, text=True).stdout
    name = [m[1] for m in re.finditer(r"^ *[0-9a-f]+:\t[0-9a-f]{8} \t(\S+)", dis, re.M)]
    assert len(name) == len(known), (len(name), len(known))
    for (w, t), n in zip(known, name):
        if n in (".inst", "udf"):
            bad += 1
            print(f"{w:08x} is read as {t!r}, and the disassembler does not know it")
read = collections.Counter(t.split()[0] for _, t in known)
print(f"{len(words)} words, {len(known)} read as {len(read)} different instructions, {len(words) - len(known)} declined, {bad} different from the assembler")
sys.exit(bad != 0)
