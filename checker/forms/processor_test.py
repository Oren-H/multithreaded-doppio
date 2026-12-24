#!/usr/bin/env python3
"""processor_test.py <Kraken folder> <FORMS.tsv> [--cases N] [--seed S] [--jobs J] [--controls C] [--out FILE]

Tests the instruction semantics (Kraken) for every instruction form of FORMS.tsv against the processor this runs on.

For each form it writes N small programs: registers and memory loaded with random values, the flags set by a compare of
two random values, one instruction of the form with operands of the form's kinds, and a load of every memory operand back
into a register. Each program runs on the processor, as a child process that makes no system call but `write` and `exit`;
and the semantics is evaluated on the same program (Kraken's own test harness, Kraken/X64/Test/asm_tests.py). The two
final states are compared: the 16 general registers and every flag that the instruction does not leave undefined.

A control follows: C programs run on the processor as written, and the semantics is evaluated with one planted change
(another value in a register, or the carry flag set instead of cleared); each has to be reported as a difference.

Needs Linux on x86-64, GNU as and ld, Python 3.12 or later. checker/forms/test.sh builds what is needed and calls this.
The programs go into one temporary folder, which is made and discarded by this run (TMPDIR says where).
Exit 0 when every case agrees and every control is reported; 1 otherwise.
What it does not test: memory but through loads back, operands relative to the instruction pointer, `bsr` with a source of
zero, a division that faults, and `syscall`, which has no meaning in the instruction semantics.
"""
import argparse
import concurrent.futures
import random
import sys
import tempfile
from pathlib import Path

STACK = 0x7ffecafee200          # Kraken's initial rsp (asm_tests.STACK); the mapped stack is the 800 bytes below
BASE = STACK - 400              # the memory operands live around here

R64 = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12"]
SUB = {
    "rax": ("eax", "ax", "al"), "rbx": ("ebx", "bx", "bl"), "rcx": ("ecx", "cx", "cl"),
    "rdx": ("edx", "dx", "dl"), "rsi": ("esi", "si", "sil"), "rdi": ("edi", "di", "dil"),
    "rbp": ("ebp", "bp", "bpl"),
}
for _i in range(8, 16):
    SUB[f"r{_i}"] = (f"r{_i}d", f"r{_i}w", f"r{_i}b")


def reg(r64: str, bits: int) -> str:
    return "%" + (r64 if bits == 64 else SUB[r64][{32: 0, 16: 1, 8: 2}[bits]])


EDGES = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff,
         0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xfffffffffffffffe]


def val64(rng: random.Random) -> int:
    k = rng.random()
    if k < 0.25:
        return rng.choice(EDGES)
    if k < 0.40:
        return rng.getrandbits(rng.choice([8, 16, 32]))
    return rng.getrandbits(64)


def imm(rng: random.Random, bits: int) -> int:
    lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    k = rng.random()
    if k < 0.3:
        return rng.choice([0, 1, -1, 2, lo, hi, 0x7f if bits > 8 else 1, -128 if bits > 8 else -1])
    return rng.randint(lo, hi)


def undefined_flags(mn: str, kinds: str = "") -> list:
    if mn[:3] in ("shl", "shr", "sar") and "," not in kinds:
        return ["af"]                                  # a shift by one: the overflow flag is defined
    for root, flags in (("and", ["af"]), ("or", ["af"]), ("xor", ["af"]), ("test", ["af"]),
                        ("shl", ["of", "af"]), ("shr", ["of", "af"]), ("sar", ["of", "af"]),
                        ("imul", ["sf", "zf", "af", "pf"]), ("mul", ["sf", "zf", "af", "pf"]),
                        ("div", ["cf", "pf", "af", "zf", "sf", "of"]),
                        ("bsr", ["cf", "of", "sf", "af", "pf"])):
        if mn.startswith(root):
            return flags
    return []


def width_of(mn: str) -> int:
    """The operand width of a suffixed mnemonic (the immediate's width is at most 32)."""
    if mn in ("movzbl", "movzwl"):
        return 32
    return {"b": 8, "w": 16, "l": 32, "q": 64}[mn[-1]]


class Case:
    def __init__(self, rng: random.Random):
        self.rng = rng
        self.free = R64[:]
        rng.shuffle(self.free)
        self.setup = []      # lines before the instruction
        self.after = []      # lines after it
        self.backs = ["r15", "r14"]

    def take(self, avoid=()) -> str:
        for r in self.free:
            if r not in avoid:
                self.free.remove(r)
                return r
        raise RuntimeError("out of registers")

    def load(self, r64: str, v: int):
        self.setup.append(f"movabsq ${v:#x}, %{r64}")

    def fresh_reg(self, bits: int, avoid=(), value=None) -> str:
        r = self.take(avoid)
        self.load(r, val64(self.rng) if value is None else value)
        return reg(r, bits)

    def mem(self, lea: bool = False) -> str:
        """A memory operand. Not for `lea`: its 8 bytes are loaded before and read back after."""
        rng = self.rng
        if lea:
            b, i = self.take(), self.take()
            self.load(b, val64(rng)); self.load(i, val64(rng))
            return f"{imm(rng, 32)}(%{b},%{i},{rng.choice([1, 2, 4, 8])})"
        mode = rng.choice(["rsp", "base", "index"])
        if mode == "rsp":
            text = f"-{8 * rng.randint(27, 60)}(%rsp)"
        elif mode == "base":
            b = self.take()
            self.load(b, BASE + 8 * rng.randint(-8, 8))
            text = f"{8 * rng.randint(-8, 8)}(%{b})"
        else:
            b, i = self.take(), self.take()
            s = rng.choice([1, 2, 4, 8])
            self.load(b, BASE + 8 * rng.randint(-8, 8))
            self.load(i, rng.randint(0, 7))
            text = f"{8 * rng.randint(-4, 4)}(%{b},%{i},{s})"
        self.setup.append(f"movabsq ${val64(rng):#x}, %r14")
        self.setup.append(f"movq %r14, {text}")
        self.after.append(f"movq {text}, %{self.backs.pop(0)}")
        return text


def operand(c: Case, mn: str, kind: str) -> str:
    rng = c.rng
    if kind in ("r8", "r16", "r32", "r64"):
        return c.fresh_reg(int(kind[1:]))
    if kind in ("m8", "m16", "m32", "m64"):
        return c.mem(lea=mn.startswith("lea"))
    if kind == "imm64":
        return f"${val64(rng):#x}"
    if kind == "imm":
        if mn[:3] in ("shl", "shr", "sar"):
            return f"${rng.randint(0, width_of(mn) - 1)}"
        return f"${imm(rng, min(width_of(mn), 32))}"
    raise ValueError(kind)


def make_case(mn: str, kinds: str, rng: random.Random) -> str:
    """The text of one test program for the form (mnemonic, operand kinds)."""
    c = Case(rng)
    a, b = val64(rng), val64(rng)
    if rng.random() < 0.25:
        b = a
    head = [f"movabsq ${a:#x}, %r14", f"movabsq ${b:#x}, %r15", "cmpq %r14, %r15"]
    ks = [] if kinds == "-" else kinds.split(",")
    body = []
    if ks == ["label"]:
        if mn == "callq":
            body = ["callq L1", "movq $7, %r12", "jmp L2", "L1:", "movq $9, %r11", "retq", "L2:", "movq $3, %r10"]
        else:
            body = [f"{mn} L1", "movq $1, %r12", "L1:", "movq $2, %r11"]
        for r in ("rax", "rbx", "rcx"):
            c.load(r, val64(rng))
    elif mn == "retq":
        body = ["callq L1", "movq $7, %r12", "jmp L2", "L1:", "movq $9, %r11", "retq", "L2:", "movq $3, %r10"]
        for r in ("rax", "rbx", "rcx"):
            c.load(r, val64(rng))
    elif mn == "popq":
        c.free = [r for r in c.free]
        src = c.fresh_reg(64)
        dst = "%" + c.take()
        body = [f"pushq {src}", f"popq {dst}"]
    elif mn == "pushq":
        src = operand(c, "pushq", ks[0]) if ks[0] != "imm" else f"${imm(rng, 32)}"
        body = [f"pushq {src}", f"popq %{c.take()}"]
    elif mn in ("divq", "divl"):
        c.free = [r for r in c.free if r not in ("rax", "rdx")]
        d = c.take()
        if mn == "divq":
            dv = val64(rng) or 1
            c.load(d, dv); c.load("rdx", rng.getrandbits(64) % dv)
        else:
            d32 = (val64(rng) & 0xffffffff) or 1
            c.load(d, (rng.getrandbits(32) << 32) | d32)
            c.load("rdx", (rng.getrandbits(32) << 32) | (rng.getrandbits(32) % d32))
        c.load("rax", val64(rng))
        body = [f"{mn} {reg(d, width_of(mn))}"]
    elif mn == "mulq":
        c.load("rax", val64(rng)); c.load("rdx", val64(rng))
        if ks[0] != "r64" or rng.random() < 0.8:      # the operand may be rax or rdx, an address register may not
            c.free = [r for r in c.free if r not in ("rax", "rdx")]
        body = [f"mulq {operand(c, mn, ks[0])}"]
    elif mn in ("bsrq", "bsrl"):                  # not of zero; above the 32 bits of a bsrl there may be anything
        n = width_of(mn)
        v = val64(rng)
        src = c.fresh_reg(n, value=v if v % (1 << n) else v | 1)
        body = [f"{mn} {src}, {c.fresh_reg(n)}"]
    elif mn.startswith("prefetch"):               # half of the addresses are random numbers: a prefetch raises no fault
        body = [f"{mn} {c.mem(lea=rng.random() < 0.5)}"]
    elif ks and ks[0] == "cl":
        c.free = [r for r in c.free if r != "rcx"]
        c.load("rcx", rng.randint(0, 63) if rng.random() < 0.6 else val64(rng))
        body = [f"{mn} %cl, {operand(c, mn, ks[1])}"]
    elif mn in ("movzbl", "movzwl"):
        sb = 8 if mn == "movzbl" else 16
        src = c.mem() if ks[0].startswith("m") else c.fresh_reg(sb)
        body = [f"{mn} {src}, {c.fresh_reg(32)}"]
    elif len(ks) == 2 and ks[0] == ks[1] and ks[0][0] == "r" and rng.random() < 0.1:
        r = c.fresh_reg(int(ks[0][1:]))       # the same register twice
        body = [f"{mn} {r}, {r}"]
    else:
        if len(ks) == 2 and ks[0] == "imm" and ks[1][0] == "r" and "rax" in c.free and rng.random() < 0.25:
            c.free.insert(0, c.free.pop(c.free.index("rax")))    # al, ax, eax, rax: opcodes of their own
        ops = [operand(c, mn, k) for k in ks]
        body = [f"{mn} {', '.join(ops)}" if ops else mn]
    c.load("r13", val64(rng))                  # a witness the instruction does not touch
    flags = undefined_flags(mn, kinds)
    first = "# Undefined flags: " + ", ".join(flags) if flags else "# no undefined flag"
    return "\n".join([first] + head + c.setup + body + c.after) + "\n"


def run_one(at, text: str, kraken_text: str, tmp: Path, name: str):
    """Run `text` on the processor and `kraken_text` in Kraken; the list of differences, or an error."""
    (tmp / "src").mkdir(); (tmp / "bld").mkdir()
    p = tmp / "src" / f"{name}.S"; p.write_text(text)
    k = tmp / "src" / f"{name}_k.S"; k.write_text(kraken_text)
    try:
        binary = at.assemble_and_link(p, tmp / "bld")
    except at.AssembleAndLinkError as e:
        return None, f"assemble: {e}"
    native, err = at.run_x86(binary, (), "native")
    if err:
        return None, err
    model, err = at.run_kraken(k)
    if err:
        return None, err
    return at.compare_states(native, model, at.get_undefined_flags(p)), None


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[2])
    ap.add_argument("kraken", type=Path)
    ap.add_argument("forms", type=Path)
    ap.add_argument("--cases", type=int, default=30)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--controls", type=int, default=60)
    ap.add_argument("--out", type=Path, default=None, help="a TSV of the forms with their cases and differences")
    args = ap.parse_args()
    sys.path.insert(0, str(args.kraken / "Kraken/X64/Test"))
    import asm_tests as at
    if not at.KRAKEN_RUNNER.exists():
        print(f"no {at.KRAKEN_RUNNER}: run `lake build @Kraken/krakenrunner_x64` at the top of this repository"); return 2
    forms = []
    for line in args.forms.read_text().splitlines()[1:]:
        f = line.split("\t")
        if len(f) >= 2 and f[0] != "syscall":           # a system call has no meaning in the instruction semantics
            forms.append((f[0], f[1]))
    rng = random.Random(args.seed)
    jobs = []
    for mn, kinds in forms:
        for i in range(args.cases):
            text = make_case(mn, kinds, rng)
            jobs.append((mn, kinds, i, text, text))
    controls = []
    for j in range(args.controls):
        mn, kinds = forms[rng.randrange(len(forms))]
        text = make_case(mn, kinds, rng)
        if j % 2 == 0:      # another value in the witness register
            lines = text.rstrip("\n").split("\n")
            planted = "\n".join(lines + ["notq %r13"]) + "\n"
            text = "\n".join(lines + ["movq %r13, %r13"]) + "\n"
        else:               # the carry flag: cleared on the processor, set in Kraken
            lines = text.rstrip("\n").split("\n")
            lines[0] = "# no undefined flag"
            for fl in ("movq $0, %r14", "movq $1, %r15", "cmpq %r14, %r15"):
                lines.append(fl)        # every flag is defined again: 1 - 0, no carry
            planted = "\n".join(lines + ["movq $2, %r14", "cmpq %r14, %r15"]) + "\n"   # 1 - 2: carry
            text = "\n".join(lines + ["movq $2, %r14", "cmpq %r15, %r14"]) + "\n"      # 2 - 1: no carry
        controls.append((mn, kinds, j, text, planted))
    per = {}
    bad = 0
    with tempfile.TemporaryDirectory() as td, concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        def go(numbered):
            n, job = numbered
            d = Path(td) / str(n)
            d.mkdir()
            return job, run_one(at, job[3], job[4], d, "t")
        for job, (diffs, err) in ex.map(go, enumerate(jobs)):
            mn, kinds, i, text, _ = job
            n, nd, ne = per.get((mn, kinds), (0, 0, 0))
            per[(mn, kinds)] = (n + 1, nd + (1 if diffs else 0), ne + (1 if err else 0))
            if diffs or err:
                bad += 1
                if bad <= 12:
                    print(f"--- {mn} {kinds} case {i}: {err or diffs}\n{text}")
        reported = 0
        for job, (diffs, err) in ex.map(go, enumerate(controls, start=len(jobs))):
            if diffs and not err:
                reported += 1
            else:
                print(f"--- control {job[2]} ({job[0]} {job[1]}) not reported: {err}\n{job[3]}\n--- in Kraken:\n{job[4]}")
    total = sum(n for n, _, _ in per.values())
    ndiff = sum(d for _, d, _ in per.values()); nerr = sum(e for _, _, e in per.values())
    if args.out:
        rows = ["mnemonic\toperands\tcases\tdifferences\terrors"]
        rows += [f"{mn}\t{k}\t{n}\t{d}\t{e}" for (mn, k), (n, d, e) in sorted(per.items())]
        args.out.write_text("\n".join(rows) + "\n")
    print(f"{len(per)} forms, {total} cases: {total - ndiff - nerr} agree, {ndiff} differ, {nerr} did not run")
    print(f"controls: {reported} of {len(controls)} planted differences reported")
    ok = ndiff == 0 and nerr == 0 and reported == len(controls)
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
