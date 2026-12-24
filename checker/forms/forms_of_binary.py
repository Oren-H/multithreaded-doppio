#!/usr/bin/env python3
"""forms_of_binary.py <binary> [<section>...]: the instruction forms of a linked binary, from its bytes.

Reads the executable sections (default .text and .hand.text) with llvm-objdump and prints one row for each form: the
mnemonic, the kinds of its operands, how many instructions have it, and how many of them have a memory operand relative
to the instruction pointer. A form is a mnemonic with the kinds of its operands, as in the list of allowed instructions
(Doppio/AsmReader/allowed-instructions.tsv): r8 r16 r32 r64, m8 m16 m32 m64, imm, imm64, cl, label, or - for none. A
disassembler names a condition in one way (je, never jz), so a form has one name here whatever the assembly text writes;
and a shift by one, which has an encoding of its own, is a form with one operand, also where the text writes `$1`.
A line of the disassembly that is not understood ends the run with an error. The counts go to the standard error.
"""
import collections
import re
import subprocess
import sys

REG64 = "rax rbx rcx rdx rsi rdi rbp rsp".split() + ["r%d" % i for i in range(8, 16)]
REG32 = "eax ebx ecx edx esi edi ebp esp".split() + ["r%dd" % i for i in range(8, 16)]
REG16 = "ax bx cx dx si di bp sp".split() + ["r%dw" % i for i in range(8, 16)]
REG8 = "al bl cl dl sil dil bpl spl ah bh ch dh".split() + ["r%db" % i for i in range(8, 16)]
KIND = {**{r: "r64" for r in REG64}, **{r: "r32" for r in REG32}, **{r: "r16" for r in REG16}, **{r: "r8" for r in REG8}}
SHIFT = ("shl", "shr", "sar", "rol", "ror", "rcl", "rcr")
BRANCH = re.compile(r"^(j[a-z]+|callq?|jmpq?)$")


def width(mn, first):
    """The width of a memory operand of the mnemonic; `first`: it is the source."""
    if mn.startswith(("movz", "movs")) and len(mn) == 6:
        return {"b": 8, "w": 16, "l": 32}[mn[4]] if first else {"w": 16, "l": 32, "q": 64}[mn[5]]
    if mn.startswith(("set", "prefetch")):      # a prefetch names a byte of the line it asks for
        return 8
    return {"b": 8, "w": 16, "l": 32, "q": 64}[mn[-1]]


def split(ops):
    out, depth, cur = [], 0, ""
    for c in ops:
        depth += (c == "(") - (c == ")")
        if c == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    return out + [cur.strip()] if cur.strip() else out


def form(mn, ops):
    if BRANCH.match(mn):
        if len(ops) != 1 or ops[0].startswith("*"):
            raise ValueError("an indirect branch")
        return mn, "label"
    kinds = []
    for i, o in enumerate(ops):
        if o.startswith("$"):
            kinds.append("imm64" if mn == "movabsq" else "imm")
        elif o.startswith("%"):
            kinds.append("cl" if o == "%cl" and i == 0 and mn.startswith(SHIFT) else KIND[o[1:]])
        elif re.match(r"^-?(0x)?[0-9a-f]*\(", o):
            kinds.append("m%d" % width(mn, i == 0 and len(ops) > 1))
        else:
            raise ValueError("an operand that is not understood: " + o)
    return mn, ",".join(kinds) or "-"


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    forms, rip, total = collections.Counter(), collections.Counter(), 0
    for sec in sys.argv[2:] or [".text", ".hand.text"]:
        text = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", "--print-imm-hex=false", "-j", sec, sys.argv[1]],
                              check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout
        n = 0
        for line in text.splitlines():
            m = re.match(r"^\s*[0-9a-f]+:\s+(\S+)\s*(.*)$", line)
            if not m:
                continue
            mn, ops = m.group(1), re.sub(r"\s*(#.*|<.*>)$", "", m.group(2).strip())
            try:
                f = form(mn, split(ops))
            except (ValueError, KeyError) as e:
                print("forms_of_binary: %s: %s: %s" % (sec, line.strip(), e), file=sys.stderr)
                return 1
            forms[f] += 1
            rip[f] += "(%rip)" in ops
            n += 1
        print("forms_of_binary: %s: %d instructions" % (sec, n), file=sys.stderr)
        total += n
    print("mnemonic\toperands\tuses\trip-relative")
    for (mn, k), n in sorted(forms.items()):
        print("%s\t%s\t%d\t%d" % (mn, k, n, rip[(mn, k)]))
    print("forms_of_binary: %d instructions, %d forms, %d mnemonics; %d instructions with an operand relative to rip, in %d forms"
          % (total, len(forms), len({m for m, _ in forms}), sum(rip.values()), sum(v > 0 for v in rip.values())), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
