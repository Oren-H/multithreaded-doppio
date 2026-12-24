"""asmtext.py: the syntax of the written text and the instruction forms, for the maker (mkbin.py).

Written against GNU as 2.41's AT&T syntax, the printing of llvm-objdump 15 and Kraken's X64 parser.
A tool, not part of any binary; nothing it
says is proved. It keeps a wrong text from reaching a prover; the proofs never rest on it.
"""
import re

NAME = r"[a-z_][a-z0-9_]*"
LABEL_RE = re.compile(r"\s*(" + NAME + r")\s*:")
BAD_LABEL_RE = re.compile(r"\s*([.0-9][A-Za-z0-9_.$]*)\s*:")
INSTR_RE = re.compile(r"^(?:(rep|repe|repne|lock)\s+)?([a-z][a-z0-9]*)(?:\s+(.*))?$")
INT_RE = re.compile(r"^-?(0x[0-9a-f]+|0|[1-9][0-9]*)$")

CC = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
# condition-code spellings objdump does not print (the text must use objdump's)
CC_ALIASES = {"c": "b", "nae": "b", "nc": "ae", "nb": "ae", "z": "e", "nz": "ne", "na": "be", "nbe": "a",
              "pe": "p", "po": "np", "nge": "l", "nl": "ge", "ng": "le", "nle": "g"}
JCC = {"j" + c for c in CC}
SETCC = {"set" + c for c in CC}
STRING_OPS = re.compile(r"^(movs|stos|lods|scas|cmps)[bwlq]$")
SHIFT_OPS = re.compile(r"^(shl|shr|sal|sar|rol|ror|rcl|rcr|shld|shrd)[bwlq]$")

# Never, whatever the allowed list says: system calls, writes of system registers, reads of counters or
# timers, a trap instruction as an exit; plus instructions on privileged or outside state.
NEVER = {
    "syscall", "sysenter", "sysexit", "sysexitq", "sysret", "sysretq", "sysretl",
    "int", "int1", "int3", "into", "ud0", "ud1", "ud2", "hlt",
    "rdtsc", "rdtscp", "rdpmc", "rdmsr", "wrmsr", "cpuid", "rdrand", "rdseed", "rdpid",
    "in", "inb", "inw", "inl", "out", "outb", "outw", "outl", "insb", "insw", "insl", "outsb", "outsw", "outsl",
    "cli", "sti", "clts", "lgdt", "lidt", "lldt", "ltr", "lmsw", "sgdt", "sidt", "sldt", "str", "smsw",
    "invlpg", "invd", "wbinvd", "swapgs", "wrfsbase", "wrgsbase", "rdfsbase", "rdgsbase",
    "iret", "iretq", "iretl", "lret", "lretq", "lretl", "ljmp", "ljmpq", "lcall", "lcallq",
    "xsetbv", "xgetbv", "xsave", "xrstor", "vmcall", "vmlaunch", "vmresume", "vmxoff", "vmmcall",
    "popf", "popfq", "popfw", "monitor", "mwait", "umonitor", "umwait", "tpause", "xbegin", "xend", "xabort",
    "enclu", "encls", "getsec", "ptwrite", "rdpkru", "wrpkru", "syscallq",
}
SYSTEM_REG = re.compile(r"%(cr[0-9]+|dr[0-9]+|cs|ds|es|fs|gs|ss|tr[0-9]+|st(\(\d\))?|mm[0-9]|k[0-7])\b")

R64 = "rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15".split()
R32 = "eax ebx ecx edx esi edi ebp esp r8d r9d r10d r11d r12d r13d r14d r15d".split()
R16 = "ax bx cx dx si di bp sp r8w r9w r10w r11w r12w r13w r14w r15w".split()
R8 = "al bl cl dl sil dil bpl spl r8b r9b r10b r11b r12b r13b r14b r15b".split()
R8H = "ah bh ch dh".split()
REGKIND = {}
for _r in R64:
    REGKIND[_r] = "r64"
for _r in R32:
    REGKIND[_r] = "r32"
for _r in R16:
    REGKIND[_r] = "r16"
for _r in R8:
    REGKIND[_r] = "r8"
for _r in R8H:
    REGKIND[_r] = "r8h"
for _i in range(32):
    REGKIND["xmm%d" % _i] = "xmm"
    REGKIND["ymm%d" % _i] = "ymm"
REGKIND["rip"] = "rip"

WIDTH = {"b": 8, "w": 16, "l": 32, "q": 64}

ALLOWED_DIRECTIVES_TEXT = {"text", "section", "globl", "type", "size"}
ALLOWED_DIRECTIVES_RODATA = {"text", "section", "globl", "type", "size", "p2align", "byte", "short", "long", "quad"}
DATA_SIZE = {"byte": 1, "short": 2, "long": 4, "quad": 8}


class Refusal(Exception):
    def __init__(self, where, why):
        super().__init__("%s: %s" % (where, why))
        self.where, self.why = where, why


def strip_comment(line):
    i = line.find("#")
    return (line if i < 0 else line[:i]), (None if i < 0 else line[i + 1:])


def split_operands(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def parse_int(s):
    s = s.strip()
    if not INT_RE.match(s):
        return None
    return int(s, 0)


MEM_RE = re.compile(r"^(?P<disp>[^(]*)\((?P<inner>[^)]*)\)$")


def parse_operand(op):
    """('reg', name) | ('imm', value) | ('mem', disp, base, index, scale) | ('label', name) | ('other', text).
    disp is an int or a label name (only with base rip)."""
    op = op.strip()
    if op.startswith("*"):
        return ("indirect", op)
    if re.search(r"\s", op):
        return ("other", op)
    if op.startswith("%"):
        return ("reg", op[1:])
    if op.startswith("$"):
        return ("imm", parse_int(op[1:]))
    m = MEM_RE.match(op)
    if m:
        d = m.group("disp").strip()
        parts = [p.strip() for p in m.group("inner").split(",")]
        base = parts[0][1:] if parts and parts[0].startswith("%") else (None if not parts[0] else "?" + parts[0])
        index = parts[1][1:] if len(parts) > 1 and parts[1].startswith("%") else None
        if len(parts) > 1 and index is None:
            return ("other", op)
        if len(parts) > 2:
            if not re.match(r"^[248]$", parts[2]):
                return ("other", op)  # scale 1 is written by leaving it out; scale in {2,4,8}
            scale = int(parts[2])
        else:
            scale = 1
        if len(parts) > 3:
            return ("other", op)
        if d == "":
            disp = 0
        else:
            disp = parse_int(d)
            if disp is None:
                disp = d  # symbolic
        return ("mem", disp, base, index, scale)
    v = parse_int(op)
    if v is not None:
        return ("addr", v)
    if re.match("^" + NAME + "$", op):
        return ("label", op)
    return ("other", op)


def operand_width(mn):
    """Operand size in bits from the mnemonic's suffix, or None."""
    if mn in JCC or mn in SETCC or mn in ("jmp", "callq", "retq", "nop", "cqto", "cltq", "cltd", "cwtl", "cqo"):
        return 8 if mn in SETCC else None
    if mn.startswith("movz") or mn.startswith("movs") and len(mn) == 6 and mn[4] in "bwl":
        return WIDTH.get(mn[-1])
    return WIDTH.get(mn[-1])


def mem_width(mn):
    """Width of a memory operand of this mnemonic (bits), or None if not known."""
    if mn in SETCC:
        return 8
    m = re.match(r"^mov([zs])([bwl])([wlq])$", mn)
    if m:
        return WIDTH[m.group(2)]
    if mn == "movslq":
        return 32
    if mn in ("leaq", "pushq", "popq"):
        return 64
    if mn in ("movdqu", "movdqa", "movups", "movaps", "movupd", "movapd", "pxor", "por", "pand", "pandn",
              "pcmpeqb", "pcmpeqd", "pcmpeqq", "pshufb", "paddq", "psubq", "lddqu"):
        return 128
    if mn.startswith("v") and mn[1:] in ("movdqu", "movdqa", "movups", "movaps"):
        return None  # vex: from the register
    if mn in ("movd",):
        return 32
    if mn in ("prefetcht0", "prefetcht1", "prefetcht2", "prefetchnta"):
        return 8  # the name of the instruction carries no width; the allowed list writes the byte at the address, m8
    w = WIDTH.get(mn[-1])
    return w


def operand_kinds(prefix, mn, ops):
    """The form key's operand kinds, AT&T order (the allowed list's format)."""
    kinds = []
    parsed = [parse_operand(o) for o in ops]
    for i, p in enumerate(parsed):
        t = p[0]
        if t == "reg":
            k = REGKIND.get(p[1], "?reg")
            if k == "r8" and p[1] == "cl" and SHIFT_OPS.match(mn) and i == 0 and len(parsed) >= 2:
                k = "cl"
            kinds.append(k)
        elif t == "imm":
            kinds.append("imm64" if mn == "movabsq" else "imm")
        elif t == "mem":
            w = mem_width(mn)
            if w is None:
                # width from a register operand of the same instruction
                regs = [REGKIND.get(q[1]) for q in parsed if q[0] == "reg"]
                w = {"xmm": 128, "ymm": 256, "r64": 64, "r32": 32, "r16": 16, "r8": 8}.get(regs[0]) if regs else None
            kinds.append("m%d" % w if w else "m")
        elif t == "label":
            kinds.append("label")
        else:
            kinds.append("?" + t)
    return kinds


def form_key(prefix, mn, ops):
    mnem = (prefix + " " if prefix else "") + mn
    kinds = operand_kinds(prefix, mn, ops)
    return mnem, (",".join(kinds) if kinds else "-")


class Line:
    __slots__ = ("file", "no", "text", "labels", "kind", "directive", "args", "prefix", "mn", "ops", "section",
                 "function")

    def where(self):
        return "%s:%d" % (self.file, self.no)


def parse_file(path, relname, text):
    """Parse one written file. Returns (lines, head, functions, tables); raises Refusal on any syntax outside
    the rules of the written text."""
    head = {"function": [], "written-by": [], "read": [], "tables": []}
    lines = []
    section = None
    functions, tables, typed = [], [], {}
    sized = set()
    current_fn = None
    seen_code = False
    if not text.endswith("\n"):
        raise Refusal(relname, "the file does not end with a newline (files are assembled as one unit)")
    for no, raw in enumerate(text.split("\n")[:-1], 1):
        where = "%s:%d" % (relname, no)
        if "\r" in raw:
            raise Refusal(where, "carriage return in the line")
        body, comment = strip_comment(raw)
        if comment is not None and not seen_code:
            m = re.match(r"^\s*@(function|written-by|read|tables)\s+(.*\S)\s*$", comment)
            if m:
                head[m.group(1)].append(m.group(2))
        if "/*" in raw or "*/" in body or "//" in body:
            raise Refusal(where, "only '#' comments are allowed")
        if ";" in body:
            raise Refusal(where, "';' (several statements on one line) is not allowed")
        if not body.strip():
            continue
        if body != body.lower():
            raise Refusal(where, "upper case outside a comment (lower case only)")
        L = Line()
        L.file, L.no, L.text = relname, no, raw
        L.labels, L.kind, L.directive, L.args, L.prefix, L.mn, L.ops = [], None, None, None, None, None, []
        L.section = section
        rest = body.strip()
        if ":" in rest and not rest.split(None, 1)[0].endswith(":") and ":" in rest.split(None, 1)[-1]:
            raise Refusal(where, "':' inside an operand (a segment override?) is not allowed")
        if ":" in rest:
            m = re.match(r"^(" + NAME + r"):$", rest)
            if not m:
                raise Refusal(where, "a label stands alone on its line as '<name>:' with name %s (no .L, no "
                              "numeric labels, no label and instruction on one line)" % NAME)
            L.labels.append(m.group(1))
            L.kind = "label"
        elif not seen_code:
            if rest != ".text":
                raise Refusal(where, "the first line that is not a comment must be '.text'")
        if rest.startswith("."):
            parts = rest[1:].split(None, 1)
            d = parts[0]
            args = parts[1].strip() if len(parts) > 1 else ""
            L.kind, L.directive, L.args = "directive", d, args
            allowed = ALLOWED_DIRECTIVES_RODATA if section == "rodata" else ALLOWED_DIRECTIVES_TEXT
            if d not in allowed:
                raise Refusal(where, "directive .%s is not allowed %s" % (
                    d, "in .rodata" if section == "rodata" else "in code"))
            if d == "text":
                if args:
                    raise Refusal(where, ".text takes no arguments")
                if section is not None:
                    raise Refusal(where, ".text only once, as the first line (tables come last, to the end)")
                section = "text"
            elif d == "section":
                if args != ".rodata":
                    raise Refusal(where, "only '.section .rodata' is allowed (got '.section %s')" % args)
                if section != "text":
                    raise Refusal(where, "'.section .rodata' only once, after the code")
                section = "rodata"
            elif d == "globl":
                if not re.match("^" + NAME + "$", args):
                    raise Refusal(where, ".globl takes one name")
            elif d == "type":
                m = re.match(r"^(" + NAME + r"),\s*@(function|object)$", args)
                if not m:
                    raise Refusal(where, "'.type <name>, @function' or '.type <name>, @object'")
                if (m.group(2) == "function") != (section == "text"):
                    raise Refusal(where, "@function in .text, @object in .rodata")
                typed[m.group(1)] = m.group(2)
            elif d == "size":
                m = re.match(r"^(" + NAME + r"),\s*\.-(" + NAME + r")$", args)
                if not m or m.group(1) != m.group(2):
                    raise Refusal(where, "'.size <name>, .-<name>'")
                sized.add(m.group(1))
            elif d == "p2align":
                v = parse_int(args)
                if v is None or not (0 <= v <= 6):
                    raise Refusal(where, ".p2align <n> with 0 <= n <= 6, no fill argument")
            elif d in DATA_SIZE:
                iv = parse_int(args)
                if iv is None:
                    raise Refusal(where, ".%s takes ONE integer literal (got '%s')" % (d, args))
                bits = 8 * DATA_SIZE[d]
                if not (-(1 << (bits - 1)) <= iv < (1 << bits)):
                    raise Refusal(where, "literal %s does not fit .%s" % (args, d))
        elif L.kind != "label":
            if section != "text":
                raise Refusal(where, "instruction outside .text" if section else "instruction before .text")
            m = INSTR_RE.match(rest)
            if not m:
                raise Refusal(where, "not an instruction line in the allowed syntax: '%s'" % rest)
            L.kind = "instr"
            L.prefix, L.mn = m.group(1), m.group(2)
            L.ops = split_operands(m.group(3)) if m.group(3) else []
            check_instr_syntax(L)
        seen_code = True
        for lab in L.labels:
            if section is None:
                raise Refusal(where, "label before .text")
            if section == "text":
                if lab in head_functions(head) or typed.get(lab) == "function":
                    current_fn = lab
                    functions.append(lab)
                elif current_fn is None or not lab.startswith(current_fn + "__"):
                    raise Refusal(where, "local label '%s' must start with its function's name and '__' "
                                  "(current function %s); a function is listed in '# @function'"
                                  % (lab, current_fn))
            else:
                tables.append(lab)
        L.function = current_fn
        lines.append(L)
    if head["tables"]:
        # a TABLES-ONLY file (the pin data, pn_data.s): '# @tables <names>' in
        # place of '# @function'; '.text' with no instruction and no label, then '.section .rodata' with exactly
        # the listed tables, each '.type <t>, @object' and '.size <t>, .-<t>'
        if head["function"]:
            raise Refusal(relname + ":1", "a file is code ('# @function') or tables only ('# @tables'), not both")
        if any(L.kind == "instr" for L in lines) or functions:
            raise Refusal(relname, "a tables-only file ('# @tables') has no instruction and no label in .text")
        if section != "rodata":
            raise Refusal(relname, "a tables-only file ('# @tables') has '.section .rodata' after '.text'")
        listed = []
        for h in head["tables"]:
            listed += h.split()
        for t in listed:
            if t not in tables:
                raise Refusal(relname, "'# @tables %s' but no label %s: in .rodata" % (t, t))
        for t in tables:
            if t not in listed:
                raise Refusal(relname, "table %s is not listed in '# @tables'" % t)
            if typed.get(t) != "object" or t not in sized:
                raise Refusal(relname, "table %s needs '.type %s, @object' and '.size %s, .-%s'" % (t, t, t, t))
        for n in list(typed) + list(sized):
            if n not in tables:
                raise Refusal(relname, ".type/.size of %s, which is not a table of this file" % n)
        # the first line after '.section .rodata' is '.p2align n' and there is no other (the
        # reader reads the file once; a second alignment's bytes would depend on where the file lands)
        rod = [L for L in lines if L.section == "rodata"]
        aligns = [L for L in lines if L.kind == "directive" and L.directive == "p2align"]
        if not rod or rod[0].kind != "directive" or rod[0].directive != "p2align" or len(aligns) != 1:
            raise Refusal(relname, "a tables-only file's first line after '.section .rodata' is '.p2align n', and "
                          "it has no other '.p2align'")
        head["function"] = []
        return lines, head, functions, tables
    for k in ("function",):
        if not head[k]:
            raise Refusal(relname + ":1", "the head line '# @%s ...' is missing" % k)
    declared = head_functions(head)
    for f in declared:
        if f not in functions:
            raise Refusal(relname, "'# @function %s' but no label %s: in .text" % (f, f))
    for f in functions:
        if f not in declared:
            raise Refusal(relname, "function %s is not listed in '# @function'" % f)
        if typed.get(f) != "function" or f not in sized:
            raise Refusal(relname, "function %s needs '.type %s, @function' and '.size %s, .-%s'" % (f, f, f, f))
    for t in tables:
        if t not in sized:
            raise Refusal(relname, "table %s needs '.size %s, .-%s'" % (t, t, t))
        # the reader's label check: <fn>__<what> of a function of this file, or .type @object
        if typed.get(t) != "object" and not any(t.startswith(f + "__") for f in functions):
            raise Refusal(relname, "table %s is neither '<function of this file>__<what>' nor declared "
                          "'.type %s, @object'" % (t, t))
    for n in list(typed) + list(sized):
        if n not in functions and n not in tables:
            raise Refusal(relname, ".type/.size of %s, which is not a function or table of this file" % n)
    if not any(L.kind == "instr" for L in lines):
        raise Refusal(relname, "no instruction")
    head["function"] = declared
    return lines, head, functions, tables


def head_functions(head):
    out = []
    for h in head["function"]:
        out += h.split()
    return out


def imm_ok(mn, v, ops_n):
    """The immediate ranges of the written text."""
    if mn == "movabsq":
        return -(1 << 63) <= v < (1 << 64)
    w = operand_width(mn)
    if SHIFT_OPS.match(mn):
        return w is not None and 0 <= v < w
    if w is None:
        return -(1 << 31) <= v < (1 << 32)
    if w == 64:
        return -(1 << 31) <= v < (1 << 31)
    return -(1 << (w - 1)) <= v < (1 << w)


def check_instr_syntax(L):
    mn = L.mn
    where = L.where()
    if mn in NEVER or (L.prefix and L.prefix in NEVER):
        raise Refusal(where, "'%s' is on the never list" % mn)
    if mn.startswith("j") and mn[1:] in CC_ALIASES or mn.startswith("set") and mn[3:] in CC_ALIASES:
        raise Refusal(where, "condition code spelled '%s': write objdump's form" % mn)
    m = re.match(r"^cmov([a-z]+)([wlq])$", mn)
    if m and m.group(1) in CC_ALIASES:
        raise Refusal(where, "condition code spelled '%s': write objdump's form" % mn)
    if mn in ("nopl", "nopw", "nopq") or (mn == "nop" and L.ops):
        raise Refusal(where, "nop only in its one-byte form ('nop')")
    for op in L.ops:
        if SYSTEM_REG.search(op):
            raise Refusal(where, "operand '%s' names a segment, control, debug, x87, MMX or mask register" % op)
        p = parse_operand(op)
        if p[0] == "indirect":
            raise Refusal(where, "indirect branch or call '%s' is not allowed" % op)
        if p[0] == "reg" and p[1] not in REGKIND:
            raise Refusal(where, "unknown register '%s'" % op)
        if p[0] == "reg" and REGKIND[p[1]] == "r8h":
            raise Refusal(where, "the high byte registers ah, bh, ch, dh are not allowed")
        if p[0] == "reg" and p[1] == "rip":
            raise Refusal(where, "%rip as a plain operand")
        if p[0] == "imm":
            if p[1] is None:
                raise Refusal(where, "immediate '%s' is not an integer literal in the allowed form" % op)
            if not imm_ok(mn, p[1], len(L.ops)):
                raise Refusal(where, "immediate %s out of range for %s" % (op, mn))
            if SHIFT_OPS.match(mn) and p[1] == 1 and len(L.ops) == 2:
                raise Refusal(where, "a shift by one is written without a count, as objdump prints it ('%s %s')"
                              % (mn, L.ops[1]))
        if p[0] == "other":
            raise Refusal(where, "operand '%s' is not in the allowed syntax" % op)
        if p[0] == "addr":
            raise Refusal(where, "absolute address '%s' is not allowed" % op)
        if p[0] == "mem":
            _t, disp, base, index, scale = p
            if base is not None and base.startswith("?"):
                raise Refusal(where, "memory operand '%s' is not in the allowed syntax" % op)
            if base is not None and base != "rip" and REGKIND.get(base) != "r64":
                raise Refusal(where, "address register %%%s is not a 64-bit register" % base)
            if index is not None and REGKIND.get(index) != "r64" or index == "rsp":
                raise Refusal(where, "index register in '%s' is not a 64-bit register (or is %%rsp)" % op)
            if isinstance(disp, str):
                if base != "rip" or index is not None:
                    raise Refusal(where, "a label may stand only as '<table>(%%rip)' (got '%s')" % op)
            elif base == "rip":
                raise Refusal(where, "a numeric displacement on %%rip is not allowed: name the table ('%s')" % op)
            if base is None and index is None:
                raise Refusal(where, "memory operand without a register")
            if base is None and scale == 1:
                raise Refusal(where, "'d(,%%i)' needs a scale 2, 4 or 8 ('%s')" % op)
            if isinstance(disp, int) and not (-(1 << 31) <= disp < (1 << 31)):
                raise Refusal(where, "displacement out of the signed 32-bit range ('%s')" % op)
        if p[0] == "label" and not (mn in JCC or mn in ("jmp", "callq")):
            raise Refusal(where, "a bare label is an operand of jcc, jmp and callq only ('%s')" % op)
    if mn in JCC or mn in ("jmp", "callq"):
        if len(L.ops) != 1 or parse_operand(L.ops[0])[0] != "label":
            raise Refusal(where, "%s takes one label" % mn)
    if L.prefix and L.prefix.startswith("rep") and mn[:3] in ("bsf", "bsr"):
        raise Refusal(where, "'%s %s' is the encoding of %s: write %s%s (objdump's spelling)"
                      % (L.prefix, mn, {"bsf": "tzcnt", "bsr": "lzcnt"}[mn[:3]],
                         {"bsf": "tzcnt", "bsr": "lzcnt"}[mn[:3]], mn[3:]))
    if L.prefix and not (STRING_OPS.match(mn) or L.prefix == "lock"):
        raise Refusal(where, "prefix '%s' only before a string instruction" % L.prefix)
