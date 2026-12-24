"""mkbin.py: the binary maker. Written text (x86-64 AT&T assembly, *.s files) and the harness
(a folder with link.ld and C and assembly sources) to a written binary, with every check of the maker.

Written against the behaviour of GNU as and ld 2.41 and llvm-objdump 15.
A tool, not part of any binary; nothing it says is proved. The proofs never rest on it.

usage: make_binary <written .s ...> -o <out.elf> [--harness DIR] [--entry SYM] [--allowed TSV]
                   [--provisional] [--needs-instruction]
       make_binary --forms <written .s ...>          the instruction forms of the text, one per line
       make_binary --check <written .s ...>          the syntax and form checks only, no binary
"""
import argparse
import hashlib
import os
import re
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import asmtext  # noqa: E402
from asmtext import Refusal  # noqa: E402
import elf64  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.abspath(os.path.join(HERE, ".."))          # checker/
DEFAULT_HARNESS = os.path.join(WORK, "harness")
DEFAULT_ALLOWED = os.path.normpath(os.path.join(WORK, "..", "Doppio", "AsmReader", "allowed-instructions.tsv"))

AS = ["as", "--64", "--fatal-warnings", "-mx86-used-note=no", "-mrelax-relocations=no"]
HARNESS_CFLAGS = ["-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie", "-fno-pic",
                  "-fno-asynchronous-unwind-tables", "-fno-builtin", "-fno-exceptions"]
LD = ["ld", "-static", "-nostdlib", "--build-id=none", "-z", "noexecstack", "-z", "norelro"]
OBJDUMP = ["llvm-objdump", "-d", "--no-leading-addr", "--print-imm-hex=false"]

TEXT_SEC, RO_SEC = ".hand.text", ".hand.rodata"


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def run(cmd, cwd=None, log=None):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if log is not None:
        log.append(" ".join(cmd))
    return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")


def tool_versions():
    out = {}
    for name, cmd in (("as", ["as", "--version"]), ("ld", ["ld", "--version"]), ("gcc", ["gcc", "--version"]),
                      ("llvm-objdump", ["llvm-objdump", "--version"])):
        try:
            rc, o, e = run(cmd)
        except FileNotFoundError:
            # a harness of assembly files alone is made without gcc
            out[name] = "not on PATH"
            continue
        lines = [l for l in (o or e).splitlines() if l.strip()]
        out[name] = (lines[1] if name == "llvm-objdump" and len(lines) > 1 else lines[0]).strip() if lines else "?"
    return out


# ---------------------------------------------------------------------------------------------- allowed list

def load_allowed(path):
    """{(mnemonic, operands): state} from the allowed list (TAB-separated; the first three columns are mnemonic,
    operands, state; '#' lines and a header line starting with 'mnemonic' ignored)."""
    table = {}
    with open(path) as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line.strip() or line.startswith("#") or line.lower().startswith("mnemonic\t"):
                continue
            cols = line.split("\t")
            if len(cols) < 3:
                continue
            table[(cols[0].strip(), cols[1].strip().replace(" ", ""))] = cols[2].strip()
            if len(cols) >= 8:     # v2: column 8 'feature', the processor feature beyond baseline x86-64 ('-' none)
                FEATURES[(cols[0].strip(), cols[1].strip().replace(" ", ""))] = cols[7].strip()
    return table


FEATURES = {}


# ---------------------------------------------------------------------------------------------- read-back

# "addr: bytes<TAB>text": the bytes are separated by blanks, the text starts after the first tab that follows
# them (for a 10-byte encoding llvm-objdump puts the tab right after the last byte)
OBJ_LINE = re.compile(r"^\s*([0-9a-f]+):[ \t]((?:[ \t]*[0-9a-f]{2}(?=[ \t]|$))+)[ \t]*(?:\t(.*))?$")


def disassemble(path, section):
    """[(addr, bytes, text)] of llvm-objdump's AT&T printing of one section of a linked file."""
    rc, out, err = run(["llvm-objdump", "-d", "--section=" + section, path])
    if rc != 0:
        raise Refusal(path, "llvm-objdump failed: " + err.strip())
    res = []
    for line in out.splitlines():
        m = OBJ_LINE.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        bs = bytes(int(x, 16) for x in m.group(2).split())
        res.append([addr, bs, (m.group(3) or "").strip()])
    # llvm-objdump puts long encodings on one line; join continuation lines without text (none expected)
    merged = []
    for a, b, t in res:
        if not t and merged and merged[-1][0] + len(merged[-1][1]) == a:
            merged[-1][1] += b
        else:
            merged.append([a, b, t])
    return merged


def split_objdump(text):
    """'rep\t\tstosq\t%rax, %es:(%rdi)' -> (prefix, mnemonic, [operands], comment-target)"""
    comment = None
    if "#" in text:
        text, comment = text.split("#", 1)
    toks = text.replace("\t", " ").split(None, 1)
    prefix = None
    if toks and toks[0] in ("rep", "repne", "repe", "lock"):
        prefix = toks[0]
        toks = toks[1].split(None, 1) if len(toks) > 1 else []
    mn = toks[0] if toks else ""
    ops = asmtext.split_operands(toks[1]) if len(toks) > 1 else []
    return prefix, mn, ops, comment


TARGET_RE = re.compile(r"^(0x[0-9a-f]+)(?:\s*<[^>]*>)?$")


def same_value(a, b, width):
    w = width or 64
    return (a - b) % (1 << w) == 0


def compare_operand(src, rb, width, insn_end, symaddr, L):
    """True if the written operand `src` and the read-back operand `rb` are the same operand."""
    ps = asmtext.parse_operand(src)
    if ps[0] == "label":
        m = TARGET_RE.match(rb.strip())
        if not m:
            return False, "read back '%s' is not a direct target" % rb
        if ps[1] not in symaddr:
            return False, "label %s is not a symbol of the written code" % ps[1]
        return int(m.group(1), 16) == symaddr[ps[1]], "target"
    pr = asmtext.parse_operand(rb)
    if ps[0] == "reg":
        return pr == ps, "register"
    if ps[0] == "imm":
        return pr[0] == "imm" and pr[1] is not None and same_value(ps[1], pr[1], width), "immediate"
    if ps[0] == "mem":
        if pr[0] != "mem":
            return False, "memory"
        _t, sd, sb, si, ss = ps
        _t, rd, rbase, ri, rs = pr
        if sb == "rip":
            if rbase != "rip" or not isinstance(rd, int):
                return False, "rip"
            target = insn_end + rd
            if isinstance(sd, str):
                if sd not in symaddr:
                    return False, "table %s is not a symbol of the written code" % sd
                return target == symaddr[sd], "rip-target"
            return False, "rip with a number"
        return (sb, si, ss if si else 1) == (rbase, ri, rs if ri else 1) and same_value(sd, rd, 64), "memory"
    return src.strip() == rb.strip(), "text"


# ---------------------------------------------------------------------------------------------- the make

class Maker:
    def __init__(self, args):
        self.args = args
        self.cmds = []
        self.notes = []
        self.verdict = None
        self.made = None
        self.variant_files = []

    # 1. read every file once, into the output folder
    def read_sources(self, paths, srcdir):
        self.sources = []
        seen = set()
        for p in paths:
            ap = os.path.abspath(p)
            data = open(ap, "rb").read()
            rel = os.path.relpath(ap, os.path.join(WORK, "hand", "src"))
            if rel.startswith(".."):
                rel = os.path.basename(ap)
            stem = os.path.splitext(os.path.basename(ap))[0]
            if not re.match(r"^[a-z0-9_]+$", stem) or not ap.endswith(".s"):
                raise Refusal(rel, "file name must be <stem>.s with the stem [a-z0-9_]+")
            if stem in seen:
                raise Refusal(rel, "two written files with the stem %s" % stem)
            seen.add(stem)
            if srcdir:
                cp = os.path.join(srcdir, os.path.basename(ap))
                with open(cp, "wb") as f:
                    f.write(data)
            else:
                cp = ap
            self.sources.append(dict(path=ap, rel=rel, stem=stem, copy=cp, data=data, sha=sha256(data)))
        # the text set: sha256sum-style MANIFEST in link order
        self.manifest = "".join("%s  %s\n" % (s["sha"], s["rel"]) for s in self.sources)
        self.text_sha = sha256(self.manifest.encode())

    # 1b. a source made from a template: the text <stem>.s must equal what subst.py prints for the template
    #     tmpl/<stem>.s.in and the layout table R0.tsv, byte for byte
    def check_templates(self):
        self.templates = []
        self.variant_files = []
        if self.args.twin_of or self.args.no_template_check:
            return
        tdir = os.path.join(HERE, "layout", "tmpl")
        subst = os.path.join(HERE, "subst.py")
        table = os.path.join(HERE, "layout", "R0.tsv")
        topt = []
        if self.args.layout_from:     # the table and templates an earlier make kept (<made>/layout/)
            tdir = os.path.join(self.args.layout_from, "tmpl")
            table = os.path.join(self.args.layout_from, "R0.tsv")
            topt = ["--table", table]
        for s in self.sources:
            t = os.path.join(tdir, s["stem"] + ".s.in")
            if not os.path.exists(t):
                continue
            if not os.path.exists(subst):
                raise Refusal(s["rel"], "a template %s exists but no %s" % (t, subst))
            rc, out, err = run(["python3", "-I", "-B", subst, "--print"] + topt + [t], log=self.cmds)
            if rc != 0:
                raise Refusal(s["rel"], "subst.py refused the template: " + err.strip())
            if out.encode() != s["data"]:
                raise Refusal(s["rel"], "the text is not subst(%s, the layout table) byte for byte"
                              % os.path.relpath(t, WORK))
            self.templates.append((s["rel"], os.path.relpath(t, WORK), sha256(open(t, "rb").read()),
                                   sha256(open(table, "rb").read()) if os.path.exists(table) else "-",
                                   sha256(open(subst, "rb").read())))
            # keep the template and the table this text was checked against (a variant of this binary can be
            # made from them later)
            if self.made:
                ld = os.path.join(self.made, "layout", "tmpl")
                os.makedirs(ld, exist_ok=True)
                shutil.copyfile(t, os.path.join(ld, os.path.basename(t)))
                if os.path.exists(table) and not os.path.exists(os.path.join(self.made, "layout", "R0.tsv")):
                    shutil.copyfile(table, os.path.join(self.made, "layout", "R0.tsv"))
            if self.args.layout_set:
                cmd = ["python3", "-I", "-B", subst, "--print"] + topt
                for kv in self.args.layout_set:
                    cmd += ["--set", kv]
                rc, vout, err = run(cmd + [t], log=self.cmds)
                if rc != 0:
                    raise Refusal(s["rel"], "subst.py refused the variant: " + err.strip())
                if vout.encode() != s["data"]:
                    s["data"] = vout.encode()
                    s["sha"] = sha256(s["data"])
                    with open(s["copy"], "wb") as f:
                        f.write(s["data"])
                    self.variant_files.append(s["rel"])
        if self.args.layout_set:
            if not self.templates:
                raise Refusal("(text)", "--layout-set, but no file of the text is made from a template")
            self.manifest = "".join("%s  %s\n" % (x["sha"], x["rel"]) for x in self.sources)
            self.text_sha = sha256(self.manifest.encode())

    def check_twin(self, mine, orig):
        def secs(p):
            e = elf64.Elf(open(p, "rb").read(), symbols=False)
            res = []
            for name in (TEXT_SEC, RO_SEC):
                sec = e.section(name)
                res.append((name, sec.addr, sec.size, e.bytes_of(sec)) if sec is not None else (name, None, 0, b""))
            return res
        if not os.path.exists(orig):
            raise Refusal(orig, "the binary to be twinned does not exist")
        a, b = secs(mine), secs(orig)
        for x, y in zip(a, b):
            if x != y:
                raise Refusal(mine, "twin: %s differs from %s's (at %s size %d; there at %s size %d)" % (
                    x[0], orig, hex(x[1]) if x[1] is not None else "-", x[2],
                    hex(y[1]) if y[1] is not None else "-", y[2]))
        self.twin_note = "TWIN of %s (sha256 %s): .hand.text and .hand.rodata equal byte for byte" % (
            orig, sha256(open(orig, "rb").read()))

    # 2. syntax
    def parse(self):
        self.all_labels = {}
        self.externs = {}       # --open: callq targets outside the set (name -> first place)
        self.functions, self.tables = {}, {}
        for s in self.sources:
            try:
                text = s["data"].decode("ascii")
            except UnicodeDecodeError:
                raise Refusal(s["rel"], "the text is not ASCII")
            lines, head, fns, tabs = asmtext.parse_file(s["path"], s["rel"], text)
            s.update(lines=lines, head=head, fns=fns, tabs=tabs)
            for L in lines:
                for lab in L.labels:
                    if lab in self.all_labels:
                        raise Refusal(L.where(), "label %s also defined at %s (labels are unique over all written "
                                      "files)" % (lab, self.all_labels[lab]))
                    self.all_labels[lab] = L.where()
            for f in fns:
                self.functions[f] = s["rel"]
            for t in tabs:
                self.tables[t] = s["rel"]
        # a tables-only file is the LAST file of the MANIFEST that has a table part; files after it have code only
        # (the form in which Lean reads the file once). Refused for every text.
        seen_tables_only = None
        for s in self.sources:
            if seen_tables_only and any(L.section == "rodata" or (L.kind == "directive" and L.directive == "section")
                                        for L in s["lines"]):
                raise Refusal(s["rel"], "a file with a table part after the tables-only file %s: the tables-only file "
                              "is the last file with a table part; files after it have code only" % seen_tables_only)
            if s["head"].get("tables"):
                seen_tables_only = s["rel"]
        # branch / call / rip targets named in the text must be written labels
        for s in self.sources:
            for L in s["lines"]:
                if L.kind != "instr":
                    continue
                for op in L.ops:
                    p = asmtext.parse_operand(op)
                    if p[0] == "label":
                        if p[1] not in self.all_labels and getattr(self.args, "open", False) and \
                                (L.mn in ("callq", "jmp") or L.mn in asmtext.JCC):
                            # an OPEN set: a call or a tail jump to a FUNCTION outside it;
                            # a local label (with '__') never lies outside
                            if "__" in p[1]:
                                raise Refusal(L.where(), "target %s: a local label (with '__') outside the set; only "
                                              "function names may be outside an open set" % p[1])
                            self.externs.setdefault(p[1], L.where())
                            continue
                        if p[1] not in self.all_labels:
                            raise Refusal(L.where(), "target %s is not a label of the written text (closed code)"
                                          % p[1])
                        if L.mn == "callq" and p[1] not in self.functions:
                            raise Refusal(L.where(), "callq %s: a call goes to the start of a written function"
                                          % p[1])
                        if p[1] in self.tables:
                            raise Refusal(L.where(), "branch to the table %s" % p[1])
                    if p[0] == "mem" and isinstance(p[1], str):
                        if p[1] not in self.tables:
                            raise Refusal(L.where(), "%s(%%rip) must name a table of a written .rodata" % p[1])

    # 3. forms against the allowed list
    def check_forms(self):
        self.forms = {}
        for s in self.sources:
            for L in s["lines"]:
                if L.kind == "instr":
                    key = asmtext.form_key(L.prefix, L.mn, L.ops)
                    self.forms.setdefault(key, []).append(L.where())
        self.allowed_state = "PROVISIONAL (no allowed list read; forms not checked)"
        self.allowed_sha = None
        self.needs = []
        if self.args.twin_of:
            self.allowed_state = ("TWIN of %s: the forms (and templates) were checked when it was made; its written "
                                  "sections are compared byte for byte" % self.args.twin_of)
            self.allowed_sha = "twin"
            return
        path = self.args.allowed or DEFAULT_ALLOWED
        if self.args.provisional and not self.args.allowed:
            return
        if not os.path.exists(path):
            raise Refusal(path, "allowed list not found (name one with --allowed, or give --provisional to go "
                                "on without the check of the instruction forms)")
        data = open(path, "rb").read()
        self.allowed_sha = sha256(data)
        table = load_allowed(path)
        self.allowed_state = "checked against %s (sha256 %s)" % (os.path.relpath(path, WORK), self.allowed_sha)
        for key, wheres in sorted(self.forms.items()):
            st = table.get(key)
            if st == "allowed":
                continue
            if st == "meaning-not-stepped" and self.args.provisional:
                self.notes.append("form %s %s is meaning-not-stepped (allowed under --provisional): %s"
                                  % (key[0], key[1], wheres[0]))
                continue
            if self.args.needs_instruction and st != "never":
                self.needs.append((key, st, wheres))
                continue
            raise Refusal(wheres[0], "instruction form '%s %s' is %s in the allowed list (%d uses)"
                          % (key[0], key[1], st or "not listed", len(wheres)))

    # 4. assemble the text set as ONE unit: the files unchanged, concatenated in MANIFEST order,
    #    and check the object
    def assemble(self, objdir, made):
        unit = b"".join(s["data"] for s in self.sources)
        self.unit_path = os.path.join(made, "unit.s")
        with open(self.unit_path, "wb") as f:
            f.write(unit)
        self.unit_sha = sha256(unit)
        o = os.path.join(objdir, "W_text.o")
        rc, out, err = run(AS + ["--MD", os.path.join(objdir, "W_text.d"), "-o", o, self.unit_path], log=self.cmds)
        if rc != 0 or err.strip():
            msg = (err.strip() or out.strip())
            # map unit line numbers back to files
            def back(mm):
                n = int(mm.group(1))
                for s in self.sources:
                    k = s["data"].count(b"\n")
                    if n <= k:
                        return "%s:%d:" % (s["rel"], n)
                    n -= k
                return mm.group(0)
            msg = re.sub(r"unit\.s:(\d+):", back, msg)
            raise Refusal("as", ("as failed: " if rc else "as warned: ") + msg)
        self.unit = dict(rel="unit.s (the text set)", obj=o, elf=elf64.Elf(open(o, "rb").read()))
        self.check_object(self.unit)
        self.objs = [o]

    def check_object(self, s):
        e = s["elf"]
        rel = s["rel"]
        ok_empty = {".data", ".bss", ".note.GNU-stack"}
        for sec in e.sections:
            if sec.index == 0 or sec.type in (elf64.SHT_SYMTAB, elf64.SHT_STRTAB):
                continue
            if sec.name in (".text", ".rodata"):
                if sec.flags & elf64.SHF_WRITE:
                    raise Refusal(rel, "section %s is writable" % sec.name)
                if sec.name == ".text" and sec.align > 1:
                    raise Refusal(rel, "code alignment %d (no alignment in code)" % sec.align)
                continue
            if sec.name == ".rela.text":
                continue
            if sec.name in ok_empty and sec.size == 0:
                continue
            if sec.name == ".rela.rodata":
                raise Refusal(rel, "relocations in .rodata (no address tables)")
            raise Refusal(rel, "section %s (size %d, flags %#x) is not allowed in written code: writable data "
                          "or another section" % (sec.name, sec.size, sec.flags))
        text = e.section(".text")
        defined = {y.name for y in e.symbols if y.shndx != elf64.SHN_UNDEF and y.name}
        for y in e.symbols:
            if y.shndx == elf64.SHN_ABS and y.type not in ("FILE",):
                raise Refusal(rel, "absolute symbol %s (no .equ/.set)" % y.name)
            if y.shndx == elf64.SHN_UNDEF and y.name:
                if y.name not in self.functions and y.name not in self.tables:
                    raise Refusal(rel, "undefined symbol %s is not defined by a written file" % y.name)
            if y.bind == "WEAK":
                raise Refusal(rel, "weak symbol %s" % y.name)
        s["relocs"] = []
        if text is not None:
            for (off, typ, sym, add) in e.relocations(text):
                tname = elf64.R_X86_64.get(typ, str(typ))
                if tname not in ("PC32", "PLT32"):
                    raise Refusal(rel, "relocation R_X86_64_%s at .text+%#x (only PC-relative)" % (tname, off))
                if sym.type == "SECTION":
                    target_sec = e.sections[sym.shndx].name
                    if target_sec not in (".text", ".rodata"):
                        raise Refusal(rel, "relocation against section %s" % target_sec)
                    s["relocs"].append((off, tname, ("SECTION", target_sec), add))
                else:
                    if sym.name not in defined and sym.name not in self.functions and sym.name not in self.tables:
                        raise Refusal(rel, "relocation against %s, which no written file defines" % sym.name)
                    s["relocs"].append((off, tname, ("SYM", sym.name), add))

    # 5. the harness
    def build_harness(self, objdir, hdir):
        self.hobjs = []
        self.hfiles = []
        self.hextra = set()
        flags_file = os.path.join(hdir, "BUILD-FLAGS")
        cflags = HARNESS_CFLAGS
        if os.path.exists(flags_file):
            cflags = open(flags_file).read().split()
        for dirpath, dirnames, filenames in sorted(os.walk(hdir)):
            dirnames.sort()
            for fn in sorted(filenames):
                p = os.path.join(dirpath, fn)
                self.hfiles.append((os.path.relpath(p, hdir), sha256(open(p, "rb").read())))
        holds = os.path.join(hdir, "TEXT-HOLDS-PINS")
        if os.path.exists(holds):
            # the harness hands no pin buffer (rdx = rcx = 0), so a text that took its pins from rdx/rcx would run
            # on no pins: refused here. The file names the table(s) a text that holds its pin data defines; the
            # harness's C code names none.
            for t in open(holds).read().split():
                if t not in self.tables:
                    raise Refusal(os.path.relpath(holds, os.path.dirname(WORK)),
                                  "this harness hands no pin buffer and the text defines no table %s" % t)
        for name in sorted(os.listdir(hdir)):
            p = os.path.join(hdir, name)
            if not os.path.isfile(p):
                continue
            stem, ext = os.path.splitext(name)
            if ext not in (".c", ".S", ".s"):
                continue
            o = os.path.join(objdir, "H_%s.o" % stem)
            if ext == ".s":
                # an assembly file of the harness: GNU as alone, with the flags of the written files; no gcc
                rc, out, err = run(AS + ["-o", o, p], log=self.cmds)
                if rc != 0:
                    raise Refusal(name, "harness assembly failed: " + err.strip())
                self.hobjs.append(o)
                continue
            dep = os.path.join(objdir, "H_%s.d" % stem)
            cmd = ["gcc"] + cflags + ["-I", hdir, "-Wa,-I" + hdir, "-Wa,--MD," + dep + ".as", "-MD", "-MF", dep,
                                      "-c", "-o", o, p]
            rc, out, err = run(cmd, log=self.cmds)
            if rc != 0:
                raise Refusal(name, "harness compile failed: " + err.strip())
            self.hobjs.append(o)
            # every file the harness compile read (C includes and .incbin), outside the harness folder too
            for d in (dep, dep + ".as"):
                if os.path.exists(d):
                    txt = open(d).read().replace("\\\n", " ")
                    for tok in txt.split(":", 1)[-1].split():
                        tp = os.path.abspath(os.path.join(hdir, tok)) if not os.path.isabs(tok) else tok
                        if os.path.isfile(tp) and not tp.startswith(os.path.abspath(hdir) + os.sep) \
                                and not tp.startswith("/usr/"):
                            self.hextra.add(tp)
        if self.args.rig:
            rdir = os.path.join(WORK, "tools", "rig")
            for name in sorted(os.listdir(rdir)):
                p = os.path.join(rdir, name)
                stem, ext = os.path.splitext(name)
                if not os.path.isfile(p) or ext not in (".c", ".S"):
                    continue
                self.hfiles.append(("(rig) " + os.path.relpath(p, WORK), sha256(open(p, "rb").read())))
                o = os.path.join(objdir, "H_rig_%s.o" % stem)
                cmd = ["gcc"] + cflags + ["-I", hdir, "-c", "-o", o, p]
                rc, out, err = run(cmd, log=self.cmds)
                if rc != 0:
                    raise Refusal(name, "rig compile failed: " + err.strip())
                self.hobjs.append(o)
        if not os.path.exists(os.path.join(hdir, "link.ld")):
            raise Refusal(hdir, "no link.ld in the harness folder")
        self.link_ld = os.path.join(hdir, "link.ld")

    # 6. link
    def link(self, out, mapfile):
        cmd = LD + ["-T", self.link_ld, "-Map", mapfile, "-o", out] + self.hobjs + self.objs
        rc, o, err = run(cmd, log=self.cmds)
        if rc != 0:
            raise Refusal(out, "ld failed: " + err.strip())
        if err.strip():
            self.notes.append("ld said: " + err.strip().replace("\n", " | "))

    # 7. checks on the linked file
    def check_pin_data(self, out):
        """A text that holds con-leche's pin data. For every row of PIN-DATA.tsv (beside this
        file) whose table the text defines, the bytes [table, + the .quad at length_table) of the LINKED binary
        must be exactly the row's bytes (length and sha256), else the make is refused. An extra check, outside the
        theorems (the proof ties the text's bytes to con-leche's pin list); a planted pin byte is caught here at
        the latest. --no-pin-data-check (a TEST AID, for planted controls) skips it; MADE.md says so."""
        self.pin_data_notes = []
        rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, "PIN-DATA.tsv"))][1:]
        e = self.final
        ro = e.section(RO_SEC)
        for t, lt, n, want, _what in rows:
            if t not in self.tables:
                continue
            if self.args.no_pin_data_check:
                self.pin_data_notes.append("PIN DATA NOT CHECKED (--no-pin-data-check): %s; a test text" % t)
                continue
            if lt not in self.tables:
                raise Refusal(self.tables[t], "the text defines the pin table %s but not its length table %s" % (t, lt))
            data = e.bytes_of(ro)

            def at(addr, k):
                off = addr - ro.addr
                if off < 0 or off + k > len(data):
                    raise Refusal(self.tables[t], "pin data outside %s" % RO_SEC)
                return data[off:off + k]
            ln = int.from_bytes(at(self.symaddr[lt], 8), "little")
            if ln != int(n) or self.symsize.get(t, 0) < ln:
                raise Refusal(self.tables[t], "the pin data's length %s = %d (table %s of %d bytes); PIN-DATA.tsv says %s"
                              % (lt, ln, t, self.symsize.get(t, 0), n))
            got = sha256(at(self.symaddr[t], ln))
            if got != want:
                raise Refusal(self.tables[t], "the pin data %s in the linked binary have sha256 %s, not con-leche's %s "
                              "(PIN-DATA.tsv)" % (t, got, want))
            self.pin_data_notes.append("pin data: %s, %d bytes at %#x, sha256 %s = PIN-DATA.tsv (%s)" % (
                t, ln, self.symaddr[t], got, _what.split(":")[0]))

    def check_linked(self, out):
        data = open(out, "rb").read()
        e = elf64.Elf(data)
        self.final = e
        if e.e_type != 2:
            raise Refusal(out, "not ET_EXEC")
        for g in e.segments:
            if g["type"] in (elf64.PT_DYNAMIC, elf64.PT_INTERP):
                raise Refusal(out, "PT_DYNAMIC or PT_INTERP")
        for sec in e.sections:
            if sec.type in (elf64.SHT_DYNAMIC, elf64.SHT_DYNSYM, elf64.SHT_RELA, elf64.SHT_REL):
                raise Refusal(out, "section %s (dynamic or relocations) in the binary" % sec.name)
        # symbols: every written name exactly once in the whole table
        count = {}
        for y in e.symbols:
            if y.name:
                count[y.name] = count.get(y.name, 0) + 1
        for name in list(self.all_labels):
            if count.get(name, 0) != 1:
                raise Refusal(out, "written name %s occurs %d times in the binary's symbol table"
                              % (name, count.get(name, 0)))
        self.symaddr = {y.name: y.value for y in e.symbols if y.name in self.all_labels}
        self.symsize = {y.name: y.size for y in e.symbols if y.name in self.all_labels}
        ht = e.section(TEXT_SEC)
        if ht is None or ht.size == 0:
            raise Refusal(out, "no %s section" % TEXT_SEC)
        hr = e.section(RO_SEC)
        if hr is not None and hr.size == 0:
            hr = None
        self.ranges = []
        for sec, want in ((ht, elf64.PF_R | elf64.PF_X), (hr, elf64.PF_R)):
            if sec is None:
                continue
            if sec.flags & elf64.SHF_WRITE:
                raise Refusal(out, "%s is writable" % sec.name)
            segs = e.segment_of(sec.addr, sec.size)
            if len(segs) != 1:
                raise Refusal(out, "%s lies in %d PT_LOAD segments" % (sec.name, len(segs)))
            g = segs[0]
            if g["flags"] != want:
                raise Refusal(out, "%s's segment has flags %#x, not %#x" % (sec.name, g["flags"], want))
            for other in e.sections:
                if other is sec or not (other.flags & elf64.SHF_ALLOC) or other.size == 0:
                    continue
                if other.addr < g["vaddr"] + g["memsz"] and g["vaddr"] < other.addr + other.size:
                    raise Refusal(out, "section %s shares the segment of %s" % (other.name, sec.name))
            for other in e.segments:
                if other is not g and other["type"] == elf64.PT_LOAD and other["memsz"] and \
                        other["vaddr"] < sec.addr + sec.size and sec.addr < other["vaddr"] + other["memsz"]:
                    raise Refusal(out, "another segment overlaps %s" % sec.name)
            self.ranges.append((sec.name, sec.addr, sec.offset, sec.size, sha256(e.bytes_of(sec))))
        # placement of the unit's sections; bytes = object bytes with relocations applied by the maker
        tbytes = e.bytes_of(ht)
        rbytes = e.bytes_of(hr) if hr else b""
        u = self.unit
        oe = u["elf"]
        place = {}
        for secname, final in ((".text", ht), (".rodata", hr)):
            osec = oe.section(secname)
            if osec is None or osec.size == 0:
                continue
            if final is None:
                raise Refusal(out, "the text has %s but the binary has no %s" % (secname, RO_SEC))
            anchors = [y for y in oe.symbols if y.shndx == osec.index and y.name in self.symaddr]
            if not anchors:
                raise Refusal(u["rel"], "no named symbol in %s" % secname)
            bases = {self.symaddr[y.name] - y.value for y in anchors}
            if len(bases) != 1:
                raise Refusal(u["rel"], "the symbols of %s were not placed as one block" % secname)
            place[secname] = bases.pop()
            if place[secname] != final.addr or osec.size != final.size:
                raise Refusal(out, "%s is not exactly the text's %s (at %#x size %d; section at %#x size %d)"
                              % (final.name, secname, place[secname], osec.size, final.addr, final.size))
        u["place"] = place
        for secname, final, fb in ((".text", ht, tbytes), (".rodata", hr, rbytes)):
            if secname not in place:
                continue
            osec = oe.section(secname)
            base = place[secname]
            want = bytearray(oe.bytes_of(osec))
            for (off, tname, (kind, name), add) in (u["relocs"] if secname == ".text" else []):
                S = place.get(name) if kind == "SECTION" else self.symaddr.get(name)
                if S is None:
                    raise Refusal(u["rel"], "relocation target %s not placed" % (name,))
                v = S + add - (base + off)
                if not (-(1 << 31) <= v < (1 << 31)):
                    raise Refusal(u["rel"], "relocation out of range")
                struct.pack_into("<i", want, off, v)
            if bytes(want) != fb:
                diff = next((i for i in range(min(len(want), len(fb))) if want[i] != fb[i]), min(len(want), len(fb)))
                raise Refusal(u["rel"], "the linked bytes of %s differ from the object's with the maker's own "
                              "relocations at +%#x" % (secname, diff))
        self.ht, self.hr = ht, hr
        # functions must lie inside the code; their .size covers them
        for f in self.functions:
            a, z = self.symaddr[f], self.symsize[f]
            if not (ht.addr <= a and a + z <= ht.addr + ht.size) or z == 0:
                raise Refusal(out, "function %s [%#x, +%d) is not inside %s" % (f, a, z, TEXT_SEC))
        for t in self.tables:
            a = self.symaddr[t]
            if hr is None or not (hr.addr <= a < hr.addr + hr.size + 1):
                raise Refusal(out, "table %s is not inside %s" % (t, RO_SEC))
        # the entry
        if self.args.no_entry:
            if self.args.entry in self.functions:
                raise Refusal(out, "--no-entry, but the text has %s" % self.args.entry)
        else:
            if self.args.entry not in self.functions:
                raise Refusal(out, "the entry %s is not a written function" % self.args.entry)
            ent = [y for y in e.symbols if y.name == self.args.entry]
            if ent[0].bind != "GLOBAL":
                raise Refusal(out, "the entry %s is not .globl" % self.args.entry)
        # the harness reaches the written code only through global written functions
        self.harness_refs = set()
        for ho in self.hobjs:
            he = elf64.Elf(open(ho, "rb").read())
            for y in he.symbols:
                if y.name in self.all_labels:
                    if y.shndx != elf64.SHN_UNDEF:
                        raise Refusal(ho, "the harness defines the written name %s" % y.name)
                    self.harness_refs.add(y.name)
            for y in he.symbols:
                pass
        for n in self.harness_refs:
            if n not in self.functions:
                raise Refusal(out, "the harness refers to %s, which is not a written function" % n)

    # 8. the read-back: every written instruction line against the bytes of the linked file
    def readback(self, out):
        dis = disassemble(out, TEXT_SEC)
        byaddr = {a: (b, t) for a, b, t in dis}
        rows = []
        covered = 0
        addr = self.unit["place"][".text"]
        for s in self.sources:
            for L in s["lines"]:
                for lab in L.labels:
                    if L.section == "text" and self.symaddr[lab] != addr:
                        raise Refusal(L.where(), "label %s is at %#x, the text says %#x"
                                      % (lab, self.symaddr[lab], addr))
                if L.kind != "instr":
                    continue
                if addr not in byaddr:
                    raise Refusal(L.where(), "no instruction read back at %#x" % addr)
                bs, text = byaddr[addr]
                if not text or "<unknown>" in text or "(bad)" in text:
                    raise Refusal(L.where(), "the bytes at %#x do not decode" % addr)
                prefix, mn, ops, comment = split_objdump(text)
                ok = (prefix == L.prefix and mn == L.mn)
                why = "mnemonic: written '%s%s', read back '%s%s'" % (
                    (L.prefix + " ") if L.prefix else "", L.mn, (prefix + " ") if prefix else "", mn)
                if ok:
                    if asmtext.STRING_OPS.match(mn) and not L.ops:
                        ops = []
                    if len(ops) != len(L.ops):
                        ok, why = False, "operand count: written %d, read back %d (%s)" % (len(L.ops), len(ops), text)
                    else:
                        width = asmtext.operand_width(mn)

                        def ops_match(rops):
                            for so, ro in zip(L.ops, rops):
                                good, what = compare_operand(so, ro, width, addr + len(bs), self.symaddr, L)
                                if not good:
                                    return False, "operand '%s' read back as '%s' (%s)" % (so, ro, what)
                            return True, ""
                        ok, why = ops_match(ops)
                        # xchg of two registers: GNU as 2.41 puts the
                        # operands into the other ModRM roles than llvm-objdump prints them; the operation swaps
                        # the two registers either way, so the other order is the same instruction. Registers only.
                        if (not ok and re.fullmatch(r"xchg[bwlq]?", mn) and len(ops) == 2 and
                                all(o.startswith("%") for o in L.ops) and all(o.startswith("%") for o in ops)):
                            ok2, _ = ops_match(ops[::-1])
                            if ok2:
                                ok, why = True, ""
                rows.append((addr, bs.hex(), L.file, L.no, L.text.strip(), text, "ok" if ok else "DIFFERS"))
                if not ok:
                    self.readback_rows = rows
                    raise Refusal(L.where(), "read-back: " + why)
                addr += len(bs)
                covered += 1
        end = self.ht.addr + self.ht.size
        if addr != end:
            raise Refusal("unit", "the written lines cover up to %#x but the code ends at %#x (an instruction the "
                          "text does not show)" % (addr, end))
        if covered != len(dis):
            raise Refusal(out, "%d instructions read back, %d written lines" % (len(dis), covered))
        self.readback_rows = rows
        # closed code: every direct target inside the written code, calls at a function start,
        # every rip-relative access inside the written tables
        fstarts = {self.symaddr[f] for f in self.functions}
        t_lo, t_hi = self.ht.addr, self.ht.addr + self.ht.size
        r_lo, r_hi = (self.hr.addr, self.hr.addr + self.hr.size) if self.hr else (0, 0)
        for (addr, bhex, f, no, src, text, v) in rows:
            prefix, mn, ops, comment = split_objdump(text)
            for ro in ops:
                m = TARGET_RE.match(ro.strip())
                if m and (mn in asmtext.JCC or mn in ("jmp", "callq")):
                    tgt = int(m.group(1), 16)
                    if not (t_lo <= tgt < t_hi):
                        raise Refusal("%s:%d" % (f, no), "branch target %#x outside the written code" % tgt)
                    if mn == "callq" and tgt not in fstarts:
                        raise Refusal("%s:%d" % (f, no), "call target %#x is not a written function's start" % tgt)
                p = asmtext.parse_operand(ro)
                if p[0] == "mem" and p[2] == "rip":
                    tgt = addr + len(bytes.fromhex(bhex)) + p[1]
                    if not (r_lo <= tgt < r_hi):
                        raise Refusal("%s:%d" % (f, no), "rip-relative access %#x outside the written tables" % tgt)
                if ro.strip().startswith("*"):
                    raise Refusal("%s:%d" % (f, no), "indirect branch read back")

    def write_records(self, out, made):
        e = self.final
        sha = sha256(open(out, "rb").read())
        self.sha = sha
        with open(os.path.join(made, "MANIFEST"), "w") as f:
            f.write(self.manifest)
        with open(os.path.join(made, "functions.tsv"), "w") as f:
            f.write("name\taddr\tsize\tfile_offset\tbinding\tsource\n")
            for name in sorted(self.functions, key=lambda n: self.symaddr[n]):
                y = [z for z in e.symbols if z.name == name][0]
                f.write("%s\t%#x\t%d\t%#x\t%s\t%s\n" % (name, y.value, y.size,
                                                      self.ht.offset + y.value - self.ht.addr, y.bind,
                                                      self.functions[name]))
        with open(os.path.join(made, "tables.tsv"), "w") as f:
            f.write("name\taddr\tsize\tfile_offset\tbinding\tsource\n")
            for name in sorted(self.tables, key=lambda n: self.symaddr[n]):
                y = [z for z in e.symbols if z.name == name][0]
                f.write("%s\t%#x\t%d\t%#x\t%s\t%s\n" % (name, y.value, y.size,
                                                      self.hr.offset + y.value - self.hr.addr, y.bind,
                                                      self.tables[name]))
        with open(os.path.join(made, "ranges.tsv"), "w") as f:
            f.write("section\tvaddr\tfile_offset\tsize\tsha256\n")
            for r in self.ranges:
                f.write("%s\t%#x\t%#x\t%d\t%s\n" % r)
        with open(os.path.join(made, "readback.tsv"), "w") as f:
            f.write("addr\tbytes\tfile\tline\twritten\tread_back\tverdict\n")
            for r in self.readback_rows:
                f.write("%#x\t%s\t%s\t%d\t%s\t%s\t%s\n" % tuple(
                    re.sub(r"\s+", " ", x) if isinstance(x, str) else x for x in r))
        with open(os.path.join(made, "forms.tsv"), "w") as f:
            f.write("mnemonic\toperands\tuses\tfirst_use\tfeature\n")
            for (mn, kinds), wh in sorted(self.forms.items()):
                f.write("%s\t%s\t%d\t%s\t%s\n" % (mn, kinds, len(wh), wh[0], FEATURES.get((mn, kinds), "?")))
        with open(os.path.join(made, "commands.txt"), "w") as f:
            f.write("\n".join(self.cmds) + "\n")
        hdir = self.hdir
        git_rows = []
        rc, head, _ = run(["git", "-C", WORK, "log", "-1", "--format=%H", "--", os.path.relpath(hdir, WORK)])
        head = head.strip()
        for name, hsha in self.hfiles:
            if name.startswith("(rig) "):
                rc, blob, _ = run(["git", "-C", WORK, "rev-parse", "HEAD:./" + name[6:]])
                rc2, wblob, _ = run(["git", "-C", WORK, "hash-object", os.path.join(WORK, name[6:])])
                git_rows.append((name, hsha, "= commit" if rc == 0 and wblob.strip() == blob.strip() else
                                 ("not in the commit" if rc else "DIFFERS FROM THE COMMIT")))
                continue
            relp = os.path.relpath(os.path.join(hdir, name), WORK)
            if relp.startswith(".."):
                git_rows.append((name, hsha, "outside the maker's tree"))
                continue
            rc, blob, _ = run(["git", "-C", WORK, "rev-parse", "HEAD:./" + relp])
            if rc != 0:
                state = "not in the commit"
            else:
                rc2, wblob, _ = run(["git", "-C", WORK, "hash-object", os.path.join(hdir, name)])
                state = "= commit" if wblob.strip() == blob.strip() else "DIFFERS FROM THE COMMIT"
            git_rows.append((name, hsha, state))
        tv = tool_versions()
        with open(os.path.join(made, "MADE.md"), "w") as f:
            f.write("# MADE: %s\n\n" % os.path.basename(out))
            f.write("- verdict: MADE (every check of the maker passed)%s\n" % (
                "; NEEDS INSTRUCTION" if self.needs else ""))
            f.write("- binary sha256: `%s` (%d bytes)\n" % (sha, os.path.getsize(out)))
            f.write("- text set sha256: `%s` (sha256 of MANIFEST: one line '<sha256>  <path>' per file, in "
                    "link order)\n" % self.text_sha)
            f.write("- allowed list: %s\n" % self.allowed_state)
            feats = sorted({FEATURES.get(k, "?") for k in self.forms} - {"-"})
            f.write("- processor features the text needs beyond baseline x86-64 (the allowed list's column 8): %s\n"
                    % (", ".join(feats) if feats else "none"))
            f.write("- entry: %s\n" % ("NONE (--no-entry: a function-test binary; FILE mode dies)"
                                        if self.args.no_entry else self.args.entry))
            if self.args.layout_set:
                f.write("- LAYOUT VARIANT: %s (files made again from their templates: %s). A TEST AID only: never "
                        "pinned, never counted, never the text of a theorem\n"
                        % (", ".join(self.args.layout_set), ", ".join(self.variant_files) or "none changed"))
            if self.args.no_template_check:
                f.write("- TEMPLATES NOT CHECKED (--no-template-check): a test text (a stub or a planted control), "
                        "never pinned\n")
            for note in getattr(self, "pin_data_notes", []):
                f.write("- %s\n" % note)
            if getattr(self, "twin_note", None):
                f.write("- %s\n" % self.twin_note)
            if self.args.rig:
                f.write("- RIG BUILD: the harness plus the function rig (the .c and .S files of the folder rig beside the maker's folder); a test binary, never a "
                        "binary of record; its written ranges must equal the pinned binary's\n")
            f.write("- harness refers to: %s\n" % (", ".join(sorted(self.harness_refs)) or "-"))
            f.write("\n## Written text (link order)\n\n| file | sha256 | written by | functions |\n|---|---|---|---|\n")
            for s in self.sources:
                f.write("| %s | %s | %s | %s |\n" % (s["rel"], s["sha"], "; ".join(s["head"]["written-by"]),
                                                    " ".join(s["fns"])))
            f.write("\n## Harness sources (%s; last commit touching it: %s)\n\n| file | sha256 | git |\n|---|---|---|\n"
                    % (os.path.relpath(hdir, WORK), head or "none"))
            for r in git_rows:
                f.write("| %s | %s | %s |\n" % r)
            if self.hextra:
                f.write("\nFiles outside the harness folder that the harness compile read:\n\n")
                for tp in sorted(self.hextra):
                    f.write("- %s sha256 %s\n" % (tp, sha256(open(tp, "rb").read())))
            f.write("\n## Written ranges\n\n| section | vaddr | file offset | size | sha256 |\n|---|---|---|---|---|\n")
            for r in self.ranges:
                f.write("| %s | %#x | %#x | %d | %s |\n" % r)
            f.write("\n## Tools\n\n")
            for k, v in tv.items():
                f.write("- %s: %s\n" % (k, v))
            f.write("\n## Commands (also commands.txt)\n\n```\n%s\n```\n" % "\n".join(self.cmds))
            if self.templates:
                f.write("\n## Made from templates (checked: text = subst(template, table))\n\n| file | template | "
                        "template sha256 | R0.tsv sha256 | subst.py sha256 |\n|---|---|---|---|---|\n")
                for r in self.templates:
                    f.write("| %s | %s | %s | %s | %s |\n" % r)
            if self.needs:
                f.write("\n## NEEDS INSTRUCTION (not accepted by the gate or the proof line)\n\n")
                for key, st, wh in self.needs:
                    f.write("- %s %s: %s, %d uses, first %s\n" % (key[0], key[1], st or "not listed", len(wh), wh[0]))
            if self.notes:
                f.write("\n## Notes\n\n" + "".join("- %s\n" % n for n in self.notes))


def main(argv):
    ap = argparse.ArgumentParser(prog="make_binary")
    ap.add_argument("sources", nargs="+")
    ap.add_argument("-o", dest="out")
    ap.add_argument("--harness", default=DEFAULT_HARNESS)
    ap.add_argument("--entry", default="cl_check",
                    help="the written function the harness enters (default cl_check; refused if the text lacks it)")
    ap.add_argument("--no-entry", action="store_true",
                    help="a function-test binary without cl_check (rig mode only; FILE mode dies)")
    ap.add_argument("--allowed", default=None)
    ap.add_argument("--provisional", action="store_true",
                    help="no allowed list needed; forms in state meaning-not-stepped pass, flagged")
    ap.add_argument("--needs-instruction", action="store_true")
    ap.add_argument("--forms", action="store_true")
    ap.add_argument("--rig", action="store_true", help="link the function rig (../rig, relative to the maker's folder) into the harness")
    ap.add_argument("--layout-set", action="append", default=[], metavar="NAME=VALUE",
                    help="a LAYOUT VARIANT (test aid only: never pinned, never counted, never a theorem's text): "
                         "every file made from a template is made again by subst.py --set NAME=VALUE; the output "
                         "name must contain 'variant'")
    ap.add_argument("--layout-from", default=None, metavar="DIR",
                    help="take the templates and R0.tsv from DIR (an earlier make's <made>/layout/ or a pinned text "
                         "folder's layout/) (the make record's command names checker/maker/layout)")
    ap.add_argument("--no-template-check", action="store_true",
                    help="a test text (a stub, a planted control): no file is compared with its template; MADE.md "
                         "says TEMPLATES NOT CHECKED")
    ap.add_argument("--no-pin-data-check", action="store_true",
                    help="TEST AID (planted pin bytes): the pin data are not compared with PIN-DATA.tsv; MADE.md says "
                         "PIN DATA NOT CHECKED")
    ap.add_argument("--twin-of", default=None, metavar="ELF",
                    help="a rig twin of a made or pinned binary from its own text: --rig, the template and form "
                         "checks are the original's, and the written sections must equal the original's byte for byte")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--open", action="store_true",
                    help="with --check: an OPEN set (a text that calls functions outside it): a callq target "
                         "outside the set is allowed and listed ('externs:'), and so is a jmp/jcc to a function name (no '__'); (%%rip) names stay closed; "
                         "the templates are checked as in a make; refused on a closed set")
    ap.add_argument("--open-out", default=None, metavar="DIR",
                    help="with --open: keep the templates and R0.tsv the text was checked against in DIR/layout/")
    args = ap.parse_args(argv)
    if args.open and not args.check:
        ap.error("--open goes with --check (an open set has no binary)")
    if args.open and (args.no_template_check or args.layout_set or args.layout_from or args.twin_of or args.rig):
        ap.error("--open is refused with --no-template-check, --layout-set, --layout-from, --twin-of or --rig")
    if args.twin_of:
        args.rig = True
    mk = Maker(args)
    if args.forms or args.check:
        try:
            mk.read_sources(args.sources, None)
            if args.open:
                mk.made = os.path.abspath(args.open_out) if args.open_out else None
                mk.check_templates()
            mk.parse()
            if args.forms:
                mk.forms = {}
                for s in mk.sources:
                    for L in s["lines"]:
                        if L.kind == "instr":
                            mk.forms.setdefault(asmtext.form_key(L.prefix, L.mn, L.ops), []).append(L.where())
                for (mn, kinds), wh in sorted(mk.forms.items()):
                    print("%s\t%s\t%d\t%s" % (mn, kinds, len(wh), wh[0]))
                return 0
            mk.check_forms()
            if args.open and not mk.externs:
                raise Refusal("(text)", "--open on a closed set: make it with make_binary")
            print("check: ok (%d files, %d forms; allowed list: %s)" % (len(mk.sources), len(mk.forms),
                                                                        mk.allowed_state))
            if args.open:
                print("templates: %d checked" % len(mk.templates))
                print("externs: " + " ".join(sorted(mk.externs)))
                print("manifest-sha256: " + mk.text_sha)
            return 0
        except Refusal as r:
            print("REFUSED: %s" % r, file=sys.stderr)
            return 2
    if not args.out:
        ap.error("-o <out.elf> is required")
    out = os.path.abspath(args.out)
    made = out + ".made"
    if os.path.exists(out) or os.path.exists(made):
        print("REFUSED: %s or %s exists: a written binary is never made again under the same name" % (out, made),
              file=sys.stderr)
        return 2
    if args.no_template_check and (args.layout_set or args.layout_from):
        print("REFUSED: --no-template-check with --layout-set or --layout-from", file=sys.stderr)
        return 2
    if args.layout_set and "variant" not in os.path.basename(out):
        print("REFUSED: a layout variant's file name must contain 'variant'", file=sys.stderr)
        return 2
    os.makedirs(made)
    for d in ("src", "obj"):
        os.makedirs(os.path.join(made, d))
    mk.made = made
    mk.hdir = os.path.abspath(args.harness)
    tmp_out = out + ".partial"
    try:
        mk.read_sources(args.sources, os.path.join(made, "src"))
        mk.check_templates()
        mk.parse()
        mk.check_forms()
        mk.assemble(os.path.join(made, "obj"), made)
        mk.build_harness(os.path.join(made, "obj"), mk.hdir)
        mk.link(tmp_out, os.path.join(made, "link.map"))
        mk.check_linked(tmp_out)
        mk.check_pin_data(tmp_out)
        mk.readback(tmp_out)
        if args.twin_of:
            mk.check_twin(tmp_out, os.path.abspath(args.twin_of))
        os.rename(tmp_out, out)
        mk.write_records(out, made)
    except Refusal as r:
        with open(os.path.join(made, "REFUSED.txt"), "w") as f:
            f.write("REFUSED: %s\n" % r)
        if os.path.exists(tmp_out):
            os.rename(tmp_out, out + ".refused")
        print("REFUSED: %s" % r, file=sys.stderr)
        return 2
    print("made %s sha256 %s text %s (%d files, %d instructions)%s" % (
        out, mk.sha, mk.text_sha, len(mk.sources), len(mk.readback_rows),
        "" if mk.allowed_sha else " PROVISIONAL: forms not checked"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
