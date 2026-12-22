#!/usr/bin/env python3
"""subst.py: constant substitution of the layout table into written-text templates.

A template <stem>.s.in is written text in which a NUMBER may be written as @NAME@, NAME a row of the layout table
R0.tsv. This tool replaces every token by the row's value as a DECIMAL number and changes NOTHING
else (no instruction is chosen by it: it is not code generation). A token may stand only where a number stands:
  - an immediate:      $@NAME@
  - a displacement:    @NAME@(   (at the start of an operand: after a blank or ',')
  - a data value:      .byte/.short/.long/.quad @NAME@
Anywhere else (mnemonic, register, label, comment, a token glued to other characters) it is refused, as is an
unknown name or a value that is not an integer.

Usage:
  subst.py --print <template>          the substituted text on stdout, nothing else; exit 0 (the maker's mode)
  subst.py <template> [...]            write ../src/<stem>.s for each template (refuses to change a file
                                       other than by this substitution: it overwrites only src/<stem>.s)
  subst.py --check                     every template's substitution equals its src/<stem>.s; exit 1 otherwise
  subst.py --print [--table <R0.tsv>] [--set NAME=VALUE]... <template>   (options in any order before <template>)
                                       --table: read that copy of the table instead (the maker's copy of the
                                       table an older binary was made with). --set: a LAYOUT VARIANT:
                                       the named rows' values replaced; NAME must be a
                                       row of the table, VALUE a decimal integer. Both only with --print (on
                                       stdout): a variant is a test aid, never written to src/, never the text of
                                       record. Plain --print <template> is unchanged.
Without --table the table is layout/R0.tsv beside this file. --check takes the templates of layout/tmpl; the texts are read
and written in the text folder that ../../MADE-FROM.tsv names (paths relative to this file's folder).
Refusals: exit 2, the reason on stderr with file:line.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.dirname(HERE)
TABLE = os.path.join(HERE, "layout", "R0.tsv")
TMPL = os.path.join(HERE, "layout", "tmpl")


def text_dir():
    """The folder of the pinned text: the third column of the make record's row. Only --check and the writing mode
    need it; --print, the maker's mode, works without a make record."""
    with open(os.path.join(CHECKER, "bin", "MADE-FROM.tsv"), encoding="utf-8") as f:
        rows = [line.rstrip("\n").split("\t") for line in f if line.strip()]
    return os.path.join(os.path.dirname(CHECKER), rows[1][2])


TOKEN = re.compile(r"@([A-Za-z_][A-Za-z0-9_]*)@")


def die(msg):
    sys.stderr.write("subst.py: " + msg + "\n")
    sys.exit(2)


def load_table(table=TABLE):
    vals = {}
    with open(table, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if n == 1 and cols[0] == "name":
                continue
            if len(cols) < 2:
                die("%s:%d: a row needs name and value" % (table, n))
            name, val = cols[0], cols[1]
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                die("%s:%d: bad name %r" % (table, n, name))
            if not re.fullmatch(r"-?(0|[1-9][0-9]*)", val):
                die("%s:%d: value of %s is not a decimal integer: %r" % (table, n, name, val))
            if name in vals:
                die("%s:%d: %s defined twice" % (table, n, name))
            vals[name] = int(val)
    return vals


def subst_text(path, vals):
    out = []
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    for n, line in enumerate(lines, 1):
        code, sep, comment = line.partition("#")
        if TOKEN.search(comment):
            die("%s:%d: a token in a comment" % (path, n))
        pieces = []
        pos = 0
        for m in TOKEN.finditer(code):
            name = m.group(1)
            if name not in vals:
                die("%s:%d: unknown name %s" % (path, n, name))
            before = code[: m.start()]
            after = code[m.end():]
            imm = before.endswith("$")
            disp = (before == "" or before[-1] in " \t,") and after.startswith("(")
            data = re.fullmatch(r"\s*\.(byte|short|long|quad)\s+", before) is not None and after.strip() == ""
            if not (imm or disp or data):
                die("%s:%d: token @%s@ where no number stands" % (path, n, name))
            pieces.append(code[pos: m.start()])
            pieces.append(str(vals[name]))
            pos = m.end()
        pieces.append(code[pos:])
        newcode = "".join(pieces)
        if re.search(r"@(?!(function|object)\b)", newcode):
            die("%s:%d: a stray '@' in code" % (path, n))
        out.append(newcode + sep + comment)
    return "\n".join(out)


def stem_of(path):
    b = os.path.basename(path)
    if not b.endswith(".s.in"):
        die("%s: a template is named <stem>.s.in" % path)
    stem = b[: -len(".s.in")]
    if not re.fullmatch(r"[a-z0-9_]+", stem):
        die("%s: stem must be [a-z0-9_]+" % path)
    return stem


def main(argv):
    if argv and argv[0] == "--print" and len(argv) > 2:
        # --print [--table PATH] [--set NAME=VALUE]... <template>
        table, sets, rest = TABLE, [], argv[1:]
        while len(rest) > 1:
            if rest[0] == "--table" and table == TABLE:
                table, rest = rest[1], rest[2:]
            elif rest[0] == "--set":
                m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)=(-?(?:0|[1-9][0-9]*))", rest[1])
                if not m:
                    die("--set takes NAME=VALUE with a decimal VALUE: %r" % rest[1])
                sets.append((m.group(1), int(m.group(2))))
                rest = rest[2:]
            else:
                die("usage: subst.py --print [--table <R0.tsv>] [--set NAME=VALUE]... <template>")
        if len(rest) != 1:
            die("usage: subst.py --print [--table <R0.tsv>] [--set NAME=VALUE]... <template>")
        vals = load_table(table)
        for name, val in sets:
            if name not in vals:
                die("--set %s: not a row of %s (a variant changes values, it adds no names)" % (name, table))
            vals[name] = val
        stem_of(rest[0])
        sys.stdout.write(subst_text(rest[0], vals))
        return 0
    if "--set" in argv or "--table" in argv:
        die("--set and --table are allowed only after --print (a variant is never written to src/)")
    vals = load_table()
    if len(argv) == 2 and argv[0] == "--print":
        stem_of(argv[1])
        sys.stdout.write(subst_text(argv[1], vals))
        return 0
    if argv == ["--check"]:
        bad = 0
        for b in sorted(os.listdir(TMPL)):
            if not b.endswith(".s.in"):
                continue
            t = os.path.join(TMPL, b)
            s = os.path.join(text_dir(), stem_of(t) + ".s")
            try:
                want = subst_text(t, vals)
            except SystemExit:
                print("REFUSED: %s (reason above)" % t)
                bad += 1
                continue
            try:
                with open(s, encoding="utf-8") as f:
                    have = f.read()
            except FileNotFoundError:
                have = None
            if have != want:
                print("DIFFERS: %s vs subst(%s)" % (s, t))
                bad += 1
            else:
                print("same: %s" % s)
        return 1 if bad else 0
    if not argv or argv[0].startswith("--"):
        die("usage: subst.py --print [--table <R0.tsv>] [--set NAME=VALUE]... <template> | subst.py <template>... | subst.py --check")
    for t in argv:
        s = os.path.join(text_dir(), stem_of(t) + ".s")
        text = subst_text(t, vals)
        with open(s, "w", encoding="utf-8") as f:
            f.write(text)
        print("wrote %s" % s)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
