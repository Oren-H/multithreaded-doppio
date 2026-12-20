"""bytes_lean.py: the bytes of a binary as Lean data.

Reads a binary of the table BINARIES below (ELF64) and writes, into the binary's folder under Leap/Bytes/, one Lean
file for each of its sections that the table names (its address, its size, its bytes) and Symbols.lean (every
symbol of those sections: its name, its name as a number, its address, in the order of the names' numbers):

  leap      checker/bin/leap, the binary of record   Leap/Bytes/Binary/   .hand.text, .hand.rodata
  leap-asm  checker/bin/leap-asm                     Leap/Bytes/LeapAsm/  .text, .rodata, .hand.text, .hand.rodata

Each file records the sha256 of the binary it was made from. The Lean theorems of Leap/Bytes are about these
files, so what this script does is trusted: it copies bytes and addresses and proves nothing. It refuses a binary
whose sha256 is not the one its line of the table pins (checker/bin/SHA256SUMS for leap,
checker/maker/BYTES-SHA256SUMS for leap-asm), a section that is not alone in a loaded segment at the section's
own address, and a symbol table with a name twice.

The bytes of a section are written CHUNK (1024) to a chunk, each chunk one number: byte k of a chunk c is
(c / 256^k) % 256; the chunks are written CHUNKS (64) to a row, each row a definition of its own (Lean reads long
numbers and long lists slowly). A section that the table says is the same as a section of another binary (the
written sections of leap-asm are those of leap) is compared with it, address, size and bytes, and its Lean file
takes the bytes from the other's Lean data: they are written once. The name of a symbol as a number is the bytes of
the name after a leading 1, the first byte the most significant (Leap.Bytes.nameKey computes the same in Lean, and
a theorem there says so of every symbol).

usage: python3 -I -B checker/maker/bytes_lean.py [leap | leap-asm]...            write the files
       python3 -I -B checker/maker/bytes_lean.py --check [leap | leap-asm]...    compare with the files as they
                                                                                  are (exit 1: different)
       with no name, every binary of the table
"""
import argparse
import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import elf64  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.normpath(os.path.join(HERE, "..", ".."))
CHUNK = 1024       # bytes to a chunk (Leap.Bytes.chunkBytes)
CHUNKS = 64        # chunks to a row (Leap.Bytes.rowChunks)
ROW = 64           # symbols to a row of the table, each row a definition of its own (Lean reads a long list
                   # literal with a deep recursion)
RX, R = elf64.PF_R | elf64.PF_X, elf64.PF_R

# The binaries. `sums`: the file that pins the binary's sha256 (a line "<sha256>  <file name>"). `what`: how the
# Lean files name the binary. `sections`: (section, its Lean name, its Lean file, the flags of its segment, the
# section it is the same as: (binary of this table, section) or None).
BINARIES = {
    "leap": dict(
        file="checker/bin/leap", sums="checker/bin/SHA256SUMS", out="Leap/Bytes/Binary",
        namespace="Leap.Bytes.Binary", what="the binary of record",
        symbols_title="The symbols of the written sections of the binary of record",
        sections=((".hand.text", "text", "Text", RX, None),
                  (".hand.rodata", "rodata", "Rodata", R, None))),
    "leap-asm": dict(
        file="checker/bin/leap-asm", sums="checker/maker/BYTES-SHA256SUMS", out="Leap/Bytes/LeapAsm",
        namespace="Leap.Bytes.LeapAsm", what="the binary `leap-asm`",
        symbols_title="The symbols of the binary `leap-asm`",
        sections=((".text", "startText", "StartText", RX, None),
                  (".rodata", "startRodata", "StartRodata", R, None),
                  (".hand.text", "text", "Text", RX, ("leap", ".hand.text")),
                  (".hand.rodata", "rodata", "Rodata", R, ("leap", ".hand.rodata")))),
}


class Refusal(Exception):
    pass


def name_key(name):
    return int.from_bytes(b"\x01" + name.encode("utf-8"), "big")


def lean_string(s):
    if not all(c.isascii() and (c.isalnum() or c in "_.$") for c in s):
        raise Refusal("symbol name %r: only letters, digits, '_', '.' and '$' are expected" % s)
    return '"' + s + '"'


def head(b, title, sha, what, imports=()):
    return ("module\n\n"
            "public import Leap.Bytes.Section\n" + "".join("public import %s\n" % m for m in imports) + "\n"
            "/-!\n# " + title + "\n\n"
            "Written by `checker/maker/bytes_lean.py` from `" + b["file"] + "`,\n"
            "sha256 `" + sha + "`. Not to be edited:\n"
            "`python3 -I -B checker/maker/bytes_lean.py --check` compares this file with what the script writes.\n\n"
            + what + "\n-/\n\n"
            "@[expose] public section\n\n"
            "namespace " + b["namespace"] + "\n\n")


def read_elf(b):
    """The ELF file of a binary of the table and its sha256, which must be the one its `sums` file pins."""
    path = os.path.join(TOP, b["file"])
    with open(path, "rb") as f:
        data = f.read()
    sha = hashlib.sha256(data).hexdigest()
    with open(os.path.join(TOP, b["sums"])) as f:
        if not any(line.split() == [sha, os.path.basename(path)] for line in f):
            raise Refusal("%s has no line '%s  %s'" % (b["sums"], sha, os.path.basename(path)))
    return elf64.Elf(data), sha


def loaded_section(elf, sec_name, flags):
    """The section, alone in a loaded segment at its own address with the flags `flags`, and its bytes."""
    s = elf.section(sec_name)
    if s is None:
        raise Refusal("no section " + sec_name)
    segs = elf.segment_of(s.addr, s.size)
    if len(segs) != 1:
        raise Refusal("%s: %d loaded segments meet it, one expected" % (sec_name, len(segs)))
    g = segs[0]
    if not (g["vaddr"] == s.addr and g["offset"] == s.offset and g["filesz"] == s.size
            and g["memsz"] == s.size and g["flags"] == flags):
        raise Refusal("%s: not alone in its loaded segment, at its own address, with the flags %d" % (sec_name, flags))
    data = elf.bytes_of(s)
    if len(data) != s.size:
        raise Refusal("%s: the file holds %d of its %d bytes" % (sec_name, len(data), s.size))
    return s, data


def section_file(b, elf, sec_name, lean_name, sha, flags, same):
    s, data = loaded_section(elf, sec_name, flags)
    if same is not None:
        # the same section as one of another binary: compared here, and its bytes taken from the other's Lean data
        other = BINARIES[same[0]]
        o_sec, o_lean, o_file = [(n, l, f) for n, l, f, _, _ in other["sections"] if n == same[1]][0]
        o_elf, _ = read_elf(other)
        o, o_data = loaded_section(o_elf, o_sec, flags)
        if not (o.addr == s.addr and o.size == s.size and o_data == data):
            raise Refusal("%s of %s is not the section %s of %s" % (sec_name, b["file"], o_sec, other["file"]))
        out = [head(b, "The section `%s` of %s" % (sec_name, b["what"]), sha,
                    "`%s`: the address of the section's first byte in the running program (the binary is not\n"
                    "relocated: the loader maps the section's segment at this address), its size, and its bytes.\n"
                    "The bytes are those of the section `%s` of `%s`, at the same address: the script\n"
                    "compares the two sections, and the bytes are taken from `%s.%s`, where they are\n"
                    "written." % (lean_name, o_sec, other["file"], other["namespace"], o_lean),
                    imports=("%s.%s" % (other["namespace"], o_file),))]
        rows = "%s.%s.rows" % (other["namespace"], o_lean)
    else:
        out = [head(b, "The section `%s` of %s" % (sec_name, b["what"]), sha,
                    "`%s`: the address of the section's first byte in the running program (the binary is not\n"
                    "relocated: the loader maps the section's segment at this address), its size, and its bytes,\n"
                    "%d to a chunk, each chunk one number (byte `k` of a chunk `c` is `c / 256 ^ k %% 256`), %d chunks\n"
                    "to a row." % (lean_name, CHUNK, CHUNKS))]
        chunks = [data[i:i + CHUNK] for i in range(0, len(data), CHUNK)]
        rows = [chunks[i:i + CHUNKS] for i in range(0, len(chunks), CHUNKS)]
        for k, row in enumerate(rows):
            out.append("/-- Row %d of the bytes of `%s`. -/\n" % (k, lean_name))
            out.append("def %sRow%d : List Nat := [\n  " % (lean_name, k))
            out.append(",\n  ".join("0x%x" % int.from_bytes(c, "little") for c in row))
            out.append("]\n\n")
        rows = "[\n    " + ",\n    ".join(", ".join("%sRow%d" % (lean_name, k) for k in range(i, min(i + 8, len(rows))))
                                         for i in range(0, len(rows), 8)) + "]"
    out.append("/-- The section `%s`: %d bytes at `0x%x`. -/\n" % (sec_name, s.size, s.addr))
    out.append("def %s : Section where\n" % lean_name)
    out.append('  sha256 := "%s"\n' % sha)
    out.append('  name := "%s"\n' % sec_name)
    out.append("  addr := 0x%x\n" % s.addr)
    out.append("  size := %d\n" % s.size)
    out.append("  rows := %s\n\nend %s\n" % (rows, b["namespace"]))
    return "".join(out), s


def symbols_file(b, elf, secs, sha):
    index = {s.index: s for s in secs}
    syms = [y for y in elf.symbols if y.shndx in index and y.type in ("NOTYPE", "FUNC", "OBJECT") and y.name]
    seen = set()
    for y in syms:
        s = index[y.shndx]
        if y.name in seen:
            raise Refusal("the symbol %s is in the symbol table twice" % y.name)
        seen.add(y.name)
        if not s.addr <= y.value <= s.addr + s.size:
            raise Refusal("the symbol %s is outside its section %s" % (y.name, s.name))
    # the order of the table: by the names' numbers, ascending inside a row, the rows from the highest first
    # number down, so that Leap.Bytes.symbolAddr finds a name's row by the first number of each row
    syms.sort(key=lambda y: name_key(y.name))
    names = ["`%s`" % s.name for s in secs]
    out = [head(b, b["symbols_title"], sha,
                "`symbols`: every symbol of the sections %s of the binary's symbol table\n"
                "(%d of them), %d to a row: the name, the name as a number (`Leap.Bytes.nameKey`: the bytes of\n"
                "the name after a leading 1), the address. The symbols are in the order of the names' numbers:\n"
                "ascending inside a row, the rows from the highest first number down (`Leap.Bytes.symbolAddr`\n"
                "finds the row of a name by the first number of each row)."
                % (", ".join(names[:-1]) + " and " + names[-1], len(syms), ROW))]
    rows = [syms[i:i + ROW] for i in range(0, len(syms), ROW)]
    rows.reverse()
    for k, row in enumerate(rows):
        out.append("/-- Row %d of `symbols`. -/\n" % k)
        out.append("def symbolsRow%d : List (String × Nat × Nat) := [\n  " % k)
        out.append(",\n  ".join("(%s, 0x%x, 0x%x)" % (lean_string(y.name), name_key(y.name), y.value) for y in row))
        out.append("]\n\n")
    out.append("/-- The symbols: name, name as a number, address. -/\n")
    out.append("def symbols : List (List (String × Nat × Nat)) := [\n  ")
    out.append(",\n  ".join(", ".join("symbolsRow%d" % k for k in range(i, min(i + 8, len(rows))))
                              for i in range(0, len(rows), 8)))
    out.append("]\n\nend %s\n" % b["namespace"])
    return "".join(out), len(syms)


def make(b):
    elf, sha = read_elf(b)
    files, secs = {}, []
    for sec_name, lean_name, file_name, flags, same in b["sections"]:
        text, s = section_file(b, elf, sec_name, lean_name, sha, flags, same)
        files[file_name + ".lean"] = text
        secs.append(s)
    files["Symbols.lean"], n = symbols_file(b, elf, secs, sha)
    return files, sha, [(s.name, s.addr, s.size) for s in secs], n


def main():
    ap = argparse.ArgumentParser(description="the bytes of a binary as Lean data")
    ap.add_argument("names", nargs="*", help="binaries of the table (default: all): " + ", ".join(BINARIES))
    ap.add_argument("--check", action="store_true", help="write nothing; compare with the files as they are")
    a = ap.parse_args()
    for name in a.names:
        if name not in BINARIES:
            print("bytes_lean: no binary '%s' in the table (%s)" % (name, ", ".join(BINARIES)))
            return 2
    different = total = 0
    for name in a.names or list(BINARIES):
        b = BINARIES[name]
        try:
            files, sha, secs, n = make(b)
        except (Refusal, ValueError, OSError) as e:
            print("bytes_lean: %s: refused: %s" % (b["file"], e))
            return 2
        print("bytes_lean: %s, sha256 %s" % (b["file"], sha))
        for sec, addr, size in secs:
            print("bytes_lean: section %s: %d bytes at 0x%x" % (sec, size, addr))
        print("bytes_lean: %d symbols" % n)
        out = os.path.join(TOP, b["out"])
        for fname in sorted(files):
            path = os.path.join(out, fname)
            new = files[fname].encode("utf-8")
            total += 1
            if a.check:
                try:
                    with open(path, "rb") as f:
                        old = f.read()
                except OSError:
                    old = None
                same = old == new
                different += 0 if same else 1
                print("bytes_lean: %s: %s" % (os.path.relpath(path, TOP), "SAME" if same else "DIFFERENT"))
            else:
                os.makedirs(out, exist_ok=True)
                with open(path, "wb") as f:
                    f.write(new)
                print("bytes_lean: wrote %s (%d bytes)" % (os.path.relpath(path, TOP), len(new)))
    if a.check:
        print("bytes_lean: %s" % ("PASS" if different == 0 else "FAIL: %d of %d files differ" % (different, total)))
        return 1 if different else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
