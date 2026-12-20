"""bytes_lean.py: the bytes of the binary of record as Lean data.

Reads the binary (ELF64, default checker/bin/leap) and writes three Lean files (default folder Leap/Bytes/Binary):

  Text.lean     the section .hand.text (the written code): its address, its size, its bytes
  Rodata.lean   the section .hand.rodata (the written tables): the same
  Symbols.lean  every symbol of the two sections: its name, its name as a number, its address (in the order
                of the names' numbers)

Each file records the sha256 of the binary it was made from. The Lean theorems of Leap/Bytes are about these
files, so what this script does is trusted: it copies bytes and addresses and proves nothing. It refuses a binary
whose sha256 is not the one of checker/bin/SHA256SUMS, a section that is not alone in a loaded segment at the
section's own address, and a symbol table with a name twice.

The bytes of a section are written CHUNK (1024) to a chunk, each chunk one number: byte k of a chunk c is
(c / 256^k) % 256; the chunks are written CHUNKS (64) to a row, each row a definition of its own (Lean reads long
numbers and long lists slowly). The name of a symbol as a number is the bytes of the name after a leading 1, the
first byte the most significant (Leap.Bytes.nameKey computes the same in Lean, and a theorem there says so of
every symbol).

usage: python3 -I -B checker/maker/bytes_lean.py            write the files
       python3 -I -B checker/maker/bytes_lean.py --check    compare with the files as they are (exit 1: different)
       options: --binary FILE, --sums FILE, --out DIR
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
SECTIONS = ((".hand.text", "text", "Text", elf64.PF_R | elf64.PF_X),
            (".hand.rodata", "rodata", "Rodata", elf64.PF_R))


class Refusal(Exception):
    pass


def name_key(name):
    return int.from_bytes(b"\x01" + name.encode("utf-8"), "big")


def lean_string(s):
    if not all(c.isascii() and (c.isalnum() or c in "_.$") for c in s):
        raise Refusal("symbol name %r: only letters, digits, '_', '.' and '$' are expected" % s)
    return '"' + s + '"'


def head(title, binary_name, sha, what):
    return ("module\n\n"
            "public import Leap.Bytes.Section\n\n"
            "/-!\n# " + title + "\n\n"
            "Written by `checker/maker/bytes_lean.py` from `" + binary_name + "`,\n"
            "sha256 `" + sha + "`. Not to be edited:\n"
            "`python3 -I -B checker/maker/bytes_lean.py --check` compares this file with what the script writes.\n\n"
            + what + "\n-/\n\n"
            "@[expose] public section\n\n"
            "namespace Leap.Bytes.Binary\n\n")


def section_file(elf, sec_name, lean_name, binary_name, sha, flags):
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
    out = [head("The section `%s` of the binary of record" % sec_name, binary_name, sha,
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
    out.append("/-- The section `%s`: %d bytes at `0x%x`. -/\n" % (sec_name, s.size, s.addr))
    out.append("def %s : Section where\n" % lean_name)
    out.append('  sha256 := "%s"\n' % sha)
    out.append('  name := "%s"\n' % sec_name)
    out.append("  addr := 0x%x\n" % s.addr)
    out.append("  size := %d\n" % s.size)
    out.append("  rows := [\n    ")
    out.append(",\n    ".join(", ".join("%sRow%d" % (lean_name, k) for k in range(i, min(i + 8, len(rows))))
                              for i in range(0, len(rows), 8)))
    out.append("]\n\nend Leap.Bytes.Binary\n")
    return "".join(out), s


def symbols_file(elf, secs, binary_name, sha):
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
    out = [head("The symbols of the written sections of the binary of record", binary_name, sha,
                "`symbols`: every symbol of the sections %s of the binary's symbol table\n"
                "(%d of them), %d to a row: the name, the name as a number (`Leap.Bytes.nameKey`: the bytes of\n"
                "the name after a leading 1), the address. The symbols are in the order of the names' numbers:\n"
                "ascending inside a row, the rows from the highest first number down (`Leap.Bytes.symbolAddr`\n"
                "finds the row of a name by the first number of each row)."
                % (" and ".join("`%s`" % s.name for s in secs), len(syms), ROW))]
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
    out.append("]\n\nend Leap.Bytes.Binary\n")
    return "".join(out), len(syms)


def make(binary, sums, binary_name):
    with open(binary, "rb") as f:
        data = f.read()
    sha = hashlib.sha256(data).hexdigest()
    base = os.path.basename(binary)
    with open(sums) as f:
        if not any(line.split() == [sha, base] for line in f):
            raise Refusal("%s has no line '%s  %s'" % (sums, sha, base))
    elf = elf64.Elf(data)
    files, secs = {}, []
    for sec_name, lean_name, file_name, flags in SECTIONS:
        text, s = section_file(elf, sec_name, lean_name, binary_name, sha, flags)
        files[file_name + ".lean"] = text
        secs.append(s)
    files["Symbols.lean"], n = symbols_file(elf, secs, binary_name, sha)
    return files, sha, [(s.name, s.addr, s.size) for s in secs], n


def main():
    ap = argparse.ArgumentParser(description="the bytes of the binary of record as Lean data")
    ap.add_argument("--binary", default=os.path.join(TOP, "checker", "bin", "leap"))
    ap.add_argument("--sums", default=None, help="the SHA256SUMS that names the binary (default: beside it)")
    ap.add_argument("--out", default=os.path.join(TOP, "Leap", "Bytes", "Binary"))
    ap.add_argument("--check", action="store_true", help="write nothing; compare with the files as they are")
    a = ap.parse_args()
    binary = os.path.abspath(a.binary)
    sums = a.sums or os.path.join(os.path.dirname(binary), "SHA256SUMS")
    rel = os.path.relpath(binary, TOP).replace(os.sep, "/")
    try:
        files, sha, secs, n = make(binary, sums, rel)
    except (Refusal, ValueError, OSError) as e:
        print("bytes_lean: refused: %s" % e)
        return 2
    print("bytes_lean: %s, sha256 %s" % (rel, sha))
    for name, addr, size in secs:
        print("bytes_lean: section %s: %d bytes at 0x%x" % (name, size, addr))
    print("bytes_lean: %d symbols" % n)
    different = 0
    for name in sorted(files):
        path = os.path.join(a.out, name)
        new = files[name].encode("utf-8")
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
            os.makedirs(a.out, exist_ok=True)
            with open(path, "wb") as f:
                f.write(new)
            print("bytes_lean: wrote %s (%d bytes)" % (os.path.relpath(path, TOP), len(new)))
    if a.check:
        print("bytes_lean: %s" % ("PASS" if different == 0 else "FAIL: %d of %d files differ" % (different, len(files))))
        return 1 if different else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
