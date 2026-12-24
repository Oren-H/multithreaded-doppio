"""bytes_layer.py: a linked binary as Lean data, for the theorem about its bytes.

Reads the configuration checker/bin/LAYER.json (the binary, its sha256, the Lean names of the two texts it was linked
from) and the binary, and writes the folder Doppio/Bytes/Binary/:

  Rows<k>.lean     every byte of the file: 1024 bytes to a number (the first byte the lowest), 64 numbers to a row
  Data.lean        `Doppio.binary`, the file as one value of `Doppio.File`; its four sections as views of it; the test that
                   every number is a number of 1024 bytes
  Texts.lean       the names that the proofs use for the two texts: `checkerCode`, `checkerRodata`, `startCode`,
                   `startTables`
  Symbols.lean     the file's symbol table: a name as a number, its address, as a search tree; and the labels it gives
  Routines.lean    where the six system-call routines begin in `.text`
  Headers.lean     `Doppio.binary_headers`: what the file says of itself, header field by header field
  Sha.lean         `Doppio.binary_sha256`: the SHA-256 of the bytes written here, computed by Lean's kernel
  Layer.lean       `Doppio.binaryLayer`: that the binary holds the start code, the routines and the checker's text, each
                   where its program headers say (`Doppio.Layer`, Doppio/Headline/Layer.lean)

Doppio/Bytes/Binary/Parts/, on which Layer.lean stands, is written by checker/maker/bytes_parts.lean, which needs the
other files built. checker/bytes-layer.sh runs everything in order.

Nothing this script writes is trusted. The bytes: the theorem `Doppio.binary_sha256` has Lean's kernel compute the SHA-256
of the bytes written here, and a reader compares that number with what `sha256sum` prints for the file. The
sections, the symbols and the offsets: the theorems about them are false when one of them is wrong.

It refuses a binary with another sha256 than the configuration's, a section that is not the whole of one loaded segment
at its own address, a fifth loaded segment, and a symbol table that has a name twice.

usage: python3 -I -B checker/maker/bytes_layer.py            write the files
       python3 -I -B checker/maker/bytes_layer.py --check    compare with the files as they are (exit 1: different)
"""
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import elf64  # noqa: E402
import sha_witness  # noqa: E402

TOP = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
CONFIG = "checker/bin/LAYER.json"
OUT = "Doppio/Bytes/Binary"
CHUNK = 1024          # bytes to a number (Doppio.File)
CHUNKS = 64           # numbers to a row (Doppio.File)
ROW_FILES = 6         # Lean files for the rows, about 1 MB each: a fixed number, so that no file is left over
SHA_PART = 1536       # chunks to a theorem about the SHA-256, at most: a checker keeps every number of a theorem until it is
                      # done, and Doppio has room for a theorem that needs less than a quarter of its working memory
LEAVES = 63           # symbols to a definition of the search tree
# the sections: (section, Lean name, flags of its segment)
SECTIONS = ((".text", "startText", 5), (".rodata", "startRodata", 4),
            (".hand.text", "text", 5), (".hand.rodata", "rodata", 4))


class Refusal(Exception):
    pass


def head(title, text, imports, scope, whole=()):
    lines = ["public import %s\n" % m for m in imports] + ["import all %s\n" % m for m in whole]
    return ("module\n\n" + "".join(lines) + ("\n" if lines else "") + "/-!\n# " + title + "\n\n" + text +
            "\n\nWritten by `checker/maker/bytes_layer.py`; not to be edited.\n-/\n\n"
            "@[expose] public section\n\nnamespace " + scope + "\n\n")


def name_key(name):
    n = 1
    for b in name.encode("utf-8"):
        n = n * 256 + b
    return n


def data_files(data, sha, secs, conf):
    out = {}
    chunks = ["0x%x" % int.from_bytes(data[i:i + CHUNK], "little") for i in range(0, len(data), CHUNK)]
    rows = [chunks[i:i + CHUNKS] for i in range(0, len(chunks), CHUNKS)]
    mods = []
    per = -(-len(rows) // ROW_FILES)
    for f in range(ROW_FILES):
        k = f * per
        name = "Rows%d" % f
        mods.append(name)
        t = [head("The bytes of the binary: file %d of %d" % (f + 1, ROW_FILES),
                  "The bytes of `%s` from the offset %d on, %d to a number, the first byte the lowest."
                  % (conf["binary"], k * CHUNKS * CHUNK, CHUNK), [], "Doppio.Bytes.Binary")]
        for j, row in enumerate(rows[k:k + per]):
            t.append("def row%d : List Nat := [\n  " % (k + j) + ",\n  ".join(row) + "]\n\n")
        t.append("end Doppio.Bytes.Binary\n")
        out[name + ".lean"] = "".join(t)
    names = ["Bytes.Binary.row%d" % k for k in range(len(rows))]
    t = [head("The binary as one file, and its sections",
              "`Doppio.binary` holds the %d bytes of `%s`,\nsha256 `%s`\n"
              "(the theorem `Doppio.binary_sha256` says so). The four sections are the four loaded segments of its program headers."
              % (len(data), conf["binary"], sha),
              ["Doppio.Bytes.Section"] + ["Doppio.Bytes.Binary." + m for m in mods], "Doppio"),
         "/-- **The checker's binary**: every byte of the file. -/\n",
         "def binary : File where\n  size := %d\n  rows := [\n    " % len(data),
         ",\n    ".join(", ".join(names[i:i + 5]) for i in range(0, len(names), 5)), "]\n\n",
         "namespace Bytes.Binary\n\n"]
    for s, (sec, lean, flags) in zip(secs, SECTIONS):
        t.append("/-- The segment of the section `%s`: %d bytes at the address `0x%x`, from the offset `0x%x` of the file. -/\n"
                 "def %sSegment : Segment := ⟨1, %d, 0x%x, 0x%x, %d, %d⟩\n\n"
                 "/-- The section `%s`. -/\n"
                 "def %s : Section := %sSegment.section binary\n\n"
                 % (sec, s.size, s.addr, s.offset, lean, flags, s.offset, s.addr, s.size, s.size, sec, lean, lean))
    t.append("/-- Every number of the file is a number of 1024 bytes. -/\n"
             "theorem binary_wf : binary.WF := File.wf_of_ok (by decide +kernel)\n\n"
             "end Bytes.Binary\n\nend Doppio\n")
    out["Data.lean"] = "".join(t)
    return out


def texts_file(conf):
    c, s = conf["checker"], conf["start"]
    t = [head("The two texts that the binary was linked from",
              "The names under which the proofs about the bytes know the checker's text and the start code.",
              ["Kraken.X64.Syntax"] + c["modules"][:1] + s["modules"][:1], "Doppio.Bytes.Binary"),
         "open Kraken.X64\n\n"]
    for name, what, prog in (("checkerCode", "The checker's code", c["program"] + ".code"),
                             ("checkerRodata", "The checker's tables", c["program"] + ".rodata"),
                             ("startCode", "The start code", s["program"] + ".code"),
                             ("startTables", "The tables of the start code", s["program"] + ".rodata")):
        t.append("/-- %s. -/\nnoncomputable abbrev %s : Program := %s\n\n" % (what, name, prog))
    t.append("end Doppio.Bytes.Binary\n")
    return "".join(t)


def symbols_file(elf, secs):
    index = {s.index: s for s in secs}
    syms, seen = [], set()
    for y in elf.symbols:
        if y.shndx not in index or y.type not in ("NOTYPE", "FUNC", "OBJECT") or not y.name:
            continue
        if y.name in seen:
            raise Refusal("the symbol %s is in the symbol table twice" % y.name)
        seen.add(y.name)
        syms.append((name_key(y.name), y.value))
    syms.sort()
    parts = []

    def tree(lo, hi, top):
        """The search tree of syms[lo:hi]; a subtree of at most LEAVES symbols is a definition of its own."""
        if lo >= hi:
            return ".leaf"
        if top and hi - lo <= LEAVES:
            parts.append(tree(lo, hi, False))
            return "symbols%d" % (len(parts) - 1)
        mid = (lo + hi) // 2
        k, a = syms[mid]
        l, r = tree(lo, mid, top), tree(mid + 1, hi, top)
        return "(.node 0x%x 0x%x\n  %s %s)" % (k, a, l, r)

    whole = tree(0, len(syms), True)
    t = [head("The symbols of the binary, and the labels they give",
              "`symbols`: the %d symbols of the four sections in the file's symbol table, a search tree over the names as\n"
              "numbers (`Doppio.Bytes.nameKey`). No theorem rests on its being right: `Holds` asks of every label that its\n"
              "address here is the address the layout reaches." % len(syms), ["Doppio.Bytes.Labels"], "Doppio.Bytes.Binary")]
    for k, p in enumerate(parts):
        t.append("def symbols%d : SymbolTree :=\n  %s\n\n" % (k, p))
    t.append("def symbols : SymbolTree :=\n  %s\n\n" % whole)
    t.append("/-- **The labels of the binary**: a label is the symbol of its name. -/\n"
             "abbrev labels : Kraken.Labels := ⟨symbols.address⟩\n\nend Doppio.Bytes.Binary\n")
    return "".join(t), len(syms)


def routines_file(elf, secs):
    at = {y.name: y.value for y in elf.symbols}
    first = min((at[y], y) for y in at if y.startswith("os_"))
    if first[1] != "os_openat":
        raise Refusal("the first routine is " + first[1])
    return (head("Where the six system-call routines begin",
                 "The routines of `checker/start/os.s` follow the start code in the section `.text`.",
                 [], "Doppio.Bytes.Binary") +
            "/-- The offset at which the start code ends and the first routine begins. -/\n"
            "def osStart : Nat := %d\n\nend Doppio.Bytes.Binary\n" % (first[0] - secs[0].addr))


def headers_file(elf, conf):
    rows = ",\n        ".join("⟨0x%x, %d, 0x%x, 0x%x, %d, %d⟩" % tuple(g[k] for k in ("type", "flags", "offset", "vaddr", "filesz", "memsz"))
                             for g in elf.segments)
    return head("What the file says of itself",
                "The header of `%s` and its program headers, read from the bytes of `Doppio.binary`." % conf["binary"],
                ["Doppio.Bytes.Binary.Data"], "Doppio") + """/-- **The headers of the binary.** It is a 64-bit little-endian ELF file (the first four bytes, the class 2, the data
encoding 1); an executable with fixed addresses (`e_type` 2) for x86-64 (`e_machine` 62); its first instruction is at
`0x%x`; and it has these segments: type, flags (1 execute, 2 write, 4 read), offset in the file, address, bytes in the file,
bytes in memory. No segment has the type 3 (an interpreter), and no loaded segment may be written to. -/
theorem binary_headers :
    binary.num 0 4 = 0x464c457f ∧ binary.num 4 1 = 2 ∧ binary.num 5 1 = 1 ∧ binary.num 16 2 = 2 ∧
      binary.num 18 2 = 62 ∧ binary.entry = 0x%x ∧ binary.segments = [
        %s] := by
  decide +kernel

end Doppio
""" % (elf.e_entry, elf.e_entry, rows)


def sha_file(data, sha, conf):
    states = sha_witness.states(data)
    n = len(data) // CHUNK
    runs = sha_witness.cuts(n, max(1, -(-n // SHA_PART)))
    value = ["0x" + sha_witness.packed(states[q]).hex() for q, _ in runs] + ["0x" + sha_witness.packed(states[n]).hex()]
    lean = "".join("/-- The hash values before and after the chunks %d to %d. -/\n%s\n" % (
        q, q + m - 1, sha_witness.witness_lean(sha_witness.witness(states, q, m), "shaWitness%d" % k))
        for k, (q, m) in enumerate(runs))
    parts = "".join("""/-- The chunks %d to %d of 1024 bytes. -/
theorem binary_sha256_part%d :
    Sha256.hashChunks binary.chunk %d %d
      %s =
      %s :=
  File.hashChunks_of_check (w := Bytes.Binary.shaWitness%d) (by decide +kernel) (by decide +kernel)

""" % (q, q + m - 1, k, m, q, value[k], value[k + 1], k) for k, (q, m) in enumerate(runs))
    chain = "binary_sha256_part0"
    for k, (q, m) in list(enumerate(runs))[1:]:
        chain = "(Sha256.hashChunks_append (q := 0) (q' := %d) (mn := %d) rfl rfl%s%s binary_sha256_part%d)" % (
            q, q + m, "\n      " if k > 1 else " ", chain, k)
    return head("The SHA-256 of the binary",
                "The witnesses are the hash value after each 1024 bytes of `%s`, with which Lean's kernel checks all of them side\n"
                "by side (`Doppio/Bytes/Sha256Fast.lean`), in %s. The statement of `Doppio.binary_sha256` rests on the\n"
                "definition of SHA-256 (`Doppio/Bytes/Sha256.lean`) alone."
                % (conf["binary"], {1: "one part", 2: "two halves"}.get(len(runs), "%d parts" % len(runs))),
                ["Doppio.Bytes.FileSha", "Doppio.Bytes.Binary.Data"], "Doppio") + (
        "namespace Bytes.Binary\n\n" + lean + "end Bytes.Binary\n\nopen Doppio.Bytes\n\n" + parts + """/-- **The SHA-256 of the bytes of `Doppio.binary`** is the number that `sha256sum %s` prints. -/
theorem binary_sha256 : binary.sha256 = 0x%s :=
  File.sha256_of_parts
    %s
    (by decide +kernel)

end Doppio
""" % (conf["binary"], sha, chain))


def layer_file(conf):
    return head("The binary holds the two texts",
                "`Doppio.binaryLayer`: what the proof of the theorem takes of the binary (`Doppio/Headline/Layer.lean`). Every field is\n"
                "checked by Lean's kernel by evaluation on the bytes of `Doppio.binary`.",
                ["Doppio.Headline.Layer", "Doppio.Bytes.Binary.Parts.All"], "Doppio",
                conf["checker"]["modules"] + conf["start"]["modules"]) + '''open Doppio.Bytes Doppio.Bytes.Binary

/-- The six routines of `checker/start/os.s` are in `.text` after the start code. -/
theorem binary_routines : Holds labels startText osStart osPart startTextSegment.filesz :=
  (Laid.of_fast (tables := true) binary_wf (by decide +kernel)).holds

/-- **The binary holds the start code, the six routines and the checker's text.** -/
def binaryLayer : Layer binary checkerCode checkerRodata where
  labels := labels
  start := startTextSegment
  startRo := startRodataSegment
  text := textSegment
  textRo := rodataSegment
  os := osStart
  loaded_eq := by decide +kernel
  code_eq := by decide +kernel
  entry_eq := by decide +kernel
  memsz_eq := by decide
  order := by decide
  start_holds := startCode_laid.holds
  startRo_holds := startTables_laid.holds
  os_holds := binary_routines
  os_at := by intro c; cases c <;> decide +kernel
  os_mov := by intro c; cases c <;> decide +kernel
  os_syscall := by intro c; cases c <;> decide +kernel
  os_ret := by intro c h; cases c <;> first | exact absurd rfl h | decide +kernel
  text_holds := checkerCode_laid.holds
  textRo_holds := checkerRodata_laid.holds
  code_dirs := List.all_eq_true.mpr checkerCode_laid.dirs
  ro_dirs := List.all_eq_true.mpr checkerRodata_laid.dirs

end Doppio
'''


def make():
    with open(os.path.join(TOP, CONFIG)) as f:
        conf = json.load(f)
    with open(os.path.join(TOP, conf["binary"]), "rb") as f:
        data = f.read()
    sha = hashlib.sha256(data).hexdigest()
    if sha != conf["sha256"]:
        raise Refusal("%s has the sha256 %s, %s names %s" % (conf["binary"], sha, CONFIG, conf["sha256"]))
    elf = elf64.Elf(data)
    secs = []
    for name, _, flags in SECTIONS:
        s = elf.section(name)
        if s is None:
            raise Refusal("no section " + name)
        g = elf.segment_of(s.addr, s.size)
        if len(g) != 1 or not (g[0]["vaddr"] == s.addr and g[0]["offset"] == s.offset and g[0]["flags"] == flags
                               and g[0]["filesz"] == g[0]["memsz"] == s.size):
            raise Refusal(name + " is not the whole of one loaded segment at its own address")
        secs.append(s)
    if sum(g["type"] == elf64.PT_LOAD for g in elf.segments) != len(SECTIONS):
        raise Refusal("the file has another number of loaded segments than %d" % len(SECTIONS))
    files = data_files(data, sha, secs, conf)
    files["Texts.lean"] = texts_file(conf)
    files["Symbols.lean"], n = symbols_file(elf, secs)
    files["Routines.lean"] = routines_file(elf, secs)
    files["Headers.lean"] = headers_file(elf, conf)
    files["Sha.lean"] = sha_file(data, sha, conf)
    files["Layer.lean"] = layer_file(conf)
    print("bytes_layer: %s: %d bytes, sha256 %s, %d symbols" % (conf["binary"], len(data), sha, n))
    return {OUT + "/" + name: files[name] for name in files}


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        print(__doc__)
        return 2
    try:
        files = make()
    except (Refusal, ValueError, OSError, KeyError) as e:
        print("bytes_layer: refused: %s: %s" % (type(e).__name__, e))
        return 2
    bad = 0
    for name in sorted(files):
        path = os.path.join(TOP, name)
        new = files[name].encode("utf-8")
        if sys.argv[1:]:
            old = open(path, "rb").read() if os.path.isfile(path) else None
            bad += old != new
            print("bytes_layer: %s: %s" % (name, "SAME" if old == new else "DIFFERENT"))
        elif os.path.isfile(path) and open(path, "rb").read() == new:
            print("bytes_layer: %s: as it is" % name)        # not written again: Lake looks at the time of a file
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as f:
                f.write(new)
            print("bytes_layer: wrote %s (%d bytes)" % (name, len(new)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
