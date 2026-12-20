"""file_lean.py: a whole binary as Lean data, and the theorems that tie the section data files to it.

bytes_lean.py writes the bytes of the sections of a binary that the theorems are about: Text.lean and Rodata.lean
of Leap/Bytes/Binary for checker/bin/leap, and StartText.lean, StartRodata.lean, Text.lean and Rodata.lean of
Leap/Bytes/LeapAsm for checker/bin/leap-asm. This script writes, beside them, for each binary of the table
BINARIES below:

  File.lean          every OTHER byte of the file, and the file as a value of Leap.Bytes.File: its size, the
                     sections with their offsets, the rest
  FileSha/P<k>.lean  the SHA-256 of the file, a run of chunks at a time: each theorem says that the hash value
                     after PART more chunks is a number written there, and Lean's kernel checks it by running
                     SHA-256 (Leap/Bytes/Sha256.lean)
  FileSha.lean       the runs put together: the hash value after the whole chunks of the file
  FileTheorems.lean  the theorems: the SHA-256 and the size of the file; its ELF headers and its program headers;
                     for a binary whose line names an entry section, the file's entry address is the address of
                     that section; each section is a loaded segment of the file (address, size, bytes)

Nothing this script says is trusted, except that the file it read is the file you run: every number it writes
(the bytes, the hash values on the way, the headers) is checked by Lean's kernel against the others. A wrong byte
in File.lean, or in a section's data file, gives another SHA-256, and Lean refuses the theorem.

It refuses a binary whose sha256 is not the one its line of the table pins (checker/bin/SHA256SUMS for leap,
checker/maker/BYTES-SHA256SUMS for leap-asm), a section whose offset in the file is not a multiple of 1024, a
section that is not the whole of exactly one loaded segment (for a section that is only a part of its segment the
script states nothing weaker: it stops), and an entry address that is not the address of the entry section.

usage: python3 -I -B checker/maker/file_lean.py [leap | leap-asm]...            write the files
       python3 -I -B checker/maker/file_lean.py --check [leap | leap-asm]...    compare with the files as they
                                                                                 are (exit 1: different)
       with no name, every binary of the table
"""
import argparse
import hashlib
import os
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import elf64  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.normpath(os.path.join(HERE, "..", ".."))
CHUNK = 1024       # bytes to a chunk (Leap.Bytes.chunkBytes)
CHUNKS = 64        # chunks to a row (Leap.Bytes.rowChunks)
PART = 16          # chunks to a theorem of FileSha: about 2.5 s and 0.5 GB of Lean's kernel
PARTS = 8          # theorems to a file of FileSha
M32 = 0xffffffff

K = [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
     0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
     0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
     0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
     0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
     0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
     0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

# The binaries. `sums`: the file that pins the binary's sha256 (a line "<sha256>  <file name>"). `out`: the folder
# of the binary's Lean files, `module` the module prefix of that folder, `namespace` the namespace of its data.
# `title`: the title of File.lean. `sections`: (section, the name of its Section in Lean, the module of the folder
# that holds it), as bytes_lean.py writes them. `entry`: the section whose address the file's entry address is,
# stated as the theorem file_entry; None for the binary of record, whose first instruction is in the harness,
# compiled from C, of which Lean holds no Section.
BINARIES = {
    "leap": dict(
        file="checker/bin/leap", sums="checker/bin/SHA256SUMS", out="Leap/Bytes/Binary",
        module="Leap.Bytes.Binary", namespace="Leap.Bytes.Binary", title="The binary of record as a whole file",
        sections=((".hand.text", "text", "Text"),
                  (".hand.rodata", "rodata", "Rodata")),
        entry=None),
    "leap-asm": dict(
        file="checker/bin/leap-asm", sums="checker/maker/BYTES-SHA256SUMS", out="Leap/Bytes/LeapAsm",
        module="Leap.Bytes.LeapAsm", namespace="Leap.Bytes.LeapAsm", title="The binary `leap-asm` as a whole file",
        sections=((".text", "startText", "StartText"),
                  (".rodata", "startRodata", "StartRodata"),
                  (".hand.text", "text", "Text"),
                  (".hand.rodata", "rodata", "Rodata")),
        entry=".text"),
}


class Refusal(Exception):
    pass


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def compress(h, block):
    """One block of SHA-256. Only the numbers written into the FileSha theorems come from it; Lean checks them."""
    w = [int.from_bytes(block[4 * t:4 * t + 4], "big") for t in range(16)]
    for t in range(16, 64):
        s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >> 3)
        s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >> 10)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & M32)
    a, b, c, d, e, f, g, hh = h
    for t in range(64):
        t1 = (hh + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & M32 & g)) + K[t] + w[t]) & M32
        t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) & M32
        a, b, c, d, e, f, g, hh = (t1 + t2) & M32, a, b, c, (d + t1) & M32, e, f, g
    return [(x + y) & M32 for x, y in zip(h, (a, b, c, d, e, f, g, hh))]


def packed(h):
    n = 0
    for x in h:
        n = (n << 32) | x
    return n


def states(data):
    """The hash value after every PART whole chunks of the file (and after the last whole chunk)."""
    whole = len(data) // CHUNK
    h = list(IV)
    out = []          # (first chunk, chunks, value before, value after)
    q = 0
    while q < whole:
        n = min(PART, whole - q)
        before = packed(h)
        for o in range(q * CHUNK, (q + n) * CHUNK, 64):
            h = compress(h, data[o:o + 64])
        out.append((q, n, before, packed(h)))
        q += n
    return out, whole


def program_headers(data):
    """The ELF-64 header fields and program headers of the file, read here once more (with p_paddr); the theorems
    file_elf and file_segments have Lean's kernel read them from the bytes again."""
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise Refusal("not an ELF64 little-endian file")
    e_type, e_machine, _v, e_entry, e_phoff, _shoff, _flags, _ehsize, e_phentsize, e_phnum = struct.unpack_from(
        "<HHIQQQIHHH", data, 16)
    segs = []
    for i in range(e_phnum):
        t, fl, off, va, pa, fsz, msz, al = struct.unpack_from("<IIQQQQQQ", data, e_phoff + i * e_phentsize)
        segs.append(dict(type=t, flags=fl, offset=off, vaddr=va, paddr=pa, filesz=fsz, memsz=msz, align=al))
    return dict(type=e_type, machine=e_machine, entry=e_entry, phoff=e_phoff, phentsize=e_phentsize,
                phnum=e_phnum), segs


def lean_head(title, binary_name, sha, imports, what):
    return ("module\n\n" + "".join("public import %s\n" % m for m in imports) + "\n"
            "/-!\n# " + title + "\n\n"
            "Written by `checker/maker/file_lean.py` from `" + binary_name + "`,\n"
            "sha256 `" + sha + "`. Not to be edited:\n"
            "`python3 -I -B checker/maker/file_lean.py --check` compares this file with what the script writes.\n\n"
            + what + "\n-/\n\n")


def names_list(names):
    """`a`, `a and b`, `a, b and c`."""
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]


def make(b):
    """The Lean files of a binary of the table: {name under the binary's folder: text}."""
    binary_name, module, namespace = b["file"], b["module"], b["namespace"]
    with open(os.path.join(TOP, binary_name), "rb") as f:
        data = f.read()
    sha = hashlib.sha256(data).hexdigest()
    with open(os.path.join(TOP, b["sums"])) as f:
        if not any(line.split() == [sha, os.path.basename(binary_name)] for line in f):
            raise Refusal("%s has no line '%s  %s'" % (b["sums"], sha, os.path.basename(binary_name)))
    elf = elf64.Elf(data, symbols=False)
    hdr, segments = program_headers(data)
    size = len(data)
    nchunks = (size + CHUNK - 1) // CHUNK

    # the sections: their bytes are in the section data files; here only where they are
    secs = []
    for sec_name, const, mod in b["sections"]:
        s = elf.section(sec_name)
        if s is None:
            raise Refusal("no section " + sec_name)
        if s.offset % CHUNK:
            raise Refusal("%s: its offset 0x%x in the file is not a multiple of %d" % (sec_name, s.offset, CHUNK))
        seg = [i for i, g in enumerate(segments)
               if g["type"] == elf64.PT_LOAD and g["offset"] == s.offset and g["vaddr"] == s.addr
               and g["filesz"] == s.size and g["memsz"] == s.size]
        if len(seg) != 1:
            raise Refusal("%s: not exactly one loaded segment is this section" % sec_name)
        secs.append(dict(name=sec_name, const=const, mod=mod, off=s.offset, size=s.size, addr=s.addr, seg=seg[0],
                         flags=segments[seg[0]]["flags"]))
    secs.sort(key=lambda s: s["off"])
    for s, t in zip(secs, secs[1:]):
        if s["off"] + s["size"] > t["off"]:
            raise Refusal("%s and %s overlap in the file" % (s["name"], t["name"]))

    # the entry: the address of the first instruction a process of the file executes is the address of a section
    entry = None
    if b["entry"] is not None:
        entry = [s for s in secs if s["name"] == b["entry"]]
        if len(entry) != 1:
            raise Refusal("the entry section %s is not a section of the table's line" % b["entry"])
        entry = entry[0]
        if hdr["entry"] != entry["addr"]:
            raise Refusal("the entry address 0x%x is not the address 0x%x of %s"
                          % (hdr["entry"], entry["addr"], entry["name"]))

    # the rest: the file with the sections' bytes as 0, the chunks that are not all a section's
    rest = bytearray(data)
    covered = set()
    for s in secs:
        rest[s["off"]:s["off"] + s["size"]] = bytes(s["size"])
        covered.update(range(s["off"] // CHUNK, (s["off"] + s["size"]) // CHUNK))
    pieces, q = [], 0           # (first chunk, [chunk numbers])
    while q < nchunks:
        if q in covered:
            q += 1
            continue
        start = q
        while q < nchunks and q not in covered and q - start < CHUNKS:
            q += 1
        pieces.append((start, [int.from_bytes(rest[c * CHUNK:(c + 1) * CHUNK], "little") for c in range(start, q)]))

    files = {}
    ns_open = "namespace %s\n\n" % namespace
    ns_close = "end %s\n" % namespace

    # File.lean
    out = [lean_head(b["title"], binary_name, sha,
                     ["Leap.Bytes.File"] + ["%s.%s" % (module, s["mod"]) for s in secs],
                     "`file`: the %d bytes of the file. The bytes of the section%s %s are in the data file%s of\n"
                     "%s; every other byte is here, in %d pieces (`fileRest0`, ..): the\n"
                     "number of a piece's first chunk and its chunks, %d bytes to a chunk, each chunk one number\n"
                     "(byte `k` of a chunk `c` is `c / 256 ^ k %% 256`). A byte of a section is 0 in a piece."
                     % (size, "s" if len(secs) != 1 else "", names_list(["`%s`" % s["name"] for s in secs]),
                        "s" if len(secs) != 1 else "", "that section" if len(secs) == 1 else "those sections",
                        len(pieces), CHUNK)),
           "@[expose] public section\n\n", ns_open]
    for k, (start, cs) in enumerate(pieces):
        out.append("/-- Piece %d of the rest of `file`: the chunks %d to %d. -/\n" % (k, start, start + len(cs) - 1))
        out.append("def fileRest%d : List Nat := [\n  " % k)
        out.append(",\n  ".join("0x%x" % c for c in cs))
        out.append("]\n\n")
    out.append("/-- The file `%s`: %d bytes. -/\n" % (binary_name, size))
    out.append("def file : File where\n")
    out.append("  size := %d\n" % size)
    out.append("  sections := [%s]\n" % ", ".join("(0x%x, %s)" % (s["off"], s["const"]) for s in secs))
    out.append("  rest := [\n    ")
    out.append(",\n    ".join("(%d, fileRest%d)" % (start, k) for k, (start, _) in enumerate(pieces)))
    out.append("]\n\n" + ns_close)
    files["File.lean"] = "".join(out)

    # FileSha/P<k>.lean and FileSha.lean
    parts, whole = states(data)
    groups = [parts[i:i + PARTS] for i in range(0, len(parts), PARTS)]
    for k, group in enumerate(groups):
        out = [lean_head("The SHA-256 of the file, the chunks %d to %d" % (group[0][0], group[-1][0] + group[-1][1] - 1),
                         binary_name, sha, ["%s.File" % module],
                         "File %d of %d. Each theorem says what the hash value is after %d more chunks of `file` "
                         "(16 blocks to a\nchunk); Lean's kernel checks it by running `Leap.Bytes.Sha256.hashChunks`."
                         % (k + 1, len(groups), PART)),
               "public section\n\n", "namespace %s.FileSha\n\nopen Leap.Bytes\n\n" % namespace]
        for (q, n, before, after) in group:
            out.append("theorem part%d :\n    Sha256.hashChunks file.chunk %d %d\n      0x%064x =\n      0x%064x := by\n"
                       "  decide +kernel\n\n" % (q // PART, n, q, before, after))
        out.append("end %s.FileSha\n" % namespace)
        files["FileSha/P%02d.lean" % k] = "".join(out)
    out = [lean_head("The SHA-256 of the file, the whole chunks", binary_name, sha,
                     ["%s.FileSha.P%02d" % (module, k) for k in range(len(groups))],
                     "`chunks_hash`: the hash value after the %d whole chunks of `file`, from the %d theorems of\n"
                     "`FileSha/`, each of which starts where the one before it ended." % (whole, len(parts))),
           "public section\n\n", "namespace %s.FileSha\n\nopen Leap.Bytes\n\n" % namespace]
    done = 0
    for i, (q, n, before, after) in enumerate(parts):
        if i == 0:
            out.append("theorem upTo%d : Sha256.hashChunks file.chunk %d 0 Sha256.iv =\n    0x%064x := part0\n\n"
                       % (n, n, after))
        else:
            out.append("theorem upTo%d : Sha256.hashChunks file.chunk %d 0 Sha256.iv =\n    0x%064x :=\n"
                       "  Sha256.hashChunks_append (m := %d) (n := %d) (q := 0) (q' := %d) rfl rfl upTo%d part%d\n\n"
                       % (done + n, done + n, after, done, n, q, done, i))
        done += n
    final = parts[-1][3] if parts else packed(IV)
    out.append("/-- **The hash value after the %d whole chunks of the file.** -/\n" % whole)
    out.append("theorem chunks_hash : Sha256.hashChunks file.chunk %d 0 Sha256.iv =\n    0x%064x := %s\n\n"
               % (whole, final, "upTo%d" % done if parts else "rfl"))
    out.append("end %s.FileSha\n" % namespace)
    files["FileSha.lean"] = "".join(out)

    # FileTheorems.lean
    def seg_term(g):
        return "⟨0x%x, %d, 0x%x, 0x%x, 0x%x, 0x%x, 0x%x, 0x%x⟩" % (
            g["type"], g["flags"], g["offset"], g["vaddr"], g["paddr"], g["filesz"], g["memsz"], g["align"])
    flag_words = {4: "read", 5: "read and execute", 6: "read and write", 7: "read, write and execute"}
    out = [lean_head("The data files are the binary: its SHA-256, its headers, its segments", binary_name, sha,
                     ["%s.FileSha" % module],
                     "What these theorems say, together: the bytes that Lean holds of `%s`\n"
                     "(`file`: the data files of the sections and `File.lean`) are %d bytes whose SHA-256 is the\n"
                     "sha256 above; read as an ELF-64 file they have %d program headers; and each of the sections\n"
                     "%s is exactly one loaded segment of that file: its address, its size, its bytes.%s\n\n"
                     "So that the section data files hold the bytes the loader puts at those addresses rests on:\n"
                     "the file you run has that sha256 (`sha256sum`); `Leap/Bytes/Sha256.lean` is SHA-256, and two\n"
                     "different files do not have the same SHA-256; `Leap/Bytes/File.lean` reads the headers as the\n"
                     "ELF format says; and the loader does what the headers say. `checker/maker/bytes_lean.py` and\n"
                     "this script's own reading of the file are not trusted: Lean's kernel checks every theorem\n"
                     "below by evaluation, with no axiom but `propext` and `Quot.sound`."
                     % (binary_name, size, len(segments), names_list(["`%s`" % s["name"] for s in secs]),
                        "" if entry is None else
                        "\nThe address of the file's first instruction is the address of the section `%s`." % entry["name"])),
           "public section\n\n", ns_open, "open Leap.Bytes\n\n"]
    out.append("/-- **The bytes Lean holds of the file have the file's SHA-256**, and there are %d of them. -/\n" % size)
    out.append("theorem file_sha256 :\n    file.sha256 = 0x%s ∧ file.size = %d := by\n" % (sha, size))
    out.append("  refine ⟨?_, by decide +kernel⟩\n")
    out.append("  rw [File.sha256, Sha256.sha256_of_chunks (chunk := file.chunk) (size := file.size) (n := %d)\n"
               "    (by decide +kernel) FileSha.chunks_hash]\n" % whole)
    out.append("  decide +kernel\n\n")
    out.append("/-- **The file is a 64-bit ELF executable for x86-64**: its first instruction is at `0x%x`, and its\n"
               "%d program headers of %d bytes are at the offset %d. -/\n"
               % (hdr["entry"], hdr["phnum"], hdr["phentsize"], hdr["phoff"]))
    out.append("theorem file_elf :\n    file.isElf64 = true ∧ file.etype = %d ∧ file.machine = %d ∧ file.entry = 0x%x ∧\n"
               "      file.phoff = %d ∧ file.phentsize = %d ∧ file.phnum = %d := by\n  decide +kernel\n\n"
               % (hdr["type"], hdr["machine"], hdr["entry"], hdr["phoff"], hdr["phentsize"], hdr["phnum"]))
    if entry is not None:
        out.append("/-- **A process of the file starts at the first byte of the section `%s`**: the address of the file's\n"
                   "first instruction (`e_entry`) is the address of `%s`, `0x%x`. -/\n"
                   % (entry["name"], entry["const"], entry["addr"]))
        out.append("theorem file_entry :\n    file.entry = %s.addr := by\n  decide +kernel\n\n" % entry["const"])
    out.append("/-- **The program headers of the file**: type, flags, offset in the file, address, physical address,\n"
               "bytes in the file, bytes in memory, alignment. -/\n")
    out.append("theorem file_segments :\n    file.segments = [\n      ")
    out.append(",\n      ".join(seg_term(g) for g in segments))
    out.append("] := by\n  decide +kernel\n\n")
    for s in secs:
        out.append("/-- **The section `%s` is the loaded segment %d of the file**: %d bytes at the offset `0x%x`,\n"
                   "loaded at `0x%x` to %s. The section's data file holds exactly those bytes. -/\n"
                   % (s["name"], s["seg"], s["size"], s["off"], s["addr"], flag_words.get(s["flags"], "flags %d" % s["flags"])))
        out.append("theorem %s_is_segment :\n    %s.IsSegment file (file.segment %d) ∧ (file.segment %d).flags = %d := by\n"
                   "  decide +kernel\n\n" % (s["const"], s["const"], s["seg"], s["seg"], s["flags"]))
    out.append(ns_close)
    files["FileTheorems.lean"] = "".join(out)
    return files, sha, size, len(pieces), len(parts), secs


def main():
    ap = argparse.ArgumentParser(description="a whole binary as Lean data, and its SHA-256 and headers as theorems")
    ap.add_argument("names", nargs="*", help="binaries of the table (default: all): " + ", ".join(BINARIES))
    ap.add_argument("--check", action="store_true", help="write nothing; compare with the files as they are")
    a = ap.parse_args()
    for name in a.names:
        if name not in BINARIES:
            print("file_lean: no binary '%s' in the table (%s)" % (name, ", ".join(BINARIES)))
            return 2
    different = total = 0
    for name in a.names or list(BINARIES):
        b = BINARIES[name]
        try:
            files, sha, size, npieces, nparts, secs = make(b)
        except (Refusal, ValueError, OSError) as e:
            print("file_lean: %s: refused: %s" % (b["file"], e))
            return 2
        print("file_lean: %s, %d bytes, sha256 %s" % (b["file"], size, sha))
        for s in secs:
            print("file_lean: section %s: %d bytes at the offset 0x%x, segment %d"
                  % (s["name"], s["size"], s["off"], s["seg"]))
        print("file_lean: the rest in %d pieces; the SHA-256 in %d theorems" % (npieces, nparts))
        out = os.path.join(TOP, b["out"])
        differ = 0
        for fname in sorted(files):
            path = os.path.join(out, fname)
            new = files[fname].encode("utf-8")
            if a.check:
                try:
                    with open(path, "rb") as f:
                        old = f.read()
                except OSError:
                    old = None
                if old != new:
                    differ += 1
                    print("file_lean: %s: DIFFERENT" % os.path.relpath(path, TOP))
            else:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "wb") as f:
                    f.write(new)
        if a.check:
            # a file of FileSha/ that the script does not write is a theorem file nobody compared
            sha_dir = os.path.join(out, "FileSha")
            stale = []
            if os.path.isdir(sha_dir):
                stale = [n for n in sorted(os.listdir(sha_dir)) if "FileSha/" + n not in files]
            for n in stale:
                print("file_lean: %s: not written by the script" % os.path.relpath(os.path.join(sha_dir, n), TOP))
            differ += len(stale)
            total += len(stale)
            print("file_lean: %s: %d files: %s"
                  % (b["out"], len(files) + len(stale), "SAME" if differ == 0 else "%d DIFFERENT" % differ))
        else:
            print("file_lean: wrote %d files under %s" % (len(files), b["out"]))
        different += differ
        total += len(files)
    if a.check:
        print("file_lean: %s" % ("PASS" if different == 0 else "FAIL: %d of %d files differ" % (different, total)))
        return 1 if different else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
