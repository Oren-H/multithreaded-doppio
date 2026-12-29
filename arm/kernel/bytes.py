"""bytes.py: the bytes of doppio-arm as Lean data, and its SHA-256 as theorems for Lean's kernel.

usage: python3 -I -B arm/kernel/bytes.py BINARY OUT

Writes into the folder OUT: Rows0.lean to Rows5.lean (1024 bytes to a number, 64 numbers to a row), Data.lean (the value
`X86Arm.Binary.file`, its four loaded segments and what the parts need of them) and Sha.lean (`file_sha256`). NOTHING THAT
IT WRITES IS TRUSTED: `file_sha256` has Lean's kernel compute the SHA-256 of the bytes written here. The witnesses are made by
the release's own sha_witness.py.
"""
import hashlib
import os
import struct
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../checker/maker"))
import sha_witness  # noqa: E402

CHUNK, CHUNKS, FILES, SHA_PART = 1024, 64, 6, 1536


def lean(title, imports, body, namespace="X86Arm.Binary"):
    return "".join("import %s\n" % m for m in imports) + "\n/-! # %s\n\nWritten by `arm/kernel.sh`; not to be edited. -/\n\n" \
        "namespace %s\n\n%s\nend %s\n" % (title, namespace, body, namespace)


def main(binary, out):
    data = open(binary, "rb").read()
    digest = hashlib.sha256(data).hexdigest()

    def put(name, text):
        with open(os.path.join(out, name), "w") as f:
            f.write(text)

    chunks = ["0x%x" % int.from_bytes(data[i:i + CHUNK], "little") for i in range(0, len(data), CHUNK)]
    rows = [chunks[i:i + CHUNKS] for i in range(0, len(chunks), CHUNKS)]
    per = -(-len(rows) // FILES)
    for k in range(FILES):
        put("Rows%d.lean" % k, lean("The bytes of the binary: file %d" % k, [], "".join(
            "def row%d : List Nat := [\n  %s]\n\n" % (per * k + j, ",\n  ".join(r)) for j, r in enumerate(rows[per * k:per * (k + 1)]))))

    phoff, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    segments = []
    for i in range(count):
        kind, flags, offset, addr, _, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + i * size)
        if kind == 1:
            segments.append((kind, flags, offset, addr, filesz, memsz))
    body = "/-- **The program file `arm/bin/doppio-arm`**: every byte of it. -/\ndef file : Doppio.File where\n  size := %d\n  rows := [%s]\n\n" % (
        len(data), ",\n    ".join(", ".join("row%d" % j for j in range(i, min(i + 8, len(rows)))) for i in range(0, len(rows), 8)))
    body += "/-- Every number of the file is a number of 1024 bytes. -/\ntheorem file_wf : file.WF := Doppio.File.wf_of_ok (by decide +kernel)\n\n"
    for k, g in enumerate(segments):
        body += "def g%d : Doppio.Segment := ⟨%d, %d, 0x%x, 0x%x, %d, %d⟩\n\n" % ((k,) + g)
        if g[1] & 1:
            body += "theorem g%d_code : X86Arm.Kernel.codeAt file g%d = true := by decide +kernel\n\n" % (k, k)
        else:
            body += "theorem g%d_data : file.loaded.contains g%d = true := by decide +kernel\n\n" % (k, k)
    body += "/-- The segments lie one after the other, below `2 ^ 32`. -/\n" \
        "theorem file_order : X86Arm.Bytes.inOrder file.loaded = true := by decide +kernel\n"
    put("Data.lean", lean("The binary as a value, and its segments",
                          ["X86Arm.Kernel.Fast"] + ["X86ArmBinary.Rows%d" % k for k in range(FILES)], body))

    states = sha_witness.states(data)
    n = len(data) // CHUNK
    runs = sha_witness.cuts(n, max(1, -(-n // SHA_PART)))
    value = ["0x" + sha_witness.packed(states[q]).hex() for q, _ in runs] + ["0x" + sha_witness.packed(states[n]).hex()]
    body = "open Doppio Doppio.Bytes\n\n"
    chain = "sha_part0"
    for k, (q, m) in enumerate(runs):
        body += sha_witness.witness_lean(sha_witness.witness(states, q, m), "shaWitness%d" % k) + "\n"
        body += "theorem sha_part%d : Sha256.hashChunks file.chunk %d %d\n    %s =\n    %s :=\n" \
            "  File.hashChunks_of_check (w := shaWitness%d) (by decide +kernel) (by decide +kernel)\n\n" % (k, m, q, value[k], value[k + 1], k)
        if k:
            chain = "(Sha256.hashChunks_append (q := 0) (q' := %d) (mn := %d) rfl rfl\n    %s sha_part%d)" % (q, q + m, chain, k)
    body += "/-- The number that `sha256sum` prints. -/\ndef digest : Nat := 0x%s\n\n/-- **The SHA-256 of the file.** -/\ntheorem file_sha256 : file.sha256 = digest :=\n" \
        "  File.sha256_of_parts\n    %s\n    (by decide +kernel)\n\n#print axioms file_sha256\n" % (digest, chain)
    put("Sha.lean", lean("The SHA-256 of the binary", ["Doppio.Bytes.FileSha", "X86ArmBinary.Data"], body))
    print("%d bytes, sha256 %s" % (len(data), digest))


if __name__ == "__main__":
    main(*sys.argv[1:])
