"""sha_witness.py: the data with which Lean's kernel checks the SHA-256 of a long file fast (Doppio/Bytes/Sha256Fast.lean).

The witness of a run of chunks (1024 bytes each) is the hash value before and after every chunk, as four numbers. Lane j
(the bits 64 j .. 64 j + 63) of the number i holds the words 2 i (the low 32 bits) and 2 i + 1 (the high 32 bits) of the
hash value after j chunks of the run. A number is written as several literals, the lowest first.

Used by bytes_layer.py. Nothing here is trusted: the check in Lean fails on wrong numbers.
"""
import struct

CHUNK = 1024  # the bytes of a chunk
ROW = 128  # the lanes of one literal (2048 hexadecimal digits: Sha256.Fast.join) and of one row of the check

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

IV = (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)


def compress(state, block):
    """The hash value after one more block of 64 bytes."""
    w = list(struct.unpack(">16I", block))
    for t in range(16, 64):
        x, y = w[t - 15], w[t - 2]
        s0 = ((x >> 7) | (x << 25)) ^ ((x >> 18) | (x << 14)) ^ (x >> 3)
        s1 = ((y >> 17) | (y << 15)) ^ ((y >> 19) | (y << 13)) ^ (y >> 10)
        w.append((w[t - 16] + (s0 & 0xffffffff) + w[t - 7] + (s1 & 0xffffffff)) & 0xffffffff)
    a, b, c, d, e, f, g, h = state
    for k, m in zip(K, w):
        s1 = ((e >> 6) | (e << 26)) ^ ((e >> 11) | (e << 21)) ^ ((e >> 25) | (e << 7))
        t1 = h + (s1 & 0xffffffff) + (((f ^ g) & e) ^ g) + k + m
        s0 = ((a >> 2) | (a << 30)) ^ ((a >> 13) | (a << 19)) ^ ((a >> 22) | (a << 10))
        t2 = (s0 & 0xffffffff) + ((a & (b ^ c)) ^ (b & c))
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & 0xffffffff, c, b, a, (t1 + t2) & 0xffffffff
    return tuple((x + y) & 0xffffffff for x, y in zip(state, (a, b, c, d, e, f, g, h)))


def states(data):
    """The hash values before and after every whole chunk of `data`, the initial value first."""
    out = [IV]
    for o in range(0, len(data) // CHUNK * CHUNK, CHUNK):
        s = out[-1]
        for b in range(o, o + CHUNK, 64):
            s = compress(s, data[b:b + 64])
        out.append(s)
    return out


def packed(state):
    """A hash value as 32 bytes, the first word first."""
    return b"".join(struct.pack(">I", x) for x in state)


def cuts(n, parts):
    """`n` chunks cut into at most `parts` runs (first chunk, number of chunks), the cuts at multiples of 128 (the check
    works in rows of 128 chunks)."""
    rows = (n + ROW - 1) // ROW
    ends = sorted({min(n, ROW * -(-rows * (i + 1) // parts)) for i in range(parts)}) if n else [0]
    return [(q, e - q) for q, e in zip([0] + ends, ends)]


def witness(sts, q, n):
    """The four numbers of the witness of the chunks q .. q + n - 1, each as the list of its literals (ROW lanes each,
    the lowest first)."""
    out = []
    for i in range(4):
        raw = b"".join(struct.pack("<II", s[2 * i], s[2 * i + 1]) for s in sts[q:q + n + 1])
        out.append([int.from_bytes(raw[o:o + 8 * ROW], "little") for o in range(0, len(raw), 8 * ROW)])
    return out


def witness_lean(pieces, name):
    """The Lean definition of a witness."""
    fields = ["  %s := [\n%s]" % (f, ",\n".join("    0x%x" % p for p in ps))
              for f, ps in zip(("ab", "cd", "ef", "gh"), pieces)]
    return "def %s : Sha256.Fast.Witness where\n%s\n" % (name, "\n".join(fields))
