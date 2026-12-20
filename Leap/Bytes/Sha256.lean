module

/-!
# SHA-256, as a function that Lean's kernel computes

`sha256 chunk size` is the SHA-256 (FIPS 180-4) of a message of `size` bytes given 1024 bytes at a time: byte `k`
of the number `chunk q` (`chunk q / 256 ^ k % 256`) is byte `1024 * q + k` of the message. The answer is the digest
as one number of 256 bits, the first byte of the digest the highest, so that it reads in hexadecimal as the
digest is usually printed.

The theorems of `Leap/Bytes/Binary/File*.lean` say that the bytes Lean holds of the binary of record have the
SHA-256 of the file `checker/bin/leap`, and those of `Leap/Bytes/LeapAsm/File*.lean` say the same of
`checker/bin/leap-asm`. Lean's kernel checks that by running this function on all of them, so the
function is written for the kernel: every word is a `Nat` below `2 ^ 32`, every step is one of the operations on
numbers that the kernel computes directly (`Nat.add`, `Nat.mod`, `Nat.xor`, `Nat.land`, `Nat.lor`,
`Nat.shiftLeft`, `Nat.shiftRight`), and the state after each block is computed before the next block is entered
(`seq`). No machine word, no array.

**This file is trusted, and nothing proves it**: it is the claim that this function is SHA-256. The names follow
the standard (`ch`, `maj`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`, the constants `K`, the initial
value `iv`), and the theorems at the end are its test vectors: the empty message, `abc`, the standard message of
56 bytes (two blocks), 1024 and 3000 times the letter `a` (one whole chunk; two chunks and a tail of two padded
blocks), checked by the kernel.
-/

@[expose] public section

namespace Leap.Bytes.Sha256

/-- **`k n`, with `n` computed first.** Lean's kernel computes a number before it takes it apart, so the state of
a long computation that passes through `seq` is a number when the next step starts, not a growing term. It is
`k n` (`seq_eq`). -/
def seq (n : Nat) (k : Nat → Nat) : Nat :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem seq_eq (n : Nat) (k : Nat → Nat) : seq n k = k n := by
  cases n <;> rfl

/-! ## The functions of the standard, on words below `2 ^ 32` -/

/-- The low 32 bits. -/
def low (x : Nat) : Nat := Nat.mod x 4294967296

/-- The word `x` twice, side by side (`x + x * 2 ^ 32`): the low 32 bits of this shifted right by `n < 32` are
`x` rotated right by `n`. -/
def twice (x : Nat) : Nat := Nat.add x (Nat.shiftLeft x 32)

/-- `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def ch (x y z : Nat) : Nat := Nat.xor (Nat.land x y) (Nat.land (Nat.xor x 4294967295) z)

/-- `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def maj (x y z : Nat) : Nat := Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

/-- `Σ0(x) = ROTR 2 ⊕ ROTR 13 ⊕ ROTR 22`. -/
def bigSigma0 (x : Nat) : Nat :=
  low (Nat.xor (Nat.xor (Nat.shiftRight (twice x) 2) (Nat.shiftRight (twice x) 13)) (Nat.shiftRight (twice x) 22))

/-- `Σ1(x) = ROTR 6 ⊕ ROTR 11 ⊕ ROTR 25`. -/
def bigSigma1 (x : Nat) : Nat :=
  low (Nat.xor (Nat.xor (Nat.shiftRight (twice x) 6) (Nat.shiftRight (twice x) 11)) (Nat.shiftRight (twice x) 25))

/-- `σ0(x) = ROTR 7 ⊕ ROTR 18 ⊕ SHR 3`. -/
def smallSigma0 (x : Nat) : Nat :=
  Nat.xor (low (Nat.xor (Nat.shiftRight (twice x) 7) (Nat.shiftRight (twice x) 18))) (Nat.shiftRight x 3)

/-- `σ1(x) = ROTR 17 ⊕ ROTR 19 ⊕ SHR 10`. -/
def smallSigma1 (x : Nat) : Nat :=
  Nat.xor (low (Nat.xor (Nat.shiftRight (twice x) 17) (Nat.shiftRight (twice x) 19))) (Nat.shiftRight x 10)

/-- The constants `K0 .. K47` of the rounds that also extend the message schedule. -/
def K48 : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070]

/-- The constants `K48 .. K63` of the last sixteen rounds. -/
def K16 : List Nat := [
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value `H0 .. H7`, as one number (`H0` the highest word). -/
def iv : Nat := 0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19

/-! ## One block -/

/-- Eight words as one number, the first the highest. -/
def pack (a b c d e f g h : Nat) : Nat :=
  Nat.add (Nat.shiftLeft a 224) (Nat.add (Nat.shiftLeft b 192) (Nat.add (Nat.shiftLeft c 160)
    (Nat.add (Nat.shiftLeft d 128) (Nat.add (Nat.shiftLeft e 96) (Nat.add (Nat.shiftLeft f 64)
      (Nat.add (Nat.shiftLeft g 32) h))))))

/-- The word `i` (0 the highest) of eight words packed as one number. -/
def word (s i : Nat) : Nat := low (Nat.shiftRight s (Nat.mul 32 (Nat.sub 7 i)))

/-- One round on the working variables `a .. h` with the constant `k` and the schedule word `w`: the new `a` and
the new `e` (the others move down one place). -/
def newA (a b c e f g h k w : Nat) : Nat :=
  low (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 e)) (ch e f g)) k) w)
    (Nat.add (bigSigma0 a) (maj a b c)))

def newE (d e f g h k w : Nat) : Nat :=
  low (Nat.add d (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 e)) (ch e f g)) k) w))

/-- **The last sixteen rounds**: the schedule words `w0 .. w15` are used up, one a round; the result is the working
variables, packed. -/
def rounds16 : List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → Nat
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h => pack a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 0
      (newA a b c e f g h k w0) a b c (newE d e f g h k w0) e f g

/-- **The first forty-eight rounds**: round `t` uses the schedule word `w0 = W t` and computes the word
`W (t + 16) = σ1(W (t + 14)) + W (t + 9) + σ0(W (t + 1)) + W t`, which takes the last place. -/
def rounds48 : List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → Nat
  | [], w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 K16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds48 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (low (Nat.add (Nat.add (Nat.add (smallSigma1 w14) w9) (smallSigma0 w1)) w0))
      (newA a b c e f g h k w0) a b c (newE d e f g h k w0) e f g

/-- A word of four bytes with its bytes in the other order. -/
def swap32 (x : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.mod x 256) 24) (Nat.shiftLeft (Nat.mod (Nat.shiftRight x 8) 256) 16))
    (Nat.shiftLeft (Nat.mod (Nat.shiftRight x 16) 256) 8)) (Nat.shiftRight x 24)

/-- **The message word `t` of a block** of 64 bytes given as one number, its first byte the lowest: the four bytes
`4 t .. 4 t + 3`, the first the highest (the standard reads a word with its first byte highest). -/
def mword (blk t : Nat) : Nat := swap32 (low (Nat.shiftRight blk (Nat.mul 32 t)))

/-- **The hash value after one more block**: the sixty-four rounds from the hash value `s` on the block `blk`,
and the working variables added to `s` word by word. -/
def hashBlock (blk s : Nat) : Nat :=
  let v := rounds48 K48
    (mword blk 0) (mword blk 1) (mword blk 2) (mword blk 3) (mword blk 4) (mword blk 5) (mword blk 6) (mword blk 7)
    (mword blk 8) (mword blk 9) (mword blk 10) (mword blk 11) (mword blk 12) (mword blk 13) (mword blk 14)
    (mword blk 15)
    (word s 0) (word s 1) (word s 2) (word s 3) (word s 4) (word s 5) (word s 6) (word s 7)
  pack (low (Nat.add (word s 0) (word v 0))) (low (Nat.add (word s 1) (word v 1)))
    (low (Nat.add (word s 2) (word v 2))) (low (Nat.add (word s 3) (word v 3)))
    (low (Nat.add (word s 4) (word v 4))) (low (Nat.add (word s 5) (word v 5)))
    (low (Nat.add (word s 6) (word v 6))) (low (Nat.add (word s 7) (word v 7)))

/-! ## Many blocks -/

/-- **The hash value after `n` more blocks**, the blocks given as one number `c`, the first block its low 64
bytes. -/
def hashBlocks : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | n + 1, c, s =>
    seq (hashBlock (Nat.mod c (Nat.pow 2 512)) s)
      (hashBlocks n (Nat.shiftRight c 512))

/-- **The hash value after the `n` chunks `q, q + 1, ..`** of 1024 bytes (16 blocks) each. -/
def hashChunks (chunk : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | n + 1, q, s => seq (hashBlocks 16 (chunk q) s) (hashChunks chunk n (q + 1))

/-- The blocks that the last `r` bytes of a message take with the padding: the byte `0x80` and eight bytes of
length have to fit after them. -/
def padBlocks (r : Nat) : Nat := (r + 9 + 63) / 64

/-- **The end of a message, padded**: the last `r` bytes `last` (as a number, the first byte the lowest), the
byte `0x80`, zero bytes up to eight bytes before the end of the last block, and the length of the whole message
in bits as eight bytes, the highest first. -/
def padded (last r size : Nat) : Nat :=
  let bits := 8 * size % 2 ^ 64
  last + 0x80 * 256 ^ r +
    (swap32 (bits / 2 ^ 32) + swap32 (bits % 2 ^ 32) * 2 ^ 32) * 256 ^ (64 * padBlocks r - 8)

/-- **The digest, from the hash value `s` after the whole chunks**: the rest of the message, padded. -/
def finish (chunk : Nat → Nat) (size s : Nat) : Nat :=
  hashBlocks (padBlocks (size % 1024)) (padded (chunk (size / 1024) % 256 ^ (size % 1024)) (size % 1024) size) s

/-- **SHA-256** of the `size` bytes that `chunk` gives 1024 at a time. -/
def sha256 (chunk : Nat → Nat) (size : Nat) : Nat :=
  finish chunk size (hashChunks chunk (size / 1024) 0 iv)

/-! ## Putting parts together -/

/-- The chunks `q .. q + m - 1` and then the chunks `q + m .. q + m + n - 1`. -/
theorem hashChunks_add (chunk : Nat → Nat) (m n q s : Nat) :
    hashChunks chunk (m + n) q s = hashChunks chunk n (q + m) (hashChunks chunk m q s) := by
  induction m generalizing q s with
  | zero => simp [hashChunks]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [hashChunks, seq_eq]
    rw [ih, show q + 1 + m = q + (m + 1) by omega]

/-- Two runs of chunks, one after the other, as they are stated for a file: `q' = q + m` and `mn = m + n` are
computed. -/
theorem hashChunks_append {chunk : Nat → Nat} {m n q q' mn s t u : Nat} (hq : q + m = q') (hmn : m + n = mn)
    (h₁ : hashChunks chunk m q s = t) (h₂ : hashChunks chunk n q' t = u) : hashChunks chunk mn q s = u := by
  subst hq hmn
  rw [hashChunks_add, h₁, h₂]

/-- The digest from the hash value after the whole chunks. -/
theorem sha256_of_chunks {chunk : Nat → Nat} {size n s : Nat} (hn : size / 1024 = n)
    (h : hashChunks chunk n 0 iv = s) : sha256 chunk size = finish chunk size s := by
  unfold sha256
  rw [hn, h]

/-! ## Test vectors

The first three are the examples of the standard's own test data (the empty message; `abc`; the message of 56
bytes that takes two blocks). The last two are 1024 and 3000 times the letter `a`: one whole chunk and an empty
rest; two whole chunks and a rest of 952 bytes that takes sixteen blocks with its padding. `sha256sum` gives the
same for each (`printf abc | sha256sum`; `printf 'a%.0s' $(seq 3000) | sha256sum`). -/

/-- The bytes `bs` as one number, the first byte the lowest. -/
def ofBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * ofBytes bs

/-- 1024 bytes that are all the letter `a` (`0x61`): `0x61 * (256 ^ 1024 - 1) / 255`. -/
def letterA : Nat := 0x61 * ((256 ^ 1024 - 1) / 255)

/-- The empty message. -/
theorem sha256_empty :
    sha256 (fun _ => 0) 0 = 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  decide +kernel

/-- `abc`. -/
theorem sha256_abc :
    sha256 (fun _ => ofBytes [0x61, 0x62, 0x63]) 3 =
      0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

/-- `abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq`: 56 bytes, two blocks with the padding. -/
theorem sha256_two_blocks :
    sha256 (fun _ => ofBytes [
  0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65, 0x63, 0x64, 0x65, 0x66, 0x64, 0x65,
  0x66, 0x67, 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69, 0x67, 0x68, 0x69, 0x6a,
  0x68, 0x69, 0x6a, 0x6b, 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d, 0x6b, 0x6c,
  0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f, 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71]) 56 =
      0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 := by
  decide +kernel

/-- 1024 times `a`: one whole chunk. -/
theorem sha256_a1024 :
    sha256 (fun _ => letterA) 1024 = 0x2edc986847e209b4016e141a6dc8716d3207350f416969382d431539bf292e4a := by
  decide +kernel

/-- 3000 times `a`: two whole chunks and 952 bytes. -/
theorem sha256_a3000 :
    sha256 (fun _ => letterA) 3000 = 0x556ac82f23f64d2f41b3fb3b9a171791364021aa95c0af6df9e2b5e1d88c8038 := by
  decide +kernel

end Leap.Bytes.Sha256
