module

public import Doppio.Bytes.Sha256

/-!
# The SHA-256 of a long file, checked by Lean's kernel in about a second

`Sha256.sha256` (`Doppio/Bytes/Sha256.lean`) is the definition: one word at a time, one block after the other. Run by
Lean's kernel on a file of 3 MB it takes eight minutes and about 155 million evaluated terms. `fastCheck` answers the
same question with about 90,000, and `sha256_of_fast`, at the end, proves that its `true` means what the
definition says. **Nothing in this file is trusted**: with a wrong definition here the theorem could not be proved,
and with a wrong witness the check is `false`.

## How the check works

* **The witness** is the hash value before and after every chunk of 1024 bytes (16 blocks). With these given, no
  chunk has to wait for the one before it: the check is that each chunk leads from the hash value before it to the
  hash value after it, and all chunks can be checked at the same time.
* **Lanes.** A number holds one word of every chunk: lane `j` (the bits `64 j .. 64 j + 63`, `lane x j`) holds the
  word of chunk `j`. A word is below `2 ^ 32`, so sums of a few words and `x + x * 2 ^ 32` (for the rotations)
  stay inside the lane, and ONE operation of the kernel on two numbers is the operation on the words of all
  chunks. So the 16 * 64 rounds are run once, on numbers of 2916 lanes for a file of 3 MB, and not 2916 times.
* **The message words** (`columns`). The chunks are rows of 128 words of 64 bits, and the rounds need the
  columns: a number that holds the word `i` of every chunk. The chunks are dealt out to 128 numbers (chunk `j` goes to
  the number `j % 128`, at the row `j / 128`; `deal`), and then rows and columns are exchanged in seven steps, as a
  bit matrix is transposed (`transpose`).
* The rest of the file after the last whole chunk, with the padding, is left to the definition (`Sha256.finish`).

Every number that is used again after a step is computed before it is passed on (`seq`), so that the kernel holds
numbers and not growing terms. The operations are `Nat.add`, `Nat.land`, .. by name: the kernel computes them
directly.

## One check or several

A checker keeps every number of an evaluation until the theorem is done: about 1.3 GB for one check of a file of
3 MB, whatever the number of blocks between two hash values of the witness. `check` is the same check for a run of
chunks, `File.hashChunks_of_check` and `File.sha256_of_parts` (`Doppio/Bytes/FileSha.lean`) put the runs together, and each run needs its share of
the memory (and about 65,000 evaluated terms). Two runs are enough for a file of 3 MB: Doppio empties its working
memory between two theorems once it is three quarters full, so a theorem that needs less than a quarter of it (1.2 GB
with `--work-gib 14`) always finds room.
-/

public section

namespace Doppio.Bytes.Sha256.Fast

@[expose] section

/-- `k n`, with `n` computed first: `Sha256.seq` for a result of any type. -/
def seq {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-! ## The functions of the standard, on every lane at once

`O` holds 1 in each of the `n` lanes, `M` holds `2 ^ 32 - 1`, `F` holds 255. -/

/-- `n` lanes that hold 1 each: `(2 ^ (64 n) - 1) / (2 ^ 64 - 1)`. -/
def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 n)) 1) 18446744073709551615

/-- `Sha256.twice`, with one operation. -/
def double (x : Nat) : Nat := Nat.mul x 4294967297

/-- `Σ0`. -/
def bigSigma0 (M x : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.xor (Nat.shiftRight (double x) 2) (Nat.shiftRight (double x) 13))
    (Nat.shiftRight (double x) 22)) M

/-- `Σ1`. -/
def bigSigma1 (M x : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.xor (Nat.shiftRight (double x) 6) (Nat.shiftRight (double x) 11))
    (Nat.shiftRight (double x) 25)) M

/-- `σ0`. -/
def smallSigma0 (M x : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.xor (Nat.shiftRight (double x) 7) (Nat.shiftRight (double x) 18)) (Nat.shiftRight x 3)) M

/-- `σ1`. -/
def smallSigma1 (M x : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.xor (Nat.shiftRight (double x) 17) (Nat.shiftRight (double x) 19)) (Nat.shiftRight x 10)) M

/-- `Ch`, with three operations. -/
def ch (x y z : Nat) : Nat := Nat.xor (Nat.land (Nat.xor y z) x) z

/-- `Maj`, with three operations a round: `y ⊕ z` of this round is `x ⊕ y` of the round before. -/
def maj (x y z : Nat) : Nat := Nat.xor (Nat.land (Nat.xor x y) (Nat.xor y z)) y

/-- `Sha256.newA`. -/
def newA (M a b c e f g h k w : Nat) : Nat :=
  Nat.land (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 M e)) (ch e f g)) k) w)
    (Nat.add (bigSigma0 M a) (maj a b c))) M

/-- `Sha256.newE`. -/
def newE (M d e f g h k w : Nat) : Nat :=
  Nat.land (Nat.add d (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 M e)) (ch e f g)) k) w)) M

/-- The next word of the message schedule. -/
def newW (M w0 w1 w9 w14 : Nat) : Nat :=
  Nat.land (Nat.add (Nat.add (Nat.add (smallSigma1 M w14) w9) (smallSigma0 M w1)) w0) M

/-- The eight words of a hash value, each with one lane per chunk. -/
structure St where
  (a b c d e f g h : Nat)

/-- `Sha256.rounds16`. -/
def rounds16 (O M : Nat) :
    List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → St
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h => ⟨a, b, c, d, e, f, g, h⟩
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 O M ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 0
      (newA M a b c e f g h (Nat.mul O k) w0) a b c (newE M d e f g h (Nat.mul O k) w0) e f g

/-- `Sha256.rounds48`. -/
def rounds48 (O M : Nat) :
    List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → St
  | [], w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 O M K16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds48 O M ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (newW M w0 w1 w9 w14)
      (newA M a b c e f g h (Nat.mul O k) w0) a b c (newE M d e f g h (Nat.mul O k) w0) e f g

/-- **A message word of every chunk**: the four bytes from the bit `i` on of every lane of `v`, the first the
highest (`i` is 0 or 32). -/
def swapAt (F v i : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight v i) F) 24)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight v (Nat.add i 8)) F) 16))
    (Nat.shiftLeft (Nat.land (Nat.shiftRight v (Nat.add i 16)) F) 8)) (Nat.land (Nat.shiftRight v (Nat.add i 24)) F)

/-- The working variables `t` added to the hash value `s`. -/
def St.plus (M : Nat) (s t : St) : St :=
  match t with
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    ⟨Nat.land (Nat.add s.a a) M, Nat.land (Nat.add s.b b) M, Nat.land (Nat.add s.c c) M,
      Nat.land (Nat.add s.d d) M, Nat.land (Nat.add s.e e) M, Nat.land (Nat.add s.f f) M,
      Nat.land (Nat.add s.g g) M, Nat.land (Nat.add s.h h) M⟩

/-- `Sha256.hashBlock`: one more block of every chunk. `v0 .. v7` hold its words of 64 bits. -/
def block (O M F v0 v1 v2 v3 v4 v5 v6 v7 : Nat) (s : St) : St :=
  s.plus M (rounds48 O M K48 (swapAt F v0 0) (swapAt F v0 32) (swapAt F v1 0) (swapAt F v1 32)
    (swapAt F v2 0) (swapAt F v2 32) (swapAt F v3 0) (swapAt F v3 32) (swapAt F v4 0) (swapAt F v4 32)
    (swapAt F v5 0) (swapAt F v5 32) (swapAt F v6 0) (swapAt F v6 32) (swapAt F v7 0) (swapAt F v7 32)
    s.a s.b s.c s.d s.e s.f s.g s.h)

/-- `k s`, with the eight numbers of `s` computed first. -/
def St.force {α : Type} (s : St) (k : St → α) : α :=
  match s with
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    seq a fun a => seq b fun b => seq c fun c => seq d fun d => seq e fun e => seq f fun f => seq g fun g =>
      seq h fun h => k ⟨a, b, c, d, e, f, g, h⟩

/-- `Sha256.hashBlocks`: `m` more blocks of every chunk, eight numbers of `vs` for each. -/
def blocks (O M F : Nat) : Nat → List Nat → St → St
  | m + 1, v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: vs, s =>
    (block O M F v0 v1 v2 v3 v4 v5 v6 v7 s).force (blocks O M F m vs)
  | _, _, s => s

/-! ## The columns of the message -/

/-- The row `c` (a chunk of 8192 bits) below the rows `x`. -/
def putChunk (c x : Nat) : Nat :=
  Nat.add (Nat.land c (Nat.sub (Nat.shiftLeft 1 8192) 1)) (Nat.shiftLeft x 8192)

/-- One more chunk below each of the first `i` numbers of `xs`. -/
def dealRow : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | i + 1, cs, xs => putChunk (cs.headD 0) (xs.headD 0) :: dealRow i cs.tail xs.tail

/-- **The first `128 r` chunks dealt out to 128 numbers**: chunk `i + 128 * q` is row `q` of the number `i`, at the
lanes `128 q .. 128 q + 127`. -/
def deal : Nat → List Nat → List Nat
  | 0, _ => List.replicate 128 0
  | r + 1, cs => dealRow 128 cs (deal r (cs.drop 128))

/-- `r` rows of 128 lanes, 1 in the first lane of each. -/
def rowOnes : Nat → Nat
  | 0 => 0
  | r + 1 => Nat.add 1 (Nat.shiftLeft (rowOnes r) 8192)

/-- The lanes of `a` and `b` that `M` selects, those of `b` moved up by `s` bits. -/
def zipLo (s M : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => Nat.add (Nat.land a M) (Nat.shiftLeft (Nat.land b M) s) :: zipLo s M as bs
  | _, _ => []

/-- The lanes of `a` and `b` that stand `s` bits above those that `M` selects, those of `a` moved down. -/
def zipHi (s M : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs =>
    Nat.add (Nat.land (Nat.shiftRight a s) M) (Nat.shiftLeft (Nat.land (Nat.shiftRight b s) M) s) :: zipHi s M as bs
  | _, _ => []

/-- **Rows and columns exchanged** in `2 ^ k` numbers: lane `i` of a block of `2 ^ k` lanes of the number `w` of the
result is lane `w` of that block of the number `i`. `E` has 1 in the first lane of every block. The two halves of
the list exchange half a block each, with `M` selecting the lower half of every block, and then each half of the
list is a matrix of half the size. -/
def transpose : Nat → Nat → List Nat → List Nat
  | 0, _, xs => xs
  | k + 1, E, xs =>
    seq (Nat.shiftLeft E (Nat.mul 64 (Nat.pow 2 k))) fun D => seq (Nat.sub D E) fun M => seq (Nat.add E D) fun E' =>
      transpose k E' (zipLo (Nat.mul 64 (Nat.pow 2 k)) M (xs.take (Nat.pow 2 k)) (xs.drop (Nat.pow 2 k))) ++
        transpose k E' (zipHi (Nat.mul 64 (Nat.pow 2 k)) M (xs.take (Nat.pow 2 k)) (xs.drop (Nat.pow 2 k)))

/-- **The columns of the chunks**: lane `j` of the number `i` is the word `i` (64 bits) of the chunk `j`. -/
def columns (r : Nat) (chunks : List Nat) : List Nat := transpose 7 (rowOnes r) (deal r chunks)

/-! ## The check -/

/-- **The hash values before and after every chunk**: four numbers, whose lane `j` holds two words of the hash
value after `j` chunks, the first word in the low half: `H0` and `H1` in `ab`, `H2` and `H3` in `cd`, and so on.
Each number is given in pieces of 128 lanes, the lowest first, to keep the lines of a source file short.
`sha_witness.py`, a part of the generator of `Doppio/Bytes/Binary/`, writes it. -/
structure Witness where
  (ab cd ef gh : List Nat)

/-- A number from its pieces of 128 lanes (8192 bits). -/
def join : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.add p (Nat.shiftLeft (join ps) 8192)

/-- The hash value in lane `j` of the four numbers. -/
def laneState (p q x y j : Nat) : Nat :=
  pack (Sha256.low (Nat.shiftRight p (Nat.mul 64 j))) (Sha256.low (Nat.shiftRight p (Nat.add (Nat.mul 64 j) 32)))
    (Sha256.low (Nat.shiftRight q (Nat.mul 64 j))) (Sha256.low (Nat.shiftRight q (Nat.add (Nat.mul 64 j) 32)))
    (Sha256.low (Nat.shiftRight x (Nat.mul 64 j))) (Sha256.low (Nat.shiftRight x (Nat.add (Nat.mul 64 j) 32)))
    (Sha256.low (Nat.shiftRight y (Nat.mul 64 j))) (Sha256.low (Nat.shiftRight y (Nat.add (Nat.mul 64 j) 32)))

/-- The hash values of the lanes `0 .. n - 1` of the four numbers. -/
def start (M p q x y : Nat) : St :=
  ⟨Nat.land p M, Nat.land (Nat.shiftRight p 32) M, Nat.land q M, Nat.land (Nat.shiftRight q 32) M,
    Nat.land x M, Nat.land (Nat.shiftRight x 32) M, Nat.land y M, Nat.land (Nat.shiftRight y 32) M⟩

/-- The hash values `s` are those of the lanes from 1 on of the four numbers. -/
def St.isNext (p q x y : Nat) (s : St) : Bool :=
  match s with
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    Nat.beq (Nat.add a (Nat.shiftLeft b 32)) (Nat.shiftRight p 64) &&
      (Nat.beq (Nat.add c (Nat.shiftLeft d 32)) (Nat.shiftRight q 64) &&
        (Nat.beq (Nat.add e (Nat.shiftLeft f 32)) (Nat.shiftRight x 64) &&
          Nat.beq (Nat.add g (Nat.shiftLeft h 32)) (Nat.shiftRight y 64)))

/-- **The check of `n` chunks**: they lead from the hash value `s` to the hash value `t`. -/
def check (chunks : List Nat) (n s t : Nat) (w : Witness) : Bool :=
  seq (ones n) fun O => seq (Nat.mul O 4294967295) fun M => seq (Nat.mul O 255) fun F =>
    seq (join w.ab) fun p => seq (join w.cd) fun q => seq (join w.ef) fun x => seq (join w.gh) fun y =>
      Nat.beq (laneState p q x y 0) s && (Nat.beq (laneState p q x y n) t &&
        (blocks O M F 16 (columns (Nat.div (Nat.add n 127) 128) chunks) (start M p q x y)).isNext p q x y)

/-- **The check of a file**: its whole chunks lead from the initial hash value to the last hash value of the
witness, and the rest of the file, padded, leads from there to `digest`. -/
def fastCheck (chunks : List Nat) (size : Nat) (w : Witness) (digest : Nat) : Bool :=
  seq (Nat.div size 1024) fun n =>
    seq (laneState (join w.ab) (join w.cd) (join w.ef) (join w.gh) n) fun t =>
      check chunks n iv t w && Nat.beq (finish (fun q => chunks.getD q 0) size t) digest

end

/-! # The proof

From here on nothing is evaluated: the lanes of a number, what each operation does to them, and why `true` means
what the definition says. -/

theorem seq_eq {α : Type} (n : Nat) (k : Nat → α) : seq n k = k n := by
  cases n <;> rfl

/-! ## Lanes -/

/-- Lane `j` of `x`: its bits `64 j .. 64 j + 63`. -/
def lane (x j : Nat) : Nat := (x >>> (64 * j)) % 2 ^ 64

theorem testBit_lane (x j i : Nat) : (lane x j).testBit i = (decide (i < 64) && x.testBit (64 * j + i)) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lane_lt (x j : Nat) : lane x j < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem lane_zero (j : Nat) : lane 0 j = 0 := by simp [lane]

theorem lane_land (x y j : Nat) : lane (x &&& y) j = lane x j &&& lane y j := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lane, Nat.testBit_and]
  cases decide (i < 64) <;> simp

theorem lane_xor (x y j : Nat) : lane (x ^^^ y) j = lane x j ^^^ lane y j := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lane, Nat.testBit_xor]
  cases decide (i < 64) <;> simp

/-- `x` below the lane `j`, one lane more. -/
theorem mod_succ (x j : Nat) : x % 2 ^ (64 * (j + 1)) = x % 2 ^ (64 * j) + 2 ^ (64 * j) * lane x j := by
  rw [show 64 * (j + 1) = 64 * j + 64 by omega, Nat.pow_add, Nat.mod_mul, lane, Nat.shiftRight_eq_div_pow]

theorem mod_add_lt (x y j : Nat) (h : ∀ i, i < j → lane x i + lane y i < 2 ^ 64) :
    x % 2 ^ (64 * j) + y % 2 ^ (64 * j) < 2 ^ (64 * j) := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h j (by omega)
    rw [mod_succ, mod_succ, show 64 * (j + 1) = 64 * j + 64 by omega, Nat.pow_add]
    generalize 2 ^ (64 * j) = B at h1 ⊢
    have h3 : B * (lane x j + lane y j + 1) ≤ B * 2 ^ 64 := Nat.mul_le_mul_left B h2
    rw [Nat.mul_add, Nat.mul_add] at h3
    omega

/-- A sum lane by lane, when no lane overflows. -/
theorem lane_add (x y j : Nat) (h : ∀ i, i ≤ j → lane x i + lane y i < 2 ^ 64) :
    lane (x + y) j = lane x j + lane y j := by
  have h1 := mod_add_lt x y j fun i hi => h i (by omega)
  have h2 := h j (Nat.le_refl j)
  have hx := Nat.div_add_mod x (2 ^ (64 * j))
  have hy := Nat.div_add_mod y (2 ^ (64 * j))
  have hB : 0 < 2 ^ (64 * j) := Nat.two_pow_pos _
  simp only [lane, Nat.shiftRight_eq_div_pow] at h2 ⊢
  generalize 2 ^ (64 * j) = B at *
  have h3 : (x + y) / B = x / B + y / B := by
    rw [Nat.div_eq_iff hB]
    have e : (x / B + y / B) * B = B * (x / B) + B * (y / B) := by
      rw [Nat.mul_comm, Nat.mul_add]
    omega
  rw [h3]
  omega

theorem lane_shiftLeft_lanes (x g j : Nat) :
    lane (x <<< (64 * g)) j = if j < g then 0 else lane x (j - g) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_lane, Nat.testBit_shiftLeft]
  split
  · next h =>
    by_cases hi : i < 64
    · have : ¬ 64 * g ≤ 64 * j + i := by omega
      simp [this]
    · simp [hi]
  · next h =>
    rw [testBit_lane]
    have h1 : 64 * g ≤ 64 * j + i := by omega
    have h2 : 64 * j + i - 64 * g = 64 * (j - g) + i := by omega
    simp [h1, h2]

theorem lane_shiftRight_lanes (x g j : Nat) : lane (x >>> (64 * g)) j = lane x (j + g) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_lane, testBit_lane, Nat.testBit_shiftRight, show 64 * g + (64 * j + i) = 64 * (j + g) + i by omega]

/-- `g` lanes put below the lanes of `x`. -/
theorem lane_front (a x g j : Nat) (ha : a < 2 ^ (64 * g)) :
    lane (a + x <<< (64 * g)) j = if j < g then lane a j else lane x (j - g) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt ha, testBit_lane, Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · next h =>
    rw [testBit_lane]
    by_cases hi : i < 64
    · have : ¬ 64 * g ≤ 64 * j + i := by omega
      simp [this]
    · simp [hi]
  · next h =>
    rw [testBit_lane]
    have h1 : 64 * g ≤ 64 * j + i := by omega
    have h2 : 64 * j + i - 64 * g = 64 * (j - g) + i := by omega
    have h3 : a.testBit (64 * j + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h1))
    simp [h1, h2, h3]

/-- A shift to the left inside the lanes. -/
theorem lane_shiftLeft (x r j : Nat) (h : ∀ i, lane x i < 2 ^ (64 - r)) (hr : r ≤ 64) :
    lane (x <<< r) j = lane x j <<< r := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_lane, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : i < 64
  · by_cases hri : r ≤ i
    · have h1 : r ≤ 64 * j + i := by omega
      have h2 : 64 * j + i - r = 64 * j + (i - r) := by omega
      rw [testBit_lane]
      simp [hi, hri, h1, h2, show i - r < 64 by omega]
    · by_cases h1 : r ≤ 64 * j + i
      · have h2 : 64 * j + i - r = 64 * (j - 1) + (64 + i - r) := by omega
        have h3 : (lane x (j - 1)).testBit (64 + i - r) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h _) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [testBit_lane] at h3
        simp only [show 64 + i - r < 64 by omega, decide_true, Bool.true_and] at h3
        simp [hri, h2, h3]
      · simp [hri, h1]
  · have h3 : (lane x j <<< r).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      rw [Nat.shiftLeft_eq]
      have : lane x j * 2 ^ r < 2 ^ (64 - r) * 2 ^ r := Nat.mul_lt_mul_of_pos_right (h j) (Nat.two_pow_pos r)
      rw [← Nat.pow_add, show 64 - r + r = 64 by omega] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_shiftLeft] at h3
    simp [hi, h3]

/-! ## Masks -/

/-- `c` lanes that hold 1, `g` lanes apart. -/
def rep (g : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => 1 + rep g c <<< (64 * g)

theorem rep_mul (g c : Nat) : rep g c * (2 ^ (64 * g) - 1) = 2 ^ (64 * g * c) - 1 := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    have h1 : 0 < 2 ^ (64 * g) := Nat.two_pow_pos _
    have h2 : 0 < 2 ^ (64 * g * c) := Nat.two_pow_pos _
    rw [rep, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_right_comm, ih, Nat.one_mul, Nat.mul_succ, Nat.pow_add,
      Nat.sub_mul, Nat.one_mul]
    have h3 : 2 ^ (64 * g) ≤ 2 ^ (64 * g * c) * 2 ^ (64 * g) := Nat.le_mul_of_pos_left _ h2
    omega

theorem ones_eq (n : Nat) : ones n = rep 1 n := by
  have h : ones n = (1 <<< (64 * n) - 1) / 18446744073709551615 := rfl
  have h1 := rep_mul 1 n
  rw [h, Nat.shiftLeft_eq, Nat.one_mul]
  rw [show 64 * 1 = 64 by rfl] at h1
  rw [← h1]
  exact Nat.mul_div_cancel _ (by decide)

/-- `u` in every place of `rep g c`. -/
theorem lane_rep_mul (g c u j : Nat) (hu : u < 2 ^ (64 * g)) :
    lane (rep g c * u) j = if j < g * c then lane u (j % g) else 0 := by
  induction c generalizing j with
  | zero => simp [rep, lane_zero]
  | succ c ih =>
    have e : rep g (c + 1) * u = u + (rep g c * u) <<< (64 * g) := by
      rw [rep, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_right_comm]
    rw [e, lane_front _ _ _ _ hu, ih, Nat.mul_succ]
    by_cases h : j < g
    · simp [h, Nat.mod_eq_of_lt h, show j < g * c + g by omega]
    · have h1 : (j - g) % g = j % g := by
        rw [← Nat.mod_eq_sub_mod (by omega)]
      by_cases h2 : j - g < g * c
      · simp [h, h1, h2, show j < g * c + g by omega]
      · simp [h, h2, show ¬ j < g * c + g by omega]

theorem lane_self (u : Nat) (hu : u < 2 ^ 64) : lane u 0 = u := by
  simp [lane, Nat.mod_eq_of_lt hu]

/-- The number that holds `u` in each of `n` lanes. -/
theorem lane_ones_mul (n u j : Nat) (hu : u < 2 ^ 64) : lane (ones n * u) j = if j < n then u else 0 := by
  rw [ones_eq, lane_rep_mul 1 n u j hu, Nat.one_mul, Nat.mod_one, lane_self u hu]

/-! ## Words

`Words n x f`: the lanes `0 .. n - 1` of `x` hold the words `f 0, f 1, ..`, and every lane is below `2 ^ 32`. -/

structure Words (n x : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ j, lane x j < 2 ^ 32
  eq : ∀ j, j < n → lane x j = f j

theorem Words.word_lt {n x : Nat} {f : Nat → Nat} (h : Words n x f) {j : Nat} (hj : j < n) : f j < 2 ^ 32 := by
  rw [← h.eq j hj]; exact h.lt j

theorem Words.congr {n x : Nat} {f g : Nat → Nat} (h : Words n x f) (e : ∀ j, j < n → f j = g j) : Words n x g :=
  ⟨h.lt, fun j hj => (h.eq j hj).trans (e j hj)⟩

/-- The mask of the low 32 bits of `n` lanes. -/
def mask (n : Nat) : Nat := ones n * 4294967295

theorem lane_and_mask (n x j : Nat) : lane (x &&& mask n) j = if j < n then lane x j % 2 ^ 32 else 0 := by
  rw [lane_land, mask, lane_ones_mul _ _ _ (by decide)]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod (lane x j) 32
  · exact Nat.and_zero _

/-- What `Nat.land x M` leaves: words. -/
theorem words_mask {n x : Nat} {f : Nat → Nat} (h : ∀ j, j < n → lane x j % 2 ^ 32 = f j) :
    Words n (x &&& mask n) f := by
  constructor
  · intro j
    rw [lane_and_mask]
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  · intro j hj
    rw [lane_and_mask, ite_eq_left hj, h j hj]

theorem mod_shiftRight_mod (y r w b : Nat) (h : r + b ≤ w) : (y % 2 ^ w) >>> r % 2 ^ b = y >>> r % 2 ^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < b
  · simp [show r + i < w by omega]
  · simp [hi]

/-- A shift to the right inside the lanes, as far as the low `b` bits go. -/
theorem lane_shiftRight_mod (x r j b : Nat) (h : r + b ≤ 64) : lane (x >>> r) j % 2 ^ b = lane x j >>> r % 2 ^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_lane]
  by_cases hi : i < b
  · simp [show i < 64 by omega, show r + i < 64 by omega, show r + (64 * j + i) = 64 * j + (r + i) by omega]
  · simp [hi]

theorem lane_twice {x : Nat} (h : ∀ j, lane x j < 2 ^ 32) (j : Nat) : lane (twice x) j = twice (lane x j) := by
  have e : ∀ y, twice y = y + y <<< 32 := fun _ => rfl
  have h1 : ∀ j, lane (x <<< 32) j = lane x j <<< 32 := fun j => lane_shiftLeft x 32 j h (by decide)
  rw [e, e, lane_add, h1]
  intro i _
  have := h i
  rw [h1, Nat.shiftLeft_eq]
  omega

theorem lane_double {x : Nat} (h : ∀ j, lane x j < 2 ^ 32) (j : Nat) : lane (double x) j = twice (lane x j) := by
  have e : ∀ y, y * 4294967297 = y + y <<< 32 := fun y => by omega
  have e2 : twice x = x + x <<< 32 := rfl
  rw [double, Nat.mul_eq, e, ← e2, lane_twice h]

theorem mod_xor3 (a b c w : Nat) :
    ((a ^^^ b) ^^^ c) % 2 ^ w = ((a % 2 ^ w) ^^^ (b % 2 ^ w)) ^^^ (c % 2 ^ w) := by
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow]

/-- The four functions made of three rotated or shifted copies. -/
theorem words_sigma {n x y : Nat} (r1 r2 r3 : Nat) (h1 : r1 ≤ 32) (h2 : r2 ≤ 32) (h3 : r3 ≤ 32) {f : Nat → Nat}
    (h : ∀ j, j < n →
      ((lane x j >>> r1 ^^^ lane x j >>> r2) ^^^ lane y j >>> r3) % 2 ^ 32 = f j) :
    Words n (((x >>> r1 ^^^ x >>> r2) ^^^ y >>> r3) &&& mask n) f := by
  apply words_mask
  intro j hj
  rw [lane_xor, lane_xor, mod_xor3, lane_shiftRight_mod _ _ _ _ (by omega), lane_shiftRight_mod _ _ _ _ (by omega),
    lane_shiftRight_mod _ _ _ _ (by omega), ← mod_xor3]
  exact h j hj

theorem words_bigSigma0 {n x : Nat} {f : Nat → Nat} (h : Words n x f) :
    Words n (bigSigma0 (mask n) x) fun j => Sha256.bigSigma0 (f j) := by
  refine words_sigma 2 13 22 (by decide) (by decide) (by decide) fun j hj => ?_
  rw [lane_double h.lt, h.eq j hj]; rfl

theorem words_bigSigma1 {n x : Nat} {f : Nat → Nat} (h : Words n x f) :
    Words n (bigSigma1 (mask n) x) fun j => Sha256.bigSigma1 (f j) := by
  refine words_sigma 6 11 25 (by decide) (by decide) (by decide) fun j hj => ?_
  rw [lane_double h.lt, h.eq j hj]; rfl

theorem shiftRight_lt {a r : Nat} (h : a < 2 ^ 32) : a >>> r < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) h

theorem words_smallSigma0 {n x : Nat} {f : Nat → Nat} (h : Words n x f) :
    Words n (smallSigma0 (mask n) x) fun j => Sha256.smallSigma0 (f j) := by
  refine words_sigma 7 18 3 (by decide) (by decide) (by decide) fun j hj => ?_
  rw [lane_double h.lt, h.eq j hj, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (shiftRight_lt (h.word_lt hj))]; rfl

theorem words_smallSigma1 {n x : Nat} {f : Nat → Nat} (h : Words n x f) :
    Words n (smallSigma1 (mask n) x) fun j => Sha256.smallSigma1 (f j) := by
  refine words_sigma 17 19 10 (by decide) (by decide) (by decide) fun j hj => ?_
  rw [lane_double h.lt, h.eq j hj, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (shiftRight_lt (h.word_lt hj))]; rfl

theorem ch_eq {x y z : Nat} (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) : ch x y z = Sha256.ch x y z := by
  have e1 : ch x y z = ((y ^^^ z) &&& x) ^^^ z := rfl
  have e2 : Sha256.ch x y z = (x &&& y) ^^^ ((x ^^^ (2 ^ 32 - 1)) &&& z) := rfl
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · simp only [hi, decide_true]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  · have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz hp)]
    cases x.testBit i <;> simp [hi]

theorem maj_eq (x y z : Nat) : maj x y z = Sha256.maj x y z := by
  have e1 : maj x y z = ((x ^^^ y) &&& (y ^^^ z)) ^^^ y := rfl
  have e2 : Sha256.maj x y z = ((x &&& y) ^^^ (x &&& z)) ^^^ (y &&& z) := rfl
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl

theorem words_ch {n x y z : Nat} {f g h : Nat → Nat} (hx : Words n x f) (hy : Words n y g) (hz : Words n z h) :
    Words n (ch x y z) fun j => Sha256.ch (f j) (g j) (h j) := by
  have e : ∀ x y z, ch x y z = ((y ^^^ z) &&& x) ^^^ z := fun _ _ _ => rfl
  constructor
  · intro j
    rw [e, lane_xor, lane_land]
    exact Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ (hx.lt j)) (hz.lt j)
  · intro j hj
    rw [← ch_eq (hy.word_lt hj) (hz.word_lt hj), e, e, lane_xor, lane_land, lane_xor, hx.eq j hj, hy.eq j hj,
      hz.eq j hj]

theorem words_maj {n x y z : Nat} {f g h : Nat → Nat} (hx : Words n x f) (hy : Words n y g) (hz : Words n z h) :
    Words n (maj x y z) fun j => Sha256.maj (f j) (g j) (h j) := by
  have e : ∀ x y z, maj x y z = ((x ^^^ y) &&& (y ^^^ z)) ^^^ y := fun _ _ _ => rfl
  constructor
  · intro j
    rw [e, lane_xor, lane_land, lane_xor, lane_xor]
    exact Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow (hy.lt j) (hz.lt j))) (hy.lt j)
  · intro j hj
    rw [← maj_eq, e, e, lane_xor, lane_land, lane_xor, lane_xor, hx.eq j hj, hy.eq j hj, hz.eq j hj]

/-- The number that holds the word `k` in every lane. -/
theorem words_const (n k : Nat) (hk : k < 2 ^ 32) : Words n (ones n * k) fun _ => k := by
  constructor
  · intro j
    rw [lane_ones_mul _ _ _ (by omega)]
    split <;> omega
  · intro j hj
    rw [lane_ones_mul _ _ _ (by omega), ite_eq_left hj]

/-! ### Sums

`Sums c n x f`: as `Words`, for a sum of `c` words. -/

structure Sums (c n x : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ j, lane x j < c * 2 ^ 32
  eq : ∀ j, j < n → lane x j = f j

theorem Words.sum {n x : Nat} {f : Nat → Nat} (h : Words n x f) : Sums 1 n x f :=
  ⟨fun j => by simpa using h.lt j, h.eq⟩

theorem Sums.add {c d n x y : Nat} {f g : Nat → Nat} (hx : Sums c n x f) (hy : Sums d n y g) (hcd : c + d ≤ 2 ^ 32) :
    Sums (c + d) n (x + y) fun j => f j + g j := by
  have h : ∀ j, lane x j + lane y j < (c + d) * 2 ^ 32 := fun j => by
    have := hx.lt j
    have := hy.lt j
    rw [Nat.add_mul]
    omega
  have h1 : ∀ j, lane (x + y) j = lane x j + lane y j := fun j =>
    lane_add x y j fun i _ => Nat.lt_of_lt_of_le (h i) (by
      rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]; exact Nat.mul_le_mul_right _ hcd)
  exact ⟨fun j => by rw [h1]; exact h j, fun j hj => by rw [h1, hx.eq j hj, hy.eq j hj]⟩

theorem Sums.low {c n x : Nat} {f : Nat → Nat} (h : Sums c n x f) :
    Words n (x &&& mask n) fun j => Sha256.low (f j) :=
  words_mask fun j hj => by rw [h.eq j hj]; rfl

theorem words_newA {n a b c e f g h k w : Nat} {fa fb fc fe ff fg fh fk fw : Nat → Nat} (ha : Words n a fa)
    (hb : Words n b fb) (hc : Words n c fc) (he : Words n e fe) (hf : Words n f ff) (hg : Words n g fg)
    (hh : Words n h fh) (hk : Words n k fk) (hw : Words n w fw) :
    Words n (newA (mask n) a b c e f g h k w) fun j =>
      Sha256.newA (fa j) (fb j) (fc j) (fe j) (ff j) (fg j) (fh j) (fk j) (fw j) :=
  ((((((hh.sum.add (words_bigSigma1 he).sum (by decide)).add (words_ch he hf hg).sum (by decide)).add hk.sum
    (by decide)).add hw.sum (by decide)).add ((words_bigSigma0 ha).sum.add (words_maj ha hb hc).sum (by decide))
    (by decide))).low

theorem words_newE {n d e f g h k w : Nat} {fd fe ff fg fh fk fw : Nat → Nat} (hd : Words n d fd)
    (he : Words n e fe) (hf : Words n f ff) (hg : Words n g fg) (hh : Words n h fh) (hk : Words n k fk)
    (hw : Words n w fw) :
    Words n (newE (mask n) d e f g h k w) fun j =>
      Sha256.newE (fd j) (fe j) (ff j) (fg j) (fh j) (fk j) (fw j) :=
  (hd.sum.add ((((hh.sum.add (words_bigSigma1 he).sum (by decide)).add (words_ch he hf hg).sum (by decide)).add hk.sum
    (by decide)).add hw.sum (by decide)) (by decide)).low

theorem words_newW {n w0 w1 w9 w14 : Nat} {f0 f1 f9 f14 : Nat → Nat} (h0 : Words n w0 f0) (h1 : Words n w1 f1)
    (h9 : Words n w9 f9) (h14 : Words n w14 f14) :
    Words n (newW (mask n) w0 w1 w9 w14) fun j =>
      Sha256.low
        (Nat.add (Nat.add (Nat.add (Sha256.smallSigma1 (f14 j)) (f9 j)) (Sha256.smallSigma0 (f1 j))) (f0 j)) :=
  ((((words_smallSigma1 h14).sum.add h9.sum (by decide)).add (words_smallSigma0 h1).sum (by decide)).add h0.sum
    (by decide)).low

theorem words_zero (n : Nat) : Words n 0 fun _ => 0 :=
  ⟨fun j => by rw [lane_zero]; decide, fun j _ => lane_zero j⟩

/-! ## The rounds

`States n s φ`: the eight numbers of `s` hold in lane `j` the eight words of the hash value `φ j`. -/

structure States (n : Nat) (s : St) (φ : Nat → Nat) : Prop where
  a : Words n s.a fun j => word (φ j) 0
  b : Words n s.b fun j => word (φ j) 1
  c : Words n s.c fun j => word (φ j) 2
  d : Words n s.d fun j => word (φ j) 3
  e : Words n s.e fun j => word (φ j) 4
  f : Words n s.f fun j => word (φ j) 5
  g : Words n s.g fun j => word (φ j) 6
  h : Words n s.h fun j => word (φ j) 7

theorem pack_eq (a b c d e f g h : Nat) : pack a b c d e f g h =
    a * 2 ^ 224 + (b * 2 ^ 192 + (c * 2 ^ 160 + (d * 2 ^ 128 + (e * 2 ^ 96 + (f * 2 ^ 64 + (g * 2 ^ 32 + h)))))) := by
  simp only [pack, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.add_eq]

theorem word_eq (s i : Nat) : word s i = s / 2 ^ (32 * (7 - i)) % 2 ^ 32 := by
  have e : word s i = (s >>> (32 * (7 - i))) % 2 ^ 32 := rfl
  rw [e, Nat.shiftRight_eq_div_pow]

theorem word_pack {a b c d e f g h : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) (hf : f < 2 ^ 32) (hg : g < 2 ^ 32) (hh : h < 2 ^ 32) :
    word (pack a b c d e f g h) 0 = a ∧ word (pack a b c d e f g h) 1 = b ∧ word (pack a b c d e f g h) 2 = c ∧
      word (pack a b c d e f g h) 3 = d ∧ word (pack a b c d e f g h) 4 = e ∧ word (pack a b c d e f g h) 5 = f ∧
      word (pack a b c d e f g h) 6 = g ∧ word (pack a b c d e f g h) 7 = h := by
  simp only [word_eq, pack_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The eight numbers hold the words of the packed hash values. -/
theorem states_pack {n a b c d e f g h : Nat} {fa fb fc fd fe ff fg fh : Nat → Nat} (ha : Words n a fa)
    (hb : Words n b fb) (hc : Words n c fc) (hd : Words n d fd) (he : Words n e fe) (hf : Words n f ff)
    (hg : Words n g fg) (hh : Words n h fh) :
    States n ⟨a, b, c, d, e, f, g, h⟩ fun j => pack (fa j) (fb j) (fc j) (fd j) (fe j) (ff j) (fg j) (fh j) := by
  have w := fun j (hj : j < n) => word_pack (ha.word_lt hj) (hb.word_lt hj) (hc.word_lt hj) (hd.word_lt hj)
    (he.word_lt hj) (hf.word_lt hj) (hg.word_lt hj) (hh.word_lt hj)
  exact ⟨ha.congr fun j hj => (w j hj).1.symm, hb.congr fun j hj => (w j hj).2.1.symm,
    hc.congr fun j hj => (w j hj).2.2.1.symm, hd.congr fun j hj => (w j hj).2.2.2.1.symm,
    he.congr fun j hj => (w j hj).2.2.2.2.1.symm, hf.congr fun j hj => (w j hj).2.2.2.2.2.1.symm,
    hg.congr fun j hj => (w j hj).2.2.2.2.2.2.1.symm, hh.congr fun j hj => (w j hj).2.2.2.2.2.2.2.symm⟩

theorem states_rounds16 {n : Nat} (ks : List Nat) (hks : ∀ k ∈ ks, k < 2 ^ 32)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat}
    {fw0 fw1 fw2 fw3 fw4 fw5 fw6 fw7 fw8 fw9 fw10 fw11 fw12 fw13 fw14 fw15 fa fb fc fd fe ff fg fh : Nat → Nat}
    (hw0 : Words n w0 fw0) (hw1 : Words n w1 fw1) (hw2 : Words n w2 fw2) (hw3 : Words n w3 fw3)
    (hw4 : Words n w4 fw4) (hw5 : Words n w5 fw5) (hw6 : Words n w6 fw6) (hw7 : Words n w7 fw7)
    (hw8 : Words n w8 fw8) (hw9 : Words n w9 fw9) (hw10 : Words n w10 fw10) (hw11 : Words n w11 fw11)
    (hw12 : Words n w12 fw12) (hw13 : Words n w13 fw13) (hw14 : Words n w14 fw14) (hw15 : Words n w15 fw15)
    (ha : Words n a fa) (hb : Words n b fb) (hc : Words n c fc) (hd : Words n d fd)
    (he : Words n e fe) (hf : Words n f ff) (hg : Words n g fg) (hh : Words n h fh) :
    States n (rounds16 (ones n) (mask n) ks w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h)
      fun j => Sha256.rounds16 ks (fw0 j) (fw1 j) (fw2 j) (fw3 j) (fw4 j) (fw5 j) (fw6 j) (fw7 j) (fw8 j) (fw9 j)
        (fw10 j) (fw11 j) (fw12 j) (fw13 j) (fw14 j) (fw15 j)
        (fa j) (fb j) (fc j) (fd j) (fe j) (ff j) (fg j) (fh j) := by
  induction ks generalizing w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h
      fw0 fw1 fw2 fw3 fw4 fw5 fw6 fw7 fw8 fw9 fw10 fw11 fw12 fw13 fw14 fw15 fa fb fc fd fe ff fg fh with
  | nil => exact states_pack ha hb hc hd he hf hg hh
  | cons k ks ih =>
    have hk := words_const n k (hks k (List.mem_cons_self ..))
    exact ih (fun k' h' => hks k' (List.mem_cons_of_mem _ h')) hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13
      hw14 hw15 (words_zero n) (words_newA ha hb hc he hf hg hh hk hw0) ha hb hc
      (words_newE hd he hf hg hh hk hw0) he hf hg

theorem states_rounds48 {n : Nat} (ks : List Nat) (hks : ∀ k ∈ ks, k < 2 ^ 32)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat}
    {fw0 fw1 fw2 fw3 fw4 fw5 fw6 fw7 fw8 fw9 fw10 fw11 fw12 fw13 fw14 fw15 fa fb fc fd fe ff fg fh : Nat → Nat}
    (hw0 : Words n w0 fw0) (hw1 : Words n w1 fw1) (hw2 : Words n w2 fw2) (hw3 : Words n w3 fw3)
    (hw4 : Words n w4 fw4) (hw5 : Words n w5 fw5) (hw6 : Words n w6 fw6) (hw7 : Words n w7 fw7)
    (hw8 : Words n w8 fw8) (hw9 : Words n w9 fw9) (hw10 : Words n w10 fw10) (hw11 : Words n w11 fw11)
    (hw12 : Words n w12 fw12) (hw13 : Words n w13 fw13) (hw14 : Words n w14 fw14) (hw15 : Words n w15 fw15)
    (ha : Words n a fa) (hb : Words n b fb) (hc : Words n c fc) (hd : Words n d fd)
    (he : Words n e fe) (hf : Words n f ff) (hg : Words n g fg) (hh : Words n h fh) :
    States n (rounds48 (ones n) (mask n) ks w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h)
      fun j => Sha256.rounds48 ks (fw0 j) (fw1 j) (fw2 j) (fw3 j) (fw4 j) (fw5 j) (fw6 j) (fw7 j) (fw8 j) (fw9 j)
        (fw10 j) (fw11 j) (fw12 j) (fw13 j) (fw14 j) (fw15 j)
        (fa j) (fb j) (fc j) (fd j) (fe j) (ff j) (fg j) (fh j) := by
  induction ks generalizing w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h
      fw0 fw1 fw2 fw3 fw4 fw5 fw6 fw7 fw8 fw9 fw10 fw11 fw12 fw13 fw14 fw15 fa fb fc fd fe ff fg fh with
  | nil =>
    exact states_rounds16 K16 (by decide) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13 hw14 hw15
      ha hb hc hd he hf hg hh
  | cons k ks ih =>
    have hk := words_const n k (hks k (List.mem_cons_self ..))
    exact ih (fun k' h' => hks k' (List.mem_cons_of_mem _ h')) hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13
      hw14 hw15 (words_newW hw0 hw1 hw9 hw14) (words_newA ha hb hc he hf hg hh hk hw0) ha hb hc
      (words_newE hd he hf hg hh hk hw0) he hf hg

/-! ## Blocks -/

theorem states_plus {n : Nat} {s t : St} {f g : Nat → Nat} (hs : States n s f) (ht : States n t g) :
    States n (s.plus (mask n) t) fun j =>
      pack (Sha256.low (Nat.add (word (f j) 0) (word (g j) 0))) (Sha256.low (Nat.add (word (f j) 1) (word (g j) 1)))
        (Sha256.low (Nat.add (word (f j) 2) (word (g j) 2))) (Sha256.low (Nat.add (word (f j) 3) (word (g j) 3)))
        (Sha256.low (Nat.add (word (f j) 4) (word (g j) 4))) (Sha256.low (Nat.add (word (f j) 5) (word (g j) 5)))
        (Sha256.low (Nat.add (word (f j) 6) (word (g j) 6)))
        (Sha256.low (Nat.add (word (f j) 7) (word (g j) 7))) := by
  have h2 : 1 + 1 ≤ 2 ^ 32 := by decide
  exact states_pack (hs.a.sum.add ht.a.sum h2).low (hs.b.sum.add ht.b.sum h2).low (hs.c.sum.add ht.c.sum h2).low
    (hs.d.sum.add ht.d.sum h2).low (hs.e.sum.add ht.e.sum h2).low (hs.f.sum.add ht.f.sum h2).low
    (hs.g.sum.add ht.g.sum h2).low (hs.h.sum.add ht.h.sum h2).low

theorem lane_and_bytes (n x j : Nat) : lane (x &&& ones n * 255) j = if j < n then lane x j % 256 else 0 := by
  rw [lane_land, lane_ones_mul _ _ _ (by decide)]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod (lane x j) 8
  · exact Nat.and_zero _

/-- One byte of every lane, moved to its place. -/
theorem lane_byte (n v r l j : Nat) (hr : r ≤ 56) (hl : l ≤ 24) :
    lane ((v >>> r &&& ones n * 255) <<< l) j = if j < n then (lane v j >>> r % 256) <<< l else 0 := by
  have h : ∀ i, lane (v >>> r &&& ones n * 255) i < 256 := fun i => by
    rw [lane_and_bytes]; split <;> omega
  rw [lane_shiftLeft _ _ _ (fun i => Nat.lt_of_lt_of_le (h i)
    (by rw [show 256 = 2 ^ 8 by rfl]; exact Nat.pow_le_pow_right (by decide) (by omega))) (by omega), lane_and_bytes]
  split
  · rw [show 256 = 2 ^ 8 by rfl, lane_shiftRight_mod _ _ _ _ (by omega)]
  · rw [Nat.zero_shiftLeft]

theorem words_swapAt (n v i : Nat) (hi : i ≤ 32) :
    Words n (swapAt (ones n * 255) v i) fun j => swap32 (Sha256.low (lane v j >>> i)) := by
  have e : swapAt (ones n * 255) v i = ((v >>> i &&& ones n * 255) <<< 24 + (v >>> (i + 8) &&& ones n * 255) <<< 16 +
    (v >>> (i + 16) &&& ones n * 255) <<< 8) + (v >>> (i + 24) &&& ones n * 255) <<< 0 := rfl
  have e2 : ∀ y, swap32 (Sha256.low y) = (y % 2 ^ 32 % 256) <<< 24 + ((y % 2 ^ 32) >>> 8 % 256) <<< 16 +
    ((y % 2 ^ 32) >>> 16 % 256) <<< 8 + (y % 2 ^ 32) >>> 24 := fun _ => rfl
  have b : ∀ x, x % 256 ≤ 255 := fun x => by omega
  have h : ∀ j, lane (swapAt (ones n * 255) v i) j =
      if j < n then swap32 (Sha256.low (lane v j >>> i)) else 0 := by
    intro j
    have h0 := fun j => lane_byte n v i 24 j (by omega) (by omega)
    have h1 := fun j => lane_byte n v (i + 8) 16 j (by omega) (by omega)
    have h2 := fun j => lane_byte n v (i + 16) 8 j (by omega) (by omega)
    have h3 := fun j => lane_byte n v (i + 24) 0 j (by omega) (by omega)
    simp only [Nat.shiftLeft_eq] at h0 h1 h2 h3
    have s1 : ∀ j, lane ((v >>> i &&& ones n * 255) * 2 ^ 24 + (v >>> (i + 8) &&& ones n * 255) * 2 ^ 16) j =
        if j < n then lane v j >>> i % 256 * 2 ^ 24 + lane v j >>> (i + 8) % 256 * 2 ^ 16 else 0 := fun j => by
      rw [lane_add, h0, h1]
      · split <;> rfl
      · intro k _
        rw [h0, h1]
        split <;> omega
    have s2 : ∀ j, lane ((v >>> i &&& ones n * 255) * 2 ^ 24 + (v >>> (i + 8) &&& ones n * 255) * 2 ^ 16 +
        (v >>> (i + 16) &&& ones n * 255) * 2 ^ 8) j =
        if j < n then lane v j >>> i % 256 * 2 ^ 24 + lane v j >>> (i + 8) % 256 * 2 ^ 16 +
          lane v j >>> (i + 16) % 256 * 2 ^ 8 else 0 := fun j => by
      rw [lane_add, s1, h2]
      · split <;> rfl
      · intro k _
        rw [s1, h2]
        split <;> omega
    rw [e]
    simp only [Nat.shiftLeft_eq]
    rw [lane_add, s2, h3]
    · split
      · rw [e2]
        simp only [Nat.shiftRight_add, Nat.shiftLeft_eq]
        generalize lane v j >>> i = y
        simp only [Nat.shiftRight_eq_div_pow]
        omega
      · rfl
    · intro k _
      rw [s2, h3]
      split <;> omega
  constructor
  · intro j
    rw [h, e2]
    split
    · generalize lane v j >>> i = y
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    · decide
  · intro j hj
    rw [h, ite_eq_left hj]

set_option exponentiation.threshold 512 in
/-- The words `2 u` and `2 u + 1` of a block are the halves of its word `u` of 64 bits. -/
theorem mword_low (c u : Nat) (hu : u < 8) :
    mword (Nat.mod c (Nat.pow 2 512)) (2 * u) = swap32 (Sha256.low (lane c u >>> 0)) := by
  have e : mword (Nat.mod c (Nat.pow 2 512)) (2 * u) = swap32 ((c % 2 ^ 512) >>> (32 * (2 * u)) % 2 ^ 32) := rfl
  have e2 : Sha256.low (lane c u >>> 0) = lane c u % 2 ^ 32 := rfl
  rw [e, e2, mod_shiftRight_mod _ _ _ _ (by omega), lane, Nat.mod_mod_of_dvd _ (by decide),
    show 32 * (2 * u) = 64 * u by omega]

set_option exponentiation.threshold 512 in
theorem mword_high (c u : Nat) (hu : u < 8) :
    mword (Nat.mod c (Nat.pow 2 512)) (2 * u + 1) = swap32 (Sha256.low (lane c u >>> 32)) := by
  have e : mword (Nat.mod c (Nat.pow 2 512)) (2 * u + 1) =
    swap32 ((c % 2 ^ 512) >>> (32 * (2 * u + 1)) % 2 ^ 32) := rfl
  have e2 : Sha256.low (lane c u >>> 32) = lane c u >>> 32 % 2 ^ 32 := rfl
  rw [e, e2, mod_shiftRight_mod _ _ _ _ (by omega), lane, mod_shiftRight_mod _ _ _ _ (by omega),
    show 32 * (2 * u + 1) = 64 * u + 32 by omega, Nat.shiftRight_add]

theorem states_block {n v0 v1 v2 v3 v4 v5 v6 v7 : Nat} {s : St} {c f : Nat → Nat} (hs : States n s f)
    (h0 : ∀ j, j < n → lane v0 j = lane (c j) 0) (h1 : ∀ j, j < n → lane v1 j = lane (c j) 1)
    (h2 : ∀ j, j < n → lane v2 j = lane (c j) 2) (h3 : ∀ j, j < n → lane v3 j = lane (c j) 3)
    (h4 : ∀ j, j < n → lane v4 j = lane (c j) 4) (h5 : ∀ j, j < n → lane v5 j = lane (c j) 5)
    (h6 : ∀ j, j < n → lane v6 j = lane (c j) 6) (h7 : ∀ j, j < n → lane v7 j = lane (c j) 7) :
    States n (block (ones n) (mask n) (ones n * 255) v0 v1 v2 v3 v4 v5 v6 v7 s)
      fun j => hashBlock (Nat.mod (c j) (Nat.pow 2 512)) (f j) := by
  have lo : ∀ {v} (u t), 2 * u = t ∧ u < 8 → (∀ j, j < n → lane v j = lane (c j) u) →
      Words n (swapAt (ones n * 255) v 0) fun j => mword (Nat.mod (c j) (Nat.pow 2 512)) t := fun u t hu h =>
    (words_swapAt n _ 0 (by decide)).congr fun j hj => by rw [← hu.1, mword_low _ _ hu.2, h j hj]
  have hi : ∀ {v} (u t), 2 * u + 1 = t ∧ u < 8 → (∀ j, j < n → lane v j = lane (c j) u) →
      Words n (swapAt (ones n * 255) v 32) fun j => mword (Nat.mod (c j) (Nat.pow 2 512)) t := fun u t hu h =>
    (words_swapAt n _ 32 (by decide)).congr fun j hj => by rw [← hu.1, mword_high _ _ hu.2, h j hj]
  exact states_plus hs (states_rounds48 K48 (by decide)
    (lo 0 0 (by decide) h0) (hi 0 1 (by decide) h0) (lo 1 2 (by decide) h1) (hi 1 3 (by decide) h1)
    (lo 2 4 (by decide) h2) (hi 2 5 (by decide) h2) (lo 3 6 (by decide) h3) (hi 3 7 (by decide) h3)
    (lo 4 8 (by decide) h4) (hi 4 9 (by decide) h4) (lo 5 10 (by decide) h5) (hi 5 11 (by decide) h5)
    (lo 6 12 (by decide) h6) (hi 6 13 (by decide) h6) (lo 7 14 (by decide) h7) (hi 7 15 (by decide) h7)
    hs.a hs.b hs.c hs.d hs.e hs.f hs.g hs.h)

theorem force_eq {α : Type} (s : St) (k : St → α) : s.force k = k s := by
  cases s; simp only [St.force, seq_eq]

theorem states_blocks {n : Nat} (m : Nat) {vs : List Nat} {s : St} {c f : Nat → Nat} (hs : States n s f)
    (hl : vs.length = 8 * m) (hv : ∀ i, i < 8 * m → ∀ j, j < n → lane (vs.getD i 0) j = lane (c j) i) :
    States n (blocks (ones n) (mask n) (ones n * 255) m vs s) fun j => hashBlocks m (c j) (f j) := by
  induction m generalizing vs s c f with
  | zero =>
    have : vs = [] := List.length_eq_zero_iff.mp hl
    subst this; exact hs
  | succ m ih =>
    match vs, hl, hv with
    | v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: vs, hl, hv =>
      have hb := states_block hs (hv 0 (by omega)) (hv 1 (by omega)) (hv 2 (by omega)) (hv 3 (by omega))
        (hv 4 (by omega)) (hv 5 (by omega)) (hv 6 (by omega)) (hv 7 (by omega))
      have hr := ih (vs := vs) (c := fun j => c j >>> 512) hb (by simp only [List.length_cons] at hl; omega)
        (fun i hi j hj => by
          rw [show 512 = 64 * 8 by rfl, lane_shiftRight_lanes, ← hv (i + 8) (by omega) j hj]; rfl)
      simp only [hashBlocks, Sha256.seq_eq, blocks, force_eq]
      exact hr

/-! ## The columns -/

theorem rowOnes_succ (r : Nat) : rowOnes (r + 1) = Nat.add 1 (Nat.shiftLeft (rowOnes r) 8192) := rfl

theorem rowOnes_eq (r : Nat) : rowOnes r = rep 128 r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rowOnes_succ, ih, rep, Nat.shiftLeft_eq', Nat.add_eq]

theorem rep_double (g c : Nat) : rep (g * 2) c + rep (g * 2) c <<< (64 * g) = rep g (c * 2) := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    rw [show (c + 1) * 2 = c * 2 + 1 + 1 by omega, rep, rep, rep, ← ih]
    simp only [Nat.shiftLeft_eq]
    rw [show 64 * (g * 2) = 64 * g + 64 * g by omega, Nat.pow_add]
    generalize 2 ^ (64 * g) = B
    generalize rep (g * 2) c = R
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

theorem lane_full (g i : Nat) : lane (2 ^ (64 * g) - 1) i = if i < g then 2 ^ 64 - 1 else 0 := by
  have h := lane_ones_mul g (2 ^ 64 - 1) i (by decide)
  rw [ones_eq] at h
  have h1 := rep_mul 1 g
  rw [show 64 * 1 = 64 by rfl] at h1
  rw [h1] at h
  exact h

theorem lane_sel (g c x p : Nat) : lane (x &&& (rep (g * 2) c <<< (64 * g) - rep (g * 2) c)) p =
    if p < g * 2 * c ∧ p % (g * 2) < g then lane x p else 0 := by
  have e : rep (g * 2) c <<< (64 * g) - rep (g * 2) c = rep (g * 2) c * (2 ^ (64 * g) - 1) := by
    rw [Nat.shiftLeft_eq, Nat.mul_sub, Nat.mul_one]
  have hu : 2 ^ (64 * g) - 1 < 2 ^ (64 * (g * 2)) := by
    have h1 : 0 < 2 ^ (64 * g) := Nat.two_pow_pos _
    have h2 : 2 ^ (64 * g) ≤ 2 ^ (64 * (g * 2)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [e, lane_land, lane_rep_mul _ _ _ _ hu, lane_full]
  by_cases h1 : p < g * 2 * c
  · by_cases h2 : p % (g * 2) < g
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (lane_lt x p)]
    · simp [h1, h2]
  · simp [h1]

theorem half_mod (g i : Nat) (hg : 0 < g) (h : g ≤ i) : i % (g * 2) < g ↔ ¬ (i - g) % (g * 2) < g := by
  have h1 := Nat.div_add_mod i (g * 2)
  have h2 := Nat.mod_lt i (show 0 < g * 2 by omega)
  generalize i % (g * 2) = ρ at *
  generalize i / (g * 2) = q at *
  constructor
  · intro h3
    match q, h1 with
    | 0, h1 => omega
    | q + 1, h1 =>
      have h4 : i - g = (ρ + g) + g * 2 * q := by rw [Nat.mul_succ] at h1; omega
      rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h3
    apply Classical.byContradiction; intro h5
    apply h3
    have h4 : i - g = (ρ - g) + g * 2 * q := by omega
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The mask of `transpose`. -/
abbrev sel (g c : Nat) : Nat := rep (g * 2) c <<< (64 * g) - rep (g * 2) c

theorem lane_zipLo (g c a b p : Nat) (hg : 0 < g) (hp : p < g * 2 * c) :
    lane ((a &&& sel g c) + (b &&& sel g c) <<< (64 * g)) p =
      if p % (g * 2) < g then lane a p else lane b (p - g) := by
  have hb : ∀ i, lane ((b &&& sel g c) <<< (64 * g)) i =
      if i < g then 0 else if i - g < g * 2 * c ∧ (i - g) % (g * 2) < g then lane b (i - g) else 0 := fun i => by
    rw [lane_shiftLeft_lanes, lane_sel]
  rw [lane_add, lane_sel, hb]
  · by_cases h1 : p < g
    · have h2 : p % (g * 2) < g := by rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      simp [hp, h1, h2]
    · have h2 := half_mod g p hg (by omega)
      by_cases h3 : p % (g * 2) < g
      · have h4 := h2.mp h3
        simp [hp, h1, h3, h4]
      · have h4 : (p - g) % (g * 2) < g := Classical.byContradiction fun h => h3 (h2.mpr h)
        simp [h1, h3, h4, show p - g < g * 2 * c by omega]
  · intro i _
    rw [lane_sel, hb]
    have ha := lane_lt a i
    have hb' := lane_lt b (i - g)
    by_cases h1 : i < g
    · simp only [h1, ite_true]; split <;> omega
    · have h2 := half_mod g i hg (by omega)
      by_cases h3 : i % (g * 2) < g
      · have h4 := h2.mp h3
        simp only [h1, h4, and_false, ite_false]; split <;> omega
      · simp only [h1, h3, and_false, ite_false]; split <;> omega

theorem lane_zipHi (g c a b p : Nat) (hg : 0 < g) (hp : p < g * 2 * c) :
    lane ((a >>> (64 * g) &&& sel g c) + (b >>> (64 * g) &&& sel g c) <<< (64 * g)) p =
      if p % (g * 2) < g then lane a (p + g) else lane b p := by
  rw [lane_zipLo g c _ _ p hg hp, lane_shiftRight_lanes, lane_shiftRight_lanes]
  split
  · rfl
  · next h =>
    have : g ≤ p := Classical.byContradiction fun h1 => h (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [show p - g + g = p by omega]

theorem zipLo_spec (s M : Nat) (as bs : List Nat) (h : as.length = bs.length) :
    (zipLo s M as bs).length = as.length ∧ ∀ i, i < as.length →
      (zipLo s M as bs).getD i 0 = (as.getD i 0 &&& M) + (bs.getD i 0 &&& M) <<< s := by
  induction as generalizing bs with
  | nil => exact ⟨by simp [zipLo], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons a as ih =>
    match bs, h with
    | b :: bs, h =>
      have := ih bs (by simpa using h)
      refine ⟨by simp [zipLo, this.1], fun i hi => ?_⟩
      match i with
      | 0 => rfl
      | i + 1 => simpa [zipLo] using this.2 i (by simpa using hi)

theorem zipHi_spec (s M : Nat) (as bs : List Nat) (h : as.length = bs.length) :
    (zipHi s M as bs).length = as.length ∧ ∀ i, i < as.length →
      (zipHi s M as bs).getD i 0 = (as.getD i 0 >>> s &&& M) + (bs.getD i 0 >>> s &&& M) <<< s := by
  induction as generalizing bs with
  | nil => exact ⟨by simp [zipHi], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons a as ih =>
    match bs, h with
    | b :: bs, h =>
      have := ih bs (by simpa using h)
      refine ⟨by simp [zipHi, this.1], fun i hi => ?_⟩
      match i with
      | 0 => rfl
      | i + 1 => simpa [zipHi] using this.2 i (by simpa using hi)

theorem getD_drop' (xs : List Nat) (m i : Nat) : (xs.drop m).getD i 0 = xs.getD (m + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_take' (xs : List Nat) (m i : Nat) (h : i < m) : (xs.take m).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_append' (xs ys : List Nat) (i : Nat) :
    (xs ++ ys).getD i 0 = if i < xs.length then xs.getD i 0 else ys.getD (i - xs.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem block_mod (w d g : Nat) (hw : w < g) : (w + d * g) % (g * 2) = w + g * (d % 2) := by
  have h1 : (w + d * g) % g = w := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  have h2 : (w + d * g) / g = d := by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add]
  rw [Nat.mod_mul, h1, h2]

theorem lane_transpose (k c : Nat) (xs : List Nat) (hl : xs.length = 2 ^ k) :
    (transpose k (rep (2 ^ k) c) xs).length = 2 ^ k ∧ ∀ w, w < 2 ^ k → ∀ p, p < 2 ^ k * c →
      lane ((transpose k (rep (2 ^ k) c) xs).getD w 0) p = lane (xs.getD (p % 2 ^ k) 0) (w + p / 2 ^ k * 2 ^ k) := by
  induction k generalizing c xs with
  | zero =>
    refine ⟨hl, fun w hw p _ => ?_⟩
    have : w = 0 := by simpa using hw
    subst this
    simp [transpose, Nat.mod_one]
  | succ k ih =>
    have hg : 0 < 2 ^ k := Nat.two_pow_pos k
    have e : transpose (k + 1) (rep (2 ^ (k + 1)) c) xs =
        transpose k (rep (2 ^ k) (c * 2))
          (zipLo (64 * 2 ^ k) (sel (2 ^ k) c) (xs.take (2 ^ k)) (xs.drop (2 ^ k))) ++
        transpose k (rep (2 ^ k) (c * 2))
          (zipHi (64 * 2 ^ k) (sel (2 ^ k) c) (xs.take (2 ^ k)) (xs.drop (2 ^ k))) := by
      rw [← rep_double]
      simp only [transpose, seq_eq]
      rfl
    rw [e]
    rw [Nat.pow_succ] at hl ⊢
    generalize 2 ^ k = g at *
    have hta : (xs.take g).length = g := by rw [List.length_take]; omega
    have htb : (xs.take g).length = (xs.drop g).length := by rw [List.length_take, List.length_drop]; omega
    have hlo := zipLo_spec (64 * g) (sel g c) _ _ htb
    have hhi := zipHi_spec (64 * g) (sel g c) _ _ htb
    rw [hta] at hlo hhi
    have i1 := ih (c * 2) _ hlo.1
    have i2 := ih (c * 2) _ hhi.1
    refine ⟨by rw [List.length_append, i1.1, i2.1]; omega, fun w hw p hp => ?_⟩
    have hp' : p < g * (c * 2) := by rw [Nat.mul_comm c 2, ← Nat.mul_assoc]; exact hp
    have hi : p % g < g := Nat.mod_lt _ hg
    have hd : p / g < 2 * c := by
      rw [Nat.div_lt_iff_lt_mul hg, Nat.mul_comm 2 c, Nat.mul_comm (c * 2)]; exact hp'
    have hm : p % (g * 2) = p % g + g * (p / g % 2) := Nat.mod_mul
    have hq : p / (g * 2) = p / g / 2 := by rw [Nat.div_div_eq_div_mul]
    have hP : ∀ w, w < g → w + p / g * g < g * 2 * c := fun w hw => by
      have h1 : (p / g + 1) * g ≤ 2 * c * g := Nat.mul_le_mul_right g hd
      have h2 : g * 2 * c = 2 * c * g := by rw [Nat.mul_comm g 2, Nat.mul_right_comm]
      rw [Nat.succ_mul] at h1
      omega
    have j1 := fun w hw => i1.2 w hw p hp'
    have j2 := fun w hw => i2.2 w hw p hp'
    rw [getD_append', i1.1, hm, hq]
    clear i1 i2 ih
    generalize p % g = i at *
    generalize p / g = d at *
    have hsplit : d = d / 2 * 2 + d % 2 := by omega
    have hdg : d * g = d / 2 * (g * 2) + g * (d % 2) := by
      have h2 : d * g = (d / 2 * 2 + d % 2) * g := by rw [← hsplit]
      rw [h2, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 g, Nat.mul_comm (d % 2) g]
    have hbit : d % 2 = 0 ∨ d % 2 = 1 := by omega
    split
    · next hw1 =>
      rw [j1 w hw1, hlo.2 _ hi, lane_zipLo g c _ _ _ hg (hP w hw1), block_mod _ _ _ hw1,
        getD_take' _ _ _ hi, getD_drop']
      rcases hbit with h | h
      · simp only [h, Nat.mul_zero, Nat.add_zero] at hdg ⊢
        rw [ite_eq_left hw1, hdg]
      · simp only [h, Nat.mul_one] at hdg ⊢
        rw [ite_eq_right (by omega), hdg, Nat.add_comm g i,
          show w + (d / 2 * (g * 2) + g) - g = w + d / 2 * (g * 2) by omega]
    · next hw1 =>
      have hw2 : w - g < g := by omega
      rw [j2 (w - g) hw2, hhi.2 _ hi, lane_zipHi g c _ _ _ hg (hP _ hw2), block_mod _ _ _ hw2,
        getD_take' _ _ _ hi, getD_drop']
      rcases hbit with h | h
      · simp only [h, Nat.mul_zero, Nat.add_zero] at hdg ⊢
        rw [ite_eq_left hw2, hdg, show w - g + d / 2 * (g * 2) + g = w + d / 2 * (g * 2) by omega]
      · simp only [h, Nat.mul_one] at hdg ⊢
        rw [ite_eq_right (by omega), hdg, Nat.add_comm g i,
          show w - g + (d / 2 * (g * 2) + g) = w + d / 2 * (g * 2) by omega]

set_option exponentiation.threshold 8192 in
theorem lane_putChunk (c x p : Nat) : lane (putChunk c x) p = if p < 128 then lane c p else lane x (p - 128) := by
  have e : putChunk c x = (c &&& (1 <<< (64 * 128) - 1)) + x <<< (64 * 128) := rfl
  rw [e, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
    lane_front _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_lane, testBit_lane, Nat.testBit_mod_two_pow]
    by_cases hi : i < 64
    · simp [show 64 * p + i < 64 * 128 by omega]
    · simp [hi]
  · rfl

theorem dealRow_succ (G : Nat) (cs xs : List Nat) :
    dealRow (G + 1) cs xs = putChunk (cs.headD 0) (xs.headD 0) :: dealRow G cs.tail xs.tail := rfl

theorem dealRow_spec (G : Nat) (cs xs : List Nat) :
    (dealRow G cs xs).length = G ∧ ∀ i, i < G →
      (dealRow G cs xs).getD i 0 = putChunk (cs.getD i 0) (xs.getD i 0) := by
  induction G generalizing cs xs with
  | zero => exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ G ih =>
    have := ih cs.tail xs.tail
    refine ⟨by rw [dealRow_succ, List.length_cons, this.1], fun i hi => ?_⟩
    match i with
    | 0 =>
      have h1 : ∀ ys : List Nat, ys.headD 0 = ys.getD 0 0 := fun ys => by cases ys <;> rfl
      rw [dealRow_succ, List.getD_cons_zero, h1, h1]
    | i + 1 =>
      rw [dealRow_succ, List.getD_cons_succ]
      have h := this.2 i (by omega)
      have h1 : ∀ ys : List Nat, ys.tail.getD i 0 = ys.getD (i + 1) 0 := fun ys => by cases ys <;> rfl
      rw [h1, h1] at h
      exact h

theorem deal_succ (r : Nat) (cs : List Nat) :
    deal (r + 1) cs = dealRow 128 cs (deal r (cs.drop 128)) := rfl

theorem lane_deal (r : Nat) (cs : List Nat) :
    (deal r cs).length = 128 ∧ ∀ i, i < 128 → ∀ p, p < 128 * r →
      lane ((deal r cs).getD i 0) p = lane (cs.getD (i + p / 128 * 128) 0) (p % 128) := by
  induction r generalizing cs with
  | zero => exact ⟨List.length_replicate, fun i _ p hp => by omega⟩
  | succ r ih =>
    have h := dealRow_spec 128 cs (deal r (cs.drop 128))
    refine ⟨h.1, fun i hi p hp => ?_⟩
    rw [deal_succ, h.2 i hi, lane_putChunk]
    split
    · next hp1 =>
      rw [show i + p / 128 * 128 = i by omega, Nat.mod_eq_of_lt hp1]
    · next hp1 =>
      rw [(ih (cs.drop 128)).2 i hi _ (by omega), getD_drop',
        show 128 + (i + (p - 128) / 128 * 128) = i + p / 128 * 128 by omega, show (p - 128) % 128 = p % 128 by omega]

theorem lane_columns (r : Nat) (cs : List Nat) :
    (columns r cs).length = 128 ∧ ∀ i, i < 128 → ∀ j, j < 128 * r →
      lane ((columns r cs).getD i 0) j = lane (cs.getD j 0) i := by
  have hd := lane_deal r cs
  have ht := lane_transpose 7 r (deal r cs) hd.1
  rw [columns, rowOnes_eq]
  refine ⟨ht.1, fun i hi j hj => ?_⟩
  have h := ht.2 i hi j hj
  simp only [show 2 ^ 7 = 128 by rfl] at h
  rw [h, hd.2 _ (by omega) _ (by omega), show j % 128 + (i + j / 128 * 128) / 128 * 128 = j by omega,
    show (i + j / 128 * 128) % 128 = i by omega]

/-! ## The check -/

theorem pack_word {x : Nat} (h : x < 2 ^ 256) : pack (word x 0) (word x 1) (word x 2) (word x 3) (word x 4) (word x 5)
    (word x 6) (word x 7) = x := by
  simp only [word_eq, pack_eq]
  omega

theorem pack_lt {a b c d e f g h : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) (hf : f < 2 ^ 32) (hg : g < 2 ^ 32) (hh : h < 2 ^ 32) : pack a b c d e f g h < 2 ^ 256 := by
  rw [pack_eq]; omega

theorem hashBlock_lt (b s : Nat) : hashBlock b s < 2 ^ 256 := by
  have h : ∀ x, Sha256.low x < 2 ^ 32 := fun x => Nat.mod_lt x (by decide)
  exact pack_lt (h _) (h _) (h _) (h _) (h _) (h _) (h _) (h _)

theorem hashBlocks_lt (m c s : Nat) : hashBlocks (m + 1) c s < 2 ^ 256 := by
  induction m generalizing c s with
  | zero => simp only [hashBlocks, Sha256.seq_eq]; exact hashBlock_lt _ _
  | succ m ih => rw [hashBlocks, Sha256.seq_eq]; exact ih _ _

theorem low_lane (p j : Nat) : Sha256.low (Nat.shiftRight p (Nat.mul 64 j)) = lane p j % 2 ^ 32 := by
  have e : Sha256.low (Nat.shiftRight p (Nat.mul 64 j)) = p >>> (64 * j) % 2 ^ 32 := rfl
  rw [e, lane, Nat.mod_mod_of_dvd _ (by decide)]

theorem high_lane (p j : Nat) :
    Sha256.low (Nat.shiftRight p (Nat.add (Nat.mul 64 j) 32)) = lane p j >>> 32 % 2 ^ 32 := by
  have e : Sha256.low (Nat.shiftRight p (Nat.add (Nat.mul 64 j) 32)) = p >>> (64 * j + 32) % 2 ^ 32 := rfl
  rw [e, lane, mod_shiftRight_mod _ _ _ _ (by decide), Nat.shiftRight_add]

theorem states_start (n p q x y : Nat) : States n (start (mask n) p q x y) (laneState p q x y) := by
  have lo : ∀ v, Words n (v &&& mask n) fun j => Sha256.low (Nat.shiftRight v (Nat.mul 64 j)) := fun v =>
    words_mask fun j _ => (low_lane v j).symm
  have hi : ∀ v, Words n (v >>> 32 &&& mask n) fun j => Sha256.low (Nat.shiftRight v (Nat.add (Nat.mul 64 j) 32)) :=
    fun v => words_mask fun j _ => by rw [high_lane, lane_shiftRight_mod _ _ _ _ (by decide)]
  exact states_pack (lo p) (hi p) (lo q) (hi q) (lo x) (hi x) (lo y) (hi y)

/-- Two words side by side in the next lane. -/
theorem next_words {n a b p : Nat} {f g : Nat → Nat} (ha : Words n a f) (hb : Words n b g)
    (h : Nat.beq (Nat.add a (Nat.shiftLeft b 32)) (Nat.shiftRight p 64) = true) (j : Nat) (hj : j < n) :
    Sha256.low (Nat.shiftRight p (Nat.mul 64 (j + 1))) = f j ∧
      Sha256.low (Nat.shiftRight p (Nat.add (Nat.mul 64 (j + 1)) 32)) = g j := by
  have h1 : a + b <<< 32 = p >>> (64 * 1) := Nat.eq_of_beq_eq_true h
  have hs : ∀ i, lane (b <<< 32) i = lane b i <<< 32 := fun i => lane_shiftLeft b 32 i hb.lt (by decide)
  have h2 : lane p (j + 1) = f j + g j * 2 ^ 32 := by
    rw [← lane_shiftRight_lanes, ← h1, lane_add, hs, Nat.shiftLeft_eq, ha.eq j hj, hb.eq j hj]
    intro i _
    have := ha.lt i
    have := hb.lt i
    rw [hs, Nat.shiftLeft_eq]
    omega
  have h3 := ha.word_lt hj
  have h4 := hb.word_lt hj
  rw [low_lane, high_lane, h2, Nat.shiftRight_eq_div_pow]
  constructor <;> omega

theorem isNext_states {n p q x y : Nat} {s : St} {f : Nat → Nat} (hs : States n s f) (hf : ∀ j, f j < 2 ^ 256)
    (h : s.isNext p q x y = true) (j : Nat) (hj : j < n) : laneState p q x y (j + 1) = f j := by
  cases s with
  | mk a b c d e f' g h' =>
    simp only [St.isNext, Bool.and_eq_true] at h
    have h1 := next_words hs.a hs.b h.1 j hj
    have h2 := next_words hs.c hs.d h.2.1 j hj
    have h3 := next_words hs.e hs.f h.2.2.1 j hj
    have h4 := next_words hs.g hs.h h.2.2.2 j hj
    rw [laneState, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, pack_word (hf j)]

/-- Chunks that lead from each hash value of a sequence to the next. -/
theorem hashChunks_chain {chunk : Nat → Nat} (n q : Nat) (f : Nat → Nat)
    (h : ∀ j, j < n → hashBlocks 16 (chunk (q + j)) (f j) = f (j + 1)) : hashChunks chunk n q (f 0) = f n := by
  induction n generalizing q f with
  | zero => rfl
  | succ n ih =>
    rw [hashChunks, Sha256.seq_eq, show hashBlocks 16 (chunk q) (f 0) = f 1 from h 0 (by omega)]
    exact ih (q + 1) (fun j => f (j + 1)) fun j hj => by
      rw [show q + 1 + j = q + (j + 1) by omega]; exact h (j + 1) (by omega)

/-- **What `check` says**: the `n` chunks from the chunk `q` on lead from the hash value `s` to the hash value `t`.
`q` is the first of them in the file. -/
theorem hashChunks_of_check {chunks : List Nat} {q n s t : Nat} {w : Witness}
    (h : check (chunks.drop q) n s t w = true) : hashChunks (fun i => chunks.getD i 0) n q s = t := by
  simp only [check, seq_eq, Bool.and_eq_true] at h
  obtain ⟨h0, hn, h⟩ := h
  have h0 := Nat.eq_of_beq_eq_true h0
  have hn := Nat.eq_of_beq_eq_true hn
  have hc := lane_columns ((n + 127) / 128) (chunks.drop q)
  have hb := states_blocks 16 (states_start n (join w.ab) (join w.cd) (join w.ef) (join w.gh)) hc.1
    (c := fun j => (chunks.drop q).getD j 0) fun i hi j hj => hc.2 i hi j (by omega)
  have hnext := isNext_states hb (fun j => hashBlocks_lt 15 _ _) h
  rw [← h0, ← hn]
  exact hashChunks_chain n q _ fun j hj => by rw [hnext j hj, getD_drop']

/-- **What `fastCheck` says: the SHA-256 of the file is `digest`.** -/
theorem sha256_of_fast {chunks : List Nat} {size digest : Nat} {w : Witness}
    (h : fastCheck chunks size w digest = true) : sha256 (fun q => chunks.getD q 0) size = digest := by
  simp only [fastCheck, seq_eq, Bool.and_eq_true] at h
  rw [sha256_of_chunks rfl (hashChunks_of_check (q := 0) h.1)]
  exact Nat.eq_of_beq_eq_true h.2

end Doppio.Bytes.Sha256.Fast
