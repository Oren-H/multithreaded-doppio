import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

theorem lp_and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-! ## 1. The memo put -/

/-- An 8-byte word is rebuilt by a 4-byte store of its low half at byte 0 and then of its high half at byte 4,
whatever the word held before. -/
theorem putW_lo_hi (x W : BitVec 64) :
    putW (putW x 0 .W32 (W.setWidth 32)) 4 .W32 ((W >>> 32).setWidth 32) = W := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ 4 .W32 _ (by decide)]
  have hlo : (putW x 0 .W32 (W.setWidth 32)).toNat % 2 ^ 32 = W.toNat % 2 ^ 32 := by
    have := congrArg BitVec.toNat (lo_putW0 x (W.setWidth 32))
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
    exact this
  have hy := (putW x 0 .W32 (W.setWidth 32)).isLt
  simp only [Width.bytes]
  rw [hlo, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (show (putW x 0 .W32 (W.setWidth 32)).toNat < 2 ^ (8 * (4 + 4)) from hy),
    Nat.zero_mul, Nat.add_zero]
  simp only [Width.bits]
  have hW := W.isLt
  omega

theorem put2_eq (ws : List (BitVec 64)) (j : Nat) (key W : BitVec 64) (hj : 2 * j + 1 < ws.length) :
    (ws.set (2 * j) key).set (2 * j + 1) W = wPut ws j key (W.setWidth 32) ((W >>> 32).setWidth 32) := by
  unfold wPut
  simp only
  have hl : 2 * j + 1 < (ws.set (2 * j) key).length := by rw [List.length_set]; exact hj
  have hl2 : 2 * j + 1 <
      ((ws.set (2 * j) key).set (2 * j + 1)
        (putW ((ws.set (2 * j) key).getD (2 * j + 1) 0#64) 0 .W32 (W.setWidth 32))).length := by
    rw [List.length_set]; exact hl
  rw [getD_set_same _ _ _ (by rw [List.length_set] at hl2; exact hl2), List.set_set, putW_lo_hi]

/-! ## 2. The stamp word (`movl 532(%r14),%edx; movl $1,%eax; shlq $32,%rax; orq %rdx,%rax`) -/

/-- The bits of the literal `2^32`. -/
theorem lit32_bit (i : Nat) : (4294967296#64).getLsbD i = decide (i = 32) := by
  rw [BitVec.getLsbD_ofNat, show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.testBit_two_pow]
  by_cases h : i = 32
  · subst h; decide
  · simp [h]; omega

theorem stamp_lo' (g : BitVec 32) : ((4294967296#64 ||| g.setWidth 64).setWidth 32) = g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, lit32_bit, hi]
  have e1 : i ≠ 32 := by omega
  have e2 : i < 64 := by omega
  simp [e1, e2]

theorem stamp_hi' (g : BitVec 32) : (((4294967296#64 ||| g.setWidth 64) >>> 32).setWidth 32) = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, lit32_bit, hi,
    BitVec.getLsbD_one]
  rw [BitVec.getLsbD_of_ge g (32 + i) (by omega)]
  simp

/-- The text's `movl $1,%eax; shlq $32,%rax` is the literal `2^32`. -/
theorem one_shl32 : (1#64 <<< 32) = 4294967296#64 := by decide

theorem stamp_lo (g : BitVec 32) : ((1#64 <<< 32 ||| g.setWidth 64).setWidth 32) = g := by
  rw [one_shl32]; exact stamp_lo' g

theorem stamp_hi (g : BitVec 32) : (((1#64 <<< 32 ||| g.setWidth 64) >>> 32).setWidth 32) = 1#32 := by
  rw [one_shl32]; exact stamp_hi' g

/-! ## 3. The slot address of kind 6 -/

/-- **The slot address of the text** (`((HC * key) >> 44) & -16`, plus the walk area's address `A` with kind 6's
offset in `rbx`) is the area's byte `16 j`, `j = kslot lpKind (slotOf key)`. -/
theorem slot_addr6 (A key : BitVec 64) (_hw : A.toNat + 8 * aWords ≤ 2 ^ 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + (A + 6291456#64) =
      A + BitVec.ofNat 64 (16 * kslot lpKind (slotOf key)) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [lp_and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  apply BitVec.eq_of_toNat_eq
  have hA := A.isLt
  unfold kslot lpKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem slot_lt6 (key : BitVec 64) : 2 * kslot lpKind (slotOf key) + 1 < aWords := by
  have hs := slotOf_lt key
  unfold kslot lpKind at *
  simp only [kSlots, aWords, kWords] at *
  omega

/-! ## 4. The tag byte names the node's shape -/

theorem tag_eq {v : Node} {k : Nat} (h : BitVec.ofNat 8 (tagOf v) = BitVec.ofNat 8 k) (hk : k < 256) :
    tagOf v = k := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F10.B3.rd_tagOf_lt v),
    Nat.mod_eq_of_lt hk] at this
  exact this

theorem tag1 {v : Node} (h : tagOf v = 1) : ∃ i, v = .e (.bvar i) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag2 {v : Node} (h : tagOf v = 2) : ∃ i ty, v = .e (.fvar i ty) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag3 {v : Node} (h : tagOf v = 3) : ∃ u, v = .e (.sort u) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag4 {v : Node} (h : tagOf v = 4) : ∃ n us, v = .e (.const n us) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag5 {v : Node} (h : tagOf v = 5) : ∃ f a, v = .e (.app f a) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag6 {v : Node} (h : tagOf v = 6) : ∃ t b, v = .e (.lam t b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag7 {v : Node} (h : tagOf v = 7) : ∃ t b, v = .e (.forallE t b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag8 {v : Node} (h : tagOf v = 8) : ∃ t w b, v = .e (.letE t w b) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag9 {v : Node} (h : tagOf v = 9) : ∃ n, v = .e (.natLit n) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag10 {v : Node} (h : tagOf v = 10) : ∃ s, v = .e (.strLit s) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag11 {v : Node} (h : tagOf v = 11) : ∃ sn i e, v = .e (.proj sn i e) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag20 {v : Node} (h : tagOf v = 20) : ∃ n, v = .l (.param n) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

theorem tag21 {v : Node} (h : tagOf v = 21) : ∃ us, v = .ls us := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

/-! ## 5. The element read of a level list (`leaq (%r15,%rbp,8),%rcx; movl 16(%rcx,%r13,4),%edi`) -/

/-! ## 6. The field reads of a compound node -/

/-- **The two halves of a field word** `pack x y`. With `hf : FieldsOK ws h v` the use is one term, no `rw`:
for a one-word shape (`app`, `lam`, `forallE`, `sort`, `const`, `fvar`, `strLit`, `succ`, `max`, `imax`,
`param`) `hf` itself is the word equation (`lo_hi_of_pack hf hx hy`, `.1` the low half, `.2` the high half;
`sort`/`succ`/`param`/`strLit` with `(by decide)` for the `0`); for `letE` and `proj` word `h + 1` is `hf.1`,
and `letE`'s word `h + 3` is `hf.2` (`(lo_hi_of_pack hf.2 hb (by decide)).1 : ... = BitVec.ofNat 32 b`). -/
theorem lo_hi_of_pack {w : BitVec 64} {x y : Nat} (hw : w = pack x y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    w.setWidth 32 = BitVec.ofNat 32 x ∧ (w >>> 32).setWidth 32 = BitVec.ofNat 32 y := by
  subst hw
  exact ⟨F10.B3.pack_lo32 hx hy, F10.B3.pack_hi32 hx hy⟩

end ConLecheX86.Prove.F9.Lp
