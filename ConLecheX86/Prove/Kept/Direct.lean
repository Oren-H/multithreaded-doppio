import X86WP.Heap.Pick
import X86WP.Heap.Store

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.Kept

/-- The golden-ratio multiplier of the hash tables (R0 `HC_BIN`). -/
def HCB : BitVec 64 := 11400714819323198485#64

@[irreducible] def SPARE_WORDS : Nat := 65536

theorem SPARE_WORDS_eq : SPARE_WORDS = 65536 := by unfold SPARE_WORDS; rfl

structure DImg where
  base : BitVec 64
  lg : Nat
  ws : List (BitVec 64)
  spare : List (BitVec 64) := []

namespace DImg

/-- The number of slots. -/
def cap (t : DImg) : Nat := 2 ^ t.lg

/-- The slot of a hash word `h`: its top `lg` bits. -/
def slotOf (t : DImg) (h : BitVec 64) : Nat := h.toNat / 2 ^ (64 - t.lg)

/-- The key word of slot `i`. -/
def w0 (t : DImg) (i : Nat) : BitVec 64 := t.ws.getD (2 * i) 0#64

/-- The value word of slot `i`. -/
def w1 (t : DImg) (i : Nat) : BitVec 64 := t.ws.getD (2 * i + 1) 0#64

/-- Slot `i` written with the two words `a`, `b`. -/
def put (t : DImg) (i : Nat) (a b : BitVec 64) : DImg := { t with ws := (t.ws.set (2 * i) a).set (2 * i + 1) b }

def spares (t : DImg) : DImg := { t with ws := t.spare }

def setSpare (t : DImg) (ws : List (BitVec 64)) : DImg := { t with spare := ws }

end DImg

/-- The table's shape: `1 ≤ lg ≤ 56`, `2 * 2^lg` words, the slots inside the address space. -/
structure DOK (t : DImg) : Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 56
  len : t.ws.length = 2 * 2 ^ t.lg

def DCells (S oB oM oS : BitVec 64) (t : DImg) : SepProp :=
  ((S + oB) ↦₆₄ t.base) ∗ ((S + oM) ↦₆₄ BitVec.ofNat 64 ((2 ^ t.lg - 1) * 16)) ∗
    ((S + oS) ↦₆₄ BitVec.ofNat 64 (60 - t.lg)) ∗ (t.base ↦₆₄* t.ws) ∗ ((S + 56098816#64) ↦₆₄* t.spare)

example : True := by have := @DCells.eq_1; trivial

/-! ## The slot arithmetic -/

theorem slotOf_lt (t : DImg) (h : BitVec 64) (hl : t.lg ≤ 64) : t.slotOf h < t.cap := by
  unfold DImg.slotOf DImg.cap
  have := h.isLt
  have hp : 2 ^ 64 = 2 ^ (64 - t.lg) * 2 ^ t.lg := by rw [← Nat.pow_add]; congr 1; lia
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rw [Nat.mul_comm, ← hp]; exact this

/-- `x &&& (M <<< k) = ((x >>> k) &&& M) <<< k` on natural numbers. -/
theorem nat_and_shl (x M k : Nat) : x &&& (M <<< k) = ((x >>> k) &&& M) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · have e : k + (i - k) = i := by lia
    simp only [ge_iff_le, h, decide_true, Bool.true_and, e]
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

/-- The shift count `movzbl oS(%r14), %ecx; shrq %cl, %r` reads from the cell `60 - lg`. -/
theorem shamt60 {lg : Nat} (h1 : 1 ≤ lg) (h2 : lg ≤ 56) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (60 - lg)))))).toNat &&& 63 = 60 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

/-- The machine's byte offset of a slot: `((h >>> (60 - lg)) &&& ((2^lg - 1) * 16))` is `16 *` the slot. -/
theorem off_eq (h : BitVec 64) {lg : Nat} (h1 : 1 ≤ lg) (h2 : lg ≤ 56) :
    ((h >>> (60 - lg)) &&& BitVec.ofNat 64 ((2 ^ lg - 1) * 16)).toNat = 16 * (h.toNat / 2 ^ (64 - lg)) := by
  have hp : 2 ^ lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h2
  have hpos : 0 < 2 ^ lg := Nat.two_pow_pos _
  have hM : (2 ^ lg - 1) * 16 < 2 ^ 64 := by
    have : (2 : Nat) ^ 56 * 16 < 2 ^ 64 := by decide
    have : (2 ^ lg - 1) * 16 ≤ 2 ^ 56 * 16 := Nat.mul_le_mul_right _ (by lia)
    lia
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM,
    show (2 ^ lg - 1) * 16 = (2 ^ lg - 1) <<< 4 by rw [Nat.shiftLeft_eq], nat_and_shl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, ← Nat.shiftRight_add,
    show 60 - lg + 4 = 64 - lg by lia, Nat.shiftRight_eq_div_pow]
  have hlt : h.toNat / 2 ^ (64 - lg) < 2 ^ lg := by
    have := h.isLt
    have hq : 2 ^ 64 = 2 ^ (64 - lg) * 2 ^ lg := by rw [← Nat.pow_add]; congr 1; lia
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hq]; exact this
  rw [Nat.mod_eq_of_lt hlt]
  lia

/-- `r = rsi << 32 | rdi` is the key word of the pair `(u, v)`. -/
theorem key_regs {x y : BitVec 64} {u v : Nat} (hx : x.toNat = u) (hy : y.toNat = v) (hu : u < 2 ^ 32)
    (hv : v < 2 ^ 32) : y <<< 32 ||| x = BitVec.ofNat 64 (u + v * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hv' : v * 2 ^ 32 < 2 ^ 64 := by
    have : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 32)
    lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hx, hy, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt (by lia : u + v * 2 ^ 32 < 2 ^ 64), Nat.mul_comm v (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hu]
  lia

end ConLecheX86.Prove.Kept
