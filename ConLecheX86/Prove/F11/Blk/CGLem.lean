import ConLecheX86.Prove.F11.Blk.CGFacts
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

/-! # `ib_ctor_groups`: word-list, stack and bit helpers for pass 2 and the entry -/

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

/-- A word list split after `n` words. -/
theorem words_split (a : BitVec 64) (ws : List (BitVec 64)) (n : Nat) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ ((a + BitVec.ofNat 64 (8 * (ws.take n).length)) ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  exact WordList.words_append a _ _

/-- A word list with word `n + i` replaced, split after `n` words. -/
theorem words_split_set (a : BitVec 64) (l : List (BitVec 64)) (n i : Nat) (v : BitVec 64) (hn : n ≤ l.length) :
    (a ↦₆₄* l.set (n + i) v) = (a ↦₆₄* l.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄* (l.drop n).set i v) := by
  have hl : (l.take n).length = n := by rw [List.length_take]; lia
  have e : l.set (n + i) v = l.take n ++ (l.drop n).set i v := by
    conv => lhs; rw [← List.take_append_drop n l]
    rw [List.set_append_right _ _ (by lia), hl, Nat.add_sub_cancel_left]
  rw [e, WordList.words_append, hl]

/-- A 32-bit store at byte 0 of a word, as `putW`. -/
theorem putW0_32 (w : BitVec 64) (v : BitVec 32) : putW w 0 .W32 v = w.extractLsb' 32 32 ++ v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ _ _ _ (by decide), BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat]
  have := w.isLt
  have hv := v.isLt
  simp only [show Width.bytes .W32 = 4 from rfl, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.mul_one, Nat.zero_add]
  lia

/-- A 32-bit store at byte 4 of a word: `cgSetHi32`. -/
theorem sethi_eq (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n ++ w.extractLsb' 0 32 = cgSetHi32 w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat, cgSetHi32, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := w.isLt
  have e1 : w.toNat &&& 4294967295 % 2 ^ 64 = w.toNat % 2 ^ 32 := by
    rw [show 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e2 : (n % 2 ^ (32 + 32)) <<< 32 % 2 ^ (32 + 32) = 2 ^ 32 * n := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := n) (by lia)]; lia
  rw [e1, e2, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by lia)]
  simp only [Nat.shiftRight_zero, Nat.mod_eq_of_lt hn]
  lia

theorem split8' {lo r q : BitVec 64} (hq : r - 8#64 = q) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 h, hq]

/-- The stack area below the return cell `sp + 56` as the frame's seven slots, the callee's return cell and the
rest. -/
theorem stk_split (lo sp : BitVec 64) (hs : sp.toNat + 56 < 2 ^ 64) (h : lo.toNat + 64 ≤ sp.toNat + 56) :
    memRegion lo ((sp + 56#64).toNat - lo.toNat) =
      (memRegion (sp + 48#64) 8 ∗ memRegion (sp + 40#64) 8 ∗ memRegion (sp + 32#64) 8 ∗ memRegion (sp + 24#64) 8 ∗
      memRegion (sp + 16#64) 8 ∗ memRegion (sp + 8#64) 8 ∗ memRegion sp 8 ∗ memRegion (sp - 8#64) 8 ∗
      memRegion lo ((sp - 8#64).toNat - lo.toNat)) := by
  have e : ∀ c : Nat, c ≤ 56 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := by
    intro c hc; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e56 := e 56 (by lia)
  have e48 := e 48 (by lia)
  have e40 := e 40 (by lia)
  have e32 := e 32 (by lia)
  have e24 := e 24 (by lia)
  have e16 := e 16 (by lia)
  have e8 := e 8 (by lia)
  rw [split8' (q := sp + 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (56#64) = BitVec.ofNat 64 56 from rfl, e56]; lia),
    split8' (q := sp + 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (48#64) = BitVec.ofNat 64 48 from rfl, e48]; lia),
    split8' (q := sp + 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (40#64) = BitVec.ofNat 64 40 from rfl, e40]; lia),
    split8' (q := sp + 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (32#64) = BitVec.ofNat 64 32 from rfl, e32]; lia),
    split8' (q := sp + 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (24#64) = BitVec.ofNat 64 24 from rfl, e24]; lia),
    split8' (q := sp + 8#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (16#64) = BitVec.ofNat 64 16 from rfl, e16]; lia),
    split8' (q := sp) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [show (8#64) = BitVec.ofNat 64 8 from rfl, e8]; lia),
    split8' (q := sp - 8#64) rfl (by lia)]

/-- u32 cells as owned bytes. -/
theorem cg_words32_region (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    IbList A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; lia)]
    refine sepConj_mono ?_ (by have := ih (A + 4#64) (by simp only [List.length_cons] at hb; lia); exact this)
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-- A 32-bit store at byte 4 of a word, as `putW`: `cgSetHi32`. -/
theorem putW4_32 (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) :
    putW w 4 .W32 (BitVec.ofNat 32 n) = cgSetHi32 w n := by
  rw [← sethi_eq w n hn]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ _ _ _ (by decide), BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat]
  have := w.isLt
  simp only [show Width.bytes .W32 = 4 from rfl, show Width.bits .W32 = 32 from rfl, Nat.shiftRight_zero,
    BitVec.toNat_ofNat]
  have e : w.toNat / 2 ^ (8 * (4 + 4)) = 0 := Nat.div_eq_of_lt (by lia)
  rw [e]
  lia

variable {σ : Type} [IndCtx σ]

end ConLecheX86.Prove.F11.Blk
