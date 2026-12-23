import ConLecheX86.Prove.F11.Blk.CGLem
import ConLecheX86.Prove.F11.Blk.CGRSt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs wordsRO_split)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [IndCtx σ] [XHost] in
theorem cgj_ult64 {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : a.ult (BitVec.ofNat 64 n) = true) :
    a.toNat < n := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega

omit [IndCtx σ] [XHost] in
theorem cgj_ult64_false {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : a.ult (BitVec.ofNat 64 n) = false) :
    n ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega

omit [IndCtx σ] [XHost] in
/-- Two 32-bit stores into a word (bytes 0 and 4). -/
theorem cgj_putW_pair (w : BitVec 64) (a b : BitVec 32) :
    putW (putW w 0 .W32 a) 4 .W32 b = BitVec.ofNat 64 (a.toNat + 2 ^ 32 * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW _ _ _ _ (by decide), toNat_putW _ _ _ _ (by decide)]
  have h1 := w.isLt
  have h2 : a.toNat < 2 ^ 32 := a.isLt
  have h3 : b.toNat < 2 ^ 32 := b.isLt
  simp only [show Width.bytes .W32 = 4 from rfl, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.mod_one,
    Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at *
  omega

omit [IndCtx σ] [XHost] in
theorem cgj_getD_drop (l : List (BitVec 64)) (n i : Nat) : (l.drop n).getD i 0#64 = l.getD (n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [IndCtx σ] [XHost] in
/-- CS word 0 as the stepper writes it (two u32 stores: the name, the type). -/
theorem cgj_w0 (bw : List (BitVec 64)) (n : Nat) (v : BitVec 64) :
    putW (putW v 0 .W32 (BitVec.setWidth 32 ((bw.drop n).getD 1 0#64 >>> 0))) 4 .W32
        (BitVec.setWidth 32 ((bw.drop n).getD 2 0#64 >>> 0)) =
      BitVec.ofNat 64 ((lo32 bw (n + 1)).toNat + 2 ^ 32 * (lo32 bw (n + 2)).toNat) := by
  rw [cgj_putW_pair, cgj_getD_drop, cgj_getD_drop, BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]

omit [IndCtx σ] [XHost] in
/-- CS word 1 as the stepper writes it (the field count, the member). -/
theorem cgj_w1 (bw : List (BitVec 64)) (n m : Nat) (v r : BitVec 64) (hr : r.toNat = m) (hm : m < 2 ^ 32) :
    putW (putW v 0 .W32 (BitVec.setWidth 32 ((bw.drop n).getD 3 0#64 >>> 32))) 4 .W32 (BitVec.setWidth 32 r) =
      BitVec.ofNat 64 ((hi32 bw (n + 3)).toNat + 2 ^ 32 * m) := by
  rw [cgj_putW_pair, cgj_getD_drop]
  have : (BitVec.setWidth 32 r).toNat = m := by rw [BitVec.toNat_setWidth, hr]; omega
  rw [this]

omit [IndCtx σ] [XHost] in
/-- CS word 2 as the stepper writes it (the lps address). -/
theorem cgj_w2 (bb : BitVec 64) (bw : List (BitVec 64)) (n : Nat) :
    bb + BitVec.setWidth 64 (BitVec.setWidth 32 ((bw.drop n).getD 1 0#64 >>> 32)) * 8#64 =
      bb + BitVec.ofNat 64 (8 * (hi32 bw (n + 1)).toNat) := by
  congr 1
  rw [cgj_getD_drop]
  apply BitVec.eq_of_toNat_eq
  have h := (BitVec.setWidth 32 (bw.getD (n + 1) 0#64 >>> 32)).isLt
  simp only [hi32, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h ⊢
  omega

omit [IndCtx σ] [XHost] in
/-- The low half of a word after a u32 store at byte 0. -/
theorem cgj_lo_putW0 (w : BitVec 64) (a : BitVec 32) : BitVec.setWidth 32 (putW w 0 .W32 a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [putW0_32, BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  have := a.isLt
  omega

omit [IndCtx σ] [XHost] in
theorem cgj_mend_word (l : List (BitVec 64)) (w r : BitVec 64) (c n : Nat) (hl : 2 < l.length)
    (hr : r.toNat = c + n) (hc : c + n < 2 ^ 32) :
    putW ((l.set 2 (putW w 0 .W32 (BitVec.ofNat 32 c))).getD 2 0#64) 4 .W32
        (BitVec.setWidth 32 r - BitVec.setWidth 32 ((l.set 2 (putW w 0 .W32 (BitVec.ofNat 32 c))).getD 2 0#64)) =
      BitVec.ofNat 64 (c + 2 ^ 32 * n) := by
  have hg : (l.set 2 (putW w 0 .W32 (BitVec.ofNat 32 c))).getD 2 0#64 = putW w 0 .W32 (BitVec.ofNat 32 c) := by
    simp [List.getD_eq_getElem?_getD, hl]
  rw [hg, cgj_lo_putW0, cgj_putW_pair]
  congr 1
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_setWidth, hr]
  omega

end ConLecheX86.Prove.F11.Blk
