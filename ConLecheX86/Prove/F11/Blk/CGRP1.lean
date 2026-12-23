import ConLecheX86.Prove.F11.Blk.CGFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [IndCtx σ] [XHost] in
theorem ult64_nat {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : a.ult (BitVec.ofNat 64 n) = true) :
    a.toNat < n := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega

omit [IndCtx σ] [XHost] in
theorem ult64_nat_false {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : a.ult (BitVec.ofNat 64 n) = false) :
    n ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega

omit [IndCtx σ] [XHost] in
theorem hi32_nat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = w.toNat / 2 ^ 32 % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

omit [IndCtx σ] [XHost] in
theorem getD_drop' (l : List (BitVec 64)) (n i : Nat) : (l.drop n).getD i 0#64 = l.getD (n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

end ConLecheX86.Prove.F11.Blk
