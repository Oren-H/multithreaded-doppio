import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.InstRev3
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkBVar

variable [XHost]

/-! ## Word indices, values and the header in the forms the stepper leaves -/

theorem idx4 {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (r * 4#64).toNat / 4 = r.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem setWidth32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The machine writes the header, then words 1 and 2 (the image lists them in that order). -/
def hdrBVar (r : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (if (65535#64).ult (r + 1#64) = true then 65535#64 else r + 1#64) <<< 16 |||
    4097#32)

/-- The range part of the header: `min (i + 1) 65535`. -/
theorem rng_toNat {r : BitVec 64} (h : r.toNat < 65536) :
    (if (65535#64).ult (r + 1#64) = true then 65535#64 else r + 1#64).toNat = min (r.toNat + 1) 65535 := by
  have h1 : (r + 1#64).toNat = r.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  split
  · rename_i hu
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, h1] at hu
    have : (65535#64).toNat = 65535 := by decide
    rw [this] at hu ⊢; omega
  · rename_i hu
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, h1] at hu
    have : (65535#64).toNat = 65535 := by decide
    rw [this] at hu; rw [h1]; omega

/-- `x ||| 4097` for `x = 65536 m`: disjoint bits, so a sum. -/
theorem or_hdr (m : Nat) : 65536 * m ||| 4097 = 4097 + 65536 * m := by
  have e := Nat.shiftLeft_add_eq_or_of_lt (show 4097 < 2 ^ 16 by decide) m
  rw [Nat.shiftLeft_eq] at e
  rw [show 65536 * m = m * 2 ^ 16 by omega, ← e]
  omega

theorem hdrBVar_toNat {r : BitVec 64} (h : r.toNat < 65536) :
    (hdrBVar r).toNat = 4097 + 65536 * min (r.toNat + 1) 65535 := by
  unfold hdrBVar
  have hc := rng_toNat h
  generalize (if (65535#64).ult (r + 1#64) = true then 65535#64 else r + 1#64) = c at hc ⊢
  have hlt : (BitVec.setWidth 32 c <<< 16 ||| 4097#32).toNat < 2 ^ 64 := by
    have := BitVec.isLt (BitVec.setWidth 32 c <<< 16 ||| 4097#32); omega
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, hc, Nat.shiftLeft_eq]
  have h5 : (4097#32).toNat = 4097 := by decide
  have e0 : min (r.toNat + 1) 65535 % 2 ^ 32 * 2 ^ 16 % 2 ^ 32 = 65536 * min (r.toNat + 1) 65535 := by omega
  rw [h5, e0, or_hdr]

/-- The header word of a new bvar node stands for the node M1 interns. -/
theorem hdrBVar_ok (st : Store) {r : BitVec 64} (h : r.toNat < 65536) :
    HdrOK (hdrBVar r) (.e (.bvar r.toNat)) (hdrOf st (.e (.bvar r.toNat))) (st.resOf (.e (.bvar r.toNat))) := by
  have e := hdrBVar_toNat h
  have hres : st.resOf (.e (.bvar r.toNat)) = true := rfl
  have hhdr : hdrOf st (.e (.bvar r.toNat)) = { lbr := lbrSucc r.toNat } := rfl
  rw [hhdr, hres]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fld _ 0 8 = 1
    unfold fld; rw [e]; omega
  · have : fld (hdrBVar r) 8 1 = 0 := by unfold fld; rw [e]; omega
    rw [this]; simp
  · have : fld (hdrBVar r) 9 1 = 0 := by unfold fld; rw [e]; omega
    rw [this]; simp
  · have : fld (hdrBVar r) 10 1 = 0 := by unfold fld; rw [e]; omega
    rw [this]; simp
  · show fld _ 16 16 = lbrSucc r.toNat
    unfold fld lbrSucc satLbr; rw [e]; omega

end ConLecheX86.Prove.Store.MkBVar
