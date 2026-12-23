import ConLecheX86.Prove.Walk.AbsGoC
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.M3a.InstRevLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.Prove.Walk

/-- **The cutoff of the model is the header bit**: `fvCut` is the F_FVAR bit clear. -/
theorem cut_fv (st : Store) (x : Handle) : fvCut st x = !(st.hasFV x) := rfl

/-- The key register of `abs_go__miss`: `rsi << 32 | rdi` with `rdi < 2^32`, `rsi < 2^32` is `absKey`. -/
theorem key_or {rdi rsi : BitVec 64} (h1 : rdi.toNat < 2 ^ 32) (h2 : rsi.toNat < 2 ^ 32) :
    (rsi <<< 32 ||| rdi) = absKey rdi.toNat rsi.toNat :=
  key_regs rfl rfl h1 h2

/-- The keys of two visits in range are equal only for the same visit. -/
theorem absKey_inj {e c e' c' : Nat} (he : e < 2 ^ 32) (hc : c < 2 ^ 31) (he' : e' < 2 ^ 32) (hc' : c' < 2 ^ 31)
    (h : absKey e c = absKey e' c') : e = e' ∧ c = c' := by
  have := congrArg BitVec.toNat h
  simp only [absKey, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- **The slot address of the text** (`((key * HC) >> 44) & -16`, plus the area's address, plus kind 2's offset) is
the area's byte `16 j`, `j = kslot 2 (slotOf key)`, with no wrap. -/
theorem slot_addr (wbase key : BitVec 64) (hw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + 2097152#64).toNat =
      wbase.toNat + 16 * kslot absWalkKind (slotOf key) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  have hw' := wbase.isLt
  unfold kslot absWalkKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat]
  omega

open ConLecheX86.Link in
/-- A projection's F_FVAR bit is its structure's, so its cutoff is its structure's. -/
theorem proj_cut {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : fvCut st e = fvCut st h := by
  have hl : st.hasFV h = st.hasFV e := by simp only [Store.hasFV, hdrD_of_viewE hwf hv, hdrOf]
  simp only [fvCut, hl]

end ConLecheX86.Prove.Walk.AbsGo
