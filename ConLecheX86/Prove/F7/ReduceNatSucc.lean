import ConLecheX86.Prove.F7.ReduceNatBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (to_any to_any2 any_drop zext32 live_of_decode)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- The name compare `cmpl 8212(%r14), %edx` not taken: the constant's name is not `Nat.succ`. -/
theorem name_ne {fe : EnvV} {hs : List (BitVec 32)} {rN : BitVec 64} {cn : Nat} (hrN : rN.toNat = cn)
    (hwk5 : (hs.getD 5 0).toNat = fe.wk.get .natSuccName)
    (hne : (BitVec.setWidth 32 rN == hs.getD 5 0#32) = false) : wkIs fe cn .natSuccName = false := by
  cases hw : wkIs fe cn .natSuccName with
  | false => rfl
  | true =>
    exfalso
    have hc := wkIs_iff.mp hw
    have e : BitVec.setWidth 32 rN = hs.getD 5 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have h5 : (hs.getD 5 0#32).toNat = fe.wk.get .natSuccName := hwk5
      rw [BitVec.toNat_setWidth, h5, ← hc, hrN]
      have := (hs.getD 5 0#32).isLt
      rw [h5, ← hc] at this
      exact Nat.mod_eq_of_lt this
    rw [e] at hne
    exact absurd hne (by simp)

/-- The name compare taken: the constant's name is `Nat.succ`. -/
theorem name_eq {fe : EnvV} {hs : List (BitVec 32)} {rN : BitVec 64} {cn : Nat} (hrN : rN.toNat = cn)
    (hrN32 : cn < 2 ^ 32) (hwk5 : (hs.getD 5 0).toNat = fe.wk.get .natSuccName)
    (heq : BitVec.setWidth 32 rN = hs.getD 5 0#32) : wkIs fe cn .natSuccName = true := by
  apply wkIs_iff.mpr
  have h5 : (hs.getD 5 0#32).toNat = fe.wk.get .natSuccName := hwk5
  rw [← h5, ← heq, BitVec.toNat_setWidth, hrN]
  exact (Nat.mod_eq_of_lt hrN32).symm

/-- `cmpl <slot>(%r14), %eax` taken: the handle is the slot's. -/
theorem eq_of_sw32 {r : BitVec 64} {w : Nat} {c : BitVec 32} (hr : r.toNat = w) (hw : w < 2 ^ 32)
    (h : BitVec.setWidth 32 r = c) : w = c.toNat := by
  rw [← h, BitVec.toNat_setWidth, hr]; exact (Nat.mod_eq_of_lt hw).symm

/-- `cmpl <slot>(%r14), %eax` not taken: the handle is not the slot's. -/
theorem ne_of_sw32 {r : BitVec 64} {w : Nat} {c : BitVec 32} (hr : r.toNat = w) (hw : w < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == c) = false) : w ≠ c.toNat := by
  intro he
  have e : BitVec.setWidth 32 r = c := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hw, he]
  rw [e] at h; exact absurd h (by simp)

/-- `rsp` after the three pops and `ret`, from the cut's `rsp`. -/
theorem rsp_ret {a b : BitVec 64} (h : a = b - 24#64) : a + 32#64 = b + 8#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The saved words' cells, from the cut's `rsp`. -/
theorem off24_16 (a : BitVec 64) : a + 24#64 - 16#64 = a + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem off24_8 (a : BitVec 64) : a + 24#64 - 8#64 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The entry's `rsp` from the cut's. -/
theorem t_rsp {a b : BitVec 64} (h : a = b - 24#64) : b = a + 24#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end ConLecheX86.Prove.F7.ReduceNat
