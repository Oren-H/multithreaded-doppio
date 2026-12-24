import ConLecheX86.Prove.F7.IotaRecA2Model
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.Env.FactsBits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec.Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! ## Q1a. The arithmetic of the scan -/

/-- The byte offset of a `4(%r)` read, normalised. -/
theorem ix_hi {base ea : BitVec 64} {o : Nat} (h : ea.toNat = base.toNat + 8 * o)
    (hc : ea.toNat + 4 < 2 ^ 64) : (ea + 4#64 - base).toNat = 8 * o + 4 :=
  ConLecheX86.Prove.Env.FactsOk.idx_add_sub (c := 4) h hc

/-- The cut's pointer in `toNat` form (what every side goal of the two reads needs). -/
theorem rsi_toNat {base r : BitVec 64} {o : Nat} (h : r = base + BitVec.ofNat 64 (8 * o))
    (hnw : base.toNat + 8 * o < 2 ^ 64) : r.toNat = base.toNat + 8 * o := by
  rw [h, BitVec.toNat_add, BitVec.toNat_ofNat]; have := base.isLt; lia

/-! ## Q1b. The value the two reads leave, folded into `fld` -/

/-- `movl 4(%rsi), %eax` of word `o`: the high half, in `fld` form. (`FactsOk.hi32_at` verbatim.) -/
theorem hi32_read (ws : List (BitVec 64)) (o : Nat) {nn : Nat} (hn : nn = 8 * o + 4) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat =
      fld (ws.getD o 0) 32 32 :=
  ConLecheX86.Prove.Env.FactsOk.hi32_at ws hn

/-! ## Q1c. The fire offset: the test on it, the address it scales to, the low half it indexes -/

/-- `testl %eax, %eax` TAKEN (the 32-bit value is zero), as a fact about the register's 64-bit word. -/
theorem w64_toNat_of_zero {X : BitVec 32} (h : X = 0#32) : (BitVec.setWidth 64 X).toNat = 0 := by
  rw [h]; rfl

/-- `testl %eax, %eax` NOT TAKEN, as a fact about the register's 64-bit word. -/
theorem w64_toNat_ne_zero {X : BitVec 32} (h : (X == 0#32) = false) :
    (BitVec.setWidth 64 X).toNat ≠ 0 := by
  rw [beq_eq_false_iff_ne, ne_eq] at h
  intro h0
  refine h (BitVec.eq_of_toNat_eq ?_)
  have hlt : X.toNat < 2 ^ 64 := Nat.lt_trans X.isLt (by decide)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] at h0
  exact h0

/-- `leaq (%rcx,%rax,8), %rcx`: the scaled index as a byte offset. -/
theorem scale8 {FV : BitVec 64} {f : Nat} (h : FV.toNat = f) : FV * 8#64 = BitVec.ofNat 64 (8 * f) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (8#64).toNat = 8 := rfl
  rw [BitVec.toNat_mul, h8, h, BitVec.toNat_ofNat, Nat.mul_comm]

/-- The byte offset of a `(%rbase,%ridx,8)` read, normalised. -/
theorem ix_scaled {base FV : BitVec 64} {p : Nat} (h : FV.toNat = p)
    (hc : base.toNat + 8 * p < 2 ^ 64) : (base + FV * 8#64 - base).toNat = 8 * p := by
  rw [scale8 h]
  have e : base + BitVec.ofNat 64 (8 * p) - base = BitVec.ofNat 64 (8 * p) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-- The low half of word `o`, read as a 4-byte load at byte `8 o`. -/
theorem lo32_read (ws : List (BitVec 64)) (o : Nat) {nn : Nat} (hn : nn = 8 * o) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat =
      fld (ws.getD o 0) 0 32 := by
  have h1 : nn / 8 = o := by lia
  have h2 : 8 * (nn % 8) = 0 := by lia
  rw [h1, h2, ConLecheX86.Prove.Env.FactsOk.lo32_64]
  change fld (ws.getD o 0#64 >>> 0) 0 32 = fld (ws.getD o 0#64) 0 32
  simp

/-! ## Q1d. The stepping itself, on the real `InMem` -/

/-! ## Q2. Carving `IotaRec.Buf` out of the top of the free stack area, and giving it back -/

section Buf
variable [XHost]

end Buf

/-! ## Q3. The `spine_fill` call: the memory entailment and the argument order -/

section Call
variable [XHost] (W : KView)

end Call

/-! ## Q4. The give-up exit of `rmCX` -/

section GiveUp
variable [XHost]

end GiveUp

end ConLecheX86.Prove.F7.IotaRec.Aux
