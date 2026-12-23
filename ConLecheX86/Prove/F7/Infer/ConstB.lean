import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F5c.ConstAtC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.ConstB

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

section Find

variable (W : KView) [XHost]

/-- What `env_find` answers for the name `nm` in the image `e`. -/
def CbAns (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some c => CRecAt e c s.regs.rax.toBitVec s.regs.rdx.toBitVec

omit [XHost] in
theorem cb_sub8 (r : BitVec 64) (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

end Find

/-! ## Store facts of a const node -/

theorem cb_eq_of {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q :=
  SepProp.ext (funext fun h => propext ⟨h1 h, h2 h⟩)

/-! ## u32 loads -/

theorem cb_sw_low (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]
  omega

theorem cb_sw_hi (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fld]
  omega

/-! ## The model's clause -/

/-! ## The arm -/

section Arm

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Arm

end ConLecheX86.Prove.F7.Infer.Body.ConstB
