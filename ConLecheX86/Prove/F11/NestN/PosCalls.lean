import ConLecheX86.Prove.F11.NestN.Pos
import ConLecheX86.Prove.F11.NestN.PosWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (AbsA absC)

/-! ## 1. The OUTS array around `ib_abs_ctor_sorts` -/

section Outs
variable [XHost]

variable (T : TierI)

end Outs

/-! ## 2. The `isProp` bit -/

section IsProp

/-- **`lvl_equiv`'s answer turned into the model's bit.** `h` is the callee's result fact (`eax` carries
`ob3K v`); `hr` is what `xorl %r13d, %r13d; cmpl $1, %eax; sete %r13b` leaves in `r13`. The conclusion is
what `AbsA.regs` asks of `rsi` at the `ib_abs_ctor_sorts` call. -/
theorem isProp_of_resOB3K {v : Option Bool} {σ : RState} {s : MachineData} (h : resOB3K v σ s)
    {r : BitVec 64} (hr : r.toNat = if (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = 1 then 1 else 0) :
    (BitVec.setWidth 32 r).toNat = (v == some true).toNat := by
  have hrv : r.toNat = (v == some true).toNat := by
    rw [hr]
    unfold resOB3K at h
    cases v with
    | none => rw [h]; first | rfl | decide | simp [ob3K]
    | some b => cases b <;> rw [h] <;> first | rfl | decide | simp [ob3K]
  rw [BitVec.toNat_setWidth, hrv]
  have : (v == some true).toNat < 2 ^ 32 := by cases (v == some true) <;> decide
  omega

end IsProp

/-! ## 3. The room across the last three calls -/

section Room
variable [XHost] (T : TierI)

end Room

end ConLecheX86.Prove.F11.NestN.Nctx
