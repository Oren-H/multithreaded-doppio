import ConLecheX86.Prove.F11.Drv.Shape
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech

namespace ConLecheX86.Prove.F11.Drv.MemberFlagsCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Model ConLecheX86.Model.Ind

/-- The model's answer when the text returns: the members' flags pass, at every state, which is left unchanged. -/
def MFOK (p : BlockShape) (isRec : Bool) (fl : List ConLeche.IndFlags) : Prop :=
  ∀ {σ : Type} [IndCtx σ] (s0 : σ), (membersFlagsCheck p isRec 0 p.members fl).run s0 = .ok ((), s0)

/-- The ghost values of a call: the read-only chunks, the block, the SHAPE's address and words, the flags, `isRec`. -/
structure MFArgs where
  R : RO
  p : BlockShape
  a : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  cw : List (BitVec 64)
  fl : List ConLeche.IndFlags
  isRec : Bool

variable [XHost]

/-- **The contract of `ib_member_flags_check`** (a leaf: no stack, nothing written). -/
def mfC : Contract MFArgs where
  pre x _ := ROCells x.R
  args x t := t.regs.rdi.toBitVec = x.a ∧ (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = x.isRec.toNat ∧
    ShapeIn x.R x.a x.p x.hdr x.mw x.cw ∧ x.p.flags = some x.fl
  post x _ _ := ROCells x.R
  res x _ _ := MFOK x.p x.isRec x.fl
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x _ := ROAcc x.R

end ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
