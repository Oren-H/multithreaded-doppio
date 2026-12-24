import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.NestN.PosCode
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.RoomRegain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA FlA shCtors ShapeHdr AbsA)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)

variable [XHost]

/-! ## `ib_block_nest_ctx` -/

section Own

variable (T : TierI)

/-! ## `ib_check_positivity` -/

/-- The ghost of `ib_check_positivity(rdi X, rsi p)`: the check mode, the SHAPE (chunks, block, address, the
block), its CS array's address, the NCTX and the `(ctx, holes)` it stands for. -/
structure PsA where
  mode : ConLeche.CheckMode
  R : RO
  b : Blk
  pa : BitVec 64
  p : BlockShape
  C : BitVec 64
  X : BitVec 64
  ctx : NestCtx
  holes : List Handle

/-- Its registers: `rdi = X`, `rsi = pa`; the SHAPE in the chunks with `SH_CTORS = C` and `SH_NC` the number of
the block's constructors; the handles live (the constructors', the sort, the level parameters). -/
def PsA.regs (σ : RState) (x : PsA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.X ∧ t.regs.rsi.toBitVec = x.pa ∧
    (∃ hdr, InRO x.R x.pa hdr ∧ ShapeHdr x.R x.b x.p hdr ∧ shCtors hdr = x.C ∧
      (hi32 hdr 0).toNat = x.p.memberCtors.flatten.length) ∧
    ShapeLive σ.store x.p ∧ CtorsLive σ.store x.ctx x.p.memberCtors.flatten ∧ LiveL σ.store x.ctx.sort ∧
    (∀ n ∈ x.ctx.lps, LiveNm σ.store n) ∧
    (∀ d ∈ x.ctx.params, LiveE σ.store d) ∧
    ConLecheX86.Prove.F11.Replace.FvMapOK σ.store (.holeImg x.ctx [] 0) ∧
    ∀ h ∈ x.holes, (σ.store.decodeE h).isSome

/-- The answer: `eax` = 1 iff every field kind of every output is flat (`nestKindsFlat (nestOutKinds outs)`). -/
def flatCode (outs : List (List (List NestFieldKind × Handle))) : Nat :=
  if nestKindsFlat (nestOutKinds outs) then 1 else 0

end Own

end ConLecheX86.Prove.F11.NestN.Nctx
