import ConLecheX86.Prove.F11.Drv.MemberFlagsSpec
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.BlockFlagsSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
open_if_ns ConLecheX86.Prove.F11.Drv.BlockFlagsCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.BlockFlagsCheck

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

/-- The ghost values of a call. -/
structure BFArgs (σ : Type) [IndCtx σ] where
  /-- the model state (its store is `st`) -/
  s : σ
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  /-- the environment's image and view (the overlay as the caller has it: the pass's `env1`) -/
  e : EnvImg
  fe : EnvV
  /-- the stack area's lowest byte and the limit word -/
  lo : BitVec 64
  lim : BitVec 64
  /-- the result sort's level -/
  l : ConLeche.Level
  R : RO
  p : BlockShape
  a : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  cw : List (BitVec 64)
  isRec : Bool
  rd : BitVec 64
  Ms : List TargetMajor

variable {σ : Type} [IndCtx σ]

/-- The memory of a call: the store's and the environment's cells, the limit word, the read-only records, the
stack area from `lo` up to `rsp` (contents any). -/
def Cells (x : BFArgs σ) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ROCells x.R ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The static facts of a call (no register). -/
def Stat (x : BFArgs σ) : Prop :=
  IndCtx.store x.s = x.st ∧ StoreImgOK2 x.st x.img ∧ EnvRep x.st x.fe x.img x.e ∧
    ShapeIn x.R x.a x.p x.hdr x.mw x.cw ∧ ConLecheX86.Prove.F11.Drv.BlockFlagsCheck.RdMsIn x.R x.rd x.Ms ∧
    (∀ M ∈ x.Ms, ∃ v, x.st.node? M.ind = some (.n v)) ∧ x.st.decodeL x.p.resSort = some x.l ∧
    x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

/-- **The contract of `ib_block_flags_check`** (System V, reservation 0: its frame and its callees' are in the
stack area of `pre`; `lo + 96 ≤ rsp` covers its 48-byte frame, the return cell and `lvl_zeroness`'s first frame;
`lvl_zeroness` guards the rest against the limit word). -/
def bfC : Contract (BFArgs σ) where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = x.a ∧
    (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = x.isRec.toNat ∧ t.regs.rdx.toBitVec = x.rd ∧ Stat x ∧
    x.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ _ := (blockFlagsCheck x.p x.isRec x.Ms x.fe).run x.s = .ok ((), x.s)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 56#64) 8 ∧ ROAcc x.R ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
