-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.Prove.F11.NestN.PosCode
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA FlA ShapeHdr AbsA)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)

variable [XHost]

/-! ## `ib_block_nest_ctx` -/

/-- The ghost of `ib_block_nest_ctx(rdi p)`: the SHAPE's chunks, the block's LPS lists, the SHAPE's address, the
block. -/
structure NcA where
  R : RO
  b : Blk
  pa : BitVec 64
  p : BlockShape

section Own

variable (T : TierI)

def ctxSig (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : ISig NcA (NestCtx × List Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.pa ∧ ShapeIn x.R x.b x.pa x.p ∧ FA x.R x.pa x.p ∧ ShapeLive σ.store x.p ∧
    x.p.nP + x.p.memberNames.length < 2 ^ 32
  res v σ' _ := (∀ h ∈ v.2, LiveE σ'.store h) ∧ (∀ f ∈ v.1.params, LiveE σ'.store f) ∧ LiveLs σ'.store v.1.lvls ∧
    v.1.nP + v.1.names.length < 2 ^ 32
  xcells x := ROCells x.R
  xacc x := ROAcc x.R
  out _ v s rt rt' :=
    ⌜rt.toNat ≤ s.regs.rax.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat + 128 ≤ rt'.toNat ∧
      NsAcc s.regs.rax.toBitVec ∧ WrOK (s.regs.rax.toBitVec + 120#64) 8⌝ ∗
    NctxFix s.regs.rax.toBitVec v.1 v.2 ∗ NsCells s.regs.rax.toBitVec ({} : NestState) ∗
    ((s.regs.rax.toBitVec + 120#64) ↦₆₄ 0#64) ∗
    RoomBytes rt (s.regs.rax.toBitVec.toNat - rt.toNat) ∗
    RoomBytes (s.regs.rax.toBitVec + 128#64) (rt'.toNat - (s.regs.rax.toBitVec.toNat + 128))
  need := 48 + nd

/-- **The contract of `ib_block_nest_ctx`** (`nd` the largest need of its callees; its own frame 40 bytes and the
return cell of a call 8): M4b's `blockNestCtx p` at `T.I`. -/
def ctxC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T NcA) :=
  ibC T (ctxSig FA nd) (fun x _ => @blockNestCtxMkF2 RState T.I x.p)

/-! ## `ib_check_positivity` -/

/-- **The model of `ib_check_positivity`**: `checkBlockPositivity mode fe p` past its
`blockNestCtx p`, at the caller's `(ctx, holes)`. -/
noncomputable def posTail {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
    (p : BlockShape) : AM σ (List (List (List NestFieldKind × Handle)) × NestState) := do
  nestUniformF2 ctx p.memberCtors
  let (outs, ns) ← nestRootF2 mode fe ctx holes p.memberCtors {} []
  let z ← zeroLevelF2
  let isProp := (← lvlEq? ctx.sort z) == some true
  checkAbsCtorSortsAllF2 mode fe ctx isProp p.memberCtors outs
  pure (outs, ns)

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
    (∃ hdr, InRO x.R x.pa hdr ∧ ShapeHdr x.R x.b x.p hdr ∧ ConLecheX86.Prove.F11.G2.shCtors hdr = x.C ∧
      (hi32 hdr 0).toNat = x.p.memberCtors.flatten.length) ∧
    ShapeLive σ.store x.p ∧ CtorsLive σ.store x.ctx x.p.memberCtors.flatten ∧ LiveL σ.store x.ctx.sort ∧
    (∀ n ∈ x.ctx.lps, LiveNm σ.store n) ∧
    (∀ d ∈ x.ctx.params, LiveE σ.store d) ∧
    ConLecheX86.Prove.F11.Replace.FvMapOK σ.store (.holeImg x.ctx [] 0) ∧
    ∀ h ∈ x.holes, (σ.store.decodeE h).isSome

/-- The answer: `eax` = 1 iff every field kind of every output is flat (`nestKindsFlat (nestOutKinds outs)`). -/
def flatCode (outs : List (List (List NestFieldKind × Handle))) : Nat :=
  if nestKindsFlat (nestOutKinds outs) then 1 else 0

def posSig (nd : Nat) : ISig PsA (List (List (List NestFieldKind × Handle)) × NestState) where
  regs := PsA.regs
  res v _ s := s.regs.rax.toBitVec.toNat = flatCode v.1
  xcells x := NctxFix x.X x.ctx x.holes ∗ ROCells x.R ∗ CsRO x.C x.p.memberCtors.flatten x.b.LpsL ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc ∧ x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64 ∧
    NsAcc x.X ∧ WrOK (x.X + 120#64) 8
  out x v _ rt rt' :=
    ⌜Nest.NsRoomOK v.2 rt'⌝ ∗
    NsCells x.X v.2 ∗ ((x.X + 120#64) ↦₆₄ BitVec.ofNat 64 (flatCode v.1)) ∗ RoomBytes rt (rt'.toNat - rt.toNat)
  need := 48 + nd

/-- **The contract of `ib_check_positivity`**: `posTail mode fe ctx holes p` at `T.I`; the state words (empty on
entry) and `NC_KFLAT` written, the env image kept (`ibKWC`: nothing it calls pushes to the env). -/
noncomputable def posC (nd : Nat) : Contract (IArgs T PsA) :=
  ibKWC T (posSig nd)
    (fun x => NsCells x.X ({} : NestState) ∗ (∃∗ w : BitVec 64, ((x.X + 120#64) ↦₆₄ w)))
    (fun x fe => @posTail RState T.I x.mode fe x.ctx x.holes x.p)
    (ConLecheX86.F2.Prove.F11.Nest.nestW T (fun _ : PsA => ({} : NestState)))

end Own

end ConLecheX86.F2.Prove.F11.NestN.Nctx
