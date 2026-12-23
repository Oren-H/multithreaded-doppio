import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.NestState.RoomOut
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestState.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (KeyRO KChain NctxFix NsCells NsAcc nsOut GrpRO)

variable [XHost]

/-! ## `ib_key_in`: a leaf, no stack -/

/-! ## The closed test -/

/-- **The model's closed test** of a key's parameters (`nestWalkStack` :984-986, `nestContKey` :1145-1147,
`nestContNew` :1129-1131: the same text): every element's `fvarB` is at most `hi`, in order, the first failure
stops. -/
def closedM (T : TierI) (hi : Nat) (ds : List Handle) : RM Bool :=
  @List.allM RM _ Handle (fun x => do
    let b ← @fvarB RState T.I coreWalkFuel x
    pure (decide (b ≤ hi))) ds

/-- `nestWalkStack` is the closed test, then `[]` or `prog`. -/
theorem nestWalkStack_eq (T : TierI) (ctx : NestCtx) (prog : List NestHole) (ds : List Handle) :
    @nestWalkStack RState T.I ctx prog ds =
      (do let c ← closedM T (ctx.hiAt 0) ds; if c then pure [] else pure prog) := rfl

/-! ## `ib_nest_ds_closed` -/

def dsClosedC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.DCArgs) :=
  ibC T ConLecheX86.Prove.F11.NestSt.dsClosedSig (fun x _ => closedM T (x.ctx.hiAt 0) x.k.ds)

/-- **`ib_nest_ds_closed` keeping the env image**: `dsClosedC` whose
post also gives `x'.env = a.x.env`, the form the nest cycle's callers (`ib_nest_cont_key`) need under `ibKWC`. -/
def dsClosedKC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.DCArgs) :=
  ibEC T ConLecheX86.Prove.F11.NestSt.dsClosedSig (fun x _ => closedM T (x.ctx.hiAt 0) x.k.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_walk_stack` -/

def walkStackC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.WSArgs) :=
  ibC T ConLecheX86.Prove.F11.NestSt.walkStackSig (fun x _ => @nestWalkStack RState T.I x.ctx x.prog x.k.ds)

def walkStackKC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.WSArgs) :=
  ibEC T ConLecheX86.Prove.F11.NestSt.walkStackSig (fun x _ => @nestWalkStack RState T.I x.ctx x.prog x.k.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_accept_group` -/

/-- The room's base is above 0: a pushed KEY cell is at the room's top, and `KChain`'s cons
asks a cell's address to differ from 0; `IbRoomOK` gives only `rb ≤ top ≤ rl`. -/
def acceptC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.AGArgs) :=
  ibWC T ConLecheX86.Prove.F11.NestSt.acceptSig (fun x => NsCells x.C x.ns)
    (fun x _ => pure { x.ns with keys := nestAcceptGroup x.k.lvls x.k.ds x.grp x.ns.keys })
    (fun a => 0 < a.rb.toNat)

def acceptKC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.AGArgs) :=
  ibKWC T ConLecheX86.Prove.F11.NestSt.acceptSig (fun x => NsCells x.C x.ns)
    (fun x _ => pure { x.ns with keys := nestAcceptGroup x.k.lvls x.k.ds x.grp x.ns.keys })
    (fun a => 0 < a.rb.toNat)

/-! ## `ib_nest_tbl` -/

def tblC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.TbArgs) :=
  ibC T ConLecheX86.Prove.F11.NestSt.tblSig (fun _ _ => pure ())

def tblKC (T : TierI) : Contract (IArgs T ConLecheX86.Prove.F11.NestSt.TbArgs) :=
  ibEC T ConLecheX86.Prove.F11.NestSt.tblSig (fun _ _ => pure ()) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.NestSt
