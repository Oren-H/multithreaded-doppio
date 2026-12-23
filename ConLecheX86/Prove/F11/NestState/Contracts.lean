import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.NestState.RoomOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestSt

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (KeyRO KChain NctxFix NsCells NsAcc nsOut GrpRO)

variable [XHost]

/-! ## `ib_key_in`: a leaf, no stack -/

/-- The ghosts of a call of `ib_key_in`: the chain's head and keys, the probe KEY's address and key. -/
structure KIArgs where
  c : BitVec 64
  ks : List NestKey
  K : BitVec 64
  k : NestKey

/-- **`ib_key_in(rdi c, rsi K)`**: `eax` (and `rax`) = 1 iff some cell of the chain from `c` holds a KEY equal
to `k` (M4b's derived `BEq` on `NestKey`: `List.contains`), else 0. Reads only; the chain and the KEY are lent
read-only and handed back. No stack beyond the return cell; no end other than the return. -/
def keyInC : Contract KIArgs where
  pre x _ := KChain x.c x.ks ∗ KeyRO x.K x.k
  args x t := t.regs.rdi.toBitVec = x.c ∧ t.regs.rsi.toBitVec = x.K
  post x _ _ := KChain x.c x.ks ∗ KeyRO x.K x.k
  res x _ s := s.regs.rax.toBitVec = (if x.ks.contains x.k then 1#64 else 0#64)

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

/-- A 0/1 answer in `rax` (`movl $1, %eax` / `xorl %eax, %eax`). -/
def resB01 (v : Bool) (_ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = if v then 1#64 else 0#64

/-! ## `ib_nest_ds_closed` -/

/-- The arguments of `ib_nest_ds_closed`: the NCTX (its fixed words: `NC_K`, `NC_NP` give `hiAt 0`) and the KEY
whose parameters are tested. -/
structure DCArgs where
  C : BitVec 64
  ctx : NestCtx
  holes : List Handle
  K : BitVec 64
  k : NestKey

/-- `rdi` = the NCTX, `rsi` = the KEY; every parameter a live expression node (`ib_fvar_range` asks it). -/
def DCArgs.regs (σ : RState) (x : DCArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec = x.K ∧ ∀ h ∈ x.k.ds, LiveE σ.store h

/-- The records `ib_nest_ds_closed` reads, read-only, handed back. -/
def DCArgs.cells (x : DCArgs) : SepProp := NctxFix x.C x.ctx x.holes ∗ KeyRO x.K x.k

/-- **`ib_nest_ds_closed(rdi C, rsi K)`** in the F11 form: the model's closed test at `hiAt 0` on the KEY's
parameters (`closedM`, at `T.I`), `rax` 1/0; the store unchanged (`ib_fvar_range` reads); the room given back. -/
def dsClosedSig : ISig DCArgs Bool where
  regs := DCArgs.regs
  res := resB01
  xcells := DCArgs.cells

def dsClosedC (T : TierI) : Contract (IArgs T DCArgs) :=
  ibC T dsClosedSig (fun x _ => closedM T (x.ctx.hiAt 0) x.k.ds)

/-- **`ib_nest_ds_closed` keeping the env image**: `dsClosedC` whose
post also gives `x'.env = a.x.env`, the form the nest cycle's callers (`ib_nest_cont_key`) need under `ibKWC`. -/
def dsClosedKC (T : TierI) : Contract (IArgs T DCArgs) :=
  ibEC T dsClosedSig (fun x _ => closedM T (x.ctx.hiAt 0) x.k.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_walk_stack` -/

/-- The arguments of `ib_nest_walk_stack`: the NCTX, the PROG segment `P` standing for `prog`, the KEY. -/
structure WSArgs where
  C : BitVec 64
  ctx : NestCtx
  holes : List Handle
  P : BitVec 64
  prog : List NestHole
  K : BitVec 64
  k : NestKey

/-- `rdi` = the NCTX, `rsi` = the PROG, `rdx` = the KEY; every parameter a live expression node. -/
def WSArgs.regs (σ : RState) (x : WSArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec = x.P ∧ t.regs.rdx.toBitVec = x.K ∧
    ∀ h ∈ x.k.ds, LiveE σ.store h

/-- The records `ib_nest_walk_stack` reads (the PROG is not read: it is handed back in `rax`). -/
def WSArgs.cells (x : WSArgs) : SepProp := NctxFix x.C x.ctx x.holes ∗ KeyRO x.K x.k

/-- **`ib_nest_walk_stack(rdi C, rsi P, rdx K)`**: M4b's `nestWalkStack ctx prog k.ds` at `T.I`; `rax` is the
NCTX's empty PROG `C + 80` (`NC_PROG0`, word 10 = 0 in `NctxFix`) when the answer is `[]` by the closed test, else
`P` (the answer is `prog`). -/
def walkStackSig : ISig WSArgs (List NestHole) where
  regs := WSArgs.regs
  res := fun _ _ _ => True
  xcells := WSArgs.cells
  out := fun x v s rt rt' => ⌜(v = [] ∧ s.regs.rax.toBitVec = x.C + 80#64) ∨
      (v = x.prog ∧ s.regs.rax.toBitVec = x.P)⌝ ∗ memRegion rt (rt'.toNat - rt.toNat)

def walkStackC (T : TierI) : Contract (IArgs T WSArgs) :=
  ibC T walkStackSig (fun x _ => @nestWalkStack RState T.I x.ctx x.prog x.k.ds)

def walkStackKC (T : TierI) : Contract (IArgs T WSArgs) :=
  ibEC T walkStackSig (fun x _ => @nestWalkStack RState T.I x.ctx x.prog x.k.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_accept_group` -/

/-- The arguments of `ib_nest_accept_group`: the NCTX `C` and its state `ns`, the KEY `K` (its `us = k.lvls` and
`ds = k.ds`; its name is not used), the GRP `G`. -/
structure AGArgs where
  C : BitVec 64
  ns : NestState
  K : BitVec 64
  k : NestKey
  G : BitVec 64
  grp : List (Handle × Handle)

def AGArgs.regs (_ : RState) (x : AGArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec = x.K ∧ t.regs.rdx.toBitVec = x.G ∧
    8 * (x.grp.length + 1) ≤ 2 ^ 64

/-- The records `ib_nest_accept_group` reads, read-only, handed back. -/
def AGArgs.cells (x : AGArgs) : SepProp := KeyRO x.K x.k ∗ GrpRO x.G x.grp

def acceptSig : ISig AGArgs NestState where
  regs := AGArgs.regs
  res := fun _ _ _ => True
  xcells := AGArgs.cells
  xacc := fun x => NsAcc x.C
  out := fun x v _ rt rt' => ConLecheX86.Prove.F11.Nest.nsOutR x.C v rt rt'

/-- The room's base is above 0: a pushed KEY cell is at the room's top, and `KChain`'s cons
asks a cell's address to differ from 0; `IbRoomOK` gives only `rb ≤ top ≤ rl`. -/
def acceptC (T : TierI) : Contract (IArgs T AGArgs) :=
  ibWC T acceptSig (fun x => NsCells x.C x.ns)
    (fun x _ => pure { x.ns with keys := nestAcceptGroup x.k.lvls x.k.ds x.grp x.ns.keys })
    (fun a => 0 < a.rb.toNat)

def acceptKC (T : TierI) : Contract (IArgs T AGArgs) :=
  ibKWC T acceptSig (fun x => NsCells x.C x.ns)
    (fun x _ => pure { x.ns with keys := nestAcceptGroup x.k.lvls x.k.ds x.grp x.ns.keys })
    (fun a => 0 < a.rb.toNat)

/-! ## `ib_nest_tbl` -/

/-- The arguments of `ib_nest_tbl`: the NCTX and its state. -/
structure TbArgs where
  C : BitVec 64
  ns : NestState

def TbArgs.regs (_ : RState) (x : TbArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.C ∧ x.ns.ctorNfs.size < 2 ^ 61

def tblSig : ISig TbArgs Unit where
  regs := TbArgs.regs
  res := fun _ _ _ => True
  xcells := fun x => NsCells x.C x.ns
  xacc := fun x => NsAcc x.C
  out := fun x _ s rt rt' => ∃∗ as : List (BitVec 64),
    ⌜as.length = x.ns.ctorNfs.size ∧ s.regs.rax.toBitVec = rt ∧
      s.regs.rdx.toBitVec = BitVec.ofNat 64 x.ns.ctorNfs.size ∧ rt'.toNat = rt.toNat + 8 * as.length⌝ ∗
    (rt ↦₆₄* as) ∗ nfsCellsRO as x.ns.ctorNfs.toList

def tblC (T : TierI) : Contract (IArgs T TbArgs) :=
  ibC T tblSig (fun _ _ => pure ())

def tblKC (T : TierI) : Contract (IArgs T TbArgs) :=
  ibEC T tblSig (fun _ _ => pure ()) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.Prove.F11.NestSt
