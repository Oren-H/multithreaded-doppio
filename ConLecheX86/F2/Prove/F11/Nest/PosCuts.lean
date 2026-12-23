import ConLecheX86.F2.Prove.F11.Nest.PosStated
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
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
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.PosCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos

open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The ghost values a cut carries -/

/-- **What the `whnf` call of `ib_nest_pos` left** (the text's `callq whnf`, the model's :1209): the reduct `w`
(in `r13` from there to the return), the model state, the knot image, the fuel word and the room's top after
it. -/
structure WAt (T : TierI) where
  /-- the reduct `w` -/
  w : Handle
  σ : RState
  x : ConLecheX86.F2.Prove.F7.KImg T.V
  φ : Nat
  rt : BitVec 64

variable (T : TierI) [XHost]

/-- **The cuts of `ib_nest_pos`.** `u` is the `whnf` step's answer, `q` the spine step's, `i` the index of the
head's free variable in the hole arm, `nIdx` the index count of the hole it names, `fw` the nine slot words of
the frame as they stand at the cut. -/
inductive Cut where
  /-- `ib_nest_pos`: the entry, before the guard and the fuel test. -/
  | entry
  /-- `ib_nest_pos__occ`: a member or a hole occurs in the reduct; the `Π` test is next. -/
  | occ (u : WAt T) (fw : List (BitVec 64))
  /-- `ib_nest_pos__app`: the reduct is no `Π` (b2's tag test), at the frame base, BEFORE the spine step (which
  is this cut's region: `spine_len`, the buffer, `spine_fill`). `q` is not read by the cut. -/
  | app (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (fw : List (BitVec 64))
  /-- `ib_nest_pos__mem`: the member scan over `ctx.names`, `i` names tested. -/
  | mem (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (n us : Handle) (i : Nat) (np : BitVec 64) (fw : List (BitVec 64))
  /-- `ib_nest_pos__cont`: the head is a stored constant that is no member; `ib_nest_cont` is next. -/
  | cont (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (n us : Handle) (fw : List (BitVec 64))
  /-- `ib_nest_pos__hole`: the head is the free variable `i`. -/
  | hole (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i : Nat) (fw : List (BitVec 64))
  /-- `ib_nest_pos__phole`: `i` is past the root frame's holes; a PROG hole is looked up. -/
  | phole (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i : Nat) (fw : List (BitVec 64))
  /-- `ib_nest_pos__hargs`: the hole's index count is known. -/
  | hargs (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx : Nat) (fw : List (BitVec 64))
  /-- `ib_nest_pos__hocc`: the occurrence scan over the arguments, `j` tested. -/
  | hocc (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx j : Nat) (fw : List (BitVec 64))
  /-- `ib_nest_pos__hlen`: no argument mentions a member or a hole; the count test is next. -/
  | hlen (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx : Nat) (fw : List (BitVec 64))
  /-- `ib_nest_pos__ret`: the answer is in `rax`/`rdx`; the epilogue is next. -/
  | ret (v : NestFieldKind × Handle × NestState) (σ' : RState) (x' : ConLecheX86.F2.Prove.F7.KImg T.V) (φ' : Nat) (rt' : BitVec 64)

/-! ## The register invariants -/

/-- **The registers at a cut past the prologue** (`t` the entry's state): the stack pointer `sp` (the frame base
before `ib_nest_pos__app`, the buffer's address after it), `rbx` the NCTX, `rbp` the frame base, `r12` the
counter the cut names, `r13` the reduct, the two globals and the flags. -/
structure PosRegs (x : IArgs T NPA) (t s : MachineData) (sp r12 : BitVec 64) (w : Handle) : Prop where
  rsp : s.regs.rsp.toBitVec = sp
  rbx : s.regs.rbx.toBitVec = x.a.C
  rbp : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64
  r12 : s.regs.r12.toBitVec = r12
  r13 : s.regs.r13.toBitVec.toNat = w
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-- **The registers at `ib_nest_pos__ret`**: the answer, the frame base, the two globals and the flags. The
counter and the reduct are dead there. -/
structure RetRegs (x : IArgs T NPA) (t s : MachineData)
    (v : NestFieldKind × Handle × NestState) : Prop where
  rax : s.regs.rax.toBitVec.toNat = nkCode v.1
  rdx : s.regs.rdx.toBitVec.toNat = v.2.1
  rbp : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-! ## The entry's facts, kept at every cut -/

/-- **What the entry gives and every cut keeps**: the contract's own facts (`npCf T nd f`'s `args` and `acc`,
written out), the stack need and slack, and the two sizes the statement's parameters fix. `c` is the callees'
need, `nd` this function's, `f` the fuel bound of the ghost. -/
structure PosFix (c nd f : Nat) (x : IArgs T NPA) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  rep : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x.x x.σ
  live : LiveE x.σ.store x.a.e
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  ndc : 112 + c ≤ nd
  cslack : c + 128 ≤ cStackSlack
  /-- the fuel index of the family (`atFuel`'s conjunct). -/
  fuel : x.a.fuel ≤ f
  room0 : IbRoomOK x.rb x.rt x.rl
  acc : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t
  /-- `|ctx.names|` is a u32 field of the NCTX (`NctxFix`); the member scan's bound. -/
  k32 : x.a.ctx.names.length < 2 ^ 32
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  /-- the ROOM FACT OF THE STATE the contract already asks at the entry (`npC`'s `wargs`, `nestW T (·.ns)`:
  `0 < x.rb.toNat ∧ NsRoomOK x.a.ns x.rt`). Every region that reaches `ib_nest_pos__ret` owes `RetOK.nsroom`
  of the state it returns, and with `WOK.rtle` moving the top up this field is what closes it. -/
  nsroom : NsRoomOK x.a.ns x.rt
  /-- `addq $1, %r8` at the recursive call does not wrap, while the model calls `nestPos … (kb + 1)`; `r_entry` proves it from `npSig.regs`' own `kb + fuel` conjunct. -/
  kbf : x.a.kb + x.a.fuel < 2 ^ 64
  /-- `r12` holds `BitVec.ofNat 64 dep` and the callees read `rdi.toNat = dep` / `rsi.toNat = dep` back
  (`st_mk_fvar`, `abs1`), so the depth must not wrap; `r_entry` proves it from `npSig.regs`' `rcx`. -/
  dep64 : x.a.dep < 2 ^ 64
  /-- the nest `wargs` of the entry (`npCf`'s `args`, i.e. `ibWC`'s `wargs`), which the recursive call asks
  again. -/
  nw : nestW T (fun y : NPA => y.ns) x
  /-- `npSig.regs`' hole bound, which `r_occ`'s recursive call asks again; `r_entry` takes it from
  `npSig.regs`. -/
  hbnd : x.a.ctx.nP + x.a.ctx.names.length + x.a.prog.length < 2 ^ 64
  /-- `npSig.regs`' hole map at the entry's store (m4), forwarded to a callee by `Replace.FvMapOK.mono`. -/
  fvm : Replace.FvMapOK x.σ.store (.holeImg x.a.ctx x.a.prog x.a.prog.length)
  /-- `npSig.regs`' sort fact at the entry's store (m4), forwarded by `Leaf.LiveL.ext`. -/
  srt : Leaf.LiveL x.σ.store x.a.ctx.sort

/-! ## The model's facts at a cut -/

/-- **The `whnf` step ran** (:1209) and a member or a hole occurs in its reduct (:1210, the branch to
`ib_nest_pos__occ`): the model's state, the image it stands for, what the call kept, and the reduct's
liveness. -/
structure WOK (x : IArgs T NPA) (u : WAt T) : Prop where
  run : @whnf RState T.I x.a.mode x.fe checkFuel x.a.dep x.a.e x.σ = .ok (u.w, u.σ)
  rep : ConLecheX86.F2.Prove.F7.KRep T.V x.fe u.x u.σ
  geo : IGeom T x.x u.x
  acc : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B u.x
  ext : x.σ.store.Ext u.σ.store
  φle : u.φ ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store u.σ.store x.x.img u.x.img
  rtle : x.rt.toNat ≤ u.rt.toNat
  room : IbRoomOK x.rb u.rt x.rl
  live : LiveE u.σ.store u.w
  w32 : u.w < 2 ^ 32
  env : u.x.env = x.x.env
  /-- the branch taken at :1210: `nestOcc` says `true` of the reduct, and leaves the state as it was
  (`nestOcc_run`). -/
  occ : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) u.w u.σ = .ok (true, u.σ)

/-- **The spine step ran** (:1227-1228) and the reduct is no `Π` (the branch to `ib_nest_pos__app`): the head
and the arguments, the buffer the text took on the stack and the room test it passed. -/
structure SpOK (x : IArgs T NPA) (t : MachineData) (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) : Prop where
  argsRun : @getAppArgs RState T.I coreWalkFuel u.w u.σ = .ok (q.args, u.σ)
  hdRun : @getAppFn RState T.I coreWalkFuel u.w u.σ = .ok (q.hd, u.σ)
  /-- the test of b2: the reduct's tag is not `forallE`. -/
  notPi : ∀ a b : Handle, u.σ.store.viewE? u.w ≠ some (.forallE a b)
  hdLive : LiveE u.σ.store q.hd
  live : ∀ a ∈ q.args, LiveE u.σ.store a
  a32 : ∀ a ∈ q.args, a < 2 ^ 32
  /-- `getAppArgs` at `coreWalkFuel` returns at most that many arguments: the bound that makes
  `4 |args| + 15` fit in 64 bits (a lemma about the model, see the notes). -/
  len : q.args.length ≤ coreWalkFuel
  bs : q.bs = ConLecheX86.Prove.F11.Nest.Pos.round16 (4 * q.args.length)
  /-- the buffer sits `bs` bytes below the frame base. -/
  sp : q.sp = t.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 q.bs
  /-- the room test of b3 passed: the buffer stays above the stack limit word. -/
  room : x.lim.toNat + q.bs ≤ (t.regs.rsp.toBitVec - 104#64).toNat

/-- **What the member scan knows of the names array**: the handles' width and that the array may be read,
both out of `HsRO np ctx.names` (`hsRO_eq`); `r_app` takes them when it names the array's address. -/
structure NamesOK (x : IArgs T NPA) (np : BitVec 64) : Prop where
  w32 : ∀ h ∈ x.a.ctx.names, h < 2 ^ 32
  rd : RdOK np (4 * x.a.ctx.names.length)

/-- **The member scan at `i` names tested** (:1243): none of them is the head's name. -/
structure MemOK (x : IArgs T NPA) (n : Handle) (i : Nat) : Prop where
  ile : i ≤ x.a.ctx.names.length
  none : n ∉ x.a.ctx.names.take i

/-- **The head is the stored constant `n.{us}`** (the model's `.const n us` arm, :1242). -/
def HdConst (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (n us : Handle) : Prop :=
  u.σ.store.viewE? q.hd = some (.const n us)

/-- **The head is the free variable `i`** (the model's `.fvar i _` arm, :1230). -/
def HdFvar (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i : Nat) : Prop :=
  ∃ ty : Handle, u.σ.store.viewE? q.hd = some (.fvar i ty)

/-- **The hole the index `i` names, with its index count** (`nestHoleAt`, :1231; the text reads `NC_NIDXS` for a
root hole and `PH_NIDX` for a frame hole). -/
def HoleAt (x : IArgs T NPA) (i nIdx : Nat) : Prop :=
  ∃ h : NestHole, nestHoleAt x.a.ctx x.a.prog i = some h ∧ h.nIdx = nIdx

/-! ## What the frame's slot words hold -/

/-- **The five slots the prologue writes** (the table in the module doc, offsets 0, 8, 16, 24, 32): the lowered
fuel, `kb`, the expression, the hole bound `hi` and the PROG's address. Every cut past the prologue carries
them. -/
structure SlotOK (x : IArgs T NPA) (fw : List (BitVec 64)) : Prop where
  len : fw.length = 9
  /-- slot 0 is `fuel - 1`, and the fuel test of b0 has passed, so the model's own fuel is one more. -/
  fuel : (fw.getD 0 0#64).toNat + 1 = x.a.fuel
  kb : (fw.getD 1 0#64).toNat = x.a.kb
  e : (fw.getD 2 0#64).toNat = x.a.e
  hi : (fw.getD 3 0#64).toNat = x.a.ctx.hiAt x.a.prog.length
  prog : fw.getD 4 0#64 = x.a.P

/-- **The occurrence scan at `j` arguments tested** (:1234): none of them mentions a member or a hole. -/
structure HoccOK (x : IArgs T NPA) (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (j : Nat) : Prop where
  jle : j ≤ q.args.length
  none : ∀ a ∈ q.args.take j,
    @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) a u.σ = .ok (false, u.σ)

/-- **The model has run to its answer** (`ib_nest_pos__ret`): the value, the state, the image, the fuel word and
the room's top, with everything the contract's post asks of them. -/
structure RetOK (x : IArgs T NPA) (v : NestFieldKind × Handle × NestState) (σ' : RState) (x' : ConLecheX86.F2.Prove.F7.KImg T.V)
    (φ' : Nat) (rt' : BitVec 64) : Prop where
  run : @nestPosF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.dep x.a.kb x.a.e x.a.ns x.σ =
    .ok (v, σ')
  rep : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x' σ'
  geo : IGeom T x.x x'
  acc : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x'
  ext : x.σ.store.Ext σ'.store
  φle : φ' ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img
  rtle : x.rt.toNat ≤ rt'.toNat
  room : IbRoomOK x.rb rt' x.rl
  live : LiveE σ'.store v.2.1
  nsroom : NsRoomOK v.2.2 rt'
  env : x'.env = x.x.env

/-! ## The memory -/

/-- **The records `ib_nest_pos` was handed and hands back unchanged**: the NCTX's fixed words with the hole
fvars, the PROG segment, and the state words with their chains. -/
def PosRecs (x : IArgs T NPA) (ns : NestState) : SepProp :=
  NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ NsCells x.a.C ns

/-- `PosRecs` with the names array apart, at the named address `np` (the member scan's cut). -/
def PosRecsN (x : IArgs T NPA) (ns : NestState) (np : BitVec 64) : SepProp :=
  HsRO np x.a.ctx.names ∗ ConLecheX86.Prove.F11.Nest.Pos.NctxRest x.a.C x.a.ctx x.a.nh np ∗ ProgRO x.a.P x.a.prog ∗ NsCells x.a.C ns

def PosMem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (u : WAt T)
    (fw : List (BitVec 64)) (bf : SepProp) (b : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B u.x ∗ KnotWords x.S x.lim u.φ false ∗ IbRoom x.S x.rb u.rt x.rl ∗
      RoomBytes x.rt (u.rt.toNat - x.rt.toNat) ∗
      PosRecs T x x.a.ns ∗ ConLecheX86.Prove.F11.Nest.Pos.SlotW t fw ∗ ConLecheX86.Prove.F11.Nest.Pos.SavedW t ∗ bf ∗
      memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- `PosMem` with the names array at the named address `np` (the member scan's cuts, `rcx = np`). -/
def PosMemN (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (u : WAt T)
    (fw : List (BitVec 64)) (bf : SepProp) (b : BitVec 64) (np : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B u.x ∗ KnotWords x.S x.lim u.φ false ∗ IbRoom x.S x.rb u.rt x.rl ∗
      RoomBytes x.rt (u.rt.toNat - x.rt.toNat) ∗
      PosRecsN T x x.a.ns np ∗ ConLecheX86.Prove.F11.Nest.Pos.SlotW t fw ∗ ConLecheX86.Prove.F11.Nest.Pos.SavedW t ∗ bf ∗
      memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- **The memory at `ib_nest_pos__ret`**: the state the model returns, with the room bytes `[x.rt, rt')` this
call took, the frame's 72 slot bytes given up, the saved words still to pop, and everything below the frame
base — the spine buffer included — as one area. -/
def RetMem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (ns' : NestState)
    (x' : ConLecheX86.F2.Prove.F7.KImg T.V) (φ' : Nat) (rt' : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ nsOutR x.a.C ns' x.rt rt' ∗
      memRegion (t.regs.rsp.toBitVec - 104#64) 72 ∗ ConLecheX86.Prove.F11.Nest.Pos.SavedW t ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

def posMeas (x : IArgs T NPA) : Cut T → Nat
  | .entry => lex ConLecheX86.Prove.F11.Nest.Pos.mW (2 ^ 64) 15
  | .occ .. => lex ConLecheX86.Prove.F11.Nest.Pos.mW (2 ^ 63) 14
  | .app .. => lex ConLecheX86.Prove.F11.Nest.Pos.mW (2 ^ 62) 13
  | .hole _ q _ _ => lex ConLecheX86.Prove.F11.Nest.Pos.mW (q.args.length + 2) 12
  | .phole _ q _ _ => lex ConLecheX86.Prove.F11.Nest.Pos.mW (q.args.length + 2) 11
  | .hargs _ q _ _ _ => lex ConLecheX86.Prove.F11.Nest.Pos.mW (q.args.length + 1) 10
  | .hocc _ q _ _ j _ => lex ConLecheX86.Prove.F11.Nest.Pos.mW (q.args.length - j) 9
  | .hlen .. => lex ConLecheX86.Prove.F11.Nest.Pos.mW 0 8
  | .mem _ _ _ _ i _ _ => lex ConLecheX86.Prove.F11.Nest.Pos.mW (x.a.ctx.names.length - i) 7
  | .cont .. => lex ConLecheX86.Prove.F11.Nest.Pos.mW 0 6
  | .ret .. => lex ConLecheX86.Prove.F11.Nest.Pos.mW 0 5

/-! ## The table -/

/-- **The cuts of `ib_nest_pos`**: eleven labels, their register and model facts, their memory and their
measure. `c` is the callees' need, `nd` this function's, `f` the fuel bound. -/
def cuts (c nd f : Nat) (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_pos"
    | .occ .. => "ib_nest_pos__occ"
    | .app .. => "ib_nest_pos__app"
    | .mem .. => "ib_nest_pos__mem"
    | .cont .. => "ib_nest_pos__cont"
    | .hole .. => "ib_nest_pos__hole"
    | .phole .. => "ib_nest_pos__phole"
    | .hargs .. => "ib_nest_pos__hargs"
    | .hocc .. => "ib_nest_pos__hocc"
    | .hlen .. => "ib_nest_pos__hlen"
    | .ret .. => "ib_nest_pos__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (npCf T nd f).args x s ∧ (npCf T nd f).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .occ u fw => fun s =>
        PosRegs T x t s (t.regs.rsp.toBitVec - 104#64) (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SlotOK T x fw ∧ PosFix T c nd f x t
    | .app u _ fw => fun s =>
        PosRegs T x t s (t.regs.rsp.toBitVec - 104#64) (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ (∀ a b : Handle, u.σ.store.viewE? u.w ≠ some (.forallE a b)) ∧
          SlotOK T x fw ∧ PosFix T c nd f x t
    | .mem u q n us i np fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdConst T u q n us ∧ MemOK T x n i ∧
          SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧ PosFix T c nd f x t ∧
          s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = n ∧
          s.regs.rcx.toBitVec = np ∧ s.regs.rdx.toBitVec.toNat = x.a.ctx.names.length ∧
          NamesOK T x np
    | .cont u q n us fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdConst T u q n us ∧ MemOK T x n x.a.ctx.names.length ∧
          SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧ PosFix T c nd f x t
    | .hole u q i fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdFvar T u q i ∧ SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧
          PosFix T c nd f x t ∧ s.regs.rax.toBitVec.toNat = q.hd
    | .phole u q i fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdFvar T u q i ∧ SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧
          PosFix T c nd f x t ∧ x.a.ctx.nP + x.a.ctx.names.length ≤ i ∧
          s.regs.rax.toBitVec.toNat = i - x.a.ctx.nP ∧
          s.regs.rcx.toBitVec.toNat = x.a.ctx.names.length
    | .hargs u q i nIdx fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 x.a.dep) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdFvar T u q i ∧ HoleAt T x i nIdx ∧ SlotOK T x fw ∧
          ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧ PosFix T c nd f x t ∧ s.regs.rdx.toBitVec.toNat = nIdx
    | .hocc u q i nIdx j fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 j) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdFvar T u q i ∧ HoleAt T x i nIdx ∧ HoccOK T x u q j ∧
          SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧ ConLecheX86.Prove.F11.Nest.Pos.NIdxSlotOK nIdx fw ∧ PosFix T c nd f x t
    | .hlen u q i nIdx fw => fun s =>
        PosRegs T x t s q.sp (BitVec.ofNat 64 q.args.length) u.w ∧
          WOK T x u ∧ SpOK T x t u q ∧ HdFvar T u q i ∧ HoleAt T x i nIdx ∧
          HoccOK T x u q q.args.length ∧ SlotOK T x fw ∧ ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK q fw ∧ ConLecheX86.Prove.F11.Nest.Pos.NIdxSlotOK nIdx fw ∧
          PosFix T c nd f x t
    | .ret v σ' x' φ' rt' => fun s =>
        RetRegs T x t s v ∧ RetOK T x v σ' x' φ' rt' ∧ PosFix T c nd f x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((npCf T nd f).pre x t.noMem ∗ R))
    | .occ u fw => fun _ =>
        SepProp.Satisfies (PosMem T x t ra R u fw emp (t.regs.rsp.toBitVec - 104#64))
    | .app u _ fw => fun _ =>
        SepProp.Satisfies (PosMem T x t ra R u fw emp (t.regs.rsp.toBitVec - 104#64))
    | .mem u q _ _ _ np fw => fun _ =>
        SepProp.Satisfies (PosMemN T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp np)
    | .cont u q _ _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .hole u q _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .phole u q _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .hargs u q _ _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .hocc u q _ _ _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .hlen u q _ _ fw => fun _ => SepProp.Satisfies (PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp)
    | .ret v _ x' φ' rt' => fun _ => SepProp.Satisfies (RetMem T x t ra R v.2.2 x' φ' rt')
  meas i := fun _ => posMeas T x i

/-! ## The precondition, written out -/

/-- `npCf`'s precondition is `npC`'s is `ibWC`'s: `atFuel` changes `args` only. -/
theorem pre_eq (nd f : Nat) (x : IArgs T NPA) (t : MachineData) :
    (npCf T nd f).pre x t = (ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog) ∗
        NsCells x.a.C x.a.ns) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

/-! ## Opening the precondition's existentials and pure facts (as `K53Erase`) -/

end ConLecheX86.F2.Prove.F11.Nest.Pos
