import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Freeze
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM)

/-! ## The code: the five blocks of `ib_nest_cont_new` inside the file -/

def newCode : Program := b26 ++ b27 ++ b28 ++ b29 ++ b30

theorem newCode_eq : newCode = fnIbNestContNew := rfl

variable (T : TierI)

structure NkStore [XHost] (x : IArgs T NKA) : Prop where
  /-- the container's name is a name node of the store (`fmSig`) -/
  cname : IsNameN x.σ.store x.a.key.cname
  /-- the container's name is a u32 handle (`ggSig`) -/
  cname32 : x.a.key.cname < 2 ^ 32
  /-- the key's level list is a level list of the store (`ggSig`) -/
  lvls : (x.σ.store.lsLen? x.a.key.lvls).isSome
  /-- every parameter of the key is a live expression node (`walkStackC`, `dsClosedC`, `ggSig`) -/
  ds : ∀ d ∈ x.a.key.ds, LiveE x.σ.store d
  /-- the constructor type handed to the group is a u32 handle (`ggSig`) -/
  cty32 : x.a.cty < 2 ^ 32
  hi : x.a.ctx.hiAt x.a.prog.length < 2 ^ 64

theorem nkStore_of_regs [XHost] {nd : Nat} {x : IArgs T NKA} {t : MachineData}
    (h : (nkSig nd).regs x.σ x.a t) : NkStore T x := by
  obtain ⟨-, -, -, -, -, -, -, hds, hcn, hcn32, hlv, hcty32, hhi, -, -⟩ := h
  exact ⟨hcn, hcn32, hlv, hds, hcty32, hhi⟩

def KSeg [XHost] : BitVec 64 → List NestKey → BitVec 64 → SepProp
  | h, [], e => ⌜h = e⌝
  | h, k :: ks, e => ∃∗ nx : BitVec 64, ⌜h ≠ 0#64 ∧ RdOK h 32⌝ ∗ (h ↦₆₄ᵣ nx) ∗ KeyRO (h + 8#64) k ∗ KSeg nx ks e

/-- **One cell of the chain**: `KC_NEXT` at `e` pointing at `e'`, the KEY inline at `e + 8` (R0 `KC_*`). -/
def KCell [XHost] (e : BitVec 64) (k : NestKey) (e' : BitVec 64) : SepProp :=
  ⌜e ≠ 0#64 ∧ RdOK e 32⌝ ∗ (e ↦₆₄ᵣ e') ∗ KeyRO (e + 8#64) k

/-- A pure fact added on the right. -/
theorem pure_intro_right {φ : Prop} (hφ : φ) {P : SepProp} : P ⊢ P ∗ ⌜φ⌝ := by
  rw [sepConj_comm]; exact pure_intro hφ

/-- **A segment followed by a chain is a chain.** -/
theorem KSeg.chain [XHost] : ∀ (h : BitVec 64) (ks : List NestKey) (e : BitVec 64) (rest : List NestKey),
    KSeg h ks e ∗ KChain e rest ⊢ KChain h (ks ++ rest)
  | h, [], e, rest => by
    show ⌜h = e⌝ ∗ KChain e rest ⊢ KChain h ([] ++ rest)
    refine pure_elim fun he => ?_
    subst he
    exact entails_refl _
  | h, k :: ks, e, rest => by
    show (∃∗ nx : BitVec 64, _) ∗ KChain e rest ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun nx => ?_
    show (⌜h ≠ 0#64 ∧ RdOK h 32⌝ ∗ ((h ↦₆₄ᵣ nx) ∗ (KeyRO (h + 8#64) k ∗ KSeg nx ks e))) ∗ KChain e rest ⊢ _
    rw [List.cons_append]
    show _ ⊢ ∃∗ nx' : BitVec 64, _
    refine entails_trans ?_ (sepExists_intro nx)
    simp only [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (KSeg.chain nx ks e rest)))

theorem KSeg.snoc [XHost] : ∀ (h : BitVec 64) (ks : List NestKey) (e : BitVec 64) (k : NestKey)
    (e' : BitVec 64), KSeg h ks e ∗ KCell e k e' ⊢ KSeg h (ks ++ [k]) e'
  | h, [], e, k, e' => by
    show ⌜h = e⌝ ∗ KCell e k e' ⊢ _
    refine pure_elim fun he => ?_
    subst he
    show KCell h k e' ⊢ ∃∗ nx : BitVec 64, _
    refine entails_trans ?_ (sepExists_intro e')
    rw [KCell]
    exact sepConj_mono_right (sepConj_mono_right (pure_intro_right rfl))
  | h, k0 :: ks, e, k, e' => by
    show (∃∗ nx : BitVec 64, _) ∗ KCell e k e' ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun nx => ?_
    show (⌜h ≠ 0#64 ∧ RdOK h 32⌝ ∗ ((h ↦₆₄ᵣ nx) ∗ (KeyRO (h + 8#64) k0 ∗ KSeg nx ks e))) ∗ KCell e k e' ⊢ _
    rw [List.cons_append]
    show _ ⊢ ∃∗ nx' : BitVec 64, _
    refine entails_trans ?_ (sepExists_intro nx)
    simp only [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (KSeg.snoc nx ks e k e')))

/-- **The whole new chain**: the loop's last cell points at the old head, so the finished segment followed by the
old active chain is the model's new active chain. -/
theorem KSeg.full [XHost] (A ah : BitVec 64) (ks rest : List NestKey) :
    KSeg A ks ah ∗ KChain ah rest ⊢ KChain A (ks ++ rest) := KSeg.chain A ks ah rest

/-! ## The cuts -/

/-- What the model computed before the frame is opened: the walk stack, the mates, the group, the states and
the image, fuel and room top at the allocation, the GRP's address, the allocation's base and the old active
head. -/
structure Mid [XHost] where
  wp : List NestHole
  mates : List Handle
  grp : List (Handle × Handle)
  σa : RState
  σb : RState
  σ1 : RState
  x1 : KImg T.V
  φ1 : Nat
  rt1 : BitVec 64
  G : BitVec 64
  L : BitVec 64
  A : BitVec 64
  ah : BitVec 64

variable [XHost]

inductive Cut
  | entry
  | cell (M : Mid T) (j : Nat)
  | frame (M : Mid T)
  | done (M : Mid T) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
      (rt' : BitVec 64)

/-- What the function keeps of its entry's facts (ContKey's `Fix`, at this ghost). -/
structure Fix (nd : Nat) (x : IArgs T NKA) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  regs : (nkSig nd).regs x.σ x.a t
  rep : KRep T.V x.fe x.x x.σ
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  room : IbRoomOK x.rb x.rt x.rl
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t
  store : NkStore T x
  /-- The contract's `wargs`: the room's base is not the null
  address, and the room bounds the NFS count at the entry's top.  Every nest callee asks both of its caller. -/
  warg : 0 < x.rb.toNat ∧ NsRoomOK x.a.ns x.rt
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  /-- the stack guard was NOT taken: the entry's `cmpq 56(%r14), %rsp; jb cl_exhausted`
  gives it, and with `slack` it puts the whole slack below `rsp` — the 104-byte frame's own cells
  (`StackArea.guard`), `r_done`'s slot reads and every callee's `need` come from this field. -/
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The model's three steps before the frame, and the facts of the image at the allocation. -/
structure MidOK (x : IArgs T NKA) (M : Mid T) : Prop where
  runW : @nestWalkStack RState T.I x.a.ctx x.a.prog x.a.key.ds x.σ = .ok (M.wp, M.σa)
  runM : @nestFrameMates RState T.I x.fe x.a.key.cname M.σa = .ok (M.mates, M.σb)
  runG : @nestGrowGroupF2 RState T.I x.a.mode x.fe x.a.ctx (x.a.ctx.hiAt M.wp.length) x.a.key.lvls x.a.key.ds
    M.mates [(x.a.key.cname, x.a.cty)] M.σb = .ok (M.grp, M.σ1)
  rep : KRep T.V x.fe M.x1 M.σ1
  geom : IGeom T x.x M.x1
  acc : KAcc T.V x.S x.B M.x1
  ext : x.σ.store.Ext M.σ1.store
  φle : M.φ1 ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store M.σ1.store x.x.img M.x1.img
  rtle : x.rt.toNat ≤ M.rt1.toNat
  room : IbRoomOK x.rb M.rt1 x.rl
  racc : IbRoomAcc x.S M.rt1 x.rl
  /-- the allocation holds the group's cells -/
  alloc : M.A.toNat + 32 * M.grp.length ≤ M.rt1.toNat
  /-- a cell address is never 0 (the room is above the image) -/
  nz : 0 < M.A.toNat
  arb : x.rt.toNat ≤ M.A.toNat
  /-- WHICH program the walk stack handed back, and where its record sits.  `b29` passes slot 32 = `M.L` as `ib_nest_frame`'s PROG and `nfSig.xcells` asks `ProgRO M.L M.wp`;
  the empty case reads the context's own (empty) program at `C + 80`. -/
  wpL : (M.wp = [] ∧ M.L = x.a.C + 80#64) ∨ (M.wp = x.a.prog ∧ M.L = x.a.P)
  mnames : ∀ c ∈ M.mates, IsNameN M.σ1.store c
  glive : ∀ g ∈ M.grp, LiveE M.σ1.store g.2
  /-- the mates' count.  With `|grp| = |mates| + 1` and
  `|prog| < 2 ^ 32` it gives `nfSig.regs`' `32 * (wp.length + grp.length) + 8 < 2 ^ 64`. -/
  mlen : M.mates.length < 2 ^ 32
  /-- the environment's image at the frame is the entry's. -/
  env : M.x1.env = x.x.env

/-- The model's new active list: the group's keys at the frame's instantiation, in order. -/
def actOf (x : IArgs T NKA) (grp : List (Handle × Handle)) : List NestKey :=
  grp.map (fun g => (⟨g.1, x.a.key.lvls, x.a.key.ds⟩ : NestKey))

/-- The state the frame is opened on: the group in progress ahead of the old active list. -/
def ns1Of (x : IArgs T NKA) (grp : List (Handle × Handle)) : NestState :=
  { keys := x.a.ns.keys, active := actOf T x grp ++ x.a.ns.active, ctorNfs := x.a.ns.ctorNfs }

structure RetOK (x : IArgs T NKA) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (rt' : BitVec 64) : Prop where
  run : @nestContNewF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.key.cname x.a.key.lvls
    x.a.key.ds x.a.nPc x.a.cty x.a.ns x.σ = .ok (v, σ')
  rep : KRep T.V x.fe x' σ'
  geom : IGeom T x.x x'
  acc : KAcc T.V x.S x.B x'
  ext : x.σ.store.Ext σ'.store
  φle : φ' ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img
  rtle : x.rt.toNat ≤ rt'.toNat
  room : IbRoomOK x.rb rt' x.rl
  nsroom : NsRoomOK v.2 rt'
  /-- the environment's image is the entry's. -/
  env : x'.env = x.x.env

def DoneRegs (x : IArgs T NKA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
    s.regs.rbx.toBitVec = x.a.C ∧ s.regs.r13.toBitVec = x.a.K ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The slot bytes of the frame, as the words the function put in them. -/
def Slots (x : IArgs T NKA) (b : BitVec 64) (M : Mid T) : SepProp :=
  (b ↦₆₄* [BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty,
    M.L, BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G, M.ah]) ∗ memRegion (b + 64#64) 8

def MidRegs (x : IArgs T NKA) (t s : MachineData) (M : Mid T) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
    s.regs.rbx.toBitVec = x.a.C ∧ s.regs.r13.toBitVec = x.a.K ∧ s.regs.r12.toBitVec = M.A ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def CellMem (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp) (M : Mid T) (j : Nat) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V x.S x.B M.x1 ∗ KnotWords x.S x.lim M.φ1 false ∗ IbRoom x.S x.rb M.rt1 x.rl ∗
      (nkSig nd).xcells x.a ∗ NsCells x.a.C x.a.ns ∗ KChain M.ah x.a.ns.active ∗ GrpRO M.G M.grp ∗
      KSeg M.A (actOf T x (M.grp.take (M.grp.length - j))) (M.A + BitVec.ofNat 64 (32 * (M.grp.length - j))) ∗
      memRegion (M.A + BitVec.ofNat 64 (32 * (M.grp.length - j))) (32 * j) ∗
      RoomBytes x.rt (M.A.toNat + 32 * (M.grp.length - j) - x.rt.toNat) ∗
      RoomBytes (M.A + BitVec.ofNat 64 (32 * M.grp.length)) (M.rt1.toNat - (M.A.toNat + 32 * M.grp.length)) ∗
      Slots T x (t.regs.rsp.toBitVec - 104#64) M ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

def nsPreAt (v : NestFieldKind × NestState) (act : List NestKey) : NestState :=
  { keys := v.2.keys, active := act, ctorNfs := v.2.ctorNfs }

def DoneMem (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp) (M : Mid T)
    (v : NestFieldKind × NestState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      (nkSig nd).xcells x.a ∗ (∃∗ act, NsCells x.a.C (nsPreAt v act)) ∗ KChain M.ah x.a.ns.active ∗ anyHeap ∗
      RoomBytes x.rt (rt'.toNat - x.rt.toNat) ∗
      Slots T x (t.regs.rsp.toBitVec - 104#64) M ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

/-- The head of the new active chain: the allocation's base, or the old head when the group is empty. -/
def headOf (M : Mid T) : BitVec 64 := if M.grp.isEmpty then M.ah else M.A

def FrameMem (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp) (M : Mid T) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V x.S x.B M.x1 ∗ KnotWords x.S x.lim M.φ1 false ∗ IbRoom x.S x.rb M.rt1 x.rl ∗
      (nkSig nd).xcells x.a ∗ NsCells x.a.C x.a.ns ∗ KChain M.ah x.a.ns.active ∗ GrpRO M.G M.grp ∗
      KChain (headOf T M) (actOf T x M.grp ++ x.a.ns.active) ∗
      RoomBytes x.rt (M.rt1.toNat - x.rt.toNat) ∗
      Slots T x (t.regs.rsp.toBitVec - 104#64) M ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

def cuts2 (nd : Nat) (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_cont_new"
    | .cell .. => "ib_nest_cont_new__cell"
    | .frame _ => "ib_nest_cont_new__frame"
    | .done .. => "ib_nest_cont_new__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ncnC T nd).args x s ∧ (ncnC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ NkStore T x
    | .cell M j => fun s => MidRegs T x t s M ∧ MidOK T x M ∧ Fix T nd x t ∧
        0 < j ∧ j ≤ M.grp.length ∧
        s.regs.rcx.toBitVec.toNat = j ∧
        s.regs.rdx.toBitVec = M.A + BitVec.ofNat 64 (32 * (M.grp.length - j)) ∧
        s.regs.rsi.toBitVec = M.G + BitVec.ofNat 64 (8 + 8 * (M.grp.length - j)) ∧
        s.regs.r8.toBitVec = M.ah
    | .frame M => fun s => MidRegs T x t s M ∧ MidOK T x M ∧ Fix T nd x t ∧
        s.regs.r8.toBitVec = (if M.grp.isEmpty then M.ah else M.A)
    | .done M v σ' x' φ' rt' => fun s => DoneRegs T x t s ∧ RetOK T x v σ' x' φ' rt' ∧ Fix T nd x t ∧
        MidOK T x M
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ncnC T nd).pre x t.noMem ∗ R))
    | .cell M j => fun _ => SepProp.Satisfies (CellMem T nd x t ra R M j)
    | .frame M => fun _ => SepProp.Satisfies (FrameMem T nd x t ra R M)
    | .done M v _ x' φ' rt' => fun _ => SepProp.Satisfies (DoneMem T nd x t ra R M v x' φ' rt')
  meas
    | .entry => fun _ => 2 ^ 64
    | .cell _ j => fun _ => 2 + j
    | .frame _ => fun _ => 1
    | .done .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Nest.ContNew
