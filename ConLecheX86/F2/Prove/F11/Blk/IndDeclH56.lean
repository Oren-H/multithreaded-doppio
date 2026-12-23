import ConLecheX86.F2.Prove.F11.Blk.IndDeclT456
import ConLecheX86.F2.Prove.F11.Blk.IndDeclOvl112
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **What call 4 handed back is call 5's assertion with the install's cells in the frame.** The ghost `z` of
call 5 agrees with `y` on the fixed fields and carries call 4's returned image, fuel and room top; call 5 owns
no cells of its own,
so the payload `pay` moves into the frame unchanged. -/
theorem iat_pay_eq {T : TierI} {β : Type} (y : IArgs T β) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (pay : SepProp) (r : BitVec 64) (F : SepProp) (z : IArgs T Iota.BR)
    (hS : z.S = y.S) (hB : z.B = y.B) (hlo : z.lo = y.lo) (hlim : z.lim = y.lim)
    (hrb : z.rb = y.rb) (hrl : z.rl = y.rl) (hx : z.x = x') (hφ : z.φ = φ') (hrt : z.rt = rt') :
    IAt T y x' φ' rt' pay r F =
      IAt T z z.x z.φ z.rt (SepProp.emp ∗ SepProp.emp) r (pay ∗ F) := by
  simp only [IAt, hS, hB, hlo, hlim, hrb, hrl, hx, hφ, hrt, SepProp.emp_sepConj,
    SepProp.sepConj_emp]
  ac_rfl

theorem iat_pay_to_frame {T : TierI} {β : Type} (y : IArgs T β) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (pay : SepProp) (r : BitVec 64) (F : SepProp) (z : IArgs T Iota.BR)
    (hS : z.S = y.S) (hB : z.B = y.B) (hlo : z.lo = y.lo) (hlim : z.lim = y.lim)
    (hrb : z.rb = y.rb) (hrl : z.rl = y.rl) (hx : z.x = x') (hφ : z.φ = φ') (hrt : z.rt = rt') :
    IAt T y x' φ' rt' pay r F ⊢
      IAt T z z.x z.φ z.rt (SepProp.emp ∗ SepProp.emp) r (pay ∗ F) := by
  rw [iat_pay_eq y x' φ' rt' pay r F z hS hB hlo hlim hrb hrl hx hφ hrt]
  exact SepProp.entails_refl _

/-- The ghost of call 5, built from call 4's return. -/
def brGhost {T : TierI} {β : Type} (y : IArgs T β) (cs : List CInfoH) (σ' : RState) (x' : KImg T.V)
    (φ' : Nat) (rt' ovlN : BitVec 64) : IArgs T Iota.BR :=
  { S := y.S, B := y.B, fe := EnvV.pushAll cs y.fe, x := x', σ := σ', φ := φ'
    lo := y.lo, lim := y.lim, rb := y.rb, rt := rt', rl := y.rl
    a := ⟨ovlN.toNat, cs⟩ }

@[simp] theorem brGhost_S {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).S = y.S := rfl
@[simp] theorem brGhost_B {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).B = y.B := rfl
@[simp] theorem brGhost_lo {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).lo = y.lo := rfl
@[simp] theorem brGhost_lim {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).lim = y.lim := rfl
@[simp] theorem brGhost_rb {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).rb = y.rb := rfl
@[simp] theorem brGhost_rl {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).rl = y.rl := rfl
@[simp] theorem brGhost_rt {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).rt = rt' := rfl
@[simp] theorem brGhost_x {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).x = x' := rfl
@[simp] theorem brGhost_φ {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).φ = φ' := rfl
@[simp] theorem brGhost_σ {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).σ = σ' := rfl
@[simp] theorem brGhost_fe {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).fe = EnvV.pushAll cs y.fe := rfl
@[simp] theorem brGhost_j0 {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).a.j0 = ovlN.toNat := rfl
@[simp] theorem brGhost_cs {T : TierI} {β : Type} (y : IArgs T β) (cs σ' x' φ' rt' ovlN) :
    (brGhost y cs σ' x' φ' rt' ovlN).a.cs = cs := rfl

@[simp] theorem afterInstall_r14 (s s' : MachineData) (ovlN : BitVec 64) :
    (afterCall (atInstall s ovlN) s').regs.r14 = s.regs.r14 := rfl

@[simp] theorem afterInstall_r15 (s s' : MachineData) (ovlN : BitVec 64) :
    (afterCall (atInstall s ovlN) s').regs.r15 = s.regs.r15 := rfl

@[simp] theorem afterInstall_rsp (s s' : MachineData) (ovlN : BitVec 64) :
    (afterCall (atInstall s ovlN) s').regs.rsp = s.regs.rsp := rfl

@[simp] theorem afterInstall_r12 (s s' : MachineData) (ovlN : BitVec 64) :
    (afterCall (atInstall s ovlN) s').regs.r12 = ⟨ovlN⟩ := rfl

@[simp] theorem afterInstall_df (s s' : MachineData) (ovlN : BitVec 64) :
    (afterCall (atInstall s ovlN) s').df = false := rfl

theorem blk5Pre_of (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {Wbr : IArgs (envTier W K I hI hN) Iota.BR → Prop} {nd5 : Nat}
    {s s' : MachineData} {F pay : SepProp} {β : Type}
    (y : IArgs (envTier W K I hI hN) β) (ovlN : BitVec 64)
    (cs : List CInfoH) (σ' : RState) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64)
    (hrd536 : RdOK (s.regs.r14.toBitVec + 536#64) 8)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (htop : y.φ ≤ fuelTop) (hstk : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hrep : KRep (envTier W K I hI hN).V (EnvV.pushAll cs y.fe) x' σ')
    (hka : KAcc (envTier W K I hI hN).V y.S y.B x')
    (hφ : φ' ≤ y.φ) (hroom : IbRoomOK y.rb rt' y.rl)
    (hcnt : (BitVec.ofNat 64 (ovlOf x') - ovlN).toNat = cs.length)
    (hneed5 : y.lo.toNat + (64 + nd5) + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hracc5 : IbRoomAcc y.S rt' y.rl)
    (hwbr : Wbr (brGhost y cs σ' x' φ' rt' ovlN)) :
    Blk5Pre (envTier W K I hI hN) Wbr nd5 (afterCall (atInstall s ovlN) s')
      (brGhost y cs σ' x' φ' rt' ovlN) (BitVec.ofNat 64 (ovlOf x'))
      (IAtOvl y x' φ' rt' pay s.regs.rsp.toBitVec F) (pay ∗ F) := by
  refine ⟨?_, rfl, hcnt, ?_, ?_, ?_, hrep, Nat.le_trans hφ htop, hstk, hneed5, hroom, hwbr, hka,
    hracc5, ?_, ?_, rfl⟩
  · simpa using hrd536
  ·
    refine SepProp.entails_trans ?_ (iat_pay_to_frame y x' φ' rt' pay s.regs.rsp.toBitVec F
      (brGhost y cs σ' x' φ' rt' ovlN) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    exact iat_ovl_put (by simpa using h14) rfl
  · simpa using h14
  · simpa using h15
  · simpa using harea
  · simpa using hal

/-- The payload call 4 hands back: the argument records, the Q table words, and the install's own out. This is
what rides in call 5's frame as `W5`. -/
def inPay (T : TierI) (y : IArgs T InA) (cs : List CInfoH) (σ' : RState) (s : MachineData) (ovlN : BitVec 64)
    (s' : MachineData) (rt' : BitVec 64) : SepProp :=
  WRCells y.a.R ∗ (inWr T y ∗ inOutL σ' y.a cs (afterCall (atInstall s ovlN) s').noMem y.rt rt')

/-- Hop 1's give-up relay. -/
def Relay5Giveup (E : Int64 → MachineData → Prop) (s : MachineData) (ovlN : BitVec 64) (s' : MachineData)
    (ovl5 : BitVec 64) (W5 F : SepProp) : Prop :=
  ∀ (ra a' : Int64) (s'' : MachineData),
    ConLecheX86.Prove.Exit.GiveUpAt
      (callEntry (atBlockReads (afterCall (atInstall s ovlN) s') ovl5) ra).noMem a' s''.noMem →
    (s''.dmem ⊨ SepProp.anyHeap ∗ (W5 ∗ F)) → E a' s''

/-- Hop 1's reject relay, call 5 having answered false. -/
def Relay5Reject (T : TierI) (E : Int64 → MachineData → Prop) (s : MachineData) (ovlN : BitVec 64)
    (s' : MachineData) (z : IArgs T Iota.BR) (W5 F : SepProp) : Prop :=
  ∀ (t : MachineData) (σ'' : RState) (x'' : KImg T.V) (φ'' : Nat) (rt'' : BitVec 64),
    @recsReadF2 RState T.I z.fe z.a.cs z.σ = .ok (false, σ'') →
    KRep T.V z.fe x'' σ'' → IGeom T z.x x'' → KAcc T.V z.S z.B x'' → z.σ.store.Ext σ''.store →
    φ'' ≤ z.φ → ConLecheX86.F2.Prove.F7.KPadsKept z.σ.store σ''.store z.x.img x''.img → z.rt.toNat ≤ rt''.toNat → IbRoomOK z.rb rt'' z.rl → x''.env = z.x.env →
    t.regs.rbx = (afterCall (atInstall s ovlN) s').regs.rbx →
    t.regs.rbp = (afterCall (atInstall s ovlN) s').regs.rbp →
    t.regs.rsp = (afterCall (atInstall s ovlN) s').regs.rsp →
    t.regs.r12 = (afterCall (atInstall s ovlN) s').regs.rax →
    t.regs.r13 = (afterCall (atInstall s ovlN) s').regs.r13 →
    t.regs.r14 = (afterCall (atInstall s ovlN) s').regs.r14 →
    t.regs.r15 = (afterCall (atInstall s ovlN) s').regs.r15 →
    X86WP.Mech.keptC 0 = 0 →
    X86WP.Mech.keptC 1 = 0 →
    X86WP.Mech.keptC 2 = 0 →
    X86WP.Mech.keptC 3 = 0 →
    t.df = false →
    (t.dmem ⊨ IAt T z x'' φ'' rt'' (SepProp.emp ∗ ⌜rt'' = z.rt⌝)
      (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec (W5 ∗ F)) →
    E (Kraken.label! "cl_reject") t

/-- **Hop 2**: call 5 having answered true, the ghost of call 6, the carve of the four stack cells out
of the frame, call 6's premises, its give-up and the arm's own return. Verbatim from `tail456`, with the call-5
ghost `z` and the frame extension `W5` as parameters. -/
def HopTwoAt (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd6 : Nat)
    (s : MachineData) (ovlN : BitVec 64) (s' : MachineData)
    (z : IArgs (envTier W K I hI hN) Iota.BR) (W5 F : SepProp)
    (E : Int64 → MachineData → Prop) : Prop :=
  ∀ (c : MachineData) (σ'' : RState) (x'' : KImg (envTier W K I hI hN).V) (φ'' : Nat) (rt'' : BitVec 64),
  @recsReadF2 RState (envTier W K I hI hN).I z.fe z.a.cs z.σ = .ok (true, σ'') →
  KRep (envTier W K I hI hN).V z.fe x'' σ'' → IGeom (envTier W K I hI hN) z.x x'' → KAcc (envTier W K I hI hN).V z.S z.B x'' → z.σ.store.Ext σ''.store →
  φ'' ≤ z.φ → ConLecheX86.F2.Prove.F7.KPadsKept z.σ.store σ''.store z.x.img x''.img → z.rt.toNat ≤ rt''.toNat → IbRoomOK z.rb rt'' z.rl → x''.env = z.x.env →
  c.regs.rdi = (afterCall (atInstall s ovlN) s').regs.rbx →
  c.regs.rsi = (afterCall (atInstall s ovlN) s').regs.rbp →
  c.regs.rdx = (afterCall (atInstall s ovlN) s').regs.rax →
  c.regs.rbx = (afterCall (atInstall s ovlN) s').regs.rbx →
  c.regs.rbp = (afterCall (atInstall s ovlN) s').regs.rbp →
  c.regs.rsp = (afterCall (atInstall s ovlN) s').regs.rsp →
  c.regs.r12 = (afterCall (atInstall s ovlN) s').regs.rax →
  c.regs.r13 = (afterCall (atInstall s ovlN) s').regs.r13 →
  c.regs.r14 = (afterCall (atInstall s ovlN) s').regs.r14 →
  c.regs.r15 = (afterCall (atInstall s ovlN) s').regs.r15 →
  X86WP.Mech.keptC 0 = 0 →
  X86WP.Mech.keptC 1 = 0 →
  X86WP.Mech.keptC 2 = 0 →
  X86WP.Mech.keptC 3 = 0 →
  c.df = false →
  (c.dmem ⊨ IAt (envTier W K I hI hN) z x'' φ'' rt'' (SepProp.emp ∗ ⌜rt'' = z.rt⌝)
    (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec (W5 ∗ F)) →
  ∃ (y6 : IArgs (envTier W K I hI hN) IpA) (r12v rbpv rbxv : BitVec 64) (rav : Int64)
      (F6 : SepProp),
    (c.dmem ⊨ IAt (envTier W K I hI hN) y6 y6.x y6.φ y6.rt
        (WRCells y6.a.R ∗ ipWr (envTier W K I hI hN) y6) c.regs.rsp.toBitVec
        (slots6 c r12v rbpv rbxv rav ∗ F6)) ∧
    Blk6Pre W K I hI hN nd6 c y6 ∧
    (∀ (ra a' : Int64) (s'' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry c ra).noMem a' s''.noMem →
      (s''.dmem ⊨ SepProp.anyHeap ∗ (slots6 c r12v rbpv rbxv rav ∗ F6)) → E a' s'') ∧
    (∀ (t : MachineData) (E' : EnvT) (σ₃ : RState)
        (x₃ : KImg (envTier W K I hI hN).V) (φ₃ : Nat)
        (rt₃ : BitVec 64),
      ipModel y6.a y6.fe
          (Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) (if y6.fe.ovl.isEmpty then 0 else 1)
            y6.σ) = .ok (E', σ₃) →
      KRep (envTier W K I hI hN).V (EnvV.ofT E' y6.a.wk) x₃ σ₃ →
      IGeom (envTier W K I hI hN) y6.x x₃ →
      KAcc (envTier W K I hI hN).V y6.S y6.B x₃ → y6.σ.store.Ext σ₃.store →
      φ₃ ≤ y6.φ → ConLecheX86.F2.Prove.F7.KPadsKept y6.σ.store σ₃.store y6.x.img x₃.img → y6.rt.toNat ≤ rt₃.toNat → IbRoomOK y6.rb rt₃ y6.rl →
      ipFireOut W K I hI hN y6 x₃ →
      t.regs.r12.toBitVec = r12v → t.regs.rbp.toBitVec = rbpv →
      t.regs.rbx.toBitVec = rbxv →
      t.regs.rsp.toBitVec = c.regs.rsp.toBitVec + 32#64 →
      t.regs.r13 = c.regs.r13 → t.regs.r14 = c.regs.r14 → t.regs.r15 = c.regs.r15 →
      t.df = false →
      X86WP.Mech.keptC 0 = 0 → X86WP.Mech.keptC 1 = 0 → X86WP.Mech.keptC 2 = 0 →
      X86WP.Mech.keptC 3 = 0 →
      (t.dmem ⊨ ((c.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec) ∗
        IAt (envTier W K I hI hN) y6 x₃ φ₃ rt₃
          (WRCells y6.a.R ∗ ipWr (envTier W K I hI hN) y6 ∗ ⌜rt₃ = y6.rt⌝)
          (c.regs.rsp.toBitVec + 24#64) F6) →
      E rav t)

set_option maxRecDepth 8000 in
theorem h56_of (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {CR : (envTier W K I hI hN).V.Env → BitVec 64 → CInfoH → Prop}
    {Wbr : IArgs (envTier W K I hI hN) Iota.BR → Prop} {nd5 nd6 : Nat}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F : SepProp}
    (y : IArgs (envTier W K I hI hN) InA) (ovlN : BitVec 64)
    (hrd536 : RdOK (s.regs.r14.toBitVec + 536#64) 8)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (htop : y.φ ≤ fuelTop) (hstk : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hneed5 : y.lo.toNat + (64 + nd5) + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hcnt : ∀ (cs : List CInfoH) (s0 σ' : RState) (x' : KImg (envTier W K I hI hN).V),
      @blockConstantsF2 RState (envTier W K I hI hN).I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) cs.length s0 →
      KRep (envTier W K I hI hN).V (EnvV.pushAll cs y.fe) x' σ' →
      (BitVec.ofNat 64 (ovlOf x') - ovlN).toNat = cs.length)
    (hracc5 : ∀ rt' : BitVec 64, y.rt.toNat ≤ rt'.toNat → IbRoomAcc y.S rt' y.rl)
    (hwbr : ∀ (cs : List CInfoH) (s0 σ' : RState) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat)
      (rt' : BitVec 64),
      @blockConstantsF2 RState (envTier W K I hI hN).I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) cs.length s0 →
      KRep (envTier W K I hI hN).V (EnvV.pushAll cs y.fe) x' σ' →
      y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      Wbr (brGhost y cs σ' x' φ' rt' ovlN))
    (hgu : ∀ (s' : MachineData) (cs : List CInfoH) (σ' : RState) (x' : KImg (envTier W K I hI hN).V)
      (rt' : BitVec 64), Relay5Giveup E s ovlN s' (BitVec.ofNat 64 (ovlOf x'))
        (inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt') F)
    (hrej : ∀ (s' : MachineData) (cs : List CInfoH) (σ' : RState)
      (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64),
      Relay5Reject (envTier W K I hI hN) E s ovlN s' (brGhost y cs σ' x' φ' rt' ovlN)
        (inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt') F)
    (hop2 : ∀ (s' : MachineData) (cs : List CInfoH) (s0 σ' : RState)
        (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64),
      @blockConstantsF2 RState (envTier W K I hI hN).I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) cs.length s0 →
      KRep (envTier W K I hI hN).V (EnvV.pushAll cs y.fe) x' σ' →
      IGeom (envTier W K I hI hN) y.x x' → KAcc (envTier W K I hI hN).V y.S y.B x' →
      y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      HopTwoAt W K I hI hN nd6 s ovlN s' (brGhost y cs σ' x' φ' rt' ovlN)
        (inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt') F E) :
    ∀ (s' : MachineData) (cs : List CInfoH) (s0 σ' : RState)
        (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64),
      @blockConstantsF2 RState (envTier W K I hI hN).I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) cs.length s0 →
      KRep (envTier W K I hI hN).V (EnvV.pushAll cs y.fe) x' σ' →
      IGeom (envTier W K I hI hN) y.x x' → KAcc (envTier W K I hI hN).V y.S y.B x' →
      y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      (∃ recs : List (BitVec 64), recs.length = cs.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < cs.length), CR x'.env recs[j] cs[j]) →
      ∃ (z : IArgs (envTier W K I hI hN) Iota.BR) (ovl5 : BitVec 64) (P5 W5 : SepProp),
        (IAt (envTier W K I hI hN) y x' φ' rt'
            (WRCells y.a.R ∗ (inWr (envTier W K I hI hN) y ∗
              inOutL σ' y.a cs (afterCall (atInstall s ovlN) s').noMem y.rt rt'))
            s.regs.rsp.toBitVec F ⊢
          ((((afterCall (atInstall s ovlN) s').regs.r14.toBitVec + 536#64) ↦₆₄ ovl5) ∗ P5)) ∧
        Blk5Pre (envTier W K I hI hN) Wbr nd5 (afterCall (atInstall s ovlN) s') z ovl5 P5 (W5 ∗ F) ∧
        Relay5Giveup E s ovlN s' ovl5 W5 F ∧
        Relay5Reject (envTier W K I hI hN) E s ovlN s' z W5 F ∧
        HopTwoAt W K I hI hN nd6 s ovlN s' z W5 F E := by
  intro s' cs s0 σ' x' φ' rt' hbc hσ hrep hgeo hka hext hφ hext_pk hrt hroom _hrecs
  refine ⟨brGhost y cs σ' x' φ' rt' ovlN, BitVec.ofNat 64 (ovlOf x'),
    IAtOvl y x' φ' rt' (inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt') s.regs.rsp.toBitVec F,
    inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt', ?_, ?_, hgu s' cs σ' x' rt',
    hrej s' cs σ' x' φ' rt', ?_⟩
  ·
    have hr14 : (afterCall (atInstall s ovlN) s').regs.r14.toBitVec = y.S := by simpa using h14
    rw [hr14]
    exact iat_ovl_take (y := y) (x := x') (φ := φ') (rt := rt')
      (xc := inPay (envTier W K I hI hN) y cs σ' s ovlN s' rt') (r := s.regs.rsp.toBitVec) (F := F)
  · exact blk5Pre_of W K I hI hN y ovlN cs σ' x' φ' rt' hrd536 h14 h15 htop hstk harea hal
      hrep hka hφ hroom (hcnt cs s0 σ' x' hbc hσ hrep) hneed5 (hracc5 rt' hrt)
      (hwbr cs s0 σ' x' φ' rt' hbc hσ hrep hext hφ hext_pk hrt hroom)
  · exact hop2 s' cs s0 σ' x' φ' rt' hbc hσ hrep hgeo hka hext hφ hext_pk hrt hroom

end ConLecheX86.F2.Prove.F11.Blk
