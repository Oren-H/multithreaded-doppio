import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.ArmsIface2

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

/-- **The four stack cells above a given address**: at `rsp` the saved `r12`, at `rsp + 8` the saved
`rbp`, at `rsp + 16` the saved `rbx`, at `rsp + 24` the
return address of the call to the arm. -/
def slotsAt (r : BitVec 64) (r12v rbpv rbxv : BitVec 64) (rav : Int64) : SepProp :=
  (r ↦₆₄ r12v) ∗ ((r + 8#64) ↦₆₄ rbpv) ∗ ((r + 16#64) ↦₆₄ rbxv) ∗ ((r + 24#64) ↦₆₄ rav.toBitVec)

def slots6 (c : MachineData) (r12v rbpv rbxv : BitVec 64) (rav : Int64) : SepProp :=
  slotsAt c.regs.rsp.toBitVec r12v rbpv rbxv rav

/-- **The premises of call 5** (`tail5`) at the state `u` the arm is in when the 15-instruction suffix begins:
the ghost `z` of `ib_block_reads`, the overlay count `ovl5` the text reads after the install, and the rest `P5`
of the assertion beside that count cell. The conjuncts are `tail5`'s premises in `tail5`'s order. -/
def Blk5Pre (T : TierI) (Wbr : IArgs T Iota.BR → Prop) (nd5 : Nat)
    (u : MachineData) (z : IArgs T Iota.BR) (ovl5 : BitVec 64) (P5 F : SepProp) : Prop :=
  RdOK (u.regs.r14.toBitVec + 536#64) 8 ∧
  u.regs.r12.toBitVec.toNat = z.a.j0 ∧
  (ovl5 - u.regs.r12.toBitVec).toNat = z.a.cs.length ∧
  ((((u.regs.r14.toBitVec + 536#64) ↦₆₄ ovl5) ∗ P5) ⊢
    IAt T z z.x z.φ z.rt (SepProp.emp ∗ SepProp.emp) u.regs.rsp.toBitVec F) ∧
  u.regs.r14.toBitVec = z.S ∧ u.regs.r15.toBitVec = z.B ∧
  KRep T.V z.fe z.x z.σ ∧ z.φ ≤ fuelTop ∧
  z.lo.toNat + cStackSlack ≤ z.lim.toNat ∧
  z.lo.toNat + (64 + nd5) + 8 ≤ u.regs.rsp.toBitVec.toNat ∧
  IbRoomOK z.rb z.rt z.rl ∧ Wbr z ∧
  KAcc T.V z.S z.B z.x ∧ IbRoomAcc z.S z.rt z.rl ∧
  StackArea z.lo (u.regs.rsp.toBitVec - 8#64) ∧
  u.regs.rsp.toBitVec.toNat % 16 = 0 ∧ u.df = false

/-- **The premises of call 6** (`tail6`) at the state `c` the arm is in when the 5-instruction suffix begins (the
three argument registers are already set), for the ghost `y6` of `ib_install_prefix`. The conjuncts are `tail6`'s
premises in `tail6`'s order; its memory is not among them, because `tail6` takes the assertion itself.

The tier is `envTier` here and not a general `T`, as in `tail6` itself: `ib_install_prefix` writes the view, and
one of its premises (`hews`, the environment's word count) reads the image as an `EnvImg`, which is what the
tier's `V.Env` is at `envTier` and at no other tier. -/
def Blk6Pre (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd6 : Nat)
    (c : MachineData) (y6 : IArgs (envTier W K I hI hN) IpA) : Prop :=
  (y6.a.b.bb, y6.a.b.bw) ∈ y6.a.R ∧
  RdOK c.regs.rsp.toBitVec 32 ∧
  c.regs.r14.toBitVec = y6.S ∧ c.regs.r15.toBitVec = y6.B ∧
  IpA.regs y6.σ y6.a (callEntry c 0).noMem ∧
  KRep (envTier W K I hI hN).V y6.fe y6.x y6.σ ∧ y6.φ ≤ fuelTop ∧
  y6.lo.toNat + cStackSlack ≤ y6.lim.toNat ∧
  y6.lo.toNat + nd6 + 8 ≤ c.regs.rsp.toBitVec.toNat ∧
  IbRoomOK y6.rb y6.rt y6.rl ∧
  y6.fe = EnvV.pushAll y6.a.cs (EnvV.ofT y6.a.E y6.a.wk) ∧
  ConLecheX86.Prove.Env.Block.Fresh y6.σ.store y6.a.cs ∧
  (y6.x.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32 ∧
  KAcc (envTier W K I hI hN).V y6.S y6.B y6.x ∧ IbRoomAcc y6.S y6.rt y6.rl ∧
  (ROAcc y6.a.R ∧ y6.a.b.acc ∧ RdOK y6.a.dl (8 * y6.a.dws.length) ∧ WRAcc y6.a.W) ∧
  StackArea y6.lo (c.regs.rsp.toBitVec - 8#64) ∧
  c.regs.rsp.toBitVec.toNat % 16 = 0 ∧ c.df = false ∧
  y6.lo.toNat ≤ c.regs.rsp.toBitVec.toNat ∧ c.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64

theorem tail456 (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (T : TierI) (hT : T = envTier W K I hI hN)
    {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop}
    {Wbr : IArgs T Iota.BR → Prop} {nd4 nd5 nd6 : Nat} {code : Program} {k : Nat}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (hk : XInfixAt code k)
    (hin : (installIC T CR FA nd4).Meets 0 (Kraken.label! "ib_install"))
    (hbr : (ibKW T (Iota.sigBR nd5) (fun x fe => @recsReadF2 RState T.I fe x.cs) Wbr).Meets 0
      (Kraken.label! "ib_block_reads"))
    (hip : (installPrefixIC W K I hI hN nd6).Meets 0 (Kraken.label! "ib_install_prefix"))
    (y : IArgs T InA) (ovlN : BitVec 64)
    (hrd536 : RdOK (s.regs.r14.toBitVec + 536#64) 8)
    (hpa : s.regs.rbx.toBitVec = y.a.pa) (hq : s.regs.rax.toBitVec = y.a.q)
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (hmem : (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P) ⊢
      IAt T y y.x y.φ y.rt (WRCells y.a.R ∗ inWr T y) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : ∀ t : MachineData, t.regs.rdi.toBitVec = y.a.pa → t.regs.rsi.toBitVec = y.a.q →
      InA.regs FA y.σ y.a t)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd4 + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : ROAcc y.a.R ∧ y.a.b.acc ∧ RdOK y.a.q (8 * y.a.qws.length))
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry (atInstall s ovlN) ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (h56 : ∀ (s' : MachineData) (cs : List CInfoH) (s0 σ' : RState) (x' : KImg T.V) (φ' : Nat)
        (rt' : BitVec 64),
      @blockConstantsF2 RState T.I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) cs.length s0 →
      KRep T.V (EnvV.pushAll cs y.fe) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' →
      y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      (∃ recs : List (BitVec 64), recs.length = cs.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < cs.length), CR x'.env recs[j] cs[j]) →
      ∃ (z : IArgs T Iota.BR) (ovl5 : BitVec 64) (P5 W5 : SepProp),
        (IAt T y x' φ' rt'
            (WRCells y.a.R ∗ (inWr T y ∗
              inOutL σ' y.a cs (afterCall (atInstall s ovlN) s').noMem y.rt rt'))
            s.regs.rsp.toBitVec F ⊢
          ((((afterCall (atInstall s ovlN) s').regs.r14.toBitVec + 536#64) ↦₆₄ ovl5) ∗ P5)) ∧
        Blk5Pre T Wbr nd5 (afterCall (atInstall s ovlN) s') z ovl5 P5 (W5 ∗ F) ∧
        (∀ (ra a' : Int64) (s'' : MachineData),
          ConLecheX86.Prove.Exit.GiveUpAt
            (callEntry (atBlockReads (afterCall (atInstall s ovlN) s') ovl5) ra).noMem a' s''.noMem →
          (s''.dmem ⊨ SepProp.anyHeap ∗ (W5 ∗ F)) → E a' s'') ∧
        (∀ (t : MachineData) (σ'' : RState) (x'' : KImg T.V) (φ'' : Nat) (rt'' : BitVec 64),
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
          E (Kraken.label! "cl_reject") t) ∧
        (∀ (c : MachineData) (σ'' : RState) (x'' : KImg T.V) (φ'' : Nat) (rt'' : BitVec 64),
          @recsReadF2 RState T.I z.fe z.a.cs z.σ = .ok (true, σ'') →
          KRep T.V z.fe x'' σ'' → IGeom T z.x x'' → KAcc T.V z.S z.B x'' → z.σ.store.Ext σ''.store →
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
          (c.dmem ⊨ IAt T z x'' φ'' rt'' (SepProp.emp ∗ ⌜rt'' = z.rt⌝)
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
              ipModel y6.a y6.fe (Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
                  (if y6.fe.ovl.isEmpty then 0 else 1) y6.σ) = .ok (E', σ₃) →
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
              E rav t))) :
    wpS ⸨prog|
      movq %rax, %rbp
      movq 536(%r14), %r12
      movq %rbx, %rdi
      movq %rbp, %rsi
      callq ib_install
      movq %r12, %rdi
      movq 536(%r14), %rsi
      subq %r12, %rsi
      movq %rax, %r12
      callq ib_block_reads
      testl %eax, %eax
      je cl_reject
      movq %rbx, %rdi
      movq %rbp, %rsi
      movq %r12, %rdx
      callq ib_install_prefix
      popq %r12
      popq %rbp
      popq %rbx
      ret⸩ Q E s (SepProp.Satisfies (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P)) := by
  subst hT
  refine tail4 _ hk hin y ovlN hrd536 hpa hq hblk hmem h14 h15 hregs hrep htop hlo hneed hroom hacc
    hracc hxacc harea hal hdf ?_ hend
  intro s' cs s0 σ' x' φ' rt' hbc hσ hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hrecs
  obtain ⟨z, ovl5, P5, W5, hcell, hp5, hend5, hrej5, h6⟩ :=
    h56 s' cs s0 σ' x' φ' rt' hbc hσ hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hrecs
  obtain ⟨hrd5, hj0, hn, hmem5, h145, h155, hrep5, htop5, hlo5, hneed5, hroom5, hw5, hacc5, hracc5,
    harea5, hal5, hdf5⟩ := hp5
  refine wpS_ent hcell ?_
  refine tail5 _ hk hbr z ovl5 hrd5 hj0 hn hmem5 h145 h155 hrep5 htop5 hlo5 hneed5 hroom5 hw5 hacc5
    hracc5 harea5 hal5 hdf5 ?_ hrej5 hend5
  intro c σ'' x'' φ'' rt'' hM2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2 d1 d2 d3 d4 d5 d6 d7 d8
    d9 d10 d11 d12 d13 d14 d15
  intro m hm
  obtain ⟨y6, r12v, rbpv, rbxv, rav, F6, hsat6, hp6, hend6, hfin6⟩ :=
    h6 { c with dmem := m } σ'' x'' φ'' rt'' hM2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 hm
  obtain ⟨hblk6, hrdsl, h146, h156, hregs6, hrep6, htop6, hlo6, hneed6, hroom6, hview6, hfresh6,
    hews6, hacc6, hracc6, hxacc6, harea6, hal6, hdf6, hslo6, hsfit6⟩ := hp6
  exact tail6 W K I hI hN hk hip y6 r12v rbpv rbxv rav hblk6 hrdsl h146 h156 hregs6 hrep6 htop6 hlo6
    hneed6 hroom6 hview6 hfresh6 hews6 hacc6 hracc6 hxacc6 harea6 hal6 hdf6 hslo6 hsfit6 hfin6 hend6
    m hsat6

end ConLecheX86.F2.Prove.F11.Blk
