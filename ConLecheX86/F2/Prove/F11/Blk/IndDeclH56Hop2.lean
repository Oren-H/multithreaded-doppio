import ConLecheX86.F2.Prove.F11.Blk.IndDeclT456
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
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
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

/-- **The ghost of `ib_install_prefix`**: call 5's frame (`S`, `B`, the view, the stack and room bounds) with
the image, fuel and room top call 5 hands back, and the install-prefix arguments `a6`. -/
def ghost6 (T : TierI) (z : IArgs T Iota.BR) (a6 : IpA) (x'' : KImg T.V) (σ'' : RState) (φ'' : Nat)
    (rt'' : BitVec 64) : IArgs T IpA :=
  { S := z.S, B := z.B, fe := z.fe, x := x'', σ := σ'', φ := φ'', lo := z.lo, lim := z.lim,
    rb := z.rb, rt := rt'', rl := z.rl, a := a6 }

/-- **HOP 2 OF `h56`**: `tail456`'s last conjunct, word for word. -/
theorem hop2_of (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {nd6 : Nat} {E : Int64 → MachineData → Prop} {s : MachineData} {F W5 : SepProp}
    (ovlN : BitVec 64) (s' : MachineData) (z : IArgs (envTier W K I hI hN) Iota.BR)
    (r12v rbpv rbxv : BitVec 64) (rav : Int64) (F6 : SepProp)
    {ts : List ProjTableH}
    {qv : BitVec 64} {qws : List (BitVec 64)}
    (rtIn : BitVec 64)
    (sh6 : ShA)
    (hfr5 : ∀ σ'' : RState,
      @recsReadF2 RState (envTier W K I hI hN).I z.fe z.a.cs z.σ = .ok (true, σ'') →
      z.σ.store.Ext σ''.store →
      ConLecheX86.Prove.Env.Block.Fresh σ''.store z.a.cs)
    (hpay : ∀ (m : Mem 64) (Q : SepProp), (m ⊨ W5 ∗ Q) →
      ∃ a6 : IpA,
        ((a6.b.bb, a6.b.bw) ∈ a6.R ∧
          (afterCall (atInstall s ovlN) s').regs.rax.toBitVec = a6.dl ∧
          DLAt a6.b a6.R a6.W a6.cs a6.tbs a6.fvs a6.dws ∧
          a6.b.top ≤ a6.b.bw.length ∧
          (∀ σ₂ : RState, z.σ.store.Ext σ₂.store →
            (∀ ciF2 ∈ a6.cs, CInfoLive σ₂.store ciF2) ∧
              (∀ tb ∈ a6.tbs.filterMap id, TabLive σ₂.store tb) ∧
                (∀ ciF2 ∈ a6.cs, RhsLive σ₂.store ciF2) ∧
                  ∀ fv ∈ a6.fvs, ConLecheX86.Prove.F7.FireLive σ₂.store fv) ∧
          z.fe = EnvV.pushAll a6.cs (EnvV.ofT a6.E a6.wk) ∧
          a6.cs = z.a.cs ∧ a6.tbs.filterMap id = ts ∧
          (a6.dl = rtIn ∧
            ∃ W' rws, a6.W = W' ++ [(qv, qws)] ∧
              WRLay (a6.dl + BitVec.ofNat 64 (8 * a6.dws.length)) W' rws ∧
              a6.dl.toNat + 8 * a6.dws.length + 8 * rws.length = z.rt.toNat) ∧
          a6.toShA = sh6 ∧
          (ROAcc a6.R ∧ a6.b.acc ∧ RdOK a6.dl (8 * a6.dws.length) ∧ WRAcc a6.W)) ∧
        (m ⊨ (WRCells a6.R ∗ ((a6.dl ↦₆₄* a6.dws) ∗ WRCells a6.W)) ∗ Q))
    (hF : F ⊢ slotsAt (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec r12v rbpv rbxv rav ∗ F6)
    (hews : (z.x.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32)
    (hrdsl : RdOK (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec 32)
    (h14z : (afterCall (atInstall s ovlN) s').regs.r14.toBitVec = z.S)
    (h15z : (afterCall (atInstall s ovlN) s').regs.r15.toBitVec = z.B)
    (htopφ : z.φ ≤ fuelTop)
    (hlo : z.lo.toNat + cStackSlack ≤ z.lim.toNat)
    (hneed : z.lo.toNat + nd6 + 8 ≤ (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec.toNat)
    (hracc : ∀ rt'' : BitVec 64, z.rt.toNat ≤ rt''.toNat → IbRoomAcc z.S rt'' z.rl)
    (harea : StackArea z.lo ((afterCall (atInstall s ovlN) s').regs.rsp.toBitVec - 8#64))
    (hal : (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec.toNat % 16 = 0)
    (hslo : z.lo.toNat ≤ (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec.toNat)
    (hsfit : (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec.toNat + 24 < 2 ^ 64)
    (hgive : ∀ (c : MachineData),
      c.regs.r14 = (afterCall (atInstall s ovlN) s').regs.r14 →
      c.regs.r15 = (afterCall (atInstall s ovlN) s').regs.r15 →
      Kept (afterCall (atInstall s ovlN) s') c →
      ∀ (ra a' : Int64) (s'' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry c ra).noMem a' s''.noMem →
      (s''.dmem ⊨ SepProp.anyHeap ∗ (slots6 c r12v rbpv rbxv rav ∗ F6)) → E a' s'')
    (hfin : ∀ (c : MachineData),
      c.regs.rsp = (afterCall (atInstall s ovlN) s').regs.rsp →
      c.regs.r13 = (afterCall (atInstall s ovlN) s').regs.r13 →
      c.regs.r14 = (afterCall (atInstall s ovlN) s').regs.r14 →
      c.regs.r15 = (afterCall (atInstall s ovlN) s').regs.r15 →
      Kept (afterCall (atInstall s ovlN) s') c →
      ∀ (a6 : IpA) (σ'' : RState) (x'' : KImg (envTier W K I hI hN).V) (φ'' : Nat) (rt'' : BitVec 64)
        (t : MachineData) (E' : EnvT) (σ₃ : RState) (x₃ : KImg (envTier W K I hI hN).V) (φ₃ : Nat) (rt₃ : BitVec 64),
      @recsReadF2 RState (envTier W K I hI hN).I z.fe z.a.cs z.σ = .ok (true, σ'') →
      IGeom (envTier W K I hI hN) z.x x'' →
      z.σ.store.Ext σ''.store →
      φ'' ≤ z.φ → ConLecheX86.F2.Prove.F7.KPadsKept z.σ.store σ''.store z.x.img x''.img →
      z.rt.toNat ≤ rt''.toNat →
      rt'' = z.rt →
      z.fe = EnvV.pushAll a6.cs (EnvV.ofT a6.E a6.wk) →
      a6.cs = z.a.cs →
      a6.tbs.filterMap id = ts →
      (a6.dl = rtIn ∧
        ∃ W' rws, a6.W = W' ++ [(qv, qws)] ∧
          WRLay (a6.dl + BitVec.ofNat 64 (8 * a6.dws.length)) W' rws ∧
          a6.dl.toNat + 8 * a6.dws.length + 8 * rws.length = z.rt.toNat) →
      a6.toShA = sh6 →
      ipModel (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').a (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').fe
          (Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
            (if (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').fe.ovl.isEmpty then 0 else 1)
            (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').σ) = .ok (E', σ₃) →
      KRep (envTier W K I hI hN).V (EnvV.ofT E' (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').a.wk) x₃ σ₃ →
      IGeom (envTier W K I hI hN) (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').x x₃ →
      KAcc (envTier W K I hI hN).V (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').S (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').B x₃ →
      (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').σ.store.Ext σ₃.store →
      φ₃ ≤ (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').φ →
      ConLecheX86.F2.Prove.F7.KPadsKept (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').σ.store σ₃.store
        (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').x.img x₃.img →
      (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').rt.toNat ≤ rt₃.toNat →
      IbRoomOK (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').rb rt₃ (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').rl →
      ipFireOut W K I hI hN (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'') x₃ →
      t.regs.r12.toBitVec = r12v → t.regs.rbp.toBitVec = rbpv → t.regs.rbx.toBitVec = rbxv →
      t.regs.rsp.toBitVec = c.regs.rsp.toBitVec + 32#64 →
      t.regs.r13 = c.regs.r13 → t.regs.r14 = c.regs.r14 → t.regs.r15 = c.regs.r15 →
      t.df = false →
      X86WP.Mech.keptC 0 = 0 → X86WP.Mech.keptC 1 = 0 → X86WP.Mech.keptC 2 = 0 →
      X86WP.Mech.keptC 3 = 0 →
      (t.dmem ⊨ ((c.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec) ∗
        IAt (envTier W K I hI hN) (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'') x₃ φ₃ rt₃
          (WRCells (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').a.R ∗ ipWr (envTier W K I hI hN) (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'') ∗
            ⌜rt₃ = (ghost6 (envTier W K I hI hN) z a6 x'' σ'' φ'' rt'').rt⌝)
          (c.regs.rsp.toBitVec + 24#64) F6) →
      E rav t) :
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
            (x₃ : KImg (envTier W K I hI hN).V) (φ₃ : Nat) (rt₃ : BitVec 64),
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
          E rav t) := by
  intro c σ'' x'' φ'' rt'' hM2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2 d1 d2 d3 d4 d5 d6 d7 d8
    d9 d10 d11 d12 d13 d14 d15 hm
  have hrsp : c.regs.rsp.toBitVec = (afterCall (atInstall s ovlN) s').regs.rsp.toBitVec := by rw [d6]
  have hrteq : rt'' = z.rt := by
    obtain ⟨hh0, hh, -⟩ := id hm
    simp only [IAt] at hh
    obtain ⟨p1, q1, -, -, -, hh⟩ := hh
    obtain ⟨p2, q2, -, -, -, hh⟩ := hh
    obtain ⟨p3, q3, -, -, -, hh⟩ := hh
    obtain ⟨p4, q4, -, -, hxc, -⟩ := hh
    obtain ⟨p5, q5, -, -, -, hpure⟩ := hxc
    exact hpure.2
  have hdrop : (⌜rt'' = z.rt⌝ : SepProp) ⊢ (SepProp.emp : SepProp) :=
    entails_trans (Entails.of_eq (sepConj_emp _).symm) (pure_elim (fun _ => entails_refl _))
  have hm1 : c.dmem ⊨ W5 ∗ (KCells (envTier W K I hI hN).V z.S z.B x'' ∗ KnotWords z.S z.lim φ'' false ∗
      IbRoom z.S z.rb rt'' z.rl ∗ (SepProp.emp ∗ ⌜rt'' = z.rt⌝) ∗
      memRegion z.lo ((afterCall (atInstall s ovlN) s').regs.rsp.toBitVec.toNat - z.lo.toNat) ∗ F) := by
    refine SepProp.Satisfies.mono ?_ hm
    simp only [IAt]
    xent
  obtain ⟨a6, ⟨hblk6, hdl, hdlat, htopb, hlive, hview, hcseq, htseq, hspan, hsh, hxacc⟩, hm2⟩ :=
    hpay _ _ hm1
  refine ⟨ghost6 _ z a6 x'' σ'' φ'' rt'', r12v, rbpv, rbxv, rav, F6, ?_, ?_,
    hgive c d9 d10 ⟨d11, d12, d13, d14⟩,
    fun t E' σ₃ x₃ φ₃ rt₃ =>
      hfin c d6 d8 d9 d10 ⟨d11, d12, d13, d14⟩ a6 σ'' x'' φ'' rt'' t E' σ₃ x₃ φ₃ rt₃ hM2
        hgeo2 hext2 hφ2 hext2_pk hrt2 hrteq hview hcseq htseq hspan hsh⟩
  ·
    refine SepProp.Satisfies.mono ?_ hm2
    simp only [IAt, ipWr, ghost6, slots6, hrsp, emp_sepConj]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono hdrop (sepConj_mono_right hF)))))) ?_
    xent
  · refine ⟨hblk6, ?_, ?_, ?_, ?_, hrep2, ?_, hlo, ?_, hroom2, hview, hcseq ▸ (hfr5 σ'' hM2 hext2), ?_,
      hacc2, hracc rt'' hrt2, hxacc, ?_, ?_, d15, ?_, ?_⟩
    · show RdOK c.regs.rsp.toBitVec 32
      rw [hrsp]; exact hrdsl
    · show c.regs.r14.toBitVec = z.S
      rw [d9]; exact h14z
    · show c.regs.r15.toBitVec = z.B
      rw [d10]; exact h15z
    ·
      refine ⟨?_, hdlat, htopb, (hlive σ'' hext2).1, (hlive σ'' hext2).2.1, (hlive σ'' hext2).2.2.1,
        (hlive σ'' hext2).2.2.2⟩
      show (callEntry c 0).noMem.regs.rdx.toBitVec = a6.dl
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [d3]; exact hdl
    · exact Nat.le_trans hφ2 htopφ
    · show z.lo.toNat + nd6 + 8 ≤ c.regs.rsp.toBitVec.toNat
      rw [hrsp]; exact hneed
    · show ((x'' : ConLecheX86.F2.Prove.F7.KImg _).env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32
      rw [henv2]; exact hews
    · show StackArea z.lo (c.regs.rsp.toBitVec - 8#64)
      rw [hrsp]; exact harea
    · show c.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hrsp]; exact hal
    · show z.lo.toNat ≤ c.regs.rsp.toBitVec.toNat
      rw [hrsp]; exact hslo
    · show c.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64
      rw [hrsp]; exact hsfit

end ConLecheX86.F2.Prove.F11.Blk
