import ConLecheX86.F2.Prove.F11.Blk.IndDeclRet224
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
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

theorem instGhost_regs (T : TierI) {QV : Drv.TablesView} {BK : Drv.BlockRel} {FA : Drv.FlagsView}
    {PS : Drv.PassShapeB} {CR : T.V.Env → BitVec 64 → CInfoH → Prop} (G : IndGlue T QV BK FA PS CR)
    (z : IArgs T Drv.CbA) (qa : BitVec 64) (qws : List (BitVec 64)) (Q : List ProjTableH)
    (x : KImg T.V) (σ : RState) (φ : Nat) (rt : BitVec 64)
    (hTQ : Tbl.TQAt z.a.pa z.a.p Q qa qws)
    (hsin : G2.ShapeIn z.a.R z.a.b z.a.pa z.a.p)
    (hsl : G2.ShapeLive σ.store z.a.p)
    (hdr mw cw rw : List (BitVec 64))
    (lv : Handle) (block : List CInfoH)
    (hgs : Dgen.GShape z.a.R z.a.b z.a.pa z.a.p lv block hdr mw cw rw)
    (hrsf : RsFields z.a.b z.a.p rw)
    (hrst : RsTgt z.a.p rw)
    (htop : z.a.b.top ≤ z.a.b.bw.length)
    (hcv : ∀ rc ∈ z.a.p.recs, G2.CVLiveN σ.store rc.cvR)
    (hFA : FA z.a.R z.a.pa z.a.p)
    (hrn : ∀ rc ∈ z.a.p.recs, ∀ rl ∈ rc.rules, IsNameN σ.store rl.ctor)
    (hlp : ∀ ms ∈ z.a.p.members, ms.cvT.levelParams = z.a.p.lps)
    (hrhs : ∀ rc ∈ z.a.p.recs, ∀ rl ∈ rc.rules, LiveE σ.store rl.rhs) :
    ∀ t : MachineData, t.regs.rdi.toBitVec = (instGhost T z qa qws Q x σ φ rt).a.pa →
      t.regs.rsi.toBitVec = (instGhost T z qa qws Q x σ φ rt).a.q →
      InA.regs FA (instGhost T z qa qws Q x σ φ rt).σ (instGhost T z qa qws Q x σ φ rt).a t :=
  fun t hrdi hrsi =>
    G.inst z.a.R z.a.b σ t z.a.pa qa z.a.p Q qws hdr mw cw rw z.a.mode lv block
      hgs hrsf hrst htop hcv hTQ hsl hFA hrn hlp hrhs hrdi hrsi

/-- **A readable span inside the room**: the table words are readable because the whole room is writable. -/
theorem qws_rd {rb rl qa : BitVec 64} {n : Nat} (hw : WrOK rb (rl.toNat - rb.toNat))
    (h1 : rb.toNat ≤ qa.toNat) (h2 : qa.toNat + n ≤ rl.toNat) : RdOK qa n :=
  RdOK.within_wr hw (by
    have := qa.isLt
    have := rb.isLt
    rw [BitVec.toNat_sub]
    omega)

theorem instGhost_xacc (T : TierI) (z : IArgs T Drv.CbA) (qa : BitVec 64) (qws : List (BitVec 64))
    (Q : List ProjTableH) (x : KImg T.V) (σ : RState) (φ : Nat) (rt : BitVec 64)
    {wa wb q1 q2 : BitVec 64}
    (hR : ROAcc z.a.R) (hb : z.a.b.acc)
    (hw : WrOK wa (wb.toNat - wa.toNat))
    (hq : q1.toNat ≤ qa.toNat ∧ qa.toNat + 8 * qws.length ≤ q2.toNat)
    (hrb1 : wa.toNat ≤ q1.toNat) (h2rl : q2.toNat ≤ wb.toNat) :
    ROAcc (instGhost T z qa qws Q x σ φ rt).a.R ∧ (instGhost T z qa qws Q x σ φ rt).a.b.acc ∧
      RdOK (instGhost T z qa qws Q x σ φ rt).a.q
        (8 * (instGhost T z qa qws Q x σ φ rt).a.qws.length) :=
  ⟨hR, hb, qws_rd hw (Nat.le_trans hrb1 hq.1) (Nat.le_trans hq.2 h2rl)⟩

/-! ## The bundle at the return of call 3 -/

end ConLecheX86.F2.Prove.F11.Blk
