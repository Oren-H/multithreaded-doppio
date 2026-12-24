import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassFreeze
import ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel
import ConLecheX86.Prove.F11.Drv.PassFreezeMs
import ConLecheX86.F2.Prove.F11.G4.P4BlockModel
import ConLecheX86.Prove.F11.G4.CbcOutFill
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)
variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

theorem pass_run (a : IArgs T PassA) {fe1 : EnvV} {p1 : BlockShape} {σ1 σ2 σ3 σ4 σ5 σ6 σ7 : RState}
    {ctx : NestCtx} {holes : List Handle} {rd : ClassRead} {ms : List TargetMajor}
    {outs : List (List (List NestFieldKind × Handle))} {ns ns' : NestState} {seeds : List (NestKey × Nat)}
    (h1 : @checkBlockIndsF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok ((fe1, p1), σ1))
    (h2 : @checkBlockCtorsF2 RState T.I a.a.mode fe1 fe1 p1 p1.members σ1 = .ok ((), σ2))
    (h3 : @blockNestCtxMkF2 RState T.I p1 σ2 = .ok ((ctx, holes), σ3))
    (h4 : @checkBlockClassesF2 RState T.I a.a.mode fe1 p1 ctx.params σ3 = .ok ((rd, ms), σ4))
    (h5 : @ConLecheX86.F2.Prove.F11.NestN.Nctx.posTail RState T.I a.a.mode fe1 ctx holes p1 σ4 = .ok ((outs, ns), σ5))
    (h6 : @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6))
    (h7 : @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', σ7)) :
    @checkBlockPassOnceF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok (passQ fe1 p1 outs ctx rd ms ns', σ7) := by
  have h5' : @ConLecheX86.F2.Prove.F11.Drv.posAt RState T.I a.a.mode fe1 p1 ctx holes σ4 = .ok ((outs, ns), σ5) := h5
  exact @ConLecheX86.F2.Prove.F11.Drv.PassModel.pass_run RState T.I a.a.mode a.fe a.a.p a.a.isRec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h1 h2 h3 h4 h5' h6 h7

/-- **What the tail's callees ask of the store** (`TailStore`) at the pass's answer. -/
theorem pass_tailStore (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t s : MachineData) (g : KS T)
    {fe1 : EnvV} {p1 : BlockShape} {σ1 σ2 σ3 σ4 σ5 σ6 : RState} {r1 : BitVec 64} {hdr0 hdr1 : List (BitVec 64)}
    {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {rt2 rt3 : BitVec 64} {x : G4.P4.CbA} {rd : ClassRead}
    {ms : List TargetMajor} {outs : List (List (List NestFieldKind × Handle))} {ns ns' : NestState}
    {O Q rt4 : BitVec 64} {seeds : List (NestKey × Nat)} {cw : List (BitVec 64)}
    (hrc : RegC T FA nd a t s) (hok : ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g) (hF4 : F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3)
    (hcls : ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms) (hpos : PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q)
    (hcs : @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6))
    (hns : @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', g.σ))
    (hx5 : σ5.store.Ext g.σ.store) (hlive : G2.ShapeLive g.σ.store p1) :
    TailStore g.σ.store (passQ fe1 p1 outs ctx rd ms ns') := by
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  have hx45 : σ4.store.Ext σ5.store := hpos.2.2.2.1
  have hwf : g.σ.store.WF := hok.1.1.wf
  refine ⟨fun M hM => ?_, ?_, fun rc hrc' => ?_⟩
  · obtain ⟨w, hw⟩ := (hcls.2.2.2.2.2.2.2.2.2.2 M hM).2.1
    exact ⟨w, ConLecheX86.Prove.Env.node_ext (ConLecheX86.Model.Store.Ext.trans hx45 hx5) hw⟩
  · have hl := hlive.2.1
    show (g.σ.store.decodeL p1.resSort).isSome
    cases hv : g.σ.store.viewL? p1.resSort with
    | none =>
      have h' : (g.σ.store.viewL? p1.resSort).isSome := hl
      rw [hv] at h'; exact absurd h' (by decide)
    | some w => exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv
  · obtain ⟨hI1, -⟩ := hF4.1
    obtain ⟨sR, bP, hp1⟩ := @ConLecheX86.F2.Prove.F11.Drv.PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ hI1
    have hrc0 : rc ∈ a.a.p.recs := by
      have : (passQ fe1 p1 outs ctx rd ms ns').p.recs = p1.recs := rfl
      rw [this, hp1] at hrc'; exact hrc'
    have h := hargs.1.2.2.1.2.1.1.2 rc hrc0
    exact ⟨LiveE.ext hok.2.2.2.1 h.1, fun r hr => LiveE.ext hok.2.2.2.1 (h.2 r hr)⟩

theorem pass_params (FA : FlagsView) (a : IArgs T PassA) (g : KS T)
    {fe1 : EnvV} {p1 : BlockShape} {σ1 σ2 σ3 σ4 σ5 : RState} {r1 : BitVec 64} {hdr0 hdr1 : List (BitVec 64)}
    {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {rt2 rt3 : BitVec 64} {x : G4.P4.CbA} {rd : ClassRead}
    {ms : List TargetMajor} {outs : List (List (List NestFieldKind × Handle))} {ns : NestState}
    {O Q rt4 : BitVec 64} {cw : List (BitVec 64)}
    (hF4 : F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3)
    (hcls : ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms) (hpos : PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q)
    (hx5 : σ5.store.Ext g.σ.store) :
    ∀ h ∈ ctx.params, LiveE g.σ.store h := fun h hh =>
  LiveE.ext (ConLecheX86.Model.Store.Ext.trans hcls.2.2.2.2.2.2.2.2.1
    (ConLecheX86.Model.Store.Ext.trans hpos.2.2.2.1 hx5))
    (hF4.2.2.1.2.2.2.2.2.2.1 h hh)

def PassSizeQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    ∀ c ∈ rd.recCls, ∀ M, ms[c]? = some M → p1.nP + rd.slots.length + M.nIdx + 1 < 2 ^ 32

def PassCtorSizeQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    (∀ m ∈ p1.members, ∀ c ∈ m.ctors, p1.nP + rd.slots.length + 2 * c.2 < 2 ^ 32) ∧
      ∀ M ∈ ms, ∀ c ∈ M.ctors, p1.nP + rd.slots.length + 2 * c.2 < 2 ^ 32

theorem pass_paramLvls {a : IArgs T PassA} {fe1 : EnvV} {p1 : BlockShape} {σ3 σ4 σ5 : RState} {g : KS T}
    {r1 : BitVec 64} {hdr1 : List (BitVec 64)} {ctx : NestCtx} {cw : List (BitVec 64)} {x : G4.P4.CbA}
    {rd : ClassRead} {ms : List TargetMajor} (hcls : ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms)
    (hx45 : σ4.store.Ext σ5.store) (hx5 : σ5.store.Ext g.σ.store) : G4T.ParamLvlsAt g.σ.store p1.lps x.lv := by
  obtain ⟨-, hxp, -, -, -, -, -, ⟨s', hreg⟩, hx34, -⟩ := hcls
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨us, hl, hq, hv⟩, -⟩ := hreg
  have hx : σ3.store.Ext g.σ.store :=
    ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hx34 hx45) hx5
  rw [← hxp]
  exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩

def PassPieces (E0 : ConLecheX86.Prove.Env.EnvImg) (pp r1 rdw C Lt : BitVec 64) (hdr1 : List (BitVec 64)) (ctx : NestCtx) (holes : List Handle)
    (cw : List (BitVec 64)) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData)
    (rt3 rt4 rt5 : BitVec 64) (outs : List (List (List NestFieldKind × Handle))) (ns' : NestState)
    (as : List (BitVec 64)) : SepProp :=
  (pp ↦₆₄* [r1, rdw, cw.getD 4 0#64, Lt, BitVec.ofNat 64 ns'.ctorNfs.size,
      BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs), C]) ∗
    ROCells [(r1, hdr1)] ∗ NctxBody C ctx holes cw ∗ G4.P4.cbcOutE E0 x (rd, ms) s5 rt3 rt4 ∗
    RoomBytes rt4 (rt5.toNat - rt4.toNat) ∗ ((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs)) ∗
    Nest.NsCells C ns' ∗ (Lt ↦₆₄* as) ∗ nfsCellsRO as ns'.ctorNfs.toList ∗ anyHeap

/-- **The pieces with the spent room's spans** (`Reg10`'s `Sp`, `SpQ`): the room before the NCTX `[r0, C)`, after
its 128 bytes `[C + 128, rt3)`, and the two seeds calls' `[rt5, Lt)`, beside `PassPieces`. -/
def PassPiecesR (E0 : ConLecheX86.Prove.Env.EnvImg) (r0 pp r1 rdw C Lt : BitVec 64) (hdr1 : List (BitVec 64)) (ctx : NestCtx) (holes : List Handle)
    (cw : List (BitVec 64)) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData)
    (rt3 rt4 rt5 : BitVec 64) (outs : List (List (List NestFieldKind × Handle))) (ns' : NestState)
    (as : List (BitVec 64)) : SepProp :=
  (PassRoom.RoomSpan r0 C ∗ PassRoom.RoomSpan (C + 128#64) rt3 ∗ PassRoom.RoomSpan rt5 Lt) ∗
    PassPieces E0 pp r1 rdw C Lt hdr1 ctx holes cw x rd ms s5 rt3 rt4 rt5 outs ns' as

theorem pass_freeze (FA : FlagsView) (hFA : FACopy FA) (nd : Nat) (a : IArgs T PassA) (t s : MachineData) (g : KS T)
    {fe1 : EnvV} {p1 : BlockShape} {σ1 σ2 σ3 σ4 σ5 σ6 : RState} {r1 : BitVec 64} {hdr0 hdr1 : List (BitVec 64)}
    {C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {rt2 rt3 : BitVec 64} {x : G4.P4.CbA} {rd : ClassRead}
    {ms : List TargetMajor} {s5 : MachineData} {rt4 : BitVec 64}
    {outs : List (List (List NestFieldKind × Handle))} {ns ns' : NestState} {O Q : BitVec 64}
    {seeds : List (NestKey × Nat)} {Lt : BitVec 64} {as : List (BitVec 64)} {pp : BitVec 64}
    {cw : List (BitVec 64)} {E0 Ex : ConLecheX86.Prove.Env.EnvImg}
    (hrc : RegC T FA nd a t s) (hok : ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g) (hF4 : F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3)
    (hcls : ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms) (hpos : PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q)
    (hcs : @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6))
    (hkl : ∀ sd ∈ seeds, NestN.KeyLive σ6.store sd.1)
    (hns : @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', g.σ)) (hroomN : Nest.NsRoomOK ns' Lt)
    (hQL : Q.toNat ≤ Lt.toNat)
    (hrtL : a.rt.toNat ≤ Lt.toNat) (hasl : as.length = ns'.ctorNfs.size) (hpp : pp.toNat = Lt.toNat + 8 * as.length)
    (hgrt : g.rt.toNat = pp.toNat + 56) (hlive : G2.ShapeLive g.σ.store p1) (hcwP : NctxP C ctx holes cw)
    (hszQ : ∀ c ∈ rd.recCls, ∀ M, ms[c]? = some M → p1.nP + rd.slots.length + M.nIdx + 1 < 2 ^ 32)
    (hczQ : (∀ m ∈ p1.members, ∀ c ∈ m.ctors, p1.nP + rd.slots.length + 2 * c.2 < 2 ^ 32) ∧
      ∀ M ∈ ms, ∀ c ∈ M.ctors, p1.nP + rd.slots.length + 2 * c.2 < 2 ^ 32)
    (hEx : Nest.EnvPfxKeep E0 Ex) (hplv : G4T.ParamLvlsAt g.σ.store p1.lps x.lv) :
    ∀ {m : Mem 64} {F : SepProp},
      m ⊨ PassPiecesR E0 a.rt pp r1 s5.regs.rax.toBitVec C Lt hdr1 ctx holes cw x rd ms s5 rt3 rt4 Q outs ns' as ∗ F →
      m ⊨ anyHeap ∗ (PassRecG FA Ex g.σ.store a.a.R a.a.b a.a.block pp (passQ fe1 p1 outs ctx rd ms ns') a.rt g.rt ∗ F) := by
  intro m F hm
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, ⟨-, hPS⟩, -, -, -, -, hroom0⟩, -, hrbS, -⟩ := id hargs
  have hsize : a.rl.toNat - a.rb.toNat ≤ 2 ^ 30 := hrbS
  obtain ⟨-, hra, -, -⟩ := id hacc
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  obtain ⟨-, -, -, -, -, -, -, hroomg⟩ := id hok
  obtain ⟨⟨hI1, hrtr1, hacc1, hin0, hl0, hcopy, hcoh, hshR, hfaR⟩, hctors, hnctx, hrt2, -⟩ := id hF4
  obtain ⟨hbn, hrtC, hC128, -, -, -, -, -, hnk, -⟩ := id hnctx
  obtain ⟨hcwl, -, -, hparl, -, -, -, -, -, -, -, -, hCr⟩ := id hcwP
  obtain ⟨hxm, hxp, hxpA, hxhdr, hxpar, hxL, ⟨hdrG, cwG, hG⟩, -, -, hrun, -⟩ := id hcls
  obtain ⟨-, hrt45, hart4, -, -⟩ := id hpos
  obtain ⟨sR, bP, hp1⟩ := @ConLecheX86.F2.Prove.F11.Drv.PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ hI1
  have hnc := @ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel.nestCtx_of_run RState T.I _ _ _ _ _ hbn
  have hcf := @ConLecheX86.F2.Prove.F11.G4.P4.BlockModel.checkBlockClasses_facts RState T.I _ _ _ _ _ _ _ hrun
  have hcf2 := @ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel.classes_facts RState T.I _ _ _ _ _ _ _ _ hrun
  have ep : { a.a.p with resSort := p1.resSort, isProp := p1.isProp } = p1 := by subst hp1; rfl
  obtain ⟨hnP, hnames, -⟩ := hnc
  delta PassPiecesR PassPieces NctxBody G4.P4.cbcOutE at hm
  simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨RD, hm⟩ := sat_exists hm
  obtain ⟨q1, hm⟩ := sat_exists hm
  obtain ⟨K, hm⟩ := sat_exists hm
  obtain ⟨q2, hm⟩ := sat_exists hm
  obtain ⟨O', hm⟩ := sat_exists hm
  obtain ⟨keys, hm⟩ := sat_exists hm
  obtain ⟨kw, hm⟩ := sat_exists hm
  obtain ⟨tms, hm⟩ := sat_exists hm
  simp only [sepConj_pure_left_comm] at hm
  obtain ⟨hpure, hm⟩ := sat_pure_front' hm
  obtain ⟨hRD, -, hrt3, hRq, hq1K, hK, hq2O, hki, -, -, -, htl, hml, hOe⟩ := id hpure
  try dsimp only at hm hml hki
  rw [hRD] at hm
  have hrl : g.rt.toNat ≤ a.rl.toNat := hroomg.le2
  have hlo : a.rt.toNat ≤ RD.toNat := by lia
  have hq : q1.toNat ≤ a.rl.toNat := by lia
  have hlo' : a.rt.toNat ≤ O'.toNat := by lia
  have hhi : rt4.toNat ≤ a.rl.toNat := by lia
  have hrdT : RdOK Lt (8 * as.length) := rdok_room hwr hrtL (by lia)
  have hlT : as.length = ns'.ctorNfs.toList.length := by rw [Array.length_toList]; exact hasl
  have hrt3l := rt3.isLt
  have hppl := pp.isLt
  have e88 : (C + 88#64).toNat = C.toNat + 88 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e120 : (C + 120#64).toNat = C.toNat + 120 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e128 : (C + 128#64).toNat = C.toNat + 128 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hm2 : m ⊨ (pp ↦₆₄* [r1, RD, cw.getD 4 0#64, Lt, BitVec.ofNat 64 ns'.ctorNfs.size,
        BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs), C]) ∗
      ((ROCells [(r1, hdr1)] ∗ (HsRO (cw.getD 4 0#64) ctx.params ∗
        (((Lt ↦₆₄* as) ∗ nfsCellsRO as ns'.ctorNfs.toList) ∗
        ((Dread.readOut RD (some rd) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O')) ∗
        ((pointsToWords64 O' tms.flatten ∗
          G4.P4.majSegs (x.mj E0 K keys kw O') ms tms (O' + BitVec.ofNat 64 (64 * keys.length)) rt4) ∗
        (memRegion rt3 (RD.toNat - rt3.toNat) ∗ memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
          G4.P4.keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗
          memRegion q2 (O'.toNat - q2.toNat))))))) ∗
      (((PassRoom.RoomSpan a.rt C ∗ ((C ↦₆₄ᵣ* cw) ∗ (Nest.NsCells C ns' ∗
          (((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs)) ∗
          (PassRoom.RoomSpan (C + 128#64) rt3 ∗ (RoomBytes rt4 (Q.toNat - rt4.toNat) ∗
            PassRoom.RoomSpan Q Lt)))))) ∗
        (HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
          Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗
          HsRO (cw.getD 9 0#64) holes ∗ anyHeap)) ∗ F)) := by
    xsep hm
  have hm2' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (entails_anyHeap _))))) hm2
  have hfillT : (Lt ↦₆₄* as) ⊢ RoomBytes Lt (pp.toNat - Lt.toNat) := by
    rw [show pp.toNat - Lt.toNat = 8 * as.length by lia]
    exact entails_trans (G4.CbcFill.ws64_owned as Lt (by lia)) (memRegion_entails_roomBytes _ _)
  have hFT := ((PassRoom.freezes_room (NestSt.Freezes.words64 Lt as) hfillT).sepConj
      (NestSt.Freezes.of_roPlain (NestSt.RO.nfsCellsRO as ns'.ctorNfs.toList))).mono
    (entails_trans G4.CbcFill.rearr (sepConj_mono_left (PassFreeze.table_chunks hrdT hlT)))
  have hFj : NestSt.Freezes (memRegion rt3 (RD.toNat - rt3.toNat) ∗ memRegion q1 (K.toNat - q1.toNat) ∗
      (K ↦₆₄* kw) ∗ G4.P4.keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗
      memRegion q2 (O'.toNat - q2.toNat)) anyHeap :=
    ((PassFreeze.frz_memRegion _ _).sepConj ((PassFreeze.frz_memRegion _ _).sepConj
      (((NestSt.Freezes.words64 K kw).mono (entails_anyHeap _)).sepConj
        ((NestSt.Freezes.of_entails (G4.CbcFill.keySegs_span _ _ _ _)
          ((NestSt.Freezes.pure _).sepConj (PassFreeze.frz_memRegion _ _))).sepConj
          (PassFreeze.frz_memRegion _ _))))).mono (entails_anyHeap _)
  have hAc : (Dread.readOut RD (some rd) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O')) ∗
      ((pointsToWords64 O' tms.flatten ∗
        G4.P4.majSegs (x.mj E0 K keys kw O') ms tms (O' + BitVec.ofNat 64 (64 * keys.length)) rt4) ∗
      (memRegion rt3 (RD.toNat - rt3.toNat) ∗ memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
        G4.P4.keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗
        memRegion q2 (O'.toNat - q2.toNat))) ⊢ RoomBytes rt3 (rt4.toNat - rt3.toNat) := by
    refine entails_trans ?_ (entails_trans (G4.P4.cbcOutE_cbcOut E0 x (rd, ms) s5 rt3 rt4)
      (G4.CbcFill.cbcOut_fill x (rd, ms) s5 rt3 rt4))
    exact fun h hh => ⟨RD, q1, K, q2, O', keys, kw, tms,
        (entails_trans (Entails.of_eq (by ac_rfl) :
          _ ⊢ memRegion rt3 (RD.toNat - rt3.toNat) ∗ Dread.readOut RD (some rd) (RD + 32#64) q1 ∗
            ((RD + 24#64) ↦₆₄ O') ∗ memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
            G4.P4.keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗
            memRegion q2 (O'.toNat - q2.toNat) ∗ pointsToWords64 O' tms.flatten ∗
            G4.P4.majSegs (x.mj E0 K keys kw O') ms tms (O' + BitVec.ofNat 64 (64 * keys.length)) rt4)
          (pure_intro hpure)) h hh⟩
  have hFAc := PassRoom.freezes_room ((PassFreeze.rd_freeze (O := O') (rd := rd) hwr hlo hq hRq).sepConj
    ((PassFreeze.ms_freeze (x.mj E0 K keys kw O') a.a.b hwr hlo' hhi hOe htl hml).sepConj hFj)) hAc
  have hFz := ((NestSt.Freezes.of_roPlain (PassFreeze.roPlain_ROCells [(r1, hdr1)])).sepConj
      ((NestSt.Freezes.of_roPlain (NestSt.RO.hsRO (cw.getD 4 0#64) ctx.params)).sepConj (hFT.sepConj hFAc))).mono
    (entails_trans (regroupF _ _ _ _ _ _ _) (sepConj_mono_left (sepConj_mono_left
      (entails_trans (sepConj_mono (PassFreeze.chunksRO hacc1) (sepConj_mono_left (PassFreeze.hsRO_chunks _ _)))
        (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right PassFreeze.Chunks.join)))
          (entails_trans (sepConj_mono_right (sepConj_mono_right PassFreeze.Chunks.join))
            (entails_trans (sepConj_mono_right PassFreeze.Chunks.join) PassFreeze.Chunks.join)))))))
  have hm3 := NestSt.Freezes.sat_mid hFz hm2'
  simp only [PassFreeze.Chunks, sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right] at hm3
  obtain ⟨Rc, hm3⟩ := sat_exists hm3
  obtain ⟨Rc32, hm3⟩ := sat_exists hm3
  simp only [sepConj_pure_left_comm] at hm3
  obtain ⟨⟨hRc, hRc32, hΦ⟩, hm3⟩ := sat_pure_front' hm3
  obtain ⟨hsub1, hU, hTbl, ⟨rdw0, hrwIn, hrwl, hrwlo, hrwhi, hSl, hRcl, hrw3⟩, hMS⟩ :=
    hΦ (Rc ++ a.a.R) Rc32 (PassFreeze.Sub.refl_append Rc a.a.R) (fun _ h => h)
  have hin1 : InRO (Rc ++ a.a.R) r1 hdr1 :=
    ⟨(r1, hdr1), hsub1 _ (List.mem_singleton_self _), 0, by simp, by simp, by simp⟩
  have huniq : ∀ h, InRO a.a.R a.a.pa h → h.length = 9 → h = hdr0 := fun h hh hl =>
    hcoh _ _ _ hh hin0 (by rw [hl, hl0])
  have hShR : ShapeRd (Rc ++ a.a.R) a.a.b r1 p1 := by
    rw [← ep]; exact PassFreeze.shapeRd_copy (PassFreeze.sub_append Rc a.a.R) hPS.1.1.1 huniq hin1 hcopy
  have hFAn : FA (Rc ++ a.a.R) r1 p1 := by
    rw [← ep]
    exact hFA a.a.R (Rc ++ a.a.R) a.a.b a.a.pa r1 a.a.p hdr0 hdr1 p1.resSort p1.isProp
      (PassFreeze.sub_append Rc a.a.R) hcoh hPS.1.1.1 hin0 hl0 hin1 hcopy.1 hcopy.2.1 hcopy.2.2.1 hcopy.2.2.2.1
      hcopy.2.2.2.2.1 hcopy.2.2.2.2.2.1 hcopy.2.2.2.2.2.2 hPS.2.1
  have hG0 : hdrG = hdr0 := hcoh _ _ _ hG.hdrIn hin0 (by rw [hG.hlen, hl0]; try rfl)
  rw [hG0] at hG
  have hGS : Dgen.GShape (Rc ++ a.a.R) a.a.b r1 p1 x.lv a.a.block hdr1 x.mw cwG x.rs := by
    rw [← ep]; exact PassFreeze.gshape_copy (PassFreeze.sub_append Rc a.a.R) hG hin1 hcopy
  have hGSx : Dgen.GShape (Rc ++ a.a.R) a.a.b x.pA x.p x.lv a.a.block x.hdr x.mw cwG x.rs := by
    rw [hxpA, hxp, hxhdr]; exact hGS
  have hUx : Dgen.U32In Rc32 x.L x.params := by rw [hxL, hxpar]; exact hU
  have hkeysl : keys.length = (ClassRead.classes rd.slots).length := by
    have := congrArg List.length hki; simpa using this
  have hmsl : ms.length = (Dread.motPosOf rd.slots).length := by
    rw [PassFreeze.motPosOf_length]; lia
  have hGRd : Dgen.GRd (Rc ++ a.a.R) Rc32 a.a.b E0 RD rd ms :=
    ⟨rdw0, hrwIn, hrwl, hrwlo, by rw [hrwhi, hmsl], hSl, hRcl, by rw [hrw3]; exact hMS ⟨x.lv, a.a.block, cwG, x.rs, hGSx⟩ hUx⟩
  obtain ⟨-, -, -, -, rc0, rest, hrecs, hsl⟩ := hcf2
  have h0 : 0 < p1.recs.length := by rw [hrecs]; simp
  have hrp := (hGS.recs 0 h0).rp
  have hrp' : (p1.recs[0]'h0).rP < 2 ^ 32 := by rw [← hrp]; exact (hi32 _ _).isLt
  have hrc0 : p1.recs[0]'h0 = rc0 := by simp [hrecs]
  rw [hrc0] at hrp'
  have hk : p1.k = ctx.names.length := by
    rw [hnames]; simp [BlockShape.k, BlockShape.memberNames]
  have hcls32 : ms.length < 2 ^ 32 := by rw [hmsl, ← hrwhi]; exact (hi32 _ _).isLt
  have c1 : a.rt.toNat ≤ C.toNat := by lia
  have c2 : C.toNat ≤ (C + 88#64).toNat := by lia
  have c3 : (C + 88#64).toNat ≤ (C + 120#64).toNat := by lia
  have c4 : (C + 120#64).toNat ≤ (C + 128#64).toNat := by lia
  have c5 : (C + 128#64).toNat ≤ rt3.toNat := by lia
  have c6 : rt3.toNat ≤ rt4.toNat := by lia
  have c7 : rt4.toNat ≤ Q.toNat := hrt45
  have c8 : Q.toNat ≤ Lt.toNat := hQL
  have c9 : Lt.toNat ≤ pp.toNat := by lia
  have hchain := roomChain_span (a := a.rt) (bs := [C, C + 88#64, C + 120#64, C + 128#64, rt3, rt4, Q, Lt])
    (rt := pp) ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  simp only [roomChain_cons, roomChain_nil] at hchain
  have hroom : PassRoom.RoomSpan a.rt C ∗ ((C ↦₆₄ᵣ* cw) ∗ (Nest.NsCells C ns' ∗
      (((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs)) ∗ (PassRoom.RoomSpan (C + 128#64) rt3 ∗
      (RoomBytes rt3 (rt4.toNat - rt3.toNat) ∗ (RoomBytes rt4 (Q.toNat - rt4.toNat) ∗
      (PassRoom.RoomSpan Q Lt ∗ RoomBytes Lt (pp.toNat - Lt.toNat)))))))) ⊢
      anyHeap ∗ RoomBytes a.rt (pp.toNat - a.rt.toNat) :=
    entails_trans (sepConj_mono_right (sepConj_mono
        (roomBytes_of_words64RO_span C (C + 88#64) cw (by lia) (by lia))
        (sepConj_mono (nsWords_fill C ns' (by lia))
          (sepConj_mono_left (word_span (b := C + 128#64) (by lia))))))
      (entails_trans (pull_any3 _ _ _ _ _) (sepConj_mono_right hchain))
  have hm4 : m ⊨ ((PassRoom.RoomSpan a.rt C ∗ ((C ↦₆₄ᵣ* cw) ∗ (Nest.NsCells C ns' ∗
      (((C + 120#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs)) ∗ (PassRoom.RoomSpan (C + 128#64) rt3 ∗
      (RoomBytes rt3 (rt4.toNat - rt3.toNat) ∗ (RoomBytes rt4 (Q.toNat - rt4.toNat) ∗
      (PassRoom.RoomSpan Q Lt ∗ RoomBytes Lt (pp.toNat - Lt.toNat))))))))) ∗ (anyHeap ∗ anyHeap)) ∗
      ((pp ↦₆₄* [r1, RD, cw.getD 4 0#64, Lt, BitVec.ofNat 64 ns'.ctorNfs.size,
        BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs), C]) ∗ (ROCells Rc ∗ (Dgen.ROCells32 Rc32 ∗ F))) := by
    xsep hm3
  have hm5 := Satisfies.mono (sepConj_mono_left
    (entails_trans (sepConj_mono hroom (sepConj_anyHeap _)) (any_merge _))) hm4
  have e0 : RoomBytes (pp + 56#64) (g.rt.toNat - (pp.toNat + 56)) = emp := by
    rw [show g.rt.toNat - (pp.toNat + 56) = 0 by lia]; exact roomBytes_zero _
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fun h hh => ⟨r1, RD, cw.getD 4 0#64, Lt,
    BitVec.ofNat 64 ns'.ctorNfs.size, BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs), C, Rc, Rc32, as, x.lv, E0, hh⟩)))
    (sat_pure_intro_mid ⟨⟨by lia, by lia⟩, hRc, hRc32, hShR, hFAn, PassFreeze.rdMsIn_of_gRd hGRd,
      ⟨⟨hdr1, x.mw, cwG, x.rs, hGS⟩, hGRd, hU, hTbl, by show ctx.params.length = p1.nP; rw [hparl, hnP],
        by show _ = BitVec.ofNat 64 ns'.ctorNfs.toList.length; rw [Array.length_toList],
        by show ns'.ctorNfs.toList.length < 2 ^ 32; rw [Array.length_toList]; have := hroom0.le1; lia,
        hcls32, by show p1.nP + rd.slots.length < 2 ^ 32; lia,
        by show p1.nP + p1.k < 2 ^ 32; lia, hcf.1, hcf.2.1, hcf.2.2, hszQ, hczQ⟩,
      by show BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode outs) = (if nestKindsFlat (nestOutKinds outs) then 1#64 else 0#64); unfold ConLecheX86.F2.Prove.F11.NestN.Nctx.flatCode; by_cases hc : nestKindsFlat (nestOutKinds outs) <;> simp [hc],
      hEx, hplv⟩ ?_)
  rw [e0]
  xsep hm5

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem r10_of {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (hFA : FACopy FA) (nd : Nat)
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hsz : ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t) (hcz : ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t) : Reg10 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 σ5 σ6 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms s5 rt4 outs ns O Q seeds ns' Lt as
    pp E0 hrc hbx hbp h12 h13 hax hok hF4 hcwP hcls hpos hcs hkl hns hx5 hroomN hQL hrtL hasl hpp hgrt hlive hnf hcv hE0
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, hrbP, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hok
  have hrl := s.regs.rsp.toBitVec.isLt
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hrl2 : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hPw : WrOK pp 56 := by
    have hw := hra.2.2.2.sub (pp.toNat - a.rt.toNat) 56 (by lia)
    have e : a.rt + BitVec.ofNat 64 (pp.toNat - a.rt.toNat) = pp := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := pp.isLt; lia
    rwa [e] at hw
  delta CutMem Fr ConLecheX86.F2.Prove.F11.Drv.Pass.KS.cells Keep
  have hCr : RdOK C 88 := hcwP.2.2.2.2.2.2.2.2.2.2.2.2
  have hcwl : cw.length = 11 := hcwP.1
  delta NctxBody
  rw [mem56]
  subst hax hbp
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  xrun hk
  xend
  obtain ⟨hI1, -, -, -, -, -, -, -, -⟩ := hF4.1
  have hM := ConLecheX86.F2.Prove.F11.Drv.Pass.pass_run T a hI1 hF4.2.1 hF4.2.2.1.1 hcls.2.2.2.2.2.2.2.2.2.1 hpos.1 hcs hns
  have hrsp' : s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show (PCE T L FA nd).Outcome 0 a R ra t _
  unfold PCE passICE ibXCPS
  refine ConLecheX86.F2.Prove.F11.ibXWC.out_ret T (passQ fe1 p1 outs ctx rd ms ns') g.σ g.x g.φ g.rt hrsp' hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    hkept ⟨hM, ⟨hlive, And.intro (And.intro (ConLecheX86.F2.Prove.F11.Drv.Pass.pass_tailStore T FA nd a t s g hrc hok hF4 hcls hpos hcs hns hx5 hlive)
      (ConLecheX86.F2.Prove.F11.Drv.Pass.pass_params T FA a g hF4 hcls hpos hx5))
      (And.intro hnf (ConLecheX86.F2.Prove.F11.Drv.ClsLive.ext (ConLecheX86.Model.Store.Ext.trans hpos.2.2.2.1 hx5) hcv))⟩, hrep, hgeo, hka, hext, hφ, hext_pk,
      hrt, hroom⟩ ?_
  show _ ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.rt a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗
    PassRecG FA (L.img g.x.env) g.σ.store a.a.R a.a.b a.a.block s.regs.rax.toBitVec (passQ fe1 p1 outs ctx rd ms ns') a.rt
      g.rt ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
  rw [hbx, h12, h13] at hm
  have h56 : a.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hm2 : m ⊨ PassPiecesR E0 a.rt s.regs.rax.toBitVec r1 s5.regs.rax.toBitVec s.regs.rbp.toBitVec Lt hdr1 ctx holes cw x
      rd ms s5 rt3 rt4 Q outs ns' as ∗ (memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗
      KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)) := by
    rw [frame7 h56]
    rw [show t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 16#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 24#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 32#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), htsp]
    delta PassPiecesR PassPieces NctxBody
    rw [words7]
    delta SpQ SpN at hm
    xsep hm
  have hm3 :=
    ConLecheX86.F2.Prove.F11.Drv.Pass.pass_freeze T FA hFA nd a t s g (s5 := s5) hrc hok hF4 hcls hpos hcs hkl hns hroomN hQL hrtL hasl hpp hgrt hlive
      hcwP (hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrc hok hF4 hcwP hcls)
      (hcz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrc hok hF4 hcwP hcls) hE0
      (ConLecheX86.F2.Prove.F11.Drv.Pass.pass_paramLvls T hcls hpos.2.2.2.1 hx5) hm2
  have hm4 := SepProp.Satisfies.drop_left hm3
  dsimp only
  xsep hm4

end ConLecheX86.F2.Prove.F11.Drv.Pass
