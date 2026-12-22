import ConLecheX86.F2.Compose.FrPost.HqClosed
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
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
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.FrPost.HqMM
import ConLecheX86.Compose.FrPost.Pure
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.FrPost.LoJ
import ConLecheX86.Compose.FrPost.HdbJ
import ConLecheX86.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.Compose.FrPost.Prem
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.Prove.F10.HoistPMC16
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ)
open_if_ns ConLecheX86.Compose.FrPost.HqJ5
open_if_ns ConLecheX86.F2.Compose.FrPost.HqJ5

namespace ConLecheX86.F2.Compose.FrPost.HqJ5At
open_if_ns ConLecheX86.Compose.FrPost.HqJ5At
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model

variable [XHost]

/-- **The twin interface at a map**: `ValueM.imAt M Lw hM` with the front starting at `ini`. -/
noncomputable def imAtAt (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat) (ini : Nat → Store → RState) :
    ConLecheX86.Prove.F9.Decl.Iface :=
  F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M (F2.Compose.ValueM.viewsAt M Lw hM n).O
    (F2.Compose.ValueM.viewsAt M Lw hM n).LR ini

/-- **The front ghost's six fields** that `FrontPure` reads, with the state free: `QJS`'s first conjunct is
`q.σ0 = σ`, the other five are `QJS`'s. -/
def QJSAt (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat) (ini : Nat → Store → RState)
    {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (x : ConLecheX86.F2.Compose.FrPost.HqJ5.XA T c H) (g : ConLecheX86.F2.Compose.FrPost.HqJ5.XO T c H) (_a : CallArgs) (σ : F2.Prove.F9.IfaceWhole.St (M.lim2 n))
    (q : ConLecheX86.Prove.F9.Top.FrontGhost (imAtAt M Lw hM n ini)) : Prop :=
  q.σ0 = σ ∧ q.rs = ConLecheX86.F2.Compose.FrPost.HqJ5.rsJ g ∧ q.d = (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d ∧
    q.ob = x.o.ob ∧ q.os = g.ord.map (BitVec.ofNat 32) ∧
    (q.g0 : F2.Prove.F9.IfaceWhole.DG (F2.Compose.ValueM.outerAt (M.lim2 n) M Lw)).lim =
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim

theorem hqJ5At (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat) (ini : Nat → Store → RState)
    {code ro : _root_.Program} {k0 k1 : Nat}
    (p1 : ConLecheX86.F2.Compose.FrPost.HqJ5.FrontPureMS (L2 := M.lim2 n)) (p2 : ConLecheX86.F2.Compose.FrPost.HqJ5.AccWJS code ro k0 k1) (p3 : ConLecheX86.F2.Compose.FrPost.HqJ5.LoJS code ro k0 k1) (p4 : ConLecheX86.F2.Compose.FrPost.HqJ5.ObJS code ro k0 k1)
    (p6 : ConLecheX86.F2.Compose.FrPost.HqJ5.HdbJS) (p7 : ConLecheX86.F2.Compose.FrPost.HqJ5.Hord32JS) (p8 : ConLecheX86.F2.Compose.FrPost.HqJ5.Hlen32JS) :
    ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
      (a : CallArgs) (x : ConLecheX86.F2.Compose.FrPost.HqJ5.XA T c H) (g : ConLecheX86.F2.Compose.FrPost.HqJ5.XO T c H) (σ : F2.Prove.F9.IfaceWhole.St (M.lim2 n))
      (q : ConLecheX86.Prove.F9.Top.FrontGhost (imAtAt M Lw hM n ini)),
      F2.Prove.F9.ClCheck.ELM.mapOf a = M → FrCallJ code ro k0 k1 a → ConLecheX86.F2.Compose.FrPost.HqJ5.XgJS a x → ConLecheX86.F2.Compose.FrPost.HqJ5.PF a x g →
      (ConLecheX86.F2.Link.theCheckerM3RAtU5R (M.lim2 n) ConLecheX86.Link.Renum.rdRen (fun _ _ => true) M.arenaLimit ConLecheX86.F2.Compose.FrPost.HqJ5.preB3 ini).front
        a.b a.pb = .ok (σ, ConLecheX86.F2.Compose.FrPost.HqJ5.rsJ g) →
      σ.rs.store = g.p3.st → g.p3.st.WF →
      QJSAt M Lw hM n ini x g a σ q →
      ConLecheX86.Compose.FrPost.FrMainPinJ5.FrontPure (imAtAt M Lw hM n ini) a.b a.pb
        (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (F2.Prove.F9.ClCheck.ELM.lo a) q := by
  intro T c H a x g σ q hMa hc hx hf hfront hst hwf0 hq
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hq
  have hwf : σ.rs.store.WF := by rw [hst]; exact hwf0
  have hacc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) :=
    hMa ▸ p2 a hc
  have hP := hf
  obtain ⟨-, -, -, -, -, -, hord, -, -, hview, -, -, -, hvacc, -, -, -, hdecD, -⟩ := hP
  have hv : ConLecheX86.Prove.F1.Decl.DeclsOK (g.p1.decls ++ g.p3.decls)
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d ∧
      ConLecheX86.Prove.F1.PgView.LOKc c g.p3 g.wi := hview
  have hva : ConLecheX86.Prove.F1.Decl.DeclAcc (Wof a) (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d ∧
      ConLecheX86.Prove.F1.PgView.LAccC c (Wof a) g.wi := hvacc
  have hbb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb.toNat +
      8 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length < 2 ^ 64 := by
    rw [hv.1.blen]; exact hv.2.bb64
  have hdec : ∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (σ.rs.store.decD r).isSome := by
    rw [hst]; exact hdecD
  obtain ⟨c2, c3, c4, c5, c7, c8⟩ := p1 M (F2.Compose.ValueM.viewsAt M Lw hM n).O
    (F2.Compose.ValueM.viewsAt M Lw hM n).LR (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)
    σ hwf hv.1 hbb (p6 a x g hf) hdec hord (p7 a x g hf) (p8 a x g hf) hacc hva.1
    (p4 a x g hc hx hf)
  unfold ConLecheX86.Compose.FrPost.FrMainPinJ5.FrontPure
  rw [e1, e2, e3, e4, e5]
  refine ⟨hfront, c2, c3, c4, c5, ?_, c7, c8⟩
  show (F2.Prove.F9.ClCheck.ELM.lo a).toNat + ConLecheX86.Model.Layout.C_STACK_SLACK ≤
    (q.g0 : F2.Prove.F9.IfaceWhole.DG (F2.Compose.ValueM.outerAt (M.lim2 n) M Lw)).lim.toNat
  rw [e6]
  exact p3 a x g hc hx hf

end ConLecheX86.F2.Compose.FrPost.HqJ5At
