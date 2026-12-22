import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.M4a.ModelAt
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Compose.FrPost.FrontTopJ5
import ConLecheX86.M4a.FrontPacked
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.F2.Compose.Bridge.FrPreGhost
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.PartInl
import ConLecheX86.F2.Compose.FrPost.Assemble
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
open_if_ns ConLecheX86.Compose.FrPost.FrontTopJ5At
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost ConLecheX86.Compose.FrPost.FrontTopJ5At

open ConLecheX86.Model (RState Store)
open ConLecheX86.F2.Compose.FrPost.FrontTopJ5 (wkTopM rsTopJ5 preBM preBM_toList preBM_size)

variable {L2 : ConLecheX86.Model.Lim2}
variable [X86WP.XHost]

set_option maxRecDepth 8192 in
/-- **The front's run facts at the call, generic in the front's init**: from the capped post's run
facts at the stage-5 ghost, the init-generic checker at the call's cap returns `σTopJ5At ini a g` and
`rsTopJ5 a g`; the second stream's store is well formed; and, when the init keeps the store it is given
(`hinis`), the state's two inline handles decode. At `ini := knotInit` this is `FrontTopJ5.front_topJ5`. -/
theorem front_topJ5At (h64 : System.Platform.numBits = 64) {a : CallArgs} (hok : ElOK a)
    (ini : Nat → Store → RState) (hinis : ∀ n st, (ini n st).store = st)
    (g : F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf) F2.Prove.F10.HoistRoom.hoistV)
    (hbsz : a.b.size < 2 ^ 64)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)) :
    (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 ConLecheX86.Link.Renum.rdRen (fun _ _ => true)
        (F2.Compose.ValueM.mapAtOf a).M.arenaLimit preBM ini).front a.b a.pb =
        .ok (σTopJ5At (L2 := L2) ini a g, rsTopJ5 a g) ∧
      g.p3.st.WF ∧
      ConLecheX86.Link.InlineOK (σTopJ5At (L2 := L2) ini a g).rs.store (σTopJ5At (L2 := L2) ini a g).inl.1
        (σTopJ5At (L2 := L2) ini a g).inl.2 := by
  obtain ⟨hrun, h0, h1, h2, h3, hprep, -⟩ := hg
  have hus : USize.size = 2 ^ 64 := by simp [USize.size, h64]
  have hm : (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.mws = ConLecheX86.Model.Builtin.biSteps :=
    ConLecheX86.F2.Compose.Bridge.FrPreGhost.biG_mws _ (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi a
  rw [hm] at hrun
  have hrunJ : ConLecheX86.Model.Builtin.runStepsF2 ConLecheX86.Model.Builtin.biStrs
      ConLecheX86.Model.Builtin.biSteps
      ⟨ConLecheX86.Model.Store.empty2 (mapOf a).arenaLimit, ConLecheX86.Model.Builtin.emptyH, []⟩ =
      some g.rN := hrun
  have hcap : (F2.Compose.ValueM.mapAtOf a).M.arenaLimit = (mapOf a).arenaLimit := by
    rw [F2.Compose.ValueM.mapAtOf_M hok]
  have hrun' : ConLecheX86.Model.Builtin.runStepsF2 ConLecheX86.Model.Builtin.biStrs
      ConLecheX86.Model.Builtin.biSteps
      ⟨ConLecheX86.Model.Store.empty2 (F2.Compose.ValueM.mapAtOf a).M.arenaLimit,
        ConLecheX86.Model.Builtin.emptyH, []⟩ = some g.rN := by
    rw [hcap]; exact hrunJ
  rw [← preBM_toList] at h1
  rw [show ConLecheX86.Prove.F1.bytesU (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).inB =
      a.b.data.toList from ConLecheX86.Compose.FrPost.bytesU_bytesOf a.b] at h3
  have hpre : preBM.size < USize.size := by
    rw [hus, preBM_size]; exact ConLecheX86.F2.Compose.Value.prelude3_lt
  have hb : a.b.size < USize.size := by rw [hus]; exact hbsz
  have hc := (F2.Compose.ValueM.mapAtOf a).is.limit_range2
  obtain ⟨o, ho, -, -, hfr⟩ := front_of_runAt (L2 := L2) (room := fun _ _ => true)
    (cap := (F2.Compose.ValueM.mapAtOf a).M.arenaLimit) (pb := a.pb) ini hc.1 hc.2
    hrun' h0 h1 h2 h3 hprep hpre hb
  have hwk : wkTopM (F2.Compose.ValueM.mapAtOf a).M = o.wk := by unfold wkTopM; rw [ho]
  have hwfN := ConLecheX86.F2.Compose.FrPost.run_wf (ConLecheX86.Link.empty2_WF hc.1 hc.2) hrun'
  have hwf1 := ConLecheX86.F2.Compose.FrPost.stream_wf hwfN hpre h0 h1
  refine ⟨?_, (ConLecheX86.F2.Prove.F1.RenumLines.parse_link_of_streamR hwf1 hb h2 h3.choose_spec).1, ?_⟩
  · have h := hfr
    rw [← hwk] at h
    exact h
  · exact ConLecheX86.F2.Compose.FrPost.PartInl.inl_of_wkok (st := g.p3.st)
      (show (ini a.b.size g.p3.st).store = g.p3.st from hinis _ _)
      (by simp only [σTopJ5At, hwk])
      (ConLecheX86.F2.Compose.FrPost.PartInl.wkok_entry hc.1 hc.2 ho h0 h1 h2 h3 hpre hb)

end ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
