import ConLecheX86.F2.Compose.FrPost.HqJ5Stmt
import ConLecheX86.F2.Compose.FrPost.ObJ
import ConLecheX86.Compose.FrPost.Prem
import ConLecheX86.Prove.F10.HoistPMC16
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
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.F2.Prove.F1.PgViewC

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)
open ConLecheX86.Prove.F1.PgView (LImg)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F1.PgView (RestFam)
open ConLecheX86.Prove.F1.Decl (DeclsOK)

namespace ConLecheX86.F2.Compose.FrPost.PartObJS
open_if_ns ConLecheX86.Compose.FrPost.PartObJS
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

open_if_ns ConLecheX86.F2.Compose.FrPost
open ConLecheX86.F2.Compose.FrPost.HqJ5

variable [XHost]

/-- **The order's length is at most DECL's capacity in the call's map**, out of the capped post and the
ghost's entry facts. The four links are named in the module doc. -/
theorem ord_length_le_cDecl {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat}
    {H : F2.Prove.F10.Prep.HoistSpec} {a : CallArgs} {x : XA T c H} {g : XO T c H}
    (hxg : XgJS a x) (hpf : PF a x g) :
    g.ord.length ≤ (mapOf a).cDecl := by
  obtain ⟨-, -, -, -, -, hprep, hrange, -, -, hview, -, -, -, -, -, -, hkeep, -, -⟩ := hpf
  have hsz := ConLecheX86.Compose.FrPost.Prem.prepH_size_le hprep
  rw [ConLecheX86.Prove.F10.HoistC16.ofOrder_size _ _ hrange] at hsz
  have hord : g.ord.length ≤ (g.p1.decls ++ g.p3.decls).size := by simpa using hsz
  have hdecls : DeclsOK (g.p1.decls ++ g.p3.decls) ((g.wi : LImg).d) :=
    (F2.Prove.F1.PgView.RestFam.view_ok (lineFc c) g.p1.decls g.p3 g.wi ▸ hview).1
  have hn := hdecls.size
  have hnle := hdecls.nle
  have hcap : (g.wi : LImg).d.cap = (x.wi : LImg).d.cap := hkeep.2.1
  have hdc := hxg.dcap
  omega

theorem obJS (code ro : _root_.Program) (k0 k1 : Nat) : HqJ5.ObJS code ro k0 k1 := by
  intro T c H a x g hc hxg hpf
  obtain ⟨hel, hb, -, -, -, -, -, hg, -⟩ := hc
  rw [hxg.ob]
  have h := ConLecheX86.F2.Compose.FrPost.ObJ.obJ (mapOf a)
    (ord := g.ord.map (BitVec.ofNat 32)) hb hg.2.2.2.1
    (F2.Prove.F9.ClCheck.ELM.mapOf_is hel).ok
    (by simpa using ord_length_le_cDecl hxg hpf)
  simpa [ConLecheX86.F2.Compose.Bridge.FrPreJ.orderGhostJ] using h

end ConLecheX86.F2.Compose.FrPost.PartObJS
