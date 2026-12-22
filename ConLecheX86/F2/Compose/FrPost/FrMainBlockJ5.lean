import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.Compose.Bridge.FrPreJ5
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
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
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO C_BIH)
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrameJ (FrFJ)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets XgJ xgJ_ok)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ (xgJ)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit12J (viOfLM)

namespace ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
open_if_ns ConLecheX86.Compose.FrPost.FrMainBlockJ5
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

/-! ## The ghost at stage 5 -/

/-- **The stage-5 ghost**: `FrMainBlockJ.xgJ` at the front's tables over the call's map, with the view's entry
image `viOfLM`. -/
def xgJ5 (a : CallArgs) : Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV :=
  xgJ ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (fun a => viOfLM (mapOf a) (Wof a) a.b.size) a

/-- `xgJ5` has every field `FrPreJ5.fr_preJ5` asks for. -/
theorem xgJ5_ok (a : CallArgs) :
    ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.XgJ (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) a
      (xgJ5 a) :=
  ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.xgJ_ok ConLecheX86.F2.Compose.Bridge.FrontTM.frontT
    (fun a => viOfLM (mapOf a) (Wof a) a.b.size) a

/-- `xgJ5`'s view image is `viOfLM`. -/
theorem xgJ5_vi (a : CallArgs) : (xgJ5 a).bi.vi = viOfLM (mapOf a) (Wof a) a.b.size := rfl

/-! ## The block -/

end ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5

/-! ## The axioms of what this file adds -/
