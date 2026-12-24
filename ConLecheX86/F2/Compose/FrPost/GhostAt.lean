import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.Hand.KeptTblEntry
import ConLecheX86.F2.Compose.FrPost.FrontTopJ5At
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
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
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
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
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Compose.Supply.InitAtEntry
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Prove.F9.FlushInstTheM
import ConLecheX86.Compose.FrPost.HqMM
import ConLecheX86.Compose.FrPost.LoJ
import ConLecheX86.Compose.FrPost.HdbJ
import ConLecheX86.Compose.FrPost.Prem
import ConLecheX86.Compose.FrPost.FrontTopJ5
import ConLecheX86.M4a.FrontPacked
import ConLecheX86.Compose.FrPost.HalfMT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.F2.Compose.FrPost.HqJ5Stmt
import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.Hand.F2.Compose.Supply.TopModelM3AtR
import ConLecheX86.F2.Compose.FrPost.HqClosed

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

open ConLecheX86.F2.Compose.FrPost.HqJ5 (rsJ)
open ConLecheX86.F2.Compose.FrPostM (g0OfM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Compose.FrPost.GhostAt
open_if_ns ConLecheX86.Compose.FrPost.GhostAt
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

/-- **The block's return at the call**, the type `hpostT_at`'s `qOf` binder quantifies over: the stage-5
contract's `Out` at the front tables and line family of `mapOf a`, the spelling the builders' ghost
`FrMainBlockJ5.xgJ5 a` lives at. -/
abbrev OutJ (a : CallArgs) : Type :=
  F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
    (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf) F2.Prove.F10.HoistRoom.hoistV

/-- **The front's init at the call's own map**, as the twin interface reads it. -/
abbrev iniAt (a : CallArgs) : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState :=
  F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M

end ConLecheX86.F2.Compose.FrPost.GhostAt
