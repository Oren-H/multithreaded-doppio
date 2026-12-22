import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.B20
import ConLecheX86.Compose.Bridge.LeafAbsA
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.Reindex
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.Inst1
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftGoModel
import ConLecheX86.F2.Prove.F5.InstLiftModel
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BinLemmas
import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkPiCode
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.F2.Prove.Walk.AbsGoC
import ConLecheX86.F2.Prove.Walk.AbsGoCuts
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Prove.Walk.AbsGoROut
import ConLecheX86.F2.Prove.Walk.AbsGoStep
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.Inst1Model
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftGoCuts
import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Walk.LiftGoModel
import ConLecheX86.F2.Prove.Walk.LiftLoose
import ConLecheX86.F2.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.Walk.LiftModel
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F5.Wscoped2C
import AsmRead
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.Prove.Walk.GoPBase
import ConLecheX86Text.F11G4_1
import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.Prove.Walk.LiftGoFacts
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.Compose.Bridge.B22
import ConLecheX86.Compose.Bridge.B24
import ConLecheX86.Compose.Bridge.B20
import ConLecheX86Text.Checker2
import ConLecheX86Text.InstRev3
import ConLecheX86.Compose.Bridge.KWofRm
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot

namespace ConLecheX86.F2.Compose.F11Edges.Part88
open_if_ns ConLecheX86.Compose.F11Edges.Part88
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.View

variable [XHost]

/-! ## `spine_len` -/

/-- **CALL EDGE `ib_gen_ih_parts → spine_len`**: the field's
proposition, char for char. -/
theorem edge_ib_gen_ih_parts__spine_len
    (f_spine_len : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    {k_sp : Nat} (p_spine : XInfixAt ConLecheX86.Text.F2.fn.spine k_sp) :
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") :=
  f_spine_len p_spine

/-! ## `spine_fill` -/

/-- **CALL EDGE `ib_gen_ih_parts → spine_fill`**: the field's
proposition, char for char. -/
theorem edge_ib_gen_ih_parts__spine_fill
    (f_spine_fill : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    {k_sp : Nat} (p_spine : XInfixAt ConLecheX86.Text.F2.fn.spine k_sp) :
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") :=
  f_spine_fill p_spine

/-! ## The walk: `abs_range` and `lift_loose` -/

/-! ## G4's `abs_range` and F11's `has_loose_bvar_in` -/

end ConLecheX86.F2.Compose.F11Edges.Part88
