import ConLecheX86.F2.Compose.Bridge.MentAnyDoor
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.MentAnyKM
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.G2.IsRecK
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.StateBlock
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.DepthTop
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.Nest.ContKeyMeets
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.DsClosed
import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeep
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamPre
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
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
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F9.EsCode
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import X86WP.Heap.Pick
import ConLecheX86.Prove.F9.LpMark
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.F2.Prove.F9.UcGo
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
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
import ConLecheX86.Prove.Kept.PmGet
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
import ConLecheX86.F2.Prove.Store.MakersFull2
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
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.G2.Forms
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.Iota.ParamsOkCode
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.NestN.Uniform
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.NestN.Seeds
import ConLecheX86.Prove.F11.Nest.FrameSortsLoop
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.Prove.F11.Nest.ContKey
import ConLecheX86.Prove.F11.Nest.InstType
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.Prove.F11.Nest.GroupCtors
import ConLecheX86.Prove.F11.InstPisWith
import ConLecheX86.Prove.F11.Leaf.ParamLevels
import ConLecheX86.Prove.F11.Leaf.CtorResidModel
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F7.KArm
import X86WP.Heap.Narrow
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.Leaf.StructDoms
import ConLecheX86.Prove.F11.Leaf.FieldSorts
import ConLecheX86.Prove.F11.Leaf.WhnfTele
import ConLecheX86.Prove.F11.Leaf.CloseTele
import ConLecheX86.Compose.Bridge.LeafMakersA
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F9.LpLift
import ConLecheX86.Prove.F9.UcModel
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Compose.Bridge.B14
import ConLecheX86.Prove.F11.StreamPre
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G2.IsRecKText
import ConLecheX86.F2.Prove.F11.MentionsAnyCodeText
import ConLecheX86Text.F2

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.F11Edges.IsRecKM
open_if_ns ConLecheX86.Compose.F11Edges.IsRecKM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.Prove.F0.LayoutMap hiding LMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Compose (Views)

variable [XHost]

theorem ib_is_rec_closedKM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L)
    {k k_ma k_lh k_ww : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k)
    (h_ma : XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k_ma)
    (h_lh : XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh)
    (h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww)
    (nd : Nat) (hnd : nd + 8 ≤ cStackSlack) (hnd80 : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G2.isRecKC T).Meets 0 (Kraken.Labels.label! "ib_is_rec") :=
  ConLecheX86.F2.Prove.F11.G2.IsRec.ib_is_rec_meetsK T hk nd hnd
    (ConLecheX86.F2.Compose.Bridge.MentAnyTwo.mentionsAnyG_of_door M L T hV hnd80
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
      (ConLecheX86.F2.Compose.Bridge.MentAnyTwo.mentDoor_of h_ma (ConLecheX86.Prove.F9.LpsHas.lps_has_meets h_lh)))

/-- **The tail's `h_isRec` at the map**: the same at the composition's tier
`TierM.tierOfM M V`, whose view is the map's whole view by `TierM.theTierM_V_whole`. -/
theorem ib_is_rec_closedKM_tierOfM [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : LMap) (V : Views)
    {k k_ma k_lh k_ww : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k)
    (h_ma : XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k_ma)
    (h_lh : XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh)
    (h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww)
    (nd : Nat) (hnd : nd + 8 ≤ cStackSlack) (hnd80 : 80 ≤ nd) :
    (G2.isRecKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0 (Kraken.Labels.label! "ib_is_rec") :=
  ib_is_rec_closedKM M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) hk h_ma h_lh h_ww nd hnd hnd80

end ConLecheX86.F2.Compose.F11Edges.IsRecKM
