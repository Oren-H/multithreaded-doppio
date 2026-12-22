import ConLecheX86.F2.Compose.F11Edges.Part275b
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.F2.Prove.F11.StreamRulesCheck
import ConLecheX86.F2.Compose.Bridge.B17
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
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
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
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
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Compose.TierF11
import ConLecheX86.Compose.Bridge.B18
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.Prove.F11.Tbl.RecFireLev
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Prove.F11.Tbl.SpbLemmas
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import AsmRead
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.RfvC
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.DepthC
import ConLecheX86Text.F11Nroot1
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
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
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Prove.F11.G0.FvarRange
import ConLecheX86.Prove.F11.G0.OpenModel
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86.Prove.F11.StreamRulesCheckCode

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.F11Edges.StepRules
open_if_ns ConLecheX86.Compose.F11Edges.StepRules
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

theorem edge_ib_stream_rules_check__ib_strip_lams_body [XHost] (T : TierI) (ns : Nat) {k_sp : Nat}
    (h_sp : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp) :
    (stripLamsBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body") :=
  ConLecheX86.F2.Compose.Supply.Part117.stripLamsBodyIC_text T ns h_sp

/-- `ib_rule_binds` in the caller's form `ruleBindsIC T nb`, from the two texts alone (B18 over the edge above),
whenever `16 + ns ≤ nb`. -/
theorem ruleBindsIC_text [XHost] (T : TierI) (nb ns : Nat) (hnb : 16 + ns ≤ nb) {k_sp k_rb : Nat}
    (h_sp : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp)
    (h_rb : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_binds k_rb) :
    (ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds") :=
  ConLecheX86.F2.Compose.F11Edges.Part275b.edge_ib_stream_rules_check__ib_rule_binds T nb ns hnb
    (edge_ib_stream_rules_check__ib_strip_lams_body T ns h_sp) h_rb

end ConLecheX86.F2.Compose.F11Edges.StepRules
