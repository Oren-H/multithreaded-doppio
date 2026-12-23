import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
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
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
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
import ConLecheX86Text.F11G0_1
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.Leaf.CloseTeleRK
import ConLecheX86.Prove.F11.Leaf.CloseTele

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part151e
open_if_ns ConLecheX86.Compose.F11Edges.Part151e
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.Compose (Views)

variable [XHost]

set_option linter.unusedVariables false

theorem edge_ib_gen_motive_ty__ib_close_tele (T : TierI)
    {k_ct : Nat} (h_ct : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k_ct) {nd : Nat} (hnd : 40 ≤ nd)
    (c : Nat) (hc : c + 64 ≤ cStackSlack)
    (har : (F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  F2.Prove.F11.Leaf.CloseTeleRO.ib_close_tele_meetsIC T h_ct c nd hnd hc har hpi

theorem edge_ib_class_gen_rec_ty__ib_close_tele
    (T : TierI) {k_ct : Nat} (h_ct : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k_ct) {nc : Nat}
    (hnc : 40 ≤ nc)
    (c : Nat) (hc : c + 64 ≤ cStackSlack)
    (har : (F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (closeTeleIC T nc).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  F2.Prove.F11.Leaf.CloseTeleRO.ib_close_tele_meetsIC T h_ct c nc hnc hc har hpi

end ConLecheX86.F2.Compose.F11Edges.Part151e
