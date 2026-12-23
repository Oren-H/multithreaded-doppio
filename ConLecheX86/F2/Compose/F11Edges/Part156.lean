import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallStated
import ConLecheX86.F2.Prove.F11.NestState.Accept
import ConLecheX86.F2.Prove.F11.Nest.Holes
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Blk.Install
import ConLecheX86.Prove.F11.Blk.InstallIBCuts
import AsmRead
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F11.Blk.InstallIBEntry
import ConLecheX86.Prove.F11.Blk.InstallIBMem
import ConLecheX86.Prove.F11.Blk.InstallIBCtorB
import ConLecheX86.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Blk.InstallIBBumpRecs
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.Prove.F11.Blk.RecFireLv
import ConLecheX86.Prove.F11.Blk.RecFireWords
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Prove.F11.Blk.RecFireLvD
import ConLecheX86.Prove.F11.Blk.LevelsLive
import ConLecheX86.Prove.F11.Blk.InstallIBIndAsm
import ConLecheX86.F2.Prove.F11.G2.Caps
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.MinorsFromLoop
import ConLecheX86.F2.Prove.F11.Iota.RecOfTele
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsLanded
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.FormerShape
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.Env.FactsBits
import ConLecheX86.F2.Prove.Env.FactsLemmas
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.Env.OvlPushCode
import ConLecheX86.F2.Prove.Env.PopLemmas
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.Install
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Container
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.FrameMates
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.DsClosed
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.NestState.AcceptCuts
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Heap.Field
import ConLecheX86.Prove.F11.NestState.AcceptLemmas
import ConLecheX86.Prove.F11.NestState.KeyIn
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F11.Nest.GroupCtors
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound
import ConLecheX86.Prove.F11.Nest.FrameMates
import ConLecheX86.Prove.F11.Nest.Holes
import ConLecheX86.Prove.F11.G2.CapsR0
import ConLecheX86.Prove.F11.G2.CapsR1
import ConLecheX86.Prove.F11.G2.CapsR2
import ConLecheX86.Prove.F11.G2.CapsR3
import ConLecheX86.Prove.F11.G2.CapsR4
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.RecOfMinors
import ConLecheX86.Prove.F11.DabsArms
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.F11.Iota.AnnEqCuts
import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86.Prove.F11.Iota.PartsRel
import ConLecheX86.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F11.Iota.AnnIdentK
import ConLecheX86.Compose.Bridge.FormerShape
import ConLecheX86.Compose.Bridge.Alloc
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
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
import ConLecheX86Text.F11G0_1
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part156
open_if_ns ConLecheX86.Compose.F11Edges.Part156
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KView
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-! ## `ib_nest_accept_group`, both of its callees -/

/-! ## `ib_nest_frame_mates`, `ib_nest_holes`, `ib_nest_tbl`: the native `ib_alloc` -/

/-! ## `ib_install`: the one callee whose field matches -/

/-! ## `ib_caps_at` and `ib_check_ctors` -/

theorem edge_ib_install__ovl_push
    (f_ovl_push : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ovl_push k →
      F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push"))
    {k k_op : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install k)
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {L2o : ConLecheX86.Model.Lim2} (hW : ConLecheX86.F2.Compose.Bridge.OvlLaws L2o W)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 160 + nc ≤ nd)
    (h_op : XInfixAt ConLecheX86.Text.F2.fn.ovl_push k_op)
    (hA : (F2.Prove.F11.G2.allocIC
      (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hIR : (F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN)).Meets 0
      (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) FA nc).Meets 0
      (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (F2.Prove.F11.Tbl.recFireC
      (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC W K I hI hN nc).Meets 0
      (Kraken.Labels.label! "ib_crec_make")) :
    (ConLecheX86.F2.Prove.F11.Blk.installIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN)
      ConLecheX86.Prove.F11.Blk.CR0 FA nd).Meets 0 (Kraken.Labels.label! "ib_install") :=
  ConLecheX86.F2.Prove.F11.Blk.ib_install_meets hk W K I hI hN FA nd nc hnc hA hIR hCA hRF hCM
    (ConLecheX86.F2.Compose.Bridge.ovlPushIC_of_ovlPushC L2o W K I hI hN hW
      ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nc (f_ovl_push h_op))

end ConLecheX86.F2.Compose.F11Edges.Part156
