import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.PmPutWrite
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Nat.And
import ConLecheX86.Prove.Nat.Or
import ConLecheX86.Prove.Nat.Xor
import ConLecheX86.Prove.Nat.Sub
import ConLecheX86.Prove.Nat.Cmp
import ConLecheX86.Prove.Nat.Mul
import ConLecheX86.Prove.Nat.Mul1Add
import ConLecheX86.Prove.Nat.Divmod
import ConLecheX86.Prove.Nat.Shl
import ConLecheX86.Prove.Nat.Shr
import ConLecheX86.Prove.Nat.FromDec
import ConLecheX86.Prove.Nat.SuccPred
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.F9.PinsB.QuotHit
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.PfNatRun
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.PiValidate
import ConLecheX86.Prove.F1.ObjC
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PgInd
import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86.Prove.F1.PgView
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.Prove.F1.PaPi
import ConLecheX86.Prove.F1.PaLet
import ConLecheX86.Prove.F1.PaSort
import ConLecheX86.Prove.F1.PaConst
import ConLecheX86.Prove.F1.PaProj
import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.Prove.F1.PaStrVal
import ConLecheX86.Prove.F1.PaNStr
import ConLecheX86.Prove.F1.PaNNum
import ConLecheX86.Prove.F1.PaLSucc
import ConLecheX86.Prove.F1.PaLParam
import ConLecheX86.Prove.F1.PaLMax
import ConLecheX86.Prove.F1.PaLIMax
import ConLecheX86.Prove.F1.PaLps
import ConLecheX86.Prove.F1.PaPush
import ConLecheX86.Prove.F1.PaRlist
import ConLecheX86.Prove.F1.PaIndRes
import ConLecheX86.Prove.F1.PaIndC
import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaDecl
import ConLecheX86.Prove.F1.PsLinesNext
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi
import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.BiInit.Cuts
import ConLecheX86.Prove.F10.BiInit.Loop
import ConLecheX86.Prove.F10.BiInit.StepMk
import ConLecheX86.Prove.F10.PrepCuts
import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.Pins.Init
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.IdnameLemmas
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Store.MakerC
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.Pins.Entry.ArmStr
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Store.BvarView
import X86WP.Rules.Window
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.RfvC
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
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
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.Iota.AnnIdentK
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.DgenPopLaw
import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.G2.BoundE
import ConLecheX86.Prove.F11.G2.IdxSortsE
import ConLecheX86.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.Lvl.Zww
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86Text.Lvl1
import ConLecheX86.Prove.Lvl.LeqSplit
import ConLecheX86.Prove.Lvl.LeqTop
import ConLecheX86.Prove.Lvl.LeqRest1
import ConLecheX86.Prove.Lvl.LeqRest2
import ConLecheX86.Prove.Lvl.LeqImax1
import ConLecheX86.Prove.Lvl.LeqImax2
import ConLecheX86.Prove.Lvl.LeqImax3
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.Prove.Walk.LiftGoMeets
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.M3a.Inst1
import ConLecheX86.Prove.Walk.GoPBase
import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.Prove.Walk.LiftGoFacts
import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.Prove.F7.IotaRecD
import ConLecheX86.Prove.F7.IotaRecB
import ConLecheX86.Prove.F7.IotaRecC
import ConLecheX86.Prove.F7.IotaRecA
import ConLecheX86.Prove.F7.IotaRecA2
import ConLecheX86.Prove.F7.IotaRecCDeq
import ConLecheX86.Prove.F7.ReduceProj
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.SlcLink
import X86WP.Heap.Field
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import ConLecheX86.Prove.Cap.TiersSpec
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F1.PsStrC16Run
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.Prove.F1.PgCuts
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Prove.F1.PgObj
import ConLecheX86.Prove.F1.PaIndArgs
import ConLecheX86.Prove.F1.PvRecsStr
import ConLecheX86.Prove.F10.HoistSpecC16
import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.PinsC16.Str
import ConLecheX86.Isa.LinkTop
import ConLecheX86.Compose.Bridge.BasisNames
import ConLecheX86.Prove.F9.DeclTbl30
import ConLecheX86.Prove.F9.PinListOk
import ConLecheX86.Prove.F9.PinListPass2L
import ConLecheX86.Prove.F9.PinListPass2Lr
import ConLecheX86.Prove.F9.PinListPass2Lt
import ConLecheX86.Prove.F9.LpsEq1
import ConLecheX86.Prove.F9.PinListRl
import ConLecheX86.Prove.F9.PinsB.StdAxiom
import ConLecheX86.Prove.F9.PinsB.TrustCompiler
import ConLecheX86.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.Prove.F9.PinsB.QuotPin
import ConLecheX86.Prove.F9.PinsB.QuotPinHit
import ConLecheX86.Prove.F9.PinCrecV
import ConLecheX86.Prove.F11.G4T.FieldsOf
import ConLecheX86.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.Compose.Bridge.CcvArmsA
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F9.ArmsBridgeEnv
import ConLecheX86.Compose.Bridge.InstallQuotWhole
import ConLecheX86.Prove.Env.InstallVW
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Compose.Bridge.CcvArmsB.Resolve
import ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort
import ConLecheX86.Prove.Kept.LmGet
import ConLecheX86.Prove.Kept.LmPut
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.M4a.Walks
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.UcModel
import ConLecheX86.Prove.F9.UcTopSpec
import ConLecheX86.Prove.Env.LitRes
import ConLecheX86.Prove.F11.Tac
import X86WP.Heap.Extra
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf IM viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt Callees)
open ConLecheX86.F2.Prove.F9.Arms (KeepsDecl KeepsDeclR)
open ConLecheX86.F2.Prove.F9.Arms.Link (QaOut)

namespace ConLecheX86.F2.Compose.Supply.CalleesMapC16

/-- `whnf` at a map's knot view, at the checker's rank. -/
abbrev WhnfAt [XHost] (P : MapAt) (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.whnfC
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV P.M (viewsAt P.M P.Lw P.is n).WL)
      (ConLecheX86.F2.Prove.F7.theKnot (P.M.lim2 n) (ConLecheX86.Model.knotBodiesF2 (P.M.lim2 n)))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "whnf")

/-- **The callees at a map that other rows supply**, each in the form `Callees` asks. -/
structure Rest [XHost] (P : MapAt) (n : Nat) : Prop where
  infer : (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer")
  inferW : (ConLecheX86.F2.Prove.F9.Arms.inferWCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer_body")
  defeq : (ConLecheX86.F2.Prove.F9.Arms.defeqCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")
  mkLZero : (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  lvlEquiv : (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lvl_equiv")
  whnf : WhnfAt P n
  natOp : (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "nat_op_certify")
  byteOp : (ConLecheX86.F2.Prove.F9.Arms.byteOpCR (armsAt P n) (armsAt P n).K.byteOpArmH).Meets 0
    (Kraken.Labels.label! "byte_op_certify")
  divMod : (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin")
  ofList : (ConLecheX86.F2.Prove.F9.Arms.ofListCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_list_gate")
  reducePin : (ConLecheX86.F2.Prove.F9.Arms.reducePinCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "reduce_pin")
  ind : (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
    (Kraken.Labels.label! "ib_check_ind_decl")

structure Supplied [XHost] (P : MapAt) (n : Nat) : Prop where
  find : (ConLecheX86.F2.Prove.F9.Arms.envFindCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "env_find")
  lit : (ConLecheX86.F2.Prove.F9.Arms.litShapeCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lit_shape_ok")
  nodup : (ConLecheX86.F2.Prove.F9.Arms.lpsNodupCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lps_nodup")
  hlb : (ConLecheX86.F2.Prove.F9.Arms.hlbCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")
  allLP : (ConLecheX86.F2.Prove.F9.Arms.allLPCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "all_lparams_defined")
  resolve : (ConLecheX86.F2.Prove.F9.Arms.resolveCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "cv_resolve")
  ensureSort : WhnfAt P n →
    (ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "ensure_sort")
  qa : QaOut (armsAt P n)
  install1 : (ConLecheX86.F2.Prove.F9.Arms.installCR (armsAt P n) 1).Meets 0
    (Kraken.Labels.label! "env_install_axiom")
  install2 : (ConLecheX86.F2.Prove.F9.Arms.installCR (armsAt P n) 2).Meets 0
    (Kraken.Labels.label! "env_install_defn")
  install3 : (ConLecheX86.F2.Prove.F9.Arms.installCR (armsAt P n) 3).Meets 0
    (Kraken.Labels.label! "env_install_thm")
  install4 : (ConLecheX86.F2.Prove.F9.Arms.installCR (armsAt P n) 4).Meets 0
    (Kraken.Labels.label! "env_install_opaque")
  stdAx : (ConLecheX86.F2.Prove.F9.Arms.stdAxCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "std_axiom_ok")
  trust : (ConLecheX86.F2.Prove.F9.Arms.trustCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "trust_compiler_ok")
  ofRed : (ConLecheX86.F2.Prove.F9.Arms.ofRedCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok")

variable [XHost]

theorem callees_at (P : MapAt) (n : Nat) (s : Supplied P n) (h : Rest P n) : Callees (armsAt P n) where
  ccv :=
    { find := s.find
      lit := s.lit
      nodup := s.nodup
      hlb := s.hlb
      allLP := s.allLP
      resolve := s.resolve
      infer := h.infer
      ensureSort := s.ensureSort h.whnf }
  vc :=
    { allLP := s.allLP
      resolve := s.resolve
      infer := h.infer
      inferW := h.inferW
      defeq := h.defeq
      hlb := s.hlb }
  pc :=
    { infer := h.infer
      ensureSort := s.ensureSort h.whnf
      mkLZero := h.mkLZero
      lvlEquiv := h.lvlEquiv }
  qa := s.qa
  natOp := h.natOp
  byteOp := h.byteOp
  divMod := h.divMod
  ofList := h.ofList
  install1 := s.install1
  install2 := s.install2
  install3 := s.install3
  install4 := s.install4
  reducePin := h.reducePin
  stdAx := s.stdAx
  trust := s.trust
  ofRed := s.ofRed
  ind := h.ind

theorem armsX_IM_rest {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (keepsDecl_AW_closed : ∀ V : ConLecheX86.F2.Compose.Views,
      KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (s : ∀ a : CallArgs, Supplied (mapAtOf a) a.b.size)
    (h : ∀ a : CallArgs, Rest (mapAtOf a) a.b.size) :
    ∀ a : CallArgs, ConLecheX86.Prove.F9.Decl.Kind.ArmsX (IM a) 0 :=
  ConLecheX86.F2.Compose.Supply.ArmsAtMap.armsX_IM keepsDecl_AW_closed (ro := ro)
    fun a => callees_at (mapAtOf a) a.b.size (s a) (h a)

end ConLecheX86.F2.Compose.Supply.CalleesMapC16
