import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.MkAppNKG4
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.Kept.Direct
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
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86.Prove.F9.PinsB.QuotHit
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
import ConLecheX86.Prove.F1.PsLinesPbody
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
import ConLecheX86.Prove.Store.MkBVar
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
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.RfvC
import X86WP.Core
import AsmRead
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
import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F7.Knot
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
import ConLecheX86.Prove.Lvl.Zww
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
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F0.LayoutJoinM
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
import ConLecheX86.F2.Flush.Tiers2
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.PinCells
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Compose.Bridge.G4MkSort
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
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
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F9.EsCode
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.LeafGuardC
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86Text.Checker2
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F7.WhnfCoreBase
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.M3a.RedLink
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.Compose.Bridge.B13
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.PushLemmas
import ConLecheX86.Prove.Env.LitRes
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.InstallBlock
import ConLecheX86.Prove.Env.InstallBlockV
import ConLecheX86.Prove.Env.InstallQuot
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Compose.Bridge.LeafMakersA
import ConLecheX86.Compose.Bridge.MakerStr
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Compose.Bridge.KWofRm
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.Prove.F11.Blk.ReadBlockC

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.F11Edges.G3M
open_if_ns ConLecheX86.Compose.F11Edges.G3M
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

variable [XHost]

/-! ## `mk_app_n`: the field in group 4's knot form at the map's tier -/

theorem mkAppNK_g4_atM (M : LMap) {V : Views}
    (f_mk_app_n : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dg k : Nat},
      XInfixAt ConLecheX86.Text.Version9.fn.mk_app_n k →
      ConLecheX86.Prove.Store.TablesKeep2 T → dg + 32 < 2 ^ 64 →
      (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n"))
    (T : F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M V.WL) {k : Nat}
    (p_mk_app_n : XInfixAt ConLecheX86.Text.Version9.fn.mk_app_n k) {nd : Nat} (hnd : 32 ≤ nd) :
    (F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  have keep : ConLecheX86.Prove.Store.TablesKeep2 T.V.T := by
    rw [hV]; exact ConLecheX86.Prove.Store.storeT2_keep
  exact ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_g4_of_meets (dg := 0) (by omega) (f_mk_app_n p_mk_app_n keep (by omega))

theorem edge_ib_class_gen_rec_ty__mk_app_nM (M : LMap) {V : Views}
    (f_mk_app_n : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dg k : Nat},
      XInfixAt ConLecheX86.Text.Version9.fn.mk_app_n k →
      ConLecheX86.Prove.Store.TablesKeep2 T → dg + 32 < 2 ^ 64 →
      (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n"))
    (T : F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M V.WL) {k : Nat}
    (p_mk_app_n : XInfixAt ConLecheX86.Text.Version9.fn.mk_app_n k) {nc : Nat} (hnc : 32 ≤ nc) :
    (F2.Prove.F11.G4.mkAppNK T nc).Meets 0 (Kraken.Labels.label! "mk_app_n") :=
  mkAppNK_g4_atM M (V := V) f_mk_app_n T hV p_mk_app_n hnc

/-! ## `st_mk_nanon` and `st_mk_fvar` -/

theorem edge_ib_tmaj_at__st_mk_nanonM (M : LMap)
    (f_st_mk_nanon : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k →
      F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon")) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (p_st_mk_nanon : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k) (nm : Nat) :
    (F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") :=
  ConLecheX86.F2.Compose.Bridge.MakerKM.mkNAnonI_of_mkNAnonCM M L T hV (α := Unit)
    ConLecheX86.Prove.F11.G4.resNm (fun _ _ _ h1 h2 => ⟨h1, h2⟩) nm (Nat.zero_le nm) (f_st_mk_nanon p_st_mk_nanon)

theorem edge_ib_class_gen_rec_ty__st_mk_fvarM (M : LMap)
    (f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar")) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_fvar k) (nc : Nat) :
    (F2.Prove.F7.mkFVarK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  rw [hV]; exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M L (f_st_mk_fvar p_st_mk_fvar) nc

/-! ## `ib_gen_slot_var`: `st_mk_fvar` and G4's `st_mk_lzero` -/

theorem mkLZeroK_G4M (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) {d : Nat}
    {e : Int64} (hd : d ≤ nd) (hc : F2.Prove.F10.Mk0.mkLZeroC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.G4.mkLZeroK T nd).Meets 0 e := by
  show (rmC T.V { regs := fun _ _ _ => True, res := G4.resLv, need := nd }
    (fun _ _ _ => @zeroLevelF2 RState T.I) fuelTop).Meets 0 e
  exact ConLecheX86.F2.Compose.Bridge.MakerKM.mk0K_of_mk0CM M L T.V hV (.l .zero) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.l .zero) = [2] from rfl]; exact hw)
    (α := Unit) { regs := fun _ _ _ => True, res := G4.resLv, need := nd }
    (fun _ _ _ => @zeroLevelF2 RState T.I) fuelTop
    (fun _ _ _ _ _ _ hint => ConLecheX86.F2.Compose.Bridge.MakerK.intern_of T rfl hint)
    (fun _ _ _ _ hwf hint hr => ⟨hr, by
      show (Store.decodeL _ _).isSome = true
      rw [(ConLecheX86.Link.mkLZero2_spec hwf hint).2.2]; rfl⟩) hd hc

theorem edge_ib_gen_slot_var__st_mk_fvarM (M : LMap)
    (f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_fvar k) :
    (F2.Prove.F7.mkFVarK T.V nm).Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  rw [hV]
  exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M L (f_st_mk_fvar hk) nm

theorem edge_ib_gen_slot_var__st_mk_lzeroM (M : LMap)
    (f_st_mk_lzero : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_lzero k →
      F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) (nm : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_lzero k) :
    (F2.Prove.F11.G4.mkLZeroK T nm).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  mkLZeroK_G4M M L T hV nm (Nat.zero_le _) (f_st_mk_lzero hk)

/-! ## `st_mk_app` and `st_mk_lam` through `MakerAppM` -/

theorem edge_ib_class_gen_rec_ty__st_mk_appM (M : LMap)
    (f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k →
      MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nc : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k) :
    (F2.Prove.F7.mkAppK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  rw [hV]; exact ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M L (f_st_mk_app hk) nc

theorem edge_ib_class_gen_rule__st_mk_appM (M : LMap)
    (f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k →
      MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k) :
    (F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  rw [hV]; exact ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M L (f_st_mk_app hk) nd

theorem edge_ib_class_gen_rule__st_mk_lamM (M : LMap)
    (f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.st_mk_lam k →
      ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_lam k) :
    (F2.Prove.F7.mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam") := by
  rw [hV]; exact ConLecheX86.F2.Compose.Bridge.MakerAppM.mkLamK_of_mkLamCM M L (f_st_mk_lam hk) nd

/-! ## Tie-backs at `M := full` -/

end ConLecheX86.F2.Compose.F11Edges.G3M
