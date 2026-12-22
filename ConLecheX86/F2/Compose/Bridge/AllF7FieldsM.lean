import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86Text.Checker2
import AsmRead
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.Prove.F5c.LPLend
import ConLecheX86.Prove.Kept.RuleBodyAtLiveRB
import ConLecheX86.Compose.LinkF8.Rule
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Prove.Kept.WcorePut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.TypePutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.F5c.ILPGoEntry
import ConLecheX86.Prove.F5c.ILPGoApp
import ConLecheX86.Prove.F5c.ILPGoLet
import ConLecheX86.Prove.F5c.ILPGoConst
import ConLecheX86.Prove.F5c.ILPGoOut
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Lvl.Subst
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F7.WhnfCoreBase
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.M3a.RedLink
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.F7.IotaRecD
import ConLecheX86.Prove.F7.IotaRecB
import ConLecheX86.Prove.F7.IotaRecC
import ConLecheX86.Prove.F7.IotaRecA
import ConLecheX86.Prove.F7.IotaRecA2
import ConLecheX86.Prove.F7.IotaRecCDeq
import ConLecheX86.Prove.F7.M2c.CtorView
import ConLecheX86.Prove.F7.ReduceProj
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.SlcLink
import X86WP.Heap.Field
import ConLecheX86.Prove.F7.InstSpine
import ConLecheX86.Prove.F7.IotaCertsFull
import ConLecheX86.Prove.F7.IotaIndexOk
import ConLecheX86.Prove.F7.PiResidual
import ConLecheX86.Prove.F7.FnzWalk
import ConLecheX86.Prove.F7.FnzArms
import ConLecheX86.Prove.Walk.GoPBase
import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.Compose.Bridge.InstListIKnot
import ConLecheX86.Compose.Bridge.Inst1MKnot
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.InstallBlockV
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86Text.F9A2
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
import ConLecheX86Text.Node1
import ConLecheX86.Prove.Nat.FromDec
import ConLecheX86.Prove.Nat.SuccPred
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.Prove.F9.LpsNodup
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
import ConLecheX86.Prove.F1.PiValidate
import ConLecheX86.Prove.F1.ObjC
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PgInd
import ConLecheX86.Prove.F1.PgMeta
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
import ConLecheX86.Prove.F10.BiInit.Cuts
import ConLecheX86.Prove.F10.BiInit.Loop
import ConLecheX86.Prove.F10.BiInit.StepMk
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
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Store.BvarView
import X86WP.Rules.Window
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.RfvC
import X86WP.Core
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
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Prove.Store.WordsSub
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
import ConLecheX86Text.F11G4T1
import ConLecheX86Text.F11Class1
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
import ConLecheX86Text.IbTpd1
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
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
import ConLecheX86.Prove.Walk.LiftGoMeets
import ConLecheX86.Prove.Walk.AbsGoMeets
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
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import ConLecheX86.Prove.Cap.TiersSpec
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F1.PsStrC16Run
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.PinsC16.Str
import ConLecheX86.Isa.LinkTop
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Prove.Kept.XGet
import ConLecheX86.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.Prove.View.Laws.PutLaws
import ConLecheX86.Prove.View.WholeLaws
import ConLecheX86.Prove.View.Laws.FreshEnvCells
import ConLecheX86.Prove.F5c.LiftGap
import ConLecheX86.Prove.F5c.LiftCval
import ConLecheX86.Prove.F7.WcR1EAux
import ConLecheX86.Prove.F7.WcR2
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.Prove.F7.WcLoopAux
import ConLecheX86.Prove.F7.WcProjAux
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.Prove.F7.RecEtaTele
import ConLecheX86.Prove.F7.RecEtaCertM
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Outer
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
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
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
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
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
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge.AllF7FieldsM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## 1. `leaf_guard`: the lift at the map -/

variable [XHost]

def LFrameM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (img : StoreImg2) (tv : StoreTImg)
    (env : ConLecheX86.Prove.Env.EnvImg) (hs : List (BitVec 32)) (k : ConLecheX86.F2.Prove.View.KeptW) (φ : Nat)
    (e : Bool) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗
    ConLecheX86.F2.Prove.View.wT.cells S tv ∗ ConLecheX86.F2.Prove.View.wEnvCells S B env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptRestW M S k ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗
    ConLecheX86.Prove.F7.TowerCell S e

theorem leaf_guard_meetsM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd : Nat)
    (hn : ConLecheX86.F2.Prove.F7.IotaB.Leaf.leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard")) :
    (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "leaf_guard") := by
  refine Contract.Meets.refine hn ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, _hφn, _hφtop, hslack, _hneed⟩ := hargs
  obtain ⟨⟨hsacc, _htacc, _henvacc, _hhacc, hkacc⟩, _, hstk⟩ := hacc
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hk : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2.1
  have hm : ConLecheX86.F2.Prove.View.WholeM.KeptMore M y.fe y.x.kept y.σ := hrep.2.2.2.2.2
  have hwacc : WrOK (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept)
      (8 * (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept).length) := hkacc.2.2.2.2.2.1
  refine ⟨⟨y.σ.store, y.x.img, y.lim, ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept, ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, y.lo⟩,
    LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
        ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim
          (ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept) (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept)
          (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
      LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e
    rw [h14', h15']
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
      ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells, LFrameM, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.View.WholeM.keptRestW]
    xent
  ·
    refine ⟨hrep.1, ?_, ?_, hk.walkLen, hk.stamps, hm.wfit, ?_⟩
    · show (y.σ.store.viewE? t.regs.rdi.toBitVec.toNat).isSome = true
      rw [show t.regs.rdi.toBitVec.toNat = y.a.a from hdi]; exact hla
    · show (y.σ.store.viewE? t.regs.rsi.toBitVec.toNat).isSome = true
      rw [show t.regs.rsi.toBitVec.toNat = y.a.b from hsi]; exact hlb
    · show y.lo.toNat + 32 ≤ y.lim.toNat
      unfold cStackSlack at hslack; omega
  ·
    show RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
      WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧
      WrOK (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) (8 * ConLecheX86.Prove.Walk.aWords) ∧
      StackArea y.lo t.regs.rsp.toBitVec
    rw [h14', h15']
    refine ⟨RdOK.of_wr hsacc.2.1, RdOK.of_wr (hsacc.1.sub 56 8 (by decide)),
      hsacc.1.sub 532 4 (by decide), RdOK.of_wr (hsacc.1.sub 928 8 (by decide)), ?_, hstk⟩
    rw [← hk.walkLen]; exact hwacc
  ·
    intro s
    show (∃∗ r : Bool × BitVec 32 × List (BitVec 64),
        ⌜ConLecheX86.F2.Prove.F7.IotaB.Leaf.GuardPost ⟨y.σ.store, y.x.img, y.lim,
          ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept,
          ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, y.lo⟩ t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
          s.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
          ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim r.2.1
            (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) r.2.2 ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗
        LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e ⊢ _
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun r => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hg => ?_
    obtain ⟨hv, hrax, hlen', hst', -, -⟩ := hg
    rw [show t.regs.rdi.toBitVec.toNat = y.a.a from hdi, show t.regs.rsi.toBitVec.toNat = y.a.b from hsi] at hv
    let x' : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
      ⟨y.x.img, y.x.tv, y.x.env, ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA y.x.kept r.2.1 r.2.2, y.x.hs⟩
    have hk' : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe y.x.img
        (ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA y.x.kept r.2.1 r.2.2) y.σ :=
      ⟨hk.krel, hk.t89, hk.t11, hk.side, hk.leqvVals, hk.inst, hlen', hst', hk.lrel, hk.lbound, hk.lbvLen,
        hk.lbvFit, hk.lbvOK, hk.geom⟩
    refine Entails.sepExists_right r.1 (Entails.sepExists_right y.σ (Entails.sepExists_right x'
      (Entails.sepExists_right y.φ (Entails.pure_right ⟨?_, hrax, ?_, ?_, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_))))
    · show Red.readS (fun st => leafGuardS st y.a.a y.a.b) y.σ = .ok (r.1, y.σ)
      simp only [Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
        StateT.pure, Except.pure, Except.bind]
    · exact ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hk', { hm with }⟩
    · refine ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
      show r.2.2.length = (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept).length
      rw [hlen', hk.walkLen]
    · show ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
          ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim r.2.1
            (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) r.2.2 ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e ⊢
        ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B x' ∗
          KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      rw [h14', h15']
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
        ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells, LFrameM, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.KeptW.lbvI,
        ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.irTailW,
        ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA, x']
      xent

/-! ## 2. `whnf` and `defeq`: the two `KnotWc` entries at the map -/

/-! ## 3. The four fields -/

end ConLecheX86.F2.Compose.Bridge.AllF7FieldsM
