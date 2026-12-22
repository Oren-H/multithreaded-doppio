import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Compose.Supply.TailSupply
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.G2.IdxSortsE
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.Prove.F11.Drv.PassFreeze
import ConLecheX86.Prove.Env.TableLemmas
import AsmRead
import ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.Compose.Bridge.MentAnyK
import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.G2.ConsAfterDesc
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.G4.P6Model
import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.G4.P5Lend
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F11.G4.Part144.RecTysOkFv
import ConLecheX86.Prove.F11.Tbl.CtModelAux
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.Prove.F11.G4.P7RoLemmas
import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F11.G4.P7RulesOkModel
import ConLecheX86.Prove.F11.G4.P1TmajAt
import X86WP.Rules.AddrArith
import ConLecheX86.Compose.Bridge.Alloc
import ConLecheX86.Compose.Bridge.OvlKeep
import ConLecheX86.Prove.F11.Blk.CrecMakeKeep
import ConLecheX86.Check.Final
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86Text.F9A2
import ConLecheX86Text.G6b1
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
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.BinLemmas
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
import ConLecheX86Text.Node1
import ConLecheX86.Prove.Nat.FromDec
import ConLecheX86.Prove.Nat.SuccPred
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.Prove.Env.EnvFind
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
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86Text.Lvl1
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
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.RfvC
import X86WP.Core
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
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86Text.F11IotaRead1
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.Iota.AnnIdentK
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.DgenPopLaw
import ConLecheX86Text.F11G4T1
import ConLecheX86Text.F11Class1
import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86Text.IbTpd1
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.G2.BoundE
import ConLecheX86.Prove.F11.G2.ConsEnvKeep
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.LeafGuardC
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Prove.Lvl.Zww
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.Lvl.LvlLemmas
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.Prove.Lvl.LeqFacts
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
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.Prove.Cap.TiersSpec
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F1.PsStrC16Run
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
import ConLecheX86.Compose.Outer
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Compose.OuterFront
import ConLecheX86.Prove.View.WholeLaws
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.M1.Layout
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86Text.Checker5
import ConLecheX86.Check.ClosedCheck
import ConLecheX86.Prove.Kept.LmGet
import ConLecheX86.Prove.Kept.LmPut
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86.Prove.Nat.Big
import ConLecheX86.Prove.Env.InstallQuotRA
import ConLecheX86.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.Prove.F1.PsNatB1Run
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F5c.ILPGoEntry
import ConLecheX86.Prove.F5c.ILPGoApp
import ConLecheX86.Prove.F5c.ILPGoLet
import ConLecheX86.Prove.F5c.ILPGoConst
import ConLecheX86.Prove.F5c.ILPGoOut
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.F5c.CtyAt
import ConLecheX86.Prove.F5c.CvalAt
import ConLecheX86.Prove.Lvl.Subst
import ConLecheX86.Prove.F9.PinCrecV
import ConLecheX86.Prove.F9.PinsB.QuotPin
import ConLecheX86.Prove.F9.PinsB.QuotPinHit
import ConLecheX86.Prove.F9.PinsB.StdAxiom
import ConLecheX86.Prove.F9.PinsB.TrustCompiler
import ConLecheX86.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.Prove.F1.PfNatB1Run
import ConLecheX86.Prove.F1.ObjKnot
import ConLecheX86.Prove.F1.PgMetaProof
import ConLecheX86.Prove.F1.PaIndBuild
import ConLecheX86.Prove.F7.M2c.CtorView
import ConLecheX86.Prove.F11.G4T.FormerTyOut
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound
import ConLecheX86.Prove.F11.Nest.FrameMates
import ConLecheX86.Prove.F11.DreadSlotsEntry
import ConLecheX86.Prove.F11.DreadSlotsLoop
import ConLecheX86.Prove.F11.DreadSlotsPr
import ConLecheX86.Prove.F11.DreadSlotsMs
import ConLecheX86.Prove.F11.DreadSlotsFill
import ConLecheX86.Prove.F11.DreadSlotsNext
import ConLecheX86.Prove.F11.Leaf.FamKey
import ConLecheX86.Prove.F11.Blk.Install
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Compose.Bridge.EnvFindKnot
import ConLecheX86.Prove.F11.Nest.InstType
import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Prove.F9.UcTopSpec
import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.Prove.F9.LpMark
import ConLecheX86.Prove.F9.LpLift
import ConLecheX86.Prove.F9.UcModel
import ConLecheX86.Prove.F11.Tac
import X86WP.Heap.Extra
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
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
import ConLecheX86.Compose.Bridge.B14
import ConLecheX86.Prove.F11.StreamPre
import ConLecheX86.Prove.F11.G2.SumCtorR1
import ConLecheX86.Prove.F11.G2.SumCtorR2
import ConLecheX86.Prove.F11.G2.SumCtorR3
import ConLecheX86.Prove.F11.G2.SumCtorR4
import ConLecheX86.Compose.Bridge.KWofRm
import ConLecheX86.Prove.F11.NestState.KeyIn
import ConLecheX86.Prove.F11.G4T.K53Erase
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.Prove.F11.NestState.AcceptCuts
import ConLecheX86.Prove.F11.NestState.AcceptLemmas
import ConLecheX86.Prove.F11.Nest.GroupCtors
import ConLecheX86.Prove.F11.Nest.FrameSortsLoop
import ConLecheX86.Prove.F11.Nest.Code.IbNestHoles
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.Prove.F11.Nest.Holes
import ConLecheX86.Prove.F11.NestN.PiDomsOcc
import ConLecheX86.Prove.F11.NestN.Root
import ConLecheX86.Prove.F11.NestN.NctxPre
import ConLecheX86.Prove.F11.NestN.NctxRgT
import ConLecheX86.Prove.F11.NestN.PosEntry
import ConLecheX86.Prove.F11.NestN.Pos
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.Prove.F9.UcLinkWhole
import ConLecheX86.Prove.F11.NestOccGo
import ConLecheX86.Prove.F11.Blk.RbLoopsLib
import ConLecheX86.Prove.F11.Blk.RbEndMs
import ConLecheX86.Prove.F11.Blk.TailZShape
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.B22
import ConLecheX86.Compose.Bridge.B24
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.G4.Part144.CbcREntry90Aux
import ConLecheX86.Prove.F11.G4.Part144.CbcSlotAux
import ConLecheX86.Prove.F11.G4.Part144.CbcDsLend
import ConLecheX86.Prove.F11.Nest.LendWE
import ConLecheX86.Prove.F11.G4.P4Spec
import ConLecheX86.Prove.F11.Nest.WEForm
import ConLecheX86.Prove.F11.G4.P3SeedsMajor
import ConLecheX86.Prove.F11.G4.P3SeedsDs
import ConLecheX86.Prove.F11.NestN.Seeds
import ConLecheX86.Prove.F11.G2.CapsR0
import ConLecheX86.Prove.F11.G2.CapsR1
import ConLecheX86.Prove.F11.G2.CapsR2
import ConLecheX86.Prove.F11.G2.CapsR3
import ConLecheX86.Prove.F11.G2.CapsR4
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import ConLecheX86.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.Prove.F11.StreamKCheck
import ConLecheX86.Compose.Supply.FlagsTie
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.Hand.F2.Compose.TierF11MR

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.TailFieldM

theorem tailField_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version9.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (isRecKC : ∀ T : ConLecheX86.F2.Prove.F11.TierI,
      Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G2.ShA))
    (crbIC : ∀ T : ConLecheX86.F2.Prove.F11.TierI, Nat →
      Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Drv.CrbA))
    (ib_check_block_tail_atM :
      (isRecKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0 (Kraken.Labels.label! "ib_is_rec") →
      (∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
        (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound")) →
      (∀ nI : Nat, 128 ≤ nI →
        (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
          (Kraken.Labels.label! "ib_check_idx_sorts")) →
      (∀ nC : Nat,
        (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nC).Meets 0
          (Kraken.Labels.label! "ib_cons_ctors")) →
      (∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check")) →
      (∀ nR : Nat, (crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nR).Meets 0
        (Kraken.Labels.label! "ib_cons_recs_bare")) →
      (∀ nO : Nat, (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nO).Meets 0
        (Kraken.Labels.label! "ovl_pop_to")) →
      (∀ nT : Nat, 32 ≤ nT →
        (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nT).Meets 0
          (Kraken.Labels.label! "ib_check_tables")) →
      (∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
        (∀ (σ : RState) fe x R R32 m M' rP,
          ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
          Dgen.TmLiveG σ.store M' →
          (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
        ∀ nS : Nat, 256 ≤ nS →
          (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
            (Kraken.Labels.label! "ib_stream_recs_check")) →
      ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, SepProp.NoRO
          (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
        (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
        (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
        (nd nB nI nC nG nR nS nO nT : Nat),
        (∀ R b a p, ShapeRd R b a p → FA R a p) →
        (∀ R b a p, ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
        (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
        (∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧
        tas.length = tms.length ∧ (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧
        OutAll.OutRep OV gs ows tas tms) →
        (∀ (σ : RState) fe x R R32 m M rP,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN).V fe x σ →
        Dgen.TmLiveG σ.store M →
        (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR σ.store R m M rP) →
        (ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB ∧ 128 ≤ nI ∧ 192 ≤ nS ∧
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG ∧ 32 ≤ nT) →
        (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
        64 + Vs.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
        ∀ (FAp : FlagsView),
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
        (Kraken.Labels.label! "ib_check_block_tail"))
    (ib_is_rec_closedKM_tierOfM : ∀ {k k_ma k_lh k_ww : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
      XInfixAt ConLecheX86.Text.F2.fn.ib_mentions_any k_ma →
      XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      ∀ (nd : Nat), nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack → 32 ≤ nd →
      (isRecKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (h_bound_atM :
      (∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors")) →
      ∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
        (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound"))
    (idxEC_tierOfM :
      (∀ nI : Nat, 128 ≤ nI →
        (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nI).Meets 0
          (Kraken.Labels.label! "ib_field_sorts")) →
      ∀ nI : Nat, 128 ≤ nI →
        (ConLecheX86.F2.Prove.F11.G2.IdxSorts.idxEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nI).Meets 0
          (Kraken.Labels.label! "ib_check_idx_sorts"))
    (h_cons_atM : ∀ nC : Nat,
      (ConLecheX86.F2.Prove.F11.G2.consEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nC).Meets 0
        (Kraken.Labels.label! "ib_cons_ctors"))
    (h_crb_atM : ∀ nR : Nat, (crbIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nR).Meets 0
      (Kraken.Labels.label! "ib_cons_recs_bare"))
    (h_pop_atM : ∀ nO : Nat,
      (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nO).Meets 0
        (Kraken.Labels.label! "ovl_pop_to"))
    (h_tab_atM : ∀ nT : Nat, 32 ≤ nT →
      (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nT).Meets 0
        (Kraken.Labels.label! "ib_check_tables"))
    (h_recs_c3M : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∃ FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop,
        (∀ (σ : RState) fe x R R32 m M' rP,
          ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x σ →
          Dgen.TmLiveG σ.store M' →
          (∃ tm, InRO R m tm ∧ TmOK M' tm ∧ Dgen.U32In R32 (tmDs tm) M'.ds) → FR32 σ.store R R32 m M' rP) ∧
        ∀ nS : Nat, 256 ≤ nS →
          (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) FR32 nS).Meets 0
            (Kraken.Labels.label! "ib_stream_recs_check"))
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors"))
    (hfs : ∀ nI : Nat, 128 ≤ nI →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nI).Meets 0
        (Kraken.Labels.label! "ib_field_sorts"))
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (h_gen : ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
      (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
        (Kraken.Labels.label! "ib_gen_rec_check")) :
    ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K)
      (hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_tail k → ∀ (BK : BlockRel) (FA : FlagsView)
      (Vs : RecK.ShapeV) (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (OV : OutAll.OutV)
      (nd nB nI nC nG nR nS nO nT : Nat),
      (∀ R b a p, ShapeRd R b a p → FA R a p) →
      (∀ R b a p, ShapeRd R b a p → Vs.ok p a ∧ (ROAcc R → StreamKCheck.VIn Vs R p a ∧ Vs.acc p a)) →
      (∀ R0 b pa p block, BK R0 b pa p block → G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p) →
      (∀ R R32 b o gs, ROCoh R → Dgen.GOut R R32 b o gs → ∃ ows tas tms, InRO R o ows ∧
      tas.length = tms.length ∧ (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) ∧
      OutAll.OutRep OV gs ows tas tms) →
      (∀ (σ : RState) fe x R R32 m M rP,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN).V fe x σ →
      Dgen.TmLiveG σ.store M →
      (∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds) → FR σ.store R m M rP) →
      (ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB ∧ 128 ≤ nI ∧ 192 ≤ nS ∧
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG ∧ 32 ≤ nT) →
      (32 ≤ nd ∧ 96 ≤ nd ∧ 64 + (96 + nB) ≤ nd ∧ 48 + nI ≤ nd ∧ 48 + nC ≤ nd ∧ nG + 128 ≤ nd ∧
      64 + Vs.need ≤ nd ∧ 48 + nR ≤ nd ∧ nS ≤ nd ∧ nO ≤ nd ∧ 64 + nT ≤ nd) →
      ∀ (FAp : FlagsView),
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAp) TailPL TabsQV BK nd).Meets 0
      (Kraken.Labels.label! "ib_check_block_tail") := by
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_is_rec
  obtain ⟨_, p_ma⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_mentions_any
  obtain ⟨_, p_lh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lps_has
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ib_check_block_tail_atM
    (ib_is_rec_closedKM_tierOfM p_ir p_ma p_lh p_ww 32 (by decide) (by decide))
    (h_bound_atM f_ib_check_ctors)
    (idxEC_tierOfM hfs)
    h_cons_atM
    h_gen
    h_crb_atM
    h_pop_atM
    h_tab_atM
    (h_recs_c3M F)

end ConLecheX86.F2.Compose.Supply.TailFieldM

/-! Axiom print (guarded). -/
