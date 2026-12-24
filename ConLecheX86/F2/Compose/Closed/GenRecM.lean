import ConLecheX86.F2.Compose.Supply.UnresAt
import ConLecheX86.F2.Compose.Supply.CrDoorAt
import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86.F2.Compose.Bridge.MentAnyDoor
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86Text.Version37
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Bridge.MakerLeafM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.NestOccKM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.F11Edges.Part271
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM
import ConLecheX86.F2.Compose.Bridge.FamMakersM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Closed.AllLpM
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.FieldsF4
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.LitShapeKM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.Hand.Compose.NamesFirstClosed
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Compose.Closed.PiDomsEC3
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.ClosedF2
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Compose.Bridge.B17
import ConLecheX86.F2.Compose.Bridge.B20
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.Bridge.EnvLinkW
import ConLecheX86.F2.Compose.Bridge.FormerShape
import ConLecheX86.F2.Compose.Bridge.FoundLiveW
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.Inst1
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Bridge.InstListIKnot
import ConLecheX86.F2.Compose.Bridge.InstListW
import ConLecheX86.F2.Compose.Bridge.InstPisWith
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.LeafAbsA
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MakerW
import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Compose.Bridge.NameNodupI
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.OpenPisModel
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.RfvEraseK
import ConLecheX86.F2.Compose.Bridge.RfvIC
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.StripPisI
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Compose.Closed.MentionsC3
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Closed.has_loose_bvar_in
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.CutTieC3C2
import ConLecheX86.F2.Compose.F11Edges.Part207
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.F2.Compose.LinkF8.Ct
import ConLecheX86.F2.Compose.LinkF8.Rule
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.Placed3.Labels12
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Compose.Supply.PartCcvFacts
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.Values.PartF1
import ConLecheX86.F2.Compose.Values.HpaApply
import ConLecheX86.Prove.F1.PaLet
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F1.ApplyLN
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F1.PaNNum
import ConLecheX86.Prove.F1.PaNStr
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Prove.F1.PaLMax
import ConLecheX86.Prove.F1.PaLParam
import ConLecheX86.Prove.F1.PaLSucc
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Supply.TablesKeepFrV
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.Prove.F1.PaLIMax
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.Prove.F1.PaProj
import ConLecheX86.Prove.F1.PaSort
import ConLecheX86.Prove.F1.PaStrVal
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F1.PgCuts
import ConLecheX86.Prove.F1.PgObj
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import X86WP.Rules.Window
import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.Prove.F10.FrMainREC16
import ConLecheX86.Prove.F10.FrMainRKC16
import ConLecheX86.Prove.F10.BiInit.LiftHot
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F1.PaIndArgs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLeche.Verify.Scan.Proof.Objects
import ConLecheX86.F2.Compose.Supply.FnC16
import ConLecheX86.F2.Compose.CutTieC16
import ConLecheX86.F2.Compose.Placed3C16.Part2
import ConLecheX86.F2.Compose.Placed3C16.Part3
import ConLecheX86.F2.Prove.F10.BiInit.Meets
import ConLecheX86.F2.Prove.F10.BiInit.LiftHot
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.F2.Compose.Bridge.B11More
import ConLecheX86.F2.Prove.F1.PsStrC16Text
import ConLecheX86.F2.Compose.Values.StepF1
import ConLecheX86.F2.Compose.Values.PartF2C3
import ConLecheX86.F2.Compose.Values.F3NodeC3
import ConLecheX86.F2.Compose.Values.Inf3
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Flush.Tiers2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.Env.FactsBits
import ConLecheX86.F2.Prove.Env.FactsLemmas
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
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
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.StateBlock
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PaInd
import ConLecheX86.F2.Prove.F1.PaIndC
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PiKey
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsNatRun
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.PvAlls
import ConLecheX86.F2.Prove.F1.PvCtors
import ConLecheX86.F2.Prove.F1.PvFlags
import ConLecheX86.F2.Prove.F1.PvFlat
import ConLecheX86.F2.Prove.F1.PvNParams
import ConLecheX86.F2.Prove.F1.PvRecs
import ConLecheX86.F2.Prove.F1.PvRecsStr
import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86.F2.Prove.F1.PvUnsafe
import ConLecheX86.F2.Prove.F1.SkipWs
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F10.BiInit.Code
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.MemberCounts
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Code2
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StructUsedLater
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1GetD
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MinorSlot
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.Leaf.FamKey2
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells2
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode2
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel2
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.Nest.WEForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.PdKC
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamKCheck
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.StreamPre
import ConLecheX86.F2.Prove.F11.StreamPreModel
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.StreamRulesCheck
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.F5.InstLiftGoModel
import ConLecheX86.F2.Prove.F5.InstLiftModel
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.EnvLStep
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.App
import ConLecheX86.F2.Prove.F7.Infer.AppApp
import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.F2.Prove.F7.Infer.AppSend
import ConLecheX86.F2.Prove.F7.Infer.AppSio
import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F7.Infer.AppSw
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.F7.Infer.BindDone
import ConLecheX86.F2.Prove.F7.Infer.BindModel
import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.ProjBase
import ConLecheX86.F2.Prove.F7.Infer.ProjModel
import ConLecheX86.F2.Prove.F7.Infer.ProjView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.Infer.Simple
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.IotaRecA2Aux
import ConLecheX86.F2.Prove.F7.IotaRecA2Model
import ConLecheX86.F2.Prove.F7.IotaRecBase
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
import ConLecheX86.F2.Prove.F7.KnotRefine
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.Forms
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.RecEtaCertC
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.SlcModel
import ConLecheX86.F2.Prove.F7.StrLitToCtor
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F9.CrAll
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrBridge
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F9.EsCode
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.LpsNodup
import ConLecheX86.F2.Prove.F9.PinCrecOk
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.F2.Prove.F9.PinCrecV
import ConLecheX86.F2.Prove.F9.PinCvOk
import ConLecheX86.F2.Prove.F9.PinEqCode2
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinEqe2
import ConLecheX86.F2.Prove.F9.PinEqeBase2
import ConLecheX86.F2.Prove.F9.PinEqeEntry2
import ConLecheX86.F2.Prove.F9.PinEqeTwo2
import ConLecheX86.F2.Prove.F9.PinEql2
import ConLecheX86.F2.Prove.F9.PinEqlX2
import ConLecheX86.F2.Prove.F9.PinEqll2
import ConLecheX86.F2.Prove.F9.PinRO.Eqe2
import ConLecheX86.F2.Prove.F9.PinRO.EqeBase2
import ConLecheX86.F2.Prove.F9.PinRO.EqeEntry2
import ConLecheX86.F2.Prove.F9.PinRO.EqeTwo2
import ConLecheX86.F2.Prove.F9.PinRO.Eql2
import ConLecheX86.F2.Prove.F9.PinRO.Eqll2
import ConLecheX86.F2.Prove.F9.PinRO.Spec2
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.F2.Prove.F9.PinsB.QuotHit
import ConLecheX86.F2.Prove.F9.PinsB.QuotPin
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.F9.UcBridge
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
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcSpec
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.UcTopCuts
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
import ConLecheX86.F2.Prove.Kept.LmGet
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LeqText
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.F2.Prove.Nat.And
import ConLecheX86.F2.Prove.Nat.BigLend
import ConLecheX86.F2.Prove.Nat.Binop
import ConLecheX86.F2.Prove.Nat.BinopCode
import ConLecheX86.F2.Prove.Nat.Cmp
import ConLecheX86.F2.Prove.Nat.Divmod
import ConLecheX86.F2.Prove.Nat.FromDecCode
import ConLecheX86.F2.Prove.Nat.GcdLimbs
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.MakeCode
import ConLecheX86.F2.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.Mul1Add
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Nat.Or
import ConLecheX86.F2.Prove.Nat.PowLimbs
import ConLecheX86.F2.Prove.Nat.Shl
import ConLecheX86.F2.Prove.Nat.Shr
import ConLecheX86.F2.Prove.Nat.Sub
import ConLecheX86.F2.Prove.Nat.SuccPredCode
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Nat.ViewCode
import ConLecheX86.F2.Prove.Nat.Xor
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.Init
import ConLecheX86.F2.Prove.Pins.Lines
import ConLecheX86.F2.Prove.Pins.Lit
import ConLecheX86.F2.Prove.Pins.Ref
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.StrC16
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.OpSpec
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BinLemmas
import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.BvarLimit
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.GenVarCode2
import ConLecheX86.F2.Prove.Store.GenVarLemmas2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import ConLecheX86.F2.Prove.Store.MkLListLemmas2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86.F2.Prove.Store.MkLetCode2
import ConLecheX86.F2.Prove.Store.MkLetHdr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkPiCode
import ConLecheX86.F2.Prove.Store.MkProjCode2
import ConLecheX86.F2.Prove.Store.MkProjHdr2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.FreshEnvCells
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.View.Laws.PutLaws
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Walk.Abs1
import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.F2.Prove.Walk.AbsGoC
import ConLecheX86.F2.Prove.Walk.AbsGoCuts
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Prove.Walk.AbsGoRApp
import ConLecheX86.F2.Prove.Walk.AbsGoRBin
import ConLecheX86.F2.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.AbsGoRMiss
import ConLecheX86.F2.Prove.Walk.AbsGoRNotapp
import ConLecheX86.F2.Prove.Walk.AbsGoROut
import ConLecheX86.F2.Prove.Walk.AbsGoStep
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.AbsRange
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Walk.GoPBin
import ConLecheX86.F2.Prove.Walk.GoPEntry
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Walk.GoPLet
import ConLecheX86.F2.Prove.Walk.GoPProj
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.Inst1Model
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftGoCuts
import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Walk.LiftGoModel
import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Prove.Walk.LiftLoose
import ConLecheX86.F2.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Prove.F9.UcLinkWholeR
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkMeets
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed
abbrev GenRecM_grc_S (mentionsAnyHIC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NE)) (pinsEC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA))
    (rulesOfC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), ConLeche.CheckMode → Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G4.P7.RoA)) : Prop :=
  ∀ [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro] (P_ib_class_prefix_binders : ConLecheX86.Text.F2.fn.ib_class_prefix_binders <:+: code) (P_ib_class_rec_tys_ok : ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok <:+: code) (P_ib_class_rules_ok : ConLecheX86.Text.F2.fn.ib_class_rules_ok <:+: code) (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_gen_rec_check k) (hT : ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT T) (nd nPi nSr nNf nCc nB nF nI nLp nLz nFe : Nat) (ndPb ndRt ndRu ncRt : Nat) (hnc : ncRt + 80 ≤ ndRt) (hn : (ConLecheX86.Prove.F11.Pins.pinsSig nPi).need ≤ nd ∧
      (ConLecheX86.Prove.F11.StreamRecs.srSig nSr).need ≤ nd ∧ 32 ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P3.ClassesNfs.sig nNf).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4T.ClassesCtors.ccSig nCc).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4T.FSpec.fySig nB nF nI).need ≤ nd ∧ nLp ≤ nd ∧ nLz ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P6.pbSig (ndPb + 208)).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P5.rtoSig ndRt).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P3.ClassFeR.sig nFe).need ≤ nd ∧
      (ConLecheX86.Prove.F11.G4.P7.rulesOkSig ndRu).need ≤ nd) (hpins : (pinsEC T nPi).Meets 0 (Kraken.Labels.label! "ib_target_pins")) (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nSr).Meets 0
      (Kraken.Labels.label! "ib_class_stream_recs")) (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC _ T.I _).Meets 0
      (Kraken.Labels.label! "ib_large_elim_allowed")) (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (hnfs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T nNf).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs")) (hct : (ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.classesCtorsC T L nCc).Meets 0
      (Kraken.Labels.label! "ib_classes_ctors")) (hft : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0
      (Kraken.Labels.label! "ib_class_former_ty")) (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nLp).Meets 0 (Kraken.Labels.label! "st_mk_lparam")) (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nLz).Meets 0 (Kraken.Labels.label! "st_mk_lzero")) (hfe : (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nFe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r")) (hmot : (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC T ndPb).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty")) (hmt : (ConLecheX86.F2.Prove.F11.G4.P6.mtC T (ndPb + 64)).Meets 0 (Kraken.Labels.label! "ib_class_minor_ty")) (hgrt : (ConLecheX86.F2.Prove.F11.G4.P5.grtC T ncRt).Meets 0 (Kraken.Labels.label! "ib_class_gen_rec_ty")) (hef : (ConLecheX86.F2.Prove.F11.G4.envFindK T ncRt).Meets 0 (Kraken.Labels.label! "env_find")) (hls : (ConLecheX86.F2.Prove.F11.G4.litShapeK T ncRt).Meets 0 (Kraken.Labels.label! "lit_shape_ok")) (hnn : (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T ncRt).Meets 0 (Kraken.Labels.label! "ib_name_nodup")) (hlb : (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T ncRt).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) (hlpd : (ConLecheX86.F2.Prove.F11.allLPK T ncRt).Meets 0 (Kraken.Labels.label! "all_lparams_defined")) (hcr : (ConLecheX86.F2.Prove.F11.constsResolveK T ncRt).Meets 0 (Kraken.Labels.label! "consts_resolve")) (hMH : (mentionsAnyHIC T ncRt).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer")) (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T ncRt).Meets 0 (Kraken.Labels.label! "ensure_sort")) (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq")) (hO : ∀ mode, (rulesOfC T mode ndRu).Meets 0
      (Kraken.Labels.label! "ib_class_rules_of")) (nPop : Nat) (hnPop : nPop ≤ nd) (hpopICN : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nPop).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) (hPL : ConLecheX86.F2.Prove.F11.PopLookup T),
    (ConLecheX86.F2.Prove.F11.Dgen.genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check")
end ConLecheX86.F2.Compose.Closed

namespace ConLecheX86.F2.Compose.Supply.OvlPopM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.OvlPopM
abbrev GenRecM_ovlCellT_S : Prop :=
  ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
end ConLecheX86.F2.Compose.Supply.OvlPopM

namespace ConLecheX86.F2.Compose.Supply.OvlPopM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.OvlPopM
abbrev GenRecM_popLookup_S : Prop :=
  ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
    ConLecheX86.F2.Prove.F11.PopLookup (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
end ConLecheX86.F2.Compose.Supply.OvlPopM

namespace ConLecheX86.F2.Compose.Supply.OvlPopM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.OvlPopM
abbrev GenRecM_ovlPopToN_S : Prop :=
  ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat) {k ke : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k)
    (he : XInfixAt ConLecheX86.Text.Version37.fn.x2_ends ke),
    (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ovl_pop_to")
end ConLecheX86.F2.Compose.Supply.OvlPopM

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_envFindK_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nc : Nat),
    (ConLecheX86.F2.Prove.F11.G4.envFindK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "env_find")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_litShapeK_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hlsb : ∀ {nd : Nat}, 32 ≤ nd → ∀ {k k' : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lit_shape_ok k → XInfixAt ConLecheX86.Text.Version37.fn.pin_eq k' →
      (ConLecheX86.F2.Prove.F11.G4.litShapeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "lit_shape_ok")) (nc : Nat) (hnc : 32 ≤ nc),
    (ConLecheX86.F2.Prove.F11.G4.litShapeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "lit_shape_ok")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_nameNodupIC_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nc : Nat) (hnc : 16 ≤ nc),
    (ConLecheX86.F2.Prove.F11.G4.nameNodupIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_name_nodup")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_hasLooseBVarInK_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (KL : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv _ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)) (nc : Nat),
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_allLPK_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hlpb : ∀ {k nd : Nat}, 96 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      XInfixAt ConLecheX86.Text.Version37.fn.all_lparams_defined k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
      (ConLecheX86.F2.Prove.F9.Resolve.allLPDN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "all_lparams_defined")) (nc : Nat) (hnc : 96 ≤ nc),
    (ConLecheX86.F2.Prove.F11.allLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "all_lparams_defined")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_constsResolveK_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hcrb : ∀ {k k' nd : Nat}, 64 ≤ nd →
      XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve k →
      XInfixAt ConLecheX86.Text.F2.fn.env_find k' →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
      (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "consts_resolve")) (nc : Nat) (hnc : 64 ≤ nc),
    (ConLecheX86.F2.Prove.F11.constsResolveK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "consts_resolve")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_mentionsAnyHIC_S (mentionsAnyHIC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NE)) : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hMHb : ∀ {nd : Nat}, 80 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      ConLecheX86.F2.Compose.Bridge.MentAnyTwo.MentDoor →
        (mentionsAnyHIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) (nc : Nat) (hnc : 80 ≤ nc),
    (mentionsAnyHIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ib_mentions_any")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Supply.G2M
open_if_ns X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G2M
abbrev GenRecM_ensureSortKC_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "whnf")) (nc : Nat) (hnc : 16 ≤ nc),
    (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
      (Kraken.Labels.label! "ensure_sort")
end ConLecheX86.F2.Compose.Supply.G2M

namespace ConLecheX86.F2.Compose.Closed.PartEF
open_if_ns X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed ConLecheX86.F2.Compose.Closed.PartEF
abbrev GenRecM_largeElim_S : Prop :=
  ∀ [XHost] {σ : Type} [IndCtx σ] (f_lvl_zeroness : ∀ {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_zeroness k →
      ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) {k k_z : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_large_elim_allowed k) (p_lvl_zeroness : XInfixAt ConLecheX86.Text.Version37.fn.lvl_zeroness k_z),
    (ConLecheX86.F2.Prove.F11.LargeElim.leC (σ := σ)).Meets 0
      (Kraken.Labels.label! "ib_large_elim_allowed")
end ConLecheX86.F2.Compose.Closed.PartEF

namespace ConLecheX86.F2.Compose.Closed.PiDomsM
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed ConLecheX86.F2.Compose.Closed.PiDomsM
abbrev GenRecM_piDoms_S : Prop :=
  ∀ {ro : Program} (M : LMap) {Lb : Nat} (hM : M.Is Lb),
    ∀ [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nd dI : Nat), 64 + dI ≤ nd → 32 ≤ dI →
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with")
end ConLecheX86.F2.Compose.Closed.PiDomsM

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Model
open_if_ns ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.TargetAbs ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M
abbrev GenRecM_targetAbs_S : Prop :=
  ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k) {kap kla kpi kbv kle kpr kwr : Nat} (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap) (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla) (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi) (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv) (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle) (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr) (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr),
    (targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs")
end ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M

namespace ConLecheX86.F2.Compose.Closed.G4TPremsC3
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Compose (HostOf)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed ConLecheX86.F2.Compose.Closed.G4TPremsC3
abbrev GenRecM_nestOcc_S : Prop :=
  ∀ {ro : Program},
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ")
end ConLecheX86.F2.Compose.Closed.G4TPremsC3

namespace ConLecheX86.F2.Compose.Bridge.MentAnyHM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.MentionsGo (mentAnyC MAArgs EntryAfter EntryOK)
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Bridge ConLecheX86.F2.Compose.Bridge.MentAnyHM
abbrev GenRecM_mentAny_S (mentionsAnyHIC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NE)) : Prop :=
  ∀ [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 80 ≤ nd) (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64) (h : ConLecheX86.F2.Compose.Bridge.MentAnyTwo.MentDoor),
    (mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")
end ConLecheX86.F2.Compose.Bridge.MentAnyHM

namespace ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove.View ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Bridge ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
abbrev GenRecM_leafAbs_S : Prop :=
  ∀ {L2 : ConLecheX86.Model.Lim2} [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k) (nd : Nat) (hnd : 112 ≤ nd) {kap kla kpi kbv kle kpr kwr : Nat} (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap) (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla) (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi) (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv) (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle) (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr) (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr),
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range")
end ConLecheX86.F2.Compose.Bridge.LeafAbsMapM

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open_if_ns ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Bridge ConLecheX86.F2.Compose.Bridge.MakerKnot ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM
abbrev GenRecM_mkFVarIK_S : Prop :=
  ∀ [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry) (nd : Nat),
    (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry
end ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM

namespace ConLecheX86.F2.Compose.Closed.StepRfv
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed ConLecheX86.F2.Compose.Closed.StepRfv
abbrev GenRecM_rfv_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] {dm : Nat} (h32 : 32 ≤ dm) (hlt : dm < 2 ^ 32) (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat),
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm dd
end ConLecheX86.F2.Compose.Closed.StepRfv

namespace ConLecheX86.F2.Compose.Supply.PinsSrM
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.PinsSrM
abbrev GenRecM_sr_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nSr : Nat) (hcv : (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nSr).Meets 0
        (Kraken.Labels.label! "check_constant_val")),
    ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nSr).Meets 0
        (Kraken.Labels.label! "ib_class_stream_recs")
end ConLecheX86.F2.Compose.Supply.PinsSrM

namespace ConLecheX86.F2.Compose.Supply.G4ClassesM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Compose
open_if_ns ConLecheX86.F2.Compose
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open_if_ns ConLecheX86.Compose.Supply
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G4ClassesM
abbrev GenRecM_nfsEC_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (n : Nat) (hn : 464 ≤ n) (hfv : (mkFVarK (TierM.tierOfMR M V).V 0).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) (hhlb : (hlbInK (TierM.tierOfMR M V) 0).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) (hfr : (fvarRangeK (TierM.tierOfMR M V) 112).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) (hrc : (replaceCanonK (TierM.tierOfMR M V) 80).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) (habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK (TierM.tierOfMR M V)).Meets 0 (Kraken.Labels.label! "ib_target_abs")) (hinf : (inferC (TierM.tierOfMR M V).V (TierM.tierOfMR M V).K fuelTop).Meets 0 (Kraken.Labels.label! "infer")) (hdq : (defeqC (TierM.tierOfMR M V).V (TierM.tierOfMR M V).K fuelTop).Meets 0 (Kraken.Labels.label! "defeq")),
    (G4.P3.ClassesNfsE.nfsEC (TierM.tierOfMR M V) n).Meets 0 (Kraken.Labels.label! "ib_classes_nfs")
end ConLecheX86.F2.Compose.Supply.G4ClassesM

namespace ConLecheX86.F2.Compose.Supply.G4ClassesM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Compose
open_if_ns ConLecheX86.F2.Compose
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open_if_ns ConLecheX86.Compose.Supply
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G4ClassesM
abbrev GenRecM_classesCtorsC_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (nd : Nat) (hnd : 848 ≤ nd) (hop : (openPisEC (TierM.tierOfMR M V) 80).Meets 0 (Kraken.Labels.label! "ib_open_pis")) (hno : (nestOccROK (TierM.tierOfMR M V) 96).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) (hfa : (G4T.FieldsAgree.fieldsAgreeEC (TierM.tierOfMR M V) 688).Meets 0
      (Kraken.Labels.label! "ib_class_fields_agree")) (hip : (InstPis.ipwEC (TierM.tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")),
    ∀ L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TierM.tierOfMR M V).V,
      (G4T.ClassesCtors.classesCtorsC (TierM.tierOfMR M V) L nd).Meets 0 (Kraken.Labels.label! "ib_classes_ctors")
end ConLecheX86.F2.Compose.Supply.G4ClassesM

namespace ConLecheX86.F2.Compose.Supply.G4ClassesM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Compose
open_if_ns ConLecheX86.F2.Compose
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open_if_ns ConLecheX86.Compose.Supply
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G4ClassesM
abbrev GenRecM_formerTyC_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (nB nF nI : Nat) (hnF : 112 ≤ nF) (hnI : 32 ≤ nI) (hwh : (whnfC (TierM.tierOfMR M V).V (TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "whnf")) (hfvI : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (TierM.tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (TierM.tierOfMR M V) 32).Meets 0 (Kraken.Labels.label! "inst1_m")) (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (TierM.tierOfMR M V) 80).Meets 0 (Kraken.Labels.label! "st_mk_sort")) (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (TierM.tierOfMR M V) 112).Meets 0 (Kraken.Labels.label! "abs_range")) (hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (TierM.tierOfMR M V) 112).Meets 0 (Kraken.Labels.label! "st_mk_pi")),
    ∀ mode : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC (TierM.tierOfMR M V) mode nB nF nI).Meets 0
        (Kraken.Labels.label! "ib_class_former_ty")
end ConLecheX86.F2.Compose.Supply.G4ClassesM

namespace ConLecheX86.F2.Compose.Supply.G4ClassesM
open_if_ns X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Compose
open_if_ns ConLecheX86.F2.Compose
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open_if_ns ConLecheX86.Compose.Supply
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.G4ClassesM
abbrev GenRecM_feRC_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (nd : Nat),
    (G4.P3.ClassFeR.feRC (TierM.tierOfMR M V) nd).Meets 0 (Kraken.Labels.label! "ib_class_fe_r")
end ConLecheX86.F2.Compose.Supply.G4ClassesM

namespace ConLecheX86.F2.Compose.Supply.CcvEM
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed calleeNeed)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Supply ConLecheX86.F2.Compose.Supply.CcvEM
abbrev GenRecM_ccv_S : Prop :=
  ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : ConLecheX86.F2.Compose.Views) {nc : Nat} (hnc : ccvNeed ≤ nc) (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf")) (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer")) (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in")) (hnat : ConLecheX86.Hand.Prove.Lpu2.Top.allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined")) {nd : Nat} (hndle : nd ≤ calleeNeed) (hsorry : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (s : RState),
      KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x s →
        ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk) (hcvr : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "cv_resolve")),
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val")
end ConLecheX86.F2.Compose.Supply.CcvEM

namespace ConLecheX86.F2.Compose
open_if_ns ConLecheX86.Compose
open_if_ns Kraken.X64.Parser
open_if_ns ConLecheX86.F2.Compose
abbrev GenRecM_lparam_S : Prop :=
  ∀ {ro : Program},
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0
        (Kraken.Labels.label! "st_mk_lparam")
end ConLecheX86.F2.Compose

namespace ConLecheX86.F2.Compose.Closed.RulesOfM
open_if_ns Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Closed
open_if_ns ConLecheX86.F2.Compose ConLecheX86.F2.Compose.Closed ConLecheX86.F2.Compose.Closed.RulesOfM
abbrev GenRecM_rulesOf_S
    (rulesOfC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), ConLeche.CheckMode → Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G4.P7.RoA)) : Prop :=
  ∀ [XHost] {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (F : F2.Compose.KnotM.KnotFnsM M V.WL) (mode : ConLeche.CheckMode) (nd : Nat) (h112 : 112 ≤ nd),
    (rulesOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nd).Meets 0
      (Kraken.Labels.label! "ib_class_rules_of")
end ConLecheX86.F2.Compose.Closed.RulesOfM

namespace ConLecheX86.F2.Compose.Closed.GenRecM

abbrev grc_S := @ConLecheX86.F2.Compose.Closed.GenRecM_grc_S
abbrev ovlCellT_S := @ConLecheX86.F2.Compose.Supply.OvlPopM.GenRecM_ovlCellT_S
abbrev popLookup_S := @ConLecheX86.F2.Compose.Supply.OvlPopM.GenRecM_popLookup_S
abbrev ovlPopToN_S := @ConLecheX86.F2.Compose.Supply.OvlPopM.GenRecM_ovlPopToN_S
abbrev envFindK_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_envFindK_S
abbrev litShapeK_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_litShapeK_S
abbrev nameNodupIC_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_nameNodupIC_S
abbrev hasLooseBVarInK_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_hasLooseBVarInK_S
abbrev allLPK_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_allLPK_S
abbrev constsResolveK_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_constsResolveK_S
abbrev mentionsAnyHIC_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_mentionsAnyHIC_S
abbrev ensureSortKC_S := @ConLecheX86.F2.Compose.Supply.G2M.GenRecM_ensureSortKC_S
abbrev largeElim_S := @ConLecheX86.F2.Compose.Closed.PartEF.GenRecM_largeElim_S
abbrev piDoms_S := @ConLecheX86.F2.Compose.Closed.PiDomsM.GenRecM_piDoms_S
abbrev targetAbs_S := @ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M.GenRecM_targetAbs_S
abbrev nestOcc_S := @ConLecheX86.F2.Compose.Closed.G4TPremsC3.GenRecM_nestOcc_S
abbrev mentAny_S := @ConLecheX86.F2.Compose.Bridge.MentAnyHM.GenRecM_mentAny_S
abbrev leafAbs_S := @ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.GenRecM_leafAbs_S
abbrev mkFVarIK_S := @ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.GenRecM_mkFVarIK_S
abbrev rfv_S := @ConLecheX86.F2.Compose.Closed.StepRfv.GenRecM_rfv_S
abbrev sr_S := @ConLecheX86.F2.Compose.Supply.PinsSrM.GenRecM_sr_S
abbrev nfsEC_S := @ConLecheX86.F2.Compose.Supply.G4ClassesM.GenRecM_nfsEC_S
abbrev classesCtorsC_S := @ConLecheX86.F2.Compose.Supply.G4ClassesM.GenRecM_classesCtorsC_S
abbrev formerTyC_S := @ConLecheX86.F2.Compose.Supply.G4ClassesM.GenRecM_formerTyC_S
abbrev feRC_S := @ConLecheX86.F2.Compose.Supply.G4ClassesM.GenRecM_feRC_S
abbrev ccv_S := @ConLecheX86.F2.Compose.Supply.CcvEM.GenRecM_ccv_S
abbrev lparam_S := @ConLecheX86.F2.Compose.GenRecM_lparam_S
abbrev rulesOf_S := @ConLecheX86.F2.Compose.Closed.RulesOfM.GenRecM_rulesOf_S

section H_pins
open X86WP (XHost XInfixAt)
abbrev pins_S (pinsEC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
    X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA)) : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nPi : Nat), 16 ≤ nPi →
    (pinsEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nPi).Meets 0 (Kraken.Labels.label! "ib_target_pins")
end H_pins

section H_hand
open X86WP (XHost XInfixAt)

abbrev motive_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (nd nm nM : Nat), nm + 48 ≤ nd → nM + 48 ≤ nd → 40 ≤ nd → 80 ≤ nM →
    nM + 464 ≤ ConLecheX86.Prove.F7.cStackSlack →
    (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_gen_motive_ty")

abbrev grtTy_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (nd : Nat), 144 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4.P5.grtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rec_ty")

abbrev minor_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (nd : Nat), 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4.P6.mtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (nd + 64)).Meets 0
      (Kraken.Labels.label! "ib_class_minor_ty")

abbrev ipw_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ (nd : Nat), 32 ≤ nd →
    (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")

abbrev fieldsAgree_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (_hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (nd nn ndt nd1 nd2 : Nat) (_hn : 64 + nn ≤ nd) (_ht : ndt + 112 ≤ nd) (_hn1 : 64 + nd1 ≤ nn)
    (_hn2 : 64 + nd2 ≤ nn)
    {nde ndc ndp ndn ndt' ndr dg : Nat}
    (_hk5 : 160 + nde ≤ nd2 ∧ 160 + ndc ≤ nd2 ∧ 160 + ndp ≤ nd2 ∧ 160 + ndn ≤ nd2 ∧ 160 + ndt' ≤ nd2 ∧
      80 + ndr ≤ nde)
    (_hndr : 80 ≤ ndr) (_hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) (_hndn : 96 ≤ ndn)
    (nl nf np : Nat) (_hnl : 80 + nl ≤ ndt') (_hnf : 80 + nf ≤ ndt') (_hnp : 80 + np ≤ ndt')
    (_hnl96 : 96 ≤ nl)
    (nh nr nc : Nat) (_hnh : 128 + nh ≤ np) (_hnr : 128 + nr ≤ np) (_hnc : 128 + nc ≤ np)
    (_hna : 128 + ConLecheX86.Prove.F11.TargetAbs.taNeed ≤ np) (_hnr80 : 112 ≤ nr) (_hnc80 : 80 ≤ nc)
    (_hinf : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer"))
    (_hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "defeq"))
    (_hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with")),
    (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC T nd).Meets 0
      (Kraken.Labels.label! "ib_class_fields_agree")

end H_hand

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

abbrev openPisEC_c3M_S : Prop :=
  ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 80 ≤ nd →
    (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis")

theorem gen_rec_check_atM
    (pinsEC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
      X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA))
    (rulesOfC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), ConLeche.CheckMode → Nat →
      X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.G4.P7.RoA))
    (mentionsAnyHIC : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI), Nat →
      X86WP.Mech.Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.NE))
    (h_grc : grc_S mentionsAnyHIC pinsEC rulesOfC) (h_ovlCellT : ovlCellT_S) (h_popLookup : popLookup_S) (h_ovlPopToN : ovlPopToN_S)
    (h_pins : pins_S pinsEC) (h_sr : sr_S) (h_ccv : ccv_S)
    (h_envFindK : envFindK_S) (h_litShapeK : litShapeK_S) (h_nameNodupIC : nameNodupIC_S)
    (h_hasLooseBVarInK : hasLooseBVarInK_S) (h_allLPK : allLPK_S) (h_constsResolveK : constsResolveK_S)
    (h_mentionsAnyHIC : mentionsAnyHIC_S mentionsAnyHIC) (h_ensureSortKC : ensureSortKC_S) (h_mentAny : mentAny_S mentionsAnyHIC)
    (h_nfsEC : nfsEC_S) (h_classesCtorsC : classesCtorsC_S) (h_formerTyC : formerTyC_S) (h_feRC : feRC_S)
    (h_largeElim : largeElim_S) (h_lparam : lparam_S) (h_leafAbs : leafAbs_S)
    (h_openPisEC_c3M : openPisEC_c3M_S) (h_nestOcc : nestOcc_S)
    (h_mkFVarIK : mkFVarIK_S) (h_targetAbs : targetAbs_S) (h_rfv : rfv_S)
    (h_motive : motive_S) (h_minor : minor_S) (h_grtTy : grtTy_S) (h_ipw : ipw_S)
    (h_fieldsAgree : fieldsAgree_S) (h_piDoms : piDoms_S) (h_rulesOf : rulesOf_S rulesOfC) :
    ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check") := by
  intro _ ro _ M Lb hM V F nG hfl
  have hcc : ConLecheX86.F2.Prove.F9.Arms.ccvNeed = 2096 := by decide
  have hG : 2128 ≤ nG := by omega
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Class1_ib_gen_rec_check
  obtain ⟨_, hkpop⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_ovl_pop_to
  obtain ⟨_, hkxe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  obtain ⟨_, h_lz⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, h_gf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  obtain ⟨_, h_le⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4_1_ib_large_elim_allowed
  obtain ⟨_, h_z⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_zeroness
  obtain ⟨_, h_hl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
  obtain ⟨_, h_ms⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_lp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_all_lparams_defined
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, h_lpu⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, h_lpu2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  obtain ⟨_, h_uc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_unres_class
  obtain ⟨_, h_cr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, h_ef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, h_rw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_res_mark
  obtain ⟨_, h_ar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_abs_range
  obtain ⟨_, h_mf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_pj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_fr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_fvar_range
  obtain ⟨_, h_abs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Class1_ib_target_abs
  obtain ⟨_, h_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  have hww := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h_ww
  have hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC _ (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _).Meets 0
      (Kraken.Labels.label! "ib_large_elim_allowed") :=
    @h_largeElim _ RState (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
      (fun h => (ConLecheX86.F2.Compose.allF4_of ConLecheX86.Text.Version37.code ro V).lvl_zeroness h) _ _ h_le h_z
  have hV : (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  have har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "abs_range") :=
    h_leafAbs M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV h_ar 112 (Nat.le_refl 112)
      h_app h_lam h_pi h_bv h_let h_pj h_ww
  have hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis") :=
    h_openPisEC_c3M (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      (Nat.le_refl 80)
  have hno : (ConLecheX86.F2.Prove.F11.nestOccROK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 96).Meets 0
      (Kraken.Labels.label! "ib_nest_occ") :=
    ConLecheX86.F2.Compose.Bridge.NestOccKM.nestOccROK_of_nestOccKM_fit M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (Nat.le_refl 96) (h_nestOcc (ro := ro))
  have hfvC := ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h_mf h_gf
  have hfv : (ConLecheX86.F2.Prove.F7.mkFVarK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V 0).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M V.WL hfvC 0
  have hfvI : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") :=
    h_mkFVarIK M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hfvC 32
  have Lbv : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
  have hhlb : (ConLecheX86.F2.Prove.F11.hlbInK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 0).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in") :=
    ConLecheX86.F2.Compose.F11Edges.Part271.edge_ib_target_params_defeq__has_loose_bvar_in
      (fun hk => ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 hk)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_hl 0 Lbv
  have hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
      (Kraken.Labels.label! "ib_fvar_range") :=
    ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarRangeK_of_door M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (Nat.le_refl 112)
      (@ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarDoor_of _ _ RState
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _ h_fr)
  have hrc : (ConLecheX86.F2.Prove.F11.replaceCanonK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_replace_fvars") :=
    ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceCanonK_of_door M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (dm := 32) (Nat.le_refl 80)
      (by unfold ConLecheX86.Prove.F7.cStackSlack; omega)
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL)
      (h_rfv (ro := ro) (dm := 32) (Nat.le_refl 32) (by decide))
  have habs : (ConLecheX86.F2.Prove.F11.TargetAbs.targetAbsK (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_target_abs") :=
    h_targetAbs M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV h_abs
      h_app h_lam h_pi h_bv h_let h_pj h_ww
  have hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Bridge.FamMakersM.inst1_supplyM
      hM V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (c := 32) (Nat.le_refl 32)
      h_app h_bv h_lam h_pi h_let h_pj h_ww h_ir
  have hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "ib_inst_pis_with") :=
    h_ipw (ro := ro) M hM V (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 32 (Nat.le_refl 32)
  have hmot : (ConLecheX86.F2.Prove.F11.G4.P2.motiveTyIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_gen_motive_ty") :=
    h_motive (ro := ro) M hM V 128 64 80 (by omega) (by omega) (by omega) (Nat.le_refl 80)
      (by unfold ConLecheX86.Prove.F7.cStackSlack; omega)
  have hmt : (ConLecheX86.F2.Prove.F11.G4.P6.mtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (128 + 64)).Meets 0
      (Kraken.Labels.label! "ib_class_minor_ty") :=
    h_minor (ro := ro) M hM V 128 (by omega)
  have hgrt : (ConLecheX86.F2.Prove.F11.G4.P5.grtC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 144).Meets 0
      (Kraken.Labels.label! "ib_class_gen_rec_ty") :=
    h_grtTy (ro := ro) M hM V 144 (Nat.le_refl 144)
  have hO : ∀ mode, (rulesOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 112).Meets 0
      (Kraken.Labels.label! "ib_class_rules_of") :=
    fun mode => h_rulesOf (ro := ro) M hM V F mode 112 (Nat.le_refl 112)
  have hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 432).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with") :=
    h_piDoms (ro := ro) M hM V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 432 32 (by omega) (Nat.le_refl 32)
  have hfa : (ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.fieldsAgreeEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 688).Meets 0
      (Kraken.Labels.label! "ib_class_fields_agree") :=
    h_fieldsAgree (ro := ro) M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
      688 624 0 432 560 (by omega) (by omega) (by omega) (by omega)
      (nde := 160) (ndc := 0) (ndp := 0) (ndn := 96) (ndt' := 400) (ndr := 80) (dg := 0)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) (by omega)
      96 0 320 (by omega) (by omega) (by omega) (by omega)
      0 112 80 (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F)
      (ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop M V.WL F) hpd
  exact h_grc (code := ConLecheX86.Text.Version37.code) (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_prefix_binders
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_rec_tys_ok
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_rules_ok
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) hk
    (h_ovlCellT M V)
    nG 16 2096 464 848 0 112 32 0 0 0 128 224 112 144 (by omega)
    ⟨Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG, by omega,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG, by omega, by omega,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG,
      Nat.le_trans (m := 2128) (Nat.le_of_ble_eq_true rfl) hG⟩
    (h_pins (ro := ro) M V 16 (Nat.le_refl 16))
    (h_sr (ro := ro) M V 2096
      (h_ccv (ro := ro) M V (nc := 2096) (by decide)
        (fun hk => ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk)
        (ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F)
        (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F)
        (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 h_hl)
        (ConLecheX86.Hand.Prove.Lpu2.Top.all_lparams_defined_meets_u2 h_lp h_lpu h_lpu2
          (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro)) hww)
        (nd := ConLecheX86.F2.Prove.F9.Arms.calleeNeed) (Nat.le_refl _)
        (fun _ _ _ h => ConLecheX86.F2.Prove.View.sorryLive_of_hOKW h.1 h.2.2.2.1)
        (let ⟨_, hb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
        let ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hb
        ConLecheX86.F2.Prove.F9.CrHrunM.cv_resolve_meets_viewMR M (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (by decide) V.WL hV
          (by rw [ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text]; exact h_uc) h_cr q.cr h_ef
          (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro))
          (ConLecheX86.F2.Compose.Supply.UnresAt.unres_at (ro := ro))
          (ConLecheX86.F2.Prove.Kept.Fresh.X.resMarkX_meets_text h_rw) hww
          ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.clear_ok ConLecheX86.F2.Compose.Supply.ZeroWords.leaf_ok)))
    hle
    (ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ro))
    (h_nfsEC (ro := ro) M V 464 (Nat.le_refl 464) hfv hhlb hfr hrc habs
      (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F)
      (ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop M V.WL F))
    (h_classesCtorsC (ro := ro) M V 848 (Nat.le_refl 848) hop hno hfa hip
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)))
    (h_formerTyC (ro := ro) M V 0 112 32 (Nat.le_refl 112) (Nat.le_refl 32)
      (ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Model.knotFuel) hfvI hi1
      (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 h_ms h_gf) 80) har
      (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV
        (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi) 112))
    (ConLecheX86.F2.Compose.Bridge.MakerLeafM.leafMkLParamKM_of_mkLParamC M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV (h_lparam (ro := ro)) 0)
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkLZeroK_of_mkLZeroCM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV 0 (Nat.le_refl 0)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets h_lz
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf)))
    (h_feRC (ro := ro) M V 0)
    hmot hmt hgrt
    (h_envFindK (ro := ro) M V 144)
    (h_litShapeK (ro := ro) M V
      (fun hnd => ConLecheX86.F2.Compose.Bridge.LitShapeKM.lit_shape_ok_meetsKM_closed M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hnd) 144 (by decide))
    (h_nameNodupIC (ro := ro) M V 144 (by decide))
    (h_hasLooseBVarInK (ro := ro) M V (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL) 144)
    (h_allLPK (ro := ro) M V
      (fun hnd _ hk _ => ConLecheX86.F2.Compose.Closed.OfM.all_lparams_defined_closedM
        (code := ConLecheX86.Text.Version37.code) (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
        ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) M _ hnd V.WL hV hk
        (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))) 144 (by decide))
    (h_constsResolveK (ro := ro) M V
      (fun hnd _ _ _ => (ConLecheX86.F2.Compose.Supply.crDoor_at ro).knot M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hnd) 144 (by decide))
    (h_mentionsAnyHIC (ro := ro) M V
      (fun hnd hw => h_mentAny M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hV hnd hw)
      144 (by decide))
    (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F)
    (h_ensureSortKC (ro := ro) M V (ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop M V.WL F) 144 (by decide))
    (ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop M V.WL F)
    hO
    0 (Nat.zero_le nG)
    (h_ovlPopToN M V 0 hkpop hkxe)
    (h_popLookup M V)

end ConLecheX86.F2.Compose.Closed.GenRecM
