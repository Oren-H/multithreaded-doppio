import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.Prove.F10.FrMainREC16
import ConLecheX86.Prove.F10.FrMainRKC16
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
import AsmRead
import ConLecheX86.Prove.F1.PsLinesNext
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi
import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.Prove.F1.PsLinesPbody
import ConLecheX86.Prove.F1.PsStrC16Run
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.Prove.F1.PgCuts
import ConLecheX86.Prove.F1.PgObj
import ConLecheX86.Prove.F1.PaIndArgs
import ConLecheX86.Prove.F1.PvRecsStr
import ConLecheX86.Prove.F10.BiInit.Cuts
import ConLecheX86.Prove.F10.BiInit.Loop
import ConLecheX86.Prove.F10.BiInit.StepMk
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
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
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Store.BvarView
import X86WP.Rules.Window
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.PinsC16.Str
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86.Prove.PinsC16.SArr
import ConLecheX86.Prove.PinsC16.MkWhole
import ConLecheX86.Prove.PinsC16.Op
import ConLecheX86.Prove.PinsC16.DumpEntry
import ConLecheX86.Prove.PinsC16.Variant
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.F1.PsNatB1Run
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
import ConLecheX86.Prove.Kept.WcoreGet
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Walk.Wrap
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
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.InstallBlock
import ConLecheX86.Prove.Env.InstallBlockV
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Prove.Store.MakersVC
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
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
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
import ConLecheX86.Isa.LinkTop
import ConLecheX86.Prove.F1.PfNatB1Run
import ConLecheX86.Prove.F1.ObjKnot
import ConLecheX86.Prove.F1.PgMetaProof
import ConLecheX86.Prove.F1.PaIndBuild

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_STACK_LO C_BIH)
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (BiTabs RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrameJ (FrFJ)

namespace ConLecheX86.Compose.FrPost.FrMainBlockJ

/-! ## One contract over an indexed family -/

/-- **The family `c` as one contract**: the ghost is a pair of the index and the member's ghost, and every field is
the member's at that index. -/
def sigC {I : Type} {A : I → Type} (c : ∀ n, Contract (A n)) : Contract (Σ n, A n) where
  pre p t := (c p.1).pre p.2 t
  args p t := (c p.1).args p.2 t
  post p t s := (c p.1).post p.2 t s
  res p t s := (c p.1).res p.2 t s
  ends p t a s := (c p.1).ends p.2 t a s
  acc p t := (c p.1).acc p.2 t

/-- **A family that meets every member meets `sigC`**: `Contract.Meets` is a statement for every ghost, and the
ghost of `sigC` is a member's ghost with its index. -/
theorem sigC_meets [XHost] {I : Type} {A : I → Type} {c : ∀ n, Contract (A n)} {d : Nat} {entry : Int64}
    (h : ∀ n, (c n).Meets d entry) : (sigC c).Meets d entry := by
  rintro ⟨n, x⟩ R ra t hcall hargs hacc hst
  exact h n x R ra t hcall hargs hacc hst

/-! ## `fr_main` at every cap -/

/-! ## The ghost's field equations -/

/-- **The field values `FrPreJ.fr_preJ` asks of the ghost**, per call. At `FrPreGhostFcC16.xgFcC16 (mapOf a) ..` each
is `rfl` (that file's `xgFcC16_*`). -/
structure XgJ [XHost] (T : BiTabs) (a : CallArgs) (x : Args T (lineFc (mapOf a).cStrbuf) hoistV) : Prop where
  ids : x.ids = ConLecheX86.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a)
  wi : x.wi = ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a) (Wof a)
    (ConLecheX86.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a))
  o : x.o = ConLecheX86.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a)
  hi : x.hi = ConLecheX86.Compose.Bridge.FrPreHcellsC16.hiOf a
  i0 : x.i0 = 0#64
  pa : x.pa = a.pins
  pl : x.pl = BitVec.ofNat 64 a.pb.size
  c0 : x.c0 = 0#64
  d0 : x.d0 = 0#64
  bimg : x.bi.img = ConLecheX86.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size
  bhs : x.bi.hs = List.replicate C_BIH (0 : BitVec 32)
  bbt : x.bi.bt = 0#64
  bbf : x.bi.bf = 0#64
  tb : x.tb = at' (Wof a) (mapOf a).tail
  pb : x.pb = (mapOf a).cPbuf
  inA : x.inA = a.inp
  inB : x.inB = bytesOf a.b

/-- TAIL's size is below `2 ^ 32` in the map `ofL L` chooses, for every `L`. -/
theorem cPbuf_ofL (L : Nat) : (ConLecheX86.Prove.F0.LayoutMap.ofL L).cPbuf < 2 ^ 32 := by
  unfold ConLecheX86.Prove.F0.LayoutMap.ofL
  split
  · show ConLecheX86.Model.Layout.C_PBUF < 2 ^ 32
    decide
  · show ConLecheX86.Model.Layout.C_PBUF_SM < 2 ^ 32
    decide

/-- bi_init's ghost at the entry, at `mapOf a`: `FrPreGhostM.biGM (mapOf a)`'s values. -/
def biJ [XHost] (T : BiTabs) (vi : T.V.Img) (a : CallArgs) : ConLecheX86.Prove.F10.BiInit.Args T where
  st := ConLecheX86.Model.Store.empty (mapOf a).arenaLimit
  img := ConLecheX86.Prove.F0.LayoutM.img0M (mapOf a) (Wof a) a.b.size
  vi := vi
  hs := List.replicate C_BIH 0
  bt := 0#64
  bf := 0#64
  ws := ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)
  bs := ConLecheX86.Model.Builtin.biStrs
  H0 := ConLecheX86.Model.Builtin.emptyH
  fl0 := []
  g0 := ⟨ConLecheX86.Link.emptyG, []⟩

/-- **The ghost of a call at the capped hoist view**, over the call's tables `TT (mapOf a)`. -/
def xgJ [XHost] (TT : ConLecheX86.Prove.F0.LayoutMap.LMap → BiTabs) (vi : ∀ a, (TT (mapOf a)).V.Img)
    (a : CallArgs) : Args (TT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV where
  bi := biJ (TT (mapOf a)) (vi a) a
  ids := ConLecheX86.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a)
  wi := ConLecheX86.Prove.F9.FrPreLCellsM.wiOf (mapOf a) (Wof a)
    (ConLecheX86.Compose.Values.FrPreDeclM.declImg0 (mapOf a) (Wof a))
  tb := at' (Wof a) (mapOf a).tail
  pb := (mapOf a).cPbuf
  hpb := cPbuf_ofL (ConLecheX86.Prove.F9.ClCheck.Lof a)
  inA := a.inp
  inB := bytesOf a.b
  i0 := 0#64
  o := ConLecheX86.Compose.Bridge.FrPreJ.orderGhostJ (mapOf a) (Wof a)
  hi := ConLecheX86.Compose.Bridge.FrPreHcellsC16.hiOf a
  pa := a.pins
  pl := BitVec.ofNat 64 a.pb.size
  c0 := 0#64
  d0 := 0#64

/-- `xgJ` has every field `FrPreJ.fr_preJ` asks for, each by `rfl`. -/
theorem xgJ_ok [XHost] (TT : ConLecheX86.Prove.F0.LayoutMap.LMap → BiTabs) (vi : ∀ a, (TT (mapOf a)).V.Img)
    (a : CallArgs) : XgJ (TT (mapOf a)) a (xgJ TT vi a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The block -/

variable [XHost]

/-! ## The post per call, and the block with it -/

open ConLecheX86.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ frMainC16_post_eq FrontPureJ CellsHalfJ)

end ConLecheX86.Compose.FrPost.FrMainBlockJ

/-! ## The axioms of what this file adds -/
