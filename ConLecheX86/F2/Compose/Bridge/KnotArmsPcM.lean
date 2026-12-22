import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Knot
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
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86Text.Checker2
import AsmRead
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86Text.F9A2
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
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import ConLecheX86.Prove.Store.MkBVar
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
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.InstallBlock
import ConLecheX86.Prove.Env.InstallBlockV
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
import ConLecheX86.Prove.F7.Infer.GuardSig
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
import ConLecheX86Text.F11Nest2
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
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import ConLecheX86Text.Checker5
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
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.View.Laws.KeptStep
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Prove.Lvl.Subst
import ConLecheX86.F2.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Store.Link2
import ConLecheX86.M3a.RedLink
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (stepS)
open ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM (AYM LiftAt liftAt)
open ConLecheX86.F2.Compose.Bridge.KnotArmsPc (eqvM lzM lzSig)
open ConLecheX86.Compose.Bridge.KnotArmsPc (lvlK coreEqv res012_of_ocode lzR)

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsPcM

open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)
open ConLecheX86.Model.Arms (liftC)

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## 1. `lvl_equiv` -/

/-- The arms' signature of `lvl_equiv(rdi u, rsi v) -> eax 0/1/2` with LEVEL arguments, at the map's record. -/
abbrev lvlS : ASigR (armsWhole M O L) (Handle × Handle) (Option Bool) :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveLR (armsWhole M O L) x.σ x.a.1 ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveLR (armsWhole M O L) x.σ x.a.2
    res := res012, need := calleeNeed }

/-- The arms' model of `lvl_equiv` at the map's record: the core's `isEquivL`, put back into the state. -/
noncomputable abbrev lvlA (x : AArgsR (armsWhole M O L) (Handle × Handle)) :
    Except Exit (Option Bool × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C ((armsWhole M O L).C.isEquivL x.a.1 x.a.2) x.σ

theorem lvlEquivC_eq :
    ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsWhole M O L) = amCR (armsWhole M O L) (lvlS M O L) (lvlA M O L) :=
  rfl

theorem equivK_eq_at (KVm : ConLecheX86.F2.Prove.F7.KView) :
    ConLecheX86.F2.Prove.Lvl.Equiv.equivK KVm ConLecheX86.Prove.F7.fuelTop =
      ConLecheX86.F2.Prove.F7.rmC KVm
        { regs := ConLecheX86.Prove.Lvl.Equiv.sigEqv.regs, res := ConLecheX86.Prove.Lvl.Equiv.resOB,
          need := 48 }
        eqvM ConLecheX86.Prove.F7.fuelTop := rfl

theorem lvl_hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (t : MachineData), (lvlS M O L).regs (AYM M O L S B d σ g lo a) t →
      ConLecheX86.Prove.Lvl.Equiv.sigEqv.regs σ.rs (lvlK a) t := by
  intro S B d σ g lo a t hr
  obtain ⟨hdi, hsi, ⟨⟨-, h1⟩, d1⟩, ⟨⟨-, h2⟩, d2⟩⟩ := hr
  refine ⟨hdi, hsi, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hdi]; exact h1
  · rw [hdi]; exact d1
  · rw [hsi]; exact h2
  · rw [hsi]; exact d2

theorem lvl_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (v : Option Bool) (σ1 : RState), eqvM (lvlK a) (fvW σ) false σ.rs = .ok (v, σ1) →
      lvlA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) := by
  intro S B d σ g lo a v σ1 hrun
  have h1 : isEquivLHF2 a.1 a.2 σ.core = .ok (v, σ1) := hrun
  have h3 : coreEqv (CW L2) a.1 a.2 σ.core = .ok (v, σ1) := h1
  have h5 : coreEqv (armsWhole M O L).C (AYM M O L S B d σ g lo a).a.1
      (AYM M O L S B d σ g lo a).a.2 (AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1) := h3
  exact ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := coreEqv (armsWhole M O L).C (AYM M O L S B d σ g lo a).a.1 (AYM M O L S B d σ g lo a).a.2)
    (σ := (AYM M O L S B d σ g lo a).σ) h5

/-- The answer: the code `0/1/2` in `rax` gives `res012`, at an arbitrary knot view. -/
theorem lvl_hres (KVm : ConLecheX86.F2.Prove.F7.KView) : ∀ (σ : St L2) (v : Option Bool) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → ConLecheX86.Prove.Lvl.Equiv.resOB v σ1 s →
      (lvlS M O L).res v (stepS σ σ1) s :=
  fun _ _ _ _ _ _ hq => res012_of_ocode hq

/-- **`lvl_equiv`, from the knot form to the arms' form at `armsWhole M O L`, GIVEN THE LIFT AT THE MAP.** -/
theorem lvlEquiv_bridge_of_lift (KVm : ConLecheX86.F2.Prove.F7.KView) (hlift : LiftAt M O L KVm l)
    (h : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK KVm ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsWhole M O L)).Meets 0 l := by
  rw [equivK_eq_at KVm] at h
  rw [lvlEquivC_eq M O L]
  exact hlift ConLecheX86.Prove.Lvl.Equiv.HH (Option Bool) (Handle × Handle)
    ConLecheX86.Prove.Lvl.Equiv.sigEqv.regs ConLecheX86.Prove.Lvl.Equiv.resOB 48 eqvM (lvlS M O L)
    (lvlA M O L) lvlK (lvl_hregs M O L) (by show (48 : Nat) ≤ 2048; omega) (lvl_hmodel M O L)
    (lvl_hres M O L KVm) h

/-! ## 2. `st_mk_lzero` -/

/-- The arms' model of `st_mk_lzero` at the map's record. -/
noncomputable abbrev lzA (x : AArgsR (armsWhole M O L) Unit) : Except Exit (Handle × DS (armsWhole M O L).C) :=
  match (stOR (armsWhole M O L) x.σ).mkLZero2 with
  | none => .error .exhausted
  | some (z, st') => .ok (z, { x.σ with core := (armsWhole M O L).C.withStore x.σ.core st' })

theorem lz_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Unit)
    (v : Handle) (σ1 : RState), lzM a (fvW σ) false σ.rs = .ok (v, σ1) →
      lzA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) := by
  intro S B d σ g lo a v σ1 hrun
  obtain ⟨st', hz, rfl⟩ := ConLecheX86.Link.Red.runW_ok.mp hrun
  have hz' : (stOR (armsWhole M O L) (AYM M O L S B d σ g lo a).σ).mkLZero2 = some (v, st') := hz
  rw [lzA, hz']
  rfl

/-- The made node is live, below `2^32`, and decodes as a level, at the map's record, at an arbitrary knot view. -/
theorem lz_live (KVm : ConLecheX86.F2.Prove.F7.KView) {σ : St L2} {v : Handle} {σ1 : RState}
    {x' : ConLecheX86.F2.Prove.F7.KImg KVm}
    (hrep' : ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1) (hn : σ1.store.node? v = some (.l .zero)) :
    ConLecheX86.F2.Prove.F9.Arms.LiveLR (armsWhole M O L) (stepS σ σ1) v := by
  obtain ⟨-, hwl, hlen⟩ := ConLecheX86.F2.Prove.F10.B3.rd_live hrep'.1.wf hrep'.1.arena hn
  have hlt : v < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.words_pos (.l .zero))) hwl) hlen
  refine ⟨⟨?_, hlt⟩, hrep'.1.wf.decodes_node hn⟩
  show (σ1.store.node? v).isSome = true
  rw [hn] <;> rfl

/-- The arms' signature of `st_mk_lzero` at the map's record (answer `resHL`: a live LEVEL node). -/
abbrev lzS : ASigR (armsWhole M O L) Unit Handle :=
  { regs := fun _ _ => True, res := resHLR (armsWhole M O L), need := calleeNeed }

theorem mkLZeroC_eq :
    ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsWhole M O L) = amCR (armsWhole M O L) (lzS M O L) (lzA M O L) := rfl

/-- **`st_mk_lzero`, from the knot form to the arms' form at `armsWhole M O L`, GIVEN THE LIFT AT THE MAP.** -/
theorem mkLZero_bridge_of_lift (KVm : ConLecheX86.F2.Prove.F7.KView) (hlift : LiftAt M O L KVm l)
    (hk : (ConLecheX86.F2.Prove.F7.rmC KVm lzSig lzM ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsWhole M O L)).Meets 0 l := by
  rw [mkLZeroC_eq M O L]
  exact hlift Unit Handle Unit (fun _ _ _ => True) lzR calleeNeed lzM (lzS M O L) (lzA M O L) id
    (fun _ _ _ _ _ _ _ _ _ => trivial) (Nat.le_refl _) (lz_hmodel M O L)
    (fun _ _ _ _ _ hrep' hq => ⟨hq.1, lz_live M O L KVm hrep' hq.2⟩) hk

/-! ## 3. The two bridges with the lift discharged -/

theorem lvlEquiv_bridge_at (WL : WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (h : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.lvlEquivCR (armsWhole M O L)).Meets 0 l :=
  lvlEquiv_bridge_of_lift M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) (liftAt M O L WL hO) h

/-- **`st_mk_lzero` at `armsWhole M O L`**, the lift discharged; `hk` the knot form at the map's view. -/
theorem mkLZero_bridge_at (WL : WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (hk : (ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) lzSig lzM
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsWhole M O L)).Meets 0 l :=
  mkLZero_bridge_of_lift M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) (liftAt M O L WL hO) hk

theorem mkLZero_bridge_native_at
    (lzK_of_nativeM : ∀ (M : LMap) {L2 : Lim2} (WL : WholeLaws L2) {d : Nat} {l : Int64},
      d ≤ calleeNeed → ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l →
      (ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) lzSig lzM
        ConLecheX86.Prove.F7.fuelTop).Meets 0 l)
    (WL : WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O) {d : Nat} (hd : d ≤ calleeNeed)
    (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsWhole M O L)).Meets 0 l :=
  mkLZero_bridge_at M O L WL hO (lzK_of_nativeM M WL hd hc)

end


end ConLecheX86.F2.Compose.Bridge.KnotArmsPcM
