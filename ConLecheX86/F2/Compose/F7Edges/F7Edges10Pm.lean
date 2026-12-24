import ConLecheX86.F2.Prove.Kept.PairTwoC
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.LmPutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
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
import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.Prove.Nat.DivmodSub
import ConLecheX86.Prove.Nat.DivmodStrip
import ConLecheX86.Prove.Nat.Shl
import ConLecheX86.Prove.Nat.Shr
import ConLecheX86.Prove.Nat.FromDec
import ConLecheX86.Prove.Nat.SuccPred
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.PowLimbs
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
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86.Prove.F9.PinsB.QuotHit
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.M3a.Shared
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F1.PsNatRun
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
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.GenMakers
import X86WP.Rules.Window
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
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.Iota.AnnIdentK
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.P7Spec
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
import ConLecheX86.Prove.Walk.GoPBase
import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.Prove.F7.IotaRecD
import ConLecheX86.Prove.F7.IotaRecB
import ConLecheX86.Prove.F7.IotaRecA
import ConLecheX86.Prove.F7.IotaRecA2Model
import ConLecheX86.Prove.F7.IotaRecA2Aux
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.IotaRecCDeq
import ConLecheX86.Prove.F7.ReduceProj
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.Prove.Cap.TiersSpec
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F1.PsStrC16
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
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-! ## The model side -/

theorem pgCode_bdec {v : Nat} (h : v ≤ 2) : ConLecheX86.F2.Prove.F7.DefeqC.pgCode (bdec v) = v := by
  rcases Nat.eq_zero_or_pos v with rfl | h1
  · rfl
  · rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
    · rfl
    · rfl

/-! ## The knot's memory with the pairs' table and the tower in front -/

/-- The pairs' table of a knot image: its sets, its second home, and the map that the model holds there. -/
abbrev twoOf (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (k : V.Kept) (σ : RState) : ConLecheX86.F2.Prove.Kept.PairTwo.Two := ⟨K.pi k, K.hi k, σ.second⟩

/-- The rest of the knot's memory at `pm_get` (besides the pairs' table, the tower word and the stack's area): the store's cells and the side tables T1M, T2M are in it. -/
def pgFrame (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) : SepProp :=
  StoreCells2 B S x.img ∗ XCells S (K.xi x.kept) ∗ LGCells S (K.li x.kept) ∗
    T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    K.rest S B x.kept ∗ ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S φ

/-- The knot's memory at `pm_get`, reordered: the pairs' table, the tower word and the stack's area `M` in front. -/
theorem pre_pg (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (σ : RState) (lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      ((((twoOf K x.kept σ).Cells S ∗ ConLecheX86.Prove.Kept.TowerCell S e) ∗ M) ∗ pgFrame K S B x lim φ) := by
  unfold ConLecheX86.F2.Prove.F7.KCells ConLecheX86.Prove.F7.KnotWords pgFrame ConLecheX86.F2.Prove.Kept.PairTwo.Two.Cells
  rw [K.cells]
  show _ = ((((PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept)) ∗ ConLecheX86.Prove.F7.TowerCell S e) ∗ _) ∗ _)
  rw [emp_sepConj]
  ac_rfl

/-! ## The bridge -/

theorem pmGetK_of_meets (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) {nd : Nat} (hn : 48 ≤ nd)
    (h : ConLecheX86.F2.Prove.Kept.PairTwo.getC.Meets 48 (Kraken.Labels.label! "pm_get")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK V nd).Meets 0 (Kraken.Labels.label! "pm_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi2, hla, hlb⟩, hrep, -, -, -, hneed⟩ := hargs
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨hane, hlen3, hcap, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hla
  obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlb
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨-, -, hpb, hhb, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have ha1 : y.a.a < 2 ^ 32 - 1 := show @LT.lt Nat instLTNat y.a.a (2 ^ 32 - 1) from by omega
  have hval := hkr.pair.get (by omega) ha1 hb32 y.e
  have hle := hkr.pair.get_le (by omega) ha1 hb32 y.e
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨(⟨twoOf K y.x.kept y.σ, y.e, y.a.a, y.a.b⟩, y.lo), pgFrame K y.S y.B y.x y.lim y.φ, ?_,
    ⟨⟨hkr.pair.ok, hdi, ha1, by rw [hsi2]; exact Nat.mod_eq_of_lt hb32⟩, by show y.lo.toNat + 48 ≤ _; omega⟩,
    ⟨⟨⟨by rw [h14]; exact hS, hhb⟩, hpb⟩, hstk⟩, ?_, fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (((twoOf K y.x.kept y.σ).Cells t.noMem.regs.r14.toBitVec ∗ ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_pg K y.S y.B y.x y.σ]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = (twoOf K y.x.kept y.σ).get y.e y.a.a y.a.b⌝ ∗
      ((twoOf K y.x.kept y.σ).Cells t.noMem.regs.r14.toBitVec ∗ ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e)) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [h14, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right ((y.σ.getB y.e (y.a.a, y.a.b)).or (y.σ.getF y.e false (y.a.a, y.a.b))) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ?_, hrep,
      ConLecheX86.F2.Compose.Bridge.Kept.kgeom_refl _, ConLecheX86.Compose.Bridge.Kept.ext_refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.F7.DefeqC.pgCode _
      rw [hr, ← hval, pgCode_bdec hle]
    · rw [pre_pg K y.S y.B y.x y.σ, ← sepConj_assoc]
      exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.F7Edges10
