import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Supply.EdgesAt34
import ConLecheX86.Compose.Supply.PartEdges
import ConLecheX86Text.Checker3C16
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsHas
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
import X86WP.Loop.Tactic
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
import Kraken.X64.Parser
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
import ConLecheX86.Isa.LinkTop
import ConLecheX86.Compose.Bridge.BasisNames
import ConLecheX86.Prove.F9.DeclTbl30
import ConLecheX86.Prove.F9.PinListOk
import ConLecheX86.Prove.F9.PinListPass2L
import ConLecheX86.Prove.F9.PinListPass2Lr
import ConLecheX86.Prove.F9.PinListPass2Lt
import ConLecheX86.Prove.F9.LpsEq1
import ConLecheX86.Prove.F9.PinListRl
import ConLecheX86.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM
import ConLecheX86.F2.Compose.Bridge.KnotArmsInferM
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.View (WholeImg WholeLaws)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (stepS)
open ConLecheX86.Compose.Bridge.KnotArmsDefeq (coreDefeq)
open ConLecheX86.Compose.Bridge.KnotArms (coreInfer)

noncomputable section

namespace ConLecheX86.F2.Compose.Bridge.DcBridgeAtM

open ConLecheX86.F2.Prove.F9.Arms (AArgs AArgsR ASig ASigR amC amCR resZ resHE resHER fvx fvxR)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)
open ConLecheX86.Prove.F9.PinsC (DArgs IArgs)
open ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM (AYM liftAt defeqC_eq_at liveK_of_arms)
open ConLecheX86.F2.Compose.Bridge.KnotArmsInferM (inferC_eq_at infer_res_at)

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## The `defeq` side -/

/-- The pins' signature of `defeq(rdi a, rsi b, rdx d) -> eax` at the map's record, with the liveness premise
`P` on the two handles. -/
abbrev defeqDS (P : DS (armsWhole M O L).C → Handle → Prop) : ASigR (armsWhole M O L) DArgs Bool :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.a ∧ t.regs.rsi.toBitVec.toNat = x.a.b ∧
      t.regs.rdx.toBitVec.toNat = x.a.d ∧ P x.σ x.a.a ∧ P x.σ x.a.b
    res := resZ, need := 0 }

/-- The pins' model of `defeq` at the map's record: the core's `defeq` at the boundary view and the depth `d`. -/
abbrev defeqDA (x : AArgsR (armsWhole M O L) DArgs) : Except Exit (Bool × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C ((armsWhole M O L).C.defeq (fvxR (armsWhole M O L) x) x.a.d x.a.a x.a.b) x.σ

theorem defeqDC_eq : ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsWhole M O L) =
    amCR (armsWhole M O L) (defeqDS M O L (ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L)))
      (defeqDA M O L) := rfl

theorem defeqD_hregs (P : DS (armsWhole M O L).C → Handle → Prop)
    (hP : ∀ (σ : St L2) (h : Handle), P σ h → ConLecheX86.Prove.F7.LiveE σ.rs.store h) :
    ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : DArgs) (t : MachineData),
      (defeqDS M O L P).regs (AYM M O L S B d σ g lo a) t →
        ConLecheX86.Prove.F7.HHD.regs σ.rs (ConLecheX86.Compose.Supply.EdgesAt34.defeqDK a) t := by
  intro S B d σ g lo a t ⟨hdi, hsi, hdx, hla, hlb⟩
  exact ⟨hdi, hsi, hdx, hP σ _ hla, hP σ _ hlb⟩

theorem defeqD_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : DArgs) (v : Bool) (σ1 : RState),
    ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2 (ConLecheX86.Compose.Supply.EdgesAt34.defeqDK a)
        (fvW σ) false σ.rs = .ok (v, σ1) →
      defeqDA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) := by
  intro S B d σ g lo a v σ1 hrun
  exact ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := coreDefeq (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a))
      (AYM M O L S B d σ g lo a).a.d (AYM M O L S B d σ g lo a).a.a (AYM M O L S B d σ g lo a).a.b)
    (σ := (AYM M O L S B d σ g lo a).σ)
    (@id (coreDefeq (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a))
        (AYM M O L S B d σ g lo a).a.d (AYM M O L S B d σ g lo a).a.a (AYM M O L S B d σ g lo a).a.b
        (AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1))
      (@id (coreDefeq (CW L2) (fvW σ) a.d a.a a.b σ.core = .ok (v, σ1))
        (@id ((ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
            ConLecheX86.Prove.F7.fuelTop false).defeq a.d a.a a.b σ.rs = .ok (v, σ1))
          (by simpa only [ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM,
            ConLecheX86.Compose.Supply.EdgesAt34.defeqDK] using hrun))))

/-- The answer: `resB` (`rax` is 0 or 1) gives `resZ`. The knot view is arbitrary: the proof reads only the
result predicate. -/
theorem defeqD_hres (KVm : ConLecheX86.F2.Prove.F7.KView) (P : DS (armsWhole M O L).C → Handle → Prop) :
    ∀ (σ : St L2) (v : Bool) (σ1 : RState) (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → ConLecheX86.Prove.F7.resB v σ1 s →
      (defeqDS M O L P).res v (stepS σ σ1) s :=
  fun _ _ _ _ _ _ hq => ConLecheX86.Compose.Bridge.CcvArmsA.resZ_of_toNat hq

theorem defeqDC_bridgeM (WL : WholeLaws L2) (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (h : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsWhole M O L)).Meets 0 l := by
  rw [defeqC_eq_at (L2 := L2) (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)] at h
  rw [defeqDC_eq M O L]
  exact liftAt M O L WL hO ConLecheX86.Prove.F7.HHD Bool DArgs ConLecheX86.Prove.F7.HHD.regs
    ConLecheX86.Prove.F7.resB 0 (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2)
    (defeqDS M O L (ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L))) (defeqDA M O L)
    ConLecheX86.Compose.Supply.EdgesAt34.defeqDK
    (defeqD_hregs M O L _ (fun _ _ hl => liveK_of_arms M O L hl)) (Nat.zero_le _) (defeqD_hmodel M O L)
    (defeqD_hres M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) _) h

/-! ## The `infer` side -/

/-- The pins' signature of `infer(rdi e, rsi 0, rdx d) -> rax` at the map's record. -/
abbrev inferDS : ASigR (armsWhole M O L) IArgs Handle :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.e ∧ t.regs.rsi.toBitVec = 0#64 ∧
      t.regs.rdx.toBitVec.toNat = x.a.d ∧ ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a.e
    res := resHER (armsWhole M O L), need := 0 }

/-- The pins' model of `infer` at the map's record: the core's `infer` at the boundary view and the depth `d`. -/
abbrev inferDA (x : AArgsR (armsWhole M O L) IArgs) : Except Exit (Handle × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C ((armsWhole M O L).C.infer (fvxR (armsWhole M O L) x) x.a.d x.a.e) x.σ

theorem inferDC_eq : ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsWhole M O L) =
    amCR (armsWhole M O L) (inferDS M O L) (inferDA M O L) := rfl

theorem inferD_hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : IArgs)
    (t : MachineData), (inferDS M O L).regs (AYM M O L S B d σ g lo a) t →
      ConLecheX86.Prove.F7.HFD.regs σ.rs (ConLecheX86.Compose.Supply.PartEdges.inferDK a) t := by
  intro S B d σ g lo a t ⟨hdi, hsi, hdx, hle⟩
  have hs0 : t.regs.rsi.toBitVec.toNat =
      (ConLecheX86.Compose.Supply.PartEdges.inferDK a).f.toNat := by rw [hsi] <;> rfl
  exact ⟨hdi, hs0, hdx, liveK_of_arms M O L hle⟩

theorem inferD_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : IArgs) (v : Handle) (σ1 : RState),
    ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2 (ConLecheX86.Compose.Supply.PartEdges.inferDK a) (fvW σ)
        false σ.rs = .ok (v, σ1) →
      inferDA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) := by
  intro S B d σ g lo a v σ1 hrun
  exact ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := coreInfer (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a))
      (AYM M O L S B d σ g lo a).a.d (AYM M O L S B d σ g lo a).a.e)
    (σ := (AYM M O L S B d σ g lo a).σ)
    (@id (coreInfer (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a))
        (AYM M O L S B d σ g lo a).a.d (AYM M O L S B d σ g lo a).a.e
        (AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1))
      (@id (coreInfer (CW L2) (fvW σ) a.d a.e σ.core = .ok (v, σ1))
        (@id ((ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
            ConLecheX86.Prove.F7.fuelTop false).infer a.d a.e σ.rs = .ok (v, σ1))
          (by simpa only [ConLecheX86.F2.Compose.Bridge.KnotArms.inferM,
            ConLecheX86.Compose.Supply.PartEdges.inferDK, Bool.false_eq_true, ↓reduceIte] using hrun))))

theorem inferD_hres (KVm : ConLecheX86.F2.Prove.F7.KView) : ∀ (σ : St L2) (v : Handle) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → ConLecheX86.Prove.F7.resH v σ1 s →
      (inferDS M O L).res v (stepS σ σ1) s :=
  fun σ v σ1 x' s hrep' hq => infer_res_at M O L KVm σ v σ1 x' s hrep' hq

theorem inferDC_bridgeM (WL : WholeLaws L2) (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (h : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsWhole M O L)).Meets 0 l := by
  rw [inferC_eq_at (L2 := L2) (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)] at h
  rw [inferDC_eq M O L]
  exact liftAt M O L WL hO ConLecheX86.Prove.F7.HFD Handle IArgs ConLecheX86.Prove.F7.HFD.regs
    ConLecheX86.Prove.F7.resH 0 (ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2) (inferDS M O L)
    (inferDA M O L) ConLecheX86.Compose.Supply.PartEdges.inferDK
    (inferD_hregs M O L) (Nat.zero_le _) (inferD_hmodel M O L)
    (inferD_hres M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)) h

end

theorem defeqDC_bridge_at [XHost] (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLawsR (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 rd room cap preB)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) :
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O L)).Meets 0 (Kraken.Labels.label! "defeq") :=
  defeqDC_bridgeM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O L
    (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt M hM n)
    (ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL F)

theorem inferDC_bridge_at [XHost] (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLawsR (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 rd room cap preB)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) :
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M
      (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O L)).Meets 0 (Kraken.Labels.label! "infer") :=
  inferDC_bridgeM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O L
    (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt M hM n)
    (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL F)

end ConLecheX86.F2.Compose.Bridge.DcBridgeAtM

end
