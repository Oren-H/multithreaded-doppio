import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import AsmRead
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
import ConLecheX86.Prove.Kept.WcoreGet
import ConLecheX86.Prove.Kept.CtGet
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
import ConLecheX86Text.Checker5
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
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7

set_option maxRecDepth 1000000

namespace ConLecheX86.Compose.F7Edges10

open ConLecheX86.Compose.Bridge.Kept (KeptKRel kgeom_refl ext_refl)

variable [XHost] {V : KView}

/-! ## The model side -/

/-- **`pm_get`'s answer is 0, 1 or 2.** A way that holds the key holds a value byte of 1 or 2
(`PairRel.vals`); a set with neither way holding it answers 0. -/
theorem pair_get_le_two {s : RState} {p : PairImg} (hr : PairRel s p) {a b : Nat} (ha1 : 1 ≤ a)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e : Bool) : p.get e a b ≤ 2 := by
  have hkey : PairImg.key a b ≠ 0#64 := by
    intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [PairImg.key, BitVec.toNat_ofNat] at h1
    have h2 : a + 2 ^ 32 * b < 2 ^ 64 := by
      have : 2 ^ 32 * b ≤ 2 ^ 32 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [Nat.mod_eq_of_lt h2] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  have hset := PairImg.set_lt p a b
  have hway : ∀ j v : Nat, j < 2 * p.n → p.wayRead (2 * j) e a b = some v → v ≤ 2 := by
    intro j v hj hw
    unfold PairImg.wayRead at hw
    split at hw
    · rename_i hc
      have hw0 : p.word (2 * j) ≠ 0#64 := by rw [hc.1]; exact hkey
      have hv := (hr.vals j hj hw0).1
      have : v = X86WP.Heap.fld (p.word (2 * j + 1)).toNat 0 8 := by
        injection hw with hv'; omega
      omega
    · exact absurd hw (by simp)
  have e0 : (2 : Nat) * (2 * p.set a b) = 4 * p.set a b := by omega
  have e1 : (2 : Nat) * (2 * p.set a b + 1) = 4 * p.set a b + 2 := by omega
  unfold PairImg.get
  rcases h0 : p.wayRead (4 * p.set a b) e a b with _ | v
  · rcases h1 : p.wayRead (4 * p.set a b + 2) e a b with _ | v
    · simp only []
      omega
    · exact hway (2 * p.set a b + 1) v (by omega) (by rw [e1]; exact h1)
  · exact hway (2 * p.set a b) v (by omega) (by rw [e0]; exact h0)

/-! ## The knot's memory with the PAIR and the tower in front -/

/-! ## The bridge -/

end ConLecheX86.Compose.F7Edges10
