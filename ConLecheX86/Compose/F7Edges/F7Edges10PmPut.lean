import ConLecheX86.Prove.View.RBits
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
import ConLecheX86.Compose.Bridge.KeptPutFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Prove.Kept.Fresh (FArgs freshStore NameOK)

set_option maxRecDepth 1000000

namespace ConLecheX86.Compose.F7Edges10

open ConLecheX86.Compose.Bridge.Kept (KeptKRel FreshEnv PutWords StorePut PutStep PutShape MemoLive isE_res ext_of_res envV_ovl_nil freshFor_shape memoLive_iff live'_store live'_putB stackArea_top area48 ext_refl)

variable [XHost] {V : KView}

/-! ## A chain of two refreshes is one store step -/

/-- Two res-only store changes are one. -/
theorem store_res_trans {st st1 st2 : Store} (h1 : st1 = { st with res := st1.res })
    (h2 : st2 = { st1 with res := st2.res }) : st2 = { st with res := st2.res } := by
  rw [h2, h1]

/-- **A node of the second step's store is a node of the first's**, because a refresh changes only R bits. -/
theorem node_res {st st1 : Store} (h : st1 = { st with res := st1.res }) {j : Nat}
    (hn : (st1.node? j).isSome) : (st.node? j).isSome := by
  rw [h] at hn
  exact hn

/-! ## The model state after `pm_put` -/

/-- A refresh extends the store. -/
theorem freshFor_ext {s s1 : RState} {fe : EnvV} {k : Handle} (h : s.freshFor fe k = some s1) :
    s.store.Ext s1.store := by
  rw [M.freshFor_def] at h
  split at h
  · cases h; exact ext_refl _
  · rw [fresh_eq] at h
    obtain ⟨st1, hst, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ext_of_res (Fresh.freshStore_res hst)

/-- A pair write changes the pairs' table alone. -/
theorem putB_only (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) : ConLecheX86.Link.PairOnly s (s.putB fe e a b r) := by
  rw [M.putB_def]
  split
  · exact ConLecheX86.Link.RState.putWay_only _ _ _ _ _
  · split
    · exact ConLecheX86.Link.RState.putWay_only _ _ _ _ _
    · rfl

/-- The pair write keeps every field but the store and the pairs' table. -/
theorem putB_shape (σ : RState) (st1 : Store) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    PutShape σ (({ σ with store := st1 } : RState).putB fe e a b r) := by
  have h := putB_only { σ with store := st1 } fe e a b r
  unfold ConLecheX86.Link.PairOnly at h
  unfold PutShape
  rw [h]

theorem pm_model {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hl : MemoLive σ) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    putBM fe e a b r σ = .ok ((), s') ∧ PutShape σ s' ∧ MemoLive s' := by
  have h1 := freshFor_shape hf1
  have hx1 := freshFor_ext hf1
  rw [memoLive_iff] at hl
  rw [ConLecheX86.Link.putBM_run, hf1]
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif ⊢
    subst hif
    refine ⟨rfl, ?_, ?_⟩
    · rw [h1]; exact putB_shape σ s1.store fe e a b r
    · rw [memoLive_iff]
      refine live'_putB ?_ fe e a b r
      rw [h1]; exact live'_store hl hx1
  | true =>
    simp only [hba, ↓reduceIte] at hif ⊢
    obtain ⟨s2, hf2, rfl⟩ := hif
    have h2 := freshFor_shape hf2
    have hx2 := freshFor_ext hf2
    have h12 : s2 = ({ σ with store := s2.store } : RState) := by rw [h2, h1]
    refine ⟨by rw [hf2], ?_, ?_⟩
    · rw [h12]; exact putB_shape σ s2.store fe e a b r
    · rw [memoLive_iff]
      refine live'_putB ?_ fe e a b r
      rw [h12]
      exact live'_store hl (hx1.trans hx2)

theorem pm_rbase {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hwf : σ.store.WF) (hR : ConLecheX86.Prove.View.RBase σ.store fe) (hda : (σ.store.decodeE a).isSome)
    (hdb : (σ.store.decodeE b).isSome) (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    ConLecheX86.Prove.View.RBase s'.store fe := by
  have h1 := ConLecheX86.Prove.View.RBase.freshFor hwf hR rfl rfl hda hf1
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif
    subst hif
    rw [ConLecheX86.Link.RState.store_putB]
    exact h1
  | true =>
    simp only [hba, ↓reduceIte] at hif
    obtain ⟨s2, hf2, rfl⟩ := hif
    have hwf1 := ConLecheX86.Prove.View.wf_freshFor hwf hf1
    have hdb1 : (s1.store.decodeE b).isSome := by
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hdb
      rw [ConLecheX86.Link.decodeE_ext (freshFor_ext hf1) heb]
      rfl
    rw [ConLecheX86.Link.RState.store_putB]
    exact ConLecheX86.Prove.View.RBase.freshFor hwf1 h1 rfl rfl hdb1 hf2

/-- A pair write leaves the phase memo, its generation, its log and the store. -/
theorem putB_loc (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    (s.putB fe e a b r).loc = s.loc ∧ (s.putB fe e a b r).lgen = s.lgen ∧ (s.putB fe e a b r).localLog = s.localLog ∧ (s.putB fe e a b r).store = s.store := by
  have h := putB_only s fe e a b r
  unfold ConLecheX86.Link.PairOnly at h
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **T15 through `pm_put`'s refreshes and its PAIR write**: T15, its generation and its log are kept and
the store only grows, so the state after the put has the `LocRel` and `LocLive` that `KeptKRel.back` asks for, at the same `li k` (a put that does not write T15 passes `li k`). -/
theorem pm_loc {σ : RState} {fe : EnvV} {e : Bool} {a b : Handle} {r : Bool} {s1 s' : RState}
    (hf1 : σ.freshFor fe a = some s1)
    (hif : if s1.store.resBit a = true then ∃ s2, s1.freshFor fe b = some s2 ∧ s' = s2.putB fe e a b r
           else s' = s1.putB fe e a b r) :
    s'.loc = σ.loc ∧ s'.lgen = σ.lgen ∧ s'.localLog = σ.localLog ∧ σ.store.Ext s'.store := by
  have h1 := freshFor_shape hf1
  have hx1 := freshFor_ext hf1
  have e1 : s1.loc = σ.loc ∧ s1.lgen = σ.lgen ∧ s1.localLog = σ.localLog :=
    ⟨(congrArg RState.loc h1 : s1.loc = _), (congrArg RState.lgen h1 : s1.lgen = _),
      (congrArg RState.localLog h1 : s1.localLog = _)⟩
  cases hba : s1.store.resBit a with
  | false =>
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at hif
    subst hif
    obtain ⟨p1, p2, p3, p4⟩ := putB_loc s1 fe e a b r
    exact ⟨p1.trans e1.1, p2.trans e1.2.1, p3.trans e1.2.2, by rw [p4]; exact hx1⟩
  | true =>
    simp only [hba, ↓reduceIte] at hif
    obtain ⟨s2, hf2, rfl⟩ := hif
    have h2 := freshFor_shape hf2
    have hx2 := freshFor_ext hf2
    have e2 : s2.loc = s1.loc ∧ s2.lgen = s1.lgen ∧ s2.localLog = s1.localLog :=
      ⟨(congrArg RState.loc h2 : s2.loc = _), (congrArg RState.lgen h2 : s2.lgen = _),
        (congrArg RState.localLog h2 : s2.localLog = _)⟩
    obtain ⟨p1, p2, p3, p4⟩ := putB_loc s2 fe e a b r
    exact ⟨p1.trans (e2.1.trans e1.1), p2.trans (e2.2.1.trans e1.2.1), p3.trans (e2.2.2.trans e1.2.2), by rw [p4]; exact hx1.trans hx2⟩

/-! ## The PAIR after a put keeps its geometry -/

/-! ## The knot's memory at `pm_put` -/

/-! ## The bridge -/

end ConLecheX86.Compose.F7Edges10
