import ConLecheX86.Prove.F11.ExtKeep.ClassWalk
import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.GenRec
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
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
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
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
namespace ConLecheX86.F2.Prove.F11.ExtKeep.ClassWalk
open_if_ns ConLecheX86.Prove.F11.ExtKeep.ClassWalk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared
open ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## The leaves the decl layer took through a bridge -/

theorem dkx_fvarHead (e : Handle) : DKX (@fvarHead RState T.I e) := by
  unfold fvarHead; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarHead)

/-- **`classNPcOf` extends the store**: a membership test on the block's member names,
then one environment read. -/
theorem dkx_classNPcOf (p : BlockShape) (fe : EnvV) (i : Handle) :
    DKX (@classNPcOf RState T.I p fe i) := by
  unfold classNPcOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classNPcOf)

theorem dkx_targetCanonParams (pfvs : List Handle) (e : Handle) :
    DKX (@targetCanonParamsF2 RState T.I pfvs e) := by
  unfold targetCanonParamsF2
  exact ConLecheX86.F2.Prove.F11.ExtKeep.Replace.dkx_replaceFVars T _ _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetCanonParams)

/-! ## `classRead` and its three recursions -/

theorem dkx_classReadMinor (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) :
    DKX (@classReadMinorF2 RState T.I nP motPos d dom) := by
  unfold classReadMinorF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadMinor)

/-- **`classReadSlot` extends the store**: a `piResult`/`tagOf` test, then either a read of the motive's head
and arguments or `classReadMinor`. -/
theorem dkx_classReadSlot (p : BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) : DKX (@classReadSlotF2 RState T.I p fe np motPos d dom) := by
  unfold classReadSlotF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadSlot)

/-- **`classReadSlots` extends the store**, by recursion on the binder count: each step reads one binder's
domain through `classReadSlot`, interns the opened variable and instantiates the body. -/
theorem dkx_classReadSlots (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle),
      DKX (@classReadSlotsF2 RState T.I p fe np n motPos d e) := by
  intro n
  induction n with
  | zero => intro motPos d e; (first | rw [@classReadSlotsF2.eq_1 RState T.I] | rw [@classReadSlotsF2.eq_2 RState T.I] | rw [@classReadSlotsF2.eq_3 RState T.I] | rw [@classReadSlotsF2.eq_4 RState T.I] | rw [@classReadSlotsF2.eq_5 RState T.I] | rw [@classReadSlotsF2.eq_6 RState T.I] | rw [classReadSlotsF2]); dkY
  | succ n ih => intro motPos d e; (first | rw [@classReadSlotsF2.eq_1 RState T.I] | rw [@classReadSlotsF2.eq_2 RState T.I] | rw [@classReadSlotsF2.eq_3 RState T.I] | rw [@classReadSlotsF2.eq_4 RState T.I] | rw [@classReadSlotsF2.eq_5 RState T.I] | rw [@classReadSlotsF2.eq_6 RState T.I] | rw [classReadSlotsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadSlots)

/-- **`classReadRecCls` extends the store**, by recursion on the recursor list. -/
theorem dkx_classReadRecCls (nP : Nat) (motPos : List Nat) :
    ∀ (rcs : List RecShape), DKX (@classReadRecClsF2 RState T.I nP motPos rcs) := by
  intro rcs
  have hadd := dkx_addWord
  induction rcs with
  | nil => (first | rw [@classReadRecClsF2.eq_1 RState T.I] | rw [@classReadRecClsF2.eq_2 RState T.I] | rw [@classReadRecClsF2.eq_3 RState T.I] | rw [@classReadRecClsF2.eq_4 RState T.I] | rw [@classReadRecClsF2.eq_5 RState T.I] | rw [@classReadRecClsF2.eq_6 RState T.I] | rw [classReadRecClsF2]); dkY
  | cons rc rest ih => (first | rw [@classReadRecClsF2.eq_1 RState T.I] | rw [@classReadRecClsF2.eq_2 RState T.I] | rw [@classReadRecClsF2.eq_3 RState T.I] | rw [@classReadRecClsF2.eq_4 RState T.I] | rw [@classReadRecClsF2.eq_5 RState T.I] | rw [@classReadRecClsF2.eq_6 RState T.I] | rw [classReadRecClsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadRecCls)

/-- **`classRead` extends the store** — the recursor family's shape, read off the first recursor's type. -/
theorem dkx_classRead (p : BlockShape) (fe : EnvV) (nP : Nat) (recs : List RecShape) :
    DKX (@classReadF2 RState T.I p fe nP recs) := by
  unfold classReadF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classRead)

/-! ## The keys -/

theorem dkx_classKeyCanon (params : List Handle) (k : ClassKey) :
    DKX (@classKeyCanonF2 RState T.I params k) := by
  unfold classKeyCanonF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classKeyCanon)

/-- **`classKeyOf` extends the store**: the canonical key, then the closedness test over
`bvarB` and `fvarB` through `List.allM`. -/
theorem dkx_classKeyOf (nP : Nat) (params : List Handle) (k : ClassKey) :
    DKX (@classKeyOfF2 RState T.I nP params k) := by
  unfold classKeyOfF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classKeyOf)

/-! ## `targetCtorsOf`, `targetOutsideInst` -/

theorem dkx_targetCtorsOf (fe : EnvV) (I : Handle) : DKX (@targetCtorsOf RState T.I fe I) := by
  unfold targetCtorsOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetCtorsOf)

/-- **`targetOutsideInst` extends the store**, with the tier's law: the stored family's
telescope, instantiated at the major's levels and parameters, then its binders and its result sort. -/
theorem dkx_targetOutsideInst (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (I : Handle)
    (us : Handle) (ds : List Handle) : DKX (@targetOutsideInstF2 RState T.I mode fe I us ds) := by
  unfold targetOutsideInstF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetOutsideInst)

/-! ## `targetMajorOf` -/

/-- **`targetMajorOf` extends the store**, with the tier's law: the recursor's major
premise resolved to a member of the block or to a stored outside inductive. Every branch reads; none shrinks
the store. The first of the two `RecCheck` walks `classMajors` calls per key. -/
theorem dkx_targetMajorOf (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    DKX (@targetMajorOfF2 RState T.I mode fe p pfvs fvs mty) := by
  unfold targetMajorOfF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorOf)

/-! ## `targetMajorPins` -/

/-- **`targetPinTys` extends the store**, by recursion on the parameter list: each is
typed at the rule prefix and the type is dropped. -/
theorem dkx_targetPinTys (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (xs : List Handle), DKX (@targetPinTys RState T.I mode fe d xs) := by
  intro xs
  induction xs with
  | nil => unfold targetPinTys; dkY
  | cons x xs ih => unfold targetPinTys; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetPinTys)

/-- **`targetMajorPins` extends the store**, with the tier's law: nothing at a member;
at an outside major the parameters are typed and the family is checked at the key. The second of the two
walks. -/
theorem dkx_targetMajorPins (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (rP : Nat)
    (M : TargetMajor) : DKX (@targetMajorPinsF2 RState T.I mode fe rP M) := by
  unfold targetMajorPinsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorPins)

/-! ## The majors, and the pass's row -/

/-- **`classMajors` extends the store**, by recursion on the key list: per key the
constant is interned, applied to the key's parameters, resolved by `targetMajorOf` and checked by
`targetMajorPins`. -/
theorem dkx_classMajors (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs : List Handle) :
    ∀ (keys : List ClassKey), DKX (@classMajorsF2 RState T.I mode fe p pfvs keys) := by
  intro keys
  induction keys with
  | nil => (first | rw [@classMajorsF2.eq_1 RState T.I] | rw [@classMajorsF2.eq_2 RState T.I] | rw [@classMajorsF2.eq_3 RState T.I] | rw [@classMajorsF2.eq_4 RState T.I] | rw [@classMajorsF2.eq_5 RState T.I] | rw [@classMajorsF2.eq_6 RState T.I] | rw [classMajorsF2]); dkY
  | cons key keys ih => (first | rw [@classMajorsF2.eq_1 RState T.I] | rw [@classMajorsF2.eq_2 RState T.I] | rw [@classMajorsF2.eq_3 RState T.I] | rw [@classMajorsF2.eq_4 RState T.I] | rw [@classMajorsF2.eq_5 RState T.I] | rw [@classMajorsF2.eq_6 RState T.I] | rw [classMajorsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classMajors)

/-- **`checkBlockClasses` extends the store**, with the tier's law and nothing else: the
shape read, every class key made checkable, every key resolved to a major, and the one-class-per-member
test. -/
theorem dkx_checkBlockClasses (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (params : List Handle) : DKX (@checkBlockClassesF2 RState T.I mode fe p params) := by
  unfold checkBlockClassesF2; dkY

end ConLecheX86.F2.Prove.F11.ExtKeep.ClassWalk
