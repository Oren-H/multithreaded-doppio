import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.GenRec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.BelowKeep.ClassWalk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## The leaves the decl layer took through a bridge -/

/-- **`addWord` extends the store**: a sum that fits a 64-bit word, or a
failure. -/
theorem dkx_addWord (a b : Nat) : DKX (@addWord RState a b) := by
  unfold addWord; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_addWord)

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
    DKX (@targetCanonParams RState T.I pfvs e) := by
  unfold targetCanonParams
  exact ConLecheX86.Prove.F11.BelowKeep.Replace.dkx_replaceFVars T _ _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetCanonParams)

/-! ## `classRead` and its three recursions -/

theorem dkx_classReadMinor (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) :
    DKX (@classReadMinor RState T.I nP motPos d dom) := by
  unfold classReadMinor; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadMinor)

/-- **`classReadSlot` extends the store**: a `piResult`/`tagOf` test, then either a read of the motive's head
and arguments or `classReadMinor`. -/
theorem dkx_classReadSlot (p : BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) : DKX (@classReadSlot RState T.I p fe np motPos d dom) := by
  unfold classReadSlot; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadSlot)

/-- **`classReadSlots` extends the store**, by recursion on the binder count: each step reads one binder's
domain through `classReadSlot`, interns the opened variable and instantiates the body. -/
theorem dkx_classReadSlots (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle),
      DKX (@classReadSlots RState T.I p fe np n motPos d e) := by
  intro n
  induction n with
  | zero => intro motPos d e; unfold classReadSlots; dkY
  | succ n ih => intro motPos d e; unfold classReadSlots; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadSlots)

/-- **`classReadRecCls` extends the store**, by recursion on the recursor list. -/
theorem dkx_classReadRecCls (nP : Nat) (motPos : List Nat) :
    ∀ (rcs : List RecShape), DKX (@classReadRecCls RState T.I nP motPos rcs) := by
  intro rcs
  have hadd := dkx_addWord
  induction rcs with
  | nil => unfold classReadRecCls; dkY
  | cons rc rest ih => unfold classReadRecCls; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classReadRecCls)

/-- **`classRead` extends the store** — the recursor family's shape, read off the first recursor's type. -/
theorem dkx_classRead (p : BlockShape) (fe : EnvV) (nP : Nat) (recs : List RecShape) :
    DKX (@classRead RState T.I p fe nP recs) := by
  unfold classRead; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classRead)

/-! ## The keys -/

theorem dkx_classKeyCanon (params : List Handle) (k : ClassKey) :
    DKX (@classKeyCanon RState T.I params k) := by
  unfold classKeyCanon; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classKeyCanon)

/-- **`classKeyOf` extends the store**: the canonical key, then the closedness test over
`bvarB` and `fvarB` through `List.allM`. -/
theorem dkx_classKeyOf (nP : Nat) (params : List Handle) (k : ClassKey) :
    DKX (@classKeyOf RState T.I nP params k) := by
  unfold classKeyOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classKeyOf)

/-! ## `targetCtorsOf`, `targetOutsideInst` -/

theorem dkx_targetCtorsOf (fe : EnvV) (I : Handle) : DKX (@targetCtorsOf RState T.I fe I) := by
  unfold targetCtorsOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetCtorsOf)

/-- **`targetOutsideInst` extends the store**, with the tier's law: the stored family's
telescope, instantiated at the major's levels and parameters, then its binders and its result sort. -/
theorem dkx_targetOutsideInst (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (I : Handle)
    (us : Handle) (ds : List Handle) : DKX (@targetOutsideInst RState T.I mode fe I us ds) := by
  unfold targetOutsideInst; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetOutsideInst)

/-! ## `targetMajorOf` -/

/-- **`targetMajorOf` extends the store**, with the tier's law: the recursor's major
premise resolved to a member of the block or to a stored outside inductive. Every branch reads; none shrinks
the store. The first of the two `RecCheck` walks `classMajors` calls per key. -/
theorem dkx_targetMajorOf (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    DKX (@targetMajorOf RState T.I mode fe p pfvs fvs mty) := by
  unfold targetMajorOf; dkY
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
    (M : TargetMajor) : DKX (@targetMajorPins RState T.I mode fe rP M) := by
  unfold targetMajorPins; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorPins)

/-! ## The majors, and the pass's row -/

/-- **`classMajors` extends the store**, by recursion on the key list: per key the
constant is interned, applied to the key's parameters, resolved by `targetMajorOf` and checked by
`targetMajorPins`. -/
theorem dkx_classMajors (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs : List Handle) :
    ∀ (keys : List ClassKey), DKX (@classMajors RState T.I mode fe p pfvs keys) := by
  intro keys
  induction keys with
  | nil => unfold classMajors; dkY
  | cons key keys ih => unfold classMajors; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classMajors)

/-- **`checkBlockClasses` extends the store**, with the tier's law and nothing else: the
shape read, every class key made checkable, every key resolved to a major, and the one-class-per-member
test. -/
theorem dkx_checkBlockClasses (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (params : List Handle) : DKX (@checkBlockClasses RState T.I mode fe p params) := by
  unfold checkBlockClasses; dkY

/-- **The pass's clause in the shape a caller reads it**: an accepting run of `checkBlockClasses` from a store
whose nodes lie below `top` and whose index points at its nodes leaves such a store that keeps every node of
the first. -/
theorem check_block_classes_extTop (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV)
    (p : BlockShape) (params : List Handle) {σ σ' : RState} {v : ClassRead × List TargetMajor}
    (h : @checkBlockClasses RState T.I mode fe p params σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  dkx_checkBlockClasses T hT mode fe p params σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.ClassWalk
