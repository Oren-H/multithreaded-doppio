import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.M4b.ClassRead
import ConLecheX86.M4b.GenRec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB
open ConLeche (CheckMode)

namespace ConLecheX86.Prove.F11.Drv.ClassesPassDeclKeep

open ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep (dk_of_declKeep dk_allM)

variable (T : TierI)

macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_piBinders)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_viewConst)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_getAppFn)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_getAppArgs)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_openPisAtFvarsF)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_addWord)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_bvarB)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_fvarB)

theorem dk_fvarHead (e : Handle) : DK (@Ind.fvarHead RState T.I e) :=
  ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_of_stateSame T
    (@EnvKeepRead.stateSame_fvarHead RState T.I e)

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarHead)

/-- **`classNPcOf` declares nothing**: a membership test on the
block's member names, then one environment read, then a `pure`. NEW — no lemma existed under any of the
five shapes. -/
theorem dk_classNPcOf (p : BlockShape) (fe : EnvV) (i : Handle) :
    DK (@Ind.classNPcOf RState T.I p fe i) := by
  unfold Ind.classNPcOf
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classNPcOf)

theorem dk_targetCanonParams (pfvs : List Handle) (e : Handle) :
    DK (@Ind.targetCanonParams RState T.I pfvs e) := by
  unfold Ind.targetCanonParams
  exact ConLecheX86.Prove.F11.Drv.DeclKeepRepl.dk_replaceFVars T _ _

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetCanonParams)

/-! ## The one lemma that exists already, through the bridge -/

theorem dk_classReadMinor (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) :
    DK (@Ind.classReadMinor RState T.I nP motPos d dom) :=
  dk_of_declKeep T
    (@declKeep_classReadMinor RState T.I
      (ConLecheX86.Prove.F11.Blk.ReadBlockDecl.stLaws_T T) nP motPos d dom)

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classReadMinor)

/-! ## `classRead` and its three recursions -/

/-- **`classReadSlot` declares nothing**: a `piResult`/`tagOf` test, then either a read of the motive's head
and arguments or `classReadMinor`. -/
theorem dk_classReadSlot (p : BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) : DK (@Ind.classReadSlot RState T.I p fe np motPos d dom) := by
  unfold Ind.classReadSlot
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classReadSlot)

/-- **`classReadSlots` declares nothing**, by induction on the binder count: each step reads one binder's
domain through `classReadSlot`, interns the opened variable and instantiates the body. -/
theorem dk_classReadSlots (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle),
      DK (@Ind.classReadSlots RState T.I p fe np n motPos d e)
  | 0, _, _, _ => by unfold Ind.classReadSlots; dkA
  | n + 1, motPos, d, e => by
    unfold Ind.classReadSlots
    have ih := dk_classReadSlots p fe np n
    dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classReadSlots)

/-- **`classReadRecCls` declares nothing**, by induction on the recursor list. -/
theorem dk_classReadRecCls (nP : Nat) (motPos : List Nat) :
    ∀ (rcs : List RecShape), DK (@Ind.classReadRecCls RState T.I nP motPos rcs)
  | [] => by unfold Ind.classReadRecCls; dkA
  | _ :: rest => by
    unfold Ind.classReadRecCls
    have ih := dk_classReadRecCls nP motPos rest
    dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classReadRecCls)

/-- **`classRead` declares nothing** — the recursor family's shape, read off the first recursor's type. -/
theorem dk_classRead (p : BlockShape) (fe : EnvV) (nP : Nat) (recs : List RecShape) :
    DK (@Ind.classRead RState T.I p fe nP recs) := by
  unfold Ind.classRead
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classRead)

/-! ## The keys -/

theorem dk_classKeyCanon (params : List Handle) (k : ClassKey) :
    DK (@classKeyCanon RState T.I params k) := by
  unfold classKeyCanon
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classKeyCanon)

/-- **`classKeyOf` declares nothing**: the canonical key, then the closedness test over `bvarB` and `fvarB`
through `List.allM`, then a `pure` or a `fail`. -/
theorem dk_classKeyOf (nP : Nat) (params : List Handle) (k : ClassKey) :
    DK (@classKeyOf RState T.I nP params k) := by
  unfold classKeyOf
  dkA
  all_goals first
    | exact dk_allM (fun b => by dkA) _
    | dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classKeyOf)

/-! ## The majors, and the row -/

/-- **`classMajors` declares nothing**, by induction on the key list, given the two `RecCheck` walks. -/
theorem dk_classMajors (mode : CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle)
    (h_tmo : ∀ (fvs : List Handle) (mty : Handle),
      DK (@targetMajorOf RState T.I mode fe p pfvs fvs mty))
    (h_tmp : ∀ (rP : Nat) (M : TargetMajor), DK (@targetMajorPins RState T.I mode fe rP M)) :
    ∀ (keys : List ClassKey), DK (@classMajors RState T.I mode fe p pfvs keys)
  | [] => by unfold classMajors; dkA
  | _ :: keys => by
    unfold classMajors
    have ih := dk_classMajors mode fe p pfvs h_tmo h_tmp keys
    dkA

/-- **`checkBlockClasses` declares nothing**, given the tier's law and the two `RecCheck` walks. -/
theorem dk_checkBlockClasses (mode : CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle)
    (h_tmo : ∀ (pfvs fvs : List Handle) (mty : Handle),
      DK (@targetMajorOf RState T.I mode fe p pfvs fvs mty))
    (h_tmp : ∀ (rP : Nat) (M : TargetMajor), DK (@targetMajorPins RState T.I mode fe rP M)) :
    DK (@checkBlockClasses RState T.I mode fe p params) := by
  unfold checkBlockClasses
  have hmaj := dk_classMajors T mode fe p params (h_tmo params) h_tmp
  dkA

/-- **The row's clause in the shape a caller reads it**: an accepting run of `checkBlockClasses` leaves the
three declaration words of the store as it found them. -/
theorem check_block_classes_decl (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (params : List Handle)
    (h_tmo : ∀ (pfvs fvs : List Handle) (mty : Handle),
      DK (@targetMajorOf RState T.I mode fe p pfvs fvs mty))
    (h_tmp : ∀ (rP : Nat) (M : TargetMajor), DK (@targetMajorPins RState T.I mode fe rP M))
    {σ σ' : RState} {v : ClassRead × List TargetMajor}
    (h : @checkBlockClasses RState T.I mode fe p params σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_checkBlockClasses T mode fe p params h_tmo h_tmp σ v σ' h

end ConLecheX86.Prove.F11.Drv.ClassesPassDeclKeep
