import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassesPassDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.M4b.RecCheck

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLeche (CheckMode)

namespace ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep

variable (T : TierI)

macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_piBinders)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_viewConst)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_getAppFn)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_getAppArgs)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_unwrapOr)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_nestOcc)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_liftFueled)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_bvarB)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_fvarB)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_stripPis)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_instPisWith)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_paramLevels)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_inferTypeCore)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_lvlEqQ)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_isDefEqCore)
macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_viewLsLen)

/-! ## The two list combinators this path uses -/

theorem dk_anyM {α : Type} {p : α → AM RState Bool} (hp : ∀ a, DK (p a)) :
    ∀ l : List α, DK (l.anyM p) := by
  intro l
  induction l with
  | nil => unfold List.anyM; exact DK.pure _
  | cons a as ih =>
    unfold List.anyM
    refine DK.bind (hp a) fun b => ?_
    split
    · exact DK.pure _
    · exact ih

/-- **`List.filterMapM` of a body that keeps the words keeps them.** -/
theorem dk_filterMapM {α β : Type} {f : α → AM RState (Option β)} (hf : ∀ a, DK (f a)) :
    ∀ (l : List α) (acc : List β), DK (List.filterMapM.loop f l acc) := by
  intro l
  induction l with
  | nil => intro acc; unfold List.filterMapM.loop; exact DK.pure _
  | cons a as ih =>
    intro acc
    unfold List.filterMapM.loop
    refine DK.bind (hf a) fun o => ?_
    cases o with
    | none => exact ih acc
    | some b => exact ih (b :: acc)

/-! ## `targetCtorsOf`: the container's constructor entries -/

/-- **`nestCtorEntry` declares nothing**: strip the constructor's
parameter and field binders, read the head of the result and compare its name with the container's. -/
theorem dk_nestCtorEntry (C : Handle) (ci : CInfoH) :
    DK (@nestCtorEntry RState T.I C ci) := by
  unfold nestCtorEntry
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCtorEntry)

/-- **`nestContainer` declares nothing**: one environment read, then `nestCtorEntry` for every stored
constructor through `filterMapM`. -/
theorem dk_nestContainer (fe : EnvV) (C : Handle) :
    DK (@nestContainer RState T.I fe C) := by
  unfold nestContainer
  dkA
  all_goals first
    | (unfold List.filterMapM; exact dk_filterMapM (fun a => by dkA) _ _)
    | dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestContainer)

/-- **`targetCtorsOf` declares nothing**: it IS `nestContainer`. -/
theorem dk_targetCtorsOf (fe : EnvV) (I : Handle) :
    DK (@targetCtorsOf RState T.I fe I) := by
  unfold targetCtorsOf
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetCtorsOf)

/-- **`pinQuot` declares nothing**: it interns one name. -/
theorem dk_pinQuot : DK (@pinQuot RState T.I) := by
  unfold pinQuot
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinQuot)

/-! ## `targetOutsideInst`: the outside major's type former -/

/-- **`targetOutsideInst` declares nothing**: the stored family's telescope,
instantiated at the major's levels and parameters, then its binders and its result sort. -/
theorem dk_targetOutsideInst (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (I : Handle)
    (us : Handle) (ds : List Handle) :
    DK (@targetOutsideInst RState T.I mode fe I us ds) := by
  unfold targetOutsideInst
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetOutsideInst)

/-! ## `targetMajorOf` -/

theorem dk_targetMajorOf (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    DK (@targetMajorOf RState T.I mode fe p pfvs fvs mty) := by
  unfold targetMajorOf
  dkA
  all_goals first
    | exact dk_anyM (fun a => by dkA) _
    | exact ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep.dk_allM (fun a => by dkA) _
    | dkA

/-! ## `targetMajorPins` -/

/-- **`checkSpineAt` declares nothing**, by induction on the argument list: one
`inferTypeCore`, one `isDefEqCore` and one instantiation per argument. -/
theorem dk_checkSpineAt (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (as : List Handle) (t : Handle), DK (@checkSpineAt RState T.I mode fe d t as)
  | [], _ => by unfold checkSpineAt; dkA
  | _ :: as, t => by
    unfold checkSpineAt
    have ih := fun b => dk_checkSpineAt hT mode fe d as b
    dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSpineAt)

/-- **`familyKeyCheck` declares nothing**: the key's family read, its level count
compared, its telescope instantiated, and the parameters typed against it. -/
theorem dk_familyKeyCheck (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (d : Nat) (c : Handle)
    (us : Handle) (ds : List Handle) :
    DK (@familyKeyCheck RState T.I mode fe d c us ds) := by
  unfold familyKeyCheck
  dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_familyKeyCheck)

/-- **`targetPinTys` declares nothing**, by induction on the parameter list: each is
typed at the rule prefix and the type is dropped. -/
theorem dk_targetPinTys (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (xs : List Handle), DK (@targetPinTys RState T.I mode fe d xs)
  | [] => by unfold targetPinTys; dkA
  | _ :: xs => by
    unfold targetPinTys
    have ih := dk_targetPinTys hT mode fe d xs
    dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetPinTys)

theorem dk_targetMajorPins (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (rP : Nat)
    (M : TargetMajor) :
    DK (@targetMajorPins RState T.I mode fe rP M) := by
  unfold targetMajorPins
  dkA

theorem target_major_of_decl (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) {σ σ' : RState} {v : TargetMajor}
    (h : @targetMajorOf RState T.I mode fe p pfvs fvs mty σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_targetMajorOf T hT mode fe p pfvs fvs mty σ v σ' h

theorem target_major_pins_decl (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV) (rP : Nat)
    (M : TargetMajor) {σ σ' : RState} {v : Unit}
    (h : @targetMajorPins RState T.I mode fe rP M σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_targetMajorPins T hT mode fe rP M σ v σ' h

theorem dk_checkBlockClasses_closed (hT : KeepsFlags T) :
    ∀ (mode : CheckMode) (fe : EnvV) (p : BlockShape) (ps : List Handle),
      DK (@checkBlockClasses RState T.I mode fe p ps) := by
  intro mode fe p ps
  exact ConLecheX86.Prove.F11.Drv.ClassesPassDeclKeep.dk_checkBlockClasses T mode fe p ps
    (fun pfvs fvs mty => dk_targetMajorOf T hT mode fe p pfvs fvs mty)
    (fun rP M => dk_targetMajorPins T hT mode fe rP M)

theorem check_block_classes_decl_closed (hT : KeepsFlags T) (mode : CheckMode) (fe : EnvV)
    (p : BlockShape) (ps : List Handle) {σ σ' : RState} {v : ClassRead × List TargetMajor}
    (h : @checkBlockClasses RState T.I mode fe p ps σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_checkBlockClasses_closed T hT mode fe p ps σ v σ' h

end ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep
