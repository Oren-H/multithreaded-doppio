import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M4b.Install

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.Blk.InstKeep

section Gen

variable {σ : Type} [IndCtx σ]

/-- `getStore`, then a continuation that keeps the three numbers. -/
theorem dk_getStore {α : Type} {k : Store → AM σ α} (hk : ∀ st, DeclKeep (k st)) :
    DeclKeep (Ind.getStore (σ := σ) >>= k) :=
  declKeep_bind (declKeep_of_stateSame stateSame_getStore) hk

/-! ## The readers that `EnvKeepRead` has no lemma for -/

theorem dk_viewLs (h : Handle) : DeclKeep (Ind.viewLs (σ := σ) h) := by
  unfold Ind.viewLs
  refine dk_getStore (fun st => ?_)
  split
  · exact declKeep_pure _
  · exact declKeep_fail _

theorem dk_viewSort (h : Handle) : DeclKeep (Ind.viewSort (σ := σ) h) := by
  unfold Ind.viewSort
  refine dk_getStore (fun st => ?_)
  split <;> exact declKeep_pure _

theorem dk_readLevelM (h : Handle) : DeclKeep (Ind.readLevelM (σ := σ) h) := by
  unfold Ind.readLevelM
  refine dk_getStore (fun st => ?_)
  split
  · exact declKeep_pure _
  · exact declKeep_fail _

/-- One step of the search below: a leaf the layer has a lemma for, a bind, or a case split. -/
macro "w126_dk_step" : tactic => `(tactic| first
  | exact declKeep_pure _
  | exact declKeep_fail _
  | exact declKeep_of_stateSame (stateSame_view _)
  | exact declKeep_of_stateSame (stateSame_tagOf _)
  | exact declKeep_of_stateSame (stateSame_viewBind _)
  | exact declKeep_of_stateSame (stateSame_viewConst _)
  | exact declKeep_of_stateSame (stateSame_getAppFn _ _)
  | exact declKeep_of_stateSame (stateSame_getAppArgs _ _)
  | exact declKeep_of_stateSame (stateSame_piResult _ _)
  | exact dk_viewLs _
  | exact dk_viewSort _
  | exact dk_readLevelM _
  | refine declKeep_bind ?_ (fun _ => ?_)
  | split)

/-! ## The combinators -/

theorem dk_anyM {α : Type} {f : α → AM σ Bool} (hf : ∀ a, DeclKeep (f a)) :
    ∀ l : List α, DeclKeep (l.anyM f) := by
  intro l
  induction l with
  | nil => rw [List.anyM_nil]; exact declKeep_pure _
  | cons a l ih =>
    rw [List.anyM_cons]
    refine declKeep_bind (hf a) (fun b => ?_)
    cases b
    · first
        | exact ih
        | (simp only [Bool.false_eq_true, ite_false]; exact ih)
    · first
        | exact declKeep_pure _
        | (simp only [ite_true]; exact declKeep_pure _)

theorem dk_mapM {α β : Type} {f : α → AM σ β} (hf : ∀ a, DeclKeep (f a)) :
    ∀ l : List α, DeclKeep (l.mapM f) := by
  intro l
  induction l with
  | nil => rw [List.mapM_nil]; exact declKeep_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact declKeep_bind (hf a) (fun _ => declKeep_bind ih (fun _ => declKeep_pure _))

/-! ## `blockIsRec` -/

theorem dk_mentionsAnyGo (names : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DeclKeep (Ind.mentionsAnyGo (σ := σ) names memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; rw [Ind.mentionsAnyGo]; exact declKeep_fail _
  | succ fuel ih =>
    intro memo h
    rw [Ind.mentionsAnyGo]
    refine declKeep_bind (declKeep_of_stateSame (stateSame_view h)) (fun v => ?_)
    first
      | (repeat' (first
          | exact ih _ _
          | refine declKeep_bind (ih _ _) (fun _ => ?_)
          | w126_dk_step)
         done)
      | (cases v <;> (try dsimp only) <;> (repeat' (first
          | exact ih _ _
          | refine declKeep_bind (ih _ _) (fun _ => ?_)
          | w126_dk_step)) <;> done)

theorem dk_mentionsAnyConst (names : List Handle) (e : Handle) :
    DeclKeep (Ind.mentionsAnyConst (σ := σ) names e) := by
  unfold Ind.mentionsAnyConst
  exact declKeep_bind (dk_mentionsAnyGo names _ _ _) (fun _ => declKeep_pure _)

theorem dk_piDomsMentionAny (names : List Handle) :
    ∀ (fuel : Nat) (e : Handle), DeclKeep (Ind.piDomsMentionAny (σ := σ) names fuel e) := by
  intro fuel
  induction fuel with
  | zero => intro e; rw [Ind.piDomsMentionAny]; exact declKeep_fail _
  | succ fuel ih =>
    intro e
    rw [Ind.piDomsMentionAny]
    refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf e)) (fun t => ?_)
    first
      | (split
         · refine declKeep_bind (declKeep_of_stateSame (stateSame_viewBind e)) (fun o => ?_)
           rcases o with _ | ⟨ty, b⟩
           · exact declKeep_fail _
           · refine declKeep_bind (dk_mentionsAnyConst names ty) (fun m => ?_)
             split
             · exact declKeep_pure _
             · exact ih b
         · exact declKeep_pure _
         done)
      | (repeat' (first
          | exact ih _
          | exact dk_mentionsAnyConst _ _
          | w126_dk_step)
         done)

theorem dk_blockIsRec (p : Ind.BlockShape) : DeclKeep (Ind.blockIsRec (σ := σ) p) := by
  unfold Ind.blockIsRec
  exact dk_anyM (fun ms => dk_anyM (fun c => dk_piDomsMentionAny _ _ _) _) _

/-! ## `blockFormers` -/

theorem dk_formerResSortSh (ty : Handle) : DeclKeep (Ind.formerResSortSh (σ := σ) ty) := by
  unfold Ind.formerResSortSh
  first
    | (refine declKeep_bind (declKeep_of_stateSame (stateSame_piResult _ _)) (fun pr => ?_)
       refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf _)) (fun t => ?_)
       split
       · refine declKeep_bind (dk_viewSort _) (fun o => ?_)
         rcases o with _ | s
         · exact declKeep_fail _
         · exact declKeep_pure _
       · exact declKeep_pure _
       done)
    | (repeat' w126_dk_step
       done)

theorem dk_formerZ (cv : CValH) : DeclKeep (Ind.formerZ (σ := σ) cv) := by
  unfold Ind.formerZ
  refine declKeep_bind (dk_formerResSortSh _) (fun o => ?_)
  first
    | (rcases o with _ | s
       · exact declKeep_pure _
       · exact declKeep_bind (dk_readLevelM _) (fun _ => declKeep_pure _)
       done)
    | (repeat' w126_dk_step
       done)

theorem dk_memberNeverZero (p : Ind.BlockShape) (mi : Nat) :
    DeclKeep (Ind.memberNeverZero (σ := σ) p mi) := by
  unfold Ind.memberNeverZero
  first
    | (split
       · exact declKeep_bind (dk_formerZ _) (fun _ => declKeep_pure _)
       · exact declKeep_pure _
       done)
    | (repeat' (first
        | exact dk_formerZ _
        | w126_dk_step)
       done)

theorem dk_blockCapsAt (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) :
    DeclKeep (Ind.blockCapsAt (σ := σ) p mi isRec) := by
  unfold Ind.blockCapsAt
  refine declKeep_bind (dk_memberNeverZero p mi) (fun nz => ?_)
  first
    | (try dsimp only
       repeat' w126_dk_step
       done)
    | (split <;> (try split) <;> exact declKeep_pure _)

theorem dk_blockFormers (p : Ind.BlockShape) (isRec : Bool) :
    DeclKeep (Ind.blockFormers (σ := σ) p isRec) := by
  unfold Ind.blockFormers
  refine dk_mapM (fun x => ?_) _
  obtain ⟨cv, i⟩ := x
  exact declKeep_bind (dk_blockCapsAt p i isRec) (fun _ => declKeep_pure _)

theorem dk_stripPis : ∀ (k : Nat) (h : Handle), DeclKeep (Ind.stripPis (σ := σ) k h) := by
  intro k
  induction k with
  | zero => intro h; rw [Ind.stripPis]; exact declKeep_pure _
  | succ k ih =>
    intro h
    rw [Ind.stripPis]
    refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf h)) (fun t => ?_)
    split
    · refine declKeep_bind (declKeep_of_stateSame (stateSame_viewBind h)) (fun o => ?_)
      rcases o with _ | ⟨ty, b⟩
      · exact declKeep_fail _
      · refine declKeep_bind (ih b) (fun o2 => ?_)
        rcases o2 with _ | q
        · exact declKeep_pure _
        · exact declKeep_pure _
    · exact declKeep_pure _

/-! ## `blockRecs`: the one part that interns -/

variable (L : StLaws σ)
include L

end Gen

/-! ## At a tier: the model of `ib_install` -/

end ConLecheX86.Prove.F11.Blk.InstKeep
