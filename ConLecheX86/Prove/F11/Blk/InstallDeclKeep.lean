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

theorem dk_exprDropVars : ∀ (n : Nat) (e : Handle), DeclKeep (Ind.exprDropVars (σ := σ) n e) := by
  intro n
  induction n with
  | zero => intro e; rw [Ind.exprDropVars]; exact declKeep_pure _
  | succ n ih =>
    intro e
    rw [Ind.exprDropVars]
    refine declKeep_bind (declKeep_intern L _) (fun z => ?_)
    refine declKeep_bind (declKeep_intern L _) (fun s0 => ?_)
    refine declKeep_bind (declKeep_instantiate1Fast L _ _ _ _) (fun e' => ?_)
    exact ih e'

theorem dk_recFire (p : Ind.BlockShape) (rc : Ind.RecShape) : DeclKeep (Ind.recFire (σ := σ) p rc) := by
  unfold Ind.recFire
  split
  · exact declKeep_pure _
  refine declKeep_bind (dk_stripPis _ _) (fun o => ?_)
  rcases o with _ | q
  · exact declKeep_pure _
  refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf _)) (fun t => ?_)
  split
  · refine declKeep_bind (declKeep_of_stateSame (stateSame_viewBind _)) (fun o2 => ?_)
    rcases o2 with _ | ⟨dom, b⟩
    · exact declKeep_fail _
    refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppFn _ _)) (fun hd => ?_)
    refine declKeep_bind (declKeep_of_stateSame (stateSame_tagOf _)) (fun t2 => ?_)
    split
    · refine declKeep_bind (declKeep_of_stateSame (stateSame_viewConst _)) (fun o3 => ?_)
      rcases o3 with _ | ⟨n, us⟩
      · exact declKeep_fail _
      refine declKeep_bind (dk_viewLs _) (fun lvls => ?_)
      refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppArgs _ _)) (fun args => ?_)
      refine declKeep_bind (dk_mapM (fun x => dk_exprDropVars L _ x) _) (fun ps => ?_)
      exact declKeep_pure _
    · exact declKeep_pure _
  · exact declKeep_pure _

theorem dk_blockRecs (p : Ind.BlockShape) : ∀ rcs : List Ind.RecShape, DeclKeep (Ind.blockRecs (σ := σ) p rcs) := by
  intro rcs
  induction rcs with
  | nil => rw [Ind.blockRecs]; exact declKeep_pure _
  | cons rc rest ih =>
    rw [Ind.blockRecs]
    exact declKeep_bind (dk_recFire L p rc) (fun _ => declKeep_bind ih (fun _ => declKeep_pure _))

/-- **`blockConstants` keeps the declaration numbers and the two literal flags**, at every state type with
the store laws. -/
theorem declKeep_blockConstants (p : Ind.BlockShape) : DeclKeep (Ind.blockConstants (σ := σ) p) := by
  unfold Ind.blockConstants
  refine declKeep_bind (dk_blockIsRec p) (fun isRec => ?_)
  refine declKeep_bind (dk_blockFormers p isRec) (fun fs => ?_)
  exact declKeep_bind (dk_blockRecs L p p.recs) (fun _ => declKeep_pure _)

end Gen

/-! ## At a tier: the model of `ib_install` -/

/-- **`ib_install`'s model run at a tier leaves the declaration table and the two literal flags as they
were.** The model is the one `installIC` names (`@blockConstants RState T.I x.p`); no tier law is used. -/
theorem ib_install_model_declKeep (T : TierI) {p : Ind.BlockShape} {s s' : RState} {cs : List CInfoH}
    (h : @Ind.blockConstants RState T.I p s = .ok (cs, s')) :
    s'.store.decl = s.store.decl ∧ s'.store.natRes = s.store.natRes ∧ s'.store.strRes = s.store.strRes := by
  have L : @StLaws RState T.I :=
    letI : IndCtx RState := T.I
    { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
      get_set := fun s => by rw [T.setStore_eq, T.store_eq]
      set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
      store_bump := T.store_bumpGen
      bump_setStore := T.bumpGen_setStore }
  have hk := @declKeep_blockConstants RState T.I L p s s' cs h
  rw [T.store_eq, T.store_eq] at hk
  exact DeclFlags.parts hk

/-- **The row's clause at `ib_install`, at every list of names**: an accepting run of the model declares
nothing, so every constant's declaration word is the one it had. -/
theorem ib_install_declKept (T : TierI) {p : Ind.BlockShape} {s s' : RState} {cs : List CInfoH}
    (h : @Ind.blockConstants RState T.I p s = .ok (cs, s')) (cs' : List CInfoH) :
    ∀ c ∈ cs', s'.store.declOf c.cv.name = s.store.declOf c.cv.name := by
  intro c _
  have hd := (ib_install_model_declKeep T h).1
  first
    | (unfold Store.declOf; rw [hd])
    | (simp only [Store.declOf, hd])

end ConLecheX86.Prove.F11.Blk.InstKeep
