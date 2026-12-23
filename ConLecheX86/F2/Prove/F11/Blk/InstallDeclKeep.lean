import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Prove.F11.Blk.InstKeep

section Gen

variable {σ : Type} [IndCtx σ]

theorem dk_exprDropVars
    (declKeep_internF2 : ∀ (v : Node), DeclKeep (Ind.internF2 (σ := σ) v))
    (declKeep_instantiate1FastF2 : ∀ (fuel : Nat) (e v : Handle) (d : Nat),
      DeclKeep (Ind.instantiate1FastF2 (σ := σ) fuel e v d)) :
    ∀ (n : Nat) (e : Handle), DeclKeep (Ind.exprDropVarsF2 (σ := σ) n e) := by
  intro n
  induction n with
  | zero => intro e; simp only [Ind.exprDropVarsF2]; exact declKeep_pure _
  | succ n ih =>
    intro e
    simp only [Ind.exprDropVarsF2]
    refine declKeep_bind (declKeep_internF2 _) (fun z => ?_)
    refine declKeep_bind (declKeep_internF2 _) (fun s0 => ?_)
    refine declKeep_bind (declKeep_instantiate1FastF2 _ _ _ _) (fun e' => ?_)
    exact ih e'

theorem dk_recFire
    (declKeep_internF2 : ∀ (v : Node), DeclKeep (Ind.internF2 (σ := σ) v))
    (declKeep_instantiate1FastF2 : ∀ (fuel : Nat) (e v : Handle) (d : Nat),
      DeclKeep (Ind.instantiate1FastF2 (σ := σ) fuel e v d))
    (p : Ind.BlockShape) (rc : Ind.RecShape) : DeclKeep (Ind.recFireF2 (σ := σ) p rc) := by
  unfold Ind.recFireF2
  split
  · exact declKeep_pure _
  refine declKeep_bind (ConLecheX86.Prove.F11.Blk.InstKeep.dk_stripPis _ _) (fun o => ?_)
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
      refine declKeep_bind (ConLecheX86.Prove.F11.Blk.InstKeep.dk_viewLs _) (fun lvls => ?_)
      refine declKeep_bind (declKeep_of_stateSame (stateSame_getAppArgs _ _)) (fun args => ?_)
      refine declKeep_bind (ConLecheX86.Prove.F11.Blk.InstKeep.dk_mapM
        (fun x => dk_exprDropVars declKeep_internF2 declKeep_instantiate1FastF2 _ x) _) (fun ps => ?_)
      exact declKeep_pure _
    · exact declKeep_pure _
  · exact declKeep_pure _

theorem dk_blockRecs
    (declKeep_internF2 : ∀ (v : Node), DeclKeep (Ind.internF2 (σ := σ) v))
    (declKeep_instantiate1FastF2 : ∀ (fuel : Nat) (e v : Handle) (d : Nat),
      DeclKeep (Ind.instantiate1FastF2 (σ := σ) fuel e v d))
    (p : Ind.BlockShape) : ∀ rcs : List Ind.RecShape, DeclKeep (Ind.blockRecsF2 (σ := σ) p rcs) := by
  intro rcs
  induction rcs with
  | nil => simp only [Ind.blockRecsF2]; exact declKeep_pure _
  | cons rc rest ih =>
    simp only [Ind.blockRecsF2]
    exact declKeep_bind (dk_recFire declKeep_internF2 declKeep_instantiate1FastF2 p rc)
      (fun _ => declKeep_bind ih (fun _ => declKeep_pure _))

theorem declKeep_blockConstants
    (declKeep_internF2 : ∀ (v : Node), DeclKeep (Ind.internF2 (σ := σ) v))
    (declKeep_instantiate1FastF2 : ∀ (fuel : Nat) (e v : Handle) (d : Nat),
      DeclKeep (Ind.instantiate1FastF2 (σ := σ) fuel e v d))
    (p : Ind.BlockShape) : DeclKeep (Ind.blockConstantsF2 (σ := σ) p) := by
  unfold Ind.blockConstantsF2
  refine declKeep_bind (ConLecheX86.Prove.F11.Blk.InstKeep.dk_blockIsRec p) (fun isRec => ?_)
  refine declKeep_bind (ConLecheX86.Prove.F11.Blk.InstKeep.dk_blockFormers p isRec) (fun fs => ?_)
  exact declKeep_bind (dk_blockRecs declKeep_internF2 declKeep_instantiate1FastF2 p p.recs)
    (fun _ => declKeep_pure _)

end Gen

/-! ## At a tier: the model of `ib_install` -/

theorem ib_install_model_declKeep
    (declKeep_internF2 : ∀ {σ : Type} [IndCtx σ] (L : StLaws σ) (v : Node), DeclKeep (Ind.internF2 (σ := σ) v))
    (declKeep_instantiate1FastF2 : ∀ {σ : Type} [IndCtx σ] (L : StLaws σ) (fuel : Nat) (e v : Handle) (d : Nat),
      DeclKeep (Ind.instantiate1FastF2 (σ := σ) fuel e v d))
    (T : ConLecheX86.F2.Prove.F11.TierI) {p : Ind.BlockShape} {s s' : RState} {cs : List CInfoH}
    (h : @Ind.blockConstantsF2 RState T.I p s = .ok (cs, s')) :
    s'.store.decl = s.store.decl ∧ s'.store.natRes = s.store.natRes ∧ s'.store.strRes = s.store.strRes := by
  have L : @StLaws RState T.I :=
    letI : IndCtx RState := T.I
    { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
      get_set := fun s => by rw [T.setStore_eq, T.store_eq]
      set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
      store_bump := T.store_bumpGen
      bump_setStore := T.bumpGen_setStore }
  have hk := @declKeep_blockConstants RState T.I
    (@declKeep_internF2 RState T.I L) (@declKeep_instantiate1FastF2 RState T.I L) p s s' cs h
  rw [T.store_eq, T.store_eq] at hk
  exact DeclFlags.parts hk

end ConLecheX86.F2.Prove.F11.Blk.InstKeep
