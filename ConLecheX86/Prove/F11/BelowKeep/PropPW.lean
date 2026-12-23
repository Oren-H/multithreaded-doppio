import ConLecheX86.Prove.F11.BelowKeep.M3aShared

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared

namespace ConLecheX86.Prove.F11.BelowKeep.PropPW

/-! ## The decoders of the cone (`get` and a match) -/

theorem kStateSame_decLH (u : H) : KStateSame (decLH u) := by
  unfold decLH
  refine kStateSame_bind kStateSame_get (fun _ => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_throw _

theorem kStateSame_decLsH (us : H) : KStateSame (decLsH us) := by
  unfold decLsH
  refine kStateSame_bind kStateSame_get (fun _ => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_throw _

theorem kStateSame_decNsH (ns : List H) : KStateSame (decNsH ns) := by
  unfold decNsH
  refine kStateSame_bind kStateSame_get (fun _ => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_throw _

/-! ## The peeling helpers -/

/-- `lamProjH?`: the λ telescope whose body is one bound variable (strong recursion on the handle). -/
theorem kStateSame_lamProjH : ∀ (h : H) (k : Nat), KStateSame (lamProjH? k h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k
    unfold lamProjH?
    refine kStateSame_bind (kStateSame_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb
        exact ih _ hb _
      · exact kStateSame_throw _
    · exact kStateSame_pure _
    · exact kStateSame_pure _

/-- `spineH`: the head and the arguments, both reads. -/
theorem kStateSame_spineH (e : H) : KStateSame (spineH e) := by
  unfold spineH
  refine kStateSame_bind (kStateSame_Red_appFn e) (fun _ => ?_)
  exact kStateSame_bind (kStateSame_Red_appArgs e) (fun _ => kStateSame_pure _)

/-- `unwrapIdDefsH`: identity-like wrappers unfolded at the head, on its own fuel. -/
theorem kStateSame_unwrapIdDefsH (fe : EnvV) :
    ∀ (fuel : Nat) (e : H), KStateSame (unwrapIdDefsH fe fuel e) := by
  intro fuel
  induction fuel with
  | zero => intro e; unfold unwrapIdDefsH; exact kStateSame_pure _
  | succ fuel ih =>
    intro e
    unfold unwrapIdDefsH
    refine kStateSame_bind (kStateSame_Red_appFn e) (fun hd => ?_)
    refine kStateSame_bind (kStateSame_viewE hd) (fun hv => ?_)
    split
    · refine kStateSame_bind (kStateSame_findC fe _) (fun ci => ?_)
      split
      · refine kStateSame_bind (kStateSame_lamProjH _ 0) (fun o => ?_)
        split
        · refine kStateSame_bind (kStateSame_Red_appArgs e) (fun args => ?_)
          split
          · exact ih _
          · exact kStateSame_pure _
        · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _

/-- `peelPisWH`: `k` syntactic ∀s peeled through the wrappers. -/
theorem kStateSame_peelPisWH (fe : EnvV) :
    ∀ (k : Nat) (e : H), KStateSame (peelPisWH fe k e) := by
  intro k
  induction k with
  | zero =>
    intro e
    unfold peelPisWH
    exact kStateSame_bind (kStateSame_unwrapIdDefsH fe 4 e) (fun _ => kStateSame_pure _)
  | succ k ih =>
    intro e
    unfold peelPisWH
    refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
    split
    · exact ih _
    · refine kStateSame_bind (kStateSame_unwrapIdDefsH fe 4 e) (fun e' => ?_)
      refine kStateSame_bind (kStateSame_viewE e') (fun v' => ?_)
      split
      · exact ih _
      · exact kStateSame_pure _

/-- `binderDomH`: the domain of the `k`-th ∀ binder. -/
theorem kStateSame_binderDomH : ∀ (k : Nat) (e : H), KStateSame (binderDomH k e) := by
  intro k
  induction k with
  | zero =>
    intro e
    unfold binderDomH
    refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  | succ k ih =>
    intro e
    unfold binderDomH
    refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
    split
    · exact ih _
    · exact kStateSame_pure _

/-- `residualLH`: a `Sort u` residual read off. -/
theorem kStateSame_residualLH (o : Option H) : KStateSame (residualLH o) := by
  unfold residualLH
  split
  · refine kStateSame_bind (kStateSame_viewE _) (fun v => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-! ## The datum of the head -/

/-- `headTypePWLH`: the head's stored type peeled to its residual sort. -/
theorem kStateSame_headTypePWLH (fe : EnvV) (root : H) (d : Nat) (hd : H) (n : Nat) :
    KStateSame (headTypePWLH fe root d hd n) := by
  unfold headTypePWLH
  refine kStateSame_bind (kStateSame_viewE hd) (fun v => ?_)
  split
  · refine kStateSame_bind (kStateSame_findC fe _) (fun ci => ?_)
    split
    · refine kStateSame_bind (kStateSame_lsLen _) (fun nus => ?_)
      split
      · refine kStateSame_bind (kStateSame_peelPisWH fe n _) (fun p => ?_)
        refine kStateSame_bind (kStateSame_residualLH p) (fun r => ?_)
        split
        · exact kStateSame_bind (kStateSame_Red_lsView _) (fun _ => kStateSame_pure _)
        · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · refine kStateSame_bind (kStateSame_peelPisWH fe n _) (fun p => ?_)
    refine kStateSame_bind (kStateSame_residualLH p) (fun r => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  · split
    · refine kStateSame_bind (kStateSame_binderDomH _ root) (fun o => ?_)
      split
      · refine kStateSame_bind (kStateSame_peelPisWH fe n _) (fun p => ?_)
        refine kStateSame_bind (kStateSame_residualLH p) (fun r => ?_)
        split
        · exact kStateSame_pure _
        · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- `typeSortPWGoLH`: the ∀ telescope walked down to the sort or the head (strong recursion). -/
theorem kStateSame_typeSortPWGoLH (fe : EnvV) (root : H) :
    ∀ (h : H) (d : Nat), KStateSame (typeSortPWGoLH fe root h d) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro d
    unfold typeSortPWGoLH
    refine kStateSame_bind (kStateSame_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb
        exact ih _ hb _
      · exact kStateSame_throw _
    · exact kStateSame_pure _
    · refine kStateSame_bind (kStateSame_Red_appFn h) (fun _ => ?_)
      exact kStateSame_bind (kStateSame_Red_numArgs h) (fun _ =>
        kStateSame_headTypePWLH fe root d _ _)

theorem kStateSame_typeSortPWLH (fe : EnvV) (T : H) : KStateSame (typeSortPWLH fe T) := by
  unfold typeSortPWLH
  exact kStateSame_typeSortPWGoLH fe T T 0

/-- `headProofPWLH`: the datum of the head, with the outer substitution and the proj mark. -/
theorem kStateSame_headProofPWLH (fe : EnvV) (hd : H) :
    KStateSame (headProofPWLH fe hd) := by
  unfold headProofPWLH
  refine kStateSame_bind (kStateSame_viewE hd) (fun v => ?_)
  split
  · refine kStateSame_bind (kStateSame_findC fe _) (fun ci => ?_)
    split
    · refine kStateSame_bind (kStateSame_lsLen _) (fun nus => ?_)
      split
      · refine kStateSame_bind (kStateSame_typeSortPWLH fe _) (fun dt => ?_)
        split
        · exact kStateSame_bind (kStateSame_Red_lsView _) (fun _ => kStateSame_pure _)
        · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · refine kStateSame_bind (kStateSame_typeSortPWLH fe _) (fun dt => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _
  · exact kStateSame_pure _
  · exact kStateSame_pure _
  · exact kStateSame_pure _
  · refine kStateSame_bind (kStateSame_findTableC fe _) (fun tb => ?_)
    split
    · split
      · split
        · refine kStateSame_bind (kStateSame_typeSortPWLH fe _) (fun dt => ?_)
          split
          · exact kStateSame_pure _
          · exact kStateSame_pure _
        · exact kStateSame_throw _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- `proofPWGoLH`: through λ, `let` and application functions to the head (strong recursion). -/
theorem kStateSame_proofPWGoLH (fe : EnvV) : ∀ (h : H), KStateSame (proofPWGoLH fe h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    unfold proofPWGoLH
    refine kStateSame_bind (kStateSame_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb; exact ih _ hb
      · exact kStateSame_throw _
    · split
      · rename_i hb; exact ih _ hb
      · exact kStateSame_throw _
    · split
      · rename_i hb; exact ih _ hb
      · exact kStateSame_throw _
    · exact kStateSame_headProofPWLH fe h

/-! ## The class step: the only part that interns -/

theorem kExtKeep_substAllLH : ∀ (subs : List (List H × List H)) (u : H),
    KExtKeep (substAllLH subs u) := by
  intro subs
  induction subs with
  | nil => intro u; unfold substAllLH; exact kExtKeep_pure _
  | cons s rest ih =>
    intro u
    unfold substAllLH
    exact kExtKeep_bind (kExtKeep_Red_substLH _ _ _) (fun _ => ih _)

/-- An `if` whose two arms both keep the numbers (the class step binds its test with `have`, which `split`
does not enter). -/
theorem kExtKeep_ite {α : Type} {c : Prop} [Decidable c] {a b : RM α}
    (ha : KExtKeep a) (hb : KExtKeep b) : KExtKeep (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ha
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact hb

/-- `pwOfDatumH`: the class of the datum, the substitutions run only at class 2. -/
theorem kExtKeep_pwOfDatumH (dt : PWDatum) : KExtKeep (pwOfDatumH dt) := by
  unfold pwOfDatumH
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_decLH _)) (fun l => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_bind (kExtKeep_substAllLH _ _) (fun s => ?_)
    exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_decLH _)) (fun _ =>
      kExtKeep_pure _)

/-- **`proofPWLH` declares nothing** — the model of the text's `prop_pw`. -/
theorem kExtKeep_proofPWLH (fe : EnvV) (a : H) : KExtKeep (proofPWLH fe a) := by
  unfold proofPWLH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_proofPWGoLH fe a)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_pwOfDatumH _) (fun _ => kExtKeep_pure _)

theorem kExtKeep_instLevelParamsH (ks : List Handle) (us e : Handle) :
    KExtKeep (instLevelParamsH ks us e) := by
  unfold instLevelParamsH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView us)) (fun _ => ?_)
  exact kExtKeep_runW (fun _ _ _ hr => Levels.instLPW_ext hr)

end ConLecheX86.Prove.F11.BelowKeep.PropPW
