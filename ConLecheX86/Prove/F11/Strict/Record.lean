import ConLecheX86.Prove.F11.Strict.Knot
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.M3a.WhnfCore
import ConLecheX86.M3b.Infer
import ConLecheX86.M3c.Whnf
import ConLecheX86.M3c.Defeq

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c

namespace ConLecheX86.Prove.F11.Strict

variable {dd : Nat}

/-- A step on the store alone, written with the two reads of the state. -/
theorem st_liftW {α : Type} {f : Store → Option (α × Store)} (hf : ∀ st a st', f st = some (a, st') → st'.ctx = st.ctx) : St dd (liftW f) := st_runW hf

theorem rd_Red_view (h : Handle) : St dd (Red.view h) := by
  unfold Red.view; exact st_readS _

theorem rd_Red_lsLen (h : Handle) : St dd (Red.lsLen h) := by
  unfold Red.lsLen; exact st_readS _

theorem rd_Red_lsView (h : Handle) : St dd (Red.lsView h) := by
  unfold Red.lsView; exact st_readS _

theorem rd_Red_appFn (h : Handle) : St dd (Red.appFn h) := by
  unfold Red.appFn; exact st_readS _

theorem rd_Red_appArgs (h : Handle) : St dd (Red.appArgs h) := by
  unfold Red.appArgs; exact st_readS _

theorem rd_Red_numArgs (h : Handle) : St dd (Red.numArgs h) := by
  unfold Red.numArgs; exact st_readS _

theorem rd_Red_findC (fe : EnvV) (n : Handle) : St dd (Red.findC fe n) := by
  unfold Red.findC
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_Red_findProj (fe : EnvV) (sn : Handle) (i : Nat) :
    St dd (Red.findProj fe sn i) := by
  unfold Red.findProj
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_viewE (h : H) : St dd (viewE h) := by
  unfold viewE
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_lsLen (h : H) : St dd (lsLen h) := by
  unfold lsLen
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_maxNatSizeH : St dd maxNatSizeH := by
  unfold maxNatSizeH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_levelsNilQH (us : H) : St dd (levelsNilQH us) := by
  unfold levelsNilQH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_natLitV (fe : EnvV) : St dd (natLitV fe) := by
  unfold natLitV
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_failE {α : Type} (e : ConLeche.CheckError) : St dd (failE (α := α) e) := by
  unfold failE; exact st_throw _

theorem st_failE {α : Type} (e : ConLeche.CheckError) : St dd (failE (α := α) e) :=
  rd_failE e

theorem rd_isLitH (e : H) : St dd (isLitH e) := by
  unfold isLitH
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _

theorem rd_Red_strLitH (fe : EnvV) : St dd (Red.strLitH fe) := by
  unfold Red.strLitH
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_Red_byteLitH (fe : EnvV) : St dd (Red.byteLitH fe) := by
  unfold Red.byteLitH
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_Red_bytesOf (sh : Handle) : St dd (Red.bytesOf sh) :=
  st_readS _

theorem rd_rawByteLitH (e : H) : St dd (rawByteLitH? e) := by
  unfold rawByteLitH?
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · split
    · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_rawNatIdxH (fe : EnvV) (e : H) : St dd (rawNatIdxH? fe e) := by
  unfold rawNatIdxH?
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · exact st_pure _
  · refine st_bind (rd_levelsNilQH _) (fun b => ?_)
    split
    · split
      · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_levelOf (h : H) : St dd (levelOf h) := by
  unfold levelOf
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_findC (fe : EnvV) (n : H) : St dd (findC fe n) := by
  unfold findC
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_findTableC (fe : EnvV) (T : H) : St dd (findTableC fe T) := by
  unfold findTableC
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_findProjC (fe : EnvV) (T : H) (i : Nat) : St dd (findProjC fe T i) := by
  unfold findProjC
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_natLitH (fe : EnvV) : St dd fe.natLitH := by
  unfold EnvV.natLitH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_strLitH (fe : EnvV) : St dd fe.strLitH := by
  unfold EnvV.strLitH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_byteLitH (fe : EnvV) : St dd fe.byteLitH := by
  unfold EnvV.byteLitH
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_strTableH (fe : EnvV) : St dd fe.strTableH := by
  unfold EnvV.strTableH
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_byteTableH (fe : EnvV) : St dd fe.byteTableH := by
  unfold EnvV.byteTableH
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_nameByteArray (fe : EnvV) : St dd (nameByteArray fe) := by
  unfold nameByteArray; exact st_pure _

theorem rd_nameNat (fe : EnvV) : St dd (nameNat fe) := by
  unfold nameNat; exact st_pure _

theorem rd_nameString (fe : EnvV) : St dd (nameString fe) := by
  unfold nameString; exact st_pure _

theorem rd_nameSorryAx (fe : EnvV) : St dd (nameSorryAx fe) := by
  unfold nameSorryAx; exact st_pure _

theorem rd_nameEagerReduce (fe : EnvV) : St dd (nameEagerReduce fe) := by
  unfold nameEagerReduce; exact st_pure _

theorem rd_isEagerReduceH (fe : EnvV) (a : H) : St dd (isEagerReduceH fe a) := by
  unfold isEagerReduceH
  refine st_bind (rd_viewE a) (fun v => ?_)
  split
  · refine st_bind (rd_viewE _) (fun v1 => ?_)
    split
    · refine st_bind (rd_viewE _) (fun v2 => ?_)
      split
      · exact st_bind (rd_nameEagerReduce fe) (fun _ => st_pure _)
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_defeqArgH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat)
    (a ta ty : H) : St depth (defeqArgH K fe depth a ta ty) := by
  unfold defeqArgH
  refine st_bind (rd_isEagerReduceH fe a) (fun b => ?_)
  split
  · exact hK.defeqE depth ta ty
  · exact hK.defeq depth ta ty

theorem st_ensureSortH {K : KnotH} (hK : StKnot K) (depth : Nat) (e : H) :
    St depth (ensureSortH K depth e) := by
  unfold ensureSortH
  refine st_bind (hK.whnf depth e) (fun w => ?_)
  refine st_bind (rd_viewE w) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_failE _

theorem rd_unknownConstErrorH (fe : EnvV) (n : H) :
    St dd (unknownConstErrorH fe n) := by
  unfold unknownConstErrorH
  refine st_bind (rd_nameSorryAx fe) (fun sa => ?_)
  split
  · exact st_pure _
  · exact st_pure _

theorem st_guard {α : Type} {c : Prop} [Decidable c] {e : ConLeche.CheckError}
    {k : Unit → RM α} (hk : ∀ u, St dd (k u)) :
    St dd (if c then k () else (failE (α := Unit) e >>= k)) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact hk ()
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact st_bind (st_failE _) hk

theorem rd_hasLooseBVarBH (i : Nat) (e : H) : St dd (hasLooseBVarBH i e) := by
  unfold hasLooseBVarBH; exact st_readS _

theorem rd_hasLooseBVarInH (d w : Nat) (e : H) : St dd (hasLooseBVarInH d w e) := by
  unfold hasLooseBVarInH
  split
  · exact st_pure _
  · exact st_readS _

theorem st_guardFewH {α : Type} : St dd (guardFewH : RM α) := by unfold guardFewH; exact st_failE _

theorem st_projGuardFastH : ∀ (k j : Nat) (e : H), St dd (projGuardFastH k j e)
  | 0, j, e => by
    unfold projGuardFastH
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · refine st_bind (rd_hasLooseBVarInH 0 j e) (fun b => ?_)
      split
      · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  | k + 1, j, e => by
    unfold projGuardFastH
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · refine st_bind (rd_hasLooseBVarInH 0 j _) (fun b => ?_)
      split
      · exact st_pure _
      · exact st_projGuardFastH k (j + 1) _
    · exact st_pure _

theorem rd_formerResSortH (ty : Handle) : St dd (formerResSortH ty) := by
  unfold formerResSortH
  refine st_bind (st_readS _) (fun r => ?_)
  refine st_bind (rd_Red_view r) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_pure _

theorem st_checkGuardRowsH {K : KnotH} (hK : StKnot K) (guardSort : ConLeche.Level) (d : Nat) : ∀ rows : List H, St d (checkGuardRowsH K guardSort d rows)
  | [] => st_pure _
  | dom :: rest => by
    refine st_bind (hK.inferIO d dom) (fun t => ?_)
    refine st_bind (hK.whnf d t) (fun w => ?_)
    refine st_bind (rd_viewE w) (fun v => ?_)
    split
    · refine st_bind (rd_levelOf _) (fun uL => ?_)
      refine st_guard (fun _ => st_checkGuardRowsH hK guardSort d rest)
    · exact st_failE _

theorem rd_projMissErrorH (fe : EnvV) (hasTable : Bool) (T sn : H) (i nArgs : Nat) :
    St dd (projMissErrorH fe hasTable T sn i nArgs) := by
  unfold projMissErrorH
  split
  · exact st_pure _
  · refine st_bind ?_ (fun isl => ?_)
    · repeat' first
        | exact st_pure _
        | refine st_bind (rd_findC fe _) (fun _ => ?_)
        | split
    · split
      · exact st_pure _
      · exact st_pure _

theorem rd_getAppFnH (e : Handle) : St dd (getAppFnH e) := by
  unfold getAppFnH; exact rd_Red_appFn e

theorem rd_getAppArgsH (e : Handle) : St dd (getAppArgsH e) := by
  unfold getAppArgsH; exact rd_Red_appArgs e

theorem stKnot_ioView {K : KnotH} (hK : StKnot K) : StKnot K.ioView where
  whnfCore := hK.whnfCore
  whnf := hK.whnf
  infer := hK.inferIO
  inferIO := hK.inferIO
  defeq := hK.defeq
  defeqE := hK.defeqE

theorem st_foldrM {α β : Type} {f : α → β → RM β} (hf : ∀ a b, St dd (f a b)) :
    ∀ (l : List α) (b : β), St dd (l.foldrM f b) := by
  intro l
  induction l with
  | nil => intro b; simpa [List.foldrM] using st_pure b
  | cons a as ih =>
    intro b
    simp only [List.foldrM_cons]
    exact st_bind (ih b) (fun x => hf a x)

theorem rd_Red_findTable (fe : EnvV) (T : Handle) :
    St dd (Red.findTable fe T) := by
  unfold Red.findTable
  exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)

theorem rd_Red_appArgsArr (h : Handle) : St dd (Red.appArgsArr h) := by
  unfold Red.appArgsArr
  exact st_bind (rd_Red_appArgs h) (fun _ => st_pure _)

theorem rd_Red_isStuckHead (h : Handle) : St dd (Red.isStuckHead h) := by
  unfold Red.isStuckHead
  exact st_bind (rd_Red_view h) (fun _ => st_pure _)

theorem rd_Red_strOf (sh : Handle) : St dd (Red.strOf sh) :=
  st_readS _

theorem st_projCertH (fe : EnvV) (c : Handle) (args : List Handle) :
    St dd (projCertH fe c args) := by
  unfold projCertH
  refine st_bind (rd_Red_findC fe c) (fun ci => ?_)
  split
  · exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)
  · exact st_pure _

theorem rd_Red_decL (h : Handle) : St dd (Red.decL h) := st_readS _

theorem rd_Red_zeronessNeverD (s : Handle) : St dd (Red.zeronessNeverD s) := by
  unfold Red.zeronessNeverD
  exact st_bind (rd_Red_decL s) (fun _ => st_pure _)

theorem rd_Red_fueled (o : Option Bool) : St dd (Red.fueled o) := by
  unfold Red.fueled
  split
  · exact st_pure _
  · exact st_throw _

theorem st_Red_fueled (o : Option Bool) : St dd (Red.fueled o) :=
  rd_Red_fueled o

theorem st_defEqListH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat) :
    ∀ (as bs : List Handle), St d (defEqListH fe eager K d as bs) := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact st_pure _
    | cons b bs => unfold defEqListH; exact st_pure _
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact st_pure _
    | cons b bs =>
      unfold defEqListH
      refine st_bind (hK.defeq d a b) (fun ok => ?_)
      split
      · exact ih bs
      · exact st_pure _

theorem rd_decLH (u : H) : St dd (decLH u) := by
  unfold decLH
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  split
  · exact st_pure _
  · exact st_throw _

theorem rd_lamProjH : ∀ (h : H) (k : Nat), St dd (lamProjH? k h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k
    unfold lamProjH?
    refine st_bind (rd_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb
        exact ih _ hb _
      · exact st_throw _
    · exact st_pure _
    · exact st_pure _

theorem rd_unwrapIdDefsH (fe : EnvV) :
    ∀ (fuel : Nat) (e : H), St dd (unwrapIdDefsH fe fuel e) := by
  intro fuel
  induction fuel with
  | zero => intro e; unfold unwrapIdDefsH; exact st_pure _
  | succ fuel ih =>
    intro e
    unfold unwrapIdDefsH
    refine st_bind (rd_Red_appFn e) (fun hd => ?_)
    refine st_bind (rd_viewE hd) (fun hv => ?_)
    split
    · refine st_bind (rd_findC fe _) (fun ci => ?_)
      split
      · refine st_bind (rd_lamProjH _ 0) (fun o => ?_)
        split
        · refine st_bind (rd_Red_appArgs e) (fun args => ?_)
          split
          · exact ih _
          · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _

theorem rd_peelPisWH (fe : EnvV) :
    ∀ (k : Nat) (e : H), St dd (peelPisWH fe k e) := by
  intro k
  induction k with
  | zero =>
    intro e
    unfold peelPisWH
    exact st_bind (rd_unwrapIdDefsH fe 4 e) (fun _ => st_pure _)
  | succ k ih =>
    intro e
    unfold peelPisWH
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · exact ih _
    · refine st_bind (rd_unwrapIdDefsH fe 4 e) (fun e' => ?_)
      refine st_bind (rd_viewE e') (fun v' => ?_)
      split
      · exact ih _
      · exact st_pure _

theorem rd_binderDomH : ∀ (k : Nat) (e : H), St dd (binderDomH k e) := by
  intro k
  induction k with
  | zero =>
    intro e
    unfold binderDomH
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  | succ k ih =>
    intro e
    unfold binderDomH
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · exact ih _
    · exact st_pure _

theorem rd_residualLH (o : Option H) : St dd (residualLH o) := by
  unfold residualLH
  split
  · refine st_bind (rd_viewE _) (fun v => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_headTypePWLH (fe : EnvV) (root : H) (d : Nat) (hd : H) (n : Nat) :
    St dd (headTypePWLH fe root d hd n) := by
  unfold headTypePWLH
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_bind (rd_findC fe _) (fun ci => ?_)
    split
    · refine st_bind (rd_lsLen _) (fun nus => ?_)
      split
      · refine st_bind (rd_peelPisWH fe n _) (fun p => ?_)
        refine st_bind (rd_residualLH p) (fun r => ?_)
        split
        · exact st_bind (rd_Red_lsView _) (fun _ => st_pure _)
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · refine st_bind (rd_peelPisWH fe n _) (fun p => ?_)
    refine st_bind (rd_residualLH p) (fun r => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  · split
    · refine st_bind (rd_binderDomH _ root) (fun o => ?_)
      split
      · refine st_bind (rd_peelPisWH fe n _) (fun p => ?_)
        refine st_bind (rd_residualLH p) (fun r => ?_)
        split
        · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_typeSortPWGoLH (fe : EnvV) (root : H) :
    ∀ (h : H) (d : Nat), St dd (typeSortPWGoLH fe root h d) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro d
    unfold typeSortPWGoLH
    refine st_bind (rd_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb
        exact ih _ hb _
      · exact st_throw _
    · exact st_pure _
    · refine st_bind (rd_Red_appFn h) (fun _ => ?_)
      exact st_bind (rd_Red_numArgs h) (fun _ =>
        rd_headTypePWLH fe root d _ _)

theorem rd_typeSortPWLH (fe : EnvV) (T : H) : St dd (typeSortPWLH fe T) := by
  unfold typeSortPWLH
  exact rd_typeSortPWGoLH fe T T 0

theorem rd_headProofPWLH (fe : EnvV) (hd : H) :
    St dd (headProofPWLH fe hd) := by
  unfold headProofPWLH
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_bind (rd_findC fe _) (fun ci => ?_)
    split
    · refine st_bind (rd_lsLen _) (fun nus => ?_)
      split
      · refine st_bind (rd_typeSortPWLH fe _) (fun dt => ?_)
        split
        · exact st_bind (rd_Red_lsView _) (fun _ => st_pure _)
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · refine st_bind (rd_typeSortPWLH fe _) (fun dt => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _
  · refine st_bind (rd_findTableC fe _) (fun tb => ?_)
    split
    · split
      · split
        · refine st_bind (rd_typeSortPWLH fe _) (fun dt => ?_)
          split
          · exact st_pure _
          · exact st_pure _
        · exact st_throw _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_proofPWGoLH (fe : EnvV) : ∀ (h : H), St dd (proofPWGoLH fe h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    unfold proofPWGoLH
    refine st_bind (rd_viewE h) (fun v => ?_)
    split
    · split
      · rename_i hb; exact ih _ hb
      · exact st_throw _
    · split
      · rename_i hb; exact ih _ hb
      · exact st_throw _
    · split
      · rename_i hb; exact ih _ hb
      · exact st_throw _
    · exact rd_headProofPWLH fe h

theorem rd_ctorViewH (fe : EnvV) (e : Handle) : St dd (ctorViewH fe e) := by
  unfold ctorViewH
  refine st_bind (rd_Red_appFn e) (fun hd => ?_)
  refine st_bind (rd_Red_view hd) (fun hv => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun ci => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_ctorFamilyH (fe : EnvV) (induct : Handle) :
    St dd (ctorFamilyH fe induct) := by
  unfold ctorFamilyH
  refine st_bind (rd_Red_findC fe induct) (fun ci => ?_)
  split
  · exact st_pure _
  · exact st_pure _

theorem rd_rulesNeverZeroH (fe : EnvV) :
    ∀ (rules : List RecRuleH), St dd (rulesNeverZeroH fe rules) := by
  intro rules
  cases rules with
  | nil => unfold rulesNeverZeroH; exact st_pure _
  | cons rl rest =>
    unfold rulesNeverZeroH
    refine st_bind (rd_Red_findC fe _) (fun ci => ?_)
    split
    · refine st_bind (rd_ctorFamilyH fe _) (fun cf => ?_)
      split
      · exact st_pure _
      · exact st_pure _
    · exact st_pure _

theorem rd_iotaNoCertH (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) :
    St dd (iotaNoCertH fe isK induct n) := by
  unfold iotaNoCertH
  split
  · exact st_pure _
  · refine st_bind (rd_ctorFamilyH fe induct) (fun cf => ?_)
    split
    · exact st_pure _
    · exact st_pure _

theorem st_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : RM α} {k : α → RM β}
    (ha : St dd a) (hb : St dd b) (hk : ∀ x, St dd (k x)) :
    St dd (if c then a >>= k else b >>= k) :=
  st_ite (st_bind ha hk) (st_bind hb hk)

theorem rd_viewS (h : H) : St dd (viewS h) := by
  unfold viewS
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_levelsH (us : H) : St dd (levelsH us) := by
  unfold levelsH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  first | exact st_pure _ | (split <;> first | exact st_pure _ | exact st_throw _)

theorem rd_hasFvarH (h : H) : St dd (M3c.hasFvarH h) := by
  unfold M3c.hasFvarH; exact st_get_pure (fun _ => rfl)

theorem rd_headViewH (e : H) : St dd (headViewH e) := by
  unfold headViewH
  exact st_bind (rd_Red_appFn e) (fun _ => rd_viewE _)

theorem rd_liftFueledH {α : Type} (o : Option α) : St dd (liftFueledH o) := by
  cases o with
  | none => unfold liftFueledH; exact st_throw _
  | some a => unfold liftFueledH; exact st_pure _

theorem rd_headHintH (fe : EnvV) (e : H) : St dd (headHintH fe e) := by
  unfold headHintH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_unfoldableHeadH (fe : EnvV) (e : H) : St dd (unfoldableHeadH fe e) := by
  unfold unfoldableHeadH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_sameConstHeadsH (a b : H) : St dd (sameConstHeadsH a b) := by
  unfold sameConstHeadsH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_etaCtorShapeH (fe : EnvV) (e : H) : St dd (etaCtorShapeH fe e) := by
  unfold etaCtorShapeH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_plainCtorH (fe : EnvV) (e : H) : St dd (plainCtorH fe e) := by
  unfold plainCtorH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_plainPairH (fe : EnvV) (a b : H) : St dd (plainPairH fe a b) := by
  unfold plainPairH
  exact st_bind (rd_plainCtorH fe a) (fun x => by cases x <;> first | exact rd_plainCtorH fe b | exact st_pure _)

theorem rd_etaCtorPartialH (fe : EnvV) (e : H) : St dd (etaCtorPartialH fe e) := by
  unfold etaCtorPartialH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_recMajorEtaH (fe : EnvV) : ∀ rs : List RecRuleH,
    St dd (recMajorEtaH fe rs) := by
  intro rs
  match rs with
  | [] => unfold recMajorEtaH; exact st_pure _
  | [rl] =>
    unfold recMajorEtaH
    (repeat' (first
         | first
             | exact st_pure _
             | exact st_throw _
             | with_reducible refine st_get_bind ?_ (fun _ => ?_)
             | exact fun _ => rfl
             | exact rd_viewE _
             | exact rd_viewS _
             | exact rd_levelsH _
             | exact rd_levelsNilQH _
             | exact rd_hasFvarH _
             | exact rd_headViewH _
             | exact rd_lsLen _
             | exact rd_isLitH _
             | exact rd_findC _ _
             | exact rd_findTableC _ _
             | exact rd_Red_appFn _
             | exact rd_Red_appArgs _
             | exact rd_Red_numArgs _
             | exact rd_liftFueledH _
         | refine st_bind ?_ (fun _ => ?_)
         | split))
  | _ :: _ :: _ => unfold recMajorEtaH; exact st_pure _

theorem rd_recEtaPartialH (fe : EnvV) (e : H) : St dd (recEtaPartialH fe e) := by
  unfold recEtaPartialH
  refine st_bind (rd_headViewH e) (fun v => ?_)
  split
  · refine st_bind (rd_findC _ _) (fun c => ?_)
    split
    · refine st_bind (rd_Red_numArgs _) (fun _ => ?_)
      refine st_bind (rd_recMajorEtaH fe _) (fun _ => ?_)
      split
      · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem rd_ioNeutralH (e : H) : St dd (ioNeutralH e) := by
  unfold ioNeutralH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_isForallEH (e : H) : St dd (isForallEH e) := by
  unfold isForallEH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_isNatZeroH (fe : EnvV) (e : H) : St dd (isNatZeroH fe e) := by
  unfold isNatZeroH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_headIsProjH (e : H) : St dd (headIsProjH e) := by
  unfold headIsProjH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_binderPairH? (lam : Bool) (a b : H) : St dd (binderPairH? lam a b) := by
  unfold binderPairH?
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_ctorTargetH (fe : EnvV) (e : H) : St dd (ctorTargetH fe e) := by
  unfold ctorTargetH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

theorem rd_ctorTargetForH (fe : EnvV) (eager : Bool) (o e : H) :
    St dd (ctorTargetForH fe eager o e) := by
  unfold ctorTargetForH
  refine st_bind (rd_hasFvarH o) (fun _ => ?_)
  split
  · exact rd_ctorTargetH _ _
  · exact st_pure _

theorem rd_ctorHeadAgainstH (fe : EnvV) (c w : H) :
    St dd (ctorHeadAgainstH fe c w) := by
  unfold ctorHeadAgainstH
  (repeat' (first
       | first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_lsLen _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_numArgs _
           | exact rd_liftFueledH _
       | refine st_bind ?_ (fun _ => ?_)
       | split))

set_option maxHeartbeats 1000000 in
theorem st_defeqBindersInnerH {K : KnotH} (hK : StKnot K) (lam : Bool) (depth : Nat) (b₁ b₂ : H) : St (depth + 1) (defeqBindersInnerH K lam depth b₁ b₂) := by
  unfold defeqBindersInnerH
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible exact hK.defeq _ _ _
    | with_reducible exact hK.infer _ _
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 1000000 in
theorem st_tryUnfoldProjAppH {K : KnotH} (hK : StKnot K) (depth : Nat) (e : H) : St depth (tryUnfoldProjAppH K depth e) := by
  unfold tryUnfoldProjAppH
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible exact rd_headIsProjH _
    | with_reducible exact hK.whnfCore _ _ _
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem modify_lsimp_st (f : RState → Memo Handle Handle) (hf : ∀ s, f (up s) = f s) : St dd (modify fun s => { s with lsimp := f s } : RM PUnit) :=
  st_modify (fun s => by show ({ up s with lsimp := f (up s) } : RState) = _; rw [hf]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem modify_eqv_st (k : Handle × Handle) (b : Bool) :
    St dd (modify fun s => s.putEqv k b : RM PUnit) := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end ConLecheX86.Prove.F11.Strict
