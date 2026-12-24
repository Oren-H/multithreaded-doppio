import ConLecheX86.Prove.F11.KnotKeepPropPW

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW

namespace ConLecheX86.Prove.F11.KnotKeepIota

/-! ## The major as the ι step reads it, and the small readers -/

/-- `ctorViewH`: the spine head looked up in the environment view. -/
theorem kStateSame_ctorViewH (fe : EnvV) (e : Handle) : KStateSame (ctorViewH fe e) := by
  unfold ctorViewH
  refine kStateSame_bind (kStateSame_Red_appFn e) (fun hd => ?_)
  refine kStateSame_bind (kStateSame_Red_view hd) (fun hv => ?_)
  split
  · refine kStateSame_bind (kStateSame_Red_findC fe _) (fun ci => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- `isNatSuccAppH`: interns `Nat.succ`'s name, so it is `KDeclKeep` and not more. -/
theorem kDeclKeep_isNatSuccAppH (e : Handle) : KDeclKeep (isNatSuccAppH e) := by
  unfold isNatSuccAppH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun fv => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun n => ?_)
      refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
      exact kDeclKeep_bind (kDeclKeep_Red_nameH _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kStateSame_ctorFamilyH (fe : EnvV) (induct : Handle) :
    KStateSame (ctorFamilyH fe induct) := by
  unfold ctorFamilyH
  refine kStateSame_bind (kStateSame_Red_findC fe induct) (fun ci => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kStateSame_rulesNeverZeroH (fe : EnvV) :
    ∀ (rules : List RecRuleH), KStateSame (rulesNeverZeroH fe rules) := by
  intro rules
  cases rules with
  | nil => unfold rulesNeverZeroH; exact kStateSame_pure _
  | cons rl rest =>
    unfold rulesNeverZeroH
    refine kStateSame_bind (kStateSame_Red_findC fe _) (fun ci => ?_)
    split
    · refine kStateSame_bind (kStateSame_ctorFamilyH fe _) (fun cf => ?_)
      split
      · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _

theorem kStateSame_iotaNoCertH (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) :
    KStateSame (iotaNoCertH fe isK induct n) := by
  unfold iotaNoCertH
  split
  · exact kStateSame_pure _
  · refine kStateSame_bind (kStateSame_ctorFamilyH fe induct) (fun cf => ?_)
    split
    · exact kStateSame_pure _
    · exact kStateSame_pure _

/-! ## Spines, ranges and the small builders -/

theorem kDeclKeep_spineArgH (args : Array Handle) (i : Nat) : KDeclKeep (spineArgH args i) := by
  unfold spineArgH
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_Red_mkE _

theorem kDeclKeep_projNodesH (T b : Handle) :
    ∀ (is : List Nat), KDeclKeep (projNodesH T b is) := by
  intro is
  induction is with
  | nil => unfold projNodesH; exact kDeclKeep_pure _
  | cons i rest ih =>
    unfold projNodesH
    refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
    exact kDeclKeep_bind ih (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_paramLs : ∀ (ps : List Handle), KDeclKeep (paramLs ps) := by
  intro ps
  induction ps with
  | nil => unfold paramLs; exact kDeclKeep_pure _
  | cons p rest ih =>
    unfold paramLs
    refine kDeclKeep_bind (kDeclKeep_runW (fun _ _ _ hr => intern_flags hr)) (fun _ => ?_)
    exact kDeclKeep_bind ih (fun _ => kDeclKeep_pure _)

/-! ## The miss paths of M3k's two caches -/

theorem kDeclKeep_constTyCompute (fe : EnvV) (kh : Handle) :
    KDeclKeep (constTyCompute fe kh) := by
  unfold constTyCompute
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view kh)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
      exact kDeclKeep_Red_instLPH _ _ _
    · exact kDeclKeep_throw _
  · exact kDeclKeep_throw _

theorem kDeclKeep_ruleBodyCompute (fe : EnvV) (key : Handle × Handle × Handle) :
    KDeclKeep (ruleBodyCompute fe key) := by
  unfold ruleBodyCompute
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
  split
  · split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_readS _)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
      exact kDeclKeep_Red_instLPH _ _ _
    · exact kDeclKeep_throw _
  · exact kDeclKeep_throw _

/-! ## Literals to constructors -/

theorem kDeclKeep_putWhnfM (fe : EnvV) (eager : Bool) (k v : Handle) : KDeclKeep (putWhnfM fe eager k v) := by
  unfold putWhnfM
  refine kDeclKeep_bind (kDeclKeep_freshH fe k) (fun _ => kDeclKeep_modify (fun s => ?_))
  split
  · rw [store_xPut]
  · split <;> rfl

theorem kDeclKeep_keepLongH (fe : EnvV) (eager : Bool) (n : Nat) (c e : Handle) : KDeclKeep (keepLongH fe eager n c e) := by
  unfold keepLongH
  exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_putWhnfM _ _ _ _) (kDeclKeep_pure _))

theorem kDeclKeep_litToCtorIfNatH (fe : EnvV) (eager : Bool) (e : Handle) :
    KDeclKeep (litToCtorIfNatH fe eager e) := by
  unfold litToCtorIfNatH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_Red_natLitH fe) (fun b => ?_)
    exact kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_Red_natLitToCtor _) (fun _ => kDeclKeep_bind (kDeclKeep_keepLongH _ _ _ _ _) (fun _ => kDeclKeep_pure _)))
      (kDeclKeep_pure _)
  · exact kDeclKeep_pure _

/-! ## The certificate block -/

/-- `iotaCertsFullHAux`: each argument inferred and compared with its binder's domain. The raw-`bvar`
arm empties the accumulator and re-enters at the same argument list, so the empty accumulator is proved
first. -/
theorem kDeclKeep_iotaCertsFullHAux {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (d : Nat) : ∀ (args acc : List Handle) (ty : Handle),
    KDeclKeep (iotaCertsFullHAux fe eager K d ty acc args) := by
  intro args
  induction args with
  | nil => intro acc ty; unfold iotaCertsFullHAux; exact kDeclKeep_pure _
  | cons arg rest ih =>
    have base : ∀ ty : Handle, KDeclKeep (iotaCertsFullHAux fe eager K d ty [] (arg :: rest)) := by
      intro ty
      unfold iotaCertsFullHAux
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view ty)) (fun v => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (hK.infer d arg) (fun ta => ?_)
        refine kDeclKeep_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro ty
      unfold iotaCertsFullHAux
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view ty)) (fun v => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (hK.infer d arg) (fun ta => ?_)
        refine kDeclKeep_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun ty' => base ty')
      · exact kDeclKeep_pure _

theorem kDeclKeep_iotaCertsFullH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (d : Nat) (ty : Handle) (args : List Handle) :
    KDeclKeep (iotaCertsFullH fe eager K d ty args) := by
  unfold iotaCertsFullH
  exact kDeclKeep_iotaCertsFullHAux hK fe eager d args [] ty

theorem kDeclKeep_iotaIndexOkH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (mI rP cnP : Nat) (tyCtor : Handle) (margs idx : List Handle) :
    KDeclKeep (iotaIndexOkH fe eager K d mI rP cnP tyCtor margs idx) := by
  unfold iotaIndexOkH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_Red_piResidualH _ _) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun _ => ?_)
    exact kDeclKeep_defEqListH hK fe eager d _ _
  · exact kDeclKeep_pure _

/-- `majorIsProofH`: the rules' family, then one `prop_pw` call, then the major's io type. -/
theorem kDeclKeep_majorIsProofH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (rules : List RecRuleH) (m : Handle) :
    KDeclKeep (majorIsProofH fe eager K d rules m) := by
  unfold majorIsProofH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_rulesNeverZeroH fe rules)) (fun b => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_proofPWLH fe m) (fun pw => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    exact kDeclKeep_bind (kDeclKeep_asks (hK.inferIO d m)) (fun t => kDeclKeep_isPropTypeH hK fe eager d t)

/-- `formerNeverZeroH`: the stored type's residual sort substituted, or the former walked down. -/
theorem kDeclKeep_formerNeverZeroH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (d : Nat) (cvT : CValH) (caps : IndCapsH) (us : List Handle) :
    KDeclKeep (formerNeverZeroH fe eager K d cvT caps us) := by
  unfold formerNeverZeroH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_formerResSortH _)) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_Red_substLH _ _ _) (fun s' => ?_)
    exact kDeclKeep_of_stateSame (kStateSame_Red_zeronessNeverD s')
  · refine kDeclKeep_bind (kDeclKeep_Red_instLPH _ _ _) (fun ty => ?_)
    refine kDeclKeep_bind (kDeclKeep_formerSortLoopH hK _ _ _) (fun o2 => ?_)
    split
    · exact kDeclKeep_of_stateSame (kStateSame_Red_zeronessNeverD _)
    · exact kDeclKeep_pure _

theorem kDeclKeep_iotaCase3H {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat) (isK : Bool)
    (induct : Handle) (us : List Handle) :
    KDeclKeep (iotaCase3H fe eager K d isK induct us) := by
  unfold iotaCase3H
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorFamilyH fe induct)) (fun cf => ?_)
  split
  · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    exact kDeclKeep_bind (kDeclKeep_formerNeverZeroH hK fe eager _ _ _ us) (fun _ =>
      kDeclKeep_pure _)
  · exact kDeclKeep_pure _

/-- `pinArgsH`: each nested-rule pin at the recursor's levels and leading arguments. -/
theorem kDeclKeep_pinArgsH (lps us args : List Handle) (t : Nat) :
    ∀ (pins : List Handle), KDeclKeep (pinArgsH lps us args t pins) := by
  intro pins
  induction pins with
  | nil => unfold pinArgsH; exact kDeclKeep_pure _
  | cons p ps ih =>
    unfold pinArgsH
    refine kDeclKeep_bind (kDeclKeep_Red_instLPH _ _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_Red_instSpineH _ _ _) (fun _ => ?_)
    exact kDeclKeep_bind ih (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_isEquivListLH : ∀ (us vs : List Handle), KDeclKeep (isEquivListLH us vs) := by
  intro us
  induction us with
  | nil =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLH; exact kDeclKeep_pure _
    | cons v vs => unfold isEquivListLH; exact kDeclKeep_pure _
  | cons u us ih =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLH; exact kDeclKeep_pure _
    | cons v vs =>
      unfold isEquivListLH
      refine kDeclKeep_bind (kDeclKeep_isEquivLH u v) (fun o => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
      · exact ih vs

/-- An `if` whose two arms end in the SAME continuation: Lean compiles that to a join point
(`have __do_jp := …`), which `split` does not enter; this closes it without zeta-expanding the term. -/
theorem kDeclKeep_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : RM α} {k : α → RM β}
    (ha : KDeclKeep a) (hb : KDeclKeep b) (hk : ∀ x, KDeclKeep (k x)) :
    KDeclKeep (if c then a >>= k else b >>= k) :=
  kDeclKeep_ite (kDeclKeep_bind ha hk) (kDeclKeep_bind hb hk)

macro "kleaf" : tactic => `(tactic| with_reducible (first
  | exact kDeclKeep_pure _
  | exact kDeclKeep_throw _
  | exact kDeclKeep_Red_mkE _
  | exact kDeclKeep_of_stateSame (kStateSame_Red_view _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appFn _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_lsView _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_numArgs _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_findC _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_findProj _ _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_findTable _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_strOf _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_fabGuardD _ _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_zeronessNeverD _)
  | exact kDeclKeep_of_stateSame (kStateSame_formerResSortH _)
  | exact kDeclKeep_of_stateSame (kStateSame_ctorViewH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_ctorFamilyH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_rulesNeverZeroH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)
  | exact kDeclKeep_of_stateSame kStateSame_get
  | exact kDeclKeep_Red_nameH _
  | exact kDeclKeep_Red_mkAppN _ _
  | exact kDeclKeep_Red_mkAppRange _ _ _ _
  | exact kDeclKeep_Red_strLitH _
  | exact kDeclKeep_Red_natLitH _
  | exact kDeclKeep_Red_strLitToCtor _
  | exact kDeclKeep_Red_natLitToCtor _
  | exact kDeclKeep_Red_zeroL
  | exact kDeclKeep_Red_fueled _
  | exact kDeclKeep_Red_instLPH _ _ _
  | exact kDeclKeep_Red_substLH _ _ _
  | exact kDeclKeep_Red_substLsH _ _ _
  | exact kDeclKeep_Red_instSpineH _ _ _
  | exact kDeclKeep_Red_piResidualH _ _
  | exact kDeclKeep_Red_instRev _ _ _
  | exact kDeclKeep_Red_inst1 _ _ _
  | exact kDeclKeep_instListH _ _ _
  | exact kDeclKeep_isEquivLH _ _
  | exact kDeclKeep_isEquivListLH _ _
  | exact kDeclKeep_isNatSuccAppH _
  | exact kDeclKeep_spineArgH _ _
  | exact kDeclKeep_projNodesH _ _ _
  | exact kDeclKeep_paramLs _
  | exact kDeclKeep_pinArgsH _ _ _ _ _
  | exact kDeclKeep_litToCtorIfNatH _ _ _
  | exact kDeclKeep_instLevelParamsH _ _ _
  | exact kDeclKeep_constTyAtFH _ (kDeclKeep_constTyCompute _) _
  | exact kDeclKeep_ruleBodyAtH _ (kDeclKeep_ruleBodyCompute _) _))

macro "kcone" : tactic => `(tactic|
  (try simp only []
   repeat' (first
     | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
     | with_reducible refine kDeclKeep_ite ?_ ?_
     | with_reducible refine kDeclKeep_asks ?_
     | kleaf
     | with_reducible exact hK.whnf _ _
     | with_reducible exact hK.infer _ _
     | with_reducible exact hK.inferIO _ _
     | with_reducible exact hK.defeq _ _ _
     | with_reducible exact hK.whnfCore _ _ _
     | with_reducible exact kDeclKeep_proofIrrelH hK _ _ _ _ _
     | with_reducible exact kDeclKeep_isPropTypeH hK _ _ _ _
     | with_reducible exact kDeclKeep_defEqListH hK _ _ _ _ _
     | with_reducible exact kDeclKeep_formerSortLoopH hK _ _ _
     | with_reducible exact kDeclKeep_formerNeverZeroH hK _ _ _ _ _ _
     | with_reducible exact kDeclKeep_iotaCase3H hK _ _ _ _ _ _
     | with_reducible exact kDeclKeep_iotaCertsFullH hK _ _ _ _ _
     | with_reducible exact kDeclKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
     | with_reducible exact kDeclKeep_majorIsProofH hK _ _ _ _ _
     | with_reducible exact kDeclKeep_majorToCtorH hK _ _ _ _ _ _ _
     | with_reducible exact kDeclKeep_prepareMajorH hK _ _ _ _ _ _ _
     | split)))

/-! ## The major's rescues and the step -/

/-- `majorToCtorH`: the major classified, with the K and η rescues. -/
theorem kDeclKeep_majorToCtorH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    KDeclKeep (majorToCtorH fe eager K d recName isK rules major) := by
  unfold majorToCtorH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorViewH fe major)) (fun v => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci2 => ?_)
      split
      · refine kDeclKeep_ite ?_ ?_
        · refine kDeclKeep_bind (kDeclKeep_asks (hK.inferIO d major)) (fun t0 => ?_)
          refine kDeclKeep_bind (hK.whnf d t0) (fun tmaj => ?_)
          refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn tmaj)) (fun hd => ?_)
          refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
          split
          · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun _ => ?_)
            refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
            refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs tmaj))
              (fun margs => ?_)
            refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
            refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun h => ?_)
            refine kDeclKeep_bind (kDeclKeep_Red_mkAppN _ _) (fun fab => ?_)
            refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_fabGuardD d fab major))
              (fun g => ?_)
            split
            · refine kDeclKeep_bind (hK.inferIO d fab) (fun tfab => ?_)
              refine kDeclKeep_bind (hK.defeq d tmaj tfab) (fun eq => ?_)
              split
              · refine kDeclKeep_bind (kDeclKeep_proofIrrelH hK fe eager d fab major) (fun pi => ?_)
                split
                · exact kDeclKeep_of_stateSame (kStateSame_ctorViewH fe fab)
                · exact kDeclKeep_pure _
              · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · exact kDeclKeep_pure _
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findTable fe _))
            (fun tbl => ?_)
          split
          · refine kDeclKeep_bind (kDeclKeep_asks (hK.inferIO d major)) (fun t0 => ?_)
            refine kDeclKeep_bind (hK.whnf d t0) (fun tmaj => ?_)
            refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn tmaj))
              (fun hd => ?_)
            refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
            split
            · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs tmaj))
                (fun margs => ?_)
              refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _))
                (fun ustL => ?_)
              refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
              refine kDeclKeep_bind (kDeclKeep_projNodesH _ _ _) (fun projs => ?_)
              refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun h => ?_)
              refine kDeclKeep_bind (kDeclKeep_Red_mkAppN _ _) (fun fab => ?_)
              refine kDeclKeep_bind
                (kDeclKeep_of_stateSame (kStateSame_Red_fabGuardD d fab major)) (fun g => ?_)
              split
              · exact kDeclKeep_of_stateSame (kStateSame_ctorViewH fe fab)
              · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- `prepareMajorH`: the rescues on the raw major, then whnf, literal, rescue. -/
theorem kDeclKeep_prepareMajorH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    KDeclKeep (prepareMajorH fe eager K d recName isK rules major) := by
  have post : ∀ (vE : MajorViewH) (succ : Bool), KDeclKeep
      (if (vE.isCtor && !succ) = true then pure vE
       else do
         let p ← majorIsProofH fe eager K d rules vE.expr
         if p = true then pure vE
         else do
           let m0 ← K.whnf d vE.expr
           let m1 ← litToCtorIfNatH fe eager m0
           majorToCtorH fe eager K d recName isK rules m1) := by
    intro vE succ
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (kDeclKeep_majorIsProofH hK fe eager d rules _) (fun p => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (hK.whnf d _) (fun m0 => ?_)
    refine kDeclKeep_bind (kDeclKeep_litToCtorIfNatH fe eager m0) (fun m1 => ?_)
    exact kDeclKeep_majorToCtorH hK fe eager d recName isK rules m1
  have mid : ∀ vE : MajorViewH, KDeclKeep
      (if vE.isCtor = true then isNatSuccAppH vE.expr >>= fun succ =>
         (if (vE.isCtor && !succ) = true then pure vE
          else do
            let p ← majorIsProofH fe eager K d rules vE.expr
            if p = true then pure vE
            else do
              let m0 ← K.whnf d vE.expr
              let m1 ← litToCtorIfNatH fe eager m0
              majorToCtorH fe eager K d recName isK rules m1)
       else (pure false : RM Bool) >>= fun succ =>
         (if (vE.isCtor && !succ) = true then pure vE
          else do
            let p ← majorIsProofH fe eager K d rules vE.expr
            if p = true then pure vE
            else do
              let m0 ← K.whnf d vE.expr
              let m1 ← litToCtorIfNatH fe eager m0
              majorToCtorH fe eager K d recName isK rules m1)) :=
    fun vE => kDeclKeep_ite_bind (kDeclKeep_isNatSuccAppH _) (kDeclKeep_pure _) (post vE)
  unfold prepareMajorH
  refine kDeclKeep_ite (kDeclKeep_majorToCtorH hK fe eager d recName isK rules major) ?_
  exact kDeclKeep_bind (kDeclKeep_majorToCtorH hK fe eager d recName isK rules major) mid

set_option maxHeartbeats 1000000 in
/-- **The ι step declares nothing.** The rule's shape (`rl.fire`) is decided FIRST, with `cases`, before
the certificate block is walked: the block matches on it twice (once for the comparand levels, once for the
comparand arguments) with a shared continuation, which Lean compiles to a join point (`have __do_jp := …`)
that `split` cannot enter and `simp only []` can only inline by duplicating both tails. -/
theorem kDeclKeep_iotaRecH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH)
    (args : Array Handle) : KDeclKeep (iotaRecH fe eager K d c us cv mI rP isK rules args) := by
  unfold iotaRecH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
  refine kDeclKeep_bind (kDeclKeep_spineArgH _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_prepareMajorH hK _ _ _ _ _ _ _) (fun _ => ?_)
  split
  ·
    split
    ·
      rename_i rl _
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => ?_)
      refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
      refine kDeclKeep_bind ?_ (fun _ => ?_)
      ·
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_pure _) ?_
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
        cases hfire : rl.fire with
        | nested lvls pins =>
          refine kDeclKeep_bind (kDeclKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_asks (kDeclKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_Red_fueled _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_pinArgsH _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_constTyAtFH _ (kDeclKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          exact kDeclKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | plain =>
          refine kDeclKeep_bind (kDeclKeep_paramLs _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_asks (kDeclKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_Red_fueled _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_pure _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_constTyAtFH _ (kDeclKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          exact kDeclKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | levels lvls =>
          refine kDeclKeep_bind (kDeclKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_asks (kDeclKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_Red_fueled _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_pure _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_constTyAtFH _ (kDeclKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
          exact kDeclKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
      ·
        refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
        refine kDeclKeep_bind (kDeclKeep_ruleBodyAtH _ (kDeclKeep_ruleBodyCompute _) _)
          (fun _ => ?_)
        exact kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- `iotaRecAtH`: the ι step at a spine. -/
theorem kDeclKeep_iotaRecAtH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) : KDeclKeep (iotaRecAtH fe eager K d e) := by
  unfold iotaRecAtH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_numArgs e)) (fun na => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
      refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr e)) (fun as => ?_)
      exact kDeclKeep_iotaRecH hK fe eager d _ _ _ _ _ _ _ as
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

end ConLecheX86.Prove.F11.KnotKeepIota
