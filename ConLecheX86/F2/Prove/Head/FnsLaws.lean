import ConLecheX86.F2.Prove.F11.ExtKeep.Head
import ConLecheX86.F2.Prove.F11.ExtKeep.WfBack
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.KeepsC
import ConLecheX86.F2.Prove.Head.NameFacts
import ConLecheX86.F2.Prove.Head.HotHeadLaws

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.Prove.F11.ExtKeep.M3c ConLecheX86.Prove.F11.ExtKeep.M3a ConLecheX86.Prove.F11.ExtKeep.PropPW ConLecheX86.Prove.F11.ExtKeep.Iota
open ConLecheX86.F2.Prove.F11.ExtKeep (wf_back)
open ConLecheX86.F2.Prove.F11.ExtKeep.Defeq (FnsKeepX admissible_keeps1 admissible_keeps2 admissible_keeps3)

namespace ConLecheX86.F2.Prove.Head

/-! ## The store only grows -/

theorem admissible_keeps4 {α A B D E : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → D → E → RM α => ∀ a b d e, Keeps R (f a b d e)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → E → RM α) => ∀ b d e, Keeps R (g b d e)) (fun _ => admissible_keeps3 R)

section Walks

variable {lr : Handle → Handle → Array Handle → RM Handle} (hlr : ∀ L t args, KExtKeep (lr L t args))
include hlr

/-- The four routines that build a slot. -/
theorem kExtKeep_force : (∀ (A : Area) (i : Nat), KExtKeep (wmForceHF2 lr A i)) ∧ (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle), KExtKeep (wmInstLHF2 lr A t e L)) ∧
    (∀ (A : Area) (e n : Nat), KExtKeep (wmSlotsHF2 lr A e n)) ∧ (∀ (A : Area) (t : Handle) (e : Nat), KExtKeep (wmInstHF2 lr A t e)) := by
  refine wmForceHF2.mutual_fixpoint_induct lr _ _ _ _ (admissible_keeps2 _) (admissible_keeps4 _) (admissible_keeps3 _) (admissible_keeps3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i
    dsimp only
    refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_)
    split
    · exact kExtKeep_bind (ihI _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_bind (ihL _ _ _ _) (fun _ => kExtKeep_pure _)
  · intro fS ihS A t e L
    dsimp only
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    exact kExtKeep_bind (ihS _ _ _) (fun _ => kExtKeep_bind (kExtKeep_asks (hlr _ _ _)) (fun _ => kExtKeep_pure _))
  · intro fF fS ihF ihS A e n
    cases n with
    | zero => exact kExtKeep_pure _
    | succ n =>
      dsimp only
      exact kExtKeep_ite (ihS _ _ _) (kExtKeep_bind (ihF _ _) (fun _ => ihS _ _ _))
  · intro fS ihS A t e
    dsimp only
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
    exact kExtKeep_bind (ihS _ _ _) (fun _ => kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_askRangeH _ _ _ _) (fun _ => kExtKeep_pure _))

end Walks

theorem kExtKeep_wmLv (fe : EnvV) (t L : Handle) : KExtKeep (wmLvHF2 fe t L) :=
  ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP.kExtKeep_constInstH fe L t

theorem kExtKeep_noCertNear (fe : EnvV) (isK : Bool) (ind : Handle) (n : Nat) : KExtKeep (WmIota.noCertNear fe isK ind n) := by
  unfold WmIota.noCertNear noCertNearH
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_))
  exact kExtKeep_ite (kExtKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)) (kExtKeep_pure _)

/-- An entry of the kept answers about recursors is written. -/
theorem kExtKeep_rkPut (x : Nat) (s : RkSlot) : KExtKeep (rkPut x s) := kExtKeep_modify (fun _ => ExtTop.refl _)

theorem kExtKeep_rkKeep (fe : EnvV) (r cj b : Handle) (nf na : Nat) : KExtKeep (rkKeep fe r cj b nf na) := by
  unfold rkKeep
  exact kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_rkPut _ _) (kExtKeep_pure _))

/-- The rule for a major made ready. -/
theorem kExtKeep_ruleStep (fe : EnvV) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (v : MajorViewH) : KExtKeep (ruleStepHF2 fe c r isK rules v) := by
  unfold ruleStepHF2
  split
  · split
    · refine kExtKeep_bind (kExtKeep_of_stateSame <| kStateSame_Red_appArgsArr _) (fun _ => kExtKeep_ite ?_ (kExtKeep_pure _))
      refine kExtKeep_bind (kExtKeep_noCertNear _ _ _ _) (fun _ => kExtKeep_ite ?_ (kExtKeep_pure _))
      refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
      exact kExtKeep_bind (kExtKeep_ruleBodyAtH _ (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_ruleBodyCompute _) _) (fun _ => kExtKeep_bind (kExtKeep_rkKeep _ _ _ _ _ _) (fun _ => kExtKeep_pure _))
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- The short way. -/
theorem kExtKeep_shortWay {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) :
    KExtKeep (shortHF2 fe e k d c r isK rules m) := by
  unfold shortHF2
  refine kExtKeep_bind (hK.whnf _ _) (fun _ => kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_litToCtorIfNatH _ _ _) (fun _ => kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)))
  split
  · split
    · exact kExtKeep_pure _
    · exact kExtKeep_ruleStep _ _ _ _ _ _
  · exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_majorToCtorH hK _ _ _ _ _ _ _) (fun _ => kExtKeep_ruleStep _ _ _ _ _ _)
  · exact kExtKeep_pure _

theorem kExtKeep_slowWay {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) :
    KExtKeep (slowHF2 fe e k d c r isK rules m) := by
  unfold slowHF2
  exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_prepareMajorH hK _ _ _ _ _ _ _) (fun _ => kExtKeep_ruleStep _ _ _ _ _ _)

/-- A major that is no constructor's application as it stands. -/
theorem kExtKeep_prepWay {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : Handle) : KExtKeep (prepHF2 fe e k d c r cv mI isK rules m) := by
  unfold prepHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_shortWay hK _ _ _ _ _ _ _ _) (kExtKeep_ite (kExtKeep_ite ?_ (kExtKeep_slowWay hK _ _ _ _ _ _ _ _)) (kExtKeep_pure _)))
  exact kExtKeep_bind (kExtKeep_rkPut _ _) (fun _ => kExtKeep_shortWay hK _ _ _ _ _ _ _ _)

/-- `wm_iota`. -/
theorem kExtKeep_wmIota {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : Handle) : KExtKeep (WmIota.wmIotaHF2 fe e k d c r cv mI isK rules m) := by
  unfold WmIota.wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  dsimp only
  split
  · refine kExtKeep_ite (kExtKeep_ite (kExtKeep_prepWay hK _ _ _ _ _ _ _ _ _ _) (kExtKeep_ite (kExtKeep_slowWay hK _ _ _ _ _ _ _ _) (kExtKeep_pure _))) ?_
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_ite (kExtKeep_ruleStep _ _ _ _ _ _) (kExtKeep_pure _)
  · exact kExtKeep_ite (kExtKeep_slowWay hK _ _ _ _ _ _ _ _) (kExtKeep_pure _)
  · exact kExtKeep_prepWay hK _ _ _ _ _ _ _ _ _ _

theorem kExtKeep_xSeenBy (pe : Handle) (i : Nat) : KExtKeep (ConLecheX86.Hand.Model.SeenBy.xSeenByH pe i) := by
  intro s s' a h
  rw [ConLecheX86.Hand.Model.SeenBy.xSeenByH_run] at h
  cases h
  refine extTop_of_eq ?_
  unfold ConLecheX86.Hand.Model.SeenBy.seenByPut
  split
  · exact store_xPut _ _ _
  · rfl

theorem kExtKeep_askSeenBy (pe : Handle) (i : Nat) : KExtKeep (ConLecheX86.Hand.Model.SeenBy.askSeenByH pe i) := by
  unfold ConLecheX86.Hand.Model.SeenBy.askSeenByH
  exact kExtKeep_bind (kExtKeep_xSeenBy pe i) (fun _ => kExtKeep_ite (kExtKeep_asks (kExtKeep_pure _)) (kExtKeep_pure _))

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}

theorem fnsKeepX_wmC {fe : EnvV} {e : Bool} {k : KnotH} (hlr : ∀ L t args, KExtKeep (lr fe L t args)) (hask : ∀ c, KExtKeep (ask c)) (hK : KnotKeepsX k) :
    FnsKeepX (wmC lr ask fe e k) where
  force := (kExtKeep_force hlr).1
  inst := (kExtKeep_force hlr).2.2.2
  lv := fun t L => kExtKeep_asks (kExtKeep_wmLv fe t L)
  lr := hlr
  iota := fun d c us ci x => by
    cases ci with
    | recInfo cv mI rP isK rules => exact kExtKeep_wmIota hK _ _ _ _ _ _ _ _ _ _
    | _ => exact kExtKeep_throw _
  iotaRec := fun d c us ci args => by
    cases ci with
    | recInfo cv mI rP isK rules => exact ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | _ => exact kExtKeep_throw _
  seenBy := kExtKeep_askSeenBy
  askRaw := hask
  enter := by
    intro s s' a h
    by_cases r : 24880 ≤ s.hm.room
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_yes r] at h; cases h; exact ExtTop.refl _
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_no r] at h; cases h; exact ExtTop.refl _
  leave := kExtKeep_modify (fun s => ExtTop.refl _)
  head := fun p d n => kExtKeep_wmHead hK fe (numH fe) p d n
  apps := ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_Red_mkAppN
  keepHead := ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_wantPut1 e fe

/-! ## The guarded record -/

section Guard

open Classical in
/-- The same program, that answers only where the store behind it is well formed. -/
noncomputable def guardM {α : Type} (m : RM α) : RM α := fun σ => match m σ with
  | .ok q => if q.2.store.WF then .ok q else .error .exhausted
  | .error e => .error e

theorem guardM_ok {α : Type} {m : RM α} {σ : RState} {q : α × RState} : guardM m σ = .ok q ↔ m σ = .ok q ∧ q.2.store.WF := by
  unfold guardM
  cases h : m σ with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | ok q1 =>
    dsimp only
    by_cases hw : q1.2.store.WF
    · rw [ite_eq_left hw]
      exact ⟨fun h => by cases h; exact ⟨rfl, hw⟩, fun h => h.1⟩
    · rw [ite_eq_right hw]
      exact ⟨fun h => (nomatch h), fun h => by obtain ⟨h1, h2⟩ := h; cases h1; exact absurd h2 hw⟩

open Classical in
/-- The record whose iota step, and whose parts of a head form's making, answer only where the store behind them is well formed. -/
noncomputable def guardC (C : WmFns) : WmFns :=
  { C with
    iota := fun d c us ci x σ => match C.iota d c us ci x σ with
      | .ok q => if q.2.store.WF then .ok q else .error .exhausted
      | .error e => .error e
    head := fun p d k => guardM (C.head p d k)
    apps := fun f xs => guardM (C.apps f xs)
    keepHead := fun p q => guardM (C.keepHead p q) }

/-- What a run is given, over the guarded record. -/
noncomputable def guardP (P : WmP) : WmP := { P with C := guardC P.C }

open Classical in
theorem guard_iota {C : WmFns} {d : Nat} {c us : Handle} {ci : CInfoH} {x : Handle} {σ : RState} {q : IotaAns × RState} :
    (guardC C).iota d c us ci x σ = .ok q ↔ C.iota d c us ci x σ = .ok q ∧ q.2.store.WF := by
  show (match C.iota d c us ci x σ with
      | .ok q => if q.2.store.WF then .ok q else .error .exhausted
      | .error e => .error e : Except Stop (IotaAns × RState)) = _ ↔ _
  cases h : C.iota d c us ci x σ with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | ok q1 =>
    dsimp only
    by_cases hw : q1.2.store.WF
    · rw [ite_eq_left hw]
      exact ⟨fun h => by cases h; exact ⟨rfl, hw⟩, fun h => h.1⟩
    · rw [ite_eq_right hw]
      exact ⟨fun h => (nomatch h), fun h => by obtain ⟨h1, h2⟩ := h; cases h1; exact absurd h2 hw⟩

variable {P : WmP} {s : MS} {σ : RState}

/-- What the step still has to do behind the iota step. -/
def rcTail (P : WmP) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) : IotaAns → RM Next
  | .no => pure (.stop, s)
  | .ask => rRecOld P s c us (.recInfo cv mI rP isK rules) (mI + 1)
  | .fire body major nf => do
    if (← lbrM major) ≠ 0 then rRecOld P s c us (.recInfo cv mI rP isK rules) (mI + 1) else rFire s (mI + 1) (min rP (mI + 1)) body major nf

theorem rRecY_eq (P : WmP) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    rRecY P s c us cv mI rP isK rules = (do
      let q ← P.C.force s.A (s.a + mI)
      let v ← P.C.iota P.d c s.t (.recInfo cv mI rP isK rules) q.1
      rcTail P { s with A := q.2 } c us cv mI rP isK rules v) := by
  unfold rRecY rcTail
  rfl

theorem kExtKeep_rcTail (hC : FnsKeepX P.C) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (v : IotaAns) :
    KExtKeep (rcTail P s c us cv mI rP isK rules v) := by
  cases v with
  | no => exact kExtKeep_pure _
  | ask => exact ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_rRecOld hC _ _ _ _ _
  | fire body major nf =>
    exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_lbrM _) (fun _ =>
      kExtKeep_ite (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_rRecOld hC _ _ _ _ _) (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_rFire _ _ _ _ _ _))

theorem forceAll_guard (P : WmP) : ∀ (n : Nat) (A : Area) (i : Nat), forceAll (guardP P) A i n = forceAll P A i n
  | 0, _, _ => rfl
  | n + 1, A, i => by
    unfold forceAll
    simp only [forceAll_guard P n]
    rfl

/-- Behind the iota step the two records are one. -/
theorem rcTail_guard (P : WmP) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (v : IotaAns) :
    rcTail (guardP P) s c us cv mI rP isK rules v = rcTail P s c us cv mI rP isK rules v := by
  have hr : ∀ s c us ci m, rRecOld (guardP P) s c us ci m = rRecOld P s c us ci m := fun s c us ci m => by
    unfold rRecOld; rw [forceAll_guard]; rfl
  cases v <;> simp only [rcTail, hr]

/-! ### The question for an application met before, over the guarded record -/

/-- `m'` answers all that `m` answers. -/
def GLe {α : Type} (m m' : RM α) : Prop := ∀ (σ : RState) (x : α × RState), m σ = .ok x → m' σ = .ok x

theorem GLe.refl {α : Type} (m : RM α) : GLe m m := fun _ _ h => h

theorem GLe.guard {α : Type} (m : RM α) : GLe (guardM m) m := fun _ _ h => (guardM_ok.1 h).1

theorem GLe.bind {α β : Type} {m m' : RM α} {f f' : α → RM β} (h : GLe m m') (hf : ∀ a, GLe (f a) (f' a)) : GLe (m >>= f) (m' >>= f') := fun σ x hr => by
  obtain ⟨b, τ⟩ := x
  obtain ⟨a, σ1, h1, h2⟩ := gen_bind_ok hr
  rw [runBind (h _ _ h1)]; exact hf _ _ _ h2

theorem GLe.ite {α : Type} {c : Prop} [Decidable c] {m m' n n' : RM α} (h1 : GLe m m') (h2 : GLe n n') : GLe (if c then m else n) (if c then m' else n') := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1
  · rw [ite_eq_right h, ite_eq_right h]; exact h2

/-- `m` only adds to the store, and between well formed stores `m'` answers what `m` answers. -/
structure GBack {α : Type} (m m' : RM α) : Prop where
  ext : KExtKeep m
  run : ∀ (σ : RState) (x : α × RState), m σ = .ok x → σ.store.WF → x.2.store.WF → m' σ = .ok x

theorem GBack.refl {α : Type} {m : RM α} (h : KExtKeep m) : GBack m m := ⟨h, fun _ _ h _ _ => h⟩

theorem GBack.guard {α : Type} {m : RM α} (h : KExtKeep m) : GBack m (guardM m) := ⟨h, fun _ _ h _ hw => guardM_ok.2 ⟨h, hw⟩⟩

theorem GBack.bind {α β : Type} {m m' : RM α} {f f' : α → RM β} (h : GBack m m') (hf : ∀ a, GBack (f a) (f' a)) : GBack (m >>= f) (m' >>= f') := by
  refine ⟨kExtKeep_bind h.ext (fun a => (hf a).ext), fun σ x hr hwf hwf' => ?_⟩
  obtain ⟨b, τ⟩ := x
  obtain ⟨a, σ1, h1, h2⟩ := gen_bind_ok hr
  have w1 := wf_back hwf (h.ext _ _ _ h1) ((hf a).ext _ _ _ h2) hwf'
  rw [runBind (h.run _ _ h1 hwf w1)]; exact (hf a).run _ _ h2 w1 hwf'

theorem GBack.ite {α : Type} {c : Prop} [Decidable c] {m m' n n' : RM α} (h1 : GBack m m') (h2 : GBack n n') : GBack (if c then m else n) (if c then m' else n') := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1
  · rw [ite_eq_right h, ite_eq_right h]; exact h2

theorem rHotMake_of_guard (P : WmP) (s : MS) (m i : Nat) : GLe (rHotMake (guardP P) s m i) (rHotMake P s m i) := by
  unfold rHotMake
  refine .ite (.refl _) (.bind (.refl _) fun _ => .ite (.refl _) (.ite (.refl _) (.ite (.refl _) ?_)))
  refine .bind (.guard _) fun _ => .bind (.refl _) fun _ => .ite (.refl _) (.bind (.guard _) fun o => ?_)
  cases o with
  | none => exact .refl _
  | some q => exact .bind (.refl _) fun _ => .guard _

/-- The chain calls none of the routines. -/
theorem rChain_guard (P : WmP) : ∀ (c : Nat) (s : MS), rChain (guardP P) c s = rChain P c s
  | 0, s => by rw [rChain, rChain]
  | c + 1, s => by
    rw [rChain, rChain]
    have h : ∀ s, rChain (guardP P) c s = rChain P c s := rChain_guard P c
    simp only [h]
    rfl

theorem rHotHit_guard (P : WmP) (s : MS) (m : Nat) (p : Handle) : rHotHit (guardP P) s m p = rHotHit P s m p := by
  unfold rHotHit
  simp only [rChain_guard]
  rfl

theorem rHot_of_guard (P : WmP) (s : MS) (mI : Nat) : GLe (rHot (guardP P) s mI) (rHot P s mI) := by
  unfold rHot
  dsimp only
  refine .ite (.refl _) (.ite (.refl _) (.bind (.refl _) fun v => ?_))
  cases v with
  | natLit _ => exact .ite (.refl _) (.bind (.refl _) fun _ => .ite (.refl _) (.ite (.refl _) (.ite (.bind (rHotMake_of_guard P s _ _) fun _ => .refl _) (by rw [rHotHit_guard]; exact .refl _))))
  | _ => exact .refl _

theorem rHotMake_guard (hX : FnsKeepX P.C) (m i : Nat) : GBack (rHotMake P s m i) (rHotMake (guardP P) s m i) := by
  have hp : ∀ i v, GBack (putHotV i v) (putHotV i v) := fun i v => .refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_putHotV i v)
  have hg : GBack (get : RM RState) (get : RM RState) := .refl (kExtKeep_of_stateSame kStateSame_get)
  unfold rHotMake
  refine .ite (.refl (kExtKeep_pure _)) (.bind hg fun _ => .ite (.refl (kExtKeep_pure _)) (.ite (.refl (kExtKeep_pure _)) (.ite (hp _ _) ?_)))
  refine .bind (.guard (hX.apps _ _)) fun _ => .bind hg fun _ => .ite (hp _ _) (.bind (.guard (hX.head _ _ _)) fun o => ?_)
  cases o with
  | none => exact hp _ _
  | some q => exact .bind (hp _ _) fun _ => .guard (hX.keepHead _ _)

theorem rHot_guard (hX : FnsKeepX P.C) (mI : Nat) : GBack (rHot P s mI) (rHot (guardP P) s mI) := by
  have hg : GBack (get : RM RState) (get : RM RState) := .refl (kExtKeep_of_stateSame kStateSame_get)
  have hn : GBack (pure none : RM (Option Next)) (pure none) := .refl (kExtKeep_pure _)
  unfold rHot
  dsimp only
  refine .ite hn (.ite hn (.bind (.refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_view _)) fun v => ?_))
  cases v with
  | natLit _ =>
    refine .ite hn (.bind hg fun _ => .ite (.bind (.refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_putHot _ _)) fun _ => hn) ?_)
    refine .ite (.bind (.refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_putHotV _ _)) fun _ => hn) (.ite (.bind (rHotMake_guard hX _ _) fun _ => hn) ?_)
    rw [rHotHit_guard]
    exact .refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_rHotHit _ _ _)
  | _ => exact hn

/-! ### The recursor's arm -/

theorem rRecY_of_guard {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {x : Next × RState}
    (h : rRecY (guardP P) s c us cv mI rP isK rules σ = .ok x) : rRecY P s c us cv mI rP isK rules σ = .ok x := by
  obtain ⟨r, τ⟩ := x
  rw [rRecY_eq] at h ⊢
  obtain ⟨q, σ2, h3, h4⟩ := gen_bind_ok h
  obtain ⟨v, σ3, h5, h6⟩ := gen_bind_ok h4
  rw [runBind (show P.C.force s.A (s.a + mI) σ = .ok (q, σ2) from h3), runBind (show P.C.iota P.d c s.t (.recInfo cv mI rP isK rules) q.1 σ2 = .ok (v, σ3) from (guard_iota.1 h5).1)]
  rw [rcTail_guard] at h6; exact h6

theorem rRecY_guard (hX : FnsKeepX P.C) {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} :
    GBack (rRecY P s c us cv mI rP isK rules) (rRecY (guardP P) s c us cv mI rP isK rules) := by
  refine ⟨ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_rRecY hX _ _ _ _ _ _ _ _, fun σ x h hwf hwf' => ?_⟩
  obtain ⟨r, τ⟩ := x
  rw [rRecY_eq] at h ⊢
  obtain ⟨q, σ2, h3, h4⟩ := gen_bind_ok h
  obtain ⟨v, σ3, h5, h6⟩ := gen_bind_ok h4
  have x2 := hX.force _ _ _ _ _ h3
  have x3 := hX.iota _ _ _ _ _ _ _ _ h5
  have x4 := kExtKeep_rcTail hX _ _ _ _ _ _ _ _ _ _ _ _ h6
  rw [runBind (show (guardP P).C.force s.A (s.a + mI) σ = .ok (q, σ2) from h3),
    runBind (show (guardP P).C.iota (guardP P).d c s.t (.recInfo cv mI rP isK rules) q.1 σ2 = .ok (v, σ3) from guard_iota.2 ⟨h5, wf_back hwf (x2.trans x3) x4 hwf'⟩)]
  rw [rcTail_guard]; exact h6

theorem rRec_of_guard {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {x : Next × RState}
    (h : rRec (guardP P) s c us cv mI rP isK rules σ = .ok x) : rRec P s c us cv mI rP isK rules σ = .ok x := by
  refine (?_ : GLe (rRec (guardP P) s c us cv mI rP isK rules) (rRec P s c us cv mI rP isK rules)) _ _ h
  unfold rRec
  refine .bind (.refl _) fun _ => .ite (.refl _) (.ite (.refl _) (.bind (rHot_of_guard P s mI) fun o => ?_))
  cases o with
  | some r => exact .refl _
  | none => exact fun _ _ h => rRecY_of_guard h

theorem rRec_guard (hX : FnsKeepX P.C) {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {x : Next × RState}
    (h : rRec P s c us cv mI rP isK rules σ = .ok x) (hwf : σ.store.WF) (hwf' : x.2.store.WF) : rRec (guardP P) s c us cv mI rP isK rules σ = .ok x := by
  refine (?_ : GBack (rRec P s c us cv mI rP isK rules) (rRec (guardP P) s c us cv mI rP isK rules)).run _ _ h hwf hwf'
  unfold rRec
  refine .bind (.refl (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_lsLen us)) fun _ => .ite (.refl (kExtKeep_pure _)) (.ite (.refl (kExtKeep_pure _)) (.bind (rHot_guard hX mI) fun o => ?_))
  cases o with
  | some r => exact .refl (kExtKeep_pure _)
  | none => exact rRecY_guard hX

/-- **A step of the guarded machine is a step of the machine.** -/
theorem guard_step {L : Lim2} {l : Lab} {x : Next × RState} (h : wmStepF2 L (guardP P) l s σ = .ok x) : wmStepF2 L P l s σ = .ok x := by
  by_cases hl : l = .recr
  · subst hl
    have h : rRecr (guardP P) s σ = .ok x := h
    show rRecr P s σ = .ok x
    unfold rRecr at h ⊢
    obtain ⟨r, τ⟩ := x
    obtain ⟨v, σ1, h1, h2⟩ := gen_bind_ok h
    rw [runBind h1]
    split at h2
    · obtain ⟨o, σ2, h3, h4⟩ := gen_bind_ok h2
      rw [runBind (show linkC P.fe _ σ1 = .ok (o, σ2) from h3)]
      split at h4
      · exact rRec_of_guard h4
      · exact (gen_throw_ok h4).elim
    · exact (gen_throw_ok h2).elim
  · cases l <;> first | exact absurd rfl hl | exact h | (with_unfolding_all exact h)

/-- **A step that ends in a well formed store is the guarded machine's.** -/
theorem step_guard {L : Lim2} (hX : FnsKeepX P.C) {l : Lab} {x : Next × RState} (h : wmStepF2 L P l s σ = .ok x) (hwf : σ.store.WF) (hwf' : x.2.store.WF) :
    wmStepF2 L (guardP P) l s σ = .ok x := by
  by_cases hl : l = .recr
  · subst hl
    have h : rRecr P s σ = .ok x := h
    show rRecr (guardP P) s σ = .ok x
    unfold rRecr at h ⊢
    obtain ⟨r, τ⟩ := x
    obtain ⟨v, σ1, h1, h2⟩ := gen_bind_ok h
    rw [runBind h1]
    have e1 : σ1 = σ := kStateSame_Red_view _ _ _ _ h1
    split at h2
    · obtain ⟨o, σ2, h3, h4⟩ := gen_bind_ok h2
      have e2 : σ2 = σ1 := (gen_pure_ok h3).2
      rw [runBind (show linkC (guardP P).fe _ σ1 = .ok (o, σ2) from h3)]
      split at h4
      · exact rRec_guard hX h4 (by rw [e2, e1]; exact hwf) hwf'
      · exact (gen_throw_ok h4).elim
    · exact (gen_throw_ok h2).elim
  · cases l <;> first | exact absurd rfl hl | exact h | (with_unfolding_all exact h)

end Guard

/-! ## What `safe_step` asks -/

/-- The table's names are not the overlay's. -/
theorem ovl_none [XHost] {W : KView} {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    ∀ n c, fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c → fe.ovl.find? (fun c => c.cv.name == n) = none := by
  intro n c hf
  have he := h.2.2.1
  rw [List.find?_eq_some_iff_getElem] at hf
  obtain ⟨hn, k, hk1, hk2, -⟩ := hf
  simp only [beq_iff_eq] at hn
  have hck : fe.base.consts[k]? = some c := by
    rw [Array.length_toList] at hk1
    rw [Array.getElem?_eq_getElem hk1, ← hk2]; simp
  have hd := he.rep.own_decl k _ hck
  rw [hn] at hd
  cases ho : fe.ovl.find? (fun c => c.cv.name == n) with
  | none => rfl
  | some c' =>
    exfalso
    have hm : c' ∈ fe.ovl := List.mem_of_find?_eq_some ho
    have hname : c'.cv.name = n := by simpa using List.find?_some ho
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
    have hrec := he.rep.ovl j c' (by rw [List.getElem?_eq_getElem hj, hjc])
    have hn : j < x.env.n := by rw [← he.rep.ovl_len]; simpa using hj
    obtain ⟨-, hnw, v, hv⟩ := he.rep.fresh j hn
    have hen : ConLecheX86.Prove.Env.entName x.env j = n := hrec.2.1.trans hname
    rw [hen] at hnw hv
    have h0 := ((he.rep.word n v hv).1).mpr hnw
    rw [hd] at h0; cases h0

theorem natExt_of {P : WmP} (hK : KnotKeepsX P.k) : NatExtF2 P := fun h hwf =>
  (ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_natTwoH hK _ _ _ _ _ _ _ _ h).ext hwf

/-- **`FnsOK` for the guarded record.** -/
theorem fnsOK_guard {P : WmP} {fe : EnvV} {e : Bool} (hC : P.C = wmC lr ask fe e P.k) (hfe : P.fe = fe) (hlr : LrOK (LvS fe) (lr fe))
    (hov : ∀ n c, fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c → fe.ovl.find? (fun c => c.cv.name == n) = none)
    (hask : ∀ {c : Handle} {σ σ' : RState} {v : Bool}, ask c σ = .ok (v, σ') → σ'.store = σ.store) (hX : FnsKeepX P.C) (hK : KnotKeepsX P.k) : FnsOK (guardP P) := by
  subst hfe
  refine fnsOK_of (P := guardP P) (lr := lr P.fe) hlr ?_ ?_ ?_ hov ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show P.C.force = _; rw [hC]; rfl
  · show P.C.inst = _; rw [hC]; rfl
  · show P.C.lv = _; rw [hC]; rfl
  · intro c σ v σ' h
    have h : P.C.askRaw c σ = .ok (v, σ') := h
    rw [hC] at h; exact hask h
  · intro d c us ci x σ v σ' h hwf
    obtain ⟨h1, h2⟩ := guard_iota.1 h
    exact ⟨(hX.iota _ _ _ _ _ _ _ _ h1).ext hwf, h2⟩
  · intro d c us ci xs σ v σ' h hwf
    exact (hX.iotaRec _ _ _ _ _ _ _ _ h).ext hwf
  · intro cheap d x σ v σ' h hwf
    exact (hK.whnfCore _ _ _ _ _ _ h).ext hwf
  · intro p d n σ v σ' h hwf
    obtain ⟨h1, h2⟩ := guardM_ok.1 h
    exact ⟨(hX.head _ _ _ _ _ _ h1).ext hwf, h2⟩
  · intro f xs σ v σ' h hwf
    obtain ⟨h1, h2⟩ := guardM_ok.1 h
    exact ⟨(hX.apps _ _ _ _ _ h1).ext hwf, h2⟩
  · intro p q σ v σ' h hwf
    obtain ⟨h1, h2⟩ := guardM_ok.1 h
    exact ⟨(hX.keepHead _ _ _ _ _ h1).ext hwf, h2⟩

end ConLecheX86.F2.Prove.Head
