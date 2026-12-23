import ConLecheX86.F2.Prove.F11.ExtKeep.Head
import ConLecheX86.F2.Prove.F11.ExtKeep.WfBack
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.KeepsC
import ConLecheX86.F2.Prove.Head.NameFacts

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
    exact kExtKeep_bind (ihS _ _ _) (fun _ => kExtKeep_bind (hlr _ _ _) (fun _ => kExtKeep_pure _))
  · intro fF fS ihF ihS A e n
    cases n with
    | zero => exact kExtKeep_pure _
    | succ n =>
      dsimp only
      exact kExtKeep_ite (ihS _ _ _) (kExtKeep_bind (ihF _ _) (fun _ => ihS _ _ _))
  · intro fS ihS A t e
    dsimp only
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
    exact kExtKeep_bind (ihS _ _ _) (fun _ => kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_Red_instRevRange _ _ _ _ _) (fun _ => kExtKeep_pure _))

end Walks

theorem kExtKeep_wmLv (fe : EnvV) (t L : Handle) : KExtKeep (wmLvHF2 fe t L) :=
  ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP.kExtKeep_constInstH fe L t

theorem kExtKeep_noCertNear (fe : EnvV) (isK : Bool) (ind : Handle) (n : Nat) : KExtKeep (WmIota.noCertNear fe isK ind n) := by
  unfold WmIota.noCertNear
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_))
  exact kExtKeep_ite (kExtKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)) (kExtKeep_pure _)

/-- `wm_iota`. -/
theorem kExtKeep_wmIota {k : KnotH} (hK : KnotKeepsX k) (fe : EnvV) (e : Bool) (d : Nat) (c us : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : Handle) : KExtKeep (WmIota.wmIotaHF2 fe e k d c us cv mI isK rules m) := by
  unfold WmIota.wmIotaHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite ?_ (kExtKeep_pure _))
  refine kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_prepareMajorH hK _ _ _ _ _ _ _) (fun v => ?_)
  split
  · split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => kExtKeep_ite ?_ (kExtKeep_pure _))
      refine kExtKeep_bind (kExtKeep_noCertNear _ _ _ _) (fun _ => kExtKeep_ite ?_ (kExtKeep_pure _))
      exact kExtKeep_bind (kExtKeep_ruleBodyAtH _ (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_ruleBodyCompute _) _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_xSeenBy (pe : Handle) (i : Nat) : KExtKeep (ConLecheX86.Hand.Model.SeenBy.xSeenByH pe i) := by
  intro s s' a h
  rw [ConLecheX86.Hand.Model.SeenBy.xSeenByH_run] at h
  cases h
  refine extTop_of_eq ?_
  unfold ConLecheX86.Hand.Model.SeenBy.seenByPut
  split
  · exact store_xPut _ _ _
  · rfl

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}

theorem fnsKeepX_wmC {fe : EnvV} {e : Bool} {k : KnotH} (hlr : ∀ L t args, KExtKeep (lr fe L t args)) (hask : ∀ c, KExtKeep (ask c)) (hK : KnotKeepsX k) :
    FnsKeepX (wmC lr ask fe e k) where
  force := (kExtKeep_force hlr).1
  inst := (kExtKeep_force hlr).2.2.2
  lv := kExtKeep_wmLv fe
  iota := fun d c us ci x => by
    cases ci with
    | recInfo cv mI rP isK rules => exact kExtKeep_bind (kExtKeep_wmIota hK _ _ _ _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
    | _ => exact kExtKeep_throw _
  iotaRec := fun d c us ci args => by
    cases ci with
    | recInfo cv mI rP isK rules => exact ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | _ => exact kExtKeep_throw _
  seenBy := kExtKeep_xSeenBy
  askRaw := hask
  enter := by
    intro s s' a h
    by_cases r : 24880 ≤ s.hm.room
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_yes r] at h; cases h; exact ExtTop.refl _
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_no r] at h; cases h; exact ExtTop.refl _
  leave := kExtKeep_modify (fun s => ExtTop.refl _)

/-! ## The guarded record -/

section Guard

open Classical in
/-- The record whose iota step answers only where the store behind it is well formed. -/
noncomputable def guardC (C : WmFns) : WmFns :=
  { C with iota := fun d c us ci x σ => match C.iota d c us ci x σ with
      | .ok q => if q.2.store.WF then .ok q else .error .exhausted
      | .error e => .error e }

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

theorem rRec_eq (P : WmP) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    rRec P s c us cv mI rP isK rules = (do
      if (← Red.lsLen us) ≠ cv.lps.length then pure (.stop, s)
      else if s.sb - s.a < mI + 1 then pure (.stop, s)
      else do
        let q ← P.C.force s.A (s.a + mI)
        let v ← P.C.iota P.d c us (.recInfo cv mI rP isK rules) q.1
        rcTail P { s with A := q.2 } c us cv mI rP isK rules v) := by
  unfold rRec rcTail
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

theorem rRec_of_guard {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {x : Next × RState}
    (h : rRec (guardP P) s c us cv mI rP isK rules σ = .ok x) : rRec P s c us cv mI rP isK rules σ = .ok x := by
  obtain ⟨r, τ⟩ := x
  rw [rRec_eq] at h ⊢
  obtain ⟨m, σ1, h1, h2⟩ := gen_bind_ok h
  rw [runBind h1]
  split at h2
  · rename_i hc; rw [ite_eq_left hc]; exact h2
  · rename_i hc; rw [ite_eq_right hc]
    split at h2
    · rename_i hc; rw [ite_eq_left hc]; exact h2
    · rename_i hc; rw [ite_eq_right hc]
      obtain ⟨q, σ2, h3, h4⟩ := gen_bind_ok h2
      obtain ⟨v, σ3, h5, h6⟩ := gen_bind_ok h4
      rw [runBind (show P.C.force s.A (s.a + mI) σ1 = .ok (q, σ2) from h3), runBind (show P.C.iota P.d c us (.recInfo cv mI rP isK rules) q.1 σ2 = .ok (v, σ3) from (guard_iota.1 h5).1)]
      rw [rcTail_guard] at h6; exact h6

theorem rRec_guard (hX : FnsKeepX P.C) {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {x : Next × RState}
    (h : rRec P s c us cv mI rP isK rules σ = .ok x) (hwf : σ.store.WF) (hwf' : x.2.store.WF) : rRec (guardP P) s c us cv mI rP isK rules σ = .ok x := by
  obtain ⟨r, τ⟩ := x
  rw [rRec_eq] at h ⊢
  obtain ⟨m, σ1, h1, h2⟩ := gen_bind_ok h
  rw [runBind h1]
  split at h2
  · rename_i hc; rw [ite_eq_left hc]; exact h2
  · rename_i hc; rw [ite_eq_right hc]
    split at h2
    · rename_i hc; rw [ite_eq_left hc]; exact h2
    · rename_i hc; rw [ite_eq_right hc]
      obtain ⟨q, σ2, h3, h4⟩ := gen_bind_ok h2
      obtain ⟨v, σ3, h5, h6⟩ := gen_bind_ok h4
      have x1 := ConLecheX86.F2.Prove.F11.ExtKeep.Defeq.kExtKeep_lsLen us _ _ _ h1
      have x2 := hX.force _ _ _ _ _ h3
      have x3 := hX.iota _ _ _ _ _ _ _ _ h5
      have x4 := kExtKeep_rcTail hX _ _ _ _ _ _ _ _ _ _ _ _ h6
      rw [runBind (show (guardP P).C.force s.A (s.a + mI) σ1 = .ok (q, σ2) from h3), 
        runBind (show (guardP P).C.iota (guardP P).d c us (.recInfo cv mI rP isK rules) q.1 σ2 = .ok (v, σ3) from
          guard_iota.2 ⟨h5, wf_back hwf ((x1.trans x2).trans x3) x4 hwf'⟩)]
      rw [rcTail_guard]; exact h6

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
  refine fnsOK_of (P := guardP P) (lr := lr P.fe) hlr ?_ ?_ ?_ hov ?_ ?_ ?_ ?_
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

end ConLecheX86.F2.Prove.Head
