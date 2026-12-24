module

public import ConLecheX86.F2.Models.Head.LinkEnds

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL
open ConLecheX86.Hand.Link.ProjLazy ConLecheX86.Hand.Model.ProjLazy

/-- The laws do not name the wanted field. -/
theorem FnsLink.asked {P env : Env} {w : WmP} (h : FnsLink P env w) (b : Bool) (S : Handle) (i : Nat) :
    FnsLink P env { w with want := b, sn := S, i := i } :=
  ⟨h.knot, h.envwf, h.natk, h.link, h.cvLen, h.force, h.inst, h.lv, h.lr, h.iota, h.iotaRec, h.seenBy, h.askRaw, h.enter, h.leave, h.num, h.opKind, h.opRec, h.tabLv, h.tabSucc,
    h.numOp, h.head, h.apps, h.keepHead⟩

/-- **The answer of a run.** -/
def Ans (w : WmP) (q : LkP) (st : Store) (v : Handle × Bool) : Prop := LkAt w q st (.ret v.2) (wmStart Area.zero v.1)

/-- **`wm_proj`'s answer**: con-leche's projection rule on the structure's normal form. -/
def PjAns (w : WmP) (env : Env) (SN : Name) (PE : Expr) (i : Nat) (st : Store) (o : Option Handle) : Prop :=
  ∃ V, ConLeche.whnf .verified w.eager env w.d PE = .ok V ∧ OptSim w.d st o (reduceProjCore .verified env SN i V)

/-- A field that the continuation of the projection's step gives. -/
theorem PjAns.ofLazy {w : WmP} {env : Env} {SN : Name} {PE : Expr} {i : Nat} {st : Store} {v : Handle} (h : PLAns w.eager env w.d SN i PE st (some v)) :
    PjAns w env SN PE i st (some v) := by
  obtain ⟨M, h1, h2, h3⟩ := h v rfl
  unfold ConLeche.whnfCoreStepW at h3
  simp only [Bool.false_eq_true, ite_false] at h3
  obtain ⟨V, h4, h3⟩ := bind_ok h3
  refine ⟨V, h4, M, h1, ?_, h2⟩
  cases hr : reduceProjCore .verified env SN i V with
  | none => rw [hr] at h3; cases h3
  | some M' => rw [hr] at h3; cases h3; rfl

/-- **The start of a run** from a closed term. -/
theorem start_lk {w : WmP} {q : LkP} {σ : RState} {A : Area} {t : Handle} (hk : KOKL q.P q.env w.fe σ) (hw : A.Wf) (hcc : q.cc = false) (hd : σ.store.decodeE t = some q.X0)
    (hws : q.X0.WScoped w.d) (h0 : σ.store.lbr t = 0) (hx : q.S0.Ext σ.store) (hsn : w.want = true → σ.store.decodeN w.sn = some q.SN) :
    Lk w q .round (wmStart A t) σ :=
  ⟨hk, hw, Nat.zero_le _, Nat.le_refl _, by show Area.off 0 < _; decide, (fun h => nomatch h), fun h => absurd (hcc.symm.trans h) (by decide), hx, hsn, fun _ => hws,
    fun _ _ => ⟨hd, Nat.le_add_right _ _⟩, fun _ => rfl, rfl, _, hd, gd0_of_lbr hk.wf hd hws h0, .whnf hcc (LUp.refl _) (Nat.le_of_eq (by show 0 + ownRounds + 0 = _; omega)) (Nat.zero_le _)⟩

theorem area_zero_wf : Area.zero.Wf :=
  ⟨List.length_replicate, List.length_replicate, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩

section Proj

variable {P env : Env} {w : WmP} {σ : RState} {pe S : Handle} {i : Nat} {SN : Name} {PE : Expr}

/-- The projection rule on a kept or computed normal form. -/
theorem reduce_runs (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) (hS : σ.store.decodeN S = some SN) {v : Handle} (hv : SimE (ConLeche.whnf .verified w.eager env) w.d PE σ.store v) :
    Runs P env w.fe σ (reduceProjCoreH w.fe S i v) (PjAns w env SN PE i) := by
  obtain ⟨V, h1, h2, h3⟩ := hv
  exact (runs_of_step (reduceProjCoreH_spec (d := w.d) hk hS h1 h2 hF.envwf)).mono fun st o _ ho => ⟨V, h3, ho⟩

/-- `wm_proj`'s way by the knot's `whnf`. -/
theorem pjOld_runs (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) (hS : σ.store.decodeN S = some SN) (hp : σ.store.decodeE pe = some PE) (hw : PE.WScoped w.d) :
    Runs P env w.fe σ (pjOld w pe S i) (PjAns w env SN PE i) := by
  unfold pjOld
  exact Runs.bind (triple_iff_run.mp (hF.knot.whnf σ w.d pe PE hk hp hw)) fun v σ₁ _ hk₁ hx₁ hv => reduce_runs hF hk₁ (decodeN_ext hx₁ hS) hv

/-- **`wm_proj` over a run `m`** that answers as a run that wants the field `i`. -/
theorem pj_runs (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) (hS : σ.store.decodeN S = some SN) (hp : σ.store.decodeE pe = some PE) (hw : PE.WScoped w.d)
    {m : RM (Handle × Bool)}
    (hm : ∀ {τ : RState}, KOKL P env w.fe τ → τ.store.decodeN S = some SN → τ.store.decodeE pe = some PE → τ.store.lbr pe = 0 →
      Runs P env w.fe τ m (fun st v => Ans { w with want := true, sn := S, i := i } ⟨P, env, false, PE, SN, τ.store⟩ st v)) :
    Runs P env w.fe σ (do
      match ← probeU w.fe w.eager .whnf pe with
      | some v => reduceProjCoreH w.fe S i v
      | none =>
        if (← lbrM pe) ≠ 0 then pjOld w pe S i else
        let h ← Red.appFn pe
        let go : RM (Option Handle) := do
          if 1 < (← w.C.seenBy pe (i % 2 ^ 32)) then pjOld w pe S i else
          if !(← w.C.enter) then pjOld w pe S i else
          let (v, f) ← m
          w.C.leave
          if f then pure (some v) else do
            putUM w.fe w.eager .whnf pe v
            reduceProjCoreH w.fe S i v
        match ← Red.view pe with
        | .proj .. => go
        | .const .. | .app .. =>
          match ← Red.view h with
          | .const .. =>
            if (← keptVal h).isSome then go else
            match ← projLazyOH w.C.lr w.fe w.eager S i pe with
            | some v => pure (some v)
            | none => go
          | _ => go
        | _ => pjOld w pe S i) (PjAns w env SN PE i) := by
  have go : ∀ {τ : RState}, KOKL P env w.fe τ → τ.store.decodeN S = some SN → τ.store.decodeE pe = some PE → τ.store.lbr pe = 0 → Runs P env w.fe τ (do
      if 1 < (← w.C.seenBy pe (i % 2 ^ 32)) then pjOld w pe S i else
      if !(← w.C.enter) then pjOld w pe S i else
      let (v, f) ← m
      w.C.leave
      if f then pure (some v) else do
        putUM w.fe w.eager .whnf pe v
        reduceProjCoreH w.fe S i v) (PjAns w env SN PE i) := by
    intro τ hk hS hp h0
    refine Runs.bind (hF.seenBy pe (i % 2 ^ 32) hk) fun n σ₁ _ hk₁ hx₁ _ => ?_
    have hS₁ := decodeN_ext hx₁ hS
    have hp₁ := decodeE_ext hx₁ hp
    refine runs_ite (fun _ => pjOld_runs hF hk₁ hS₁ hp₁ hw) fun _ => Runs.bind (hF.enter hk₁) fun b σ₂ _ hk₂ hx₂ _ => ?_
    have hS₂ := decodeN_ext hx₂ hS₁
    have hp₂ := decodeE_ext hx₂ hp₁
    refine runs_ite (fun _ => pjOld_runs hF hk₂ hS₂ hp₂ hw) fun _ => Runs.bind (hm hk₂ hS₂ hp₂ (by rw [lbr_ext hx₂ hp₁, lbr_ext hx₁ hp]; exact h0)) fun v σ₃ _ hk₃ hx₃ ha => ?_
    obtain ⟨v, f⟩ := v
    dsimp only
    refine Runs.bind (hF.leave hk₃) fun _ σ₄ _ hk₄ hx₄ _ => ?_
    cases f with
    | true =>
      obtain ⟨_, _, V, M, g1, g2, g3, g4⟩ := ha
      exact Runs.pure' hk₄ ⟨V, g1, M, decodeE_ext hx₄ g3, g2, g4⟩
    | false =>
      obtain ⟨V, g1, g2, g3⟩ := ha
      have g3 : ConLeche.whnf .verified w.eager env w.d PE = .ok V ∧ SlotCount P env w.eager σ₃.store .whnf PE := g3
      obtain ⟨g3, gc⟩ := g3
      have hx := hx₃.trans hx₄
      refine Runs.bind (putUM_runs (sl := .whnf) hk₄ hF.envwf (decodeE_ext hx hp₂) (decodeE_ext hx₄ g1) hw (fun d' hd' => ?_) (slotCount_ext gc hx₄)) fun _ σ₅ _ hk₅ hx₅ _ => ?_
      · rw [ConLecheX86.Link.Slot.depth_inv hF.envwf .whnf hd' hw.to_wscopedB]; exact g3
      · exact reduce_runs hF hk₅ (decodeN_ext (hx.trans hx₅) hS₂) ⟨V, decodeE_ext (hx₄.trans hx₅) g1, g2, g3⟩
  refine Runs.bind_read (fun a s₁ h => probeU_state h) fun o ho => ?_
  rw [probeU_run] at ho
  have ho : probeVal w.fe w.eager .whnf pe σ = o := by cases ho; rfl
  cases o with
  | some v => exact reduce_runs hF hk hS (probe_sim hF.envwf hk (kept_whnf _) ho hp hw)
  | none =>
    refine Runs.bind_read (fun a s₁ h => by rw [lbrM_at] at h; cases h; rfl) fun n hn => ?_
    rw [lbrM_at] at hn
    refine runs_ite (fun _ => pjOld_runs hF hk hS hp hw) fun h0 => ?_
    have h0 : σ.store.lbr pe = 0 := by cases hn; simpa using h0
    have go₀ := go hk hS hp h0
    refine Runs.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) fun h _ => Runs.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) fun x _ => ?_
    have deep : Runs P env w.fe σ (do
        match ← Red.view h with
        | .const .. =>
          if (← keptVal h).isSome then (do
            if 1 < (← w.C.seenBy pe (i % 2 ^ 32)) then pjOld w pe S i else
            if !(← w.C.enter) then pjOld w pe S i else
            let (v, f) ← m
            w.C.leave
            if f then pure (some v) else do
              putUM w.fe w.eager .whnf pe v
              reduceProjCoreH w.fe S i v) else
          match ← projLazyOH w.C.lr w.fe w.eager S i pe with
          | some v => pure (some v)
          | none => (do
            if 1 < (← w.C.seenBy pe (i % 2 ^ 32)) then pjOld w pe S i else
            if !(← w.C.enter) then pjOld w pe S i else
            let (v, f) ← m
            w.C.leave
            if f then pure (some v) else do
              putUM w.fe w.eager .whnf pe v
              reduceProjCoreH w.fe S i v)
        | _ => (do
          if 1 < (← w.C.seenBy pe (i % 2 ^ 32)) then pjOld w pe S i else
          if !(← w.C.enter) then pjOld w pe S i else
          let (v, f) ← m
          w.C.leave
          if f then pure (some v) else do
            putUM w.fe w.eager .whnf pe v
            reduceProjCoreH w.fe S i v)) (PjAns w env SN PE i) := by
      refine Runs.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) fun y _ => ?_
      cases y
      case const =>
        dsimp only
        refine Runs.bind_read (fun a s₁ h => by rw [keptVal_run] at h; cases h; rfl) fun b _ => runs_ite (fun _ => go₀) fun _ => ?_
        have hL : Runs P env w.fe σ (projLazyOH w.C.lr w.fe w.eager S i pe) (PLAns w.eager env w.d SN i PE) :=
          projLazyOH_runs hF.lr hF.envwf hF.knot hk hS hp hw
        refine Runs.bind hL fun o σ₁ _ hk₁ hx₁ ha => ?_
        cases o with
        | some v => exact Runs.pure' hk₁ (PjAns.ofLazy ha)
        | none => exact go hk₁ (decodeN_ext hx₁ hS) (decodeE_ext hx₁ hp) (by rw [lbr_ext hx₁ hp]; exact h0)
      all_goals exact go₀
    cases x
    case proj => exact go₀
    case const => exact deep
    case app => exact deep
    all_goals exact pjOld_runs hF hk hS hp hw

end Proj

/-! ## The loop -/

/-- The projection of the last frame is read. -/
theorem frameK_read {σ σ₁ : RState} {s : MS} {a : Handle × Nat × Handle} (h : frameK s σ = .ok (a, σ₁)) : σ₁ = σ := by
  unfold frameK at h
  obtain ⟨v, s₁, h1, h2⟩ := RM.bind_ok.mp h
  have e1 := (Red.view_ok.mp h1).2
  cases v
  case proj => rw [← e1]; exact (RM.pure_ok.mp h2).2
  all_goals exact nomatch h2

/-- **The hand-over in a frame**: the projection's answer goes on in the frame before. -/
theorem frHand_goes {w : WmP} {q : LkP} (hF : FnsLink q.P q.env w) {σ σ₁ : RState} {s : MS} (h : Lk w q .frHand s σ) {S x : Handle} {i : Nat}
    (hK : frameK s σ = .ok ((S, i, x), σ)) {r : Option Handle}
    (hr : ∀ SN PE, σ.store.decodeN S = some SN → σ.store.decodeE x = some PE → PE.WScoped w.d →
      KOKL q.P q.env w.fe σ₁ ∧ σ.store.Ext σ₁.store ∧ PjAns w q.env SN PE i σ₁.store r) : Goes w q σ₁ (rFrRes w s r) := by
  obtain ⟨h1, X, hd, hwX, hPr⟩ := h.at'
  obtain ⟨X', hPX⟩ : ∃ X', Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X' := by
    rcases hPr with h | ⟨-, X', _, -, -, h⟩
    · exact ⟨X, h⟩
    · exact ⟨X', h⟩
  obtain ⟨S', x', i', SN, Sx, Xs, k, hp⟩ := hPX.pop h1
  rw [frameK_run hp.view] at hK
  cases hK
  obtain ⟨hk, hx, V, g1, g2⟩ := hr SN Sx hp.sn hp.x hp.good.1.scope
  have k1 := Kp.ofExt (env := q.env) (d := w.d) h.wf hx 0 (placeLo s.mode)
  have h' : Lk w q .frHand s σ₁ := h.next hk hx h.wf h.sb h.a h.e ⟨h1, X, decodeE_ext hx hd, hwX, hPr.keep k1 rfl rfl rfl rfl⟩
  exact frRes_goes hF rfl rfl h' h.wf h.e (hp.keep h1 k1) g1 g2 (h'.first rfl)

/-- **The runs of the loop and of `wm_proj`**, together. -/
theorem runs_link :
    (∀ (w : WmP) (l : Lab) (s : MS) (σ : RState) (v : Handle × Bool) (σ' : RState), wmLoop w l s σ = .ok (v, σ') → ∀ q : LkP, FnsLink q.P q.env w → Lk w q l s σ →
      KOKL q.P q.env w.fe σ' ∧ q.S0.Ext σ'.store ∧ Ans w q σ'.store v) ∧
    (∀ (w : WmP) (pe S : Handle) (i : Nat) (σ : RState) (o : Option Handle) (σ' : RState), wmProjH w pe S i σ = .ok (o, σ') → ∀ (P env : Env) (SN : Name) (PE : Expr),
      FnsLink P env w → KOKL P env w.fe σ → σ.store.decodeN S = some SN → σ.store.decodeE pe = some PE → PE.WScoped w.d →
      KOKL P env w.fe σ' ∧ σ.store.Ext σ'.store ∧ PjAns w env SN PE i σ'.store o) := by
  refine wmLoop.mutual_fixpoint_induct
    (motive_1 := fun f => ∀ (w : WmP) (l : Lab) (s : MS) (σ : RState) (v : Handle × Bool) (σ' : RState), f w l s σ = .ok (v, σ') → ∀ q : LkP, FnsLink q.P q.env w →
      Lk w q l s σ → KOKL q.P q.env w.fe σ' ∧ q.S0.Ext σ'.store ∧ Ans w q σ'.store v)
    (motive_2 := fun g => ∀ (w : WmP) (pe S : Handle) (i : Nat) (σ : RState) (o : Option Handle) (σ' : RState), g w pe S i σ = .ok (o, σ') → ∀ (P env : Env) (SN : Name)
      (PE : Expr), FnsLink P env w → KOKL P env w.fe σ → σ.store.decodeN S = some SN → σ.store.decodeE pe = some PE → PE.WScoped w.d →
      KOKL P env w.fe σ' ∧ σ.store.Ext σ'.store ∧ PjAns w env SN PE i σ'.store o)
    (RM.admissible_runs3 _) (RM.admissible_runs4 _) ?_ ?_
  · intro f g ihf ihg w l s σ v σ' hr q hF h
    cases l with
    | ret b =>
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨h.kok, h.ext, by cases b <;> exact h.at'⟩
    | frHand =>
      obtain ⟨⟨S, i, x⟩, σ₁, h1, hr⟩ := RM.bind_ok.mp hr
      have e1 := frameK_read h1
      rw [e1] at h1 hr
      obtain ⟨r, σ₂, h2, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨⟨l', s'⟩, σ₃, h3, hr⟩ := RM.bind_ok.mp hr
      exact ihf _ _ _ _ _ _ hr q hF (frHand_goes hF h h1 (fun SN PE hS hx hw => ihg _ _ _ _ _ _ _ h2 q.P q.env SN PE hF h.kok hS hx hw) _ _ _ h3)
    | _ =>
      obtain ⟨⟨l', s'⟩, σ₁, h1, hr⟩ := RM.bind_ok.mp hr
      exact ihf _ _ _ _ _ _ hr q hF (step_goes hF rfl rfl h _ _ _ h1)
  · intro f ihf w pe S i σ o σ' hr P env SN PE hF hk hS hp hw
    refine pj_runs hF hk hS hp hw (m := f { w with want := true, sn := S, i := i } .round (wmStart Area.zero pe)) (fun {τ} hk hS hp h0 v τ' hm => ?_) o σ' hr
    exact ihf _ _ _ _ _ _ hm ⟨P, env, false, PE, SN, τ.store⟩ (hF.asked true S i) (start_lk hk area_zero_wf rfl hp hw h0 (Store.Ext.refl _) fun _ => hS)

/-! ## The routines -/

section Routines

variable {P env : Env} {w : WmP} {σ : RState}

/-- **`wm_proj`**: con-leche's projection rule on the structure's weak head normal form. -/
theorem wmProjH_link (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) {pe S : Handle} {i : Nat} {SN : Name} {PE : Expr} (hS : σ.store.decodeN S = some SN)
    (hp : σ.store.decodeE pe = some PE) (hw : PE.WScoped w.d) :
    Runs P env w.fe σ (wmProjH w pe S i) (fun st o => ∃ V, ConLeche.whnf .verified w.eager env w.d PE = .ok V ∧
      OptSim w.d st o (reduceProjCore .verified env SN i V)) :=
  fun o σ' h => runs_link.2 w pe S i σ o σ' h P env SN PE hF hk hS hp hw

/-- **`wm_run`** on a closed term, over any words in its area: con-leche's weak head normal form of it, and the term is counted; or, the field `w.i` of
`SN` wanted, that field of it. -/
theorem wmRunG_link (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) {A : Area} (hA : A.Wf) {t : Handle} {X : Expr} {SN : Name} (hd : σ.store.decodeE t = some X)
    (hw : X.WScoped w.d) (h0 : σ.store.lbr t = 0) (hS : w.want = true → σ.store.decodeN w.sn = some SN) :
    Runs P env w.fe σ (wmRunG w A t) (fun st o => ∀ v f, o = some (v, f) →
      if f then w.want = true ∧ ∃ V, ConLeche.whnf .verified w.eager env w.d X = .ok V ∧ OptSim w.d st (some v) (reduceProjCore .verified env SN w.i V)
      else SimE (ConLeche.whnf .verified w.eager env) w.d X st v ∧ SlotCount P env w.eager st .whnf X) := by
  unfold wmRunG
  refine Runs.bind (hF.enter hk) fun b σ₁ _ hk₁ hx₁ _ => runs_ite (fun _ => Runs.pure' hk₁ fun _ _ h => nomatch h) fun _ => ?_
  have hS₁ : w.want = true → σ₁.store.decodeN w.sn = some SN := fun h => decodeN_ext hx₁ (hS h)
  have hrun : Runs P env w.fe σ₁ (wmLoop w .round (wmStart A t)) (fun st v => Ans w ⟨P, env, false, X, SN, σ₁.store⟩ st v) := fun v σ₂ h =>
    runs_link.1 _ _ _ _ _ _ h ⟨P, env, false, X, SN, σ₁.store⟩ hF
      (start_lk hk₁ hA rfl (decodeE_ext hx₁ hd) hw (by rw [lbr_ext hx₁ hd]; exact h0) (Store.Ext.refl _) hS₁)
  refine Runs.bind hrun fun v σ₂ _ hk₂ hx₂ ha => Runs.bind (hF.leave hk₂) fun _ σ₃ _ hk₃ hx₃ _ => Runs.pure' hk₃ fun v' f he => ?_
  cases he
  cases f with
  | true =>
    obtain ⟨_, g0, V, M, g1, g2, g3, g4⟩ := ha
    exact ⟨g0, V, g1, M, decodeE_ext hx₃ g3, g2, g4⟩
  | false =>
    obtain ⟨V, g1, g2, g3, gc⟩ := ha
    exact ⟨⟨V, decodeE_ext hx₃ g1, g2, g3⟩, slotCount_ext gc hx₃⟩

end Routines

end ConLecheX86.Link.Head
