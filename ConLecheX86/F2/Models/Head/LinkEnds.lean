module

public import ConLecheX86.F2.Models.Head.LinkFrame

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

variable {w : WmP} {q : LkP} {σ : RState}

/-! ## The head built -/

theorem inst_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {X : Expr} {l l' : Lab} (h : Lk w q l s σ)
    (hH : HeadAt q.env w.d σ.store 0 0 s X)
    (hat : ∀ {st : Store} {s' : MS}, s'.mode = s.mode → s'.sb = s.sb → s'.paid = s.paid → s'.n = s.n → RestAt q.env w.d st s' X → Kp q.env w.d σ.store s.A 0 (placeLo s.mode) st s'.A →
      LkAt w q st l' s')
    (hlf : l.fresh = true := by first | rfl | assumption) : Goes w q σ (do
        let (v, A) ← w.C.inst s.A s.t s.e
        pure (l', { s with A := A, t := v })) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := hH
  dsimp only at h3 h4 h5 h6 h7
  obtain rfl := h3.zero
  refine Goes.bind (hF.inst h.kok h.wf h1 h2 h5 h4) fun v σ₁ hk hx ⟨v1, _, k⟩ => Goes.pure ?_
  have hg0 : GdL w.d 0 (T'.instantiateList V) := gdInst_link w.d _ _ (h5.good hR.inst) h4
  exact h.next hk hx k.wf h.sb h.a h.e (hat rfl rfl rfl rfl ⟨_, As, v1, hg0.1.scope, (k.args (Nat.le_refl _) (Nat.zero_le _) h6).monoHi k.nx, by rw [h7]; rfl⟩ k)

theorem stop_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .stop s σ) :
    Goes w q σ (wmStep w .stop s) := by
  obtain ⟨X, hH, hP, hE⟩ := h.at'
  have hen : EnvWF q.env := by rw [hqE]; exact hF.envwf
  exact inst_goes hF hqP hqE h hH fun e1 e2 e3 e4 hr k => ⟨X, hr, .of_fin hen h.x0 (by rw [e1, e2, e3, e4]; exact hP.keep k (Nat.zero_le _)) (by rw [e1]; exact hE)⟩

theorem hand_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .hand s σ) :
    Goes w q σ (wmStep w .hand s) := by
  obtain ⟨X, hH, hP⟩ := h.at'
  exact inst_goes hF hqP hqE h hH fun e1 e2 e3 e4 hr k => ⟨X, hr, .inl (by rw [e1, e2, e3, e4]; exact hP.keep k (Nat.zero_le _))⟩

/-- **The next argument on the head**; or none is left, and the head is the term. -/
theorem give_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {X : Expr} {l : Lab} (h : Lk w q l s σ)
    (hH : RestAt q.env w.d σ.store s X) {f : Option MS → RM Next}
    (hnone : σ.store.decodeE s.t = some X → X.WScoped w.d → Goes w q σ (f none))
    (hsome : ∀ {σ₁ : RState} {s' : MS}, KOKL q.P q.env w.fe σ₁ → σ.store.Ext σ₁.store → Lk w q l s σ → s'.mode = s.mode → s'.sb = s.sb → s'.paid = s.paid → s'.u = s.u → s'.n = s.n → s'.e0 = s.e0 →
      s'.A.Wf → s'.a ≤ s'.sb → s'.e = s.e → RestAt q.env w.d σ₁.store s' X → Kp q.env w.d σ.store s.A 0 (placeLo s.mode) σ₁.store s'.A → Goes w q σ₁ (f (some s'))) :
    Goes w q σ (rGive w s >>= f) := by
  subst hqP; subst hqE
  obtain ⟨T, Xs, h1, h2, h3, h4⟩ := hH
  unfold rGive
  by_cases ha : s.a = s.sb
  · rw [ite_eq_left ha]
    obtain rfl : Xs = [] := List.eq_nil_of_length_eq_zero (by have := h3.slots.1; lia)
    intro l' s' σ' hr
    rw [runBind (show (pure none : RM (Option MS)) σ = .ok (none, σ) from rfl)] at hr
    exact hnone (by rw [h4]; exact h1) (by rw [h4]; exact h2) l' s' σ' hr
  · rw [ite_eq_right ha]
    obtain ⟨Y, Ys, rfl⟩ : ∃ Y Ys, Xs = Y :: Ys := by
      match Xs, h3.slots.1 with
      | [], h => simp at h; exact absurd h ha
      | Y :: Ys, _ => exact ⟨Y, Ys, rfl⟩
    have hlt : s.a < s.sb := by have := h3.slots.1; simp only [List.length_cons] at this; lia
    have hsl := h3.slots.2 0 (by simp)
    have hrest := args_split (ys := [Y]) (zs := Ys) h3
    simp only [List.getElem_cons_zero, Nat.add_zero, List.length_cons, List.length_nil, Nat.zero_add] at hsl hrest
    · intro l' s' σ' hr
      rw [bind_assoc] at hr
      refine (Goes.bind (hF.force h.kok h.wf hsl) fun v σ₁ hk₁ hx₁ ⟨v1, _, _, k₁⟩ => ?_) l' s' σ' hr
      dsimp only
      rw [bind_assoc]
      refine Goes.bind (rd_redMkApp hk₁ (decodeE_ext hx₁ h1) v1) fun t σ₂ hk₂ hx₂ ht => ?_
      have k := k₁.trans (Kp.ofExt (bt := placeLo s.mode) (b := 0) k₁.wf hx₂)
      refine hsome (s' := { s with A := v.2, t := t, a := s.a + 1 }) hk₂ (hx₁.trans hx₂) h rfl rfl rfl rfl rfl rfl k₁.wf hlt rfl ⟨_, Ys, ht, ?_, ?_, by rw [h4]; rfl⟩ k
      · exact ws_app_mk h2 (hsl.good (gdInst_link w.d)).1.scope
      · exact (k.args (Nat.le_refl _) (Nat.zero_le _) hrest).monoHi k.nx
where
  ws_app_mk {d : Nat} {F A : Expr} (h1 : F.WScoped d) (h2 : A.WScoped d) : (Expr.app F A).WScoped d := by simp only [Expr.WScoped]; exact ⟨h1, h2⟩

theorem stopT_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .stopT s σ) :
    Goes w q σ (wmStep w .stopT s) := by
  obtain ⟨X, hH, hE⟩ := h.at'
  refine give_goes hF hqP hqE h hH (fun hd hw => ?_) fun {σ₁ s'} hk hx _ e1 e2 e3 e4 e5 e6 hwf ha he hr k => Goes.pure ?_
  · dsimp only
    refine Goes.ite (fun h1 => Goes.pure ?_) fun h1 => Goes.pure ?_
    · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨h1, X, hd, hw, hE⟩
    · refine h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hd, hw, ?_⟩
      unfold Res
      rcases hE with ⟨_, hcc, g1, g2⟩ | ⟨h01, hP, hc⟩ | ⟨h2, _⟩
      · rw [hcc]; exact ⟨g1, g2⟩
      · obtain ⟨j, g1, g2, g3⟩ := hP.core1
        rw [g1]
        exact ⟨0 + j, by obtain ⟨c1, c2⟩ := h.core h01; unfold MS.paid at g3; lia, g2 0 X (.done hc)⟩
      · exact absurd h2 h1
  · exact h.next hk hx hwf (by rw [e2]; exact h.sb) ha (by rw [he]; exact h.e) ⟨X, hr, hE.keep k e1 e2 e3 e5⟩
      (fun h1 => by rw [e4, e5]; exact h.core (by rw [← e1]; exact h1)) fun _ => (h.first rfl).of_eq e6 e5

theorem handT_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .handT s σ) :
    Goes w q σ (wmStep w .handT s) := by
  obtain ⟨X, hH, hP⟩ := h.at'
  refine give_goes hF hqP hqE h hH (fun hd hw => ?_) fun {σ₁ s'} hk hx _ e1 e2 e3 e4 e5 e6 hwf ha he hr k => Goes.pure ?_
  · subst hqP; subst hqE
    dsimp only
    refine Goes.ite (fun h1 => ?_) fun h1 => Goes.ite (fun h0 => Goes.pure ?_) fun h0 => Goes.pure ?_
    ·
      refine Goes.giveA ?_
      refine Goes.bind (triple_iff_run.mp (hF.knot.whnfCore true (gaS σ) w.d s.t X h.kok.ga (by rw [gaS_store]; exact hd) hw)) fun r σ₁ hk₁ hx₁ ⟨V, g1, g2, g3⟩ => ?_
      rw [gaS_store] at hx₁
      refine Goes.takeA (Goes.pure (Lk.ta ?_))
      refine h.next hk₁ hx₁ h.wf h.sb h.a h.e ⟨V, g1, g2, ?_⟩
      replace hP := hP.resolve_right fun h => h.1 h1
      rw [h1] at hP
      obtain ⟨j, g4, g5, g6⟩ := hP.core1
      unfold Res
      rw [g4]
      exact ⟨0 + j, by obtain ⟨c1, c2⟩ := h.core h1; unfold MS.paid at g6; lia, g5 0 V (.done g3)⟩
    · have hP := hP.last h1
      rw [h0] at hP
      exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨h0, X, hd, hw, hP⟩
    · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨by lia, X, hd, hw, hP⟩
  · exact h.next hk hx hwf (by rw [e2]; exact h.sb) ha (by rw [he]; exact h.e) ⟨X, hr, hP.keep k e1 e2 e3 e5⟩
      (fun h1 => by rw [e4, e5]; exact h.core (by rw [← e1]; exact h1)) fun _ => (h.first rfl).of_eq e6 e5

/-! ## Rounds -/

theorem old_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .old s σ) : Goes w q σ (rOld w s) := by
  subst hqP; subst hqE
  obtain ⟨h0, X, hd, hw, hP⟩ := h.at'
  unfold rOld
  refine Goes.ite (fun _ => Goes.throw) fun hn => ?_
  dsimp only
  obtain ⟨hcc, k, g1, g2, g2'⟩ := hP.mode0
  refine Goes.give ?_
  refine Goes.bind (triple_iff_run.mp (hF.knot.whnfCore false (gvS σ) w.d s.t X h.kok.gv (by rw [gvS_store]; exact hd) hw)) fun e₁ σ₁ hk₁ hx₁ ⟨E₁, a1, a2, a3⟩ => ?_
  rw [gvS_store] at hx₁
  have hwc : whnfCore .verified w.eager q.env w.d X false = .ok E₁ := a3
  refine Goes.bind (runs_of_step (reduceNatH_spec hF.knot hk₁ a1 a2)) fun o σ₂ hk₂ hx₂ ⟨o', b1, b2⟩ => ?_
  have hx₁₂ := hx₁.trans hx₂
  have hb1 : reduceNat (pureFns .verified w.eager q.env) q.env w.d E₁ = .ok o' := b1
  have hm1 : s.mode = 1 → s.u = 0 ∧ s.n - 1 = ownRounds := fun h1 => absurd h1 (by lia)
  have ret : ∀ {σ₃ : RState} {v : Handle} {V : Expr}, KOKL q.P q.env w.fe σ₃ → σ.store.Ext σ₃.store → σ₃.store.decodeE v = some V → V.WScoped w.d →
      Ends .verified w.eager q.env w.d X V → Lk w q (.ret false) { s with n := s.n - 1, t := v } σ₃ := fun hk hx hv hwV hE =>
    h.next hk hx h.wf h.sb h.a h.e ⟨_, hv, hwV, by unfold Res; rw [hcc]; exact whnf_of_ends hF.envwf (h.x0 hcc) g1 (by lia) hE⟩ hm1
  have again : ∀ {σ₃ : RState} {v : Handle} {V : Expr}, KOKL q.P q.env w.fe σ₃ → σ.store.Ext σ₃.store → σ₃.store.decodeE v = some V → V.WScoped w.d →
      LUp .verified w.eager q.env w.d 1 V X → Lk w q .again { s with n := s.n - 1, t := v } σ₃ := fun hk hx hv hwV hu =>
    h.next hk hx h.wf h.sb h.a h.e ⟨h0, _, hv, hwV, .whnf hcc (hu.trans g1) (by dsimp only; lia) (Nat.zero_le _)⟩ hm1
  cases o with
  | some v =>
    obtain ⟨V, c1, rfl, c2⟩ := b2
    refine Goes.take ?_
    refine Goes.bind (runs_of_step (isLitH_spec (s₀ := tkS σ₂) hk₂.tk (by rw [tkS_store]; exact c1))) fun b σ₃ hk₃ hx₃ hb => ?_
    rw [tkS_store] at hx₃
    subst hb
    exact Goes.ite (fun hb => Goes.pure (ret hk₃ (hx₁₂.trans hx₃) (decodeE_ext hx₃ c1) c2 (Ends.lit hwc hb1 hb)))
      fun hb => Goes.pure (again hk₃ (hx₁₂.trans hx₃) (decodeE_ext hx₃ c1) c2 (LUp.nat hwc hb1 (by simpa using hb)))
  | none =>
    obtain rfl := b2
    dsimp only
    refine Goes.bind (Runs.asks <| runs_of_step (unfoldDefinitionH_spec hF.envwf (s₀ := σ₂.asked) hk₂.asked (decodeE_ext hx₂ a1) a2)) fun o₂ σ₃ hk₃ hx₃ hu => ?_
    cases o₂ with
    | some v =>
      obtain ⟨V, c1, c2, c3⟩ := hu
      exact Goes.take (Goes.pure (again hk₃ (hx₁₂.trans hx₃) c1 c3 (LUp.round hwc hb1 c2)).tk)
    | none =>
      have hu' : unfoldDefinition q.env E₁ = none := hu
      exact Goes.take (Goes.pure (ret hk₃ (hx₁₂.trans hx₃) (decodeE_ext (hx₂.trans hx₃) a1) a2 (Ends.stop hwc hb1 hu')).tk)

theorem again_goes {s : MS} (h : Lk w q .again s σ) : Goes w q σ (wmStep w .again s) := by
  obtain ⟨h0, X, hd, hw, hP⟩ := h.at'
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun hl => Goes.pure ?_) fun _ => Goes.pure ?_)
  · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨fun h' => absurd rfl h', h0, X, hd, gd0_of_lbr h.kok.wf hd hw hl, hP⟩ h.core fun _ h' => absurd rfl h'
  · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨h0, X, hd, hw, hP⟩ h.core fun _ h' => absurd rfl h'

theorem round_goes {s : MS} (h : Lk w q .round s σ) : Goes w q σ (wmStep w .round s) := by
  obtain ⟨hn0, h0, X, hd, hg, hP⟩ := h.at'
  obtain ⟨hcc, k, g1, g2, g2'⟩ := hP.mode0
  refine Goes.ite (fun _ => Goes.throw) fun hn => Goes.pure ?_
  have hw : (rRound s).A.Wf := ⟨h.wf.hp, h.wf.rc, Nat.le_refl _, by show Area.recLo ≤ Area.recHi + 16; decide, by show Area.recLo % 16 = 0; decide⟩
  refine h.next h.kok (Store.Ext.refl _) hw (Nat.le_refl _) (Nat.le_refl _) (slotOff_lt (Nat.le_refl _)) ⟨X, ⟨X, ⟨X, [], []⟩, hd, (noSat_iff h.kok.wf hd).mpr hg.2, LvR.refl _, hg,
    .nil, .nil, by simp only [TState.term, hg.closed, Expr.mkAppN]⟩, ?_⟩ (fun h1 => by rw [show (rRound s).mode = s.mode from rfl, h0] at h1; cases h1)
    fun _ h' => ⟨(h.first rfl h').1, by have := hn0 h'; show ownRounds ≤ s.n - 65537 + hitRounds; unfold hitRounds; lia⟩
  rw [show (rRound s).mode = 0 from h0]
  exact .whnf hcc g1 (by unfold MS.paid rRound; dsimp only; lia) (by unfold MS.paid rRound hitRounds; dsimp only; lia)

/-! ## Every step -/

/-- **Every answer of `wmStep`** from a label where `Lk` holds is a label where it holds. -/
theorem step_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {l : Lab} {s : MS} (h : Lk w q l s σ) : Goes w q σ (wmStep w l s) := by
  cases l with
  | round => exact round_goes h
  | disp =>
    obtain ⟨X, ⟨T, S, h1, _⟩, _⟩ := id h.at'
    obtain ⟨v, hv⟩ := rd_view_some h1
    unfold wmStep
    dsimp only
    refine Goes.run (view_run hv) ?_
    cases v
    case app f x => exact app_goes hF hqP hqE h hv
    case const n us => exact const_goes hF hqP hqE h hv
    case lam => exact lam_goes h ⟨_, _, hv⟩
    case proj S i x =>
      dsimp only
      refine Goes.ite (fun _ => Goes.pure (hand_lk h)) fun hm => Goes.run (lbrM_at s.t σ) (Goes.ite (fun h0 => Goes.pure ?_) fun _ => projOpen_goes hF hqP hqE h hv hm)
      obtain ⟨X, hH, hP⟩ := h.at'
      exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨hm, h0, ⟨S, i, x, hv⟩, X, hH, hP⟩
    case bvar j => exact bvar_goes h h.disp hv
    case letE => exact let_goes h hv
    case sort u =>
      obtain ⟨U, -, rfl⟩ := rd_shape hv h1
      exact plain_goes h h1 fun V => by
        rw [show (Expr.sort U).instantiateList V = .sort U by simp [Expr.instantiateList]]
        exact ⟨fun c => whnfCore_sort U, fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
    case fvar i ty =>
      obtain ⟨U, -, rfl⟩ := rd_shape hv h1
      exact plain_goes h h1 fun V => by
        rw [show (Expr.fvar (Store.numIn σ.store.ctx s.t i) U).instantiateList V = .fvar (Store.numIn σ.store.ctx s.t i) U by simp [Expr.instantiateList]]
        exact ⟨fun c => whnfCore_fvar _ U, fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
    case forallE t b =>
      obtain ⟨T₁, B₁, -, -, rfl⟩ := rd_shape hv h1
      exact plain_goes h h1 fun V => by
        simp only [Expr.instantiateList]
        exact ⟨fun c => whnfCore_forallE _ _, fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
    case natLit n =>
      obtain rfl := rd_shape hv h1
      exact plain_goes h h1 fun V => by
        rw [show (Expr.lit (.natVal n)).instantiateList V = .lit (.natVal n) by simp [Expr.instantiateList]]
        exact ⟨fun c => whnfCore_lit _, fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
    case strLit x =>
      obtain ⟨l, -, rfl⟩ := rd_shape hv h1
      exact plain_goes h h1 fun V => by
        rw [show (Expr.lit l).instantiateList V = .lit l by simp [Expr.instantiateList]]
        exact ⟨fun c => whnfCore_lit _, fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
  | ldisp =>
    obtain ⟨_, X, ⟨T, S, h1, _⟩, _⟩ := id h.at'
    obtain ⟨v, hv⟩ := rd_view_some h1
    unfold wmStep
    dsimp only
    refine Goes.run (view_run hv) ?_
    cases v
    case app f x => exact lapp_goes hF hqP hqE h hv
    case lam => exact llam_goes hF hqP hqE h ⟨_, _, hv⟩
    case bvar j => exact bvar_goes h h.ldisp hv
    case letE => exact llet_goes hF hqP hqE h hv
    all_goals exact lconv_goes hF hqP hqE h
  | clink => exact clink_goes hF hqP hqE h
  | lim => exact lim_goes hF hqP hqE h
  | recr => exact recr_goes hF hqP hqE h
  | ctor => exact ctor_goes hF hqP hqE h
  | pk => exact pk_goes hF hqP hqE h
  | halt => exact stop_goes hF hqP hqE h
  | stopT => exact stopT_goes hF hqP hqE h
  | hand => exact hand_goes hF hqP hqE h
  | handT => exact handT_goes hF hqP hqE h
  | old => exact old_goes hF hqP hqE h
  | again => exact again_goes h
  | frStop => exact frStop_goes hF hqP hqE h
  | frHand => exact Goes.throw
  | ret f => exact Goes.throw
where
  /-- A head that is its own normal form: a sort, a free variable, a product, a literal. -/
  plain_goes {s : MS} {T : Expr} (h : Lk w q .disp s σ) (hd : σ.store.decodeE s.t = some T)
      (hp : ∀ V, (∀ c, whnfCore .verified w.eager q.env w.d (T.instantiateList V) c = .ok (T.instantiateList V)) ∧ (∀ t b, T.instantiateList V ≠ .lam t b) ∧
        ∀ K us, (T.instantiateList V).getAppFn ≠ .const K us) :
      Goes w q σ (pure (.stop, s)) := by
    obtain ⟨X, hH, hP⟩ := h.at'
    obtain ⟨T', ⟨T'', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := id hH
    dsimp only at h3 h4 h5 h6 h7
    rw [hd] at h1; cases h1
    obtain rfl := h3.zero
    obtain ⟨g1, g2, g3⟩ := hp V
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hP, ?_⟩)
    rw [h7]
    unfold Fin TState.term
    split
    · exact whnfCore_stuck_head (g1 true) g2 g3 As
    · exact Ends.head (g1 false) g2 g3 As

end ConLecheX86.Link.Head
