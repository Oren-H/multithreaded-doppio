module

public import ConLecheX86.F2.Models.Head.LinkBind

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

/-! ## An operation on two arguments, the application not built -/

theorem natTwoH_runs {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState} (hk : KnotSpec P env fe eager k) {d : Nat} {t a b n us : Handle}
    {A B : Expr} {C : Name} {US : List Level} (hs : KOKL P env fe s₀) (hv : s₀.store.viewE? t = some (.const n us)) (ht : s₀.store.decodeE t = some (.const C US))
    (hA : s₀.store.decodeE a = some A) (hB : s₀.store.decodeE b = some B) (hwA : A.WScoped d) (hwB : B.WScoped d) (hop : (natBinOpOfH? fe n).isSome = true) :
    Runs P env fe s₀ (natTwoH k fe d t a b) (fun st o => ∃ o', reduceNat (R eager env) env d (.app (.app (.const C US) A) B) = .ok o' ∧ OptSim d st o o') := by
  have hwf := hs.wf
  unfold natTwoH
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  dsimp only
  obtain ⟨C', US', hCe, hC, hUS⟩ := view_const hwf hv ht
  cases hCe
  refine bind_det (levelsNil_run us s₀) ?_
  rw [levelsNil_iff hUS]
  cases US with
  | cons u us' => exact Runs.pure' hs ⟨none, rn_app2_lv _ _, rfl⟩
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [natBinOpOfH_eq hs.toKOK hC] at hop ⊢
    split
    · rename_i op hop
      have hCop := ofName_some hop
      subst hCop
      refine Runs.bind (hk.whnf_runs hs hA hwA) fun w₁ s₁ _ hs₁ hx₁ ⟨W₁, hW₁, hwW₁, hwhnf₁⟩ => ?_
      refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₁ hW₁)) fun o₁ s₂ _ hs₂ hx₂ ho₁ => ?_
      have hwhnf₁' : (R eager env).whnf d A = .ok W₁ := hwhnf₁
      cases o₁ with
      | none =>
        refine Runs.pure' hs₂ ⟨none, ?_, rfl⟩
        rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
        simp only [bind, Except.bind]
        rw [← rawNatLitC_eq, ← ho₁]; rfl
      | some n₁ =>
        have hB₂ := decodeE_ext (hx₁.trans hx₂) hB
        refine Runs.bind (hk.whnf_runs hs₂ hB₂ hwB) fun w₂ s₃ _ hs₃ hx₃ ⟨W₂, hW₂, hwW₂, hwhnf₂⟩ => ?_
        refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₃ hW₂)) fun o₂ s₄ _ hs₄ hx₄ ho₂ => ?_
        have hwhnf₂' : (R eager env).whnf d B = .ok W₂ := hwhnf₂
        cases o₂ with
        | none =>
          refine Runs.pure' hs₄ ⟨none, ?_, rfl⟩
          rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
          simp only [bind, Except.bind]
          rw [← rawNatLitC_eq, ← ho₁]
          simp only
          rw [hwhnf₂']
          simp only
          rw [← rawNatLitC_eq, ← ho₂]; rfl
        | some n₂ =>
          have hpure : reduceNat (R eager env) env d (.app (.app (.const op.name []) A) B) =
              .ok (some (op.result n₁ n₂)) := by
            rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
            simp only [bind, Except.bind]
            rw [← rawNatLitC_eq, ← ho₁]
            simp only
            rw [hwhnf₂']
            simp only
            rw [← rawNatLitC_eq, ← ho₂]
            simp only [natOpResult_name]; rfl
          refine bind_det (maxNat_run s₄) ?_
          split
          · exact Runs.failE'
          · split
            · rename_i x hx
              split
              · exact failE_bind
              · refine Runs.bind (mkNatLitSel_runs _ x hs₄) fun r s₅ _ hs₅ hx₅ hr => ?_
                refine Runs.pure' hs₅ ⟨_, hpure, ⟨_, hr, by rw [nbv_inl hx], ws_lit⟩⟩
            · rename_i t ht
              refine Runs.bind (lsNil_runs hs₄) fun l s₅ _ hs₅ hx₅ hl => ?_
              have hn := hs₅.view.wk (if t then .boolTrueName else .boolFalseName)
              refine Runs.bind (mkConst_runs hs₅ hn hl) fun r s₆ _ hs₆ hx₆ hr => ?_
              refine Runs.pure' hs₆ ⟨_, hpure, ⟨_, hr, ?_, ws_const⟩⟩
              rw [nbv_inr ht]; cases t <;> rfl
    · rename_i hno
      rw [hno] at hop; cases hop

/-! ## The term with a constant at its head -/

variable {w : WmP} {q : LkP} {σ : RState}

/-- The parts of a state whose head is a constant. -/
theorem HeadAt.const {env : Env} {d : Nat} {st : Store} {lo : Nat} {s : MS} {X : Expr} {n us : Handle} (h : HeadAt env d st lo 0 s X)
    (hv : st.viewE? s.t = some (.const n us)) : ∃ N US Xs, st.decodeE s.t = some (.const N US) ∧ st.decodeN n = some N ∧ st.decodeLs us = some US ∧
      ArgsR (GdL d) (LvE env) st s.A lo (placeLo s.mode) s.A.nx s.sb s.a Xs ∧ X = Expr.mkAppN (.const N US) Xs := by
  obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨N, US, g1, g2, rfl⟩ := rd_shape hv h1
  obtain rfl := h3.zero
  exact ⟨N, US, As, h1, g1, g2, h6, by rw [h7]; simp only [TState.term, inst_const]⟩

theorem unfold_const {env : Env} {K : Name} {us : List Level} {A : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hf : env.find? K = some (.defnInfo cv value hint)) (hl : us.length = cv.levelParams.length) :
    unfoldDefinition env (Expr.mkAppN (.const K us) A) = some (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) A) := by
  have hargs : (Expr.mkAppN (.const K us) A).getAppArgs = A := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
  unfold unfoldDefinition
  rw [getAppFn_const]
  simp only [hf, hl, ↓reduceIte, hargs]

theorem not_rec {env : Env} {K : Name} {c : ConstantInfo} (hf : env.find? K = some c) (hc : ∀ cv mI rP isK rules, c ≠ .recInfo cv mI rP isK rules) :
    ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules) := fun cv mI rP isK rules h => by
  rw [hf] at h; exact hc _ _ _ _ _ (Option.some.inj h)

/-- **A constant that is no recursor and no definition is the end**, when no operation answers on it. -/
theorem fin_const {env : Env} {eager : Bool} {d mode : Nat} {K : Name} {us : List Level} {A : List Expr}
    (hr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules))
    (hd : ∀ cv value hint, env.find? K = some (.defnInfo cv value hint) → us.length ≠ cv.levelParams.length)
    (hn : reduceNat (pureFns .verified eager env) env d (Expr.mkAppN (.const K us) A) = .ok none) : Fin env eager d mode (Expr.mkAppN (.const K us) A) := by
  unfold Fin
  split
  · exact whnfCore_const A hr
  · exact Ends.self (whnfCore_const A hr) hn (unfoldDefinition_none hd A)

/-- **A definition unfolded**: a round of the loop. -/
theorem delta_prog {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {mode b m : Nat} {K : Name} {us : List Level}
    {Xs : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv value hint))
    (hl : us.length = cv.levelParams.length) (h1 : mode ≠ 1) (hn : reduceNat (pureFns .verified eager env) env d (Expr.mkAppN (.const K us) Xs) = .ok none)
    (hP : Prog env eager d r cc X0 st A mode b (m + 1) (Expr.mkAppN (.const K us) Xs)) :
    Prog env eager d r cc X0 st A mode b m (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) Xs) :=
  hP.round h1 (LUp.delta (whnfCore_const Xs (not_rec hf (by intros; intro h; cases h))) hn (unfold_const hf hl))

/-- The same in `whnf_core`'s mode, above the rank. -/
theorem chain_prog {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b m : Nat} {K : Name} {us : List Level}
    {Xs : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv value hint))
    (hl : us.length = cv.levelParams.length) (hne : Xs ≠ []) (hno : NoOp K) (hr : r < rankOf hint)
    (hP : Prog env eager d r cc X0 st A 1 b (m + 1) (Expr.mkAppN (.const K us) Xs)) :
    Prog env eager d r cc X0 st A 1 b m (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) Xs) :=
  hP.chain fun _ _ h => .next (whnfCore_const Xs (not_rec hf (by intros; intro h; cases h))) ⟨K, us, cv, value, hint, Xs, rfl, hne, hf, hl, hno, hr⟩
    (unfold_const hf hl) h

/-- A definition's value is closed. -/
theorem value_ws {env : Env} (henv : EnvWF env) {K : Name} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hf : env.find? K = some (.defnInfo cv value hint)) (us : List Level) (d : Nat) : (value.instantiateLevelParams cv.levelParams us).WScoped d :=
  Expr.WScoped.of_not_hasFvar (unfoldDefinition_value_wf henv hf us).1

/-! ## The value is the next head -/

/-- The state stays when the store grows. -/
theorem Lk.hand_grow {s : MS} {σ₁ : RState} (h : Lk w q .hand s σ) (hk : KOKL q.P q.env w.fe σ₁) (hx : σ.store.Ext σ₁.store) : Lk w q .hand s σ₁ := by
  obtain ⟨X, hH, hP⟩ := h.at'
  exact h.next hk hx h.wf h.sb h.a h.e ⟨X, hH.keep (Kp.ofExt h.wf hx 0 _) (Nat.le_refl _) (Nat.zero_le _), hP.keep (Kp.ofExt h.wf hx 0 _) (Nat.zero_le _)⟩

/-- **The value of the constant at the head**, as a node at its levels. -/
theorem defnV_goes {s : MS} {v : Handle} {Y : Expr} {Xs : List Expr} (h : Lk w q .hand s σ)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.paid (Expr.mkAppN Y Xs))
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs) (hd : σ.store.decodeE v = some Y) (hw : Y.WScoped w.d) :
    Goes w q σ (rDefnV s v) := by
  unfold rDefnV
  refine Goes.run (lbrM_at v σ) (Goes.ite (fun _ => Goes.pure h) fun h0 => Goes.pure ?_)
  exact headNode h hP hA rfl hd (gd0_of_lbr h.kok.wf hd hw (by simpa using h0))

theorem defnX_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {x : Handle} {N : Name} {US : List Level} {Xs : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} (h : Lk w q .hand s σ) (ht : σ.store.decodeE s.t = some (.const N US))
    (hf : env.find? N = some (.defnInfo cv val hint)) (hl : US.length = cv.levelParams.length) (hx : σ.store.decodeE x = some val)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.paid (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) Xs))
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs) : Goes w q σ (rDefnX w s x) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  have copy : ∀ {σ₁ : RState}, KOKL q.P q.env w.fe σ₁ → σ.store.Ext σ₁.store → Goes w q σ₁ (do
      let v ← constValH w.fe s.t
      rDefnV s v) := fun {σ₁} hk hx₁ => by
    have hr : Runs q.P q.env w.fe σ₁ (constValH w.fe s.t) (fun st r => ∃ cv val hint,
        q.env.find? N = some (.defnInfo cv val hint) ∧ st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
      triple_iff_run.mp (constValAtFH_step rd_constValMiss σ₁ s.t N US hk (decodeE_ext hx₁ ht) fun _ _ _ hf' => by
        rw [hf] at hf'; cases hf'; exact hl)
    refine Goes.bind hr fun v σ₂ hk₂ hx₂ hv => ?_
    obtain ⟨cv', val', hint', hf', hv⟩ := hv
    rw [hf] at hf'; cases hf'
    have hx₁₂ := hx₁.trans hx₂
    exact defnV_goes (h.hand_grow hk₂ hx₁₂) (hP.keep (Kp.ofExt h.wf hx₁₂ 0 _) (Nat.zero_le _))
      (hA.keep hR.inst hR.ext (Keep.ofExt hx₁₂ (fun _ => True)) (fun _ _ _ => .inr trivial)) hv (value_ws hF.envwf hf US w.d)
  unfold rDefnX
  refine Goes.run (hasLPM_run x σ) (Goes.run (lbrM_at x σ) (Goes.ite (fun hh => ?_) fun _ => copy h.kok (Store.Ext.refl _)))
  refine Goes.bind (hF.askRaw s.t h.kok) fun b σ₁ hk hx₁ _ => Goes.ite (fun _ => Goes.pure ?_) fun _ => copy hk hx₁
  have hwv : val.WScoped w.d := Expr.WScoped.of_not_hasFvar (by
    have := (unfoldDefinition_value_wf hF.envwf hf US).1
    rwa [Expr.hasFvar_instantiateLevelParams] at this)
  have hx' := decodeE_ext hx₁ hx
  have ht' := decodeE_ext hx₁ ht
  have hg0 : GdL w.d 0 val := gd0_of_lbr h.kok.wf hx hwv hh.2
  have hL0 : s.t ≠ 0 := (dec_bounds h.kok.wf ht).1
  have hL : LvR σ₁.store q.env s.t val (val.instantiateLevelParams cv.levelParams US) := .inr ⟨hL0, N, US, cv, val, hint, ht', hf, hl, rfl⟩
  have hgv : GdL w.d 0 (val.instantiateLevelParams cv.levelParams US) :=
    ⟨⟨bounded_iff.mpr (by rw [hR.range hL]; exact bounded_iff.mp hg0.1.bound), value_ws hF.envwf hf US w.d⟩, hL.noSat.mpr hg0.2⟩
  refine h.next hk hx₁ h.wf h.sb h.a h.e ⟨hL0, _, ⟨val, ⟨val.instantiateLevelParams cv.levelParams US, [], Xs⟩, hx', (noSat_iff hk.wf hx').mpr hg0.2, hL, hgv, .nil,
    hA.keep hR.inst hR.ext (Keep.ofExt hx₁ (fun _ => True)) (fun _ _ _ => .inr trivial), ?_⟩, hP.keep (Kp.ofExt h.wf hx₁ 0 _) (Nat.zero_le _)⟩
  simp only [TState.term, hgv.closed]

/-! ## R4: the kept value, a number's operation -/

theorem Prog.mode1 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 1 b m X) : cc = true := by
  cases h with
  | core h0 _ _ => exact h0
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (Nat.lt_irrefl _)

theorem Prog.mode0 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 0 b m X) : cc = false ∧ ∃ k, LUp .verified eager env d k X X0 ∧ k + m ≤ whnfLoopFuel := by
  cases h with
  | whnf h0 h1 h2 => exact ⟨h0, _, h1, h2⟩
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (by omega)

theorem Prog.core1 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 1 b m X) : ∃ j, cc = true ∧ CUp eager env d r j X X0 ∧ j + m ≤ whnfLoopFuel + 4097 := by
  cases h with
  | core h0 h1 h2 => exact ⟨_, h0, h1, h2⟩
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (Nat.lt_irrefl _)

/-- One unfolding is paid. -/
theorem paid_u {s : MS} (hu : s.u ≠ 0) : s.paid = ({ s with u := s.u - 1 } : MS).paid + 1 := by unfold MS.paid; dsimp only; omega
theorem paid_c {s : MS} (hc : s.c ≠ 0) : s.paid = ({ s with c := s.c - 1 } : MS).paid + 1 := by unfold MS.paid; dsimp only; omega

/-- The record of a linked name. -/
theorem link_rec {P env : Env} (hF : FnsLink P env w) {n : Handle} {N : Name} {c : CInfoH} (hk : KOKL P env w.fe σ) (hn : σ.store.decodeN n = some N)
    (hl : w.fe.base.findH σ.store n = some c) : ∃ ci, σ.store.decCI c = some ci ∧ env.find? N = some ci ∧ w.fe.findV σ.store n = some c ∧ P.find? N = some ci := by
  have h1 := hF.link hk hl
  have h2 := rd_findV hk.view hn
  rw [h1] at h2
  obtain ⟨ci, g1, g2⟩ := h2
  exact ⟨ci, g1, g2, h1, by rw [← hk.base.find n N hn, hl]; exact g1⟩

theorem natOp_none {P env : Env} (hF : FnsLink P env w) {n : Handle} {N : Name} {US : List Level} {Xs : List Expr} (hk : KOKL P env w.fe σ)
    (hn : σ.store.decodeN n = some N) (hq : w.C.num n ≤ 8 ∨ 24 < w.C.num n) (h0 : N ≠ natSuccName) :
    reduceNat (pureFns .verified w.eager env) env w.d (Expr.mkAppN (.const N US) Xs) = .ok none := by
  obtain ⟨h1, h2⟩ := hF.num hk hn hq
  exact reduceNat_const h0 h1 h2 Xs

theorem natk_defn {env : Env} (hnk : NatKinds env) {N : Name} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hf : env.find? N = some (.defnInfo cv v hint)) : N ≠ natSuccName := by
  rintro rfl
  obtain ⟨_, _, _, _, h⟩ := hnk.2.2 _ hf
  cases h

/-- **R4: a constant.** -/
theorem const_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us : Handle} (h : Lk w q .disp s σ)
    (hv : σ.store.viewE? s.t = some (.const n us)) : Goes w q σ (rConst w s n) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  have hh := hand_lk h
  obtain ⟨-, X, hH, hPr⟩ := h.disp
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  have clink : NatQ w q σ.store s X → Lk w q .clink s σ := fun hq =>
    h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨⟨n, us, hv⟩, (fun hh => nomatch hh), X, hH, hPr, hq⟩
  have clink' : (w.C.num n ≤ 8 ∨ 24 < w.C.num n) → Lk w q .clink s σ := fun hq => clink fun N' US' ht' h0 => by
    rw [ht] at ht'; cases ht'
    rw [hX]; exact natOp_none hF h.kok hN hq h0
  unfold rConst
  dsimp only
  refine Goes.ite (fun hq => ?_) fun hq => Goes.ite (fun hq' => Goes.pure (clink' (.inr hq'))) fun hq' => ?_
  ·
    unfold rCval
    refine Goes.run (keptVal_run s.t σ) ?_
    cases hkv : σ.constVal.get? s.t with
    | none => exact Goes.pure (clink' (.inl hq))
    | some v =>
      dsimp only
      refine Goes.run (linkC_at w.fe n σ) (Goes.ite (fun _ => Goes.pure hh) fun hfd => ?_)
      refine Goes.run (lbrM_at v σ) (Goes.ite (fun _ => Goes.pure hh) fun h0 => ?_)
      obtain ⟨N', US', cv, val, hint, g1, -, g2, g3, -⟩ := h.kok.constVal s.t v hkv
      rw [ht] at g1; cases g1
      have hl := hF.cvLen h.kok hkv ht g2
      have hfP : q.P.find? N = some (.defnInfo cv val hint) := by
        cases hc : w.fe.base.findH σ.store n with
        | none => rw [hc] at hfd; exact absurd rfl hfd
        | some c =>
          obtain ⟨ci, -, r1, -, r2⟩ := link_rec hF h.kok hN hc
          rw [g2] at r1; rw [r2, ← r1]
      refine Goes.ite (fun hu => Goes.pure ?_) fun hu => Goes.pure ?_
      · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨hu, ⟨N, US, cv, val, hint, ht, g2⟩, X, hH, hPr⟩
      · have h1 : s.mode ≠ 1 := fun h1 => hu (h.core h1).1
        have hP' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb ({ s with u := s.u - 1 } : MS).paid
            (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) Xs) := by
          rw [paid_u hu, hX] at hPr
          exact delta_prog g2 hl h1 (natOp_none hF h.kok hN (.inl hq) (natk_defn hF.natk hfP)) hPr
        have hb : Lk w q .hand { s with u := s.u - 1 } σ :=
          h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr.less (by unfold MS.paid; dsimp only; omega)⟩ (fun h1' => absurd h1' h1)
        exact headNode hb hP' hA rfl g3 (gd0_of_lbr h.kok.wf g3 (value_ws hF.envwf g2 US w.d) (by simpa using h0))
  ·
    unfold rNat
    have hAl := hA.slots.1
    refine Goes.ite (fun h3 => Goes.pure (clink fun N' US' ht' h0 => ?_)) fun _ => Goes.ite (fun _ => Goes.pure hh) fun _ =>
      Goes.ite (fun _ => Goes.pure hh) fun hq2 => Goes.ite (fun _ => Goes.pure hh) fun hm => ?_
    · rw [ht] at ht'; cases ht'
      rw [hX]; exact reduceNat_args (fun hh => by omega) (fun hh => by omega)
    have hm0 : s.mode = 0 := by simpa using hm
    obtain ⟨A₀, B₀, rfl⟩ : ∃ A₀ B₀, Xs = [A₀, B₀] := by
      match Xs, hAl with
      | [A₀, B₀], _ => exact ⟨A₀, B₀, rfl⟩
      | [], h => simp at h; omega
      | [a₁], h => simp at h; omega
      | a₁ :: a₂ :: a₃ :: rs, h => simp at h; omega
    have hs0 := hA.slots.2 0 (by simp)
    have hs1 := hA.slots.2 1 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hs0 hs1
    have hgA := (hs0.good (gdInst_link w.d)).1
    have hgB := (hs1.good (gdInst_link w.d)).1
    refine Goes.bind (hF.force h.kok h.wf hs0) fun x σ₁ hk₁ hx₁ ⟨x1, _, _, k₁⟩ => ?_
    have hs1' := k₁.slot (Nat.zero_le _) (Nat.zero_le _) hs1
    refine Goes.bind (hF.force hk₁ k₁.wf hs1') fun y σ₂ hk₂ hx₂ ⟨y1, _, _, k₂⟩ => ?_
    have k₁₂ := k₁.trans k₂
    have hx₁₂ := hx₁.trans hx₂
    have hop : (natBinOpOfH? w.fe n).isSome = true := hF.numOp (by omega) (by omega)
    refine Goes.bind (natTwoH_runs hF.knot hk₂ (viewE_grow hx₁₂ hv) (decodeE_ext hx₁₂ ht) (decodeE_ext hx₂ x1) y1 hgA.scope hgB.scope hop)
      fun o σ₃ hk₃ hx₃ ⟨o', ho', hos⟩ => ?_
    have k₁₃ := k₁₂.trans (Kp.ofExt (bt := placeLo s.mode) (b := 0) k₂.wf hx₃)
    have hx₁₃ := hx₁₂.trans hx₃
    have hterm : Expr.mkAppN (.const N US) [A₀, B₀] = .app (.app (.const N US) A₀) B₀ := rfl
    have hP3 := hPr.keep k₁₃ (Nat.zero_le _)
    cases o with
    | none =>
      obtain rfl := hos
      refine Goes.pure (h.next hk₃ hx₁₃ k₁₃.wf h.sb h.a h.e ⟨⟨n, us, viewE_grow hx₁₃ hv⟩, (fun hh => nomatch hh), X, hH.keep k₁₃ (Nat.zero_le _) (Nat.zero_le _), hP3,
        fun N' US' ht' h0 => ?_⟩)
      have : σ₃.store.decodeE s.t = some (.const N' US') := ht'
      rw [decodeE_ext hx₁₃ ht] at this; cases this
      rw [hX, hterm]; exact ho'
    | some v =>
      obtain ⟨V₂, hV₂, rfl, hwV₂⟩ := hos
      refine Goes.bind (runs_of_step (isLitH_spec hk₃ hV₂)) fun b σ₄ hk₄ hx₄ hb => ?_
      subst hb
      have hx₁₄ := hx₁₃.trans hx₄
      have k₁₄ := k₁₃.trans (Kp.ofExt (bt := placeLo s.mode) (b := 0) k₁₃.wf hx₄)
      have hP4 := hPr.keep k₁₄ (Nat.zero_le _)
      obtain ⟨hop', hopn⟩ : ∃ op, NatBinOp.ofName? N = some op := by
        rw [natBinOpOfH_eq h.kok.toKOK hN] at hop; exact Option.isSome_iff_exists.mp hop
      have hmem : N ∈ natBinNames := by
        rw [ofName_some hopn]; cases hop' <;> simp [NatBinOp.name, natBinNames]
      have hwc : whnfCore .verified w.eager q.env w.d X false = .ok X := by
        rw [hX]; exact whnfCore_const _ (fun _ _ _ _ _ => hF.opRec hmem)
      have hrn : reduceNat (pureFns .verified w.eager q.env) q.env w.d X = .ok (some V₂) := by rw [hX, hterm]; exact ho'
      rw [hm0] at hP4
      refine Goes.ite (fun hb => Goes.pure ?_) fun hb => Goes.pure ?_
      · refine h.next hk₄ hx₁₄ k₁₄.wf h.sb h.a h.e ⟨V₂, decodeE_ext hx₄ hV₂, hwV₂, ?_⟩
        obtain ⟨hcc, k, g1, g2⟩ := hP4.mode0
        unfold Res
        rw [hcc]
        exact whnf_of_lup g1 (by unfold MS.paid at g2; omega) (Ends.lit hwc hrn hb)
      · refine h.next hk₄ hx₁₄ k₁₄.wf h.sb h.a h.e ⟨hm0, V₂, decodeE_ext hx₄ hV₂, hwV₂, ?_⟩
        have hle : s.n + 1 ≤ s.paid := by unfold MS.paid; omega
        exact (hP4.less hle).round (by decide) (LUp.nat hwc hrn (by simpa using hb))

end ConLecheX86.Link.Head
