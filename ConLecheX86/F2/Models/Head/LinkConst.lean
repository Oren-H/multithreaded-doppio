module

public import ConLecheX86.F2.Models.Head.LinkBind

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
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
theorem delta_prog {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {mode b n m : Nat} {K : Name} {us : List Level}
    {Xs : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv value hint))
    (hl : us.length = cv.levelParams.length) (h1 : mode ≠ 1) (hn : reduceNat (pureFns .verified eager env) env d (Expr.mkAppN (.const K us) Xs) = .ok none)
    (hP : Prog env eager d r cc X0 st A mode b n (m + 1) (Expr.mkAppN (.const K us) Xs)) :
    Prog env eager d r cc X0 st A mode b n m (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) Xs) :=
  hP.round h1 (LUp.delta (whnfCore_const Xs (not_rec hf (by intros; intro h; cases h))) hn (unfold_const hf hl))

/-- The same in `whnf_core`'s mode, above the rank. -/
theorem chain_prog {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b n m : Nat} {K : Name} {us : List Level}
    {Xs : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv value hint))
    (hl : us.length = cv.levelParams.length) (hne : Xs ≠ []) (hno : NoOp K) (hr : r < rankOf hint)
    (hP : Prog env eager d r cc X0 st A 1 b n (m + 8) (Expr.mkAppN (.const K us) Xs)) :
    Prog env eager d r cc X0 st A 1 b n m (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) Xs) :=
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
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN Y Xs))
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs) (hd : σ.store.decodeE v = some Y) (hw : Y.WScoped w.d) :
    Goes w q σ (rDefnV s v) := by
  unfold rDefnV
  refine Goes.run (lbrM_at v σ) (Goes.ite (fun _ => Goes.pure h) fun h0 => Goes.pure ?_)
  exact headNode h hP hA rfl hd (gd0_of_lbr h.kok.wf hd hw (by simpa using h0))

theorem defnX_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {x : Handle} {N : Name} {US : List Level} {Xs : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} (h : Lk w q .hand s σ) (ht : σ.store.decodeE s.t = some (.const N US))
    (hf : env.find? N = some (.defnInfo cv val hint)) (hl : US.length = cv.levelParams.length) (hx : σ.store.decodeE x = some val)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN (val.instantiateLevelParams cv.levelParams US) Xs))
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs) : Goes w q σ (rDefnX w s x) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  have copy : ∀ {σ₁ : RState}, KOKL q.P q.env w.fe σ₁ → σ.store.Ext σ₁.store → Goes w q σ₁ (do
      let v ← asks (constValH w.fe s.t)
      rDefnV s v) := fun {σ₁} hk hx₁ => by
    have hr : Runs q.P q.env w.fe σ₁ (asks (constValH w.fe s.t)) (fun st r => ∃ cv val hint,
        q.env.find? N = some (.defnInfo cv val hint) ∧ st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
      Runs.asks <| triple_iff_run.mp (constValAtFH_step rd_constValMiss σ₁.asked s.t N US hk.asked (decodeE_ext hx₁ ht) fun _ _ _ hf' => by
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

theorem Prog.mode1 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b n m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 1 b n m X) : cc = true := by
  cases h with
  | core h0 _ _ => exact h0
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (Nat.lt_irrefl _)

theorem Prog.mode0 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b n m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 0 b n m X) : cc = false ∧ ∃ k, LUp .verified eager env d k X X0 ∧ k + n + m ≤ ownRounds ∧ m ≤ hitRounds := by
  cases h with
  | whnf h0 h1 h2 h3 => exact ⟨h0, _, h1, h2, h3⟩
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (by lia)

theorem Prog.core1 {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {b n m : Nat} {X : Expr}
    (h : Prog env eager d r cc X0 st A 1 b n m X) : ∃ j, cc = true ∧ CUp eager env d r j X X0 ∧ 8 * j + m ≤ 32777 := by
  cases h with
  | core h0 h1 h2 => exact ⟨_, h0, h1, h2⟩
  | frame h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h1 (Nat.lt_irrefl _)

/-- One unfolding is paid. -/
theorem paid_u {s : MS} (hu : s.u ≠ 0) : s.paid = ({ s with u := s.u - 1 } : MS).paid + 1 := by unfold MS.paid; dsimp only; lia
theorem paid_c {s : MS} (hc : s.c ≠ 0) : s.paid = ({ s with c := s.c - 1 } : MS).paid + 8 := by unfold MS.paid; dsimp only; lia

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

end ConLecheX86.Link.Head
