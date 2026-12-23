module

public import ConLecheX86.F2.Models.Head.LinkClink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

variable {w : WmP} {q : LkP} {σ : RState}

/-! ## Built arguments -/

theorem decodeList_cons {st : Store} {x : Handle} {xs : List Handle} {X : Expr} {Xs : List Expr} (h : st.decodeE x = some X) (hs : st.decodeList xs = some Xs) :
    st.decodeList (x :: xs) = some (X :: Xs) := by
  unfold Store.decodeList at hs ⊢
  simp [List.mapM_cons, h, hs]

/-- **The slots `i, i + 1, ..` built**, `n` of them. -/
theorem forceAll_runs {P env : Env} (hF : FnsLink P env w) {lo bt hi : Nat} : ∀ (n : Nat) {σ : RState} {A : Area} {i : Nat} {Xs : List Expr}, KOKL P env w.fe σ → A.Wf →
    Xs.length = n → (∀ k (hk : k < Xs.length), SlotR (GdL w.d) (LvE env) σ.store A lo bt hi (i + k) Xs[k]) →
    Runs P env w.fe σ (forceAll w A i n) (fun st v => st.decodeList v.1 = some Xs ∧ Kp env w.d σ.store A 0 bt st v.2)
  | 0, σ, A, i, Xs, hk, hw, hl, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact Runs.pure' hk ⟨rfl, Kp.refl hw 0 bt⟩
  | n + 1, σ, A, i, X :: Xs, hk, hw, hl, hs => by
    have hR := relOK_link env w.d
    unfold forceAll
    have h0 := hs 0 (by simp)
    refine Runs.bind (hF.force hk hw h0) fun x σ₁ _ hk₁ hx₁ ⟨x1, _, _, k₁⟩ => ?_
    refine Runs.bind (forceAll_runs hF (lo := lo) (bt := bt) (hi := hi) n (i := i + 1) (Xs := Xs) hk₁ k₁.wf (by simpa using hl) fun k hk' => ?_) fun xs σ₂ _ hk₂ hx₂ ⟨y1, k₂⟩ => ?_
    · have := k₁.slot (Nat.zero_le _) (Nat.zero_le _) (hs (k + 1) (by simpa using hk'))
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    · exact Runs.pure' hk₂ ⟨decodeList_cons (decodeE_ext hx₂ x1) y1, k₁.trans k₂⟩

/-! ## The next head as a built term -/

/-- **`rEnter`**: a closed term is the next head, anything else is handed over with its arguments. -/
theorem enter_goes {l : Lab} {s₀ s : MS} {Y : Expr} {Xs : List Expr} (h : Lk w q l s₀ σ) (hw : s.A.Wf) (hsb : s.sb ≤ Area.nSlots) (he : Area.off s.e < 2 ^ 32)
    (hcu : s.mode = 1 → s.u = 0 ∧ s.n = whnfLoopFuel) (hd : σ.store.decodeE s.t = some Y) (hws : Y.WScoped w.d)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.paid (Expr.mkAppN Y Xs)) : Goes w q σ (rEnter s) := by
  unfold rEnter
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun h0 => Goes.pure ?_) fun _ => Goes.pure ?_)
  · have hg := gd0_of_lbr h.kok.wf hd hws h0
    exact h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, ⟨Y, [], Xs⟩, hd, (noSat_iff h.kok.wf hd).mpr hg.2, LvR.refl _, hg, .nil, hA,
      by simp only [TState.term, hg.closed]⟩, hP⟩ hcu
  · exact h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, Xs, hd, hws, ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, hP⟩ hcu

/-- The same without a step left: handed over at once. -/
theorem handT_lk {l : Lab} {s₀ s : MS} {Y : Expr} {Xs : List Expr} (h : Lk w q l s₀ σ) (hw : s.A.Wf) (hsb : s.sb ≤ Area.nSlots) (he : Area.off s.e < 2 ^ 32)
    (hcu : s.mode = 1 → s.u = 0 ∧ s.n = whnfLoopFuel) (hd : σ.store.decodeE s.t = some Y) (hws : Y.WScoped w.d)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.paid (Expr.mkAppN Y Xs)) : Lk w q .handT s σ :=
  h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, Xs, hd, hws, ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, hP⟩ hcu

/-! ## The recursor -/

/-- **What stands at a recursor's label.** -/
structure RecAt (w : WmP) (q : LkP) (σ : RState) (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (N : Name) (US : List Level)
    (CV : ConstantVal) (rs : List RecRule) (Xs : List Expr) : Prop where
  lk : Lk w q .hand s σ
  ht : σ.store.decodeE s.t = some (.const N US)
  hc : σ.store.decodeN c = some N
  hu : σ.store.decodeLs us = some US
  hf : q.env.find? N = some (.recInfo CV mI rP isK rs)
  hlps : CV.levelParams.length = cv.lps.length
  hcv : σ.store.decCV cv = some CV
  hrs : rules.mapM σ.store.decRule = some rs
  hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs
  hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.paid (Expr.mkAppN (.const N US) Xs)
  hn : reduceNat (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) Xs) = .ok none

/-- No reduct: the recursor's application is the end. -/
theorem RecAt.stop {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal}
    {rs : List RecRule} {Xs : List Expr} (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs Xs)
    (hι : ∀ ys zs, ys ++ zs = Xs → ys.length = mI + 1 →
      iotaRec .verified (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) ys) = .ok none) {e : Nat} (he : Area.off e < 2 ^ 32) :
    Lk w q .stop { s with e := e } σ := by
  have hg : GdL w.d 0 (.const N US) := ⟨Good.const, trivial⟩
  refine h.lk.next h.lk.kok (Store.Ext.refl _) h.lk.wf h.lk.sb h.lk.a he ⟨_, ⟨_, ⟨.const N US, [], Xs⟩, h.ht, (noSat_iff h.lk.kok.wf h.ht).mpr trivial, LvR.refl _, hg, .nil,
    ArgsR.of_slots _ h.hA.slots.1 (fun k hk => (h.hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, ?_, ?_⟩ h.lk.core
  · simp only [TState.term, hg.closed]; exact h.hP
  · simp only [TState.term, hg.closed]
    unfold Fin
    split
    · exact whnfCore_rec_stuck Xs h.hf hι
    · exact Ends.self (whnfCore_rec_stuck Xs h.hf hι) h.hn (unfoldDefinition_none (fun _ _ _ h' => by rw [h.hf] at h'; cases h') Xs)

/-- The store and the area grow under it. -/
theorem RecAt.keep {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal}
    {rs : List RecRule} {Xs : List Expr} {σ₁ : RState} {A' : Area} (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs Xs) (hk : KOKL q.P q.env w.fe σ₁)
    (k : Kp q.env w.d σ.store s.A 0 (placeLo s.mode) σ₁.store A') :
    RecAt w q σ₁ { s with A := A' } c us cv mI rP isK rules N US CV rs Xs := by
  have hR := relOK_link q.env w.d
  have hA' := (k.args (Nat.zero_le _) (Nat.zero_le _) h.hA).monoHi k.nx
  have hP' := h.hP.keep k (Nat.zero_le _)
  obtain ⟨X, hH, hPr⟩ := h.lk.at'
  exact ⟨h.lk.next hk k.ext k.wf h.lk.sb h.lk.a h.lk.e ⟨X, hH.keep k (Nat.le_refl _) (Nat.zero_le _), hPr.keep k (Nat.zero_le _)⟩ h.lk.core, decodeE_ext k.ext h.ht,
    decodeN_ext k.ext h.hc, decodeLs_ext k.ext h.hu, h.hf, h.hlps, ConLecheX86.Link.decCV_ext k.ext h.hcv, ConLecheX86.Link.IotaRec.decRules_ext k.ext h.hrs, hA', hP', h.hn⟩

/-- The iota step in front of the arguments behind the major. -/
theorem iota_up {env : Env} {eager c : Bool} {d : Nat} {N : Name} {US : List Level} {CV : ConstantVal} {mI rP : Nat} {isK : Bool} {rs : List RecRule}
    {ys zs : List Expr} {e : Expr} (hf : env.find? N = some (.recInfo CV mI rP isK rs)) (hl : ys.length = mI + 1)
    (hι : iotaRec .verified (pureFns .verified eager env) env d (Expr.mkAppN (.const N US) ys) = .ok (some e)) :
    Up .verified eager env c d (Expr.mkAppN e zs) (Expr.mkAppN (.const N US) (ys ++ zs)) := by
  rw [mkAppN_append]; exact (Up.iota hf hl hι).mkAppN _

theorem args_split {A : Area} {st : Store} {Gd : Nat → Expr → Prop} {Lv : Store → Handle → Expr → Expr → Prop} {lo bt hi sb a : Nat} {ys zs : List Expr}
    (h : ArgsR Gd Lv st A lo bt hi sb a (ys ++ zs)) : ArgsR Gd Lv st A lo bt hi sb (a + ys.length) zs := by
  obtain ⟨h1, h2⟩ := h.slots
  rw [List.length_append] at h1
  refine ArgsR.of_slots zs (by omega) fun k hk => ?_
  have := h2 (ys.length + k) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rwa [Nat.add_assoc]

theorem slotOff_lt {i : Nat} (h : i ≤ Area.nSlots) : Area.off i < 2 ^ 32 := by unfold Area.off; unfold Area.nSlots at h; omega

/-- A recursor at another number of levels has no rule. -/
theorem iotaRec_none_levels {env : Env} {r : CoreFns} {d : Nat} {N : Name} {US : List Level} {CV : ConstantVal} {mI rP : Nat} {isK : Bool} {rs : List RecRule}
    (hf : env.find? N = some (.recInfo CV mI rP isK rs)) (hl : US.length ≠ CV.levelParams.length) (ys : List Expr) :
    iotaRec .verified r env d (Expr.mkAppN (.const N US) ys) = .ok none := by
  unfold iotaRec
  rw [getAppFn_const]
  simp only [hf, hl, false_and, and_false, ↓reduceIte]; rfl

/-- **The whole rule on its built arguments.** -/
theorem recOld_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr}
    (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs (ys ++ zs)) (hl : ys.length = mI + 1) (hlv : US.length = cv.lps.length) :
    Goes w q σ (rRecOld w s c us (.recInfo cv mI rP isK rules) (mI + 1)) := by
  subst hqP; subst hqE
  have hab := h.lk.a
  have hsb := h.lk.sb
  have hAl := h.hA.slots.1
  rw [List.length_append] at hAl
  unfold rRecOld
  refine Goes.bind (forceAll_runs hF (mI + 1) (i := s.a) (Xs := ys) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) h.lk.kok h.lk.wf hl fun k hk => ?_)
    fun v σ₁ hk₁ hx₁ ⟨v1, k₁⟩ => ?_
  · have := h.hA.slots.2 k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at this
  have h1 := h.keep hk₁ k₁
  have hwy : ∀ a ∈ ys, a.WScoped w.d := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := (h.hA.slots.2 k (by rw [List.length_append]; omega)).good (gdInst_link w.d)
    rw [List.getElem_append_left hk] at this
    exact this.1.scope
  refine Goes.bind (hF.iotaRec hk₁ h1.hcv h1.hrs h1.hf h1.hc h1.hu hlv v1 hl hwy) fun o σ₂ hk₂ hx₂ ho => ?_
  obtain ⟨oE, hι, hos⟩ := ho
  have h2 := h1.keep hk₂ (Kp.ofExt (b := 0) (bt := placeLo s.mode) k₁.wf hx₂)
  have he : Area.off (s.a + (mI + 1)) < 2 ^ 32 := slotOff_lt (by omega)
  cases o with
  | none =>
    obtain rfl := hos
    refine Goes.pure (h2.stop (fun ys' zs' hz hl' => ?_) he)
    obtain ⟨rfl, -⟩ := List.append_inj hz (by omega)
    exact hι
  | some r =>
    obtain ⟨V, hV, rfl, hwV⟩ := hos
    have hA2 := args_split h2.hA
    rw [hl] at hA2
    have hup : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store v.2 s.mode s.sb s.paid (Expr.mkAppN V zs) := h2.hP.up (iota_up h.hf hl hι)
    have hP3 : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store v.2 s.mode s.sb
        ({ s with A := v.2, t := r, e := s.a + (mI + 1), a := s.a + (mI + 1), c := s.c - 1 } : MS).paid (Expr.mkAppN V zs) :=
      hup.less (by unfold MS.paid; dsimp only; omega)
    dsimp only
    refine Goes.ite (fun _ => Goes.pure ?_) fun _ => ?_
    · exact handT_lk (Y := V) (Xs := zs) h2.lk k₁.wf hsb he h.lk.core hV hwV hA2 hP3
    · exact enter_goes (Y := V) (Xs := zs) h2.lk k₁.wf hsb he h.lk.core hV hwV hA2 hP3

/-! ## The rule's body over the slots -/

theorem gdS_args {n : Nat} : ∀ {fs : List Expr} {H : Expr}, GdS n (Expr.mkAppN H fs) → GdS n H ∧ ∀ f ∈ fs, GdS n f
  | [], _, h => ⟨h, fun _ h => absurd h (by simp)⟩
  | a :: fs, H, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := gdS_args (H := .app H a) (fs := fs) h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    exact ⟨⟨h1.1, h2.1⟩, fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨h1.2, h2.2⟩
      · exact h3 f hf⟩

/-- **The rule fires**: its body over the first arguments and the constructor's fields. -/
theorem fire_goes {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr} {body major : Handle} {nf : Nat} {B H : Expr}
    {fs : List Expr} (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs (ys ++ zs)) (hl : ys.length = mI + 1)
    (hB : σ.store.decodeE body = some B) (hwB : B.WScoped w.d) (hM : σ.store.decodeE major = some (Expr.mkAppN H fs)) (hnf : nf ≤ fs.length)
    (hwf' : ∀ f ∈ fs, f.WScoped w.d) (h0 : σ.store.lbr major = 0)
    (hι : iotaRec .verified (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) ys) =
      .ok (some (B.instantiateList (ys.take (min rP (mI + 1)) ++ fs.drop (fs.length - nf)).reverse))) :
    Goes w q σ (rFire s (mI + 1) (min rP (mI + 1)) body major nf) := by
  have hR := relOK_link q.env w.d
  have hab := h.lk.a
  have hsb := h.lk.sb
  have hwf := h.lk.kok.wf
  have hAl := h.hA.slots.1
  rw [List.length_append] at hAl
  generalize hp : min rP (mI + 1) = p at *
  have hpl : p ≤ ys.length := by omega
  by_cases hroom : p + nf < σ.store.lbr body ∨ min s.sb (s.a + (p + nf)) < p + nf + (s.sb - (s.a + (mI + 1))) ∨ s.c = 0
  · intro l s' σ' hr
    rw [rFire_hand hroom] at hr
    cases hr; exact h.lk
  · obtain ⟨hr1, hr2, hr3⟩ : σ.store.lbr body ≤ p + nf ∧ p + nf + (s.sb - (s.a + (mI + 1))) ≤ min s.sb (s.a + (p + nf)) ∧ s.c ≠ 0 :=
      ⟨Nat.le_of_not_lt fun g => hroom (.inl g), Nat.le_of_not_lt fun g => hroom (.inr (.inl g)), fun g => hroom (.inr (.inr g))⟩
    obtain ⟨hs, g1, g2, g3⟩ := rFire_run (m := mI + 1) (p := p) hM hnf hr3 hr1 hr2
    intro l s' σ' hr
    rw [g3] at hr
    cases hr
    have hsM : σ.store.lbr major < satLbr := by rw [h0]; decide
    have hgM : GdS 0 (Expr.mkAppN H fs) := ⟨bounded_iff.mpr (by rw [← (lbr_spec hwf hM).2 hsM, h0]; exact Nat.le_refl _), (noSat_iff hwf hM).mp hsM⟩
    have hlf : ((fs.drop (fs.length - nf)).reverse).length = nf := by rw [List.length_reverse, List.length_drop]; omega
    have hgf : ∀ X ∈ (fs.drop (fs.length - nf)).reverse, GdL w.d 0 X := fun X hX => by
      have hm := List.mem_of_mem_drop (List.mem_reverse.mp hX)
      have := (gdS_args hgM).2 X hm
      exact ⟨⟨this.1, hwf' X hm⟩, this.2⟩
    have hdec : ∀ k (hk : k < hs.length), hs[k] ≠ 0 ∧ hs[k] < 2 ^ 32 ∧ σ.store.decodeE hs[k] = ((fs.drop (fs.length - nf)).reverse)[k]? := fun k hk => by
      have e := g2 k hk
      have hlt : fs.length - 1 - k < fs.length := by omega
      rw [List.getElem?_eq_getElem hlt] at e
      obtain ⟨d1, d2⟩ := dec_bounds hwf e
      refine ⟨d1, d2, ?_⟩
      rw [e, List.getElem?_reverse (by rw [List.length_drop]; omega), List.getElem?_drop, List.length_drop,
        show fs.length - nf + (fs.length - (fs.length - nf) - 1 - k) = fs.length - 1 - k by omega, List.getElem?_eq_getElem hlt]
    have hzl : s.sb - (s.a + (mI + 1)) = zs.length := by omega
    have hfire := fire_slots hR.inst hR.ext h.lk.wf h.hA hpl hsb (by rw [g1, hlf]) hdec hgf (by rw [hlf]; omega) (b := min (s.sb - (p + nf)) s.a) (by rw [hlf])
    rw [hlf] at hfire
    rw [hzl]
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfire
    have k : Kp q.env w.d σ.store s.A s.sb (placeLo s.mode) σ.store (s.A.fired s.a s.sb (min (s.sb - (p + nf)) s.a) p (p + nf) zs.length hs) :=
      Kp.slots f3 f4 f5 (fun i hi hb => f6 i hi hb) _
    have hBs : σ.store.lbr body < satLbr := by unfold satLbr; unfold Area.nSlots at hsb; omega
    have hgB : GdL w.d ((fs.drop (fs.length - nf)).reverse ++ (ys.take p).reverse).length B := by
      refine ⟨⟨bounded_iff.mpr ?_, hwB⟩, (noSat_iff hwf hB).mp hBs⟩
      rw [← (lbr_spec hwf hB).2 hBs, List.length_append, hlf, List.length_reverse, List.length_take]
      omega
    have hup := h.hP.up (iota_up (c := cM s.mode) (zs := zs) h.hf hl hι)
    rw [List.reverse_append] at hup
    refine h.lk.next h.lk.kok (Store.Ext.refl _) f3 (by show min (s.sb - (p + nf)) s.a ≤ _; omega) (Nat.sub_le _ _)
      (slotOff_lt (by show min (s.sb - (p + nf)) s.a + (p + nf) ≤ _; omega)) ⟨_, ⟨B, ⟨B, _, zs⟩, hB, hBs, LvR.refl _, hgB, ?_, ?_, rfl⟩, ?_⟩ h.lk.core
    · show EnvR _ _ σ.store _ (min (s.sb - (p + nf)) s.a) (placeLo s.mode) _ _ _
      exact f2.monoHi (Nat.le_of_eq f5.symm)
    · show ArgsR _ _ σ.store _ (min (s.sb - (p + nf)) s.a) (placeLo s.mode) _ _ _ _
      exact f1.monoHi (Nat.le_of_eq f5.symm)
    · refine ((hup.keep k (Nat.le_refl _)).bound (b' := min (s.sb - (p + nf)) s.a) (by omega)).less ?_
      unfold MS.paid; dsimp only; omega

/-! ## The label -/

/-- **R7: a recursor.** -/
theorem recr_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .recr s σ) : Goes w q σ (rRecr w s) := by
  subst hqP; subst hqE
  have hR := relOK_link q.env w.d
  obtain ⟨⟨n, us, hv⟩, -, X, hH, hPr, hNat⟩ := h.at'
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  have hh : Lk w q .hand s σ := h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr⟩
  unfold rRecr
  refine Goes.run (view_run hv) ?_
  dsimp only
  refine Goes.run (linkC_at w.fe n σ) ?_
  cases hl : w.fe.base.findH σ.store n with
  | none => exact Goes.throw
  | some c =>
    obtain ⟨ci, hci, hf, hfv, hfP⟩ := link_rec hF h.kok hN hl
    have hd := rd_decCI hci
    cases c with
    | recInfo cv mI rP isK rules =>
      obtain ⟨CV, rs, hcv, hrs, rfl⟩ := hd
      have h0 : N ≠ natSuccName := by rintro rfl; obtain ⟨_, _, _, _, h⟩ := hF.natk.2.2 _ hfP; cases h
      have hlen := rd_mapM_length (rd_decCV hcv).2.1
      have hrec : RecAt w q σ s n us cv mI rP isK rules N US CV rs Xs :=
        ⟨hh, ht, hN, hUS, hf, hlen, hcv, hrs, hA, by rw [← hX]; exact hPr, by rw [← hX]; exact hNat N US ht h0⟩
      have hAl := hA.slots.1
      dsimp only
      unfold rRec
      refine Goes.run (lsLen_run hUS) (Goes.ite (fun hne => ?_) fun hne => Goes.ite (fun hsh => ?_) fun hsh => ?_)
      ·
        refine Goes.pure (hrec.stop (fun ys zs _ _ => ?_) h.e)
        exact iotaRec_none_levels hf (by rw [hlen]; exact hne) ys
      · refine Goes.pure (hrec.stop (fun ys zs hz hl' => ?_) h.e)
        have := congrArg List.length hz
        rw [List.length_append] at this
        omega
      · have hlv : US.length = cv.lps.length := Decidable.of_not_not hne
        obtain ⟨ys, M, zs, rfl, hyl⟩ : ∃ ys M zs, Xs = ys ++ [M] ++ zs ∧ ys.length = mI := by
          refine ⟨Xs.take mI, Xs[mI]'(by omega), Xs.drop (mI + 1), ?_, by rw [List.length_take]; omega⟩
          rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
        have hsM := hA.slots.2 mI (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hsM
        simp only [hyl, Nat.sub_self, List.getElem_cons_zero] at hsM
        have hgM := (hsM.good (gdInst_link w.d)).1
        refine Goes.bind (hF.force h.kok h.wf hsM) fun x σ₁ hk₁ hx₁ ⟨x1, _, _, k₁⟩ => ?_
        have h1 := hrec.keep hk₁ k₁
        refine Goes.bind (hF.iota hk₁ h1.hcv h1.hrs h1.hf h1.hc h1.hu hlv x1 hgM.scope) fun o σ₂ hk₂ hx₂ ho => ?_
        have h2 := h1.keep hk₂ (Kp.ofExt (b := 0) (bt := placeLo s.mode) k₁.wf hx₂)
        have hwy : ∀ y ∈ ys, y.WScoped w.d := fun y hy => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
          have := (hA.slots.2 k (by simp; omega)).good (gdInst_link w.d)
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk] at this
          exact this.1.scope
        have hyM : (ys ++ [M]).length = mI + 1 := by simp [hyl]
        cases o with
        | no =>
          refine Goes.pure (h2.stop (fun ys' zs' hz hl' => ?_) h.e)
          obtain ⟨rfl, -⟩ := List.append_inj hz (by omega)
          exact ho ys hyl hwy
        | ask => exact recOld_goes hF rfl rfl h2 hyM hlv
        | fire body major nf =>
          obtain ⟨B, H, fs, b1, b2, b3, b4, b5, b6⟩ := ho
          dsimp only
          refine Goes.run (lbrM_at major σ₂) (Goes.ite (fun _ => recOld_goes hF rfl rfl h2 hyM hlv) fun hm0 => ?_)
          exact fire_goes h2 hyM b1 b2 b3 b4 b5 (by simpa using hm0) (b6 ys hyl hwy)
    | _ => exact Goes.throw

end ConLecheX86.Link.Head
