module

public import ConLecheX86.F2.Models.Head.LinkClink
public import ConLecheX86.F2.Models.Head.HotLaw
public import ConLecheX86.F2.Models.Head.AskOut
public import ConLecheX86.F2.Models.LamWantedKept

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

variable {w : WmP} {q : LkP} {σ : RState}

/-! ## Built arguments -/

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
    (hcu : s.mode = 1 → s.u = 0 ∧ s.n = ownRounds) (hd : σ.store.decodeE s.t = some Y) (hws : Y.WScoped w.d)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN Y Xs))
    (hfs : Fst q σ.store s := by exact h.first (by first | rfl | assumption)) : Goes w q σ (rEnter s) := by
  unfold rEnter
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun h0 => Goes.pure ?_) fun _ => Goes.pure ?_)
  · have hg := gd0_of_lbr h.kok.wf hd hws h0
    exact h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, ⟨Y, [], Xs⟩, hd, (noSat_iff h.kok.wf hd).mpr hg.2, LvR.refl _, hg, .nil, hA,
      by simp only [TState.term, hg.closed]⟩, hP⟩ hcu fun _ => hfs
  · exact h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, Xs, hd, hws, ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, .inl hP⟩ hcu fun _ => hfs

/-- The same without a step left: handed over at once. -/
theorem handT_lk {l : Lab} {s₀ s : MS} {Y : Expr} {Xs : List Expr} (h : Lk w q l s₀ σ) (hw : s.A.Wf) (hsb : s.sb ≤ Area.nSlots) (he : Area.off s.e < 2 ^ 32)
    (hcu : s.mode = 1 → s.u = 0 ∧ s.n = ownRounds) (hd : σ.store.decodeE s.t = some Y) (hws : Y.WScoped w.d)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN Y Xs))
    (hfs : Fst q σ.store s := by exact h.first (by first | rfl | assumption)) : Lk w q .handT s σ :=
  h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨Y, Xs, hd, hws, ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, .inl hP⟩ hcu fun _ => hfs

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
  hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN (.const N US) Xs)
  hn : reduceNat (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) Xs) = .ok none

/-- No reduct: the recursor's application is the end. -/
theorem RecAt.stop {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal}
    {rs : List RecRule} {Xs : List Expr} (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs Xs)
    (hι : ∀ ys zs, ys ++ zs = Xs → ys.length = mI + 1 →
      iotaRec .verified (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) ys) = .ok none) {e : Nat} (he : Area.off e < 2 ^ 32) :
    Lk w q .stop { s with e := e } σ := by
  have hg : GdL w.d 0 (.const N US) := ⟨Good.const, trivial⟩
  refine h.lk.next h.lk.kok (Store.Ext.refl _) h.lk.wf h.lk.sb h.lk.a he ⟨_, ⟨_, ⟨.const N US, [], Xs⟩, h.ht, (noSat_iff h.lk.kok.wf h.ht).mpr trivial, LvR.refl _, hg, .nil,
    ArgsR.of_slots _ h.hA.slots.1 (fun k hk => (h.hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, ?_, ?_⟩ h.lk.core fun _ => h.lk.first rfl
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
  exact ⟨h.lk.next hk k.ext k.wf h.lk.sb h.lk.a h.lk.e ⟨X, hH.keep k (Nat.le_refl _) (Nat.zero_le _), hPr.keep k (Nat.zero_le _)⟩ h.lk.core fun _ => h.lk.first rfl, decodeE_ext k.ext h.ht,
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
    have hup : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store v.2 s.mode s.sb s.n s.paid (Expr.mkAppN V zs) := h2.hP.up (iota_up h.hf hl hι)
    have hP3 : Prog q.env w.eager w.d w.rank q.cc q.X0 σ₂.store v.2 s.mode s.sb s.n
        ({ s with A := v.2, t := r, e := s.a + (mI + 1), a := s.a + (mI + 1), c := s.c - 1 } : MS).paid (Expr.mkAppN V zs) :=
      hup.less (by unfold MS.paid; dsimp only; omega)
    dsimp only
    refine Goes.ite (fun _ => Goes.pure ?_) fun _ => ?_
    · exact handT_lk (Y := V) (Xs := zs) h2.lk k₁.wf hsb he h.lk.core hV hwV hA2 hP3 (h2.lk.first rfl)
    · exact enter_goes (Y := V) (Xs := zs) h2.lk k₁.wf hsb he h.lk.core hV hwV hA2 hP3 (h2.lk.first rfl)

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
      (slotOff_lt (by show min (s.sb - (p + nf)) s.a + (p + nf) ≤ _; omega)) ⟨_, ⟨B, ⟨B, _, zs⟩, hB, hBs, LvR.refl _, hgB, ?_, ?_, rfl⟩, ?_⟩ h.lk.core fun _ => h.lk.first rfl
    · show EnvR _ _ σ.store _ (min (s.sb - (p + nf)) s.a) (placeLo s.mode) _ _ _
      exact f2.monoHi (Nat.le_of_eq f5.symm)
    · show ArgsR _ _ σ.store _ (min (s.sb - (p + nf)) s.a) (placeLo s.mode) _ _ _ _
      exact f1.monoHi (Nat.le_of_eq f5.symm)
    · refine ((hup.keep k (Nat.le_refl _)).bound (b' := min (s.sb - (p + nf)) s.a) (by omega)).less ?_
      unfold MS.paid; dsimp only; omega

/-! ## A recursor's application that is met again -/

/-- The node whose spine is the head and the slots' nodes stands for the head on what the slots stand for. -/
theorem spineIs_dec {st : Store} {A : Area} {d lo bt hi c a : Nat} {env : Env} {C : Expr} (hwf : st.WF) (hc : st.decodeE c = some C) : ∀ (n : Nat) {p : Handle} {Xs : List Expr},
    Xs.length = n → (∀ k (hk : k < Xs.length), SlotR (GdL d) (LvE env) st A lo bt hi (a + k) Xs[k]) → spineIs st A c a n p = true →
    st.decodeE p = some (Expr.mkAppN C Xs)
  | 0, p, Xs, hl, _, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    obtain rfl : p = c := of_decide_eq_true h
    exact hc
  | n + 1, p, Xs, hl, hs, h => by
    obtain ⟨Ys, Y, rfl⟩ : ∃ Ys Y, Xs = Ys ++ [Y] := ⟨Xs.take n, Xs[n]'(by omega), by rw [← List.take_succ_eq_append_getElem, List.take_of_length_le (by omega)]⟩
    have hl' : Ys.length = n := by simpa using hl
    rw [spineIs] at h
    split at h
    · rename_i f x hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := spineIs_dec hwf hc n hl' (fun k hk => by
        have := hs k (by simp; omega)
        rwa [List.getElem_append_left hk] at this) h.2
      have h2 := hs n (by simp; omega)
      rw [List.getElem_append_right (by omega)] at h2
      simp only [hl', Nat.sub_self, List.getElem_cons_zero] at h2
      have hd := decodeE_of_view hwf hv
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (hwf.decodes_node (node?_of_viewE hv))
      simp only at hd
      rw [hE] at hd
      obtain ⟨F', X', e1, e2, e3⟩ := opt2_eq_some.mp hd.symm
      rw [h1] at e1
      obtain rfl := Option.some.inj e1
      cases h2 with
      | node _ g1 g2 _ =>
        rw [h.1, e2] at g2
        obtain rfl := Option.some.inj g2
        rw [hE, mkAppN_append, ← e3]; rfl
      | rcd _ g1 _ _ _ => exact absurd (h.1.symm.trans g1) (dec_bounds hwf e2).1
    · exact nomatch h

/-- The lambdas in front of a node, no more than `n`. -/
theorem lamsLe_dec {st : Store} (hwf : st.WF) : ∀ (n : Nat) {q : Handle} {Q : Expr}, st.decodeE q = some Q → lamsLe st n q = true →
    ∃ ts b, Q = lamsOf ts b ∧ ts.length ≤ n ∧ ∀ t b', b ≠ .lam t b' := by
  intro n
  induction n with
  | zero =>
    intro q Q hd h
    rw [lamsLe] at h
    split at h
    · exact nomatch h
    · rename_i hv
      refine ⟨[], Q, rfl, Nat.le_refl _, fun t b' e => ?_⟩
      subst e
      obtain ⟨ty, b, hv', -⟩ := decodeE_lam_inv hd
      exact hv _ _ hv'
  | succ n ih =>
    intro q Q hd h
    rw [lamsLe] at h
    split at h
    · rename_i ty b hv
      have hd' := decodeE_of_view hwf hv
      simp only at hd'
      rw [hd] at hd'
      obtain ⟨T, B, -, e2, e3⟩ := opt2_eq_some.mp hd'.symm
      obtain ⟨ts, b', g1, g2, g3⟩ := ih e2 h
      exact ⟨T :: ts, b', by rw [← e3, g1]; rfl, Nat.succ_le_succ g2, g3⟩
    · rename_i hv
      refine ⟨[], Q, rfl, Nat.zero_le _, fun t b' e => ?_⟩
      subst e
      obtain ⟨ty, b, hv', -⟩ := decodeE_lam_inv hd
      exact hv _ _ hv'

/-- **The next link**: the form `fun a => H x` on one argument is what the form of `H` is on `x` with that argument put in, within the rounds that a kept form stands for. -/
theorem chainNext_dec {P env : Env} (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) {Q g x : Handle} {QE : Expr} (hQ : σ.store.decodeE Q = some QE)
    (hb : QE.looseBVarsBounded 0 = true) {σ' : RState} (hr : chainNext w Q σ = .ok (some (g, x), σ')) :
    ∃ T HE TE GE, QE = .lam T (.app HE TE) ∧ σ.store.decodeE x = some TE ∧ σ.store.decodeE g = some GE ∧ GE.hasFvar = false ∧ σ.store.lbr g = 0 ∧
      ∀ (d : Nat) (y : Expr), (TE.instantiateList [y]).looseBVarsBounded 0 = true →
        ∃ j, j ≤ hotRounds ∧ LUp .verified w.eager env d j (.app GE (TE.instantiateList [y])) (.app QE y) := by
  have hwf := hk.wf
  obtain ⟨-, hh⟩ := chainNext_read hr
  obtain ⟨ty, b, H, f, y, ty', b', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hh g x rfl
  obtain ⟨T, B, -, hB, rfl⟩ := rd_shape g1 hQ
  obtain ⟨HE, TE, hH, hx, rfl⟩ := rd_shape g2 hB
  obtain ⟨F, Y, -, -, rfl⟩ := rd_shape g4 hH
  obtain ⟨he, hgw⟩ := (ConLecheX86.Link.wantGetH_ok g5).2 g rfl
  obtain ⟨f', x', GE, k1, k2, k3, -, ⟨k6, k7⟩, k8⟩ := hk.toKOK.headAt hgw hH
  rw [hH] at k1
  cases k1
  obtain ⟨T', B', -, hB', rfl⟩ := rd_shape g6 k2
  have hHb := ConLecheX86.Link.bounded_of_lbr hwf hH g3
  refine ⟨T, _, TE, _, rfl, hx, k2, k6, g8, fun d y hy => ?_⟩
  rw [he]
  refine (k8 env hF.envwf hk.ext).next hHb (ts := [T']) (b := B') rfl (fun t b'' e => ?_) (Nat.le_refl _) d hy
  subst e
  obtain ⟨t', b₂, hv, -⟩ := decodeE_lam_inv hB'
  exact g7 _ _ hv

/-- **The next argument** stands in the slot in front of the one that waits. -/
theorem chainPush_dec {env : Env} {d : Nat} {s s' : MS} {g x : Handle} {TE Y : Expr} {σ' : RState} (hwf : σ.store.WF) (hw : s.A.Wf) (hsb : s.sb ≤ Area.nSlots) (ha : 1 < s.a)
    (hlt : s.a < s.sb) (hroom : s.A.room = true) (hbt : placeLo s.mode ≤ s.A.nx) (hx : σ.store.decodeE x = some TE) (hT : GdL d 1 TE)
    (hY : SlotR (GdL d) (LvE env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.a Y) (hr : chainPush s g x σ = .ok (s', σ')) :
    ∃ A', s' = { s with t := g, e := s.a + 1, sb := s.a, a := s.a - 1, A := A' } ∧ Kp env d σ.store s.A s.a (placeLo s.mode) σ.store A' ∧
      SlotR (GdL d) (LvE env) σ.store A' s.a (placeLo s.mode) A'.nx (s.a - 1) (TE.instantiateList [Y]) := by
  have ha0 : s.a ≠ 0 := by omega
  have hin : s.a - 1 < Area.nSlots := by omega
  have hY' := hY.mono (lo' := s.a) (by omega)
  have hE : EnvR (GdL d) (LvE env) σ.store s.A s.a (placeLo s.mode) s.A.nx (s.a + 1) [Y] := .cons rfl (Nat.le_refl _) hY' .nil
  unfold chainPush at hr
  dsimp only at hr
  rw [runBind (show lbrM x σ = .ok (σ.store.lbr x, σ) from rfl)] at hr
  split at hr
  · rename_i h0
    cases hr
    have hg0 := gd0_of_lbr (d := d) hwf hx hT.1.scope h0
    obtain ⟨p1, p2⟩ := pushNode (env := env) (d := d) (lo := s.a) (bt := placeLo s.mode) (hi := s.A.nx) hwf hw hin hx hg0 (placeLo s.mode)
    exact ⟨_, rfl, Kp.pred ha0 p2, by rw [hg0.closed]; exact p1⟩
  · obtain ⟨v, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
    obtain ⟨hv, rfl⟩ := Red.readS_ok.mp h1
    split at h2
    · rename_i j
      cases h2
      obtain rfl : TE = .bvar j := rd_shape hv hx
      obtain rfl : j = 0 := by have := hT.1.bound; simpa [Expr.looseBVarsBounded] using this
      obtain ⟨p1, p2⟩ := pushVar (lo := s.a) hw (i := s.a - 1) hin hY' (by omega) (placeLo s.mode)
      refine ⟨_, rfl, Kp.pred ha0 p2, ?_⟩
      rw [inst_bvar (V := [Y]) (j := 0) (X := Y) rfl (hY.good (gdInst_link d)).1.bound]
      exact p1
    · cases h2
      obtain ⟨p1, p2⟩ := pushRec (lo := s.a) (bt := placeLo s.mode) (V := [Y]) hwf hw hroom hin (by omega) hx ((noSat_iff hwf hx).mpr hT.2) (LvR.refl TE) hT hE
        (slotOff_lt (by omega)) hbt (placeLo s.mode)
      exact ⟨_, rfl, Kp.pred ha0 p2, p1⟩

/-- **THE CHAIN**: `s.t` is a kept form; the rounds that it stands for are paid by a step, or stand open where none is left; the next link is again one. -/
theorem chain_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {l₀ : Lab} {s₀ : MS} (h : Lk w q l₀ s₀ σ) :
    ∀ (c : Nat) {s : MS} {QE X' : Expr} {Zs : List Expr} {j : Nat}, s.A.Wf → s.sb ≤ Area.nSlots → Area.off s.e < 2 ^ 32 → (s.mode = 1 → s.u = 0 ∧ s.n = ownRounds) →
      s.mode ≠ 1 → σ.store.decodeE s.t = some QE → QE.hasFvar = false → σ.store.lbr s.t = 0 →
      ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Zs → j ≤ hotRounds →
      LUp .verified w.eager q.env w.d j (Expr.mkAppN QE Zs) X' →
      Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n ({ s with c := c } : MS).paid X' → Fst q σ.store s → Goes w q σ (rChain w c s) := by
  subst hqP; subst hqE
  have hwf := h.kok.wf
  intro c
  induction c with
  | zero =>
    intro s QE X' Zs j hw hsb he hcu hm hd hQf hl0 hA hj hup hP hfs
    have hQw : QE.WScoped w.d := Expr.WScoped.of_not_hasFvar hQf
    rw [rChain]
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨_, ⟨QE, Zs, hd, hQw,
      ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, .inr ⟨hm, X', j, hj, hup, hP⟩⟩ hcu fun _ => hfs)
  | succ c ih =>
    intro s QE X' Zs j hw hsb he hcu hm hd hQf hl0 hA hj hup hP hfs
    have hQw : QE.WScoped w.d := Expr.WScoped.of_not_hasFvar hQf
    have hQg := gd0_of_lbr hwf hd hQw hl0
    have hP₁ : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n ({ s with c := c } : MS).paid (Expr.mkAppN QE Zs) := by
      refine Prog.rounds (j := j) (hP.less ?_) hm hup
      have e : ({ s with c := c + 1 } : MS).paid = ({ s with c := c } : MS).paid + 8 := by unfold MS.paid; dsimp only; omega
      rw [e]
      exact Nat.add_le_add_left hj _
    have stay : Goes w q σ (pure (.disp, { s with c := c })) :=
      Goes.pure (h.next h.kok (Store.Ext.refl _) hw hsb hA.le he ⟨Expr.mkAppN QE Zs, ⟨QE, ⟨QE, [], Zs⟩, hd, (noSat_iff hwf hd).mpr hQg.2, LvR.refl _, hQg, .nil, hA,
        by simp only [TState.term, hQg.closed]⟩, hP₁⟩ hcu fun _ => hfs)
    rw [rChain]
    refine Goes.ite (fun _ => stay) fun hc => ?_
    simp only [not_or, Decidable.not_not, Nat.not_le, Bool.not_eq_false] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    obtain ⟨Y, rfl⟩ : ∃ Y, Zs = [Y] := List.length_eq_one_iff.mp (by have := hA.slots.1; omega)
    intro l' s' σ' hr
    obtain ⟨o, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
    obtain ⟨rfl, -⟩ := chainNext_read h1
    cases o with
    | none => exact stay _ _ _ h2
    | some gx =>
      obtain ⟨g, x⟩ := gx
      obtain ⟨T, HE, TE, GE, rfl, hx, hg, hGf, hg0, hn⟩ := chainNext_dec hF h.kok hd (ConLecheX86.Link.bounded_of_lbr hwf hd hl0) h1
      obtain ⟨s₁, σ₂, h3, h4⟩ := RM.bind_ok.mp h2
      have hsl := hA.slots.2 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hsl
      have hT : GdL w.d 1 TE := by
        obtain ⟨⟨b1, b2⟩, b3⟩ := hQg
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at b1
        simp only [Expr.WScoped] at b2
        exact ⟨⟨b1.2.2, b2.2.2⟩, b3.2.2⟩
      obtain ⟨A', rfl, k, hs⟩ := chainPush_dec (env := q.env) (d := w.d) hwf hw hsb c2 (by omega) c3 (placeLo_nx hP₁) hx hT hsl h3
      obtain ⟨rfl, -⟩ := chainPush_read h3
      obtain ⟨j', hj', hup'⟩ := hn w.d Y (hs.good (gdInst_link w.d)).1.bound
      refine ih (s := { s with t := g, e := s.a + 1, sb := s.a, a := s.a - 1, A := A' }) (QE := GE) (X' := .app (.lam T (.app HE TE)) Y) (Zs := [TE.instantiateList [Y]]) (j := j')
        k.wf (by dsimp only; omega) (slotOff_lt (show s.a + 1 ≤ Area.nSlots by omega)) hcu hm hg hGf hg0 (ArgsR.of_slots _ (by show s.a - 1 + 1 = s.a; omega) fun k hk => ?_) hj' hup'
        ((hP₁.keep k (by omega)).bound (b' := s.a) (by omega)) (hfs.of_eq rfl rfl) _ _ _ h4
      obtain rfl : k = 0 := by simpa using hk
      exact hs

/-- **THE HIT**: the kept head form takes the place of the recursor's application; the rounds that it stands for are paid by a step, or stand open where none is left. -/
theorem hotHit_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr} {M : Expr}
    (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs (ys ++ [M] ++ zs)) (hyl : ys.length = mI) {p : Handle} {r : Next} {σ' : RState}
    (hr : rHotHit w s (mI + 1) p σ = .ok (some r, σ')) : σ' = σ ∧ Lk w q r.1 r.2 σ := by
  subst hqP; subst hqE
  obtain ⟨rfl, hr⟩ := rHotHit_ok hr
  refine ⟨rfl, ?_⟩
  obtain ⟨Q, hg, hsp, hm1, hl0, hle, hch⟩ := hr r rfl
  have hwf := h.lk.kok.wf
  have hyM : (ys ++ [M]).length = mI + 1 := by simp [hyl]
  have hAl := h.hA.slots.1
  rw [List.length_append, hyM] at hAl
  have hpd : σ'.store.decodeE p = some (Expr.mkAppN (.const N US) (ys ++ [M])) :=
    spineIs_dec (d := w.d) (env := q.env) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) hwf h.ht (mI + 1) hyM (fun k hk => by
      have := h.hA.slots.2 k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk] at this) hsp
  have eapp : Expr.mkAppN (.const N US) (ys ++ [M]) = .app (Expr.mkAppN (.const N US) ys) M := by rw [mkAppN_append]; rfl
  obtain ⟨he, hgw⟩ := (ConLecheX86.Link.wantGetH_ok hg).2 Q rfl
  obtain ⟨f, x, QE, k1, k2, k3, -, ⟨k6, k7⟩, k8⟩ := h.lk.kok.toKOK.headAt hgw (hpd.trans (congrArg some eapp))
  have eP : Expr.mkAppN (.const N US) (ys ++ [M]) = .app f x := Option.some.inj (hpd.symm.trans k1)
  rw [← eP] at k8
  obtain ⟨ts, b, e1, e2, e3⟩ := lamsLe_dec hwf _ k2 hle
  have hzs := args_split (ys := ys ++ [M]) (zs := zs) h.hA
  rw [hyM] at hzs
  have hform := k8 q.env hF.envwf h.lk.kok.ext
  obtain ⟨j, hj, hup⟩ := hform.lup e1 e3 w.d zs (by omega) (fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact ((hzs.slots.2 k hk).good (gdInst_link w.d)).1.bound)
  rw [← he, ← mkAppN_append] at hup
  exact chain_goes hF rfl rfl h.lk s.c (s := { s with t := Q, a := s.a + (mI + 1) }) h.lk.wf h.lk.sb h.lk.e h.lk.core hm1 k2 k6 hl0 hzs hj hup h.hP (h.lk.first rfl) _ _ _ hch

/-- The table's words are none of what the invariant reads. -/
theorem putHot_ok {P env : Env} {fe : EnvV} {σ : RState} (hk : KOKL P env fe σ) (l : List (BitVec 64)) :
    KOKL P env fe { σ with hm := { σ.hm with hot := l } } := hk.hm _ rfl rfl

theorem putHotV_runs {P env : Env} {fe : EnvV} {σ : RState} (hk : KOKL P env fe σ) (i v : Nat) : Runs P env fe σ (putHotV i v) (fun _ _ => True) := by
  intro r σ' hr
  cases hr
  exact ⟨putHot_ok hk _, Store.Ext.refl _, trivial⟩

theorem putHot_runs {P env : Env} {fe : EnvV} {σ : RState} (hk : KOKL P env fe σ) (i : Nat) (v : BitVec 64) : Runs P env fe σ (putHot i v) (fun _ _ => True) := by
  intro r σ' hr
  cases hr
  exact ⟨putHot_ok hk _, Store.Ext.refl _, trivial⟩

/-- **The sixteenth meeting** leaves the invariant. -/
theorem hotMake_runs {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr} {M : Expr}
    (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs (ys ++ [M] ++ zs)) (hyl : ys.length = mI) (hz : mI + 1 < s.sb - s.a) (i : Nat) :
    Runs P env w.fe σ (rHotMake w s (mI + 1) i) (fun _ _ => True) := by
  subst hqP; subst hqE
  have hk := h.lk.kok
  have hyM : (ys ++ [M]).length = mI + 1 := by simp [hyl]
  unfold rHotMake
  refine Runs.ite (fun _ => Runs.pure' hk trivial) fun _ => ?_
  refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
  obtain rfl : σ = s₁ := by cases hs₁; rfl
  refine Runs.ite (fun _ => Runs.pure' hk trivial) fun _ => Runs.ite (fun _ => Runs.pure' hk trivial) fun _ => Runs.ite (fun _ => putHotV_runs hk _ _) fun h0 => ?_
  have hsl : ∀ k (hk : k < (ys ++ [M]).length), SlotR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx (s.a + k) (ys ++ [M])[k] := fun k hk => by
    have := h.hA.slots.2 k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at this
  have hne : ∀ k, k < mI + 1 → s.A.h (s.a + k) ≠ 0 := fun k hk e => h0 (by
    rw [List.contains_iff_mem]
    unfold Area.nodesUp
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, e⟩)
  have hdl := decode_nodesUp (st := σ.store) (A := s.A) (Xs := ys ++ [M]) (a := s.a) fun k hk => by
    cases hsl k hk with
    | node _ _ g _ => exact g
    | rcd _ g _ _ _ => exact absurd g (hne k (hyM ▸ hk))
  rw [hyM] at hdl
  refine Runs.bind (hF.apps hk h.ht hdl) fun p σ₁ _ hk₁ hx₁ hp => ?_
  refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
  obtain rfl : σ₁ = s₁ := by cases hs₁; rfl
  refine Runs.ite (fun _ => putHotV_runs hk₁ _ _) fun hv => ?_
  have hPf : (Expr.mkAppN (.const N US) (ys ++ [M])).hasFvar = false := by rw [← hasFV_spec hk₁.wf hp]; exact Bool.eq_false_iff.mpr fun h => hv (.inr h)
  have eapp : Expr.mkAppN (.const N US) (ys ++ [M]) = .app (Expr.mkAppN (.const N US) ys) M := by rw [mkAppN_append]; rfl
  refine Runs.bind (hF.head hk₁ hp hPf (by omega)) fun o σ₂ _ hk₂ hx₂ ho => ?_
  cases o with
  | none => exact putHotV_runs hk₂ _ _
  | some Q =>
    refine Runs.bind (putHotV_runs hk₂ _ _) ?_
    intro u σ₃ hu hk₃ hx₃ _
    cases hu
    have hb : (Expr.mkAppN (.const N US) (ys ++ [M])).looseBVarsBounded 0 = true := bounded_args _ _ rfl fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      exact ((hsl k hk).good (gdInst_link w.d)).1.bound
    have hg := ho Q rfl
    have hp2 := decodeE_ext hx₂ hp
    rw [eapp] at hPf hb hg hp2
    exact hF.keepHead hk₃ hp2 hPf hb hg
where
  bounded_args : ∀ (as : List Expr) (f : Expr), f.looseBVarsBounded 0 = true → (∀ a ∈ as, a.looseBVarsBounded 0 = true) → (Expr.mkAppN f as).looseBVarsBounded 0 = true
    | [], _, h, _ => h
    | a :: as, f, h, h' => bounded_args as (.app f a) (by simp only [Expr.looseBVarsBounded, h, h' a List.mem_cons_self, Bool.and_self]) fun x hx => h' x (List.mem_cons_of_mem _ hx)

/-- **Has it been met before?** A hit goes on; every other answer leaves the invariant. -/
theorem hot_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr} {M : Expr}
    (h : RecAt w q σ s c us cv mI rP isK rules N US CV rs (ys ++ [M] ++ zs)) (hyl : ys.length = mI) :
    Runs P env w.fe σ (rHot w s mI) (fun _ o => ∀ r, o = some r → ∀ σ', rHot w s mI σ = .ok (o, σ') → σ' = σ ∧ Lk w q r.1 r.2 σ) := by
  have hk := by have := h.lk.kok; rw [hqP, hqE] at this; exact this
  have key : Runs P env w.fe σ (rHot w s mI) (fun _ _ => True) := by
    have no : ∀ {σ₁ : RState}, KOKL P env w.fe σ₁ → Runs P env w.fe σ₁ (pure none : RM (Option Next)) (fun _ _ => True) := fun h => Runs.pure' h trivial
    unfold rHot
    refine Runs.ite (fun _ => no hk) fun hz => ?_
    dsimp only
    refine Runs.ite (fun _ => no hk) fun _ => Runs.bind_read (fun a s' h => (Red.readS_ok.mp h).2) fun v _ => ?_
    split
    · refine Runs.ite (fun _ => no hk) fun _ => ?_
      refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
      obtain rfl : σ = s₁ := by cases hs₁; rfl
      refine Runs.ite (fun _ => Runs.bind (putHot_runs hk _ _) fun _ _ _ hk₁ _ _ => no hk₁) fun _ => ?_
      refine Runs.ite (fun _ => Runs.bind (putHotV_runs hk _ _) fun _ _ _ hk₁ _ _ => no hk₁) fun _ => ?_
      refine Runs.ite (fun _ => Runs.bind (hotMake_runs hF hqP hqE h hyl (by omega) _) fun _ _ _ hk₁ _ _ => no hk₁) fun _ => ?_
      intro o σ' hr
      obtain ⟨rfl, -⟩ := rHotHit_ok hr
      exact ⟨hk, Store.Ext.refl _, trivial⟩
    · exact no hk
  intro o σ' hr
  obtain ⟨g1, g2, -⟩ := key o σ' hr
  refine ⟨g1, g2, fun r hr' σ'' h'' => ?_⟩
  subst hr'
  obtain ⟨-, p, hp⟩ := rHot_some h''
  exact hotHit_goes hF hqP hqE h hyl hp

/-! ## The label -/

/-- **The recursor's own way.** -/
theorem recY_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {n us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {N : Name} {US : List Level} {CV : ConstantVal} {rs : List RecRule} {ys zs : List Expr} {M : Expr}
    (hrec : RecAt w q σ s n us cv mI rP isK rules N US CV rs (ys ++ [M] ++ zs)) (hfP : q.P.find? N = some (.recInfo CV mI rP isK rs)) (hyl : ys.length = mI)
    (hlv : US.length = cv.lps.length) : Goes w q σ (rRecY w s n us cv mI rP isK rules) := by
  subst hqP; subst hqE
  have hA := hrec.hA
  have h := hrec.lk
  unfold rRecY
  dsimp only
  have hsM := hA.slots.2 mI (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hsM
  simp only [hyl, Nat.sub_self, List.getElem_cons_zero] at hsM
  have hgM := (hsM.good (gdInst_link w.d)).1
  refine Goes.bind (hF.force h.kok h.wf hsM) fun x σ₁ hk₁ hx₁ ⟨x1, _, _, k₁⟩ => ?_
  have h1 := hrec.keep hk₁ k₁
  refine Goes.bind (hF.iota hk₁ h1.hcv h1.hrs h1.hf hfP h1.hc h1.ht hlv x1 hgM.scope) fun o σ₂ hk₂ hx₂ ho => ?_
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
        intro l₁ s₁ σ₁ hr
        obtain ⟨o, σ₀, h1, h2⟩ := RM.bind_ok.mp hr
        obtain ⟨hk₀, hx₀, hh₀⟩ := hot_goes hF rfl rfl hrec hyl o σ₀ h1
        cases o with
        | some r =>
          cases h2
          obtain ⟨rfl, hh₁⟩ := hh₀ _ rfl _ h1
          exact hh₁
        | none =>
          have h3 := hrec.keep hk₀ (Kp.ofExt (b := 0) (bt := placeLo s.mode) h.wf hx₀)
          exact recY_goes hF rfl rfl h3 hfP hyl hlv _ _ _ h2
    | _ => exact Goes.throw

end ConLecheX86.Link.Head
