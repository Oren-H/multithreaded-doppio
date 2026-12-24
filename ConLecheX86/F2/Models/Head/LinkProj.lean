module

public import ConLecheX86.F2.Models.Head.LinkRec
public import ConLecheX86.M3b.ProjLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL
open ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Model.WhnfCoreH

variable {w : WmP} {q : LkP} {σ : RState}

/-! ## The field of a constructor's application -/

/-- **What `ctorField` answers**: the place of the field that con-leche's rule gives. -/
structure FieldAt (env : Env) (SN : Name) (i : Nat) (N : Name) (US : List Level) (n j : Nat) (E : ProjEntry) : Prop where
  entry : env.findProj? SN i = some E
  ctor : N = E.ctor
  lt : i < E.numFields
  len : n = E.numParams + E.numFields
  lv : US.length = E.levelParams.length
  find : ∃ cv nP nF T, env.find? N = some (.ctorInfo cv nP nF T)
  /-- a constructor of the table has no operation's name -/
  noOp : ¬ (N ∈ natBinNames ∨ N = byteArraySizeName)
  noSucc : N ≠ natSuccName
  cert : ∀ As : List Expr, As.length = n → projCertAt env true N As = true
  at' : j = E.numParams + i

theorem ctorField_run {P env : Env} (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) {S c us : Handle} {i n : Nat} {SN N : Name} {US : List Level}
    (hS : σ.store.decodeN S = some SN) (hc : σ.store.decodeN c = some N) (hu : σ.store.decodeLs us = some US) :
    ∃ o, ctorField w.fe S i c us n σ = .ok (o, σ) ∧ ∀ j, o = some j → ∃ E, FieldAt env SN i N US n j E := by
  unfold ctorField
  rw [runBind (linkC_at w.fe c σ), runBind (linkC_at w.fe S σ), runBind (linkT_run w.fe S σ)]
  have none' : ∃ o, (pure none : RM (Option Nat)) σ = .ok (o, σ) ∧ ∀ j, o = some j → ∃ E, FieldAt env SN i N US n j E := ⟨none, rfl, fun _ h => nomatch h⟩
  cases h1 : w.fe.base.findH σ.store c with
  | none => exact none'
  | some cc =>
    cases cc
    case ctorInfo cvC nP nF T0 =>
      cases h2 : w.fe.base.findH σ.store S with
      | none => exact none'
      | some cs =>
        cases cs
        case indInfo cvS caps =>
          cases h3 : w.fe.base.findTableH σ.store S with
          | none => exact none'
          | some T =>
            dsimp only
            rw [runBind (lsLen_run hu), runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
            by_cases hh : US.length = cvS.lps.length ∧ T.ctor = c ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧
                (Red.peelPisS σ.store n cvC.type).isSome
            · rw [ite_eq_left hh]
              refine ⟨_, rfl, fun j hj => ?_⟩
              cases hj
              obtain ⟨g1, g2, g3, g4, g5⟩ := hh
              have hv := hF.link hk h2
              have hT : w.fe.findTableV σ.store S = some T := by
                unfold EnvT.findTableH at h3
                unfold EnvV.findTableV
                rw [h2] at h3; rw [hv]; exact h3
              have hp : w.fe.findProjV σ.store S i = some (T.entryH i) := by unfold EnvV.findProjV; rw [hT]; simp only [g4, ↓reduceIte]
              obtain ⟨E, e1, e2⟩ := ProjH.findProjV_spec hk.wf hk.view hF.envwf hS hp
              obtain ⟨ci, r1, r2, -, rP⟩ := link_rec hF hk hc h1
              obtain ⟨CV, TN, r3, -, rfl⟩ := rd_decCI r1
              have hty := (rd_decCV r3).2.2
              have hlp : T.levelParams.length = E.levelParams.length := by have := rd_mapM_length e2.levelParams; exact this.symm
              have hct : N = E.ctor := by
                have := e2.ctor
                rw [show (T.entryH i).ctor = c from g2, hc] at this
                exact Option.some.inj this
              refine ⟨E, e1, hct, by rw [← e2.numFields]; exact g4, by rw [← e2.numParams, ← e2.numFields]; exact g3, ?_, ⟨_, _, _, _, r2⟩,
                fun hh => (by obtain ⟨_, _, _, e⟩ := hF.opKind hh rP; cases e), (by rw [hct]; exact hF.tabSucc hk e1), fun As hAs => ?_,
                by rw [← e2.numParams]; rfl⟩
              · rw [g1, hF.tabLv hk h3 h2, hlp]
              · show projCertAt env true N As = true
                simp only [projCertAt, ↓reduceIte, projCert, r2, teleArityOk, hAs]
                rw [← peelPisS_isSome hk.wf n hty]; exact g5
            · rw [ite_eq_right hh]; exact none'
        all_goals exact none'
    all_goals exact none'

/-- The rule on the constructor's application. -/
theorem FieldAt.reduce {env : Env} {SN : Name} {i : Nat} {N : Name} {US : List Level} {n j : Nat} {E : ProjEntry} (h : FieldAt env SN i N US n j E)
    {As : List Expr} (hA : As.length = n) (hj : j < As.length) :
    reduceProjCore .verified env SN i (Expr.mkAppN (.const N US) As) = some As[j] := by
  have := reduceProjCore_ctor (mode := .verified) (A := As) h.entry h.ctor h.lt (hA.trans h.len) h.lv (h.cert As hA)
  rw [this, ← h.at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem FieldAt.lt' {env : Env} {SN : Name} {i : Nat} {N : Name} {US : List Level} {n j : Nat} {E : ProjEntry} (h : FieldAt env SN i N US n j E) : j < n := by
  rw [h.at', h.len]; have := h.lt; omega

/-- **The constructor's application is the end of the loop.** -/
theorem FieldAt.ends {P env : Env} (hF : FnsLink P env w) {SN : Name} {i : Nat} {N : Name} {US : List Level} {n j : Nat} {E : ProjEntry}
    (h : FieldAt env SN i N US n j E) (As : List Expr) : Ends .verified w.eager env w.d (Expr.mkAppN (.const N US) As) (Expr.mkAppN (.const N US) As) := by
  obtain ⟨cv, nP, nF, T, hf⟩ := h.find
  have hop := h.noOp
  have hs := h.noSucc
  exact Ends.const (not_rec hf (by intros; intro h; cases h)) (fun _ _ _ h' => by rw [hf] at h'; cases h') (fun _ => ⟨hs, fun e => hop (.inr e)⟩)
    (fun _ e => hop (.inl e))

/-! ## The memo -/

/-- **A kept answer is con-leche's.** -/
theorem probe_sim {P env : Env} {fe : EnvV} {s : RState} (henv : EnvWF env) (hs : KOKL P env fe s) {eager : Bool} {sl : ConLecheX86.Model.Slot} (hk : sl.kept eager = true)
    {i r : Handle} {d : Nat} {e : Expr} (hp : probeVal fe eager sl i s = some r) (hi : s.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    SimE (sl.op eager env) d e s.store r := by
  unfold probeVal at hp
  split at hp
  · rename_i r₁ hl
    cases hp
    obtain ⟨a, b, ha, hb, -, hop⟩ := (hs.memos eager).slotAt sl i _ hl
    rw [hi] at ha; cases ha
    have hrun := hop d hw.to_wscopedB
    exact ⟨b, hb, ConLecheX86.Link.Slot.ws henv sl hrun hw, hrun⟩
  · split at hp
    · obtain ⟨a, b, ha, hb, hop⟩ := hs.lok.getL hk hp
      rw [hi] at ha; cases ha
      have hrun := hop d hw.to_wscopedB
      exact ⟨b, hb, ConLecheX86.Link.Slot.ws henv sl hrun hw, hrun⟩
    · cases hp

theorem kept_core (eager : Bool) : ConLecheX86.Model.Slot.kept eager .whnfCore = true := by cases eager <;> rfl
theorem kept_whnf (eager : Bool) : ConLecheX86.Model.Slot.kept eager .whnf = true := by cases eager <;> rfl

/-! ## A closed projection -/

/-- **A projection that `whnfCore` leaves as it is stands with its arguments.** -/
theorem fin_proj {env : Env} {eager : Bool} {d mode : Nat} (hm : mode ≠ 1) {SN : Name} {i : Nat} {Sx : Expr}
    (hK : whnfCore .verified eager env d (.proj SN i Sx) false = .ok (.proj SN i Sx)) (Xs : List Expr) :
    Fin env eager d mode (Expr.mkAppN (.proj SN i Sx) Xs) := by
  unfold Fin
  rw [ite_eq_right hm]
  exact Ends.head hK (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) Xs

/-- The parts of a state whose head is a closed projection. -/
theorem HeadAt.proj {env : Env} {d : Nat} {st : Store} {lo : Nat} {s : MS} {X : Expr} {S x : Handle} {i : Nat} (hwf : st.WF) (h : HeadAt env d st lo 0 s X)
    (h0 : st.lbr s.t = 0) (hv : st.viewE? s.t = some (.proj S i x)) : ∃ SN Sx Xs, st.decodeE s.t = some (.proj SN i Sx) ∧ st.decodeN S = some SN ∧
      st.decodeE x = some Sx ∧ GdL d 0 (.proj SN i Sx) ∧ ArgsR (GdL d) (LvE env) st s.A lo (placeLo s.mode) s.A.nx s.sb s.a Xs ∧
      X = Expr.mkAppN (.proj SN i Sx) Xs := by
  obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨SN, Sx, g1, g2, rfl⟩ := rd_shape hv h1
  obtain rfl := h3.zero
  have hg := gd0_of_lbr hwf h1 h4.1.scope h0
  exact ⟨SN, Sx, As, h1, g1, g2, hg, h6, by rw [h7]; simp only [TState.term, hg.closed]⟩

/-- `whnfCore`'s answer for the projection at the head. -/
theorem pkAns_goes {s : MS} {l : Lab} {v S x : Handle} {i : Nat} {SN : Name} {Sx V : Expr} {Xs : List Expr} (h : Lk w q l s σ) (hm : s.mode ≠ 1)
    (hd : σ.store.decodeE s.t = some (.proj SN i Sx)) (hg : GdL w.d 0 (.proj SN i Sx)) (_ : σ.store.viewE? s.t = some (.proj S i x))
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a Xs)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN (.proj SN i Sx) Xs))
    (hv : σ.store.decodeE v = some V) (hwV : V.WScoped w.d) (hW : whnfCore .verified w.eager q.env w.d (.proj SN i Sx) false = .ok V)
    (hlf : l.fresh = true := by first | rfl | assumption) : Goes w q σ (rPkAns s v) := by
  have hc : cM s.mode = false := by unfold cM; exact decide_eq_false hm
  have hP' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid (Expr.mkAppN V Xs) :=
    hP.up (by rw [hc]; exact (Up.of_ok hW).mkAppN _)
  unfold rPkAns
  refine Goes.ite (fun he => Goes.pure ?_) fun _ => Goes.ite (fun _ => Goes.pure ?_) fun _ => ?_
  ·
    rw [he, hd] at hv
    obtain rfl := Option.some.inj hv
    exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨_, ⟨_, ⟨.proj SN i Sx, [], Xs⟩, hd, (noSat_iff h.kok.wf hd).mpr hg.2, LvR.refl _, hg, .nil,
      ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, by simp only [TState.term, hg.closed]; exact hP,
      by simp only [TState.term, hg.closed]; exact fin_proj hm hW Xs⟩
  · exact handT_lk h h.wf h.sb h.e h.core hv hwV hA hP'
  · exact enter_goes h h.wf h.sb h.e h.core hv hwV hA (hP'.less (by unfold MS.paid; dsimp only; omega))

/-- **A frame's record** changes nothing that stands. -/
theorem Kp.newFrame {env : Env} {d : Nat} {st : Store} {A : Area} (hw : A.Wf) (hr : A.room = true) {mode K a sb : Nat} (hm : mode < 2 ^ 32) (hK : K < 2 ^ 32)
    (ha : a ≤ Area.nSlots) (hsb : sb ≤ Area.nSlots) (b bt : Nat) : Kp env d st A b bt st (A.newFrame mode K a sb) ∧
      (A.newFrame mode K a sb).r A.nx 0 = mode ∧ (A.newFrame mode K a sb).r A.nx 1 = K ∧ (A.newFrame mode K a sb).r A.nx 2 = Area.off a ∧
      (A.newFrame mode K a sb).r A.nx 3 = Area.off sb ∧ (A.newFrame mode K a sb).Made A.nx := by
  have hh : A.nx ≤ Area.recHi := by simpa [Area.room] using hr
  have w1 := hw.setR A.nx 0 mode
  have w2 := w1.setR A.nx 1 K
  have w3 := w2.setR A.nx 2 (Area.off a)
  have w4 := w3.setR A.nx 3 (Area.off sb)
  have hl := hw.lo; have hal := hw.al
  have hoa := slotOff_lt ha
  have hos := slotOff_lt hsb
  have key : ∀ o k, Area.recLo ≤ o → o % 16 = 0 → k < 4 → (A.newFrame mode K a sb).r o k =
      if A.nx = o ∧ 3 = k then Area.off sb else if A.nx = o ∧ 2 = k then Area.off a else if A.nx = o ∧ 1 = k then K else if A.nx = o ∧ 0 = k then mode else A.r o k := by
    intro o k g1 g2 g3
    show ((((A.setR A.nx 0 mode).setR A.nx 1 K).setR A.nx 2 (Area.off a)).setR A.nx 3 (Area.off sb)).r o k = _
    rw [Area.r_setR w3 hl hh hal g1 g2 (by omega) g3 hos, Area.r_setR w2 hl hh hal g1 g2 (by omega) g3 hoa, Area.r_setR w1 hl hh hal g1 g2 (by omega) g3 hK,
      Area.r_setR hw hl hh hal g1 g2 (by omega) g3 hm]
  have old : ∀ o k, A.Made o → k < 4 → (A.newFrame mode K a sb).r o k = A.r o k := fun o k ho hk => by
    have := ho.lt
    rw [key o k ho.lo ho.al hk]
    simp only [show ¬ A.nx = o by omega, false_and, ↓reduceIte]
  refine ⟨.ofKeep ⟨w4.hp, w4.rc, by show _ ≤ A.nx + 16; omega, by show A.nx + 16 ≤ _; omega, by show (A.nx + 16) % 16 = 0; omega⟩
      (by show A.nx ≤ A.nx + 16; omega) (fun _ _ => ?_) (fun o k ho _ hk => old o k ho hk), ?_, ?_, ?_, ?_, ⟨hl, Nat.le_refl _, hal⟩⟩
  · exact {
      ext := Store.Ext.refl _
      made := fun h => ⟨h.lo, by have := h.hi; show _ ≤ A.nx + 16; omega, h.al⟩
      rt := fun h => old _ 0 h (by omega)
      rtop := fun h => old _ 1 h (by omega)
      rl := fun h => old _ 3 h (by omega)
      rh := fun h => .inl (old _ 2 (by cases h; assumption) (by omega))
      h := fun _ _ => .inl rfl
      p := fun _ _ _ _ => rfl }
  · rw [key _ 0 hl hal (by omega)]; simp
  · rw [key _ 1 hl hal (by omega)]; simp
  · rw [key _ 2 hl hal (by omega)]; simp
  · rw [key _ 3 hl hal (by omega)]; simp

theorem Prog.mode_lt {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {mode b n m : Nat} {X : Expr} (hw : A.Wf)
    (h : Prog env eager d r cc X0 st A mode b n m X) : mode < A.nx ∧ (mode ≠ 1 → m ≤ hitRounds) := by
  have hl := hw.lo
  unfold Area.recLo at hl
  cases h with
  | whnf _ _ h2 => exact ⟨by omega, fun _ => by omega⟩
  | core _ _ _ => exact ⟨by omega, fun h => absurd rfl h⟩
  | frame h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h16 _ => exact ⟨h2.lt, fun _ => by omega⟩

/-- The test of the structure's head reads the state only. -/
theorem pkHead_read {x : Handle} {b : Bool} {σ₁ : RState} (h : pkHead x σ = .ok (b, σ₁)) : σ₁ = σ := by
  unfold pkHead at h
  obtain ⟨f, s₁, h1, g1⟩ := RM.bind_ok.mp h
  have e1 := (Red.appFn_ok.mp h1).2
  obtain ⟨v, s₂, h2, g2⟩ := RM.bind_ok.mp g1
  have e2 := (Red.view_ok.mp h2).2
  rw [← e1, ← e2]
  cases v
  case const =>
    obtain ⟨o, s₃, h3, g3⟩ := RM.bind_ok.mp g2
    rw [keptVal_run] at h3; cases h3
    exact (RM.pure_ok.mp g3).2
  all_goals exact (RM.pure_ok.mp g2).2

/-- **R10: a closed projection.** -/
theorem pk_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .pk s σ) : Goes w q σ (rPk w s) := by
  subst hqP; subst hqE
  obtain ⟨hm, h0, ⟨S, i, x, hv⟩, X, hH, hPr⟩ := h.at'
  have hwf := h.kok.wf
  obtain ⟨SN, Sx, Xs, hd, hS, hx, hg, hA, rfl⟩ := hH.proj hwf h0 hv
  unfold rPk
  refine Goes.run (view_run hv) ?_
  dsimp only
  have hl : whnfCoreLookupH w.fe w.eager false s.t σ = .ok (probeVal w.fe w.eager .whnfCore s.t σ, σ) := probeU_run w.fe w.eager .whnfCore s.t σ
  refine Goes.run hl ?_
  cases hp : probeVal w.fe w.eager .whnfCore s.t σ with
  | some v =>
    obtain ⟨V, g1, g2, g3⟩ := probe_sim hF.envwf h.kok (kept_core _) hp hd hg.1.scope
    exact pkAns_goes h hm hd hg hv hA hPr g1 g2 g3
  | none =>
    dsimp only
    have old : ∀ {σ₁ : RState}, KOKL q.P q.env w.fe σ₁ → σ.store.Ext σ₁.store → Goes w q σ₁ (do
        let v ← w.k.whnfCore false w.d s.t
        rPkAns s v) := fun {σ₁} hk hx₁ => by
      refine Goes.bind (triple_iff_run.mp (hF.knot.whnfCore false σ₁ w.d s.t _ hk (decodeE_ext hx₁ hd) hg.1.scope)) fun v σ₂ hk₂ hx₂ ⟨V, g1, g2, g3⟩ => ?_
      have hx₁₂ := hx₁.trans hx₂
      have k := Kp.ofExt (env := q.env) (d := w.d) h.wf hx₁₂ 0 (placeLo s.mode)
      have h' : Lk w q .pk s σ₂ := h.next hk₂ hx₁₂ h.wf h.sb h.a h.e ⟨hm, by rw [lbr_ext hx₁₂ hd]; exact h0, ⟨S, i, x, viewE_grow hx₁₂ hv⟩, _,
        hH.keep k (Nat.zero_le _) (Nat.zero_le _), hPr.keep k (Nat.zero_le _)⟩
      exact pkAns_goes h' hm (decodeE_ext hx₁₂ hd) hg (viewE_grow hx₁₂ hv) (k.args (Nat.zero_le _) (Nat.zero_le _) hA) (hPr.keep k (Nat.zero_le _)) g1 g2 g3
    refine Goes.bind_read (fun b σ₁ hr => pkHead_read hr) fun b _ => ?_
    refine Goes.ite (fun hh => ?_) fun _ => old h.kok (Store.Ext.refl _)
    obtain ⟨-, hroom, -, -⟩ := hh
    refine Goes.bind (hF.seenBy x (i % 2 ^ 32) h.kok) fun a σ₁ hk hx₁ _ => Goes.ite (fun _ => old hk hx₁) fun _ => ?_
    have k₀ := Kp.ofExt (env := q.env) (d := w.d) h.wf hx₁ 0 (placeLo s.mode)
    refine Goes.ite (fun _ => Goes.pure ?_) fun hc => Goes.pure ?_
    · exact h.next hk hx₁ h.wf h.sb h.a h.e ⟨_, (hH.keep k₀ (Nat.zero_le _) (Nat.zero_le _)).low, hPr.keep k₀ (Nat.zero_le _)⟩
    ·
      have hab := h.a
      have hsb := h.sb
      obtain ⟨m1, m2⟩ := hPr.mode_lt h.wf
      have hhi : s.A.nx < 2 ^ 32 := by have := h.wf.hi; unfold Area.recHi at this; omega
      obtain ⟨k₁, f0, f1, f2, f3, f4⟩ := Kp.newFrame (env := q.env) (d := w.d) (st := σ₁.store) h.wf hroom (mode := s.mode) (K := s.t) (a := s.a) (sb := s.sb)
        (by omega) (dec_lt hwf hd) (by omega) hsb 0 (placeLo s.mode)
      have k := k₀.trans k₁
      have hgx : GdL w.d 0 Sx := hg.proj
      have hdx := decodeE_ext hx₁ hx
      have hnx : 1 < s.A.nx := by have := h.wf.lo; unfold Area.recLo at this; omega
      refine h.next hk hx₁ k₁.wf (by show s.a ≤ _; omega) (Nat.le_refl _) h.e ⟨Sx, ⟨Sx, ⟨Sx, [], []⟩, hdx, (noSat_iff hk.wf hdx).mpr hgx.2, LvR.refl _, hgx, .nil, .nil,
        by simp only [TState.term, Expr.mkAppN, hgx.closed]⟩, ?_⟩ (fun h1 => by dsimp only at h1; omega)
      have hPo := (hPr.keep k (Nat.zero_le _)).less (m' := ({ s with c := s.c - 1 } : MS).paid) (by unfold MS.paid; dsimp only; omega)
      have hm' := (hPo.mode_lt k₁.wf).2 hm
      have e0 : (s.A.newFrame s.mode s.t s.a s.sb).fMode s.A.nx = s.mode := f0
      have e1 : (s.A.newFrame s.mode s.t s.a s.sb).fK s.A.nx = s.t := f1
      exact .frame (af := s.a) (sbf := s.sb) (k := 0) hnx f4 (by rw [e1]; exact viewE_grow hx₁ hv) (by rw [e1]; exact decodeE_ext hx₁ hd)
        (by rw [e1, lbr_ext hx₁ hd]; exact h0) (decodeN_ext hx₁ hS) hdx hgx f2 f3 (Nat.le_refl _) hsb
        (by rw [e0]; exact k.args (Nat.zero_le _) (Nat.zero_le _) hA) (by rw [e0]; exact m1) (by rw [e0]; exact hm) (LUp.refl _) (by rw [Nat.zero_add]; exact hm')
        (by rw [e0]; exact hPo)

end ConLecheX86.Link.Head
