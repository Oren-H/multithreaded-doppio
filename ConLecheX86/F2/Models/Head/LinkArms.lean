module

public import ConLecheX86.F2.Models.Head.LinkSlots

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

/-! ## From one state to the next -/

variable {w : WmP} {q : LkP} {σ σ₁ : RState}

/-- What does not change from label to label. -/
theorem Lk.next {l l' : Lab} {s s' : MS} (h : Lk w q l s σ) (hk : KOKL q.P q.env w.fe σ₁) (hx : σ.store.Ext σ₁.store) (hw : s'.A.Wf) (hsb : s'.sb ≤ Area.nSlots)
    (ha : s'.a ≤ s'.sb) (he : Area.off s'.e < 2 ^ 32) (hat : LkAt w q σ₁.store l' s')
    (hcu : s'.mode = 1 → s'.u = 0 ∧ s'.n = ownRounds := by exact h.core)
    (hf : l'.fresh = true → Fst q σ.store s' := by first | exact h.first | exact fun _ => h.first (by assumption) | exact fun h' => absurd h' (by decide)) : Lk w q l' s' σ₁ :=
  ⟨hk, hw, hsb, ha, he, hcu, h.want, h.ext.trans hx, fun h0 => decodeN_ext hx (h.sn h0), h.x0, fun h' => (hf h').ext hx, hat⟩

/-- **The two dispatch labels**: the levels are put in, or still to come from `L`. -/
def AtD (w : WmP) (q : LkP) (st : Store) (l : Lab) (L : Handle) (s : MS) : Prop :=
  ((l = .disp ∧ L = 0) ∨ (l = .ldisp ∧ L = s.L ∧ L ≠ 0)) ∧
    ∃ X, HeadAt q.env w.d st s.sb L s X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.n s.paid X

theorem AtD.lk {st : Store} {l : Lab} {L : Handle} {s : MS} (h : AtD w q st l L s) : LkAt w q st l s := by
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl, h0⟩, h⟩ := h
  · exact h
  · exact ⟨h0, h⟩

theorem Lk.disp {s : MS} (h : Lk w q .disp s σ) : AtD w q σ.store .disp 0 s := ⟨.inl ⟨rfl, rfl⟩, h.at'⟩
theorem Lk.ldisp {s : MS} (h : Lk w q .ldisp s σ) : AtD w q σ.store .ldisp s.L s := ⟨.inr ⟨rfl, rfl, h.at'.1⟩, h.at'.2⟩

theorem HeadAt.levels {env : Env} {d : Nat} {st st' : Store} {lo : Nat} {L v : Handle} {s : MS} {X : Expr} (hwf' : st'.WF) (hx : st.Ext st')
    (h : HeadAt env d st lo L s X) (hv : ∀ T T', st.decodeE s.t = some T → LvR st env L T T' → st'.decodeE v = some T') :
    HeadAt env d st' lo 0 { s with t := v } X := by
  obtain ⟨T, S, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hR := relOK_link env d
  have hd := hv T S.T h1 h3
  refine ⟨S.T, S, hd, ?_, LvR.refl _, h4, h5.keep hR.inst hR.ext (Keep.ofExt hx (fun _ => True)), h6.keep hR.inst hR.ext (Keep.ofExt hx (fun _ => True))
    (fun _ _ _ => .inr trivial), h7⟩
  exact (noSat_iff hwf' hd).mpr h4.2

/-- **The levels go into the head.** -/
theorem lconv_goes {P env : Env} (hF : FnsLink P env w) (hP : q.P = P) (hE : q.env = env) {s : MS} (h : Lk w q .ldisp s σ) : Goes w q σ (rLconv w s) := by
  subst hP; subst hE
  obtain ⟨hL, X, hH, hPr⟩ := h.at'
  obtain ⟨T, S, h1, -, h3, -⟩ := id hH
  unfold rLconv
  refine Goes.bind (hF.lv h.kok h1 hL h3) fun v σ₁ hk hx hv => Goes.pure ?_
  refine h.next hk hx h.wf h.sb h.a h.e ⟨X, hH.levels hk.wf hx (fun T₂ T' hT hL' => ?_), hPr.keep (Kp.ofExt h.wf hx s.sb _) (Nat.le_refl _)⟩
  rw [h1] at hT; cases hT
  rw [(relOK_link q.env w.d).det hL' h3]; exact hv

/-! ## An application -/

/-- **The push**: the argument stands in the slot below. -/
theorem AtD.push {l : Lab} {L f : Handle} {s : MS} {A₁ : Area} {F F' B' : Expr} {V As : List Expr} {X : Expr} (hwf : σ.store.WF)
    (hl : (l = .disp ∧ L = 0) ∨ (l = .ldisp ∧ L = s.L ∧ L ≠ 0)) (hab : s.a ≤ s.sb) (ha : s.a ≠ 0) (hf : σ.store.decodeE f = some F)
    (hF : LvR σ.store q.env L F F') (hg : GdL w.d V.length (.app F' B'))
    (hE : EnvR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.e V)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As)
    (hX : X = TState.term ⟨.app F' B', V, As⟩) (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X)
    (k : Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ₁.store A₁)
    (hsl : SlotR (GdL w.d) (LvE q.env) σ₁.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (B'.instantiateList V)) :
    AtD w q σ₁.store l L { s with A := A₁, a := s.a - 1, t := f } :=
  ⟨hl, X, by rw [hX]; exact HeadAt.push hab ha hf ((noSat_iff hwf hf).mpr (hF.noSat.mp hg.app.1.2)) hF hg.app.1 hE hA k hsl, hP.keep k hab⟩

theorem Kp.pred {env : Env} {d : Nat} {st st' : Store} {A A' : Area} {a bt : Nat} (ha : a ≠ 0) (k : Kp env d st A (a - 1 + 1) bt st' A') :
    Kp env d st A a bt st' A' := by rwa [show a - 1 + 1 = a by omega] at k

theorem placeLo_nx {A : Area} {env : Env} {eager cc : Bool} {d r b n m mode : Nat} {X0 X : Expr} {st : Store}
    (h : Prog env eager d r cc X0 st A mode b n m X) : placeLo mode ≤ A.nx := by
  cases h with
  | whnf => exact Nat.zero_le _
  | core => exact Nat.zero_le _
  | frame h1 h2 => have := h2.hi; unfold placeLo; split <;> omega

/-- **R2: an application** under a head without levels to come. -/
theorem app_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {f x : Handle} (h : Lk w q .disp s σ)
    (hv : σ.store.viewE? s.t = some (.app f x)) : Goes w q σ (rApp w s f x) := by
  subst hqP; subst hqE
  obtain ⟨hl, X, hH, hPr⟩ := h.disp
  obtain ⟨T, S, h1, h2, h3, h4, h5, h6, h7⟩ := id hH
  obtain ⟨T', V, As⟩ := S
  dsimp only at h3 h4 h5 h6 h7
  have hwf := h.kok.wf
  obtain ⟨F, B, hf, hx, rfl⟩ := rd_shape hv h1
  obtain rfl := h3.zero
  obtain ⟨hgF, hgB⟩ := h4.app
  have hsx := (noSat_iff hwf hx).mpr hgB.2
  have hin : ∀ (hab : s.a ≠ 0), s.a - 1 < Area.nSlots := fun _ => by have := h.a; have := h.sb; omega
  have hbt := placeLo_nx hPr
  unfold rApp
  refine Goes.ite (fun _ => Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, ?_, hPr⟩)) fun ha => ?_
  · exact ⟨_, _, h1, h2, h3, h4, h5.mono (Nat.zero_le _), ArgsR.of_slots _ h6.slots.1 (fun k hk => (h6.slots.2 k hk).mono (Nat.zero_le _)), h7⟩
  have key : ∀ {A₁ : Area} {σ₁ : RState}, KOKL q.P q.env w.fe σ₁ → Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ₁.store A₁ →
      SlotR (GdL w.d) (LvE q.env) σ₁.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (B.instantiateList V) →
      Goes w q σ₁ (pure (.disp, { s with A := A₁, a := s.a - 1, t := f })) := fun hk k hsl =>
    Goes.pure (h.next hk k.ext k.wf h.sb (by show s.a - 1 ≤ s.sb; have := h.a; omega) h.e
      (AtD.lk (AtD.push hwf hl h.a ha hf (LvR.refl F) h4 h5 h6 h7 hPr k hsl)))
  refine Goes.read (lbrM_at x σ) (Goes.ite (fun h0 => ?_) fun hx0 => ?_)
  ·
    have hg0 := gd0_of_lbr (d := w.d) hwf hx hgB.1.scope h0
    obtain ⟨p1, p2⟩ := pushNode (env := q.env) (d := w.d) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) hwf h.wf (hin ha) hx hg0 (placeLo s.mode)
    refine key h.kok (Kp.pred ha p2) ?_
    rw [hg0.closed]; exact p1
  obtain ⟨vx, hvx'⟩ := rd_view_some hx
  refine Goes.read (view_run hvx') ?_
  have hrec : Goes w q σ (if s.A.room then pure (.disp, { s with A := (s.A.newRec x s.e 0).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f })
      else do
        let (v, A) ← w.C.inst s.A x s.e
        pure (.disp, { s with A := A.setH (s.a - 1) v, a := s.a - 1, t := f })) := by
    refine Goes.ite (fun hr => ?_) fun _ => ?_
    · obtain ⟨p1, p2⟩ := pushRec (lo := s.sb) (bt := placeLo s.mode) hwf h.wf hr (hin ha) (by have := h.a; omega) hx hsx (LvR.refl B) hgB h5 h.e hbt (placeLo s.mode)
      exact key h.kok (Kp.pred ha p2) p1
    · refine Goes.bind (hF.inst h.kok h.wf hx hsx h5 hgB) fun v σ₁ hk hx₁ hv₁ => ?_
      obtain ⟨v1, v2, v3⟩ := hv₁
      have hg0 : GdL w.d 0 (B.instantiateList V) := gdInst_link w.d _ _ (h5.good (gdInst_link w.d)) hgB
      obtain ⟨p1, p2⟩ := pushNode (env := q.env) (d := w.d) (lo := s.sb) (bt := placeLo s.mode) (hi := (v.2.setH (s.a - 1) v.1).nx) hk.wf v3.wf (hin ha) v1 hg0 (placeLo s.mode)
      exact key hk ((v3.mono (Nat.zero_le _) (Nat.le_refl _)).trans (Kp.pred ha p2)) p1
  cases vx
  case bvar j =>
    have hB : B = .bvar j := rd_shape hvx' hx
    subst hB
    have hj : j < V.length := by have := hgB.1.bound; simpa [Expr.looseBVarsBounded] using this
    have hVj : V[j]? = some V[j] := List.getElem?_eq_getElem hj
    obtain ⟨g1, g2, g3⟩ := h5.get hVj
    obtain ⟨p1, p2⟩ := pushVar h.wf (i := s.a - 1) (hin ha) g3 (by have := h.a; omega) (placeLo s.mode)
    refine key h.kok (Kp.pred ha p2) ?_
    rw [inst_bvar hVj ((h5.good (gdInst_link w.d)) _ (List.mem_of_getElem? hVj)).1.bound]
    exact p1
  all_goals exact hrec

/-! ## A variable -/

/-- A closed term's node as the next head. -/
theorem headNode {l : Lab} {s : MS} {v : Handle} {Y X : Expr} {As : List Expr} (h : Lk w q l s σ)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As) (hX : X = Expr.mkAppN Y As)
    (hd : σ.store.decodeE v = some Y) (hg : GdL w.d 0 Y)
    (hlf : l.fresh = true := by first | rfl | assumption) : Lk w q .disp { s with t := v } σ :=
  h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, ⟨Y, ⟨Y, [], As⟩, hd, (noSat_iff h.kok.wf hd).mpr hg.2, LvR.refl _, hg, .nil, hA,
    by rw [hX]; simp only [TState.term, hg.closed]⟩, hP⟩

/-- **What stands in a slot as the next head**, with the arguments that stand there. -/
theorem slot_goes {l : Lab} {s : MS} {i : Nat} {Y X : Expr} {As : List Expr} (h : Lk w q l s σ)
    (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As)
    (hs : SlotR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx i Y) (hX : X = Expr.mkAppN Y As)
    (hlf : l.fresh = true := by first | rfl | assumption) :
    Goes w q σ (if s.A.h i ≠ 0 then pure (.disp, { s with t := s.A.h i }) else
      if s.A.rh (s.A.p i) ≠ 0 then pure (.disp, { s with t := s.A.rh (s.A.p i) })
      else if s.A.rl (s.A.p i) = 0 then pure (.disp, { s with t := s.A.rt (s.A.p i), e := Area.ix (s.A.rtop (s.A.p i)) })
      else pure (.ldisp, { s with t := s.A.rt (s.A.p i), L := s.A.rl (s.A.p i), e := Area.ix (s.A.rtop (s.A.p i)) })) := by
  have hgY := hs.good (gdInst_link w.d)
  cases hs with
  | node _ h0 h1 _ => rw [ite_eq_left h0]; exact Goes.pure (headNode h hP hA hX h1 hgY)
  | rcd _ h0 _ _ hr =>
    rw [ite_eq_right (fun hh => hh h0)]
    generalize s.A.p i = o at hr ⊢
    cases hr with
    | @mk _ e' T T' W hm g1 g2 g3 g4 g5 g6 g7 =>
      refine Goes.ite (fun hh => Goes.pure (headNode h hP hA hX (g7 hh) hgY)) fun _ => ?_
      have he : Area.off (Area.ix (s.A.rtop o)) < 2 ^ 32 := by
        rw [g4, Area.ix_off, ← g4]; exact (s.A.rc.getD _ 0#32).isLt
      have hE : EnvR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx (Area.ix (s.A.rtop o)) W := by
        rw [g4, Area.ix_off]; exact g5.monoHi (Nat.le_of_lt hm.lt)
      refine Goes.ite (fun hh => ?_) fun hh => ?_
      · exact Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a he ⟨X, ⟨T, ⟨T', W, As⟩, g1, g2, by rw [hh] at g3; exact g3, g6, hE, hA, hX⟩, hP⟩)
      · exact Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a he ⟨hh, X, ⟨T, ⟨T', W, As⟩, g1, g2, g3, g6, hE, hA, hX⟩, hP⟩)

/-- **R3: a variable**, whatever levels are still to come. -/
theorem bvar_goes {l : Lab} {L : Handle} {s : MS} {j : Nat} (h : Lk w q l s σ) (hd : AtD w q σ.store l L s) (hv : σ.store.viewE? s.t = some (.bvar j))
    (hlf : l.fresh = true := by first | rfl | assumption) : Goes w q σ (rBvar s j) := by
  obtain ⟨-, X, ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩, hPr⟩ := hd
  dsimp only at h3 h4 h5 h6 h7
  obtain rfl : T = .bvar j := rd_shape hv h1
  obtain rfl := h3.bvar
  have hj : j < V.length := by have := h4.1.bound; simpa [Expr.looseBVarsBounded] using this
  have hVj : V[j]? = some V[j] := List.getElem?_eq_getElem hj
  obtain ⟨-, -, g3⟩ := h5.get hVj
  refine slot_goes h hPr h6 g3 ?_
  rw [h7]; simp only [TState.term]
  rw [inst_bvar hVj ((h5.good (gdInst_link w.d)) _ (List.mem_of_getElem? hVj)).1.bound]

/-! ## An application under a head whose levels are still to come -/

/-- A closed term without level names is what it is at every level. -/
theorem LvR.noLP {st : Store} {env : Env} (hwf : st.WF) {L x : Handle} {B B' : Expr} (h : LvR st env L B B') (hd : st.decodeE x = some B)
    (hp : st.hasLP x = false) : B' = B := by
  rcases h with ⟨_, rfl⟩ | ⟨_, K, us, cv, v, hint, _, _, _, rfl⟩
  · rfl
  · exact Expr.instantiateLevelParams_eq_self (by rw [← hasLP_spec hwf hd]; exact hp)

theorem lapp_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {f x : Handle} (h : Lk w q .ldisp s σ)
    (hv : σ.store.viewE? s.t = some (.app f x)) : Goes w q σ (rLapp w s f x) := by
  subst hqP; subst hqE
  obtain ⟨hl, X, hH, hPr⟩ := h.ldisp
  obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := id hH
  dsimp only at h3 h4 h5 h6 h7
  have hwf := h.kok.wf
  obtain ⟨F, B, hf, hx, rfl⟩ := rd_shape hv h1
  obtain ⟨F', B', rfl, hLF, hLB⟩ := h3.app
  obtain ⟨hgF, hgB⟩ := h4.app
  have hsx := (noSat_iff hwf hx).mpr (hLB.noSat.mp hgB.2)
  have hin : ∀ (hab : s.a ≠ 0), s.a - 1 < Area.nSlots := fun _ => by have := h.a; have := h.sb; omega
  have hbt := placeLo_nx hPr
  have hlc := lconv_goes hF rfl rfl h
  unfold rLapp
  refine Goes.ite (fun _ => hlc) fun ha => ?_
  have key : ∀ {A₁ : Area}, Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ.store A₁ →
      SlotR (GdL w.d) (LvE q.env) σ.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (B'.instantiateList V) →
      Goes w q σ (pure (.ldisp, { s with A := A₁, a := s.a - 1, t := f })) := fun k hsl =>
    Goes.pure (h.next h.kok k.ext k.wf h.sb (by show s.a - 1 ≤ s.sb; have := h.a; omega) h.e
      (AtD.lk (L := s.L) (AtD.push hwf hl h.a ha hf hLF h4 h5 h6 h7 hPr k hsl)))
  have wait : ∀ {L : Handle}, LvR σ.store q.env L B B' → Goes w q σ (if s.A.room then
      pure (.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) else rLconv w s) := fun hL =>
    Goes.ite (fun hr => by
      obtain ⟨p1, p2⟩ := pushRec (lo := s.sb) (bt := placeLo s.mode) hwf h.wf hr (hin ha) (by have := h.a; omega) hx hsx hL hgB h5 h.e hbt (placeLo s.mode)
      exact key (Kp.pred ha p2) p1) (fun _ => hlc)
  refine Goes.read (hasLPM_run x σ) (Goes.ite (fun _ => wait hLB) fun hp => ?_)
  have hp' : σ.store.hasLP x = false := by simpa using hp
  obtain rfl := hLB.noLP hwf hx hp'
  refine Goes.read (lbrM_at x σ) (Goes.ite (fun h0 => ?_) fun hx0 => ?_)
  · have hg0 := gd0_of_lbr (d := w.d) hwf hx hgB.1.scope h0
    obtain ⟨p1, p2⟩ := pushNode (env := q.env) (d := w.d) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) hwf h.wf (hin ha) hx hg0 (placeLo s.mode)
    refine key (Kp.pred ha p2) ?_
    rw [hg0.closed]; exact p1
  obtain ⟨vx, hvx'⟩ := rd_view_some hx
  refine Goes.read (view_run hvx') ?_
  cases vx
  case bvar j =>
    obtain rfl : B' = .bvar j := rd_shape hvx' hx
    have hj : j < V.length := by have := hgB.1.bound; simpa [Expr.looseBVarsBounded] using this
    have hVj : V[j]? = some V[j] := List.getElem?_eq_getElem hj
    obtain ⟨g1, g2, g3⟩ := h5.get hVj
    obtain ⟨p1, p2⟩ := pushVar h.wf (i := s.a - 1) (hin ha) g3 (by have := h.a; omega) (placeLo s.mode)
    refine key (Kp.pred ha p2) ?_
    rw [inst_bvar hVj ((h5.good (gdInst_link w.d)) _ (List.mem_of_getElem? hVj)).1.bound]
    exact p1
  all_goals exact wait (LvR.refl _)

end ConLecheX86.Link.Head
