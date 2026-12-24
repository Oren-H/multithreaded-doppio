module

public import ConLecheX86.F2.Models.Head.LinkArms

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

variable {w : WmP} {q : LkP} {σ : RState}

/-- **The peel**: `ts` are the binders passed, `B` the body. -/
theorem peelTo_run : ∀ (n : Nat) {t : Handle} {e : Nat} {T : Expr}, σ.store.decodeE t = some T →
    ∃ (ts : List Expr) (B : Expr) (b : Handle), peelTo n t e σ = .ok ((b, e + ts.length), σ) ∧ T = lams ts B ∧ σ.store.decodeE b = some B ∧ ts.length ≤ n ∧
      (0 < n → (∃ t₁ b₁, σ.store.viewE? t = some (.lam t₁ b₁)) → 0 < ts.length)
  | 0, t, e, T, hd => ⟨[], T, t, rfl, rfl, hd, Nat.le_refl _, fun h _ => absurd h (Nat.lt_irrefl _)⟩
  | n + 1, t, e, T, hd => by
    obtain ⟨v, hv⟩ := rd_view_some hd
    unfold peelTo
    have other : (∀ t₁ b₁, v ≠ .lam t₁ b₁) → (Red.view t >>= fun x => match x with
        | .lam _ b => peelTo n b (e + 1)
        | _ => pure (t, e) : RM (Handle × Nat)) σ = .ok ((t, e), σ) := fun hh => by
      rw [runBind (view_run hv)]
      cases v <;> first | rfl | exact absurd rfl (hh _ _)
    by_cases hl : ∃ t₁ b₁, v = .lam t₁ b₁
    · obtain ⟨t₁, b₁, rfl⟩ := hl
      obtain ⟨T₁, B₁, _, hB₁, rfl⟩ := rd_shape hv hd
      obtain ⟨ts, B, b, g1, g2, g3, g4, _⟩ := peelTo_run n (e := e + 1) hB₁
      refine ⟨T₁ :: ts, B, b, ?_, by rw [g2]; rfl, g3, by rw [List.length_cons]; omega, fun _ _ => by simp⟩
      rw [runBind (view_run hv)]
      show peelTo n b₁ (e + 1) σ = _
      rw [g1, List.length_cons, show e + 1 + ts.length = e + (ts.length + 1) by omega]
    · refine ⟨[], T, t, ?_, rfl, hd, Nat.zero_le _, fun _ ⟨t₁, b₁, h⟩ => ?_⟩
      · exact other fun t₁ b₁ h => hl ⟨t₁, b₁, h⟩
      · rw [hv] at h; exact absurd ⟨t₁, b₁, Option.some.inj h⟩ hl

/-- The levels go under the binders. -/
theorem LvR.lams {st : Store} {env : Env} {L : Handle} {B : Expr} : ∀ {ts : List Expr} {T' : Expr}, LvR st env L (lams ts B) T' →
    ∃ ts' B', T' = Head.lams ts' B' ∧ ts'.length = ts.length ∧ LvR st env L B B'
  | [], T', h => ⟨[], T', rfl, rfl, h⟩
  | t :: ts, T', h => by
    obtain ⟨t', b', rfl, h1⟩ := LvR.lam (t := t) (b := Head.lams ts B) h
    obtain ⟨ts', B', rfl, h2, h3⟩ := LvR.lams h1
    exact ⟨t' :: ts', B', rfl, by simp [h2], h3⟩

theorem GdL.lams {d : Nat} {B : Expr} : ∀ {ts : List Expr} {n : Nat}, GdL d n (Head.lams ts B) → GdL d (ts.length + n) B
  | [], n, h => by rw [List.length_nil, Nat.zero_add]; exact h
  | t :: ts, n, h => by
    have := GdL.lams (ts := ts) (GdL.lam (t := t) (b := Head.lams ts B) h)
    rwa [List.length_cons, show ts.length + 1 + n = ts.length + (n + 1) by omega]

theorem Goes.run {α : Type} {c : RM α} {f : α → RM Next} {a : α} (hc : c σ = .ok (a, σ)) (hf : Goes w q σ (f a)) : Goes w q σ (c >>= f) := Goes.read hc hf

/-- **Where the room does not suffice**: the body under its new environment, the arguments that are left behind it. -/
def Full (w : WmP) (q : LkP) (st : Store) (L : Handle) (s' : MS) : Prop :=
  ∃ X, HeadAt q.env w.d st 0 L s' X ∧ Prog q.env w.eager w.d w.rank q.cc q.X0 st s'.A s'.mode s'.sb s'.n s'.paid X

/-- **R8, R14: a lambda with an argument.** -/
theorem lamStep_goes {l : Lab} {L : Handle} {s : MS} {no full : MS → RM Next} (h : Lk w q l s σ) (hd : AtD w q σ.store l L s)
    (hv : ∃ t₁ b₁, σ.store.viewE? s.t = some (.lam t₁ b₁)) (ha : s.a ≠ s.sb) (hno : Goes w q σ (no s))
    (hfull : ∀ s' : MS, s'.A.Wf → s'.sb ≤ Area.nSlots → s'.a ≤ s'.sb → Area.off s'.e < 2 ^ 32 → (s'.mode = 1 → s'.u = 0 ∧ s'.n = ownRounds) → s'.L = s.L →
      (s.e0 = s'.e0 ∧ s.n = s'.n) → Full w q σ.store L s' → Goes w q σ (full s')) :
    Goes w q σ (lamStep l s no full) := by
  obtain ⟨hl, X, ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩, hPr⟩ := hd
  dsimp only at h3 h4 h5 h6 h7
  have hwf := h.kok.wf
  have hab := h.a
  have hsb := h.sb
  have hbd := (lbr_spec hwf h1).2 h2
  have hgn : GdL w.d (σ.store.lbr s.t) T' := h3.gd h4 (by rw [hbd]; exact Nat.le_refl _)
  have hnV : σ.store.lbr s.t ≤ V.length := by rw [hbd, ← (relOK_link q.env w.d).range h3]; exact bounded_iff.mp h4.1.bound
  unfold lamStep
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun _ => hno) fun hroom => ?_)
  have hna : σ.store.lbr s.t ≤ s.a := by
    by_cases h0 : σ.store.lbr s.t = 0
    · omega
    · exact Nat.le_of_not_lt fun hh => hroom ⟨h0, hh⟩
  generalize hn : σ.store.lbr s.t = n at *
  obtain ⟨e1, k1⟩ := copyEnv h.wf h5 hnV hna hab (by omega) (placeLo s.mode)
  have hR := relOK_link q.env w.d
  have hA1 := (k1.args hab (Nat.le_refl _) h6).monoHi k1.nx
  have hE1 := e1.monoHi k1.nx
  generalize hA₁ : s.A.copyDown s.a s.e n = A₁ at *
  obtain ⟨ts, B, b, p1, p2, p3, p4, p5⟩ := peelTo_run (s.sb - s.a) (e := s.a) h1
  have hts := p5 (by omega) hv
  subst p2
  obtain ⟨ts', B', rfl, q2, q3⟩ := h3.lams
  refine Goes.run p1 ?_
  dsimp only
  have hAl := h6.slots.1
  obtain ⟨as, Xs, rfl, has⟩ : ∃ as Xs, As = as ++ Xs ∧ as.length = ts.length :=
    ⟨As.take ts.length, As.drop ts.length, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  rw [List.length_append] at hAl
  have hlenT : (V.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨r1, r2⟩ := turnArgs hA1 hE1 (by rw [hlenT]; omega) (by omega)
  rw [has] at r1 r2
  have hgB : GdL w.d (as.reverse ++ V.take n).length B' := by
    have := hgn.lams
    rw [List.length_append, List.length_reverse, hlenT, has, ← q2]
    exact this
  have hterm : Up .verified w.eager q.env (cM s.mode) w.d (TState.term ⟨B', as.reverse ++ V.take n, Xs⟩) X := by
    have hrun : CRun .verified w.eager q.env (cM s.mode) w.d ⟨Head.lams ts' B', V.take n, as ++ Xs⟩ ⟨B', as.reverse ++ V.take n, Xs⟩ :=
      CRun.lams ts' B' as (V.take n) Xs (by rw [q2, has])
    have e : TState.term ⟨Head.lams ts' B', V.take n, as ++ Xs⟩ = X := by rw [h7]; exact TState.term_env hgn.1 hnV _
    have := hrun.up
    rwa [e] at this
  have hP1 := (hPr.keep k1 hab).up hterm
  have hsB : σ.store.lbr b < satLbr := (noSat_iff hwf p3).mpr (q3.noSat.mp hgB.2)
  have he1 : Area.off (s.a + ts.length) < 2 ^ 32 := by unfold Area.off; unfold Area.nSlots at hsb; omega
  refine Goes.ite (fun hall => ?_) fun hrest => ?_
  ·
    obtain rfl : Xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) k1.wf (by show s.a - n ≤ _; omega) (Nat.le_refl _) he1 (AtD.lk (L := L) ⟨hl, _,
      ⟨B, ⟨B', as.reverse ++ V.take n, []⟩, p3, hsB, q3, hgB, r1, .nil, rfl⟩, hP1.bound (by show s.a - n ≤ s.sb; omega)⟩))
  refine Goes.ite (fun hno' => ?_) fun hok => ?_
  ·
    refine hfull _ k1.wf hsb (by show s.a + ts.length ≤ s.sb; omega) he1 h.core rfl ⟨rfl, rfl⟩ ⟨_, ⟨B, ⟨B', as.reverse ++ V.take n, Xs⟩, p3, hsB, q3, hgB, r1.mono (Nat.zero_le _),
      ArgsR.of_slots _ r2.slots.1 (fun k hk => (r2.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, hP1⟩
  ·
    have hr2 : ArgsR (GdL w.d) (LvE q.env) σ.store A₁ (s.a - n) (placeLo s.mode) A₁.nx s.sb (s.a + ts.length) Xs :=
      ArgsR.of_slots _ r2.slots.1 (fun k hk => (r2.slots.2 k hk).mono (by omega))
    obtain ⟨c1, k2⟩ := copyArgs k1.wf hr2 hsb (b := s.a - n) (by omega) (by omega) (Nat.le_refl _) (placeLo s.mode)
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) k2.wf (by show s.a - n ≤ _; omega) (Nat.sub_le _ _) he1 (AtD.lk (L := L) ⟨hl, _,
      ⟨B, ⟨B', as.reverse ++ V.take n, Xs⟩, p3, hsB, q3, hgB, (k2.envs (Nat.le_refl _) r1).monoHi k2.nx, c1.monoHi k2.nx, rfl⟩,
      (hP1.bound (b' := s.a - n) (by omega)).keep k2 (Nat.le_refl _)⟩))

/-! ## The two lambda arms -/

/-- A state at a dispatch label is handed over as it stands. -/
theorem HeadAt.low {env : Env} {d : Nat} {st : Store} {lo : Nat} {L : Handle} {s : MS} {X : Expr} (h : HeadAt env d st lo L s X) : HeadAt env d st 0 L s X := by
  obtain ⟨T, S, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨T, S, h1, h2, h3, h4, h5.mono (Nat.zero_le _), ArgsR.of_slots _ h6.slots.1 (fun k hk => (h6.slots.2 k hk).mono (Nat.zero_le _)), h7⟩

/-- A step is paid. -/
theorem AtD.pay {st : Store} {l : Lab} {L : Handle} {s : MS} (h : AtD w q st l L s) : AtD w q st l L { s with c := s.c - 1 } := by
  obtain ⟨hl, X, h1, h2⟩ := h
  refine ⟨hl, X, h1, h2.less ?_⟩
  unfold MS.paid; dsimp only; omega

theorem Lk.pay {l : Lab} {L : Handle} {s : MS} (h : Lk w q l s σ) (hd : AtD w q σ.store l L s) : Lk w q l { s with c := s.c - 1 } σ :=
  h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e hd.pay.lk

theorem hand_lk {s : MS} (h : Lk w q .disp s σ) : Lk w q .hand s σ := by
  obtain ⟨-, X, hH, hP⟩ := h.disp
  exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hP⟩

/-- A lambda is its own normal form. -/
theorem fin_lam {env : Env} {eager : Bool} {d mode : Nat} (t b : Expr) : Fin env eager d mode (.lam t b) := by
  unfold Fin
  split
  · exact whnfCore_lam d t b
  · exact Ends.lam t b

theorem lam_goes {s : MS} (h : Lk w q .disp s σ) (hv : ∃ t₁ b₁, σ.store.viewE? s.t = some (.lam t₁ b₁)) : Goes w q σ (rLam s) := by
  have hd := h.disp
  unfold rLam
  refine Goes.ite (fun ha => ?_) fun ha => Goes.ite (fun _ => Goes.pure (hand_lk h)) fun _ => ?_
  · obtain ⟨-, X, hH, hP⟩ := hd
    obtain ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩ := id hH
    dsimp only at h3 h4 h5 h6 h7
    obtain ⟨t₁, b₁, hv⟩ := hv
    obtain ⟨T₁, B₁, -, -, rfl⟩ := rd_shape hv h1
    obtain rfl := h3.zero
    obtain rfl : As = [] := List.eq_nil_of_length_eq_zero (by have := h6.slots.1; omega)
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hP, ?_⟩)
    rw [h7]
    simp only [TState.term, Expr.mkAppN, Expr.instantiateList]
    exact fin_lam _ _
  · refine lamStep_goes (h.pay hd) hd.pay hv ha (Goes.pure (hand_lk (h.pay hd))) fun s' g1 g2 g3 g4 gc _ gf g5 => ?_
    exact Goes.pure (h.next h.kok (Store.Ext.refl _) g1 g2 g3 g4 g5 gc fun _ => (h.first rfl).of_eq gf.1.symm gf.2.symm)

theorem llam_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .ldisp s σ)
    (hv : ∃ t₁ b₁, σ.store.viewE? s.t = some (.lam t₁ b₁)) : Goes w q σ (rLlam w s) := by
  subst hqP; subst hqE
  have hd := h.ldisp
  unfold rLlam
  refine Goes.ite (fun _ => lconv_goes hF rfl rfl h) fun ha => Goes.ite (fun _ => lconv_goes hF rfl rfl h) fun _ => ?_
  refine lamStep_goes (h.pay hd) hd.pay hv ha (lconv_goes hF rfl rfl (h.pay hd)) fun s' g1 g2 g3 g4 gc gL gf g5 => ?_
  obtain ⟨X, hH, hP⟩ := g5
  obtain ⟨T, S, h1, -, h3, -⟩ := id hH
  rw [show ({ s with c := s.c - 1 } : MS).L = s.L from rfl] at gL
  refine Goes.bind (hF.lv h.kok h1 (by rw [gL]; exact h.at'.1) (by rw [gL]; exact h3)) fun v σ₁ hk hx hv => Goes.pure ?_
  refine h.next hk hx g1 g2 g3 g4 ⟨X, hH.levels hk.wf hx (fun T₂ T' hT hL' => ?_), hP.keep (Kp.ofExt g1 hx s'.sb _) (Nat.le_refl _)⟩ gc fun _ => (h.first rfl).of_eq gf.1.symm gf.2.symm
  rw [h1] at hT; cases hT
  rw [(relOK_link q.env w.d).det hL' h3]; exact hv

/-! ## A let -/

/-- **A let's step**, its value in the slot `s.a - 1` of the area `A₁`. -/
theorem letStep_lk {l : Lab} {L b : Handle} {s : MS} {A₁ : Area} {T₁ v' B B' X : Expr} {V As : List Expr} {n : Nat} (h : Lk w q l s σ)
    (hl : (l = .disp ∧ L = 0) ∨ (l = .ldisp ∧ L = s.L ∧ L ≠ 0)) (hP : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n s.paid X)
    (hX : X = TState.term ⟨.letE T₁ v' B', V, As⟩) (hb : σ.store.decodeE b = some B) (hLB : LvR σ.store q.env L B B')
    (hg : GdL w.d n (.letE T₁ v' B')) (hnV : n ≤ V.length)
    (hE : EnvR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.e V)
    (hA : ArgsR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a As)
    (hr : s.sb - s.a + 1 + n ≤ s.a) (k : Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ.store A₁)
    (hs : SlotR (GdL w.d) (LvE q.env) σ.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (v'.instantiateList V)) :
    Lk w q l (letStep l s A₁ n b).2 σ := by
  have hR := relOK_link q.env w.d
  have hwf := h.kok.wf
  have hab := h.a
  have hsb := h.sb
  have hE1 := (k.envs hab hE).monoHi k.nx
  have hA1 := (k.args hab (Nat.le_refl _) hA).monoHi k.nx
  obtain ⟨e1, k1⟩ := copyEnv k.wf hE1 hnV (c := s.a - 1) (by omega) (by omega) (by omega) (placeLo s.mode)
  have hs2 := (k1.slot (by omega) (Nat.le_refl _) hs).monoHi k1.nx
  have hA2 := (k1.args (by omega) (by omega) hA1).monoHi k1.nx
  have hE2 := e1.monoHi k1.nx
  have hlenT : (V.take n).length = n := by rw [List.length_take]; omega
  have hE3 : EnvR (GdL w.d) (LvE q.env) σ.store (A₁.copyDown (s.a - 1) s.e n) (s.a - 1 - n) (placeLo s.mode) (A₁.copyDown (s.a - 1) s.e n).nx s.a
      (v'.instantiateList V :: V.take n) := .cons (e := s.a - 1) (by omega) (by omega) (hs2.mono (by omega)) hE2
  have hA3 : ArgsR (GdL w.d) (LvE q.env) σ.store (A₁.copyDown (s.a - 1) s.e n) (s.a - 1 - n) (placeLo s.mode) (A₁.copyDown (s.a - 1) s.e n).nx s.sb s.a As :=
    ArgsR.of_slots _ hA2.slots.1 (fun k hk => (hA2.slots.2 k hk).mono (by omega))
  obtain ⟨c1, k2⟩ := copyArgs k1.wf hA3 hsb (b := s.a - 1 - n) (by omega) (by omega) (Nat.le_refl _) (placeLo s.mode)
  have hgB : GdL w.d (v'.instantiateList V :: V.take n).length B' := by rw [List.length_cons, hlenT]; exact hg.letE.2
  have hterm : Up .verified w.eager q.env (cM s.mode) w.d (TState.term ⟨B', v'.instantiateList V :: V.take n, As⟩) X := by
    have hst : CStep .verified w.eager q.env (cM s.mode) w.d ⟨.letE T₁ v' B', V.take n, As⟩ ⟨B', v'.instantiateList (V.take n) :: V.take n, As⟩ := .letE
    have e : TState.term ⟨.letE T₁ v' B', V.take n, As⟩ = X := by rw [hX]; exact TState.term_env hg.1 hnV _
    have hv : v'.instantiateList (V.take n) = v'.instantiateList V := inst_take hg.letE.1.1.bound
    have := hst.up
    rwa [e, hv] at this
  have hP3 := (((hP.keep k hab).keep (k1.mono (b' := s.a) (by omega) (Nat.le_refl _)) hab).up hterm).bound (b' := s.a - 1 - n) (by omega)
  refine h.next h.kok (Store.Ext.refl _) k2.wf (by show s.a - 1 - n ≤ _; omega) (Nat.sub_le _ _)
    (by show Area.off s.a < 2 ^ 32; unfold Area.off; unfold Area.nSlots at hsb; omega) (AtD.lk (L := L) ⟨hl, _,
      ⟨B, ⟨B', v'.instantiateList V :: V.take n, As⟩, hb, (noSat_iff hwf hb).mpr (hLB.noSat.mp hgB.2), hLB, hgB,
        (k2.envs (Nat.le_refl _) hE3).monoHi k2.nx, c1.monoHi k2.nx, rfl⟩, hP3.keep k2 (Nat.le_refl _)⟩)

theorem letE_parts {s : MS} {T : Expr} {t₁ v b : Handle} (hv : σ.store.viewE? s.t = some (.letE t₁ v b)) (h1 : σ.store.decodeE s.t = some T) :
    ∃ T₁ v' B, σ.store.decodeE v = some v' ∧ σ.store.decodeE b = some B ∧ T = .letE T₁ v' B := by
  obtain ⟨T₁, v', B, -, g2, g3, g4⟩ := rd_shape hv h1
  exact ⟨T₁, v', B, g2, g3, g4⟩

theorem let_goes {s : MS} {t₁ v b : Handle} (h : Lk w q .disp s σ) (hv : σ.store.viewE? s.t = some (.letE t₁ v b)) : Goes w q σ (rLet s v b) := by
  have hd := h.disp
  have hwf := h.kok.wf
  have hh := hand_lk h
  replace h := h.pay hd
  replace hd := hd.pay
  obtain ⟨hl, X, ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩, hPr⟩ := hd
  dsimp only at h3 h4 h5 h6 h7
  unfold rLet
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun _ => Goes.pure hh) fun hno => ?_)
  obtain ⟨T₁, v', B, hdv, hdb, rfl⟩ := letE_parts hv h1
  obtain rfl := h3.zero
  have hroom : letRoom s (σ.store.lbr s.t) = true := by
    cases hq : letRoom s (σ.store.lbr s.t) with
    | true => rfl
    | false => exact absurd (.inl (by rw [hq]; rfl)) hno
  simp only [letRoom, Bool.and_eq_true, decide_eq_true_eq] at hroom
  obtain ⟨hr1, hr2⟩ := hroom
  obtain ⟨hg, hnV⟩ := gd_lbr hwf h1 h4
  have hin : s.a - 1 < Area.nSlots := by have g1 := h.a; have g2 := h.sb; dsimp only at g1 g2; omega
  have hab := h.a; dsimp only at hab
  have hbt := placeLo_nx hPr
  refine Goes.run (lbrM_at v σ) (Goes.pure ?_)
  have fin : ∀ {A₁ : Area}, Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ.store A₁ →
      SlotR (GdL w.d) (LvE q.env) σ.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (v'.instantiateList V) →
      Lk w q (letStep .disp { s with c := s.c - 1 } A₁ (σ.store.lbr s.t) b).1 (letStep .disp { s with c := s.c - 1 } A₁ (σ.store.lbr s.t) b).2 σ :=
    fun k hs => letStep_lk h (.inl ⟨rfl, rfl⟩) hPr h7 hdb (LvR.refl _) hg hnV h5 h6 hr1 k hs
  split
  · rename_i h0
    have hg0 := gd0_of_lbr (d := w.d) hwf hdv h4.letE.1.1.scope h0
    obtain ⟨p1, p2⟩ := pushNode (env := q.env) (d := w.d) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) hwf h.wf hin hdv hg0 (placeLo s.mode)
    refine fin (Kp.pred (by omega) p2) ?_
    rw [hg0.closed]; exact p1
  · obtain ⟨p1, p2⟩ := pushRec (lo := s.sb) (bt := placeLo s.mode) hwf h.wf hr2 hin (by omega) hdv ((noSat_iff hwf hdv).mpr h4.letE.1.2) (LvR.refl v') h4.letE.1 h5 h.e hbt
      (placeLo s.mode)
    exact fin (Kp.pred (by omega) p2) p1

theorem llet_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {t₁ v b : Handle} (h : Lk w q .ldisp s σ)
    (hv : σ.store.viewE? s.t = some (.letE t₁ v b)) : Goes w q σ (rLlet w s v b) := by
  subst hqP; subst hqE
  have hd := h.ldisp
  have hwf := h.kok.wf
  have hh := lconv_goes hF rfl rfl h
  replace h := h.pay hd
  replace hd := hd.pay
  obtain ⟨hl, X, ⟨T, ⟨T', V, As⟩, h1, h2, h3, h4, h5, h6, h7⟩, hPr⟩ := hd
  dsimp only at h3 h4 h5 h6 h7
  unfold rLlet
  refine Goes.run (lbrM_at s.t σ) (Goes.ite (fun _ => hh) fun hno => ?_)
  obtain ⟨T₁, v', B, hdv, hdb, rfl⟩ := letE_parts hv h1
  obtain ⟨T₂, v₂, B₂, rfl, hLv, hLB⟩ := h3.letE
  have hroom : letRoom s (σ.store.lbr s.t) = true := by
    cases hq : letRoom s (σ.store.lbr s.t) with
    | true => rfl
    | false => exact absurd (.inl (by rw [hq]; rfl)) hno
  simp only [letRoom, Bool.and_eq_true, decide_eq_true_eq] at hroom
  obtain ⟨hr1, hr2⟩ := hroom
  have hbd := (lbr_spec hwf h1).2 h2
  have hg : GdL w.d (σ.store.lbr s.t) (.letE T₂ v₂ B₂) := h3.gd h4 (by rw [hbd]; exact Nat.le_refl _)
  have hnV : σ.store.lbr s.t ≤ V.length := by rw [hbd, ← (relOK_link q.env w.d).range h3]; exact bounded_iff.mp h4.1.bound
  have hin : s.a - 1 < Area.nSlots := by have g1 := h.a; have g2 := h.sb; dsimp only at g1 g2; omega
  have hab := h.a; dsimp only at hab
  have hbt := placeLo_nx hPr
  refine Goes.run (hasLPM_run v σ) (Goes.run (lbrM_at v σ) (Goes.pure ?_))
  have fin : ∀ {A₁ : Area}, Kp q.env w.d σ.store s.A s.a (placeLo s.mode) σ.store A₁ →
      SlotR (GdL w.d) (LvE q.env) σ.store A₁ s.sb (placeLo s.mode) A₁.nx (s.a - 1) (v₂.instantiateList V) →
      Lk w q (letStep .ldisp { s with c := s.c - 1 } A₁ (σ.store.lbr s.t) b).1 (letStep .ldisp { s with c := s.c - 1 } A₁ (σ.store.lbr s.t) b).2 σ :=
    fun k hs => letStep_lk h hl hPr h7 hdb hLB hg hnV h5 h6 hr1 k hs
  split
  · rename_i h0
    obtain ⟨hp, h0⟩ := h0
    obtain rfl := hLv.noLP hwf hdv (by simpa using hp)
    have hg0 := gd0_of_lbr (d := w.d) hwf hdv h4.letE.1.1.scope h0
    obtain ⟨p1, p2⟩ := pushNode (env := q.env) (d := w.d) (lo := s.sb) (bt := placeLo s.mode) (hi := s.A.nx) hwf h.wf hin hdv hg0 (placeLo s.mode)
    refine fin (Kp.pred (by omega) p2) ?_
    rw [hg0.closed]; exact p1
  · have hsv : σ.store.lbr v < satLbr := (noSat_iff hwf hdv).mpr (hLv.noSat.mp h4.letE.1.2)
    have hLv' : LvR σ.store q.env (if σ.store.hasLP v = true then s.L else 0) v' v₂ := by
      split
      · exact hLv
      · rename_i hp
        rw [hLv.noLP hwf hdv (by simpa using hp)]; exact LvR.refl _
    obtain ⟨p1, p2⟩ := pushRec (lo := s.sb) (bt := placeLo s.mode) hwf h.wf hr2 hin (by omega) hdv hsv hLv' h4.letE.1 h5 h.e hbt (placeLo s.mode)
    exact fin (Kp.pred (by omega) p2) p1

end ConLecheX86.Link.Head
