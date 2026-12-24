module

public import ConLecheX86.F2.Models.Head.ZeroTwin
public import ConLecheX86.F2.Models.Head.Keeps

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

/-- The answers of a routine that works on the area, over two areas. -/
def QR (st : Store) (E O : Nat → Prop) (q q' : Handle × Area) (_ : RState) : Prop := q'.1 = q.1 ∧ Sim st E O q.2 q'.2

/-- **What is asked of the two routines that work on the area**, beside `FnsOK`: over areas that cannot be told apart they answer alike. -/
structure FnsZero (P : WmP) : Prop where
  force : ∀ {st : Store} {E O : Nat → Prop} {A₁ A₂ : Area} {i lo bt hi : Nat} {σ : RState}, st.Ext σ.store → σ.store.WF → A₁.Wf →
    Sl P.fe σ.store A₁ lo bt hi i → Sim st E O A₁ A₂ → E i → RR (QR st E O) (P.C.force A₁ i) (P.C.force A₂ i) σ
  inst : ∀ {st : Store} {E O : Nat → Prop} {A₁ A₂ : Area} {t : Handle} {e lo bt hi : Nat} {σ : RState}, st.Ext σ.store → σ.store.WF → A₁.Wf →
    Hd P.fe σ.store A₁ lo bt hi 0 t e → Sim st E O A₁ A₂ → (st.decodeE t).isSome → Cov st E t e → RR (QR st E O) (P.C.inst A₁ t e) (P.C.inst A₂ t e) σ

section Steps

variable {P : WmP} {s : MS} {A₂ : Area} {σ : RState} {E O : Nat → Prop} {L : Handle} {l : Lab}

/-- An answer at the store where the step began, or later. -/
theorem NR.tw {st : Store} {E' O' : Nat → Prop} {A₂' : Area} {l' : Lab} {s' : MS} {σ₀ σ' : RState} (hx : σ₀.store.Ext σ'.store → st.Ext σ'.store)
    (h : Sim st E' O' s'.A A₂') (ha : ∀ i, s'.a ≤ i → i < s'.sb → E' i) (hf : FrE s'.A E' s'.mode)
    (hh : l'.hd = true → (st.decodeE s'.t).isSome ∧ Cov st E' s'.t s'.e) (hl : l' ≠ .round) : NR σ₀.store (l', s') (l', { s' with A := A₂' }) σ' :=
  NR.of ⟨h, ha, hf, hh⟩ hl hx

/-- The frames after writes above the last one's place. -/
theorem fr_keep {A' : Area} {E' : Nat → Prop} (hb : Base P σ.store s) (h : FrE s.A E s.mode)
    (hw : ∀ o k, s.A.Made o → k < 4 → A'.r o k = s.A.r o k) (hE : ∀ i, E i → E' i) : FrE A' E' s.mode := by
  have hp := hb.fr.place
  exact h.keep hb.fr (fun o k h1 h2 h3 h4 => hw o k ⟨h1, by have := hb.wf.al; omega, h2⟩ h4) (Nat.le_refl _) hE

theorem fr_same {A' : Area} {E' : Nat → Prop} (hb : Base P σ.store s) (h : FrE s.A E s.mode) (hrc : A'.rc = s.A.rc) (hE : ∀ i, E i → E' i) : FrE A' E' s.mode :=
  fr_keep hb h (fun _ _ _ _ => by unfold Area.r; rw [hrc]) hE

theorem Cov.le {st : Store} {t f : Handle} {e : Nat} (h : Cov st E t e) (hl : st.lbr f ≤ st.lbr t) : Cov st E f e := fun j hj => h j (Nat.lt_of_lt_of_le hj hl)

theorem Cov.closed {st : Store} {t : Handle} {e : Nat} (h0 : st.lbr t = 0) : Cov st E t e := fun j hj => by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)

/-- The parts of an application. -/
theorem app_parts {st : Store} (hwf : st.WF) {t f x : Handle} (hd : (st.decodeE t).isSome) (hv : st.viewE? t = some (.app f x)) :
    ((st.decodeE f).isSome ∧ st.lbr f ≤ st.lbr t) ∧ (st.decodeE x).isSome ∧ st.lbr x ≤ st.lbr t := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨-, -, F, X, hF, hX, -⟩ := dE_app hv hT
  have := lbr_app hwf hv
  exact ⟨⟨by rw [hF]; rfl, by omega⟩, by rw [hX]; rfl, by omega⟩

/-- A push: the slot below the arguments. -/
theorem args_push {k : Nat} (h : ∀ i, s.a ≤ i → i < s.sb → E i) (hk : k = s.a - 1) : ∀ i, s.a - 1 ≤ i → i < s.sb → E i ∨ i = k := fun i h1 h2 => by
  by_cases e : i = k
  · exact .inr e
  · exact .inl (h i (by omega) h2)

theorem clo_bounds {st : Store} (hwf : st.WF) {v : Handle} (h : Clo st v) : v ≠ 0 ∧ v < 2 ^ 32 := by
  obtain ⟨T, hT, -⟩ := h.dec
  exact dec_bounds hwf hT

theorem copyDown_rc : ∀ (n : Nat) (A : Area) (i j : Nat), (A.copyDown i j n).rc = A.rc
  | 0, _, _, _ => rfl
  | n + 1, A, i, j => copyDown_rc n (A.copy (i - 1) (j - 1)) (i - 1) (j - 1)

theorem copyUp_rc : ∀ (n : Nat) (A : Area) (i j : Nat), (A.copyUp i j n).rc = A.rc
  | 0, _, _, _ => rfl
  | n + 1, A, i, j => copyUp_rc n (A.copy i j) (i + 1) (j + 1)

/-- The records' words are the same. -/
theorem FrE.words {A A' : Area} {E E' : Nat → Prop} {mode : Nat} (h : FrE A E mode) (hw : ∀ o k, A'.r o k = A.r o k) (hE : ∀ i, E i → E' i) : FrE A' E' mode := by
  induction h with
  | none h => exact .none h
  | @frame o h1 h2 _ ih =>
    have e0 : A'.fMode o = A.fMode o := hw o 0
    refine .frame h1 (fun i hi hi' => hE i (h2 i ?_ ?_)) (by rw [e0]; exact ih)
    · unfold Area.fA at hi ⊢; rw [← hw]; exact hi
    · unfold Area.fSB at hi' ⊢; rw [← hw]; exact hi'

theorem z_app (hF : FnsOK P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) {f x : Handle} (hv : σ.store.viewE? s.t = some (.app f x))
    (tw : Tw σ.store E O .disp s A₂) : RR (NR σ.store) (rApp P s f x) (rApp P { s with A := A₂ } f x) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd rfl
  obtain ⟨⟨f1, f2⟩, x1, x2⟩ := app_parts hwf hd hv
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp x1
  obtain ⟨x3, x4⟩ := dec_bounds hwf hX
  unfold rApp
  refine .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))) (fun ha => ?_)
  have ha' : s.a ≠ 0 := ha
  have hb : s.a - 1 < Area.nSlots := by omega
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  refine .ite (fun _ => .pure (NR.tw id (tw.sim.setH hb x3 x4) (args_push tw.args rfl) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl)
    (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))) (fun hx0 => .same fun v σ₂ h2 => ?_)
  obtain ⟨hvx, rfl⟩ := Red.readS_ok.mp h2
  split
  · rename_i j
    have hj : j < σ₂.store.lbr x := by rw [lbr_bvar hwf hvx (Nat.lt_of_le_of_lt x2 h.hd.sat)]; exact Nat.lt_succ_self _
    exact .pure (NR.tw id (tw.sim.copy hb (hc.le x2 j hj)) (args_push tw.args rfl) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl)
      (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))
  · have hr := tw.sim.room
    refine .ite' (by rw [hr]) (fun hr => .pure (NR.tw id (tw.sim.push hr hb x1 x4 g3 (hc.le x2)) (args_push tw.args rfl)
      (fr_keep (s := s) h.base tw.fr (fun o k ho hk => Area.rec4_old tw.sim.wf₁ ho hk) fun _ => .inl)
      (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))) (fun hr => ?_)
    refine .bind (hZ.inst (Store.Ext.refl _) hwf h.base.wf (h.hd.part hX x2).zero tw.sim x1 (hc.le x2)) fun q q' σ₁ h1 hq => ?_
    obtain ⟨hB, hcl⟩ := inst_head hF h1 hwf h.base.wf (h.hd.part hX x2)
    obtain ⟨v1, v2⟩ := clo_bounds hB.wf hcl
    obtain ⟨v, A⟩ := q
    obtain ⟨v', A'⟩ := q'
    obtain ⟨hq1, hq2⟩ := hq
    dsimp only at hq1 hq2 v1 v2 hB
    subst hq1
    exact .pure (NR.tw id (hq2.setH hb v1 v2) (args_push tw.args rfl) (tw.fr.keep h.base.fr hB.low (Nat.le_refl _) fun _ => .inl)
      (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))

/-! ## The levels' arms and a variable -/

theorem lv_step (hF : FnsOK P) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {A : Area} {lo bt hi e : Nat} {t v : Handle} {σ₁ : RState}
    (h : Hd P.fe σ.store A lo bt hi L t e) (hL : L ≠ 0) (h1 : P.C.lv t L σ = .ok (v, σ₁)) :
    σ₁.store.WF ∧ σ.store.Ext σ₁.store ∧ (σ₁.store.decodeE v).isSome ∧ σ₁.store.lbr v ≤ σ.store.lbr t := by
  obtain ⟨T, T', d1, d2⟩ := h.dec
  obtain ⟨w1, w2, -, w3⟩ := hF.lv h1 hwf hT d1 h.sat hL d2
  exact ⟨w1, w2, by rw [w3]; rfl, (FnsFall.of_laws hF.force hF.lv).lv h1 hwf hT d1 h.sat hL d2⟩

theorem z_lconv (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hl : l.hd = true)
    (tw : Tw σ.store E O l s A₂) : RR (NR σ.store) (rLconv P s) (rLconv P { s with A := A₂ }) σ := by
  unfold rLconv
  refine .same fun v σ₁ h1 => ?_
  obtain ⟨-, w2, w3, w4⟩ := lv_step hF hwf hT h.hd hL h1
  exact .pure (NR.tw (fun _ => Store.Ext.refl _) (tw.sim.ext w2) tw.args tw.fr (fun _ => ⟨w3, fun j hj => (tw.hd hl).2 j (Nat.lt_of_lt_of_le hj w4)⟩) (nomatch ·))

theorem z_lapp (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {f x : Handle}
    (hv : σ.store.viewE? s.t = some (.app f x)) (tw : Tw σ.store E O .ldisp s A₂) : RR (NR σ.store) (rLapp P s f x) (rLapp P { s with A := A₂ } f x) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd rfl
  obtain ⟨⟨f1, f2⟩, x1, x2⟩ := app_parts hwf hd hv
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp x1
  obtain ⟨x3, x4⟩ := dec_bounds hwf hX
  have hcv := z_lconv hF h hL hwf hT rfl tw
  unfold rLapp
  refine .ite (fun _ => hcv) (fun ha => ?_)
  have ha' : s.a ≠ 0 := ha
  have hb : s.a - 1 < Area.nSlots := by omega
  have push : ∀ L', RR (NR σ.store) (if s.A.room = true then
      pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L').setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) else rLconv P s : RM Next)
      (if A₂.room = true then
      pure (Lab.ldisp, { s with A := (A₂.newRec x s.e L').setRec (s.a - 1) A₂.nx, a := s.a - 1, t := f }) else rLconv P { s with A := A₂ } : RM Next) σ := fun L' =>
    .ite' (by rw [tw.sim.room]) (fun hr => .pure (NR.tw id (tw.sim.push hr hb x1 x4 g3 (hc.le x2)) (args_push tw.args rfl)
      (fr_keep (s := s) h.base tw.fr (fun o k ho hk => Area.rec4_old tw.sim.wf₁ ho hk) fun _ => .inl)
      (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))) (fun _ => hcv)
  dsimp only
  refine .same fun b σ₁ h1 => ?_
  obtain rfl : σ₁ = σ := by cases h1; rfl
  refine .ite (fun _ => push _) (fun _ => .same fun n σ₂ h2 => ?_)
  obtain ⟨rfl, rfl⟩ := lbrM_inv h2
  refine .ite (fun _ => .pure (NR.tw id (tw.sim.setH hb x3 x4) (args_push tw.args rfl) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl)
    (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))) (fun _ => .same fun v σ₃ h3 => ?_)
  obtain ⟨hvx, rfl⟩ := Red.readS_ok.mp h3
  split
  · rename_i j
    have hj : j < σ₃.store.lbr x := by rw [lbr_bvar hwf hvx (Nat.lt_of_le_of_lt x2 h.hd.sat)]; exact Nat.lt_succ_self _
    exact .pure (NR.tw id (tw.sim.copy hb (hc.le x2 j hj)) (args_push tw.args rfl) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl)
      (fun _ => ⟨f1, (hc.le f2).mono fun _ => .inl⟩) (nomatch ·))
  · exact push _

theorem z_bvar (h : StR P σ.store L s) (hwf : σ.store.WF) {j : Nat} (hv : σ.store.viewE? s.t = some (.bvar j)) (hl : l.hd = true)
    (tw : Tw σ.store E O l s A₂) : RR (NR σ.store) (rBvar s j) (rBvar { s with A := A₂ } j) σ := by
  obtain ⟨hd, hc⟩ := tw.hd hl
  have hj : j < σ.store.lbr s.t := by rw [lbr_bvar hwf hv h.hd.sat]; exact Nat.lt_succ_self _
  have hi : E (s.e - 1 - j) := hc j hj
  have e1 := tw.sim.hEq hi
  obtain ⟨X, hs⟩ := h.hd.sl j hj
  unfold rBvar
  dsimp only
  rw [e1]
  refine .ite (fun h0 => ?_) (fun h0 => ?_)
  · cases hs with
    | node _ _ d1 d2 => exact .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => ⟨by rw [d1]; rfl, .closed (Clo.ofDec hwf d1 d2).lbr⟩) (nomatch ·))
    | rcd _ g _ _ _ => exact absurd g h0
  have h0 : s.A.h (s.e - 1 - j) = 0 := Decidable.not_not.mp h0
  have ho : O (s.A.p (s.e - 1 - j)) := ((tw.sim.slot hi).2.2 h0).2
  obtain ⟨r1, r2, r3, r4⟩ := tw.sim.recEq ho
  rw [tw.sim.pEq hi h0, r1, r2, r3, r4]
  refine .ite (fun h2 => ?_) (fun _ => ?_)
  · cases hs with
    | node _ g _ _ => exact absurd h0 g
    | rcd _ _ _ _ hR =>
      have hg := hR.good (relOK_safe P.fe).inst
      cases hR with
      | mk _ _ _ _ _ _ _ d1 =>
        exact .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => ⟨by rw [d1 h2]; rfl, .closed (Clo.ofDec hwf (d1 h2) hg).lbr⟩) (nomatch ·))
  · exact .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => (tw.sim.place ho).2) (nomatch ·)))
      (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => (tw.sim.place ho).2) (nomatch ·)))

/-! ## Lambdas and a let -/

theorem z_lamStep {next : Lab} {no full : MS → RM Next} (h : StR P σ.store L s) (hwf : σ.store.WF) (hl : l.hd = true) (hn : next ≠ .round)
    (tw : Tw σ.store E O l s A₂) (hno : RR (NR σ.store) (no s) (no { s with A := A₂ }) σ)
    (hfull : ∀ {A A' : Area} {t : Handle} {e : Nat} {E' : Nat → Prop}, σ.store.lbr t < satLbr →
      Tw σ.store E' O .hand { s with A := A, t := t, e := e, a := e } A' →
      RR (NR σ.store) (full { s with A := A, t := t, e := e, a := e }) (full { s with A := A', t := t, e := e, a := e }) σ) :
    RR (NR σ.store) (lamStep next s no full) (lamStep next { s with A := A₂ } no full) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd hl
  unfold lamStep
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  refine .ite (fun _ => hno) (fun hle => ?_)
  have hle : σ₁.store.lbr s.t ≤ s.a := by
    by_cases h0 : σ₁.store.lbr s.t = 0
    · omega
    · exact Nat.le_of_not_lt fun h' => hle ⟨h0, h'⟩
  have s1 := tw.sim.copyDown (σ₁.store.lbr s.t) hle (Nat.le_trans g1 g2) hc
  dsimp only
  refine .same fun q σ₂ h2 => ?_
  obtain ⟨t', e'⟩ := q
  obtain ⟨rfl, k1, k2, k3, k4, k5⟩ := peelTo_ok hwf h2 hd h.hd.sat
  dsimp only
  have k2 : e' ≤ s.sb := by omega
  have hc' : Cov σ₁.store (fun k => E k ∨ s.a - σ₁.store.lbr s.t ≤ k ∧ k < s.a) t' e' := fun j hj => by
    by_cases h' : s.a ≤ e' - 1 - j
    · exact .inl (tw.args _ h' (by omega))
    · exact .inr (by omega)
  have f1 := fr_same (A' := s.A.copyDown s.a s.e (σ₁.store.lbr s.t)) h.base tw.fr (copyDown_rc _ _ _ _) (fun i (hi : E i) => Or.inl (b := s.a - σ₁.store.lbr s.t ≤ i ∧ i < s.a) hi)
  refine .ite (fun _ => .pure (NR.tw id s1 (fun i i1 i2 => absurd (Nat.lt_of_le_of_lt i1 i2) (Nat.lt_irrefl _)) f1 (fun _ => ⟨k3, hc'⟩) hn))
    (fun _ => .ite (fun _ => ?_) (fun hr => .pure ?_))
  · exact hfull k4 ⟨s1, fun i i1 i2 => .inl (tw.args i (Nat.le_trans k1 i1) i2), f1, fun _ => ⟨k3, hc'⟩⟩
  · have s2 := s1.copyDown (i := s.a - σ₁.store.lbr s.t) (j := s.sb) (s.sb - e') (by omega) (by omega) (fun m hm => .inl (tw.args _ (by omega) (by omega)))
    refine NR.tw id s2 (fun i (i1 : s.a - σ₁.store.lbr s.t - (s.sb - e') ≤ i) (i2 : i < s.a - σ₁.store.lbr s.t) => .inr ⟨i1, i2⟩) ?_ (fun _ => ⟨k3, hc'.mono fun _ => .inl⟩) hn
    exact fr_same (s := s) h.base tw.fr ((copyDown_rc _ _ _ _).trans (copyDown_rc _ _ _ _)) (fun i hi => .inl (.inl hi))

theorem Tw.count {st : Store} {c : Nat} (tw : Tw st E O l s A₂) : Tw st E O l { s with c := c } A₂ := ⟨tw.sim, tw.args, tw.fr, tw.hd⟩

theorem z_lam (h : StR P σ.store 0 s) (hwf : σ.store.WF) (tw : Tw σ.store E O .disp s A₂) : RR (NR σ.store) (rLam s) (rLam { s with A := A₂ }) σ := by
  unfold rLam
  refine .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·)))
    (fun _ => .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))) (fun _ => ?_))
  exact z_lamStep (s := { s with c := s.c - 1 }) (h.count (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u) hwf rfl (nomatch ·) tw.count
    (.pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·)))
    (fun _ tw' => .pure (NR.tw id tw'.sim tw'.args tw'.fr (fun _ => tw'.hd rfl) (nomatch ·)))

theorem z_llam (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (tw : Tw σ.store E O .ldisp s A₂) :
    RR (NR σ.store) (rLlam P s) (rLlam P { s with A := A₂ }) σ := by
  have hcv := z_lconv hF h hL hwf hT rfl tw
  have h' : StR P σ.store s.L { s with c := s.c - 1 } := h.count (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  unfold rLlam
  refine .ite (fun _ => hcv) (fun _ => .ite (fun _ => hcv) (fun _ => ?_))
  refine z_lamStep (s := { s with c := s.c - 1 }) h' hwf rfl (nomatch ·) tw.count (z_lconv hF h' hL hwf hT rfl tw.count) (fun {A A' t e E'} hs tw' => ?_)
  refine .same fun v σ₁ h1 => ?_
  obtain ⟨T, T', -, d2⟩ := h.hd.dec
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp (tw'.hd rfl).1
  obtain ⟨B', hB'⟩ := lvS_any d2 B
  have h1 : P.C.lv t s.L σ = .ok (v, σ₁) := h1
  obtain ⟨-, w2, -, w3⟩ := hF.lv h1 hwf hT hB hs hL hB'
  have w4 := (FnsFall.of_laws hF.force hF.lv).lv h1 hwf hT hB hs hL hB'
  exact .pure (NR.tw (fun _ => Store.Ext.refl _) (tw'.sim.ext w2) tw'.args tw'.fr
    (fun _ => ⟨by rw [w3]; rfl, fun j hj => (tw'.hd rfl).2 j (Nat.lt_of_lt_of_le hj w4)⟩) (nomatch ·))

/-- A let behind its tests. -/
theorem z_letStep {next : Lab} {A₁' A₂' : Area} {O' : Nat → Prop} {b : Handle} (h : StR P σ.store L s) (hl : l.hd = true) (hn : next ≠ .round)
    (tw : Tw σ.store E O l s A₂) (hroom : letRoom s (σ.store.lbr s.t) = true) (s0 : Sim σ.store (fun i => E i ∨ i = s.a - 1) O' A₁' A₂')
    (hf : FrE A₁' (fun i => E i ∨ i = s.a - 1) s.mode) (hb : (σ.store.decodeE b).isSome) (hb' : σ.store.lbr b ≤ σ.store.lbr s.t + 1) {σ' : RState} :
    NR σ.store (letStep next s A₁' (σ.store.lbr s.t) b) (letStep next { s with A := A₂ } A₂' (σ.store.lbr s.t) b) σ' := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd hl
  have hr : s.sb - s.a + 1 + σ.store.lbr s.t ≤ s.a := by
    unfold letRoom at hroom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
    exact hroom.1
  have s1 := s0.copyDown (i := s.a - 1) (j := s.e) (σ.store.lbr s.t) (by omega) (by omega) (fun m hm => .inl (hc m hm))
  have s2 := s1.copyDown (i := s.a - 1 - σ.store.lbr s.t) (j := s.sb) (s.sb - s.a) (by omega) (by omega) (fun m hm => .inl (.inl (tw.args _ (by omega) (by omega))))
  refine NR.tw id s2 (fun i i1 i2 => .inr ⟨i1, i2⟩) ?_ (fun _ => ⟨hb, fun j hj => ?_⟩) hn
  · have e : ∀ o k, ((A₁'.copyDown (s.a - 1) s.e (σ.store.lbr s.t)).copyDown (s.a - 1 - σ.store.lbr s.t) s.sb (s.sb - s.a)).r o k = A₁'.r o k := fun o k => by
      unfold Area.r; rw [copyDown_rc, copyDown_rc]
    exact hf.words e (fun _ hi => .inl (.inl hi))
  · have hj : j < σ.store.lbr b := hj
    show ((E (s.a - 1 - j) ∨ s.a - 1 - j = s.a - 1) ∨ _) ∨ _
    by_cases h0 : j = 0
    · exact .inl (.inl (.inr (by omega)))
    · have h2 : s.a - 1 - σ.store.lbr s.t ≤ s.a - 1 - j ∧ s.a - 1 - j < s.a - 1 := by omega
      exact .inl (.inr h2)

theorem z_let (h : StR P σ.store 0 s) (hwf : σ.store.WF) {ty v b : Handle} (hv : σ.store.viewE? s.t = some (.letE ty v b)) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rLet s v b) (rLet { s with A := A₂ } v b) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd rfl
  obtain ⟨⟨b1, b2, b3⟩, v1, v2⟩ := let_parts hwf hd hv h.hd.sat
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp v1
  obtain ⟨v3, v4⟩ := dec_bounds hwf hX
  unfold rLet
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  have er : letRoom { s with A := A₂ } (σ₁.store.lbr s.t) = letRoom s (σ₁.store.lbr s.t) := by unfold letRoom; rw [tw.sim.room]
  rw [er]
  refine .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))) (fun hr => ?_)
  have hr1 : letRoom s (σ₁.store.lbr s.t) = true := by
    cases h' : letRoom s (σ₁.store.lbr s.t)
    · exact absurd (.inl (by rw [h']; rfl)) hr
    · rfl
  have hr2 : s.sb - s.a + 1 + σ₁.store.lbr s.t ≤ s.a ∧ s.A.room = true := by
    have h' := hr1
    unfold letRoom at h'
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h'
  have hb : s.a - 1 < Area.nSlots := by omega
  dsimp only
  refine .same fun n σ₂ h2 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h2
  have h' : StR P σ₂.store 0 { s with c := s.c - 1 } := h.count (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  by_cases h0 : σ₂.store.lbr v = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact .pure (z_letStep (l := .disp) (next := .disp) h' rfl (nomatch ·) tw.count hr1 (tw.sim.setH hb v3 v4) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl) b1 b3)
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact .pure (z_letStep (l := .disp) (next := .disp) h' rfl (nomatch ·) tw.count hr1 (tw.sim.push hr2.2 hb v1 v4 g3 (hc.le v2))
      (fr_keep (s := s) h.base tw.fr (fun o k ho hk => Area.rec4_old tw.sim.wf₁ ho hk) fun _ => .inl) b1 b3)

theorem z_llet (hF : FnsOK P) (h : StR P σ.store s.L s) (hL : s.L ≠ 0) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {ty v b : Handle}
    (hv : σ.store.viewE? s.t = some (.letE ty v b)) (tw : Tw σ.store E O .ldisp s A₂) : RR (NR σ.store) (rLlet P s v b) (rLlet P { s with A := A₂ } v b) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  obtain ⟨hd, hc⟩ := tw.hd rfl
  obtain ⟨⟨b1, b2, b3⟩, v1, v2⟩ := let_parts hwf hd hv h.hd.sat
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp v1
  obtain ⟨v3, v4⟩ := dec_bounds hwf hX
  have hcv := z_lconv hF h hL hwf hT rfl tw
  unfold rLlet
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  have er : letRoom { s with A := A₂ } (σ₁.store.lbr s.t) = letRoom s (σ₁.store.lbr s.t) := by unfold letRoom; rw [tw.sim.room]
  rw [er]
  refine .ite (fun _ => hcv) (fun hr => ?_)
  have hr1 : letRoom s (σ₁.store.lbr s.t) = true := by
    cases h' : letRoom s (σ₁.store.lbr s.t)
    · exact absurd (.inl (by rw [h']; rfl)) hr
    · rfl
  have hr2 : s.sb - s.a + 1 + σ₁.store.lbr s.t ≤ s.a ∧ s.A.room = true := by
    have h' := hr1
    unfold letRoom at h'
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h'
  have hb : s.a - 1 < Area.nSlots := by omega
  dsimp only
  refine .same fun lp σ₂ h2 => ?_
  obtain rfl : σ₂ = σ₁ := by cases h2; rfl
  refine .same fun n σ₃ h3 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h3
  have h' : StR P σ₃.store s.L { s with c := s.c - 1 } := h.count (Nat.le_trans (Nat.sub_le _ _) h.base.c) h.base.u
  by_cases h0 : (!lp) = true ∧ σ₃.store.lbr v = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact .pure (z_letStep (l := .ldisp) (next := .ldisp) h' rfl (nomatch ·) tw.count hr1 (tw.sim.setH hb v3 v4) (fr_same (s := s) h.base tw.fr rfl fun _ => .inl) b1 b3)
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact .pure (z_letStep (l := .ldisp) (next := .ldisp) h' rfl (nomatch ·) tw.count hr1 (tw.sim.push hr2.2 hb v1 v4 g3 (hc.le v2))
      (fr_keep (s := s) h.base tw.fr (fun o k ho hk => Area.rec4_old tw.sim.wf₁ ho hk) fun _ => .inl) b1 b3)

/-! ## A constant -/

/-- An answer whose head may be a new node. -/
theorem NR.tw2 {st st₀ : Store} {E' O' : Nat → Prop} {A₂' : Area} {l' : Lab} {s' : MS} {σ' : RState} (hx : st₀.Ext σ'.store → st.Ext σ'.store)
    (h : Sim st E' O' s'.A A₂') (ha : ∀ i, s'.a ≤ i → i < s'.sb → E' i) (hf : FrE s'.A E' s'.mode)
    (hh : l'.hd = true → (σ'.store.decodeE s'.t).isSome → σ'.store.lbr s'.t = 0 ∨ ((st.decodeE s'.t).isSome ∧ Cov st E' s'.t s'.e)) (hl : l' ≠ .round) :
    NR st₀ (l', s') (l', { s' with A := A₂' }) σ' := by
  intro h0 hlive
  refine ⟨A₂', rfl, Tw.twin ⟨h.ext (hx h0), ha, hf, fun hd => ?_⟩ hl⟩
  rcases hh hd hlive with e | ⟨e1, e2⟩
  · exact ⟨hlive, .closed e⟩
  · exact ⟨isSome_ext (hx h0) e1, e2.ext (hx h0) e1⟩

theorem Tw.to {st : Store} {l' : Lab} (tw : Tw st E O l s A₂) (hl : l.hd = true) : Tw st E O l' s A₂ := ⟨tw.sim, tw.args, tw.fr, fun _ => tw.hd hl⟩

/-- A slot built in both areas. -/
theorem force_both (hF : FnsOK P) (hZ : FnsZero P) (hwf : σ.store.WF) {A : Area} {lo bt hi i : Nat} (hw : A.Wf) (hsl : Sl P.fe σ.store A lo bt hi i) {st : Store}
    (hst : st.Ext σ.store) (hs : Sim st E O A A₂) (hE : E i) :
    RR (fun q q' σ₁ => q'.1 = q.1 ∧ Sim st E O q.2 q'.2 ∧ Built GdS (LvS P.fe) bt A σ q.2 σ₁ ∧ Clo σ₁.store q.1) (P.C.force A i) (P.C.force A₂ i) σ :=
  (hZ.force hst hwf hw hsl hs hE).mono fun _ _ _ hr hq => ⟨hq.1, hq.2, force_slot hF hr hwf hw hsl⟩

theorem z_nat (hF : FnsOK P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (ht0 : σ.store.lbr s.t = 0) {q : Nat} (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rNat P s q) (rNat P { s with A := A₂ } q) σ := by
  have out : ∀ {l' : Lab}, l' ≠ .round → RR (NR σ.store) (pure (l', s) : RM Next) (pure (l', { s with A := A₂ })) σ := fun hl =>
    .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) hl)
  unfold rNat
  refine .ite (fun _ => out (nomatch ·)) (fun hk2 => .ite (fun _ => out (nomatch ·)) (fun h2 => .ite (fun _ => out (nomatch ·)) (fun _ => .ite (fun _ => out (nomatch ·)) (fun hm0 => ?_))))
  have hk2 : ¬ 2 < s.sb - s.a := hk2
  have hm0 : s.mode = 0 := Decidable.not_not.mp hm0
  have hle := h.base.a
  have h2 : ¬ s.sb - s.a < 2 := h2
  refine .bind (force_both hF hZ hwf h.base.wf (h.as.sl s.a (Nat.le_refl _) (by omega)) (Store.Ext.refl _) tw.sim (tw.args _ (Nat.le_refl _) (by omega))) fun q q' σ₁ h1 hq => ?_
  obtain ⟨x, A1⟩ := q
  obtain ⟨x', A1'⟩ := q'
  obtain ⟨e1, s1, B1, hc1⟩ := hq
  dsimp only at e1 s1 B1 hc1 ⊢
  subst e1
  have x1 := (B1.keep 0).ext
  refine .bind (force_both hF hZ B1.wf B1.awf ((h.as.sl (s.a + 1) (by omega) (by omega)).moves (Moves.built B1) (Nat.zero_le _) (Nat.zero_le _)) x1 s1
    (tw.args _ (by omega) (by omega))) fun q q' σ₂ h2 hq => ?_
  obtain ⟨y, A2⟩ := q
  obtain ⟨y', A2'⟩ := q'
  obtain ⟨e2, s2, B2, hc2⟩ := hq
  dsimp only at e2 s2 B2 hc2 ⊢
  subst e2
  have fr2 : FrE A2 E s.mode := tw.fr.keep h.base.fr (fun o k g1 g2 g3 g4 => (B2.low o k g1 g2 g3 g4).trans (B1.low o k g1 g2 g3 g4)) (Nat.le_refl _) fun _ hi => hi
  refine .same fun _ _ _ => .same fun o σ₃ h3 => .same fun _ _ _ => ?_
  cases o with
  | none =>
    obtain ⟨X, hX, -⟩ := hc1.dec
    obtain ⟨Y, hY, -⟩ := hc2.dec
    have hsb := h.base.sb
    have hs0 := ((Sim.start (st := σ.store) s2.wf₁.hp s2.wf₁.rc s2.wf₂.hp s2.wf₂.rc).setH (k := s.a) (by omega) (dec_bounds B1.wf hX).1 (dec_bounds B1.wf hX).2).setH
      (k := s.a + 1) (by omega) (dec_bounds B2.wf hY).1 (dec_bounds B2.wf hY).2
    refine .pure (NR.tw (s' := { s with A := s.twoArgs A2 x' y' }) id hs0 (fun i g1 g2 => ?_) (.none (show s.mode ≤ 1 by omega))
      (fun _ => ⟨(tw.hd rfl).1, .closed ht0⟩) (nomatch ·))
    have g1' : s.a ≤ i := g1
    have g2' : i < s.sb := g2
    rcases (show i = s.a ∨ i = s.a + 1 by omega) with e | e
    · exact .inl (.inr e)
    · exact .inr e
  | some v =>
    exact .same fun b σ₄ h4 => .ite (fun _ => .pure (NR.tw id s2 tw.args fr2 (nomatch ·) (nomatch ·))) (fun _ => .pure (NR.tw id s2 tw.args fr2 (nomatch ·) (nomatch ·)))

/-! ### The states met before -/

theorem Sim.nodeOf {st : Store} {A₁ A₂ : Area} {i : Nat} (h : Sim st E O A₁ A₂) (hi : E i) : A₂.nodeOf i = A₁.nodeOf i := by
  obtain ⟨-, g1, g2⟩ := h.slot hi
  unfold Area.nodeOf
  rw [g1]
  by_cases hz : A₁.h i = 0
  · rw [ite_eq_left hz, ite_eq_left hz, (g2 hz).1]
    exact h.made (h.place (g2 hz).2).1 (by omega)
  · rw [ite_eq_right hz, ite_eq_right hz]

theorem Sim.fillNode {st : Store} {A₁ A₂ : Area} {i : Nat} (h : Sim st E O A₁ A₂) (hi : E i) (h0 : A₁.nodeOf i ≠ 0) : Sim st E O (A₁.fillNode i) (A₂.fillNode i) := by
  obtain ⟨g0, g1, g2⟩ := h.slot hi
  unfold Area.fillNode
  rw [g1]
  by_cases hz : A₁.h i = 0
  · have e : A₂.rh (A₂.p i) = A₁.rh (A₁.p i) := by rw [(g2 hz).1]; exact h.made (h.place (g2 hz).2).1 (by omega)
    unfold Area.nodeOf at h0
    rw [ite_eq_left hz] at h0
    rw [ite_eq_left hz, ite_eq_left hz, e]
    have h' := h.setH g0 h0 (BitVec.isLt _)
    have eE : (fun j => E j ∨ j = i) = E := funext fun j => propext ⟨fun hj => hj.elim id fun hj => hj ▸ hi, .inl⟩
    rw [eE] at h'; exact h'
  · rw [ite_eq_right hz, ite_eq_right hz]; exact h

theorem fillNode_rc (A : Area) (i : Nat) : (A.fillNode i).rc = A.rc := by unfold Area.fillNode; split <;> rfl

theorem askHash_rc {st : Store} {a : Nat} : ∀ (k : Nat) {A : Area} {x : BitVec 64}, (askHash st A a k x).1.rc = A.rc
  | 0, _, _ => rfl
  | k + 1, A, x => by
    unfold askHash
    split
    · rfl
    · split
      · rw [askHash_rc k, fillNode_rc]
      · exact fillNode_rc A _

theorem askHash_nx {st : Store} {a : Nat} : ∀ (k : Nat) {A : Area} {x : BitVec 64}, (askHash st A a k x).1.nx = A.nx
  | 0, _, _ => rfl
  | k + 1, A, x => by
    have e : ∀ i, (A.fillNode i).nx = A.nx := fun i => by unfold Area.fillNode; split <;> rfl
    unfold askHash
    split
    · rfl
    · split
      · rw [askHash_nx k, e]
      · exact e _

/-- Over areas that cannot be told apart the hash is one. -/
theorem askHash_sim {st : Store} {a : Nat} : ∀ (k : Nat) {A₁ A₂ : Area} {x : BitVec 64}, Sim st E O A₁ A₂ → (∀ i, a ≤ i → i < a + k → E i) →
    (askHash st A₂ a k x).2 = (askHash st A₁ a k x).2 ∧ Sim st E O (askHash st A₁ a k x).1 (askHash st A₂ a k x).1
  | 0, _, _, _, h, _ => ⟨rfl, h⟩
  | k + 1, A₁, A₂, x, h, hE => by
    have hi := hE (a + k) (Nat.le_add_right _ _) (by omega)
    unfold askHash
    rw [h.nodeOf hi]
    by_cases h0 : A₁.nodeOf (a + k) = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨rfl, h⟩
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : st.resBit (A₁.nodeOf (a + k)) = true
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact askHash_sim k (h.fillNode hi h0) fun i g1 g2 => hE i g1 (by omega)
      · rw [ite_eq_right h1, ite_eq_right h1]; exact ⟨rfl, h.fillNode hi h0⟩

theorem nodesUp_sim {st : Store} {A₁ A₂ : Area} {a n : Nat} (h : Sim st E O A₁ A₂) (hE : ∀ i, a ≤ i → i < a + n → E i) : A₂.nodesUp a n = A₁.nodesUp a n := by
  unfold Area.nodesUp
  refine List.map_congr_left fun k hk => (h.slot (hE (a + k) (Nat.le_add_right _ _) ?_)).2.1
  have := List.mem_range.mp hk; omega

theorem z_ask (h : StR P σ.store 0 s) {v : Handle} (h0 : σ.store.lbr v = 0) (hm : s.mode ≠ 1) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rAsk P s v) (rAsk P { s with A := A₂ } v) σ := by
  have ha := h.base.a
  unfold rAsk
  refine .same fun σ₀ σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ : σ₀ = σ ∧ σ₁ = σ := by cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨e, hs⟩ := askHash_sim (s.sb - s.a) (x := BitVec.ofNat 64 s.t) tw.sim fun i g1 g2 => tw.args i g1 (by omega)
  have hrc := askHash_rc (st := σ₁.store) (a := s.a) (s.sb - s.a) (A := s.A) (x := BitVec.ofNat 64 s.t)
  have hnx := askHash_nx (st := σ₁.store) (a := s.a) (s.sb - s.a) (A := s.A) (x := BitVec.ofNat 64 s.t)
  dsimp only
  generalize hq1 : askHash σ₁.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = q1 at e hs hrc hnx ⊢
  generalize hq2 : askHash σ₁.store A₂ s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = q2 at e hs ⊢
  obtain ⟨A1, o⟩ := q1
  obtain ⟨A2, o2⟩ := q2
  dsimp only at e hs hrc hnx
  subst e
  have tw1 : Tw σ₁.store E O .disp { s with A := A1 } A2 := ⟨hs, tw.args, fr_same (s := s) h.base tw.fr hrc fun _ => id, tw.hd⟩
  have kept : ∀ {σ₂ : RState}, σ₂.store = σ₁.store → RR (NR σ₁.store) (rKept { s with A := A1 } v) (rKept { s with A := A2 } v) σ₂ := fun e =>
    (stay_kept (s := { s with A := A1 }) (A₂ := A2) (by rw [e]; exact h0)).mono fun _ _ _ _ g => g.nr tw1
  cases o2 with
  | none => exact kept rfl
  | some x =>
    dsimp only
    refine .ite (fun _ => kept rfl) (fun _ => ?_)
    have hK : askTerm { s with A := A2 } = askTerm { s with A := A1 } := by
      unfold askTerm
      by_cases h0 : s.mode = 0
      · rw [ite_eq_left (show ({ s with A := A2 } : MS).mode = 0 from h0), ite_eq_left (show ({ s with A := A1 } : MS).mode = 0 from h0)]
      · rw [ite_eq_right (show ¬ ({ s with A := A2 } : MS).mode = 0 from h0), ite_eq_right (show ¬ ({ s with A := A1 } : MS).mode = 0 from h0)]
        have hmade := (h.base.fr.last (show 1 < s.mode by omega)).1
        have e : A2.fK s.mode = A1.fK s.mode := hs.made ⟨hmade.lo, by rw [hnx]; exact hmade.hi, hmade.al⟩ (by omega)
        have e' : frameK { s with A := A2 } = frameK { s with A := A1 } := by unfold frameK; dsimp only; rw [e]
        rw [e']
    rw [hK]
    refine .same fun t σ₂ h2 => ?_
    obtain rfl := askTerm_state h2
    refine .ite (fun _ => kept rfl) (fun _ => .ite (fun _ => kept rfl) (fun _ => ?_))
    unfold rAskAt
    dsimp only
    rw [nodesUp_sim hs fun i g1 g2 => tw.args i g1 (by omega)]
    have new : ∀ q : AskSlot, RR (NR σ₂.store) (putAsk (askPlace x) q >>= fun _ => rKept { s with A := A1 } v)
        (putAsk (askPlace x) q >>= fun _ => rKept { s with A := A2 } v) σ₂ := fun q => .same fun _ σ₃ h3 => kept (by cases h3; rfl)
    refine .same fun σ₃ σ₄ h3 => ?_
    obtain ⟨rfl, rfl⟩ : σ₃ = σ₂ ∧ σ₄ = σ₂ := by cases h3; exact ⟨rfl, rfl⟩
    generalize σ₄.hm.ask.get? (askPlace x) = o
    cases o with
    | none => exact new _
    | some q =>
      dsimp only
      refine .ite (fun _ => .ite (fun _ => kept rfl) (fun _ => .same fun w σ₅ h5 => ?_)) (fun _ => new _)
      obtain rfl : σ₅ = σ₄ := by rw [probeU_run] at h5; cases h5; rfl
      cases w with
      | none => exact new _
      | some w => exact .pure (NR.tw (s' := { s with A := A1, t := w, a := s.sb }) id hs (fun i g1 g2 => absurd g1 (by show ¬ s.sb ≤ i; have : i < s.sb := g2; omega)) tw1.fr (nomatch ·) (nomatch ·))

theorem z_cval (h : StR P σ.store 0 s) {n : Handle} (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rCval P s n) (rCval P { s with A := A₂ } n) σ := by
  have out : ∀ {l' : Lab}, l' ≠ .round → RR (NR σ.store) (pure (l', s) : RM Next) (pure (l', { s with A := A₂ })) σ := fun hl =>
    .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) hl)
  unfold rCval
  refine .same fun o σ₁ h1 => ?_
  obtain rfl : σ₁ = σ := by cases h1; rfl
  cases o with
  | none => exact out (nomatch ·)
  | some v =>
    refine .same fun o' σ₂ h2 => ?_
    obtain rfl := (linkC_inv h2).2
    refine .ite (fun _ => out (nomatch ·)) (fun _ => .same fun n σ₃ h3 => ?_)
    obtain ⟨rfl, rfl⟩ := lbrM_inv h3
    refine .ite (fun _ => out (nomatch ·)) (fun h0 => ?_)
    have h0' := Decidable.not_not.mp h0
    refine .ite' (Iff.rfl : askOn P s = true ↔ askOn P { s with A := A₂ } = true) (fun hon => z_ask h h0' ?_ tw) (fun _ => (stay_kept h0').mono fun _ _ _ _ g => g.nr tw)
    unfold askOn at hon
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
    exact hon.2.2.2.2

theorem z_const (hF : FnsOK P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (ht0 : σ.store.lbr s.t = 0) {n : Handle} (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rConst P s n) (rConst P { s with A := A₂ } n) σ := by
  unfold rConst
  exact .ite (fun _ => z_cval h tw)
    (fun _ => .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))) (fun _ => z_nat hF hZ h hwf ht0 tw))

/-! ## A recursor -/

theorem z_enter {st st₀ : Store} {E' O' : Nat → Prop} {s' : MS} {A₂' : Area} (hx : st₀.Ext σ.store → st.Ext σ.store) (h : Sim st E' O' s'.A A₂')
    (ha : ∀ i, s'.a ≤ i → i < s'.sb → E' i) (hf : FrE s'.A E' s'.mode) : RR (NR st₀) (rEnter s') (rEnter { s' with A := A₂' }) σ := by
  unfold rEnter
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  exact .ite (fun h0 => .pure (NR.tw2 hx h ha hf (fun _ _ => .inl h0) (nomatch ·))) (fun _ => .pure (NR.tw2 hx h ha hf (nomatch ·) (nomatch ·)))

theorem z_forceAll (hF : FnsOK P) (hZ : FnsZero P) {st : Store} {lo bt hi : Nat} : ∀ (n : Nat) {A₁ A₂ : Area} {i : Nat} {σ : RState}, σ.store.WF → A₁.Wf →
    (∀ k, i ≤ k → k < i + n → Sl P.fe σ.store A₁ lo bt hi k) → st.Ext σ.store → Sim st E O A₁ A₂ → (∀ k, i ≤ k → k < i + n → E k) →
    RR (fun q q' _ => q'.1 = q.1 ∧ Sim st E O q.2 q'.2) (forceAll P A₁ i n) (forceAll P A₂ i n) σ
  | 0, _, _, _, _, _, _, _, _, hs, _ => .pure ⟨rfl, hs⟩
  | n + 1, A₁, A₂, i, σ, hwf, hw, hsl, hst, hs, hE => by
    unfold forceAll
    refine .bind (force_both hF hZ hwf hw (hsl i (Nat.le_refl _) (by omega)) hst hs (hE i (Nat.le_refl _) (by omega))) fun q q' σ₁ h1 hq => ?_
    obtain ⟨x, A1⟩ := q
    obtain ⟨x', A1'⟩ := q'
    obtain ⟨e1, s1, B1, -⟩ := hq
    dsimp only at e1 s1 B1 ⊢
    subst e1
    refine .bind (z_forceAll hF hZ n (i := i + 1) B1.wf B1.awf (fun k h1 h2 => (hsl k (by omega) (by omega)).moves (Moves.built B1) (Nat.zero_le _) (Nat.zero_le _))
      (hst.trans (B1.keep 0).ext) s1 (fun k h1 h2 => hE k (by omega) (by omega))) fun q q' σ₂ h2 hq => ?_
    obtain ⟨xs, A2⟩ := q
    obtain ⟨xs', A2'⟩ := q'
    obtain ⟨e2, s2⟩ := hq
    dsimp only at e2 s2 ⊢
    subst e2
    exact .pure ⟨rfl, s2⟩

theorem z_recOld (hF : FnsOK P) (hZ : FnsZero P) {st₀ : Store} (h : StR P σ.store 0 s) (hwf : σ.store.WF) {c us : Handle} {ci : CInfoH} {m : Nat} (hm : m ≤ s.sb - s.a)
    (h0t : σ.store.lbr s.t = 0) (tw : Tw σ.store E O .disp s A₂) : RR (NR st₀) (rRecOld P s c us ci m) (rRecOld P { s with A := A₂ } c us ci m) σ := by
  unfold rRecOld
  have g1 := h.base.a
  have hsl : ∀ k, s.a ≤ k → k < s.a + m → Sl P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx k := fun k h1 h2 => h.as.sl k h1 (by omega)
  refine .bind (z_forceAll hF hZ m (i := s.a) hwf h.base.wf hsl (Store.Ext.refl _) tw.sim (fun k h1 h2 => tw.args k h1 (by omega))) fun q q' σ₁ h1 hq => ?_
  have B1 := forceAll_ok hF h1 hwf h.base.wf hsl
  obtain ⟨xs, A1⟩ := q
  obtain ⟨xs', A1'⟩ := q'
  obtain ⟨e1, s1⟩ := hq
  dsimp only at e1 s1 B1 ⊢
  subst e1
  have fr1 : FrE A1 E s.mode := tw.fr.keep h.base.fr B1.low (Nat.le_refl _) fun _ hi => hi
  refine .same fun o σ₂ h2 => ?_
  have x2 := (B1.keep 0).ext.trans (hF.iotaRec h2 B1.wf)
  cases o with
  | none => exact .pure (NR.tw2 (fun _ => x2) s1 tw.args fr1 (fun _ _ => .inr ⟨(tw.hd rfl).1, .closed h0t⟩) (nomatch ·))
  | some r =>
    have ha : ∀ i, s.a + m ≤ i → i < s.sb → E i := fun i h1 h2 => tw.args i (by omega) h2
    exact .ite (fun _ => .pure (NR.tw2 (fun _ => x2) s1 ha fr1 (nomatch ·) (nomatch ·)))
      (fun _ => z_enter (s' := { s with A := A1, t := r, e := s.a + m, a := s.a + m, c := s.c - 1 }) (fun _ => x2) s1 ha fr1)

/-- The fields. -/
theorem z_putFields (hwf : σ.store.WF) : ∀ (n : Nat) {E : Nat → Prop} {A₁ A₂ : Area} {i : Nat} {m : Handle}, Sim σ.store E O A₁ A₂ → n ≤ i → i ≤ Area.nSlots → σ.store.lbr m = 0 →
    RR (fun A A' σ' => σ' = σ ∧ Sim σ.store (fun k => E k ∨ (i - n ≤ k ∧ k < i)) O A A' ∧ A.rc = A₁.rc) (putFields A₁ i m n) (putFields A₂ i m n) σ
  | 0, E, _, _, i, _, h, _, _, _ => .pure ⟨rfl, h.congr fun k => ⟨.inl, fun h => h.elim id fun h => by omega⟩, rfl⟩
  | n + 1, E, A₁, A₂, i, m, h, h1, h2, h3 => by
    unfold putFields
    refine .same fun v σ₁ g1 => ?_
    obtain ⟨hv, e1⟩ := Red.readS_ok.mp g1
    rw [e1]
    split
    · obtain ⟨c1, c2⟩ := clo_app hwf hv h3
      obtain ⟨b1, b2⟩ := clo_bounds hwf c2
      refine (z_putFields hwf n (i := i - 1) (h.setH (k := i - 1) (by omega) b1 b2) (by omega) (by omega) c1.lbr).mono fun A A' σ' _ hq => ?_
      obtain ⟨q1, q2, q3⟩ := hq
      refine ⟨q1, q2.congr fun k => ?_, q3⟩
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (by omega)
        · exact .inr (by omega)
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases e : k = i - 1
          · exact .inl (.inr e)
          · exact .inr (by omega)
    · exact .throw

theorem z_fire {st₀ : Store} (h : StR P σ.store 0 s) (hwf : σ.store.WF) {m p nf : Nat} {body major : Handle} (hm : m ≤ s.sb - s.a) (hp : p ≤ m)
    (h0 : σ.store.lbr major = 0) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR st₀) (rFire s m p body major nf) (rFire { s with A := A₂ } m p body major nf) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  unfold rFire
  dsimp only
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  refine .ite (fun _ => .pure (NR.tw2 (fun _ => Store.Ext.refl _) tw.sim tw.args tw.fr (fun _ _ => .inr (tw.hd rfl)) (nomatch ·))) (fun hc => ?_)
  have hc1 : σ₁.store.lbr body ≤ p + nf := Nat.le_of_not_lt fun h => hc (.inl h)
  have hc2 : p + nf + (s.sb - (s.a + m)) ≤ min s.sb (s.a + (p + nf)) := Nat.le_of_not_lt fun h => hc (.inr (.inl h))
  generalize hb : min (s.sb - (p + nf)) s.a = b
  have hb1 : b ≤ s.a := by omega
  have hb2 : b + (p + nf) ≤ s.sb := by omega
  have hb3 : s.sb - (s.a + m) ≤ b := by omega
  have s1 := tw.sim.copyDown (i := b) (j := s.sb) (s.sb - (s.a + m)) hb3 (by omega) (fun k hk => tw.args _ (by omega) (by omega))
  obtain ⟨E2, s2, hE2, hE2'⟩ : ∃ E2 : Nat → Prop, Sim σ₁.store E2 O (if b = s.a then s.A.copyDown b s.sb (s.sb - (s.a + m)) else (s.A.copyDown b s.sb (s.sb - (s.a + m))).copyUp b s.a p)
      (if b = s.a then A₂.copyDown b s.sb (s.sb - (s.a + m)) else (A₂.copyDown b s.sb (s.sb - (s.a + m))).copyUp b s.a p) ∧
      (∀ i, E i ∨ (b - (s.sb - (s.a + m)) ≤ i ∧ i < b) → E2 i) ∧ ∀ i, b ≤ i → i < b + p → E2 i := by
    by_cases e : b = s.a
    · rw [ite_eq_left e, ite_eq_left e]
      exact ⟨_, s1, fun _ h => h, fun i i1 i2 => .inl (tw.args i (by omega) (by omega))⟩
    · rw [ite_eq_right e, ite_eq_right e]
      exact ⟨_, s1.copyUp (i := b) (j := s.a) p (by omega) (fun k hk => .inl (tw.args _ (by omega) (by omega))), fun _ h => .inl h, fun i i1 i2 => .inr ⟨i1, i2⟩⟩
  have hrc : (if b = s.a then s.A.copyDown b s.sb (s.sb - (s.a + m)) else (s.A.copyDown b s.sb (s.sb - (s.a + m))).copyUp b s.a p).rc = s.A.rc := by
    split
    · exact copyDown_rc _ _ _ _
    · exact (copyUp_rc _ _ _ _).trans (copyDown_rc _ _ _ _)
  refine .bind (z_putFields hwf nf (i := b + (p + nf)) s2 (by omega) (by omega) h0) fun A A' σ₂ _ hq => ?_
  obtain ⟨rfl, q2, q3⟩ := hq
  refine .pure (NR.tw2 (fun _ => Store.Ext.refl _) q2 (fun i i1 i2 => .inl (hE2 i (.inr ⟨i1, i2⟩)))
    (fr_same (s := s) h.base tw.fr (q3.trans hrc) fun i hi => .inl (hE2 i (.inl hi))) (fun _ hlive => .inr ⟨hlive, fun j hj => ?_⟩) (nomatch ·))
  have hj : j < σ₂.store.lbr body := hj
  have k1 : b ≤ b + (p + nf) - 1 - j ∧ b + (p + nf) - 1 - j < b + (p + nf) := by omega
  show E2 (b + (p + nf) - 1 - j) ∨ (b + (p + nf) - nf ≤ b + (p + nf) - 1 - j ∧ b + (p + nf) - 1 - j < b + (p + nf))
  by_cases e : b + (p + nf) - 1 - j < b + p
  · exact .inl (hE2' _ k1.1 e)
  · exact .inr (by omega)

/-- The slots of the arguments hold the same nodes. -/
theorem nodesUp_same {A : Area} {a n : Nat} (h : ∀ k, a ≤ k → k < a + n → A₂.h k = A.h k) : A₂.nodesUp a n = A.nodesUp a n := by
  unfold Area.nodesUp
  refine List.map_congr_left fun k hk => h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (List.mem_range.mp hk) _)

theorem spineIs_same {st : Store} {A : Area} {c : Handle} {a : Nat} : ∀ (n : Nat) (p : Handle), (∀ k, a ≤ k → k < a + n → A₂.h k = A.h k) →
    spineIs st A₂ c a n p = spineIs st A c a n p
  | 0, _, _ => rfl
  | n + 1, p, h => by
    have ih : ∀ f, spineIs st A₂ c a n f = spineIs st A c a n f := fun f => spineIs_same n f fun k h1 h2 => h k h1 (by omega)
    unfold spineIs
    simp only [ih, h (a + n) (Nat.le_add_right _ _) (by omega)]

/-- **The chain over two areas** that cannot be told apart: one end, one store. -/
theorem z_chain (hwf : σ.store.WF) : ∀ (c : Nat) {s : MS} {A₂ : Area} {E O : Nat → Prop}, Base P σ.store s →
    As P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb s.a → σ.store.lbr s.t = 0 → Sim σ.store E O s.A A₂ → (∀ i, s.a ≤ i → i < s.sb → E i) → FrE s.A E s.mode →
    RR (NR σ.store) (rChain P c s) (rChain P c { s with A := A₂ }) σ := by
  intro c
  induction c with
  | zero =>
    intro s A₂ E O _ _ h0 hs ha hf
    rw [rChain, rChain]
    exact .pure (NR.tw2 (s' := { s with c := 0 }) id hs ha hf (fun _ _ => .inl h0) (nomatch ·))
  | succ c ih =>
    intro s A₂ E O hb hA h0 hs ha hf
    have stay : ∀ {τ : RState}, τ = σ → RR (NR σ.store) (pure (.disp, { s with c := c }) : RM Next) (pure (.disp, { s with A := A₂, c := c })) τ := fun e => by
      subst e
      exact .pure (NR.tw2 (s' := { s with c := c }) id hs ha hf (fun _ _ => .inl h0) (nomatch ·))
    rw [rChain, rChain]
    refine .ite' (by rw [show ({ s with A := A₂ } : MS).A.room = s.A.room from hs.room]) (fun _ => stay rfl) fun hc => ?_
    simp only [not_or, Decidable.not_not, Nat.not_le, Bool.not_eq_false] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have g3 := hb.sb
    have hin : s.a - 1 < Area.nSlots := by omega
    refine .same fun o σ₁ h1 => ?_
    have e1 := (chainNext_read h1).1
    cases o with
    | none => exact stay e1
    | some gx =>
      obtain ⟨g, x⟩ := gx
      rw [e1] at h1 ⊢
      obtain ⟨-, i2, i3, i4⟩ := chainNext_live hwf h0 h1
      have hxd := decodeE_isSome hwf i3
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hxd
      obtain ⟨x3, x4⟩ := dec_bounds hwf hX
      have hcov : Cov σ.store E x (s.a + 1) := fun j hj => by
        obtain rfl : j = 0 := by omega
        exact ha s.a (Nat.le_refl _) (by omega)
      have hE' : ∀ i, s.a - 1 ≤ i → i < s.a → E i ∨ i = s.a - 1 := fun i h1 h2 => .inr (by omega)
      have push : RR (fun s₁ s₁' τ => τ = σ ∧ Base P σ.store s₁ ∧ As P.fe σ.store s₁.A s₁.sb (placeLo s₁.mode) s₁.A.nx s₁.sb s₁.a ∧ σ.store.lbr s₁.t = 0 ∧
          ∃ A₂' E' O', s₁' = { s₁ with A := A₂' } ∧ Sim σ.store E' O' s₁.A A₂' ∧ (∀ i, s₁.a ≤ i → i < s₁.sb → E' i) ∧ FrE s₁.A E' s₁.mode)
          (chainPush s g x) (chainPush { s with A := A₂ } g x) σ := by
        have keep : ∀ {s₁ : MS} {τ : RState}, chainPush s g x σ = .ok (s₁, τ) → Base P σ.store s₁ ∧ As P.fe σ.store s₁.A s₁.sb (placeLo s₁.mode) s₁.A.nx s₁.sb s₁.a :=
          fun h => keep_link hwf hb hA c1 c2 c3 i3 i4 h
        suffices H : RR (fun s₁ s₁' τ => τ = σ ∧ s₁.t = g ∧ ∃ A₂' E' O', s₁' = { s₁ with A := A₂' } ∧ Sim σ.store E' O' s₁.A A₂' ∧ (∀ i, s₁.a ≤ i → i < s₁.sb → E' i) ∧
            FrE s₁.A E' s₁.mode) (chainPush s g x) (chainPush { s with A := A₂ } g x) σ from
          H.mono fun s₁ s₁' τ hr ⟨k1, k2, k3⟩ => ⟨k1, (keep hr).1, (keep hr).2, by rw [k2]; exact i2, k3⟩
        unfold chainPush
        dsimp only
        refine .same fun n σ₂ h2 => ?_
        obtain ⟨rfl, rfl⟩ := lbrM_inv h2
        refine .ite (fun _ => .pure ⟨rfl, rfl, _, _, _, rfl, hs.setH hin x3 x4, hE', fr_same (s := s) hb hf rfl fun _ => .inl⟩) fun _ => ?_
        refine .same fun v σ₃ h3 => ?_
        obtain ⟨-, rfl⟩ := Red.readS_ok.mp h3
        split
        · exact .pure ⟨rfl, rfl, _, _, _, rfl, hs.copy hin (ha s.a (Nat.le_refl _) (by omega)), hE', fr_same (s := s) hb hf rfl fun _ => .inl⟩
        · refine .pure ⟨rfl, rfl, _, _, _, rfl, hs.push c3 hin hxd x4 (by unfold Area.off; unfold Area.nSlots at g3; omega) hcov, hE',
            fr_keep (s := s) hb hf (fun o k ho hk => Area.rec4_old hs.wf₁ ho hk) fun _ => .inl⟩
      refine .bind push fun s₁ s₁' τ _ h4 => ?_
      obtain ⟨rfl, k1, k2, k3, A₂', E', O', rfl, k4, k5, k6⟩ := h4
      exact ih k1 k2 k3 k4 k5 k6

/-- The question for an application met before, over two areas: one answer, one store. -/
theorem z_hot (h : StR P σ.store 0 s) (hwf : σ.store.WF) (tw : Tw σ.store E O .disp s A₂) (mI : Nat) :
    RR (fun o o' σ' => (o = none ∧ o' = none) ∨ ∃ r r', o = some r ∧ o' = some r' ∧ σ' = σ ∧ NR σ.store r r' σ) (rHot P s mI) (rHot P { s with A := A₂ } mI) σ := by
  obtain ⟨g1, g2, g3⟩ := h.le
  have hh : ∀ k, s.a ≤ k → k < s.sb → A₂.h k = s.A.h k := fun k h1 h2 => tw.sim.hEq (tw.args k h1 h2)
  by_cases h1 : s.sb - s.a ≤ mI + 1
  · unfold rHot
    exact .ite (fun _ => .pure (.inl ⟨rfl, rfl⟩)) fun h => absurd (.inl h1) h
  have none' : ∀ {τ : RState}, RR (fun o o' σ' => (o = none ∧ o' = none) ∨ ∃ r r', o = some r ∧ o' = some r' ∧ σ' = σ ∧ NR σ.store r r' σ)
      (pure none : RM (Option Next)) (pure none) τ := .pure (.inl ⟨rfl, rfl⟩)
  have hm : rHotMake P { s with A := A₂ } (mI + 1) = rHotMake P s (mI + 1) := by
    funext i
    unfold rHotMake
    rw [show ({ s with A := A₂ } : MS).A.nodesUp s.a (mI + 1) = s.A.nodesUp s.a (mI + 1) from nodesUp_same fun k h2 h3 => hh k h2 (by omega)]
  have hit : ∀ p, RR (fun o o' σ' => (o = none ∧ o' = none) ∨ ∃ r r', o = some r ∧ o' = some r' ∧ σ' = σ ∧ NR σ.store r r' σ) (rHotHit P s (mI + 1) p)
      (rHotHit P { s with A := A₂ } (mI + 1) p) σ := by
    intro p
    have hs : ∀ st, spineIs st A₂ s.t s.a (mI + 1) p = spineIs st s.A s.t s.a (mI + 1) p := fun st => spineIs_same _ _ fun k h3 h4 => hh k h3 (by omega)
    unfold rHotHit
    dsimp only
    refine .ite (fun _ => none') fun _ => .same fun τ σ₂ h3 => ?_
    cases h3
    rw [hs]
    refine .ite (fun _ => none') fun _ => .same fun w σ₃ h4 => ?_
    cases h4
    cases (if P.eager || !P.fe.ovl.isEmpty then none else σ.getW p) with
    | none => exact none'
    | some q =>
      refine .same fun τ σ₂ h3 => ?_
      cases h3
      refine .ite (fun hq => ?_) fun _ => none'
      have hb : Base P σ.store { s with t := q, a := s.a + (mI + 1) } :=
        h.base.step (.grow (b := s.sb) h.base.wf (Store.Ext.refl _)) (Nat.le_refl _) rfl (show s.a + (mI + 1) ≤ s.sb by omega) (Nat.le_refl _) g3 h.base.c h.base.u
      have ha : As P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx s.sb (s.a + (mI + 1)) :=
        ⟨by omega, fun i h1 h2 => h.as.sl i (Nat.le_trans (Nat.le_add_right _ _) h1) h2⟩
      refine .bind (z_chain (s := { s with t := q, a := s.a + (mI + 1) }) hwf s.c hb ha hq.1 tw.sim (fun i i1 i2 => tw.args i (Nat.le_trans (Nat.le_add_right _ _) i1) i2) tw.fr)
        fun r r' σ₄ h5 h6 => ?_
      obtain rfl := rChain_read h5
      exact .pure (.inr ⟨r, r', rfl, rfl, rfl, h6⟩)
  unfold rHot
  dsimp only
  rw [hh (s.a + mI) (Nat.le_add_right _ _) (by omega)]
  refine .ite (fun _ => none') fun _ => .ite (fun _ => none') fun _ => ?_
  refine .same fun v σ₁ h2 => ?_
  rw [(Red.readS_ok.mp h2).2]
  cases v with
  | natLit _ =>
    refine .ite (fun _ => none') fun h0 => ?_
    rw [hh (s.a + mI - 1) (by omega) (by omega)]
    refine .same fun τ σ₂ h3 => ?_
    cases h3
    refine .ite (fun _ => .same fun _ _ _ => none') fun _ => .ite (fun _ => .same fun _ _ _ => none') fun _ => ?_
    rw [hm]
    exact .ite (fun _ => .same fun _ _ _ => none') fun _ => hit _
  | _ => exact none'

theorem z_recr (hF : FnsOK P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rRecr P s) (rRecr P { s with A := A₂ }) σ := by
  unfold rRecr
  refine .same fun v σ₁ h1 => ?_
  obtain ⟨hvt, rfl⟩ := Red.readS_ok.mp h1
  cases v
  case const n us =>
    have h0t := lbr_const hwf hvt
    refine .same fun o σ₂ h2 => ?_
    obtain ⟨-, rfl⟩ := linkC_inv h2
    split
    · unfold rRec
      refine .same fun k σ₃ h3 => ?_
      obtain rfl := (Red.readS_ok.mp h3).2
      have out : RR (NR σ₃.store) (pure (Lab.stop, s) : RM Next) (pure (Lab.stop, { s with A := A₂ })) σ₃ := .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))
      rename_i cv mI rP isK rules
      refine .ite (fun _ => out) (fun _ => .ite (fun _ => out) (fun hle => ?_))
      have hle : ¬ s.sb - s.a < mI + 1 := hle
      refine .bind (z_hot h hwf tw mI) fun o o' σ₇ h7 ho => ?_
      rcases ho with ⟨rfl, rfl⟩ | ⟨r, r', rfl, rfl, rfl, ho⟩
      case inr => exact .pure ho
      obtain ⟨x7, w7⟩ := rHot_ok hF h7 hwf
      have hwf := w7
      have h := h.grow x7
      have tw := tw.ext x7
      have hvt := viewE_grow x7 hvt
      show RR _ (rRecY P s n us cv mI rP isK rules) (rRecY P { s with A := A₂ } n us cv mI rP isK rules) σ₇
      unfold rRecY
      dsimp only
      refine .bind (force_both hF hZ hwf h.base.wf (h.as.sl (s.a + mI) (by omega) (by omega)) (Store.Ext.refl _) tw.sim (tw.args _ (by omega) (by omega))) fun q q' σ₄ h4 hq => ?_
      obtain ⟨x, A1⟩ := q
      obtain ⟨x', A1'⟩ := q'
      obtain ⟨e1, s1, B1, -⟩ := hq
      dsimp only at e1 s1 B1 ⊢
      subst e1
      have x1 := (B1.keep 0).ext
      have hs1 : StR P σ₄.store 0 { s with A := A1 } := h.built (Moves.built B1)
      have tw1 : Tw σ₄.store E O .disp { s with A := A1 } A1' :=
        ⟨s1.ext x1, tw.args, tw.fr.keep h.base.fr B1.low (Nat.le_refl _) fun _ hi => hi, fun _ => ⟨isSome_ext x1 (tw.hd rfl).1, (tw.hd rfl).2.ext x1 (tw.hd rfl).1⟩⟩
      refine .same fun a σ₅ h5 => ?_
      obtain ⟨x2, w2⟩ := hF.iota h5 B1.wf
      have hs2 : StR P σ₅.store 0 { s with A := A1 } := hs1.grow x2
      have tw2 := tw1.ext x2
      have h0t' : σ₅.store.lbr ({ s with A := A1 } : MS).t = 0 := lbr_const w2 (viewE_grow (x1.trans x2) hvt)
      cases a with
      | no => exact .pure (NR.tw2 (fun _ => Store.Ext.refl _) tw2.sim tw2.args tw2.fr (fun _ _ => .inr (tw2.hd rfl)) (nomatch ·))
      | ask => exact z_recOld hF hZ hs2 w2 (by show mI + 1 ≤ s.sb - s.a; omega) h0t' tw2
      | fire body major nf =>
        refine .same fun k σ₆ h6 => ?_
        obtain ⟨rfl, rfl⟩ := lbrM_inv h6
        exact .ite (fun _ => z_recOld hF hZ hs2 w2 (by show mI + 1 ≤ s.sb - s.a; omega) h0t' tw2)
          (fun h0 => z_fire hs2 w2 (by show mI + 1 ≤ s.sb - s.a; omega) (Nat.min_le_right _ _) (Decidable.not_not.mp h0) tw2)
    · exact .throw
  all_goals exact .throw

/-! ## An open projection -/

/-- The structure followed through the slots. -/
def QF (E O : Nat → Prop) (v v' : Area × Handle × Nat × Bool) (σ' : RState) : Prop := v'.2 = v.2 ∧ Sim σ'.store E O v.1 v'.1 ∧ Cov σ'.store E v.2.1 v.2.2.1

theorem z_follow (hF : FnsOK P) (s₀ : Handle) (e₀ : Nat) {A A₂ : Area} {x : Handle} {e : Nat} {σ : RState} {lo bt hi : Nat} (hwf : σ.store.WF) (hw : A.Wf)
    (hT : TabOK P.fe σ.store) (h0 : Hd P.fe σ.store A lo bt hi 0 s₀ e₀) (hx : Hd P.fe σ.store A lo bt hi 0 x e) (hs : Sim σ.store E O A A₂)
    (c0 : Cov σ.store E s₀ e₀) (cx : Cov σ.store E x e) : RR (QF E O) (followVar P A s₀ e₀ x e) (followVar P A₂ s₀ e₀ x e) σ := by
  suffices H : ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
      followVar P A s₀ e₀ x e σ = .ok (v, σ') → ∀ (A₂ : Area) (lo bt hi : Nat), σ.store.WF → A.Wf → TabOK P.fe σ.store → Hd P.fe σ.store A lo bt hi 0 s₀ e₀ →
        Hd P.fe σ.store A lo bt hi 0 x e → Sim σ.store E O A A₂ → Cov σ.store E s₀ e₀ → Cov σ.store E x e →
        ∃ v', followVar P A₂ s₀ e₀ x e σ = .ok (v', σ') ∧ QF E O v v' σ' from
    fun v σ' hr => H A x e σ v σ' hr A₂ lo bt hi hwf hw hT h0 hx hs c0 cx
  clear hwf hw hT h0 hx hs c0 cx
  refine followVar.fixpoint_induct P s₀ e₀ (fun f => ∀ (A : Area) (x : Handle) (e : Nat) (σ : RState) (v : Area × Handle × Nat × Bool) (σ' : RState),
    f A x e σ = .ok (v, σ') → ∀ (A₂ : Area) (lo bt hi : Nat), σ.store.WF → A.Wf → TabOK P.fe σ.store → Hd P.fe σ.store A lo bt hi 0 s₀ e₀ →
      Hd P.fe σ.store A lo bt hi 0 x e → Sim σ.store E O A A₂ → Cov σ.store E s₀ e₀ → Cov σ.store E x e →
      ∃ v', followVar P A₂ s₀ e₀ x e σ = .ok (v', σ') ∧ QF E O v v' σ') (RM.admissible_runs3 _) ?_
  intro f ih A x e σ v σ' hr A₂ lo bt hi hwf hw hT h0 hx hs c0 cx
  revert v σ'
  show RR (QF E O) _ (followVar P A₂ s₀ e₀ x e) σ
  rw [followVar]
  refine .same fun w σ₁ h1 => ?_
  obtain ⟨hvx, rfl⟩ := Red.readS_ok.mp h1
  split
  · rename_i j
    have hj : j < σ₁.store.lbr x := by rw [lbr_bvar hwf hvx hx.sat]; exact Nat.lt_succ_self _
    have hi' : E (e - 1 - j) := cx j hj
    obtain ⟨X, hsl⟩ := hx.sl j hj
    dsimp only
    rw [hs.hEq hi']
    refine .ite (fun g => ?_) (fun g => ?_)
    · cases hsl with
      | node _ _ g1 gg => exact .pure ⟨rfl, hs, .closed (Clo.ofDec hwf g1 gg).lbr⟩
      | rcd _ g' _ _ _ => exact absurd g' g
    have g0 : A.h (e - 1 - j) = 0 := Decidable.not_not.mp g
    have ho : O (A.p (e - 1 - j)) := ((hs.slot hi').2.2 g0).2
    obtain ⟨r1, r2, r3, r4⟩ := hs.recEq ho
    rw [hs.pEq hi' g0, r1, r2, r3, r4]
    cases hsl with
    | node _ g' _ _ => exact absurd g0 g'
    | rcd _ _ hq hp hrec =>
      have hgx := hrec.good (relOK_safe P.fe).inst
      obtain ⟨hh, he'⟩ := hrec.hd hwf
      have hh := hh.mono (lo' := lo) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hp)
      obtain @⟨_, e1, T, T', V, hm, k1, hsat, k2, k3, hV, hg, hb⟩ := hrec
      refine .ite (fun hrh => .pure ⟨rfl, hs, .closed (Clo.ofDec hwf (hb hrh) hgx).lbr⟩) (fun _ => .ite (fun hrl => .same fun u σ₂ f1 => ?_) (fun hrl => ?_))
      · obtain ⟨w1, hxt, hd, hu⟩ := hF.lv f1 hwf hT k1 hsat hrl k2
        have hu32 := (dec_bounds w1 hu).2
        have hgn : GdS V.length T' := hg
        have hsatu := (noSat_iff w1 hu).mpr hgn.2
        have m : Moves P.fe bt 0 σ₁.store A σ₂.store ((A.setR (A.p (e - 1 - j)) 0 u).setR (A.p (e - 1 - j)) 3 0) := .levels hw hxt hm hq k1 k2 hu hsatu hu32
        have h0' := h0.moves m (Nat.zero_le _)
        have hlu : σ₂.store.lbr u ≤ σ₂.store.lbr (A.rt (A.p (e - 1 - j))) := by
          rw [lbr_ext hxt k1]; exact (FnsFall.of_laws hF.force hF.lv).lv f1 hwf hT k1 hsat hrl k2
        have hs' := (hs.ext hxt).setLv (v := u) ho hu32 (by rw [hu]; rfl) hlu
        have c0' := c0.ext hxt h0.some
        exact fun v σ' hr => ih _ _ _ _ _ _ hr _ lo bt hi w1 m.wf (hT.grow hxt hd) h0' h0' hs' c0' c0'
      · rw [Decidable.not_not.mp hrl] at hh
        exact fun v σ' hr => ih _ _ _ _ _ _ hr _ lo bt hi hwf hw hT h0 hh hs c0 (hs.place ho).2.2
  · exact .pure ⟨rfl, hs, cx⟩

theorem z_openRest (hF : FnsOK P) (hZ : FnsZero P) {st₀ : Store} (h : StR P σ.store 0 s) (hwf : σ.store.WF) {S y : Handle} {i e : Nat}
    (hy : Hd P.fe σ.store s.A s.sb (placeLo s.mode) s.A.nx 0 y e) (tw : Tw σ.store E O .disp s A₂) (cy : Cov σ.store E y e) :
    RR (NR st₀) (rOpenRest P s S i y e) (rOpenRest P { s with A := A₂ } S i y e) σ := by
  have build : RR (NR st₀) (P.C.inst s.A s.t s.e >>= fun q => (pure (.pk, { s with A := q.2, t := q.1 }) : RM Next))
      (P.C.inst A₂ s.t s.e >>= fun q => (pure (.pk, { s with A := q.2, t := q.1 }) : RM Next)) σ := by
    refine .bind (hZ.inst (Store.Ext.refl _) hwf h.base.wf h.hd tw.sim (tw.hd rfl).1 (tw.hd rfl).2) fun q q' σ₂ f2 hq => ?_
    obtain ⟨hB, hcl⟩ := inst_head hF f2 hwf h.base.wf h.hd
    obtain ⟨v, A2⟩ := q
    obtain ⟨v', A2'⟩ := q'
    obtain ⟨e2, s2⟩ := hq
    dsimp only at e2 s2 hB hcl ⊢
    subst e2
    exact .pure (NR.tw2 (fun _ => (hB.keep 0).ext) s2 tw.args (tw.fr.keep h.base.fr hB.low (Nat.le_refl _) fun _ hi => hi) (fun _ _ => .inl hcl.lbr) (nomatch ·))
  unfold rOpenRest
  dsimp only
  refine .same fun g σ₂ f2 => ?_
  rw [(Red.readS_ok.mp f2).2]
  refine .same fun w σ₃ f3 => ?_
  rw [(Red.readS_ok.mp f3).2]
  split
  · refine .same fun args σ₄ f4 => ?_
    obtain ⟨ha, e4⟩ := Red.readS_ok.mp f4
    rw [e4]
    refine .same fun o σ₅ f5 => ?_
    rw [← (ctorField_ok f5).1]
    cases o with
    | none => exact build
    | some j =>
      dsimp only
      refine .ite (fun _ => .pure (NR.tw2 (fun _ => Store.Ext.refl _) tw.sim tw.args tw.fr (fun _ _ => .inr (tw.hd rfl)) (nomatch ·))) (fun _ => ?_)
      generalize hf : args[j]? = q
      cases q with
      | none => exact .throw
      | some f =>
        rcases spine_part hwf ha hy.some f (List.mem_of_getElem? hf) with h2 | ⟨h2, h3⟩
        · cases h2
        · exact .pure (NR.tw2 (fun _ => Store.Ext.refl _) tw.sim tw.args tw.fr (fun _ _ => .inr ⟨h2, cy.le h3⟩) (nomatch ·))
  · exact build

theorem z_projOpen (hF : FnsOK P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) {S x : Handle} {i : Nat}
    (hv : σ.store.viewE? s.t = some (.proj S i x)) (tw : Tw σ.store E O .disp s A₂) : RR (NR σ.store) (rProjOpen P s S i x) (rProjOpen P { s with A := A₂ } S i x) σ := by
  obtain ⟨T, T', h1, -⟩ := h.hd.dec
  obtain ⟨-, N, X, hN, hX, -⟩ := dE_proj hv h1
  have hle := Nat.le_of_eq (lbr_proj hwf hv).symm
  have hxh := h.hd.part hX hle
  have hcx := (tw.hd rfl).2.le hle
  unfold rProjOpen
  refine .bind (z_follow hF x s.e hwf h.base.wf hT hxh hxh tw.sim hcx hcx) fun q q' σ₁ f1 hq => ?_
  obtain ⟨w1, m, hnx, hy, he, hc⟩ := followVar_ok hF _ _ _ _ _ _ _ _ f1 _ _ _ hwf h.base.wf hT hxh h.base.e hxh h.base.e
  obtain ⟨A1, y, e, b⟩ := q
  obtain ⟨A1', y', e', b'⟩ := q'
  obtain ⟨e1, s1, cy⟩ := hq
  dsimp only at e1 s1 cy m hnx hy he hc ⊢
  obtain ⟨rfl, rfl, rfl⟩ : y' = y ∧ e' = e ∧ b' = b := ⟨congrArg Prod.fst e1, congrArg (fun p => p.2.1) e1, congrArg (fun p => p.2.2) e1⟩
  have h' := h.built m
  have x1 := m.ext
  have fr1 : FrE A1 E s.mode := tw.fr.keep h.base.fr m.low (Nat.le_refl _) fun _ hi => hi
  have tw1 : Tw σ₁.store E O .disp { s with A := A1 } A1' := ⟨s1, tw.args, fr1, fun _ => ⟨isSome_ext x1 (tw.hd rfl).1, (tw.hd rfl).2.ext x1 (tw.hd rfl).1⟩⟩
  cases b' with
  | false => exact z_openRest hF hZ h' w1 (by dsimp only; rw [hnx]; exact hy) tw1 cy
  | true =>
    refine .same fun t σ₂ f2 => ?_
    obtain ⟨w2, x2, -, hct⟩ := mkProj_ok w1 (by rw [decodeN_ext m.ext hN]; rfl) (hc rfl) f2
    have hs2 : StR P σ₂.store 0 { s with A := A1, t := t } := (h'.built (.grow h'.base.wf x2)).headed (t := t) (M := s.L) h.base.e hct.hd h.base.c h.base.u (n := s.n)
    have tw2 : Tw σ₂.store E O .disp { s with A := A1, t := t } A1' :=
      ⟨s1.ext x2, tw.args, fr1, fun _ => ⟨by obtain ⟨T, hT, -⟩ := hct.dec; show (σ₂.store.decodeE t).isSome; rw [hT]; rfl, .closed hct.lbr⟩⟩
    refine .same fun o σ₃ f3 => ?_
    obtain rfl := lookup_ok f3
    cases o with
    | none => exact z_openRest hF hZ hs2 w2 ((hc rfl).grow x2).hd tw2 (.closed ((hc rfl).grow x2).lbr)
    | some v =>
      intro n σ' hr
      obtain ⟨n', g1, g2⟩ := (stay_pkAns (s := { s with A := A1, t := t }) (A₂ := A1') (v := v) (σ := σ₂)) n σ' hr
      obtain rfl := pkAns_store (s := { s with A := A1, t := t }) hr
      exact ⟨n', g1, fun _ => g2.nr tw2 (Store.Ext.refl _)⟩

/-! ## Frames -/

/-- A frame's words in the two areas. -/
theorem frame_words {st : Store} {A A₂ : Area} (h : Sim st E O A A₂) {o : Nat} (ho : A.Made o) :
    A₂.fMode o = A.fMode o ∧ A₂.fK o = A.fK o ∧ A₂.fA o = A.fA o ∧ A₂.fSB o = A.fSB o :=
  ⟨h.made ho (by omega), h.made ho (by omega), by unfold Area.fA; rw [h.made ho (by omega)], by unfold Area.fSB; rw [h.made ho (by omega)]⟩

theorem FrR.clo {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (h : FrR fe st A b mode) (hm : 1 < mode) : Clo st (A.fK mode) := by
  cases h with
  | none h => omega
  | frame _ _ h => exact h

theorem frameK_eq {st : Store} {A₂ : Area} (h : Sim st E O s.A A₂) (hm : s.A.Made s.mode) : frameK { s with A := A₂ } = frameK s := by
  unfold frameK; dsimp only; rw [(frame_words h hm).2.1]

theorem z_frBuilt (hF : FnsOK P) (hP : PutExt P) {st₀ : Store} (hwf : σ.store.WF) (hb : Base P σ.store s) (hm : 1 < s.mode) {v : Handle} (hs : Sim σ.store E O s.A A₂)
    (hf : FrE s.A E s.mode) : RR (NR st₀) (rFrBuilt P s v) (rFrBuilt P { s with A := A₂ } v) σ := by
  obtain ⟨w0, w1, w2, w3⟩ := frame_words hs (hb.fr.last hm).1
  obtain ⟨E', O', s', a', f'⟩ := hs.pop (Store.Ext.refl _) hwf hb.fr hf hm
  unfold rFrBuilt unframe
  dsimp only
  rw [w0, w1, w2, w3]
  refine .same fun r σ₁ h1 => .same fun _ σ₂ h2 => ?_
  have x1 := hF.core h1 hwf
  have x2 := hP h2
  exact z_enter (s' := { s with A := { s.A with nx := s.mode }, t := r, e := Area.nSlots, a := s.A.fA s.mode, sb := s.A.fSB s.mode, mode := s.A.fMode s.mode })
    (fun _ => x1.trans x2) s' a' f'

theorem z_frRes {st : Store} (hwf : st.WF) (hfr : FrR P.fe st s.A s.sb s.mode) (hm : 1 < s.mode) {r : Option Handle} (hs : Sim st E O s.A A₂)
    (hf : FrE s.A E s.mode) : RR (NR st) (rFrRes P s r) (rFrRes P { s with A := A₂ } r) σ := by
  obtain ⟨w0, w1, w2, w3⟩ := frame_words hs (hfr.last hm).1
  obtain ⟨E', O', s', a', f'⟩ := hs.pop (Store.Ext.refl _) hwf hfr hf hm
  have hK := hfr.clo hm
  unfold rFrRes unframe
  dsimp only
  rw [w0, w1, w2, w3]
  cases r with
  | some v => exact z_enter (s' := { s with A := { s.A with nx := s.mode }, t := v, a := s.A.fA s.mode, sb := s.A.fSB s.mode, mode := s.A.fMode s.mode }) id s' a' f'
  | none =>
    refine .same fun _ σ₁ h1 => .pure (NR.tw2 (l' := .stop)
      (s' := { s with A := { s.A with nx := s.mode }, t := s.A.fK s.mode, a := s.A.fA s.mode, sb := s.A.fSB s.mode, mode := s.A.fMode s.mode })
      id s' a' f' (fun _ _ => .inr ⟨?_, .closed hK.lbr⟩) (nomatch ·))
    obtain ⟨T, hT, -⟩ := hK.dec
    rw [hT]; rfl

theorem z_pk (h : StR P σ.store 0 s) (hwf : σ.store.WF) (h0 : σ.store.lbr s.t = 0) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rPk P s) (rPk P { s with A := A₂ }) σ := by
  have ans : ∀ {v : Handle} {τ : RState}, RR (NR σ.store) (rPkAns s v) (rPkAns { s with A := A₂ } v) τ := stay_pkAns.mono fun _ _ _ _ h => h.nr tw
  unfold rPk
  refine .same fun v σ₁ h1 => ?_
  obtain ⟨hv, e1⟩ := Red.readS_ok.mp h1
  cases v
  case proj S i x =>
    refine .same fun o σ₂ h2 => ?_
    cases o with
    | some v => exact ans
    | none =>
      dsimp only
      refine .same fun b σ₃ h3 => .ite' (by rw [tw.sim.room]) (fun hc => .same fun k σ₄ h4 => .ite (fun _ => .same fun v σ₅ h5 => ans)
        (fun _ => .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))) (fun _ => .pure ?_))) (fun _ => .same fun v σ₄ h4 => ans)
      have hr : s.A.room = true := hc.2.1
      have g1 := h.base.a; have g2 := h.base.sb
      have hw := h.base.wf
      have n := Area.rec4_new hw hr s.mode s.t (Area.off s.a) (Area.off s.sb)
      have hmode : s.mode < 2 ^ 32 := by have := h.base.fr.lt hw; have := hw.hi; simp only [Area.recHi] at this; omega
      have fr0 : FrE (s.A.newFrame s.mode s.t s.a s.sb) E s.mode := fr_keep h.base tw.fr (fun o k ho hk => Area.rec4_old hw ho hk) fun _ hi => hi
      rw [tw.sim.nx]
      refine NR.tw id (tw.sim.frame hr s.mode s.t s.a s.sb) (fun i i1 i2 => absurd (Nat.lt_of_le_of_lt i1 i2) (Nat.lt_irrefl _)) ?_ (fun _ => ?_) (nomatch ·)
      · have e2 : (s.A.newFrame s.mode s.t s.a s.sb).fA s.A.nx = s.a := by
          show Area.ix ((s.A.rec4 _ _ _ _).r s.A.nx 2) = _
          rw [n.2.2.1, Nat.mod_eq_of_lt (off_lt32 (Nat.le_trans g1 g2)), Area.ix_off]
        have e3 : (s.A.newFrame s.mode s.t s.a s.sb).fSB s.A.nx = s.sb := by
          show Area.ix ((s.A.rec4 _ _ _ _).r s.A.nx 3) = _
          rw [n.2.2.2, Nat.mod_eq_of_lt (off_lt32 g2), Area.ix_off]
        have e0 : (s.A.newFrame s.mode s.t s.a s.sb).fMode s.A.nx = s.mode := by
          show (s.A.rec4 _ _ _ _).r s.A.nx 0 = _
          rw [n.1, Nat.mod_eq_of_lt hmode]
        have h1nx : 1 < s.A.nx := by have := hw.lo; simp only [Area.recLo] at this; omega
        refine .frame h1nx (fun i i1 i2 => tw.args i (by rw [e2] at i1; exact i1) (by rw [e3] at i2; exact i2)) ?_
        rw [e0]; exact fr0
      · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (tw.hd rfl).1
        obtain ⟨-, N, X, -, hX, -⟩ := dE_proj hv hT
        exact ⟨by rw [hX]; rfl, .closed ((lbr_proj hwf hv).symm.trans h0)⟩
  all_goals exact .throw

theorem z_frField (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm : 1 < s.mode) {j : Nat} (h1 : s.a ≤ j) (h2 : j < s.sb)
    (tw : Tw σ.store E O .disp s A₂) : RR (NR σ.store) (rFrField P s j) (rFrField P { s with A := A₂ } j) σ := by
  obtain ⟨w0, w1, w2, w3⟩ := frame_words tw.sim (h.base.fr.last hm).1
  have hE := tw.args j h1 h2
  have g2 := h.base.sb
  unfold rFrField
  dsimp only
  rw [tw.sim.hEq hE]
  refine .ite (fun _ => z_frBuilt hF hP hwf h.base hm tw.sim tw.fr) (fun g => ?_)
  have g0 : s.A.h j = 0 := Decidable.not_not.mp g
  have ho : O (s.A.p j) := ((tw.sim.slot hE).2.2 g0).2
  obtain ⟨r1, r2, r3, r4⟩ := tw.sim.recEq ho
  rw [tw.sim.pEq hE g0, r1, r2, r3, r4, w0, w2, w3]
  refine .ite (fun _ => z_frBuilt hF hP hwf h.base hm tw.sim tw.fr) (fun _ => .same fun τ σ₁ k1 => ?_)
  obtain ⟨rfl, rfl⟩ : τ = σ ∧ σ₁ = σ := by cases k1; exact ⟨rfl, rfl⟩
  refine .ite (fun _ => ?_) (fun hc => .pure ?_)
  · refine .bind (force_both hF hZ hwf h.base.wf (h.as.sl j h1 h2) (Store.Ext.refl _) tw.sim hE) fun q q' σ₂ k2 hq => ?_
    obtain ⟨v, A1⟩ := q
    obtain ⟨v', A1'⟩ := q'
    obtain ⟨e1, s1, B1, -⟩ := hq
    dsimp only at e1 s1 B1 ⊢
    subst e1
    exact z_frBuilt (s := { s with A := A1 }) hF hP B1.wf (h.built (Moves.built B1)).base hm (s1.ext (B1.keep 0).ext) (tw.fr.keep h.base.fr B1.low (Nat.le_refl _) fun _ hi => hi)
  · have hn : s.A.fSB s.mode - s.A.fA s.mode ≤ s.sb := Nat.le_of_not_lt fun h => hc (.inr h)
    obtain ⟨V, k3, k4, k5, _, _⟩ := h.base.fr.words hm
    cases tw.fr with
    | none h => omega
    | frame _ q1 q2 =>
      have s2 := tw.sim.copyDown (i := s.sb) (j := s.A.fSB s.mode) (s.A.fSB s.mode - s.A.fA s.mode) hn g2 (fun m hm => q1 _ (by omega) (by omega))
      have fr2 : FrE (s.A.copyDown s.sb (s.A.fSB s.mode) (s.A.fSB s.mode - s.A.fA s.mode)) (fun k => E k ∨ (s.sb - (s.A.fSB s.mode - s.A.fA s.mode) ≤ k ∧ k < s.sb)) (s.A.fMode s.mode) :=
        q2.words (fun o k => by unfold Area.r; rw [copyDown_rc]) fun _ => .inl
      have hl : (if s.A.rl (s.A.p j) = 0 then Lab.disp else Lab.ldisp) ≠ .round := by split <;> exact (nomatch ·)
      exact NR.tw id s2 (fun i i1 i2 => .inr ⟨i1, i2⟩) fr2 (fun _ => ⟨(tw.sim.place ho).2.1, (tw.sim.place ho).2.2.mono fun _ => .inl⟩) hl

theorem z_ctor (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (h : StR P σ.store 0 s) (hwf : σ.store.WF) (hm1 : s.mode ≠ 1) (tw : Tw σ.store E O .disp s A₂) :
    RR (NR σ.store) (rCtor P s) (rCtor P { s with A := A₂ }) σ := by
  unfold rCtor
  refine .same fun v σ₁ h1 => ?_
  obtain rfl := (Red.readS_ok.mp h1).2
  cases v
  case const c us =>
    dsimp only
    have hx : RR (fun a b σ' => b = a ∧ σ' = σ₁) (if s.mode = 0 then pure (P.sn, P.i) else do
        let (S, i, _) ← frameK s
        pure (S, i) : RM (Handle × Nat)) (if s.mode = 0 then pure (P.sn, P.i) else do
        let (S, i, _) ← frameK { s with A := A₂ }
        pure (S, i)) σ₁ := by
      refine .ite (fun _ => .pure ⟨rfl, rfl⟩) (fun h0 => ?_)
      rw [frameK_eq tw.sim (h.base.fr.last (by omega)).1]
      refine .same fun q σ₂ h2 => ?_
      rw [frameK_state h2]
      exact .pure ⟨rfl, rfl⟩
    refine .bind hx fun q q' σ₂ _ hq => ?_
    obtain ⟨rfl, rfl⟩ := hq
    refine .same fun o σ₃ h3 => ?_
    obtain ⟨e3, hj⟩ := ctorField_ok h3
    rw [← e3]
    cases o with
    | none => exact .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) (nomatch ·))
    | some j =>
      have hj := hj j rfl
      have g1 := h.base.a
      refine .ite (fun _ => ?_) (fun h0 => z_frField hF hP hZ h hwf (by have h0 : s.mode ≠ 0 := h0; omega) (Nat.le_add_right _ _) (by omega) tw)
      refine .bind (force_both hF hZ hwf h.base.wf (h.as.sl (s.a + j) (Nat.le_add_right _ _) (by omega)) (Store.Ext.refl _) tw.sim (tw.args _ (Nat.le_add_right _ _) (by omega)))
        fun q q' σ₄ h4 hq => ?_
      obtain ⟨v, A1⟩ := q
      obtain ⟨v', A1'⟩ := q'
      obtain ⟨e1, s1, B1, -⟩ := hq
      dsimp only at e1 s1 B1 ⊢
      subst e1
      exact .pure (NR.tw id s1 tw.args (tw.fr.keep h.base.fr B1.low (Nat.le_refl _) fun _ hi => hi) (nomatch ·) (nomatch ·))
  all_goals exact .throw

theorem z_frStop (hwf : σ.store.WF) (hb : Base P σ.store s) (hm : 1 < s.mode) (hs : Sim σ.store E O s.A A₂) (hf : FrE s.A E s.mode) :
    RR (NR σ.store) (rFrStop P s) (rFrStop P { s with A := A₂ }) σ := by
  unfold rFrStop
  rw [frameK_eq hs (hb.fr.last hm).1]
  exact .same fun q σ₁ h1 => .same fun _ σ₂ h2 => .same fun r σ₃ h3 => z_frRes hwf hb.fr hm hs hf

/-! ## The ends -/

theorem z_give (hF : FnsOK P) (hZ : FnsZero P) (hwf : σ.store.WF) (hb : Base P σ.store s) (ha : As P.fe σ.store s.A 0 (placeLo s.mode) s.A.nx s.sb s.a)
    (hs : Sim σ.store E O s.A A₂) (hE : ∀ i, s.a ≤ i → i < s.sb → E i) (hf : FrE s.A E s.mode) :
    RR (fun o o' _ => (o = none ∧ o' = none) ∨ ∃ A A' t, o = some { s with A := A, t := t, a := s.a + 1 } ∧ o' = some { s with A := A', t := t, a := s.a + 1 } ∧
      Sim σ.store E O A A' ∧ FrE A E s.mode) (rGive P s) (rGive P { s with A := A₂ }) σ := by
  unfold rGive
  refine .ite (fun _ => .pure (.inl ⟨rfl, rfl⟩)) (fun h0 => ?_)
  have h0 : s.a ≠ s.sb := h0
  have g := hb.a
  refine .bind (force_both hF hZ hwf hb.wf (ha.sl s.a (Nat.le_refl _) (by omega)) (Store.Ext.refl _) hs (hE _ (Nat.le_refl _) (by omega))) fun q q' σ₁ h1 hq => ?_
  obtain ⟨x, A1⟩ := q
  obtain ⟨x', A1'⟩ := q'
  obtain ⟨e1, s1, B1, -⟩ := hq
  dsimp only at e1 s1 B1 ⊢
  subst e1
  exact .same fun t σ₂ h2 => .pure (.inr ⟨A1, A1', t, rfl, rfl, s1, hf.keep hb.fr B1.low (Nat.le_refl _) fun _ hi => hi⟩)

theorem z_build (hF : FnsOK P) (hZ : FnsZero P) {l l' : Lab} (hs : Safe P σ.store l s) (hh : HeadR P.fe σ.store 0 0 s) (hwf : σ.store.WF) (hl : l.hd = true) (hl' : l'.hd = false)
    (hr : l' ≠ .round) (tw : Tw σ.store E O l s A₂) :
    RR (NR σ.store) (P.C.inst s.A s.t s.e >>= fun q => (pure (l', { s with A := q.2, t := q.1 }) : RM Next)) (P.C.inst A₂ s.t s.e >>= fun q => (pure (l', { s with A := q.2, t := q.1 }) : RM Next)) σ := by
  obtain ⟨hd, -⟩ := hh.hd hwf
  refine .bind (hZ.inst (Store.Ext.refl _) hwf hs.wf hd tw.sim (tw.hd hl).1 (tw.hd hl).2) fun q q' σ₁ h1 hq => ?_
  obtain ⟨hB, -⟩ := inst_head hF h1 hwf hs.wf hd
  obtain ⟨v, A1⟩ := q
  obtain ⟨v', A1'⟩ := q'
  obtain ⟨e1, s1⟩ := hq
  dsimp only at e1 s1 hB ⊢
  subst e1
  exact .pure (NR.tw id s1 tw.args (tw.fr.keep hs.fr hB.low (Nat.le_refl _) fun _ hi => hi) (fun h => by rw [hl'] at h; cases h) hr)

/-! ## A step -/

theorem z_step (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hs : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (ht : Twin σ.store l s A₂) :
    RR (NR σ.store) (wmStep P l s) (wmStep P l { s with A := A₂ }) σ := by
  by_cases hrd : l = .round
  · subst hrd
    obtain ⟨hc, hm⟩ := hs.at'
    unfold Twin at ht
    rw [ite_eq_left rfl] at ht
    obtain ⟨l1, l2, l3, l4⟩ := ht
    obtain ⟨T, hT', -⟩ := hc.dec
    refine .ite (fun _ => .throw) (fun _ => .pure ?_)
    exact NR.tw (l' := .disp) (s' := rRound s) id (Sim.start l1 l2 l3 l4) (fun i i1 i2 => absurd (Nat.lt_of_le_of_lt i1 i2) (Nat.lt_irrefl _))
      (.none (by show s.mode ≤ 1; omega)) (fun _ => ⟨by show (σ.store.decodeE s.t).isSome; rw [hT']; rfl, .closed hc.lbr⟩) (nomatch ·)
  obtain ⟨E, O, tw⟩ := ht.tw hrd
  have hb := hs.base
  cases l with
  | round => exact absurd rfl hrd
  | frHand => exact .throw
  | ret f => exact .throw
  | disp =>
    have h := StR.ofHead hwf hb hs.at'
    have out : ∀ {l' : Lab}, l' ≠ .round → RR (NR σ.store) (pure (l', s) : RM Next) (pure (l', { s with A := A₂ })) σ := fun hl =>
      .pure (NR.tw id tw.sim tw.args tw.fr (fun _ => tw.hd rfl) hl)
    refine .same fun v σ₁ h1 => ?_
    obtain ⟨hv, e1⟩ := Red.readS_ok.mp h1
    rw [e1]
    cases v with
    | app f x => exact z_app hF hZ h hwf hv tw
    | const n us => exact z_const hF hZ h hwf (lbr_const hwf hv) tw
    | lam a b => exact z_lam h hwf tw
    | letE a v b => exact z_let h hwf hv tw
    | bvar j => exact z_bvar h hwf hv rfl tw
    | proj S i x =>
      refine .ite (fun _ => out (nomatch ·)) (fun _ => .same fun n σ₂ h2 => ?_)
      obtain ⟨rfl, rfl⟩ := lbrM_inv h2
      exact .ite (fun _ => out (nomatch ·)) (fun _ => z_projOpen hF hZ h hwf hT hv tw)
    | _ => exact out (nomatch ·)
  | ldisp =>
    obtain ⟨hh, hL⟩ := hs.at'
    have h := StR.ofHead hwf hb hh
    refine .same fun v σ₁ h1 => ?_
    obtain ⟨hv, e1⟩ := Red.readS_ok.mp h1
    rw [e1]
    cases v with
    | app f x => exact z_lapp hF h hL hwf hT hv tw
    | lam a b => exact z_llam hF h hL hwf hT tw
    | letE a v b => exact z_llet hF h hL hwf hT hv tw
    | bvar j => exact z_bvar h hwf hv rfl tw
    | _ => exact z_lconv hF h hL hwf hT rfl tw
  | clink => exact (stay_clink hF.askRaw).mono fun _ _ _ _ h => h.nr (tw.to rfl)
  | lim => exact (stay_lim hF.askRaw).mono fun _ _ _ _ h => h.nr (tw.to rfl)
  | recr => exact z_recr hF hZ (StR.ofHead hwf hb hs.at'.1) hwf (tw.to rfl)
  | ctor => exact z_ctor hF hP hZ (StR.ofHead hwf hb hs.at'.1) hwf hs.at'.2.1 (tw.to rfl)
  | pk => exact z_pk (StR.ofHead hwf hb hs.at'.1) hwf hs.at'.2.1 (tw.to rfl)
  | frStop => exact z_frStop hwf hb hs.at'.2 tw.sim tw.fr
  | hand => exact z_build hF hZ hs hs.at' hwf rfl rfl (nomatch ·) tw
  | stopT =>
    obtain ⟨-, X, hX⟩ := hs.at'
    refine .bind (z_give hF hZ hwf hb (.of_argsR hX) tw.sim tw.args tw.fr) fun o o' σ₁ _ hq => ?_
    rcases hq with ⟨rfl, rfl⟩ | ⟨A, A', t, rfl, rfl, s1, f1⟩
    · exact .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·))) (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·)))
    · exact .pure (NR.tw id s1 (fun i (i1 : s.a + 1 ≤ i) i2 => tw.args i (by omega) i2) f1 (nomatch ·) (nomatch ·))
  | handT =>
    obtain ⟨-, X, hX⟩ := hs.at'
    refine .bind (z_give hF hZ hwf hb (.of_argsR hX) tw.sim tw.args tw.fr) fun o o' σ₁ _ hq => ?_
    rcases hq with ⟨rfl, rfl⟩ | ⟨A, A', t, rfl, rfl, s1, f1⟩
    · refine .ite (fun _ => .same fun _ σ₂ h1 => .same fun r σ₃ h2 => .same fun _ σ₄ h3 => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·))) (fun _ => ?_)
      exact .ite (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·))) (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·)))
    · exact .pure (NR.tw id s1 (fun i (i1 : s.a + 1 ≤ i) i2 => tw.args i (by omega) i2) f1 (nomatch ·) (nomatch ·))
  | old =>
    have out : ∀ {l' : Lab} {v : Handle} {n : Nat} {τ : RState}, l'.hd = false → l' ≠ .round →
        RR (NR σ.store) (pure (l', { s with t := v, n := n }) : RM Next) (pure (l', { s with A := A₂, t := v, n := n })) τ := fun h1 h2 =>
      .pure (NR.tw id tw.sim tw.args tw.fr (fun h => by rw [h1] at h; cases h) h2)
    unfold wmStep rOld
    refine .ite (fun _ => .throw) (fun _ => .same fun _ _ _ => .same fun e σ₁ h1 => .same fun o σ₂ h2 => ?_)
    cases o with
    | some v => exact .same fun _ _ _ => .same fun b σ₃ h3 => .ite (fun _ => out rfl (nomatch ·)) (fun _ => out rfl (nomatch ·))
    | none =>
      refine .same fun o σ₃ h3 => ?_
      cases o with
      | some v => exact .same fun _ _ _ => out rfl (nomatch ·)
      | none => exact .same fun _ _ _ => out rfl (nomatch ·)
  | again =>
    refine .same fun n σ₁ h1 => .ite (fun _ => .pure fun hx _ => ?_) (fun _ => .pure (NR.tw id tw.sim tw.args tw.fr (nomatch ·) (nomatch ·)))
    refine ⟨A₂, rfl, ?_⟩
    unfold Twin
    rw [ite_eq_left rfl]
    exact ⟨tw.sim.wf₁.hp, tw.sim.wf₁.rc, tw.sim.wf₂.hp, tw.sim.wf₂.rc⟩
  | _ => exact z_build hF hZ hs hs.at' hwf rfl rfl (nomatch ·) tw

/-- **A step from two states that cannot be told apart.** -/
theorem twin_step (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hs : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (ht : Twin σ.store l s A₂)
    {l' : Lab} {s' : MS} {σ' : RState} (hr : wmStep P l s σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store) (hlive : (σ'.store.decodeE s'.t).isSome) :
    ∃ A₂', wmStep P l { s with A := A₂ } σ = .ok ((l', { s' with A := A₂' }), σ') ∧ Twin σ'.store l' s' A₂' := by
  obtain ⟨n', h1, h2⟩ := z_step hF hP hZ hs hwf hT ht _ _ hr
  obtain ⟨A₂', rfl, h3⟩ := h2 hx hlive
  exact ⟨A₂', h1, h3⟩

/-- **The answer of a structure that was handed over inside a frame**, for two states that cannot be told apart. `st`: the store at the hand-over. -/
theorem twin_frRes {st : Store} (hs : Safe P st .frHand s) (hwf : st.WF) (ht : Twin st .frHand s A₂) {r : Option Handle} {l' : Lab} {s' : MS} {σ' : RState}
    (hr : rFrRes P s r σ = .ok ((l', s'), σ')) (hx : st.Ext σ'.store) (hlive : (σ'.store.decodeE s'.t).isSome) :
    ∃ A₂', rFrRes P { s with A := A₂ } r σ = .ok ((l', { s' with A := A₂' }), σ') ∧ Twin σ'.store l' s' A₂' := by
  obtain ⟨E, O, tw⟩ := ht.tw (nomatch ·)
  obtain ⟨n', h1, h2⟩ := z_frRes hwf hs.fr hs.at'.2 tw.sim tw.fr _ _ hr
  obtain ⟨A₂', rfl, h3⟩ := h2 hx hlive
  exact ⟨A₂', h1, h3⟩

end Steps

/-! ## The runs -/

/-- **What a step gives beside its answer**: the store grows, the table's names stay, and what holds at a label holds at the next one. -/
def StepSafe (P : WmP) : Prop :=
  ∀ {l l' : Lab} {s s' : MS} {σ σ' : RState}, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store → wmStep P l s σ = .ok ((l', s'), σ') →
    σ.store.Ext σ'.store ∧ σ'.store.WF ∧ TabOK P.fe σ'.store ∧ Safe P σ'.store l' s'

/-- **The same for a structure that is handed over inside a frame**: the whole run of `wm_proj` on it, then the frame's end. -/
def FrameSafe (P : WmP) : Prop :=
  ∀ {s s' : MS} {σ σ₁ σ' : RState} {S x : Handle} {i : Nat} {r : Option Handle} {l' : Lab}, Safe P σ.store .frHand s → σ.store.WF → TabOK P.fe σ.store →
    frameK s σ = .ok ((S, i, x), σ) → wmProjH P x S i σ = .ok (r, σ₁) → rFrRes P s r σ₁ = .ok ((l', s'), σ') →
    σ.store.Ext σ'.store ∧ σ'.store.WF ∧ TabOK P.fe σ'.store ∧ Safe P σ'.store l' s'

theorem HeadR.live {fe : EnvV} {st : Store} {lo : Nat} {L : Handle} {s : MS} (h : HeadR fe st lo L s) : (st.decodeE s.t).isSome := by
  obtain ⟨T, _, _, _, h, _⟩ := h; rw [h]; rfl

theorem Clo.live {st : Store} {t : Handle} (h : Clo st t) : (st.decodeE t).isSome := by
  obtain ⟨T, h, _⟩ := h.dec; rw [h]; rfl

/-- The head is a node at every label. -/
theorem Safe.live {P : WmP} {st : Store} {l : Lab} {s : MS} (h : Safe P st l s) : (st.decodeE s.t).isSome := by
  have h' := h.at'
  cases l with
  | ldisp | clink | recr | ctor | lim | pk => exact HeadR.live h'.1
  | round => exact h'.1.live
  | stopT | frStop | handT | old | again | frHand => exact h'.1
  | ret f => exact h'
  | _ => exact HeadR.live h'

/-- The loop, one round: `f`, `g` for the two runs inside. -/
theorem z_loop {P : WmP} (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hS : StepSafe P) (hS' : FrameSafe P) :
    ∀ (l : Lab) (s : MS) (σ : RState) (v : Handle × Bool) (σ' : RState), wmLoop P l s σ = .ok (v, σ') → ∀ A₂, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store →
      Twin σ.store l s A₂ → wmLoop P l { s with A := A₂ } σ = .ok (v, σ') := by
  have key := wmLoop.mutual_fixpoint_induct
    (motive_1 := fun f => ∀ (Q : WmP) (l : Lab) (s : MS) (σ : RState) (v : Handle × Bool) (σ' : RState), f Q l s σ = .ok (v, σ') →
      wmLoop Q l s σ = .ok (v, σ') ∧ (Q = P → ∀ A₂, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store → Twin σ.store l s A₂ → wmLoop P l { s with A := A₂ } σ = .ok (v, σ')))
    (motive_2 := fun g => ∀ (Q : WmP) (pe S : Handle) (i : Nat) (σ : RState) (v : Option Handle) (σ' : RState), g Q pe S i σ = .ok (v, σ') → wmProjH Q pe S i σ = .ok (v, σ'))
    (RM.admissible_runs3 _) (RM.admissible_runs4 _) ?_ ?_
  · exact fun l s σ v σ' h => (key.1 P l s σ v σ' h).2 rfl
  · intro f g ihf ihg Q l s σ v σ' hr
    cases l with
    | ret b =>
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨wmLoop_ret _ _ _ _, fun hQ A₂ _ _ _ _ => wmLoop_ret _ _ _ _⟩
    | frHand =>
      obtain ⟨⟨S, i, x⟩, σ₁, h1, hr⟩ := RM.bind_ok.mp hr
      have e1 := frameK_state h1
      rw [e1] at h1 hr
      obtain ⟨r, σ₂, h2, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨⟨l', s'⟩, σ₃, h3, hr⟩ := RM.bind_ok.mp hr
      have h2 := ihg _ _ _ _ _ _ _ h2
      have hr := ihf _ _ _ _ _ _ hr
      refine ⟨(wmLoop_frHand h1 h2 h3).trans hr.1, fun hQ A₂ hs hwf hT ht => ?_⟩
      subst hQ
      obtain ⟨x3, w3, T3, S3⟩ := hS' hs hwf hT h1 h2 h3
      obtain ⟨A₂', k1, k2⟩ := twin_frRes hs hwf ht h3 x3 S3.live
      obtain ⟨E, O, tw⟩ := ht.tw (nomatch ·)
      have h1' : frameK { s with A := A₂ } σ = .ok ((S, i, x), σ) := by rw [frameK_eq tw.sim (hs.fr.last hs.at'.2).1]; exact h1
      exact (wmLoop_frHand h1' h2 k1).trans (hr.2 rfl A₂' S3 w3 T3 k2)
    | _ =>
      obtain ⟨⟨l', s'⟩, σ₁, h1, hr⟩ := RM.bind_ok.mp hr
      have hr := ihf _ _ _ _ _ _ hr
      refine ⟨(wmLoop_step h1).trans hr.1, fun hQ A₂ hs hwf hT ht => ?_⟩
      subst hQ
      obtain ⟨x3, w3, T3, S3⟩ := hS hs hwf hT h1
      obtain ⟨A₂', k1, k2⟩ := twin_step hF hP hZ hs hwf hT ht h1 x3 S3.live
      exact (wmLoop_step k1).trans (hr.2 rfl A₂' S3 w3 T3 k2)
  · intro f ihf Q pe S i σ v σ' hr
    have old : ∀ {τ : RState}, RR (fun a b _ => b = a) (do
        let w ← Q.k.whnf Q.d pe
        reduceProjCoreH Q.fe S i w) (do
        let w ← Q.k.whnf Q.d pe
        reduceProjCoreH Q.fe S i w) τ := .refl fun _ _ _ => rfl
    have go : ∀ {τ : RState}, RR (fun a b _ => b = a) (do
        if 1 < (← Q.C.seenBy pe (i % 2 ^ 32)) then (do
          let w ← Q.k.whnf Q.d pe
          reduceProjCoreH Q.fe S i w) else
        if !(← Q.C.enter) then (do
          let w ← Q.k.whnf Q.d pe
          reduceProjCoreH Q.fe S i w) else
        let (v, b) ← f { Q with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
        Q.C.leave
        if b then pure (some v) else do
          putUM Q.fe Q.eager .whnf pe v
          reduceProjCoreH Q.fe S i v : RM (Option Handle)) (do
        if 1 < (← Q.C.seenBy pe (i % 2 ^ 32)) then (do
          let w ← Q.k.whnf Q.d pe
          reduceProjCoreH Q.fe S i w) else
        if !(← Q.C.enter) then (do
          let w ← Q.k.whnf Q.d pe
          reduceProjCoreH Q.fe S i w) else
        let (v, b) ← wmLoop { Q with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
        Q.C.leave
        if b then pure (some v) else do
          putUM Q.fe Q.eager .whnf pe v
          reduceProjCoreH Q.fe S i v) τ := by
      intro τ
      refine .same fun n σ₁ h1 => .ite (fun _ => old) (fun _ => .same fun b σ₂ h2 => .ite (fun _ => old) (fun _ => ?_))
      refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, (ihf _ _ _ _ _ _ h).1, rfl⟩) fun q q' σ₃ _ hq => ?_
      subst hq
      exact .refl fun _ _ _ => rfl
    revert v σ'
    suffices H : RR (fun a b _ => b = a) _ (wmProjH Q pe S i) σ from fun v σ' hr => by
      obtain ⟨v', h1, rfl⟩ := H v σ' hr
      exact h1
    rw [wmProjH]
    dsimp only
    refine .same fun o σ₁ h1 => ?_
    cases o with
    | some w => exact .refl fun _ _ _ => rfl
    | none =>
      refine .same fun n σ₂ h2 => .ite (fun _ => old) (fun _ => .same fun hd σ₃ h3 => .same fun w σ₄ h4 => ?_)
      cases w with
      | proj S' i' x => exact go
      | const n us =>
        refine .same fun w' σ₅ h5 => ?_
        cases w' with
        | const n' us' =>
          refine .same fun o σ₆ h6 => .ite (fun _ => go) (fun _ => .same fun o' σ₇ h7 => ?_)
          cases o' with
          | some v => exact .refl fun _ _ _ => rfl
          | none => exact go
        | _ => exact go
      | app a b =>
        refine .same fun w' σ₅ h5 => ?_
        cases w' with
        | const n' us' =>
          refine .same fun o σ₆ h6 => .ite (fun _ => go) (fun _ => .same fun o' σ₇ h7 => ?_)
          cases o' with
          | some v => exact .refl fun _ _ _ => rfl
          | none => exact go
        | _ => exact go
      | _ => exact old

section Whole

variable {P : WmP} {σ : RState}

/-- **What stood in the area before a run does not matter**: a run over the words `A₁` that answers is a run over `A₂` with the same answer and state. `hs`:
what holds of the start, once the area is taken. -/
theorem wmRunG_ok (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hS : StepSafe P) (hS' : FrameSafe P) {A₁ A₂ : Area} {t : Handle} (h2 : A₂.hp.length = 2048) (h3 : A₂.rc.length = 4140)
    (hs : ∀ {b : Bool} {τ : RState}, P.C.enter σ = .ok (b, τ) → Safe P τ.store .round (wmStart A₁ t) ∧ τ.store.WF ∧ TabOK P.fe τ.store)
    {v : Option (Handle × Bool)} {σ' : RState} (h : wmRunG P A₁ t σ = .ok (v, σ')) : wmRunG P A₂ t σ = .ok (v, σ') := by
  have H : RR (fun a b _ => b = a) (wmRunG P A₁ t) (wmRunG P A₂ t) σ := by
    unfold wmRunG
    refine .same fun b σ₁ h1 => .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => ?_)
    obtain ⟨g1, g2, g3⟩ := hs h1
    refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, z_loop hF hP hZ hS hS' _ _ _ _ _ h A₂ g1 g2 g3 ?_, rfl⟩) fun q q' σ₃ _ hq => ?_
    · unfold Twin; rw [ite_eq_left rfl]; exact ⟨g1.wf.hp, g1.wf.rc, h2, h3⟩
    · subst hq; exact .refl fun _ _ _ => rfl
  obtain ⟨v', k1, rfl⟩ := H v σ' h
  exact k1

/-- **The same for `wm_core`.** `args`: closed nodes, at most as many as there are slots. -/
theorem wmCoreG_ok (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hS : StepSafe P) (hS' : FrameSafe P) {A₁ A₂ : Area} {b L : Handle} {args : List Handle} {i : Nat} (hw₁ : A₁.Wf) (hw₂ : A₂.Wf)
    (hs : ∀ {c : Bool} {τ : RState}, P.C.enter σ = .ok (c, τ) → Safe P τ.store (if L = 0 then .disp else .ldisp) (wmCoreStart A₁ b L args i) ∧ τ.store.WF ∧ TabOK P.fe τ.store ∧
      (∀ x ∈ args, Clo τ.store x) ∧ τ.store.lbr b ≤ i ∧ i ≤ args.length)
    {v : Option Handle} {σ' : RState} (h : wmCoreG P A₁ b L args i σ = .ok (v, σ')) : wmCoreG P A₂ b L args i σ = .ok (v, σ') := by
  have H : RR (fun a b _ => b = a) (wmCoreG P A₁ b L args i) (wmCoreG P A₂ b L args i) σ := by
    unfold wmCoreG
    refine .ite (fun _ => .refl fun _ _ _ => rfl) (fun hl => ?_)
    refine .same fun n σ₁ h1 => ?_
    obtain ⟨-, rfl⟩ := lbrM_inv h1
    refine .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => .same fun c σ₂ h2 => .ite (fun _ => .refl fun _ _ _ => rfl) (fun _ => ?_))
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs h2
    have hl : args.length ≤ 512 := Nat.le_of_not_lt hl
    have hn : Area.nSlots = 1024 := rfl
    refine .bind (Q := fun a b _ => b = a) (fun v σ' h => ⟨v, z_loop hF hP hZ hS hS' _ _ _ _ _ h _ g1 g2 g3 ?_, rfl⟩) fun q q' σ₃ _ hq => ?_
    · have s0 := Sim.start (st := σ₂.store) hw₁.hp hw₁.rc hw₂.hp hw₂.rc
      have hzl : ((args.take i).reverse ++ (args.drop i).reverse).length = args.length := by
        rw [List.length_append, List.length_reverse, List.length_reverse, List.length_take, List.length_drop]; omega
      have s1 := s0.fillDown ((args.take i).reverse ++ (args.drop i).reverse) (i := Area.nSlots) (by rw [hzl]; omega) (Nat.le_refl _)
        (fun x hx => clo_bounds g2 (g4 x (by
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_of_mem_take (List.mem_reverse.mp h)
          · exact List.mem_of_mem_drop (List.mem_reverse.mp h))))
      rw [hzl] at s1
      have e : ∀ (xs : List Handle) (A : Area) (k : Nat), ({ A.fillDown k xs with nx := Area.recLo } : Area) = ({ A with nx := Area.recLo } : Area).fillDown k xs := by
        intro xs
        induction xs with
        | nil => intro A k; rfl
        | cons x xs ih => intro A k; exact ih (A.setH (k - 1) x) (k - 1)
      refine Tw.twin (E := fun k => False ∨ (Area.nSlots - args.length ≤ k ∧ k < Area.nSlots)) (O := fun _ => False) ⟨?_, fun k k1 k2 => ?_, .none (Nat.le_refl _), fun _ => ⟨g1.live, fun j hj => ?_⟩⟩ (by split <;> exact (nomatch ·))
      · show Sim _ _ _ ({ A₁.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse) with nx := Area.recLo } : Area)
          ({ A₂.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse) with nx := Area.recLo } : Area)
        rw [e, e]; exact s1
      · have k1 : Area.nSlots - args.length ≤ k := k1
        have k2 : k < Area.nSlots - i := k2
        exact .inr ⟨k1, by omega⟩
      · have hj : j < σ₂.store.lbr b := hj
        show False ∨ (Area.nSlots - args.length ≤ Area.nSlots - 1 - j ∧ Area.nSlots - 1 - j < Area.nSlots)
        exact .inr (by omega)
    · subst hq; exact .refl fun _ _ _ => rfl
  obtain ⟨v', k1, rfl⟩ := H v σ' h
  exact k1

theorem zero_wf : Area.zero.Wf :=
  ⟨List.length_replicate, List.length_replicate, Nat.le_refl _, by show Area.recLo ≤ _; decide, by show Area.recLo % 16 = 0; decide⟩

/-- **A run over the words that stand in the memory is `wmRunH`.** -/
theorem wmRunH_of (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hS : StepSafe P) (hS' : FrameSafe P) {A : Area} {t : Handle}
    (hs : ∀ {b : Bool} {τ : RState}, P.C.enter σ = .ok (b, τ) → Safe P τ.store .round (wmStart A t) ∧ τ.store.WF ∧ TabOK P.fe τ.store)
    {v : Option (Handle × Bool)} {σ' : RState} (h : wmRunG P A t σ = .ok (v, σ')) : wmRunH P t σ = .ok (v, σ') :=
  wmRunG_ok hF hP hZ hS hS' zero_wf.hp zero_wf.rc hs h

/-- **A run of `wm_core` over the words that stand in the memory is `wmCoreH`.** -/
theorem wmCoreH_of (hF : FnsOK P) (hP : PutExt P) (hZ : FnsZero P) (hS : StepSafe P) (hS' : FrameSafe P) {A : Area} {b L : Handle} {args : List Handle} {i : Nat} (hw : A.Wf)
    (hs : ∀ {c : Bool} {τ : RState}, P.C.enter σ = .ok (c, τ) → Safe P τ.store (if L = 0 then .disp else .ldisp) (wmCoreStart A b L args i) ∧ τ.store.WF ∧ TabOK P.fe τ.store ∧
      (∀ x ∈ args, Clo τ.store x) ∧ τ.store.lbr b ≤ i ∧ i ≤ args.length)
    {v : Option Handle} {σ' : RState} (h : wmCoreG P A b L args i σ = .ok (v, σ')) : wmCoreH P b L args i σ = .ok (v, σ') :=
  wmCoreG_ok hF hP hZ hS hS' hw zero_wf hs h

end Whole

end ConLecheX86.Link.Head
