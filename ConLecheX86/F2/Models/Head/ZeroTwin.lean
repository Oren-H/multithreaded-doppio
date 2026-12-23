module

public import ConLecheX86.F2.Models.Head.ZeroSim

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

/-! ## The frames -/

/-- The arguments that wait at the frames are in `E`. -/
inductive FrE (A : Area) (E : Nat → Prop) : Nat → Prop
  | none {mode : Nat} : mode ≤ 1 → FrE A E mode
  | frame {o : Nat} : 1 < o → (∀ i, A.fA o ≤ i → i < A.fSB o → E i) → FrE A E (A.fMode o) → FrE A E o

section Frames

variable {fe : EnvV} {st st' : Store} {A A' : Area} {E E' : Nat → Prop} {b bt mode : Nat}

theorem placeLo_le_add {m n : Nat} (h : m ≤ n) (hn : 1 < n) : placeLo m ≤ n + 16 := by unfold placeLo; split <;> omega

/-- The frames' words as before, the set not smaller. -/
theorem FrE.keep (hr : FrR fe st A b mode) (h : FrE A E mode) (hw : ∀ o k, Area.recLo ≤ o → o % 16 = 0 → o < bt → k < 4 → A'.r o k = A.r o k)
    (hb : placeLo mode ≤ bt) (hE : ∀ i, E i → E' i) : FrE A' E' mode := by
  induction hr with
  | none h0 => exact .none h0
  | @frame b o S i x af sbf V h1 h2 _ _ _ _ _ _ _ _ h3 _ _ ih =>
    cases h with
    | none h => omega
    | frame _ g1 g2 =>
      have hb' : o + 16 ≤ bt := by unfold placeLo at hb; rw [ite_eq_right (by omega)] at hb; exact hb
      have e : ∀ k, k < 4 → A'.r o k = A.r o k := fun k hk => hw o k h2.lo h2.al (by omega) hk
      have e0 : A'.fMode o = A.fMode o := e 0 (by omega)
      refine .frame h1 (fun i hi hi' => hE i (g1 i ?_ ?_)) ?_
      · unfold Area.fA at hi ⊢; rw [← e 2 (by omega)]; exact hi
      · unfold Area.fSB at hi' ⊢; rw [← e 3 (by omega)]; exact hi'
      · rw [e0]; exact ih g2 (Nat.le_trans (placeLo_le_add (Nat.le_of_lt h3) h1) hb')

/-- The frame's words by name. -/
theorem FrR.words (h : FrR fe st A b mode) (hm : 1 < mode) : ∃ V : List Expr, A.fA mode ≤ A.fSB mode ∧ A.fSB mode ≤ Area.nSlots ∧ b ≤ A.fA mode ∧
    ArgsR GdS (LvS fe) st A (A.fSB mode) (placeLo (A.fMode mode)) mode (A.fSB mode) (A.fA mode) V ∧ FrR fe st A (A.fSB mode) (A.fMode mode) := by
  cases h with
  | none h => omega
  | @frame _ _ S i x af sbf V _ _ _ _ h5 h6 h7 h8 h9 h10 _ _ h13 =>
    have e1 : A.fA mode = af := by unfold Area.fA; rw [h5, Area.ix_off]
    have e2 : A.fSB mode = sbf := by unfold Area.fSB; rw [h6, Area.ix_off]
    rw [e1, e2]
    exact ⟨V, h8, h9, h7, h10, h13⟩

/-- **The end of a frame**: what can be named again is what the records below the frame's place name. -/
theorem Sim.pop {O : Nat → Prop} {A₁ A₂ : Area} (h : Sim st E O A₁ A₂) (hx : st.Ext st') (hwf : st'.WF) (hr : FrR fe st' A₁ b mode) (hf : FrE A₁ E mode)
    (hm : 1 < mode) : ∃ E' O', Sim st E' O' { A₁ with nx := mode } { A₂ with nx := mode } ∧ (∀ i, A₁.fA mode ≤ i → i < A₁.fSB mode → E' i) ∧
      FrE { A₁ with nx := mode } E' (A₁.fMode mode) := by
  obtain ⟨hmade, hlt⟩ := hr.last hm
  have hml := hmade.lo; have hma := hmade.al; have hmh := hmade.hi
  have hwf1 := h.wf₁; have hwf2 := h.wf₂
  have rel := relOK_safe fe
  let E' : Nat → Prop := fun i => E i ∧ ∃ lo bt X, SlotR GdS (LvS fe) st' A₁ lo bt mode i X
  let O' : Nat → Prop := fun q => O q ∧ q < mode ∧ ∃ lo bt X, RecR GdS (LvS fe) st' A₁ lo bt q X
  have low : ∀ {b' m : Nat}, FrR fe st' A₁ b' m → m ≤ mode → FrE A₁ E m → FrE { A₁ with nx := mode } E' m := by
    intro b' m hr'
    induction hr' with
    | none h => intro _ _; exact .none h
    | @frame b o S i x af sbf V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih =>
      intro hle hf'
      cases hf' with
      | none h => omega
      | frame _ g1 g2 =>
        refine .frame h1 (fun i hi hi' => ⟨g1 i hi hi', ?_⟩) (ih (by omega) g2)
        have e1 : A₁.fA o = af := by unfold Area.fA; rw [h5, Area.ix_off]
        have e2 : A₁.fSB o = sbf := by unfold Area.fSB; rw [h6, Area.ix_off]
        have hi : af ≤ i := by rw [← e1]; exact hi
        have hi' : i < sbf := by rw [← e2]; exact hi'
        obtain ⟨Y, hY⟩ := h10.at hi hi'
        exact ⟨_, _, Y, hY.monoHi hle⟩
  refine ⟨E', O', ⟨⟨hwf1.hp, hwf1.rc, hml, by show mode ≤ _; have := hwf1.hi; omega, hma⟩, ⟨hwf2.hp, hwf2.rc, hml, by show mode ≤ _; have := hwf1.hi; omega, hma⟩, rfl,
    fun ho hk => h.made ⟨ho.lo, by have : _ + 16 ≤ mode := ho.hi; omega, ho.al⟩ hk, fun {i} hi => ?_, fun {q} hq => ?_⟩, ?_, ?_⟩
  · obtain ⟨hi, lo, bt, X, hS⟩ := hi
    obtain ⟨g1, g2, g3⟩ := h.slot hi
    refine ⟨g1, g2, fun h0 => ⟨(g3 h0).1, (g3 h0).2, ?_⟩⟩
    cases hS with
    | node _ g _ _ => exact absurd h0 g
    | rcd _ _ _ g4 g5 => exact ⟨g4, _, _, _, g5⟩
  · obtain ⟨hq, hqm, lo, bt, X, hR⟩ := hq
    obtain ⟨g1, g2, g3⟩ := h.place hq
    refine ⟨⟨g1.lo, by show q + 16 ≤ mode; have := g1.al; omega, g1.al⟩, g2, fun j hj => ⟨g3 j hj, ?_⟩⟩
    obtain @⟨_, e, T, T', V, _, k1, k2, k3, k4, k5, k6, _⟩ := hR
    obtain ⟨T₀, hT₀⟩ := Option.isSome_iff_exists.mp g2
    have hj' : j < st.lbr (A₁.rt q) := hj
    rw [← lbr_ext hx hT₀] at hj'
    have hjV : j < V.length := Nat.lt_of_lt_of_le hj' (head_range hwf k1 k2 k3 k6)
    obtain ⟨-, -, k7⟩ := k5.get (List.getElem?_eq_getElem hjV)
    have e1 : Area.ix (({ A₁ with nx := mode } : Area).rtop q) = e := by show Area.ix (A₁.rtop q) = e; rw [k4, Area.ix_off]
    rw [e1]
    exact ⟨_, _, _, k7.monoHi (Nat.le_of_lt hqm)⟩
  · intro i hi hi'
    cases hf with
    | none h => omega
    | frame _ g1 _ =>
      obtain ⟨V, _, _, _, k1, _⟩ := hr.words hm
      obtain ⟨Y, hY⟩ := k1.at hi hi'
      exact ⟨g1 i hi hi', _, _, Y, hY⟩
  · obtain ⟨_, _, _, _, _, k2⟩ := hr.words hm
    cases hf with
    | none h => omega
    | frame _ _ g2 => exact low k2 (Nat.le_of_lt hlt) g2

end Frames

/-! ## Two states -/

/-- The labels at which the head stands under its environment. -/
def Lab.hd : Lab → Bool
  | .disp | .ldisp | .clink | .lim | .recr | .ctor | .pk | .stop | .hand => true
  | _ => false

/-- What two areas have in common at the label `l`. -/
structure Tw (st : Store) (E O : Nat → Prop) (l : Lab) (s : MS) (A₂ : Area) : Prop where
  sim : Sim st E O s.A A₂
  args : ∀ i, s.a ≤ i → i < s.sb → E i
  fr : FrE s.A E s.mode
  hd : l.hd = true → (st.decodeE s.t).isSome ∧ Cov st E s.t s.e

/-- **The state `s` and the same state over the area `A₂` cannot be told apart** at the label `l`. Before a round nothing is known of the words. -/
def Twin (st : Store) (l : Lab) (s : MS) (A₂ : Area) : Prop :=
  if l = .round then s.A.hp.length = 2048 ∧ s.A.rc.length = 4140 ∧ A₂.hp.length = 2048 ∧ A₂.rc.length = 4140 else ∃ E O, Tw st E O l s A₂

/-- Two answers of a step from the store `st₀`, if the store has grown and the new head is a node. -/
def NR (st₀ : Store) (n n' : Next) (σ' : RState) : Prop :=
  st₀.Ext σ'.store → (σ'.store.decodeE n.2.t).isSome → ∃ A₂', n' = (n.1, { n.2 with A := A₂' }) ∧ Twin σ'.store n.1 n.2 A₂'

section Out

variable {st st₀ : Store} {E O : Nat → Prop} {l : Lab} {s : MS} {A₂ : Area} {σ σ' : RState}

theorem Tw.ext {st' : Store} (h : Tw st E O l s A₂) (hx : st.Ext st') : Tw st' E O l s A₂ :=
  ⟨h.sim.ext hx, h.args, h.fr, fun hl => ⟨isSome_ext hx (h.hd hl).1, (h.hd hl).2.ext hx (h.hd hl).1⟩⟩

theorem Tw.twin (h : Tw st E O l s A₂) (hl : l ≠ .round) : Twin st l s A₂ := by unfold Twin; rw [ite_eq_right hl]; exact ⟨E, O, h⟩

theorem Twin.tw (h : Twin st l s A₂) (hl : l ≠ .round) : ∃ E O, Tw st E O l s A₂ := by unfold Twin at h; rw [ite_eq_right hl] at h; exact h

/-- An answer, from what holds at a store between the first and the last. -/
theorem NR.of (h : Tw st E O l s A₂) (hl : l ≠ .round) (hx : st₀.Ext σ'.store → st.Ext σ'.store) : NR st₀ (l, s) (l, { s with A := A₂ }) σ' :=
  fun h0 _ => ⟨A₂, rfl, (h.ext (hx h0)).twin hl⟩

/-- **The step does not look at the area**: what it leaves. -/
structure Stay (s : MS) (A₂ : Area) (n n' : Next) (σ' : RState) : Prop where
  eq : n' = (n.1, { n.2 with A := A₂ })
  A : n.2.A = s.A
  a : n.2.a = s.a
  sb : n.2.sb = s.sb
  e : n.2.e = s.e
  mode : n.2.mode = s.mode
  t : n.1.hd = true → n.2.t = s.t ∨ σ'.store.lbr n.2.t = 0
  rd : n.1 ≠ .round

/-- What stands at a label whose head stands under its environment is enough for a step that does not look at the area. -/
theorem Stay.nr {n n' : Next} (h : Stay s A₂ n n' σ') (ht : Tw st₀ E O .disp s A₂) : NR st₀ n n' σ' := by
  obtain ⟨l, s'⟩ := n
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  subst h1
  dsimp only at h2 h3 h4 h5 h6 h7 h8
  intro hx hlive
  refine ⟨A₂, rfl, Tw.twin (E := E) (O := O) ⟨by rw [h2]; exact ht.sim.ext hx, by rw [h3, h4]; exact ht.args, by rw [h2, h6]; exact ht.fr, fun hl => ?_⟩ h8⟩
  rcases h7 hl with e | e
  · rw [e, h5]; exact ⟨isSome_ext hx (ht.hd rfl).1, (ht.hd rfl).2.ext hx (ht.hd rfl).1⟩
  · exact ⟨hlive, fun j hj => by rw [e] at hj; exact absurd hj (Nat.not_lt_zero _)⟩

end Out

/-! ## The steps that do not look at the area -/

section Stays

variable {P : WmP} {s : MS} {A₂ : Area} {σ : RState}

theorem Stay.same {l : Lab} {σ' : RState} (hl : l ≠ .round) : Stay s A₂ (l, s) (l, { s with A := A₂ }) σ' :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inl rfl, hl⟩

theorem lbrM_inv {h : Handle} {σ σ' : RState} {n : Nat} (hr : lbrM h σ = .ok (n, σ')) : n = σ.store.lbr h ∧ σ' = σ := by cases hr; exact ⟨rfl, rfl⟩

theorem stay_enter {s' : MS} (hA : s'.A = s.A) (ha : s'.a = s.a) (hsb : s'.sb = s.sb) (he : s'.e = s.e) (hm : s'.mode = s.mode) :
    RR (Stay s A₂) (rEnter s') (rEnter { s' with A := A₂ }) σ := by
  unfold rEnter
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  refine .ite (fun h0 => .pure ⟨rfl, hA, ha, hsb, he, hm, fun _ => .inr h0, (nomatch ·)⟩) (fun _ => .pure ⟨rfl, hA, ha, hsb, he, hm, (nomatch ·), (nomatch ·)⟩)

theorem stay_defnV {s' : MS} {v : Handle} (hA : s'.A = s.A) (ha : s'.a = s.a) (hsb : s'.sb = s.sb) (he : s'.e = s.e) (hm : s'.mode = s.mode) (ht : s'.t = s.t) :
    RR (Stay s A₂) (rDefnV s' v) (rDefnV { s' with A := A₂ } v) σ := by
  unfold rDefnV
  refine .same fun n σ₁ h1 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h1
  refine .ite (fun _ => .pure ⟨rfl, hA, ha, hsb, he, hm, fun _ => .inl ht, (nomatch ·)⟩)
    (fun h0 => .pure ⟨rfl, hA, ha, hsb, he, hm, fun _ => .inr (Decidable.not_not.mp h0), (nomatch ·)⟩)

theorem stay_defnX (hask : ∀ {c : Handle} {v : Bool} {τ τ' : RState}, P.C.askRaw c τ = .ok (v, τ') → τ'.store = τ.store) {s' : MS} {x : Handle} (hA : s'.A = s.A) (ha : s'.a = s.a) (hsb : s'.sb = s.sb) (he : s'.e = s.e) (hm : s'.mode = s.mode) (ht : s'.t = s.t) :
    RR (Stay s A₂) (rDefnX P s' x) (rDefnX P { s' with A := A₂ } x) σ := by
  unfold rDefnX
  refine .same fun b σ₁ h1 => ?_
  obtain rfl : σ₁ = σ := by cases h1; rfl
  refine .same fun n σ₂ h2 => ?_
  obtain ⟨rfl, rfl⟩ := lbrM_inv h2
  exact .ite (fun h0 => .same fun b' σ₃ h3 => .ite
    (fun _ => .pure ⟨rfl, hA, ha, hsb, he, hm, fun _ => .inr (by rw [hask h3]; exact h0.2), (nomatch ·)⟩)
    (fun _ => .same fun v σ₄ h4 => stay_defnV hA ha hsb he hm ht)) (fun _ => .same fun v σ₄ h4 => stay_defnV hA ha hsb he hm ht)

theorem stay_cval {n : Handle} : RR (Stay s A₂) (rCval P s n) (rCval P { s with A := A₂ } n) σ := by
  unfold rCval
  refine .same fun o σ₁ h1 => ?_
  cases o with
  | none => exact .pure (.same (by decide))
  | some v =>
    refine .same fun o' σ₂ h2 => .ite (fun _ => .pure (.same (by decide))) (fun _ => .same fun n σ₃ h3 => ?_)
    obtain ⟨rfl, rfl⟩ := lbrM_inv h3
    refine .ite (fun _ => .pure (.same (by decide))) (fun h0 => .ite (fun _ => .pure (.same (by decide)))
      (fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inr (Decidable.not_not.mp h0), (nomatch ·)⟩))

theorem stay_pkAns {v : Handle} : RR (Stay s A₂) (rPkAns s v) (rPkAns { s with A := A₂ } v) σ := by
  unfold rPkAns
  exact .ite (fun _ => .pure (.same (by decide))) (fun _ => .ite (fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, (nomatch ·), (nomatch ·)⟩)
    (fun _ => stay_enter rfl rfl rfl rfl rfl))

theorem stay_defn (hask : ∀ {c : Handle} {v : Bool} {τ τ' : RState}, P.C.askRaw c τ = .ok (v, τ') → τ'.store = τ.store)
    {us x : Handle} {cv : CValH} : RR (Stay s A₂) (rDefn P s us cv x) (rDefn P { s with A := A₂ } us cv x) σ := by
  unfold rDefn
  refine .same fun k σ₁ h1 => ?_
  obtain rfl := (Red.readS_ok.mp h1).2
  refine .ite (fun _ => .pure (.same (by decide))) (fun _ => .ite (fun _ => .pure (.same (by decide))) (fun _ => .same fun o σ₂ h2 => ?_))
  obtain rfl : σ₂ = σ₁ := by cases h2; rfl
  cases o with
  | some v => exact stay_defnV (s := s) (A₂ := A₂) (s' := { s with u := s.u - 1 }) rfl rfl rfl rfl rfl rfl
  | none => exact stay_defnX hask (s := s) (A₂ := A₂) (s' := { s with u := s.u - 1 }) rfl rfl rfl rfl rfl rfl

theorem linkC_inv {fe : EnvV} {n : Handle} {σ σ' : RState} {o : Option CInfoH} (hr : linkC fe n σ = .ok (o, σ')) : o = fe.base.findH σ.store n ∧ σ' = σ := by
  cases hr; exact ⟨rfl, rfl⟩

theorem stay_lim (hask : ∀ {c : Handle} {v : Bool} {τ τ' : RState}, P.C.askRaw c τ = .ok (v, τ') → τ'.store = τ.store) :
    RR (Stay s A₂) (rLim P s) (rLim P { s with A := A₂ }) σ := by
  unfold rLim
  refine .same fun v σ₁ h1 => ?_
  obtain rfl := (Red.readS_ok.mp h1).2
  cases v
  case const n us =>
    refine .ite (fun _ => .pure (.same (by decide))) (fun _ => .ite (fun _ => .pure (.same (by decide)))
      (fun _ => .ite (fun _ => .pure (.same (by decide))) (fun _ => .same fun o σ₂ h2 => ?_)))
    obtain ⟨ho, rfl⟩ := linkC_inv h2
    split
    · refine .ite (fun _ => .pure (.same (by decide))) (fun _ => .same fun k σ₃ h3 => ?_)
      obtain rfl := (Red.readS_ok.mp h3).2
      refine .ite (fun _ => .pure (.same (by decide))) (fun _ => .ite (fun _ => .pure (.same (by decide))) (fun _ => .same fun o σ₄ h4 => ?_))
      obtain rfl : σ₄ = σ₃ := by cases h4; rfl
      cases o with
      | some v => exact stay_defnV (s := s) (A₂ := A₂) (s' := { s with c := s.c - 1 }) rfl rfl rfl rfl rfl rfl
      | none => exact stay_defnX hask (s := s) (A₂ := A₂) (s' := { s with c := s.c - 1 }) rfl rfl rfl rfl rfl rfl
    · exact .pure (.same (by decide))
  all_goals exact .throw

theorem stay_clink (hask : ∀ {c : Handle} {v : Bool} {τ τ' : RState}, P.C.askRaw c τ = .ok (v, τ') → τ'.store = τ.store) :
    RR (Stay s A₂) (rClink P s) (rClink P { s with A := A₂ }) σ := by
  unfold rClink
  refine .same fun v σ₁ h1 => ?_
  obtain rfl := (Red.readS_ok.mp h1).2
  cases v
  case const n us =>
    refine .same fun o σ₂ h2 => ?_
    obtain ⟨ho, rfl⟩ := linkC_inv h2
    split
    · exact .pure (.same (by decide))
    · exact stay_defn hask
    · exact .pure (.same (by decide))
    · exact .ite (fun _ => .ite (fun _ => .pure (.same (by decide))) (fun _ => .pure (.same (by decide))))
        (fun _ => .ite (fun _ => .pure (.same (by decide))) (fun _ => .pure (.same (by decide))))
    · exact .pure (.same (by decide))
  all_goals exact .throw

end Stays

end ConLecheX86.Link.Head
