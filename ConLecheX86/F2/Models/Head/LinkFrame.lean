module

public import ConLecheX86.F2.Models.Head.LinkField
public import ConLecheX86.F2.Models.Head.Field

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL
open ConLecheX86.Hand.Link.ProjLazy

variable {w : WmP} {q : LkP} {σ : RState}

theorem made_lower {A : Area} {o p : Nat} (h : A.Made p) (hlt : p < o) (hal : o % 16 = 0) : ({ A with nx := o } : Area).Made p :=
  ⟨h.lo, by have := h.al; show p + 16 ≤ o; omega, h.al⟩

/-- Readings that name places below `o` alone. -/
theorem SlotR.lower {env : Env} {d : Nat} {st : Store} {A : Area} {o : Nat} (hal : o % 16 = 0) {lo bt hi i : Nat} {X : Expr}
    (h : SlotR (GdL d) (LvE env) st A lo bt hi i X) (hh : hi ≤ o) : SlotR (GdL d) (LvE env) st { A with nx := o } lo bt hi i X :=
  SlotR.rec (A := A) (motive_1 := fun hi i X _ => hi ≤ o → SlotR (GdL d) (LvE env) st { A with nx := o } lo bt hi i X)
    (motive_2 := fun p X _ => p < o → RecR (GdL d) (LvE env) st { A with nx := o } lo bt p X)
    (motive_3 := fun hi e V _ => hi ≤ o → EnvR (GdL d) (LvE env) st { A with nx := o } lo bt hi e V)
    (fun hn h0 h1 hg _ => .node hn h0 h1 hg) (fun hn h0 hq hp _ ih hh => .rcd hn h0 hq hp (ih (Nat.lt_of_lt_of_le hp hh)))
    (fun hm h1 h0 h2 h3 _ hg hb ih hlt => .mk (made_lower (A := A) hm hlt hal) h1 h0 h2 h3 (ih (Nat.le_of_lt hlt)) hg hb) (fun _ => .nil)
    (fun he hl _ _ ih ihE hh => .cons he hl (ih hh) (ihE hh)) h hh

theorem ArgsR.lower {env : Env} {d : Nat} {st : Store} {A : Area} {o : Nat} (hal : o % 16 = 0) {lo bt hi sb a : Nat} {S : List Expr}
    (h : ArgsR (GdL d) (LvE env) st A lo bt hi sb a S) (hh : hi ≤ o) : ArgsR (GdL d) (LvE env) st { A with nx := o } lo bt hi sb a S :=
  ArgsR.of_slots S h.slots.1 fun j hj => (h.slots.2 j hj).lower hal hh

/-- The frames below `o` stay. -/
theorem Prog.lower {env : Env} {eager : Bool} {d r : Nat} {cc : Bool} {X0 : Expr} {st : Store} {A : Area} {o mode b m : Nat} {X : Expr} (hal : o % 16 = 0)
    (h : Prog env eager d r cc X0 st A mode b m X) (hlt : mode < o) : Prog env eager d r cc X0 st { A with nx := o } mode b m X := by
  induction h with
  | whnf h0 h1 h2 => exact .whnf h0 h1 h2
  | core h0 h1 h2 => exact .core h0 h1 h2
  | @frame b m o' k' S x i SN Sx af sbf Xs X h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ ih =>
    exact .frame (Xs := Xs) h1 (made_lower h2 hlt hal) h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 (h12.lower hal (Nat.le_of_lt hlt)) h13 h14 h15 h16 (ih (Nat.lt_trans h13 hlt))

/-! ## What waits at a frame -/

structure Popped (w : WmP) (q : LkP) (st : Store) (s : MS) (X : Expr) (S x : Handle) (i : Nat) (SN : Name) (Sx : Expr) (Xs : List Expr) (k : Nat) : Prop where
  view : st.viewE? (s.A.fK s.mode) = some (.proj S i x)
  dec : st.decodeE (s.A.fK s.mode) = some (.proj SN i Sx)
  lbr : st.lbr (s.A.fK s.mode) = 0
  sn : st.decodeN S = some SN
  x : st.decodeE x = some Sx
  good : GdL w.d 0 Sx
  run : LUp .verified w.eager q.env w.d k X Sx
  cnt : k + s.paid ≤ whnfLoopFuel
  mode1 : s.A.fMode s.mode ≠ 1
  lt : s.A.fMode s.mode < s.mode
  made : s.A.Made s.mode
  a : s.sb ≤ s.A.fA s.mode
  sb : s.A.fSB s.mode ≤ Area.nSlots
  args : ArgsR (GdL w.d) (LvE q.env) st s.A (s.A.fSB s.mode) (placeLo (s.A.fMode s.mode)) s.mode (s.A.fSB s.mode) (s.A.fA s.mode) Xs
  prog : Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A (s.A.fMode s.mode) (s.A.fSB s.mode) s.paid (Expr.mkAppN (.proj SN i Sx) Xs)

theorem Prog.pop {st : Store} {s : MS} {X : Expr} (h : Prog q.env w.eager w.d w.rank q.cc q.X0 st s.A s.mode s.sb s.paid X) (h1 : 1 < s.mode) :
    ∃ S x i SN Sx Xs k, Popped w q st s X S x i SN Sx Xs k := by
  generalize hm : s.mode = mode at h h1
  generalize hb : s.sb = b at h
  generalize hp : s.paid = m at h
  cases h with
  | whnf => exact absurd h1 (by omega)
  | core => exact absurd h1 (by omega)
  | @frame _ _ _ k S x i SN Sx af sbf Xs _ g1 g2 g3 g4 g4' g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 =>
    subst hm; subst hb; subst hp
    have ea : s.A.fA s.mode = af := by unfold Area.fA; rw [g8, Area.ix_off]
    have es : s.A.fSB s.mode = sbf := by unfold Area.fSB; rw [g9, Area.ix_off]
    exact ⟨S, x, i, SN, Sx, Xs, k, g3, g4, g4', g5, g6, g7, g15, g16, g14, g13, g2, by rw [ea]; exact g10, by rw [es]; exact g11, by rw [ea, es]; exact g12,
      by rw [es]; exact g17⟩

section Popped

variable {s : MS} {X : Expr} {S x : Handle} {i : Nat} {SN : Name} {Sx : Expr} {Xs : List Expr} {k : Nat}

theorem Popped.wf {st : Store} (h : Popped w q st s X S x i SN Sx Xs k) (hw : s.A.Wf) (t : Handle) : (unframe s t).A.Wf :=
  ⟨hw.hp, hw.rc, h.made.lo, by have := h.made.hi; have := hw.hi; show s.mode ≤ _; omega, h.made.al⟩

/-- The arguments that wait, once the records made since are free. -/
theorem Popped.args' {st : Store} (h : Popped w q st s X S x i SN Sx Xs k) (t : Handle) :
    ArgsR (GdL w.d) (LvE q.env) st (unframe s t).A (unframe s t).sb (placeLo (unframe s t).mode) (unframe s t).A.nx (unframe s t).sb (unframe s t).a Xs :=
  h.args.lower h.made.al (Nat.le_refl _)

/-- The run of the frame before, with another term in the projection's place. -/
theorem Popped.prog' {st : Store} (h : Popped w q st s X S x i SN Sx Xs k) (t : Handle) {Y : Expr}
    (hu : Up .verified w.eager q.env false w.d Y (.proj SN i Sx)) :
    Prog q.env w.eager w.d w.rank q.cc q.X0 st (unframe s t).A (unframe s t).mode (unframe s t).sb (unframe s t).paid (Expr.mkAppN Y Xs) := by
  have hc : cM (s.A.fMode s.mode) = false := by unfold cM; exact decide_eq_false h.mode1
  exact ((h.prog.up (by rw [hc]; exact hu.mkAppN _)).lower h.made.al h.lt)

/-- The store grows, the frame stands. -/
theorem Popped.keep {st st' : Store} {A' : Area} (h : Popped w q st s X S x i SN Sx Xs k) (h1 : 1 < s.mode) (hk : Kp q.env w.d st s.A 0 (placeLo s.mode) st' A') :
    Popped w q st' { s with A := A' } X S x i SN Sx Xs k := by
  have hx := hk.ext
  have hw : ∀ k, k < 4 → A'.r s.mode k = s.A.r s.mode k := fun j hj => hk.low _ j h.made (by unfold placeLo; split <;> omega) hj
  have eK : A'.fK s.mode = s.A.fK s.mode := hw 1 (by omega)
  have eM : A'.fMode s.mode = s.A.fMode s.mode := hw 0 (by omega)
  have eA : A'.fA s.mode = s.A.fA s.mode := by unfold Area.fA; rw [hw 2 (by omega)]
  have eS : A'.fSB s.mode = s.A.fSB s.mode := by unfold Area.fSB; rw [hw 3 (by omega)]
  exact {
    view := by dsimp only; rw [eK]; exact viewE_grow hx h.view
    dec := by dsimp only; rw [eK]; exact decodeE_ext hx h.dec
    lbr := by dsimp only; rw [eK, lbr_ext hx h.dec]; exact h.lbr
    sn := decodeN_ext hx h.sn
    x := decodeE_ext hx h.x
    good := h.good
    run := h.run
    cnt := h.cnt
    mode1 := by dsimp only; rw [eM]; exact h.mode1
    lt := by dsimp only; rw [eM]; exact h.lt
    made := hk.made h.made
    a := by dsimp only; rw [eA]; exact h.a
    sb := by dsimp only; rw [eS]; exact h.sb
    args := by dsimp only; rw [eA, eS, eM]; exact hk.args (Nat.zero_le _) (Nat.zero_le _) h.args
    prog := by dsimp only; rw [eM, eS]; exact h.prog.keep (hk.mono (Nat.le_refl _) (placeLo_le (Nat.le_of_lt h.lt))) (Nat.zero_le _) }

/-- **The projection's answer is the next head.** -/
theorem Popped.enter {l : Lab} {σ : RState} {s₀ : MS} {v : Handle} {Y : Expr} {e : Nat} (h : Popped w q σ.store s X S x i SN Sx Xs k) (h0 : Lk w q l s₀ σ)
    (hw : s.A.Wf) (he : Area.off e < 2 ^ 32) (hd : σ.store.decodeE v = some Y) (hwY : Y.WScoped w.d)
    (hu : Up .verified w.eager q.env false w.d Y (.proj SN i Sx)) : Goes w q σ (rEnter { unframe s v with e := e }) :=
  enter_goes (s := { unframe s v with e := e }) h0 (h.wf hw v) h.sb he (fun h1 => absurd h1 h.mode1) hd hwY (h.args' v) (h.prog' v hu)

/-- The structure's normal form. -/
theorem Popped.whnf {st : Store} (h : Popped w q st s X S x i SN Sx Xs k) (hp : 0 < s.paid) {V : Expr} (hV : Ends .verified w.eager q.env w.d X V) :
    ConLeche.whnf .verified w.eager q.env w.d Sx = .ok V := whnf_of_lup h.run (by have := h.cnt; omega) hV

theorem Popped.up {st : Store} (h : Popped w q st s X S x i SN Sx Xs k) (hp : 0 < s.paid) {V M : Expr} (hV : Ends .verified w.eager q.env w.d X V)
    (hr : reduceProjCore .verified q.env SN i V = some M) : Up .verified w.eager q.env false w.d M (.proj SN i Sx) :=
  Up.proj (h.whnf hp hV) hr

end Popped

theorem frameK_run {s : MS} {S x : Handle} {i : Nat} (hv : σ.store.viewE? (s.A.fK s.mode) = some (.proj S i x)) : frameK s σ = .ok ((S, i, x), σ) := by
  unfold frameK; rw [runBind (view_run hv)]; rfl

theorem paid_pos (s : MS) : 0 < s.paid := by unfold MS.paid; omega

/-! ## The projection's answer -/

/-- A backed put. -/
theorem putUM_runs {P env : Env} {fe : EnvV} {eager : Bool} {s₀ : RState} (hs : KOKL P env fe s₀) {sl : ConLecheX86.Model.Slot} {key v : Handle} {a b : Expr}
    (ha : s₀.store.decodeE key = some a) (hb : s₀.store.decodeE v = some b)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) : Runs P env fe s₀ (putUM fe eager sl key v) (fun _ _ => True) :=
  putUM_runsA hs ha hb hop

/-- **The answer `r` of the projection rule on the structure's normal form**: the next head, or the projection is stuck. -/
theorem frRes_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {l : Lab} {s s₀ : MS} {X : Expr} {S x : Handle} {i : Nat} {SN : Name}
    {Sx : Expr} {Xs : List Expr} {k : Nat} (h0 : Lk w q l s₀ σ) (hw : s.A.Wf) (he : Area.off s.e < 2 ^ 32) (h : Popped w q σ.store s X S x i SN Sx Xs k)
    {V : Expr} (hV : ConLeche.whnf .verified w.eager q.env w.d Sx = .ok V) {r : Option Handle}
    (hr : OptSim w.d σ.store r (reduceProjCore .verified q.env SN i V)) : Goes w q σ (rFrRes w s r) := by
  subst hqP; subst hqE
  unfold rFrRes
  cases r with
  | some v =>
    obtain ⟨M, g1, g2, g3⟩ := hr
    exact h.enter h0 hw he g1 g3 (Up.proj hV g2)
  | none =>
    have hn : reduceProjCore .verified q.env SN i V = none := hr
    dsimp only
    have hwK : (Expr.proj SN i Sx).WScoped w.d := by simp only [Expr.WScoped]; exact h.good.1.scope
    have hK : whnfCore .verified w.eager q.env w.d (.proj SN i Sx) false = .ok (.proj SN i Sx) := whnfCore_proj_none (by simpa using hV) hn
    refine Goes.bind (putUM_runs (sl := .whnfCore) h0.kok h.dec h.dec fun d' hd' => ?_) fun _ σ₁ hk hx _ => Goes.pure ?_
    · rw [ConLecheX86.Link.Slot.depth_inv hF.envwf .whnfCore hd' hwK.to_wscopedB]; exact hK
    · have hgK : GdL w.d 0 (.proj SN i Sx) := ⟨⟨h.good.1.bound, hwK⟩, h.good.2⟩
      have hdK := decodeE_ext hx h.dec
      have kx := Kp.ofExt (env := q.env) (d := w.d) (h.wf hw (s.A.fK s.mode)) hx 0 (placeLo (s.A.fMode s.mode))
      have hA := kx.args (Nat.zero_le _) (Nat.zero_le _) (h.args' (s.A.fK s.mode))
      refine h0.next hk hx (h.wf hw _) h.sb (by exact h.args.le) he ⟨_, ⟨_, ⟨.proj SN i Sx, [], Xs⟩, hdK, (noSat_iff hk.wf hdK).mpr hgK.2, LvR.refl _, hgK, .nil,
        ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, ?_, ?_⟩ (fun h1 => absurd h1 h.mode1)
      · simp only [TState.term, hgK.closed]
        exact (h.prog' _ (Up.refl _)).keep kx (Nat.zero_le _)
      · simp only [TState.term, hgK.closed]
        exact fin_proj h.mode1 hK Xs

/-- **The structure has come to its end, built.** -/
theorem frStop_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .frStop s σ) : Goes w q σ (rFrStop w s) := by
  subst hqP; subst hqE
  obtain ⟨h1, X, hd, hwX, hPr, hE⟩ := h.at'
  obtain ⟨S, x, i, SN, Sx, Xs, k, hp⟩ := hPr.pop h1
  have hV := hp.whnf (paid_pos s) hE
  unfold rFrStop
  refine Goes.run (frameK_run hp.view) ?_
  dsimp only
  refine Goes.bind (putUM_runs (sl := .whnf) h.kok hp.x hd fun d' hd' => ?_) fun _ σ₁ hk hx _ => ?_
  · rw [ConLecheX86.Link.Slot.depth_inv hF.envwf .whnf hd' hp.good.1.scope.to_wscopedB]; exact hV
  have k1 := Kp.ofExt (env := q.env) (d := w.d) h.wf hx 0 (placeLo s.mode)
  refine Goes.bind (runs_of_step (reduceProjCoreH_spec (d := w.d) hk (decodeN_ext hx hp.sn) (decodeE_ext hx hd) hwX hF.envwf)) fun r σ₂ hk₂ hx₂ hr => ?_
  have hx₁₂ := hx.trans hx₂
  have k2 := Kp.ofExt (env := q.env) (d := w.d) h.wf hx₁₂ 0 (placeLo s.mode)
  have h' : Lk w q .frStop s σ₂ := h.next hk₂ hx₁₂ h.wf h.sb h.a h.e ⟨h1, X, decodeE_ext hx₁₂ hd, hwX, hPr.keep k2 (Nat.zero_le _), hE⟩
  exact frRes_goes hF rfl rfl h' h.wf h.e (hp.keep h1 k2) hV hr

/-! ## The constructor -/

/-- **The field as a handle**: `whnf_core`'s answer for it is the projection's. -/
theorem frBuilt_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {l : Lab} {s s₀ : MS} {X : Expr} {S x : Handle} {i : Nat} {SN : Name}
    {Sx : Expr} {Xs : List Expr} {k : Nat} (h0 : Lk w q l s₀ σ) (hw : s.A.Wf) (h1 : 1 < s.mode) (h : Popped w q σ.store s X S x i SN Sx Xs k)
    {V M : Expr} (hV : ConLeche.whnf .verified w.eager q.env w.d Sx = .ok V) (hr : reduceProjCore .verified q.env SN i V = some M) {v : Handle}
    (hd : σ.store.decodeE v = some M) (hwM : M.WScoped w.d) : Goes w q σ (rFrBuilt w s v) := by
  subst hqP; subst hqE
  have hwK : (Expr.proj SN i Sx).WScoped w.d := by simp only [Expr.WScoped]; exact h.good.1.scope
  have hu : Up .verified w.eager q.env false w.d M (.proj SN i Sx) := Up.proj hV hr
  unfold rFrBuilt
  dsimp only
  refine Goes.bind (triple_iff_run.mp (hF.knot.whnfCore false σ w.d v M h0.kok hd hwM)) fun r σ₁ hk₁ hx₁ ⟨R', g1, g2, g3⟩ => ?_
  have hdK := decodeE_ext hx₁ h.dec
  refine Goes.bind (putUM_runs (sl := .whnfCore) hk₁ hdK g1 fun d' hd' => ?_) fun _ σ₂ hk₂ hx₂ _ => ?_
  · rw [ConLecheX86.Link.Slot.depth_inv hF.envwf .whnfCore hd' hwK.to_wscopedB]; exact hu _ g3
  have hx₁₂ := hx₁.trans hx₂
  have k2 := Kp.ofExt (env := q.env) (d := w.d) hw hx₁₂ 0 (placeLo s.mode)
  have hp2 := h.keep h1 k2
  have hbase : ∀ {lb : Lab} {s' : MS}, s'.A.Wf → s'.sb ≤ Area.nSlots → s'.a ≤ s'.sb → Area.off s'.e < 2 ^ 32 → LkAt w q σ₂.store lb s' → (s'.mode = 1 → s'.u = 0 ∧ s'.n = whnfLoopFuel) →
      Lk w q lb s' σ₂ := fun a1 a2 a3 a4 a5 a6 => h0.next hk₂ hx₁₂ a1 a2 a3 a4 a5 a6
  have hA := hp2.args' r
  have hP := hp2.prog' r (Y := R') ((Up.of_ok g3).trans hu)
  show Goes w q σ₂ (rEnter { unframe s r with e := Area.nSlots })
  unfold rEnter
  refine Goes.run (lbrM_at _ σ₂) (Goes.ite (fun hl => Goes.pure ?_) fun _ => Goes.pure ?_)
  · have hd2 := decodeE_ext hx₂ g1
    have hg := gd0_of_lbr hk₂.wf hd2 g2 hl
    exact hbase (hp2.wf hw r) hp2.sb hA.le (slotOff_lt (Nat.le_refl _)) ⟨_, ⟨R', ⟨R', [], Xs⟩, hd2, (noSat_iff hk₂.wf hd2).mpr hg.2, LvR.refl _, hg, .nil, hA,
      by simp only [TState.term, hg.closed]⟩, hP⟩ (fun h1 => absurd h1 hp2.mode1)
  · exact hbase (hp2.wf hw r) hp2.sb hA.le (slotOff_lt (Nat.le_refl _)) ⟨_, ⟨R', Xs, decodeE_ext hx₂ g1, g2,
      ArgsR.of_slots _ hA.slots.1 (fun k hk => (hA.slots.2 k hk).mono (Nat.zero_le _)), rfl⟩, hP⟩ (fun h1 => absurd h1 hp2.mode1)

/-- **The field in the slot `j`** goes on under the waiting arguments. -/
theorem frField_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} {X : Expr} {S x : Handle} {i : Nat} {SN : Name}
    {Sx : Expr} {Xs : List Expr} {k : Nat} (h0 : Lk w q .hand s σ) (h1 : 1 < s.mode) (h : Popped w q σ.store s X S x i SN Sx Xs k)
    {V M : Expr} (hV : ConLeche.whnf .verified w.eager q.env w.d Sx = .ok V) (hr : reduceProjCore .verified q.env SN i V = some M) {j : Nat}
    (hs : SlotR (GdL w.d) (LvE q.env) σ.store s.A s.sb (placeLo s.mode) s.A.nx j M) : Goes w q σ (rFrField w s j) := by
  subst hqP; subst hqE
  have hgM := hs.good (gdInst_link w.d)
  have hu : Up .verified w.eager q.env false w.d M (.proj SN i Sx) := Up.proj hV hr
  have built : ∀ {v : Handle}, σ.store.decodeE v = some M → Goes w q σ (rFrBuilt w s v) := fun hd => frBuilt_goes hF rfl rfl h0 h0.wf h1 h hV hr hd hgM.1.scope
  have force : Goes w q σ (do
      let (v, A) ← w.C.force s.A j
      rFrBuilt w { s with A := A } v) := by
    refine Goes.bind (hF.force h0.kok h0.wf hs) fun v σ₁ hk₁ hx₁ ⟨v1, _, _, k₁⟩ => ?_
    obtain ⟨X', hH, hP⟩ := h0.at'
    have h0' : Lk w q .hand { s with A := v.2 } σ₁ := h0.next hk₁ hx₁ k₁.wf h0.sb h0.a h0.e ⟨X', hH.keep k₁ (Nat.le_refl _) (Nat.zero_le _), hP.keep k₁ (Nat.zero_le _)⟩ h0.core
    exact frBuilt_goes hF rfl rfl h0' (s := { s with A := v.2 }) k₁.wf h1 (h.keep h1 k₁) hV hr v1 hgM.1.scope
  unfold rFrField
  cases hs with
  | node _ a0 a1 _ => rw [ite_eq_left a0]; exact built a1
  | rcd _ a0 aq ap hrec =>
    rw [ite_eq_right (by simpa using a0)]
    generalize s.A.p j = o at hrec aq ap ⊢
    cases hrec with
    | @mk _ e1 T1 T1' W hm b1 bs b2 b3 b4 b5 b6 =>
      dsimp only
      by_cases hrh : s.A.rh o = 0
      · rw [ite_eq_right (by simpa using hrh)]
        refine Goes.run (show (get : RM RState) σ = .ok (σ, σ) from rfl) (Goes.ite (fun _ => force) fun hno => ?_)
        have hroom : s.A.fSB s.mode - s.A.fA s.mode ≤ s.sb := Nat.le_of_not_lt fun hh => hno (.inr hh)
        have he1 : Area.off (Area.ix (s.A.rtop o)) < 2 ^ 32 := by rw [b3, Area.ix_off, ← b3]; exact (s.A.rc.getD _ 0#32).isLt
        have hle := h.args.le
        have hargs := h.a
        obtain ⟨c1, k1⟩ := copyArgs h0.wf (ArgsR.of_slots Xs h.args.slots.1 (fun k hk => (h.args.slots.2 k hk).mono (lo' := s.sb) (by omega))) h.sb (b := s.sb) h.a hroom
          (Nat.le_refl _) (placeLo s.mode)
        have hbt : placeLo (s.A.fMode s.mode) ≤ placeLo s.mode := placeLo_le (Nat.le_of_lt h.lt)
        have hc : cM (s.A.fMode s.mode) = false := by unfold cM; exact decide_eq_false h.mode1
        have hP := ((h.prog.keep (k1.mono (Nat.le_refl _) hbt) (by omega)).up (by rw [hc]; exact hu.mkAppN Xs)).bound (b' := s.sb) (by omega)
        have hE := (k1.envs (Nat.le_refl _) (b4.monoHi (Nat.le_of_lt hm.lt))).monoHi k1.nx
        have hH : HeadAt q.env w.d σ.store s.sb (s.A.rl o) { s with A := s.A.copyDown s.sb (s.A.fSB s.mode) (s.A.fSB s.mode - s.A.fA s.mode), mode := s.A.fMode s.mode, t := s.A.rt o, L := s.A.rl o, e := Area.ix (s.A.rtop o), a := s.sb - (s.A.fSB s.mode - s.A.fA s.mode) } (Expr.mkAppN (T1'.instantiateList W) Xs) :=
          ⟨T1, ⟨T1', W, Xs⟩, b1, bs, b2, b5, by dsimp only; rw [b3, Area.ix_off]; exact hE.monoBt hbt, c1.monoHi (Nat.le_trans (Nat.le_of_lt h.made.lt) k1.nx), rfl⟩
        by_cases hrl : s.A.rl o = 0
        · rw [ite_eq_left hrl]
          rw [hrl] at hH
          exact Goes.pure (h0.next h0.kok (Store.Ext.refl _) k1.wf h0.sb (Nat.sub_le _ _) he1 ⟨_, by rw [← hrl]; rw [hrl]; exact hH, hP⟩ (fun h1 => absurd h1 h.mode1))
        · rw [ite_eq_right hrl]
          exact Goes.pure (h0.next h0.kok (Store.Ext.refl _) k1.wf h0.sb (Nat.sub_le _ _) he1 ⟨hrl, _, hH, hP⟩ (fun h1 => absurd h1 h.mode1))
      · rw [ite_eq_left hrh]
        exact built (b6 hrh)

/-- **R12: a constructor** with a frame or a wanted field. -/
theorem ctor_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .ctor s σ) : Goes w q σ (rCtor w s) := by
  subst hqP; subst hqE
  obtain ⟨⟨n, us, hv⟩, hm, X, hH, hPr, hNat⟩ := h.at'
  obtain ⟨hm1, hwant, N', US', cv', nP', nF', TN', ht', hsucc, hfc⟩ := hm rfl
  obtain ⟨N, US, As, ht, hN, hUS, hA, hX⟩ := hH.const hv
  rw [ht] at ht'; cases ht'
  have hh : Lk w q .hand s σ := h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr⟩
  have hAl := hA.slots.1
  unfold rCtor
  refine Goes.run (view_run hv) ?_
  dsimp only
  obtain ⟨S, i, SN, hSi, hSN, hrest⟩ : ∃ S i SN, (if s.mode = 0 then pure (w.sn, w.i) else do
      let (S, i, _) ← frameK s
      pure (S, i) : RM (Handle × Nat)) σ = .ok ((S, i), σ) ∧ σ.store.decodeN S = some SN ∧
      ((s.mode = 0 ∧ SN = q.SN ∧ i = w.i) ∨ (1 < s.mode ∧ ∃ S' x Sx Xs k, Popped w q σ.store s X S' x i SN Sx Xs k)) := by
    by_cases h0 : s.mode = 0
    · exact ⟨w.sn, w.i, q.SN, by rw [ite_eq_left h0]; rfl, h.sn (hwant h0), .inl ⟨h0, rfl, rfl⟩⟩
    · obtain ⟨S, x, i, SN, Sx, Xs, k, hp⟩ := hPr.pop (by omega)
      refine ⟨S, i, SN, ?_, hp.sn, .inr ⟨by omega, S, x, Sx, Xs, k, hp⟩⟩
      rw [ite_eq_right h0, runBind (frameK_run hp.view)]; rfl
  refine Goes.run hSi ?_
  dsimp only
  obtain ⟨o, o1, o2⟩ := ctorField_run (i := i) (n := s.sb - s.a) hF h.kok hSN hN hUS
  refine Goes.run o1 ?_
  cases o with
  | none =>
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr, ?_⟩)
    rw [hX]
    exact fin_const (not_rec hfc (by intros; intro h; cases h)) (fun _ _ _ h' => by rw [hfc] at h'; cases h') (by rw [← hX]; exact hNat _ _ ht hsucc)
  | some j =>
    obtain ⟨E, hE⟩ := o2 j rfl
    have hj : j < As.length := by have := hE.lt'; omega
    have hred := hE.reduce (As := As) (by omega) hj
    have hends := hE.ends hF As
    rw [← hX] at hred hends
    have hsj := hA.slots.2 j hj
    dsimp only
    rcases hrest with ⟨h0, rfl, rfl⟩ | ⟨h1, S', x, Sx, Xs, k, hp⟩
    ·
      rw [ite_eq_left h0]
      refine Goes.bind (hF.force h.kok h.wf hsj) fun v σ₁ hk₁ hx₁ ⟨v1, _, _, k₁⟩ => Goes.pure ?_
      rw [h0] at hPr
      obtain ⟨hcc, k, g1, g2⟩ := hPr.mode0
      exact h.next hk₁ hx₁ k₁.wf h.sb h.a h.e ⟨hcc, hwant h0, X, As[j], whnf_of_lup g1 (by have := paid_pos s; omega) hends, hred, v1, (hsj.good (gdInst_link w.d)).1.scope⟩
    · rw [ite_eq_right (by omega)]
      exact frField_goes hF rfl rfl hh h1 hp (hp.whnf (paid_pos s) hends) hred hsj

end ConLecheX86.Link.Head
