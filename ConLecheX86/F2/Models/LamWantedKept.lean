module

public import ConLecheX86.F2.Models.LamWantedLink
public import ConLecheX86.M3k.Fresh

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {eager : Bool}

/-- **A kept accepted type, with the variables that are open now.** -/
theorem KOK.wantAt {s : RState} (h : KOK P env fe s) {k W : H} (hk : s.getW k = some W) {t b : Expr} (hl : s.store.decodeE k = some (.lam t b)) :
    WantEntryOK P env false s.store k W := by
  rcases h.plain.want k W hk s.store.ctx with ⟨-, h⟩ | ⟨f, x, w, ha, -⟩
  · exact h
  · exact nomatch hl.symm.trans (show s.store.decodeE k = _ from ha)

/-- **A kept head form.** -/
theorem KOK.headAt {s : RState} (h : KOK P env fe s) {k W : H} (hk : s.getW k = some W) {f x : Expr} (hl : s.store.decodeE k = some (.app f x)) :
    HeadEntryOK P false s.store k W := by
  rcases h.plain.want k W hk s.store.ctx with ⟨⟨t, b, ha⟩, -⟩ | h
  · exact nomatch hl.symm.trans (show s.store.decodeE k = _ from ha)
  · exact h

/-- **What a word beside a key says may be written**, where it is right whatever is open. -/
theorem KOKL.putBeside {s : RState} (h : KOKL P env fe s) {k W : H} (hkW : ∀ G, BesideOK P env false (s.store.withCtx G) k W) : KOKL P env fe (s.putWRaw k W) := by
  refine h.frame (KOK.tables h.toKOK (by unfold RState.putWRaw; rw [RState.xPut_t1, RState.xPut_t2, RState.xPut_pair]; exact RState.xPut_eq ..)
    (MemoSetOK.putWRaw h.toKOK.memos hkW false) (MemoSetOK.putWRaw h.toKOK.memos hkW true)) ?_ ?_ ?_ ?_
  · unfold RState.putWRaw; rw [RState.xPut_eq]
  · unfold RState.putWRaw; rw [RState.xPut_eq]
  · unfold RState.putWRaw; rw [RState.xPut_store]; exact Store.Ext.refl _
  · unfold RState.putWRaw; rw [RState.xPut_eq]; rfl

/-- **A head form may be kept**, where the names of the application are installed. -/
theorem KOKL.putHead {s : RState} (h : KOKL P env fe s) {k W : H} {f x w : Expr} (hk : s.store.decodeE k = some (.app f x)) (hW : s.store.decodeE W = some w)
    (hr : ResT P (.app f x)) (hc : (Expr.app f x).hasFvar = false) (hb : (Expr.app f x).looseBVarsBounded 0 = true) (hcw : w.hasFvar = false)
    (h0 : s.store.lbr W = 0) (hh : Head.HeadKept P false (.app f x) w) : KOKL P env fe (s.putWRaw k W) :=
  h.putBeside fun G => .inr (headEntry_every h.wf hk hW hr hc hb hcw h0 hh G)

/-- **An accepted type may be kept**, where the names of both terms are installed. -/
theorem KOKL.putW {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {k W : H} {a w v : Expr} (hk : s.store.decodeE k = some a) (hW : s.store.decodeE W = some w)
    (hla : ∃ t b, a = .lam t b)
    (hra : ResT P a) (hrw : ResT P w) {d : Nat} (hwa : Expr.WScoped d a) (hww : Expr.WScoped d w) (hi : inferTypeCore .verified false env d a = .ok v)
    (he : isDefEqCore .verified false env d v w = .ok true) : KOKL P env fe (s.putWRaw k W) := by
  have hrv : ResT P v := by
    have hr := (Kept.knot_extT .verified h.ext false).infer d hra
    exact hr.2 v (hr.1.symm.trans hi)
  have hkW := wantEntry_every (P := P) h.wf henv hk hW hra hrw hrv hwa hww hi he
  obtain ⟨t, b, rfl⟩ := hla
  exact h.putBeside fun G => .inl ⟨decode_lam_every h.wf hk G, hkW G⟩

theorem wantGetH_ok {s s' : RState} {a : H} {o : Option H} (h : wantGetH eager fe a s = .ok (o, s')) :
    s' = s ∧ ∀ W, o = some W → eager = false ∧ s.getW a = some W := by
  simp only [wantGetH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, fun W hW => ?_⟩
  split at hW
  · exact nomatch hW
  · rename_i hc
    exact ⟨by cases eager <;> simp_all, hW⟩

/-- The put of an accepted type keeps the invariant and the terms. -/
theorem wantPutH_runs (henv : EnvWF env) {s₀ : RState} {d : Nat} {a W : H} {A WE T : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hW : s₀.store.decodeE W = some WE) (hla : ∃ t b, A = .lam t b) (hwa : Expr.WScoped d A) (hww : Expr.WScoped d WE)
    (hi : inferTypeCore .verified eager env d A = .ok T)
    (he : isDefEqCore .verified eager env d T WE = .ok true) : Runs P env fe s₀ (wantPutH eager fe a W) (fun _ _ => True) := by
  unfold wantPutH
  refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
  obtain rfl : s₁ = s₀ := by cases hs₁; rfl
  refine Runs.ite (fun hb => ?_) (fun _ => Runs.pure' hs trivial)
  unfold wantPut1H
  refine Runs.ite (fun _ => Runs.pure' hs trivial) (fun hc => ?_)
  obtain rfl : eager = false := by cases eager <;> simp_all
  intro r s' hr
  obtain ⟨u, s₂, h1, h2⟩ := RM.bind_ok.mp hr
  rw [freshH_run] at h1
  cases hf : s₁.freshFor fe a with
  | none => simp only [hf] at h1; cases h1
  | some s₃ =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨hs₂, -, -, hx, -⟩ := hs.freshFor ha hf
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
    have hrw : ResT P WE := hs.toKOK.res_of_bit hb hW
    dsimp only
    split
    · rename_i hba
      have ha' := decodeE_ext hx ha
      refine ⟨hs₂.putW henv ha' (decodeE_ext hx hW) hla (hs₂.toKOK.res_of_bit hba ha') hrw hwa hww hi he, ?_, trivial⟩
      unfold RState.putWRaw; rw [RState.xPut_store]; exact hx
    · exact ⟨hs₂, hx, trivial⟩

/-- **The lambda's law with the kept types**: what the body says it says, asked once for each type. -/
theorem inferLamKH_runs (henv : EnvWF env) {bodyW : Nat → H → H → RM (H × Bool)} {s₀ : RState} {d : Nat} {W a : H} {A : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A) (hwa : Expr.WScoped d A) (hW : ∃ WE, s₀.store.decodeE W = some WE ∧ Expr.WScoped d WE)
    (hla : ∃ t b, A = .lam t b)
    (hb : Runs P env fe s₀ (bodyW d W a) (fun st res => ∃ T, Expr.WScoped d T ∧ inferTypeCore .verified eager env d A = .ok T ∧ LamAns eager env d W T st res)) :
    Runs P env fe s₀ (inferLamKH eager fe bodyW d W a)
      (fun st res => ∃ T, Expr.WScoped d T ∧ inferTypeCore .verified eager env d A = .ok T ∧ LamAns eager env d W T st res) := by
  unfold inferLamKH
  refine Runs.bind_read (fun o s' h => (wantGetH_ok h).1) (fun o ho => ?_)
  refine Runs.ite (fun he => ?_) (fun _ => ?_)
  · obtain ⟨rfl, hk⟩ := (wantGetH_ok ho).2 W he
    obtain ⟨t, b, rfl⟩ := hla
    obtain ⟨A', WE', T, h1, h2, -, -, -, h3, h4⟩ := hs.toKOK.wantAt hk ha
    obtain ⟨WE, hWE, hwW⟩ := hW
    obtain rfl := Option.some.inj (ha.symm.trans h1)
    obtain rfl := Option.some.inj (hWE.symm.trans h2)
    have hi := h3 d hwa.to_wscopedB
    have hwT := inferTypeCore_WScoped henv hi hwa
    exact Runs.pure' hs ⟨T, hwT, hi, Or.inr ⟨rfl, rfl, WE, hWE, hwW, h4 d hwT.to_wscopedB hwW.to_wscopedB⟩⟩
  · refine Runs.bind hb ?_
    rintro ⟨r, f⟩ s₁ - hs₁ hx₁ ⟨T, hwT, hi, hans⟩
    cases f with
    | false => exact Runs.pure' hs₁ ⟨T, hwT, hi, hans⟩
    | true =>
      have hacc := hans
      rcases hacc with ⟨h, -⟩ | ⟨-, -, WE, hWE, hwW, he⟩
      · exact nomatch h
      · refine Runs.bind (wantPutH_runs henv hs₁ (decodeE_ext hx₁ ha) hWE hla hwa hwW hi he) ?_
        rintro - s₂ - hs₂ hx₂ -
        exact Runs.pure' hs₂ ⟨T, hwT, hi, hans.keep hwT (Nat.le_refl d) fun g E hg _ => decodeE_ext hx₂ hg⟩

end ConLecheX86.Link
