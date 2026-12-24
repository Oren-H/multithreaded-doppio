module

public import ConLecheX86.M3k.Fresh
public import ConLecheX86.M3k.CtxSwitch
public import ConLecheX86.M3b.Runs

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

/-- What the bit of a handle says, read at any context. -/
theorem KOK.res_at {s : RState} (h : KOK P env fe s) {k : Handle} {a : Expr} {G : List Handle} (hb : s.store.resBit k = true) (hk : (s.store.withCtx G).decodeE k = some a) :
    ConLecheX86.Model.ResT P a := by
  obtain ⟨e, he, hr⟩ := h.res k hb
  exact resT_ren (G := s.store.ctx) h.wf he hk hr

/-- **The lasting put behind a body**, the terms read at any context: they resolve, whatever the bits are now. -/
theorem KOKL.putClear_at {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager : Bool} {i j : Handle} {r : Bool} {G : List Handle}
    {a b : Expr} (hi : (s.store.withCtx G).decodeE i = some a) (hj : (s.store.withCtx G).decodeE j = some b) (hra : ConLecheX86.Model.ResT P a) (hrb : ConLecheX86.Model.ResT P b)
    {d₀ : Nat} (hwa : Expr.WScoped d₀ a) (hwb : Expr.WScoped d₀ b)
    (hij : i ≠ j) (hop : ∀ d, Expr.wscopedB d a = true → Expr.wscopedB d b = true → isDefEqCore .verified eager env d a b = .ok r) :
    KOKL P env fe (s.putBRaw eager (i, j) r) := by
  have hab : ∀ G', BEntryOK P (isDefEqCore .verified eager env) (UnitAns (ConLecheX86.Model.ResT P) env eager s.store) (s.store.withCtx G') i j r := by
    intro G'
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ :=
      PairPut.every (P := P) (st := s.store.withCtx G) (r := r) (wf_withCtx h.wf G) henv hi hj hwa hwb ⟨fun _ => hop, fun h => absurd h hij⟩ G'
    exact ⟨a', b', h1, h2, h3 hra, h4 hrb, h5.1, fun h => absurd h hij⟩
  exact { toKOK := KOK.pairTables h.toKOK (RState.putWay_only s eager false (i, j) r) (MemoSetOK.putBRaw h.toKOK.memos hab false) (MemoSetOK.putBRaw h.toKOK.memos hab true)
          lok := h.lok.putWay fun h0 => Bool.noConfusion h0 }

/-- **The put**, the terms read at any context. -/
theorem KOKL.putB_at {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {eager : Bool} {i j : Handle} {r : Bool} {G : List Handle}
    {a b : Expr} (hi : (s.store.withCtx G).decodeE i = some a) (hj : (s.store.withCtx G).decodeE j = some b) {d₀ : Nat} (hwa : Expr.WScoped d₀ a) (hwb : Expr.WScoped d₀ b)
    (hij : i ≠ j) (hop : ∀ d, Expr.wscopedB d a = true → Expr.wscopedB d b = true → isDefEqCore .verified eager env d a b = .ok r) :
    KOKL P env fe (s.putB fe eager i j r) := by
  have hwf : (s.store.withCtx G).WF := wf_withCtx h.wf G
  have hev := fun G' => PairPut.every (P := P) (st := s.store.withCtx G) (r := r) hwf henv hi hj hwa hwb ⟨fun _ => hop, fun h => absurd h hij⟩ G'
  unfold RState.putB
  split
  · rename_i hb
    simp only [Bool.and_eq_true] at hb
    exact h.putClear_at henv hi hj (h.toKOK.res_at hb.1 hi) (h.toKOK.res_at hb.2 hj) hwa hwb hij hop
  · split
    · rename_i _ hc
      refine { toKOK := KOK.pairTables h.toKOK (RState.putWay_only s eager true (i, j) r) (MemoSetOK.putPRaw h.toKOK.memos eager (i, j) r false)
                 (MemoSetOK.putPRaw h.toKOK.memos eager (i, j) r true), lok := h.lok.putWay fun _ => ⟨fun ho => ?_, fun G' => ?_⟩ }
      · rw [ho] at hc
        exact absurd hc (by decide)
      · obtain ⟨a', b', h1, h2, -, -, h5⟩ := hev G'
        exact ⟨a', b', h1, h2, h5.1, fun h => absurd h hij⟩
    · exact h

/-- **The pair's memo over a rest that answers**, the two terms read at the context `G`. -/
theorem memoB_at (henv : EnvWF env) {eager : Bool} {G : List Handle} {rest : RM Bool} {s₀ : RState} {d : Nat} {i j : Handle} {a b : Expr} (hs : KOKL P env fe s₀)
    (hi : (s₀.store.withCtx G).decodeE i = some a) (hj : (s₀.store.withCtx G).decodeE j = some b) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hrest : Runs P env fe s₀ rest (fun _ r => isDefEqCore .verified eager env d a b = .ok r)) :
    Runs P env fe s₀ (memoB fe eager (fun _ _ _ => rest) d i j) (fun _ r => isDefEqCore .verified eager env d a b = .ok r) := by
  intro r s' hr
  rw [memoB_run] at hr
  by_cases hij : (i == j) = true
  · rw [ite_eq_left hij] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain rfl := beq_iff_eq.mp hij
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    refine ⟨hs, Store.Ext.refl _, ?_⟩
    rw [isDefEqCore_unfold]
    unfold defeqBody
    rw [ite_eq_left (by exact beq_self_eq_true a)]
    rfl
  have hne : i ≠ j := fun h => hij (beq_iff_eq.mpr h)
  rw [ite_eq_right hij] at hr
  cases hl : probeBVal fe eager i j s₀ with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    unfold probeBVal at hl
    split at hl
    · rename_i r₁ hl'
      cases hl
      obtain ⟨ea, eb, ha, hb, -, -, hop⟩ := (hs.toKOK.memos eager).lasting (RState.lasting_look hl') G
      rw [hi] at ha; cases ha
      rw [hj] at hb; cases hb
      exact ⟨hs, Store.Ext.refl _, hop.1 hne d hwa.to_wscopedB hwb.to_wscopedB⟩
    · split at hl
      · obtain ⟨ea, eb, ha, hb, hop⟩ := hs.lok.getP_at hl G
        rw [hi] at ha; cases ha
        rw [hj] at hb; cases hb
        exact ⟨hs, Store.Ext.refl _, hop.1 hne d hwa.to_wscopedB hwb.to_wscopedB⟩
      · cases hl
  | none =>
    simp only [hl] at hr
    obtain ⟨a0, hi0⟩ := decodeE_some (G := G) hs.wf hi s₀.store.ctx
    obtain ⟨b0, hj0⟩ := decodeE_some (G := G) hs.wf hj s₀.store.ctx
    have at' : ∀ {st : Store} {h : Handle} {e : Expr}, s₀.store.Ext st → (s₀.store.withCtx G).decodeE h = some e → (st.withCtx G).decodeE h = some e :=
      fun {st} _ _ x h => decodeE_ext (st := s₀.store.withCtx G) (st' := st.withCtx G) ⟨x.nodes, x.top, x.cap, rfl⟩ h
    cases hb₁ : rest s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, hrun⟩ := hrest r₁ s₁ hb₁
      have hop : ∀ d', Expr.wscopedB d' a = true → Expr.wscopedB d' b = true → isDefEqCore .verified eager env d' a b = .ok r₁ := fun d' ha' hb' => by
        rw [isDefEqCore_depth_inv henv ha' hb' hwa.to_wscopedB hwb.to_wscopedB]; exact hrun
      by_cases hclear : (s₀.store.resBit i && s₀.store.resBit j && s₀.hm.w.mqPlace == -1) = true
      · rw [ite_eq_left hclear] at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [Bool.and_eq_true] at hclear
        refine ⟨hs₁.putClear_at henv (at' hx₁ hi) (at' hx₁ hj) (hs.toKOK.res_at hclear.1.1 hi) (hs.toKOK.res_at hclear.1.2 hj) hwa hwb hne hop, ?_, hrun⟩
        rw [RState.store_putBRaw]; exact hx₁
      rw [ite_eq_right hclear] at hr
      cases hf : s₁.freshFor fe i with
      | none => simp only [hf] at hr; cases hr
      | some s₂ =>
        simp only [hf] at hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor (decodeE_ext hx₁ hi0) hf
        have hx₁₂ := hx₁.trans hx₂
        split at hr
        · cases hg : s₂.freshFor fe j with
          | none => simp only [hg] at hr; cases hr
          | some s₃ =>
            simp only [hg, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨hs₃, -, -, hx₃, -⟩ := hs₂.freshFor (decodeE_ext hx₁₂ hj0) hg
            have hx₁₃ := hx₁₂.trans hx₃
            refine ⟨hs₃.putB_at henv (at' hx₁₃ hi) (at' hx₁₃ hj) hwa hwb hne hop, ?_, hrun⟩
            rw [RState.store_putB]; exact hx₁₃
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨hs₂.putB_at henv (at' hx₁₂ hi) (at' hx₁₂ hj) hwa hwb hne hop, ?_, hrun⟩
          rw [RState.store_putB]; exact hx₁₂

end ConLecheX86.Link
