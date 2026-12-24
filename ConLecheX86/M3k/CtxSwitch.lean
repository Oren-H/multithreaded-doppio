module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.Grow

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

variable {P env : Env} {fe : EnvV}

/-! ## Lists of names and of levels -/

theorem decNs_withCtx (st : Store) (G : List Handle) (hs : List Handle) : (st.withCtx G).decNs hs = st.decNs hs := by
  unfold Store.decNs; rw [show (st.withCtx G).decodeN = st.decodeN from funext (decodeN_withCtx G)]

theorem decLs_withCtx (st : Store) (G : List Handle) (hs : List Handle) : (st.withCtx G).decLs hs = st.decLs hs := by
  unfold Store.decLs; rw [show (st.withCtx G).decodeL = st.decodeL from funext (decodeL_withCtx G)]

/-- A store stays well formed whatever is open. -/
theorem wf_withCtx {st : Store} (h : st.WF) (G : List Handle) : (st.withCtx G).WF where
  top_pos := h.top_pos
  top_le := h.top_le
  cap_le := h.cap_le
  span := h.span
  apart := h.apart
  decodes := fun g ent hg => by
    have h1 := h.decodes g ent hg
    revert h1
    cases ent.node with
    | e v =>
      intro h1
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨E', hE'⟩ := decodeE_some (G := st.ctx) h hE G
      exact Option.isSome_iff_exists.mpr ⟨E', hE'⟩
    | l v => intro h1; show ((st.withCtx G).decodeL g).isSome; rw [decodeL_withCtx]; exact h1
    | ls v => intro h1; show ((st.withCtx G).decodeLs g).isSome; rw [decodeLs_withCtx]; exact h1
    | n v => intro h1; show ((st.withCtx G).decodeN g).isSome; rw [decodeN_withCtx]; exact h1
    | s v => intro _; trivial
    | bs v => intro _; trivial
  fits := h.fits
  hdr := h.hdr
  index := h.index

/-! ## The records of closed constants -/

/-- `mapM` moves along a step that is known at the answers. -/
theorem mapM_some_move {α β : Type} {f g : α → Option β} : ∀ {l : List α} {r : List β}, (∀ x y, y ∈ r → f x = some y → g x = some y) →
    l.mapM f = some r → l.mapM g = some r
  | [], r, _, h => by simpa using h
  | a :: l, r, hfg, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg a b (List.mem_cons_self ..) hb, bs, mapM_some_move (fun x y hy => hfg x y (List.mem_cons_of_mem _ hy)) hbs, rfl⟩

section move
variable {st : Store} {G : List Handle}

theorem decode_closed' (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E) (hc : E.hasFvar = false) : (st.withCtx G).decodeE h = some E :=
  decode_closed (G := st.ctx) hwf hd hc G

theorem decCV_move (hst : st.WF) {cv : CValH} {y : ConstantVal} (hc : y.type.hasFvar = false) (h : st.decCV cv = some y) : (st.withCtx G).decCV cv = some y := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc', rfl⟩ := h
  exact ⟨a, by rw [decodeN_withCtx]; exact ha, b, by rw [decNs_withCtx]; exact hb, c, decode_closed' hst hc' hc, rfl⟩

theorem decFire_move (hst : st.WF) {f : RecRuleFireH} {y : RecRuleFire} (hc : ∀ lv ps, y = .nested lv ps → ∀ p ∈ ps, p.hasFvar = false) (h : st.decFire f = some y) :
    (st.withCtx G).decFire f = some y := by
  cases f with
  | plain => simpa [Store.decFire] using h
  | nested lv ps =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, by rw [decLs_withCtx]; exact ha, b, mapM_some_move (fun x y hy hx => decode_closed' hst hx (hc _ _ rfl y hy)) hb, rfl⟩
  | levels lv =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, by rw [decLs_withCtx]; exact ha, rfl⟩

theorem decRule_move (hst : st.WF) {r : RecRuleH} {y : RecRule} (hc : y.rhs.hasFvar = false) (hf : ∀ lv ps, y.fire = .nested lv ps → ∀ p ∈ ps, p.hasFvar = false)
    (h : st.decRule r = some y) : (st.withCtx G).decRule r = some y := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc', rfl⟩ := h
  exact ⟨a, by rw [decodeN_withCtx]; exact ha, b, decFire_move hst hf hb, c, decode_closed' hst hc' hc, rfl⟩

theorem decCaps_move {c : IndCapsH} {y : IndCaps} (h : st.decCaps c = some y) : (st.withCtx G).decCaps c = some y := by
  simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, by rw [decNs_withCtx]; exact ha, b, by rw [decNs_withCtx]; exact hb, rfl⟩

theorem decPT_move (hst : st.WF) {t : ProjTableH} {y : ProjTable} (hc : ∀ b ∈ y.bodies, b.hasFvar = false) (h : st.decPT t = some y) :
    (st.withCtx G).decPT t = some y := by
  simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc', d, hd, rfl⟩ := h
  exact ⟨a, by rw [decodeN_withCtx]; exact ha, b, by rw [decNs_withCtx]; exact hb, c, by rw [decodeN_withCtx]; exact hc', d,
    mapM_some_move (fun x y hy hx => decode_closed' hst hx (hc y (by simpa using hy))) hd, rfl⟩

/-- A constant of a well-formed environment is closed: its record means the same under every context. -/
theorem decCI_move (hst : st.WF) {c : CInfoH} {ci : ConstantInfo} (hwf : ConstWF env ci) (h : st.decCI c = some ci) : (st.withCtx G).decCI c = some ci := by
  obtain ⟨h1, -, -, -, h2, h3⟩ := hwf
  cases c <;> simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_move hst h1 ha, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_move hst h1 ha, b, decode_closed' hst hb (h2 _ _ _ rfl).1, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, decCV_move hst h1 ha, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_move hst h1 ha, b, decCaps_move hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, decCV_move hst h1 ha, b, by rw [decodeN_withCtx]; exact hb, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine ⟨a, decCV_move hst h1 ha, b, mapM_some_move (fun x y hy hx => ?_) hb, rfl⟩
    obtain ⟨g1, -, -, -, g2⟩ := h3 _ _ _ _ _ rfl y hy
    exact decRule_move hst g1 (fun lv ps hf p hp => ((g2 lv ps hf).2.2.1 p hp).1) hx

theorem EnvT.decode_move (hst : st.WF) {E : EnvT} {env' : Env} (hc : ∀ c ∈ env'.consts, ConstWF env c) (ht : ∀ t ∈ env'.tables, ∀ b ∈ t.bodies, b.hasFvar = false)
    (h : E.decode st = some env') : E.decode (st.withCtx G) = some env' := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, mapM_some_move (fun x y hy hx => decCI_move hst (hc y (List.mem_reverse.mpr hy)) hx) ha, b,
    mapM_some_move (fun x y hy hx => decPT_move hst (ht y (List.mem_reverse.mpr hy)) hx) hb, rfl⟩

end move

/-! ## The environments -/

/-- What the view's environment holds is what the table's holds, and the overlay's constants. -/
theorem EnvV.decode_overlay {st : Store} {V : EnvV} {P env : Env} (hb : V.base.decode st = some P) (h : V.decode st = some env) :
    ∃ os, V.ovl.mapM st.decCI = some os ∧ env = ⟨os ++ P.consts, P.tables⟩ := by
  simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb', rfl⟩ := h
  rw [hb] at ha; cases ha
  exact ⟨b, hb', rfl⟩

theorem tables_closed (henv : EnvWF env) : ∀ t ∈ env.tables, ∀ b ∈ t.bodies, b.hasFvar = false := by
  intro t ht b hb
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
  exact ((henv.tables t ht).2.2 i _ (Array.getElem?_eq_getElem hi)).1

theorem EnvOK.move {st : Store} (hst : st.WF) {G : List Handle} {E : EnvT} {P env : Env} (henv : EnvWF env) (hc : ∀ c ∈ P.consts, c ∈ env.consts)
    (ht : ∀ t ∈ P.tables, t ∈ env.tables) (h : EnvOK st E P) : EnvOK (st.withCtx G) E P where
  decode := EnvT.decode_move hst (fun c hm => henv.consts c (hc c hm)) (fun t hm => tables_closed henv t (ht t hm)) h.decode
  find := by
    intro n N hN
    rw [decodeN_withCtx] at hN
    have hf := h.find n N hN
    show (E.findH st n).bind (st.withCtx G).decCI = P.find? N
    cases hl : E.findH st n with
    | none => rw [hl] at hf; exact hf
    | some c =>
      rw [hl, Option.bind_some] at hf
      obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec h hl
      rw [hci] at hf
      have hm := (EnvGrow.find?_name hf.symm).1
      rw [Option.bind_some, decCI_move hst (henv.consts ci (hc ci hm)) hci]; exact hf
  word := by
    intro n hn
    obtain ⟨N, c, hN, hf, hci⟩ := h.word n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hci
    refine ⟨N, c, by rw [decodeN_withCtx]; exact hN, hf, ?_⟩
    have h1 := h.find n N hN
    rw [hf, Option.bind_some, hci] at h1
    rw [decCI_move hst (henv.consts ci (hc ci (EnvGrow.find?_name h1.symm).1)) hci]; rfl
  natRes := h.natRes
  strRes := h.strRes

theorem EnvOKV.move {st : Store} (hst : st.WF) {G : List Handle} {V : EnvV} {P env : Env} (henv : EnvWF env) (hb : EnvOK st V.base P) (h : EnvOKV st V env) :
    EnvOKV (st.withCtx G) V env := by
  obtain ⟨os, hos, he⟩ := EnvV.decode_overlay hb.decode h.decode
  have hc : ∀ c ∈ P.consts, c ∈ env.consts := fun c hm => by rw [he]; exact List.mem_append_right _ hm
  have ht : ∀ t ∈ P.tables, t ∈ env.tables := fun t hm => by rw [he]; exact hm
  refine ⟨?_, ?_, fun k => by rw [decodeN_withCtx]; exact h.wk k⟩
  · simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    exact ⟨P, (EnvOK.move hst henv hc ht hb).decode, os,
      mapM_some_move (fun x y hy hx => decCI_move hst (henv.consts y (by rw [he]; exact List.mem_append_left _ hy)) hx) hos, he.symm⟩
  · intro n N hN
    rw [decodeN_withCtx] at hN
    have hf := h.find n N hN
    show (V.findV st n).bind (st.withCtx G).decCI = env.find? N
    cases hl : V.findV st n with
    | none => rw [hl] at hf; exact hf
    | some c =>
      rw [hl, Option.bind_some] at hf
      rw [Option.bind_some]
      cases hci : st.decCI c with
      | some ci =>
        rw [hci] at hf
        rw [decCI_move hst (henv.consts ci (EnvGrow.find?_name hf.symm).1) hci]; exact hf
      | none =>
        exfalso
        unfold EnvV.findV at hl
        split at hl
        · rename_i c' hfc
          cases hl
          have := EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hfc)
          rw [hci] at this; cases this
        · obtain ⟨-, ci, hci'⟩ := EnvOK.findH_dec hb hl
          rw [hci] at hci'; cases hci'

/-- The body behind some lambdas of a term without variables has none. -/
theorem hasFvar_lamBody : ∀ {n : Nat} {e : Expr}, e.hasFvar = false → (e.lamBody n).hasFvar = false
  | 0, e, h => by cases e <;> simpa [Expr.lamBody] using h
  | n + 1, e, h => by
    cases e with
    | lam T b =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simpa [Expr.lamBody] using hasFvar_lamBody (n := n) h.2
    | _ => simpa [Expr.lamBody] using h

/-! ## The invariant -/

/-- **The knot's invariant with other variables open.** -/
theorem KOK.withNames {s : RState} (h : KOK P env fe s) (henv : EnvWF env) {G O : List Handle} (hO : OpenedOK s.store O) (hG : CtxOK (s.store.withCtx G) O) :
    KOK P env fe { s with store := s.store.withCtx G, opened := O } := by
  obtain ⟨os, hos, he⟩ := EnvV.decode_overlay h.base.decode h.view.decode
  have hc : ∀ c ∈ P.consts, c ∈ env.consts := fun c hm => by rw [he]; exact List.mem_append_right _ hm
  have ht : ∀ t ∈ P.tables, t ∈ env.tables := fun t hm => by rw [he]; exact hm
  have hclo : ∀ {n : Name} {ci : ConstantInfo}, env.find? n = some ci → ConstWF env ci := fun hf => henv.consts _ (EnvGrow.find?_name hf).1
  exact {
    tabP := h.tabP
    tabC := h.tabC
    ext := h.ext
    wf := wf_withCtx h.wf G
    base := EnvOK.move h.wf henv hc ht h.base
    view := EnvOKV.move h.wf henv h.base h.view
    res := fun k hk => by
      obtain ⟨e, he, hr⟩ := h.res k hk
      obtain ⟨e', he'⟩ := decodeE_some (G := s.store.ctx) h.wf he G
      exact ⟨e', he', resT_ren (G := s.store.ctx) h.wf he he' hr⟩
    plain := ⟨h.plain.slot, h.plain.defeq, h.plain.rounds, h.plain.want, h.plain.ways, h.plain.defeq2⟩
    eagerM := ⟨h.eagerM.slot, h.eagerM.defeq, h.eagerM.rounds, h.eagerM.want, h.eagerM.ways, h.eagerM.defeq2⟩
    constTy := fun k i hki => by
      rcases h.constTy k i hki with h1 | ⟨n, us, ci, hk, hr, hf, hi⟩
      · exact .inl h1
      exact .inr ⟨n, us, ci, decode_closed' h.wf hk rfl, hr, hf, decode_closed' h.wf hi (by rw [Expr.hasFvar_instantiateLevelParams]; exact (hclo hf).1)⟩
    constVal := fun k i hki => by
      obtain ⟨n, us, cv, v, hint, hk, hr, hf, hi, hl⟩ := h.constVal k i hki
      exact ⟨n, us, cv, v, hint, decode_closed' h.wf hk rfl, hr, hf,
        decode_closed' h.wf hi (by rw [Expr.hasFvar_instantiateLevelParams]; exact ((hclo hf).2.2.2.2.1 _ _ _ rfl).1), hl⟩
    ruleBody := fun c j ls i hki => by
      obtain ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc', hj, hls, hP, hf, hrl, hi⟩ := h.ruleBody c j ls i hki
      refine ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, by rw [decodeN_withCtx]; exact hc', by rw [decodeN_withCtx]; exact hj,
        by rw [decodeLs_withCtx]; exact hls, hP, hf, hrl, decode_closed' h.wf hi ?_⟩
      rw [Expr.hasFvar_instantiateLevelParams]
      exact hasFvar_lamBody (((hclo hf).2.2.2.2.2 _ _ _ _ _ rfl _ (List.mem_of_find?_eq_some hrl)).1)
    lsimp := fun u v huv => by
      obtain ⟨lu, h1, h2⟩ := h.lsimp u v huv
      exact ⟨lu, by rw [decodeL_withCtx]; exact h1, by rw [decodeL_withCtx]; exact h2⟩
    lnz := fun u b hub => by
      obtain ⟨lu, h1, h2⟩ := h.lnz u b hub
      exact ⟨lu, by rw [decodeL_withCtx]; exact h1, h2⟩
    eqv := fun u v b huv => by
      obtain ⟨lu, lv, h1, h2, h3⟩ := h.eqv u v b huv
      exact ⟨lu, lv, by rw [decodeL_withCtx]; exact h1, by rw [decodeL_withCtx]; exact h2, h3⟩
    inst := h.inst
    opened := ⟨hO.len, hO.entry⟩
    names := hG
    strict := h.strict
    maskOK := h.maskOK
    askOK := h.askOK
    rkOK := fun i a ha => (h.rkOK i a ha).withCtx G }

theorem KOKL.withNames {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {G O : List Handle} (hO : OpenedOK s.store O)
    (hG : CtxOK (s.store.withCtx G) O) : KOKL P env fe { s with store := s.store.withCtx G, opened := O } :=
  { toKOK := h.toKOK.withNames henv hO hG
    lok := ⟨EnvOKV.move h.wf henv h.base h.view, h.lok.way0, h.lok.way1, h.lok.stamps, h.lok.boundary, h.lok.pairs, h.lok.at2, h.lok.pairs2⟩ }

theorem KOKL.withCtx {s : RState} (h : KOKL P env fe s) (henv : EnvWF env) {G : List Handle} (hG : CtxOK (s.store.withCtx G) s.opened) :
    KOKL P env fe { s with store := s.store.withCtx G } := h.withNames henv h.opened hG

end ConLecheX86.Link
