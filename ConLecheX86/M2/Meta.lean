module

public import ConLecheX86.M3k.Grow
public import ConLecheX86.M4a.Core
public import ConLecheX86.M2.KOK

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link

/-- A store that differs only in the meta words (name words, literal bits) extends the old one both ways. -/
theorem meta_ext {st st' : Store}
    (hm : st' = { st with decl := st'.decl, natRes := st'.natRes, strRes := st'.strRes }) :
    Store.Ext st st' ∧ Store.Ext st' st := by
  have hn : st'.nodes = st.nodes := by have := congrArg Store.nodes hm; exact this
  have ht : st'.top = st.top := by have := congrArg Store.top hm; exact this
  have hc : st'.cap = st.cap := by have := congrArg Store.cap hm; exact this
  have hG : st'.ctx = st.ctx := by have := congrArg Store.ctx hm; exact this
  exact ⟨⟨fun _ _ he => hn ▸ he, ht ▸ Nat.le_refl _, hc, hG⟩,
    ⟨fun _ _ he => hn ▸ he, ht ▸ Nat.le_refl _, hc.symm, hG.symm⟩⟩

/-- A store that differs only in the meta words is well formed when the old one is. -/
theorem meta_WF {st st' : Store} (hwf : st.WF)
    (hm : st' = { st with decl := st'.decl, natRes := st'.natRes, strRes := st'.strRes }) : st'.WF := by
  have hX := (meta_ext hm).1
  generalize st'.decl = d, st'.natRes = a, st'.strRes = b at hm
  subst hm
  exact
    { top_pos := hwf.top_pos, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

/-- **A PHASE VIEW**: the same table, a view that denotes a
phase environment `env'` extending the prefix; `KOK.kept` at `P' = P` (the prefix's stored facts come with
`EnvExtT P env`). -/
theorem KOK.phase {P env env' : Env} {V V' : EnvV} {s : RState} (h : KOK P env V s)
    (h₁ : EnvExtT P env) (h₂ : EnvExtT P env') (hbase : V'.base = V.base)
    (hv : EnvOKV s.store V' env') (hr : PhaseEnv env') : KOK P env' V' s :=
  have hb : EnvOK s.store V'.base P := hbase ▸ h.base
  KOK.kept h (envExt_refl h₁.facts) h₁ h₂ hb hv h.tabP ⟨h.tabP.tab.mono (view_tables hb hv) h₂.find, h₂.find, hr.recs, hr.tele⟩ h₂

theorem KOK.keptStore {P P' env env' : Env} {fe fe' : EnvV} {s : RState} {st' : Store}
    (h : KOK P env fe s) (hP : EnvExtT P P') (h₁ : EnvExtT P env) (h₂ : EnvExtT P env')
    (hx : Store.Ext s.store st') (hwf' : st'.WF) (hR : Store.ResOK P' st')
    (hb : EnvOK st' fe'.base P') (hv : EnvOKV st' fe' env') (hT : HeadEnv P') (hT' : ViewEnv P' env')
    (h₃ : EnvExtT P' env') : KOK P' env' fe' { s with store := st' } where
  tabP := hT
  tabC := hT'
  maskOK := fun x hm G => ((h.maskOK x hm G).ext (hx.withCtx G)).kept hP
  askOK := fun i a ha => ((h.askOK i a ha).ext hx).kept hP
  rkOK := fun i a ha => ((h.rkOK i a ha).ext hx).kept hP
  ext := h₃
  wf := hwf'
  base := hb
  view := hv
  res := hR
  plain := MemoSetOK.kept (h.plain.ext hx) hP h₁ h₂
  eagerM := MemoSetOK.kept (h.eagerM.ext hx) hP h₁ h₂
  constTy k i hk := by
    rcases h.constTy k i hk with h1 | ⟨n, us, ci, hd, hres, hf, hi⟩
    · exact .inl h1
    have hn : (P.find? n).isSome = true := by
      simp only [ResT, resolves] at hres; exact hres
    exact .inr ⟨n, us, ci, decodeE_ext hx hd, res_ext hP hres, find_ext h₁ h₂ hn hf, decodeE_ext hx hi⟩
  constVal k i hk := by
    obtain ⟨n, us, cv, v, hint, hd, hres, hf, hi, hl⟩ := h.constVal k i hk
    have hn : (P.find? n).isSome = true := by
      simp only [ResT, resolves] at hres; exact hres
    exact ⟨n, us, cv, v, hint, decodeE_ext hx hd, res_ext hP hres, find_ext h₁ h₂ hn hf,
      decodeE_ext hx hi, hl⟩
  ruleBody c j ls i hk := by
    obtain ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls, hPc, hf, hrl, hi⟩ :=
      h.ruleBody c j ls i hk
    have hP'c : (P'.find? nc).isSome = true := by
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hPc
      rw [hP.find nc c₀ hc₀]; rfl
    exact ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, decodeN_ext hx hc, decodeN_ext hx hj,
      decodeLs_ext hx hls, hP'c, find_ext h₁ h₂ hPc hf, hrl, decodeE_ext hx hi⟩
  lsimp u v hk := by
    obtain ⟨lu, hu, hv⟩ := h.lsimp u v hk
    exact ⟨lu, decodeL_ext hx hu, decodeL_ext hx hv⟩
  lnz u b hk := by
    obtain ⟨lu, hu, hb⟩ := h.lnz u b hk
    exact ⟨lu, decodeL_ext hx hu, hb⟩
  eqv u v b hk := by
    obtain ⟨lu, lv, hu, hv, hb⟩ := h.eqv u v b hk
    exact ⟨lu, lv, decodeL_ext hx hu, decodeL_ext hx hv, hb⟩
  inst k vs d r hk G := by
    obtain ⟨e, es, he, hes, hr⟩ := h.inst k vs d r hk G
    exact ⟨e, es, decodeE_ext (hx.withCtx G) he, decodeList_ext (hx.withCtx G) hes, decodeE_ext (hx.withCtx G) hr⟩
  opened := h.opened.ext h.wf hwf' hx
  names := h.names.ext hx
  strict := h.strict

theorem KOK.install {P P' : Env} {fe fe' : EnvV}
    {s : RState} {st' : Store} (h : KOK P P fe s) (he : EnvExtT P P')
    (hm : st' = { s.store with decl := st'.decl, natRes := st'.natRes, strRes := st'.strRes })
    (hR : Store.ResOK P st') (hb : EnvOK st' fe'.base P') (hv : EnvOKV st' fe' P') (hT : HeadEnv P')
    (hS' : StoredFactsT P') : KOK P' P' fe' { s with store := st' } :=
  KOK.keptStore h he (envExt_refl he.facts) he (meta_ext hm).1 (meta_WF h.wf hm) (ResOK.ext hR he) hb hv hT hT.view (envExt_refl hS')

theorem KOK.installMeta {P P' : Env} {fe fe' : EnvV}
    {s : RState} {st' : Store} (h : KOK P P fe s) (he : EnvExtT P P')
    (hm : s.store.MetaOnly st') (hR : Store.ResOK P st') (hb : EnvOK st' fe'.base P')
    (hv : EnvOKV st' fe' P') (hT : HeadEnv P') (hS' : StoredFactsT P') : KOK P' P' fe' { s with store := st' } :=
  KOK.install h he hm hR hb hv hT hS'

/-- **A declaration record keeps its decode as the store grows.** -/
theorem decD_ext {st st' : Store} (hx : Store.Ext st st') {x : DeclH} {d : Declaration}
    (h : st.decD x = some d) : st'.decD x = some d := by
  cases x with
  | axiomDecl v =>
    simp only [Store.decD] at h ⊢
    cases h1 : st.decCV v with
    | none => rw [h1] at h; simp at h
    | some a => rw [h1] at h; rw [decCV_ext hx h1]; exact h
  | defnDecl v x hint =>
    simp only [Store.decD] at h ⊢
    cases h1 : st.decCV v with
    | none => rw [h1] at h; simp at h
    | some a =>
      cases h2 : st.decodeE x with
      | none => rw [h1, h2] at h; simp at h
      | some b => rw [h1, h2] at h; rw [decCV_ext hx h1, decodeE_ext hx h2]; exact h
  | thmDecl v x =>
    simp only [Store.decD] at h ⊢
    cases h1 : st.decCV v with
    | none => rw [h1] at h; simp at h
    | some a =>
      cases h2 : st.decodeE x with
      | none => rw [h1, h2] at h; simp at h
      | some b => rw [h1, h2] at h; rw [decCV_ext hx h1, decodeE_ext hx h2]; exact h
  | opaqueDecl v x =>
    simp only [Store.decD] at h ⊢
    cases h1 : st.decCV v with
    | none => rw [h1] at h; simp at h
    | some a =>
      cases h2 : st.decodeE x with
      | none => rw [h1, h2] at h; simp at h
      | some b => rw [h1, h2] at h; rw [decCV_ext hx h1, decodeE_ext hx h2]; exact h
  | quotDecl k v =>
    simp only [Store.decD] at h ⊢
    cases h1 : st.decCV v with
    | none => rw [h1] at h; simp at h
    | some a => rw [h1] at h; rw [decCV_ext hx h1]; exact h
  | indDecl b nP =>
    simp only [Store.decD] at h ⊢
    cases h1 : b.mapM st.decCI with
    | none => rw [h1] at h; simp at h
    | some a =>
      rw [h1] at h
      rw [EnvGrow.mapM_some_mono (fun _ _ hh => decCI_ext hx hh) h1]
      exact h

end ConLecheX86.Link.Kept
