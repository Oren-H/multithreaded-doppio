module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.EnvGrow
public import ConLecheX86.M2.ResOK

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

theorem decodeList_ext {st st' : Store} (hx : Store.Ext st st') {hs : List Handle} {es : List Expr}
    (h : st.decodeList hs = some es) : st'.decodeList hs = some es :=
  EnvGrow.mapM_some_mono (fun _ _ hd => decodeE_ext hx hd) h

theorem UTableOK.ext {op : Nat → Expr → CheckM Expr} {st st' : Store} (hx : Store.Ext st st')
    {t : MemoV Handle Handle} (h : UTableOK P op st t) : UTableOK P op st' t := by
  intro k v hkv
  obtain ⟨a, b, ha, hb, hr, hop⟩ := h k v hkv
  exact ⟨a, b, decodeE_ext hx ha, decodeE_ext hx hb, hr, hop⟩

theorem BTableOK.ext {op : Nat → Expr → Expr → CheckM Bool} {st st' : Store} (hx : Store.Ext st st')
    {t : MemoV (Handle × Handle) Bool} (h : BTableOK P op st t) : BTableOK P op st' t := by
  intro a b r hab
  obtain ⟨ea, eb, ha, hb, hra, hrb, hop⟩ := h a b r hab
  exact ⟨ea, eb, decodeE_ext hx ha, decodeE_ext hx hb, hra, hrb, hop⟩

theorem MemoSetOK.ext {eager : Bool} {st st' : Store} (hx : Store.Ext st st') {ms : MemoSet}
    (h : MemoSetOK P eager env st ms) : MemoSetOK P eager env st' ms :=
  ⟨fun sl => (h.slot sl).ext hx, h.defeq.ext hx⟩

/-- **The invariant at a larger store**: the memos keep their meaning (old decodes unchanged); the
parts that read more than decodes are given. -/
theorem KOK.withStore {s : RState} {st' : Store} (h : KOK P env fe s) (hwf : st'.WF)
    (hx : s.store.Ext st') (hres : st'.ResOK P) (hbase : EnvOK st' fe.base P)
    (hview : EnvOKV st' fe env) : KOK P env fe { s with store := st' } where
  tabP := h.tabP
  tabC := h.tabC
  wf := hwf
  base := hbase
  view := hview
  res := hres
  plain := h.plain.ext hx
  eagerM := h.eagerM.ext hx
  constTy := fun k i hki => by
    obtain ⟨n, us, ci, hk, hr, hf, hi⟩ := h.constTy k i hki
    exact ⟨n, us, ci, decodeE_ext hx hk, hr, hf, decodeE_ext hx hi⟩
  constVal := fun k i hki => by
    obtain ⟨n, us, cv, v, hint, hk, hr, hf, hi, hl⟩ := h.constVal k i hki
    exact ⟨n, us, cv, v, hint, decodeE_ext hx hk, hr, hf, decodeE_ext hx hi, hl⟩
  ruleBody := fun c j ls i hki => by
    obtain ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls, hP, hf, hrl, hi⟩ :=
      h.ruleBody c j ls i hki
    exact ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, decodeN_ext hx hc, decodeN_ext hx hj,
      decodeLs_ext hx hls, hP, hf, hrl, decodeE_ext hx hi⟩
  lsimp := fun u v huv => by
    obtain ⟨lu, hu, hv⟩ := h.lsimp u v huv
    exact ⟨lu, decodeL_ext hx hu, decodeL_ext hx hv⟩
  lnz := fun u b hub => by
    obtain ⟨lu, hu, hb⟩ := h.lnz u b hub
    exact ⟨lu, decodeL_ext hx hu, hb⟩
  eqv := fun u v b huv => by
    obtain ⟨lu, lv, hu, hv, hb⟩ := h.eqv u v b huv
    exact ⟨lu, lv, decodeL_ext hx hu, decodeL_ext hx hv, hb⟩
  inst := fun k vs d r hk => by
    obtain ⟨e, es, he, hes, hr⟩ := h.inst k vs d r hk
    exact ⟨e, es, decodeE_ext hx he, decodeList_ext hx hes, decodeE_ext hx hr⟩

/-- **The invariant along a store growth**. -/
theorem KOK.grow {s : RState} {st' : Store} (h : KOK P env fe s) (hwf : st'.WF)
    (hg : Kept.Grows s.store st') : KOK P env fe { s with store := st' } :=
  h.withStore hwf hg.ext (hg.res P h.res (Kept.EnvOK.declRes h.base) (Kept.EnvOK.litRes h.base))
    (EnvOK.grow h.base hwf hg.ext hg.decl hg.natRes hg.strRes)
    (EnvOKV.grow h.base h.view hwf hg.ext hg.decl)

theorem KOKL.withStore {s : RState} {st' : Store} (h : KOKL P env fe s) (hwf : st'.WF)
    (hx : s.store.Ext st') (hres : st'.ResOK P) (hbase : EnvOK st' fe.base P)
    (hview : EnvOKV st' fe env) : KOKL P env fe { s with store := st' } :=
  h.frame (h.toKOK.withStore hwf hx hres hbase hview) rfl rfl hx

theorem KOKL.grow {s : RState} {st' : Store} (h : KOKL P env fe s) (hwf : st'.WF)
    (hg : Kept.Grows s.store st') : KOKL P env fe { s with store := st' } :=
  h.frame (h.toKOK.grow hwf hg) rfl rfl hg.ext

end ConLecheX86.Link
