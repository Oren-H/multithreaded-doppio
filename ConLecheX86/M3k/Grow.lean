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

/-- The type at a node of the smaller store is the same in the larger one; an entry of the names given is such a node or 0. -/
theorem varTy_ext {st st' : Store} (hx : Store.Ext st st') {v : Handle} {w : NodeE} (hv : st.viewE? v = some w) : st'.varTy v = st.varTy v := by
  unfold Store.varTy; rw [hx.viewE? hv, hv]

theorem varTy_zero {st : Store} (hwf : st.WF) : st.varTy 0 = none := by
  unfold Store.varTy
  cases h : st.viewE? 0 with
  | none => rfl
  | some v => exact absurd (viewE_pos hwf h) (Nat.lt_irrefl 0)

theorem nameCount_congr {st st' : Store} {l : List Handle} {d : Nat} {T : Handle} (h : ∀ v ∈ l, st'.varTy v = st.varTy v) :
    nameCount st' l d T = nameCount st l d T := by
  unfold nameCount
  apply List.countP_congr
  intro v hv
  rw [h v (List.mem_of_mem_take hv)]

theorem OpenedOK.varTy_ext {st st' : Store} {l : List Handle} (h : OpenedOK st l) (hwf : st.WF) (hwf' : st'.WF) (hx : Store.Ext st st') :
    ∀ v ∈ l, st'.varTy v = st.varTy v := by
  intro v hv
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hv
  by_cases h0 : v = 0
  · subst h0; rw [varTy_zero hwf, varTy_zero hwf']
  · obtain ⟨T, hT⟩ := h.entry p v hp h0
    exact Link.varTy_ext hx hT

theorem OpenedOK.ext {st st' : Store} {l : List Handle} (h : OpenedOK st l) (hwf : st.WF) (hwf' : st'.WF) (hx : Store.Ext st st') : OpenedOK st' l where
  len := h.len
  entry := fun p v hp h0 => by
    obtain ⟨T, hT⟩ := h.entry p v hp h0
    exact ⟨T, by rw [nameCount_congr (h.varTy_ext hwf hwf' hx)]; exact hx.viewE? hT⟩

theorem CtxOK.ext {st st' : Store} {l : List Handle} (h : CtxOK st l) (hx : Store.Ext st st') : CtxOK st' l where
  entry := fun p v hp h0 => by
    rw [hx.ctx] at hp
    exact h.entry p v hp h0
  len := by rw [hx.ctx]; exact h.len

theorem UTableOK.ext {op : Nat → Expr → CheckM Expr} {st st' : Store} (hx : Store.Ext st st')
    {t : MemoV Handle Handle} (h : UTableOK P op st t) : UTableOK P op st' t := by
  intro k v hkv G
  obtain ⟨a, b, ha, hb, hr, hop⟩ := h k v hkv G
  exact ⟨a, b, decodeE_ext (hx.withCtx G) ha, decodeE_ext (hx.withCtx G) hb, hr, hop⟩

theorem BEntryOK.ext {op : Nat → Expr → Expr → CheckM Bool} {un un' : Expr → Bool → Prop} {st st' : Store} (hx : Store.Ext st st')
    (hu : ∀ e r, un e r → un' e r) {a b : Handle} {r : Bool} (h : BEntryOK P op un st a b r) : BEntryOK P op un' st' a b r := by
  obtain ⟨ea, eb, ha, hb, hra, hrb, hop⟩ := h
  exact ⟨ea, eb, decodeE_ext hx ha, decodeE_ext hx hb, hra, hrb, hop.1, fun h => hu _ _ (hop.2 h)⟩

theorem BTableOK.ext {op : Nat → Expr → Expr → CheckM Bool} {un un' : Expr → Bool → Prop} {st st' : Store} (hx : Store.Ext st st')
    (hu : ∀ e r, un e r → un' e r) {t : MemoV (Handle × Handle) Bool} (h : BTableOK P op un st t) : BTableOK P op un' st' t := by
  intro a b r hab G
  obtain ⟨ea, eb, ha, hb, hra, hrb, hop⟩ := h a b r hab G
  exact ⟨ea, eb, decodeE_ext (hx.withCtx G) ha, decodeE_ext (hx.withCtx G) hb, hra, hrb, hop.1, fun h => hu _ _ (hop.2 h)⟩

theorem MemoSetOK.ext {eager : Bool} {st st' : Store} (hx : Store.Ext st st') {ms : MemoSet}
    (h : MemoSetOK P eager env st ms) : MemoSetOK P eager env st' ms :=
  ⟨fun sl => (h.slot sl).ext hx, h.defeq.ext hx fun _ _ => UnitAns.ext hx, fun he k v hk G E hE => by
    obtain ⟨a, -, ha, -⟩ := h.slot .whnf k v hk G
    obtain rfl := Option.some.inj ((decodeE_ext (hx.withCtx G) ha).symm.trans hE)
    exact (h.rounds he k v hk G _ ha).ext hx, fun k W hk G => by
    rcases h.want k W hk G with ⟨⟨t, b, hl⟩, a, w, v, ha, hw, hs⟩ | ⟨f, x, w, ha, hw, hs⟩
    · exact .inl ⟨⟨t, b, decodeE_ext (hx.withCtx G) hl⟩, a, w, v, decodeE_ext (hx.withCtx G) ha, decodeE_ext (hx.withCtx G) hw, hs⟩
    · exact .inr ⟨f, x, w, decodeE_ext (hx.withCtx G) ha, decodeE_ext (hx.withCtx G) hw, hs⟩,
    fun i a b r hk G => (h.ways i a b r hk G).ext (hx.withCtx G) fun _ _ => UnitAns.ext hx, h.defeq2.ext hx fun _ _ => UnitAns.ext hx⟩

theorem MaskWordOK.ext {st st' : Store} (hx : Store.Ext st st') {x : BitVec 64} (h : MaskWordOK P st x) : MaskWordOK P st' x := by
  rcases h with h0 | ⟨W, hW, hr, hm⟩
  · exact .inl h0
  · exact .inr ⟨W, decodeE_ext hx hW, hr, hm⟩

/-- **The invariant at a larger store**: the memos keep their meaning (old decodes unchanged); the
parts that read more than decodes are given. -/
theorem KOK.withStore {s : RState} {st' : Store} (h : KOK P env fe s) (hwf : st'.WF)
    (hx : s.store.Ext st') (hres : st'.ResOK P) (hbase : EnvOK st' fe.base P)
    (hview : EnvOKV st' fe env) : KOK P env fe { s with store := st' } where
  tabP := h.tabP
  tabC := h.tabC
  maskOK := fun x hm G => (h.maskOK x hm G).ext (hx.withCtx G)
  askOK := fun i a ha => (h.askOK i a ha).ext hx
  rkOK := fun i a ha => (h.rkOK i a ha).ext hx
  ext := h.ext
  wf := hwf
  base := hbase
  view := hview
  res := hres
  plain := h.plain.ext hx
  eagerM := h.eagerM.ext hx
  constTy := fun k i hki => by
    rcases h.constTy k i hki with h1 | ⟨n, us, ci, hk, hr, hf, hi⟩
    · exact .inl h1
    exact .inr ⟨n, us, ci, decodeE_ext hx hk, hr, hf, decodeE_ext hx hi⟩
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
  inst := fun k vs d r hk G => by
    obtain ⟨e, es, he, hes, hr⟩ := h.inst k vs d r hk G
    exact ⟨e, es, decodeE_ext (hx.withCtx G) he, decodeList_ext (hx.withCtx G) hes, decodeE_ext (hx.withCtx G) hr⟩
  opened := h.opened.ext h.wf hwf hx
  names := h.names.ext hx
  strict := h.strict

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

/-! ### The head machine's words -/

/-- **The head machine's words say nothing of the environment** but for the masks, the states met before and the kept answers about recursors: with right ones the invariant holds. -/
theorem KOK.wordsA {s : RState} (h : KOK P env fe s) (q : HmSt) (hq : ∀ x ∈ q.mask, ∀ G, MaskWordOK P (s.store.withCtx G) x)
    (ha : ∀ i a, q.ask.get? i = some a → AskSlotOK P s.store a) (hk : ∀ i a, q.rk.get? i = some a → RkSlotOK P s.store a) : KOK P env fe { s with hm := q } where
  wf := h.wf
  base := h.base
  view := h.view
  res := h.res
  plain := h.plain
  eagerM := h.eagerM
  constTy := h.constTy
  constVal := h.constVal
  ruleBody := h.ruleBody
  lsimp := h.lsimp
  lnz := h.lnz
  eqv := h.eqv
  inst := h.inst
  tabP := h.tabP
  opened := h.opened
  names := h.names
  strict := h.strict
  tabC := h.tabC
  maskOK := hq
  askOK := ha
  rkOK := hk
  ext := h.ext

/-- The same with the states met before as they are. -/
theorem KOK.words {s : RState} (h : KOK P env fe s) (q : HmSt) (hq : ∀ x ∈ q.mask, ∀ G, MaskWordOK P (s.store.withCtx G) x) (ha : q.ask = s.hm.ask := by rfl) (hk : q.rk = s.hm.rk := by rfl) :
    KOK P env fe { s with hm := q } := h.wordsA q hq (fun i a hi => h.askOK i a (ha ▸ hi)) fun i a hi => h.rkOK i a (hk ▸ hi)

theorem KOK.hm {s : RState} (h : KOK P env fe s) (q : HmSt) (hq : q.mask = s.hm.mask) (ha : q.ask = s.hm.ask := by rfl) (hk : q.rk = s.hm.rk := by rfl) : KOK P env fe { s with hm := q } :=
  h.words q (fun x hm => h.maskOK x (hq ▸ hm)) ha hk

/-- **The head machine's words say nothing of the environment.** -/
theorem KOKL.hm {s : RState} (h : KOKL P env fe s) (q : HmSt) (hq : q.mask = s.hm.mask) (ha : q.ask = s.hm.ask := by rfl) (hk : q.rk = s.hm.rk := by rfl) : KOKL P env fe { s with hm := q } :=
  h.frame (KOK.hm h.toKOK q hq ha hk) rfl rfl (Store.Ext.refl _)

/-- **A right word may be put into the masks.** -/
theorem KOKL.words {s : RState} (h : KOKL P env fe s) (q : HmSt) (hq : ∀ x ∈ q.mask, ∀ G, MaskWordOK P (s.store.withCtx G) x) (ha : q.ask = s.hm.ask := by rfl) (hk : q.rk = s.hm.rk := by rfl) :
    KOKL P env fe { s with hm := q } := h.frame (KOK.words h.toKOK q hq ha hk) rfl rfl (Store.Ext.refl _)

/-! ### The states met before -/

/-- **A right record may be put into the states met before.** -/
theorem KOK.askPut {s : RState} (h : KOK P env fe s) (i : Nat) {a : AskSlot} (ha : AskSlotOK P s.store a) :
    KOK P env fe { s with hm := { s.hm with ask := s.hm.ask.insert i a } } := h.wordsA _ h.maskOK (fun j b hb => by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hb
  split at hb
  · cases hb; exact ha
  · exact h.askOK j b (by rw [Std.HashMap.get?_eq_getElem?]; exact hb)) h.rkOK

theorem KOKL.askPut {s : RState} (h : KOKL P env fe s) (i : Nat) {a : AskSlot} (ha : AskSlotOK P s.store a) :
    KOKL P env fe { s with hm := { s.hm with ask := s.hm.ask.insert i a } } := h.frame (h.toKOK.askPut i ha) rfl rfl (Store.Ext.refl _)

/-- **A right answer about a recursor may be kept.** -/
theorem KOK.rkPut {s : RState} (h : KOK P env fe s) (i : Nat) {a : RkSlot} (ha : RkSlotOK P s.store a) :
    KOK P env fe { s with hm := { s.hm with rk := s.hm.rk.insert i a } } := h.wordsA _ h.maskOK h.askOK fun j b hb => by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hb
  split at hb
  · cases hb; exact ha
  · exact h.rkOK j b (by rw [Std.HashMap.get?_eq_getElem?]; exact hb)

theorem KOKL.rkPut {s : RState} (h : KOKL P env fe s) (i : Nat) {a : RkSlot} (ha : RkSlotOK P s.store a) :
    KOKL P env fe { s with hm := { s.hm with rk := s.hm.rk.insert i a } } := h.frame (h.toKOK.rkPut i ha) rfl rfl (Store.Ext.refl _)

theorem KOK.askHit {s : RState} (h : KOK P env fe s) (henv : EnvWF env) {i : Nat} {a : AskSlot} (ha : s.hm.ask.get? i = some a) {v : Handle}
    (hv : (s.plain.get .whnf).get? a.e = some v) {C : Expr} {As : List Expr} (hC : s.store.decodeE a.c = some C) (hA : s.store.decodeList a.args = some As) {d : Nat}
    (hw : Expr.WScoped d (Expr.mkAppN C As)) :
    ConLecheX86.Model.ResT P (Expr.mkAppN C As) ∧ Counted (ConLecheX86.Model.ResT P) env false s.store (Expr.mkAppN C As) ∧
      SimE (whnf .verified false env) d (Expr.mkAppN C As) s.store v := by
  have h1 := h.askOK i a ha
  obtain ⟨h2, h3⟩ := (h1.kept h.ext).hit henv h.wf (fun G => let ⟨E, V, e1, e2, _, e4⟩ := h.plain.slot .whnf a.e v hv G; ⟨E, V, e1, e2, e4⟩)
    (fun G E hE => h.plain.rounds rfl a.e v hv G E hE) hC hA hw
  exact ⟨h1.res h.wf hC hA, h2, h3⟩

end ConLecheX86.Link
