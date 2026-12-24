module

public import ConLecheX86.M2.KOK

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The decodes kept on a set of handles -/

/-- **Every decode of `st` at a handle of `K` is a decode of `st'`**, at every kind `KOK` reads, whatever variables are open. -/
structure DecKept (st st' : Store) (K : Handle → Bool) : Prop where
  ctx : st'.ctx = st.ctx
  eAt : ∀ (G : List Handle) h x, K h = true → (st.withCtx G).decodeE h = some x → (st'.withCtx G).decodeE h = some x
  n : ∀ h x, K h = true → st.decodeN h = some x → st'.decodeN h = some x
  l : ∀ h x, K h = true → st.decodeL h = some x → st'.decodeL h = some x
  ls : ∀ h x, K h = true → st.decodeLs h = some x → st'.decodeLs h = some x

/-- With the variables that are open now. -/
theorem DecKept.e {st st' : Store} {K : Handle → Bool} (hk : DecKept st st' K) (h : Handle) (x : Expr) (hK : K h = true) (hd : st.decodeE h = some x) :
    st'.decodeE h = some x := by
  have := hk.eAt st.ctx h x hK hd
  rw [← hk.ctx] at this
  exact this

/-- A list of expression handles of `K`, pointwise. -/
theorem DecKept.list {st st' : Store} {K : Handle → Bool} (hk : DecKept st st' K) (G : List Handle) :
    ∀ {hs : List Handle} {es : List Expr}, (∀ x ∈ hs, K x = true) →
      (st.withCtx G).decodeList hs = some es → (st'.withCtx G).decodeList hs = some es
  | [], es, _, h => by simpa [Store.decodeList] using h
  | x :: hs, es, hK, h => by
    have ih : ∀ {es : List Expr}, (st.withCtx G).decodeList hs = some es → (st'.withCtx G).decodeList hs = some es :=
      fun h' => DecKept.list hk G (fun y hy => hK y (List.mem_cons_of_mem _ hy)) h'
    unfold Store.decodeList at h ih ⊢
    rw [List.mapM_cons] at h ⊢
    cases hx : (st.withCtx G).decodeE x with
    | none => simp [hx] at h
    | some a =>
      cases hr : hs.mapM (st.withCtx G).decodeE with
      | none => simp [hx, hr] at h
      | some as =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        cases h
        have h1 := hk.eAt G x a (hK x List.mem_cons_self) hx
        have h2 := ih hr
        simp [h1, h2]

/-- The identity keeps every decode. -/
theorem DecKept.refl (st : Store) (K : Handle → Bool) : DecKept st st K :=
  ⟨rfl, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

/-- Kept on `K`, then grown (`Store.Ext`: the promotion's interns, M1's `decode*_ext`), is kept on `K`. -/
theorem DecKept.trans {st₁ st₂ st₃ : Store} {K : Handle → Bool} (h₁ : DecKept st₁ st₂ K) (hc : st₃.ctx = st₂.ctx)
    (h₂ : ∀ h, K h = true → (∀ G x, (st₂.withCtx G).decodeE h = some x → (st₃.withCtx G).decodeE h = some x) ∧
      (∀ x, st₂.decodeN h = some x → st₃.decodeN h = some x) ∧
      (∀ x, st₂.decodeL h = some x → st₃.decodeL h = some x) ∧
      (∀ x, st₂.decodeLs h = some x → st₃.decodeLs h = some x)) : DecKept st₁ st₃ K :=
  ⟨hc.trans h₁.ctx, fun G h x hK hd => (h₂ h hK).1 G x (h₁.eAt G h x hK hd),
   fun h x hK hd => (h₂ h hK).2.1 x (h₁.n h x hK hd),
   fun h x hK hd => (h₂ h hK).2.2.1 x (h₁.l h x hK hd),
   fun h x hK hd => (h₂ h hK).2.2.2 x (h₁.ls h x hK hd)⟩

/-- No name is given. -/
theorem OpenedOK.nil (st : Store) : OpenedOK st [] := ⟨Nat.zero_le _, fun _ _ h => by simp at h⟩

/-- Nothing is open. -/
theorem CtxOK.nil {st : Store} {l : List Handle} (h : st.ctx = []) : CtxOK st l :=
  ⟨fun _ _ hp => by rw [h] at hp; simp at hp, by rw [h]; exact Nat.zero_le _⟩

/-! ## A sub-state: every probe answer of `s'` is one of `s`, on handles of `K` -/

/-- **`s'` answers only what `s` answers, and only on handles of `K`**, at every table `KOK` reads. -/
structure SubT (K : Handle → Bool) (s s' : RState) : Prop where
  u : ∀ eager sl k v, s'.getU eager sl k = some v →
    s.getU eager sl k = some v ∧ K k = true ∧ K v = true ∧
      (sl = .whnf → ∀ G h E, (s.store.withCtx G).decodeE h = some E → (s'.store.withCtx G).decodeE h = some E)
  b : ∀ eager a b r, s'.getB eager (a, b) = some r →
    s.getB eager (a, b) = some r ∧ K a = true ∧ K b = true ∧
      (a = b → ∀ G h E, (s.store.withCtx G).decodeE h = some E → (s'.store.withCtx G).decodeE h = some E)
  constTy : ∀ k i, s'.constTy.get? k = some i → s.constTy.get? k = some i ∧ K k = true ∧ (i = 1 ∨ K i = true)
  constVal : ∀ k i, s'.constVal.get? k = some i → s.constVal.get? k = some i ∧ K k = true ∧ K i = true
  ruleBody : ∀ c j ls i, s'.ruleBody.get? (c, j, ls) = some i →
    s.ruleBody.get? (c, j, ls) = some i ∧ K c = true ∧ K j = true ∧ K ls = true ∧ K i = true
  lsimp : ∀ u v, s'.lsimp.get? u = some v → s.lsimp.get? u = some v ∧ K u = true ∧ K v = true
  lnz : ∀ u b, s'.lnz.get? u = some b → s.lnz.get? u = some b ∧ K u = true
  eqv : ∀ u v b, s'.eqv.get? (u, v) = some b → s.eqv.get? (u, v) = some b ∧ K u = true ∧ K v = true
  inst : ∀ k vs d r, s'.inst.get? (k, vs, d) = some r →
    s.inst.get? (k, vs, d) = some r ∧ K k = true ∧ (∀ x ∈ vs, K x = true) ∧ K r = true
  mask : ∀ x ∈ s'.hm.mask, x = 0#64
  ask : ∀ i, s'.hm.ask.get? i = none
  want : ∀ k W, s'.getW k = some W → s.getW k = some W ∧ K k = true ∧ K W = true
  rk : ∀ i, s'.hm.rk.get? i = none
  /-- every way of the pairs' table by itself -/
  ways : ∀ eager i old a b r, s'.wayAt eager i old (a, b) = some r → s.wayAt eager i old (a, b) = some r ∧ K a = true ∧ K b = true ∧
    (a = b → ∀ G h E, (s.store.withCtx G).decodeE h = some E → (s'.store.withCtx G).decodeE h = some E)
  /-- the lasting pairs of the second home -/
  two : ∀ eager a b r, s'.pair2[(((a, b), pairTag eager false) : PairKey)]? = some r → s.pair2[(((a, b), pairTag eager false) : PairKey)]? = some r ∧ K a = true ∧ K b = true ∧
    (a = b → ∀ G h E, (s.store.withCtx G).decodeE h = some E → (s'.store.withCtx G).decodeE h = some E)

/-- A slot's memo of a tower is the unary probe at that slot. -/
theorem memos_get (s : RState) (eager : Bool) (sl : Slot) (k : Handle) :
    ((s.memos eager).get sl).get? k = s.getU eager sl k := by
  cases sl <;> rfl

/-- **One tower's memo set at a sub-state.** -/
theorem MemoSetOK.sub {P env : Env} {eager : Bool} {s s' : RState} {K : Handle → Bool}
    (hm : MemoSetOK P eager env s.store (s.memos eager)) (hk : DecKept s.store s'.store K)
    (hs : SubT K s s') : MemoSetOK P eager env s'.store (s'.memos eager) := by
  refine ⟨fun sl k v hkv G => ?_, fun a b r hab G => ?_, fun he k v hkv G E hE => ?_, fun k W hkW G => ?_,
    fun i a b r hw G => ?_, fun a b r hw G => ?_⟩
  · rw [memos_get] at hkv
    obtain ⟨h0, hK, hV, -⟩ := hs.u eager sl k v hkv
    obtain ⟨a, b, hda, hdb, hra, hop⟩ := hm.slot sl k v (by rw [memos_get]; exact h0) G
    exact ⟨a, b, hk.eAt G k a hK hda, hk.eAt G v b hV hdb, hra, hop⟩
  · obtain ⟨h0, hA, hB, hD⟩ := hs.b eager a b r hab
    obtain ⟨ea, eb, hda, hdb, hra, hrb, hop⟩ := hm.defeq a b r h0 G
    exact ⟨ea, eb, hk.eAt G a ea hA hda, hk.eAt G b eb hB hdb, hra, hrb, hop.1, fun h => (hop.2 h).of_dec (hD h)⟩
  · rw [memos_get] at hkv
    obtain ⟨h0, -, -, hD⟩ := hs.u eager .whnf k v hkv
    have h0' : ((s.memos eager).get .whnf).get? k = some v := by rw [memos_get]; exact h0
    obtain ⟨a, -, hda, -⟩ := hm.slot .whnf k v h0' G
    obtain rfl := Option.some.inj ((hD rfl G _ _ hda).symm.trans hE)
    exact (hm.rounds he k v h0' G _ hda).of_dec (hD rfl)
  · have h1 : (if eager then none else s'.getW k) = some W := hkW
    cases eager with
    | true => exact nomatch h1
    | false =>
      obtain ⟨h0, hK, hW⟩ := hs.want k W h1
      rcases hm.want k W h0 G with ⟨⟨t, b, hl⟩, a, w, v, hda, hdw, hr⟩ | ⟨f, x, w, hda, hdw, hr⟩
      · exact .inl ⟨⟨t, b, hk.eAt G k _ hK hl⟩, a, w, v, hk.eAt G k a hK hda, hk.eAt G W w hW hdw, hr⟩
      · exact .inr ⟨f, x, w, hk.eAt G k _ hK hda, hk.eAt G W w hW hdw, hr⟩
  · obtain ⟨h0, hA, hB, hD⟩ := hs.ways eager i.1 i.2 a b r hw
    obtain ⟨ea, eb, hda, hdb, hra, hrb, hop⟩ := hm.ways i a b r h0 G
    exact ⟨ea, eb, hk.eAt G a ea hA hda, hk.eAt G b eb hB hdb, hra, hrb, hop.1, fun h => (hop.2 h).of_dec (hD h)⟩
  · obtain ⟨h0, hA, hB, hD⟩ := hs.two eager a b r hw
    obtain ⟨ea, eb, hda, hdb, hra, hrb, hop⟩ := hm.defeq2 a b r h0 G
    exact ⟨ea, eb, hk.eAt G a ea hA hda, hk.eAt G b eb hB hdb, hra, hrb, hop.1, fun h => (hop.2 h).of_dec (hD h)⟩

/-- **THE KNOT'S INVARIANT AT A SUB-STATE**: every clause of `KOK` speaks of the decodes of a row's own
handles, so a state whose rows are rows of `s` on handles of `K`, over a store that keeps the decodes on
`K`, satisfies it once its store part holds (`WF`, the two environment views, the R bits). -/
theorem KOK.sub {P env : Env} {fe fe' : EnvV} {s s' : RState} {K : Handle → Bool}
    (h : KOK P env fe s) (hk : DecKept s.store s'.store K) (hs : SubT K s s')
    (hwf : s'.store.WF) (hb : EnvOK s'.store fe'.base P) (hv : EnvOKV s'.store fe' env)
    (hres : s'.store.ResOK P) (hop : OpenedOK s'.store s'.opened) (hnm : CtxOK s'.store s'.opened) (hst : s'.strict = true) : KOK P env fe' s' := by
  refine ⟨hwf, hb, hv, hres, MemoSetOK.sub h.plain hk hs, MemoSetOK.sub h.eagerM hk hs,
    fun k i hki => ?_, fun k i hki => ?_, fun c j ls i hki => ?_, fun u v huv => ?_,
    fun u b hub => ?_, fun u v b huv => ?_, fun k vs d r hk' G => ?_, hop, hnm, hst, h.tabP, h.tabC, fun x hm _ => .inl (hs.mask x hm),
    fun i a ha => (nomatch (hs.ask i).symm.trans ha), fun i a ha => (nomatch (hs.rk i).symm.trans ha), h.ext⟩
  · obtain ⟨h0, hK, hI⟩ := hs.constTy k i hki
    rcases h.constTy k i h0 with h1 | ⟨n, us, ci, hd, hres', hf, hi⟩
    · exact .inl h1
    rcases hI with h1 | hI
    · exact .inl h1
    exact .inr ⟨n, us, ci, hk.e k _ hK hd, hres', hf, hk.e i _ hI hi⟩
  · obtain ⟨h0, hK, hI⟩ := hs.constVal k i hki
    obtain ⟨n, us, cv, v, hint, hd, hres', hf, hi, hl⟩ := h.constVal k i h0
    exact ⟨n, us, cv, v, hint, hk.e k _ hK hd, hres', hf, hk.e i _ hI hi, hl⟩
  · obtain ⟨h0, hC, hJ, hL, hI⟩ := hs.ruleBody c j ls i hki
    obtain ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls, hPc, hf, hrl, hi⟩ :=
      h.ruleBody c j ls i h0
    exact ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hk.n c _ hC hc, hk.n j _ hJ hj,
      hk.ls ls _ hL hls, hPc, hf, hrl, hk.e i _ hI hi⟩
  · obtain ⟨h0, hU, hV⟩ := hs.lsimp u v huv
    obtain ⟨lu, hu, hv'⟩ := h.lsimp u v h0
    exact ⟨lu, hk.l u _ hU hu, hk.l v _ hV hv'⟩
  · obtain ⟨h0, hU⟩ := hs.lnz u b hub
    obtain ⟨lu, hu, hb'⟩ := h.lnz u b h0
    exact ⟨lu, hk.l u _ hU hu, hb'⟩
  · obtain ⟨h0, hU, hV⟩ := hs.eqv u v b huv
    obtain ⟨lu, lv, hu, hv', he⟩ := h.eqv u v b h0
    exact ⟨lu, lv, hk.l u _ hU hu, hk.l v _ hV hv', he⟩
  · obtain ⟨h0, hK, hVs, hR⟩ := hs.inst k vs d r hk'
    obtain ⟨e, es, he, hes, hr⟩ := h.inst k vs d r h0 G
    exact ⟨e, es, hk.eAt G k _ hK he, hk.list G hVs hes, hk.eAt G r _ hR hr⟩

theorem ResOK.of_kept {env : Env} {st st' : Store} {K : Handle → Bool} (hR : st.ResOK env)
    (hk : DecKept st st' K) (hbits : ∀ g, st'.resBit g = true → st.resBit g = true ∧ K g = true) :
    st'.ResOK env := by
  intro g hg
  obtain ⟨h0, hK⟩ := hbits g hg
  obtain ⟨e, he, hr⟩ := hR g h0
  exact ⟨e, hk.e g e hK he, hr⟩

/-! ## The model's flush of the tables -/

/-- The rows of a memo that pass a test (the machine zeroes the others). -/
@[expose] def _root_.ConLecheX86.Model.Memo.keep {K V : Type} [BEq K] [Hashable K] (t : Memo K V) (p : K → V → Bool) : Memo K V := ⟨t.map.filter p⟩

/-- A row of the kept memo is a row of the memo that passes the test. -/
theorem _root_.ConLecheX86.Model.Memo.get?_keep {K V : Type} [BEq K] [Hashable K] [LawfulBEq K] {t : Memo K V} {p : K → V → Bool} {k : K} {v : V}
    (h : (t.keep p).get? k = some v) : t.get? k = some v ∧ p k v = true := by
  simp only [Memo.keep, Memo.get?, Std.HashMap.getElem?_filter'] at h
  cases hk : t.map[k]? with
  | none => simp [hk] at h
  | some w =>
    rw [hk] at h
    simp only [Option.filter_some] at h
    split at h
    · rename_i hp; cases h; exact ⟨hk, hp⟩
    · cases h

@[expose] def _root_.ConLecheX86.Model.RState.flushT (K : Handle → Bool) (st' : Store) (s : RState) :
    RState :=
  { s with
    store := st'
    t1 := s.t1.keep fun k v => K k && K v
    t2 := s.t2.keep fun k v => K k && K v
    xrec := {}
    pair := {}
    pair2 := {}
    constTy := s.constTy.keep fun k v => K k && (v == 1 || K v)
    constVal := s.constVal.keep fun k v => K k && K v
    ruleC := {}
    lsimp := s.lsimp.keep fun k v => K k && K v
    lnz := s.lnz.keep fun k _ => K k
    leqvC := {}
    inst := {}
    hm := s.hm.flush
    opened := []
    lows := [] }

/-- **The flushed tables are a sub-state**: every row left has its handles in `K` and was a row before. -/
theorem SubT.flushT (K : Handle → Bool) (st' : Store) (s : RState) : SubT K s (s.flushT K st') := by
  refine ⟨fun eager sl k v h => ?_, fun eager a b r h => ?_, fun k i h => ?_, fun k i h => ?_,
    fun c j ls i h => ?_, fun u v h => ?_, fun u b h => ?_, fun u v b h => ?_, fun k vs d r h => ?_, fun _ h => List.eq_of_mem_replicate h,
    (fun i => by show ({} : Std.HashMap Nat AskSlot).get? i = none; simp), (fun k W h => by simp [RState.getW, RState.flushT] at h),
    (fun i => by show ({} : Std.HashMap Nat RkSlot).get? i = none; simp), (fun _ _ _ _ _ _ hx => by simp [RState.wayAt, RState.flushT] at hx), fun _ _ _ _ hx => by simp [RState.flushT] at hx⟩
  · cases eager <;> cases sl <;>
      simp only [RState.getU, RState.flushT, Std.HashMap.getElem?_empty, Option.bind_none,
        reduceCtorEq] at h ⊢
    · obtain ⟨h0, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h0, hp.1, hp.2, fun h => nomatch h⟩
    · obtain ⟨h0, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h0, hp.1, hp.2, fun h => nomatch h⟩
  · have hz : ∀ t : RState, t.pair = {} → t.getB eager (a, b) = none := by
      intro t ht
      simp only [RState.getB, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT K st') rfl] at h
    cases h
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.constTy) h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    exact ⟨h0, hp⟩
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.constVal) h
    simp only [Bool.and_eq_true] at hp
    exact ⟨h0, hp⟩
  · have hz : ∀ t : RState, t.ruleC = {} → t.ruleBody.get? (c, j, ls) = none := by
      intro t ht
      simp only [RState.ruleBody, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT K st') rfl] at h
    cases h
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.lsimp) h
    simp only [Bool.and_eq_true] at hp
    exact ⟨h0, hp⟩
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.lnz) h
    exact ⟨h0, hp⟩
  · have hz : ∀ t : RState, t.leqvC = {} → t.eqv.get? (u, v) = none := by
      intro t ht
      simp only [RState.eqv, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT K st') rfl] at h
    cases h
  · simp [RState.flushT, Memo.get?_empty] at h

theorem KOK.flushT {P env : Env} {fe fe' : EnvV} {s : RState} {K : Handle → Bool} {st' : Store}
    (h : KOK P env fe s) (hk : DecKept s.store st' K) (hwf : st'.WF) (hb : EnvOK st' fe'.base P)
    (hv : EnvOKV st' fe' env) (hres : st'.ResOK P) (hctx : st'.ctx = []) : KOK P env fe' (s.flushT K st') :=
  KOK.sub h hk (SubT.flushT K st' s) hwf hb hv hres (OpenedOK.nil st') (CtxOK.nil hctx) h.strict

/-- The same with the R bits read off the kept store (`ResOK.of_kept`). -/
theorem KOK.flushT_bits {P env : Env} {fe fe' : EnvV} {s : RState} {K : Handle → Bool} {st' : Store}
    (h : KOK P env fe s) (hk : DecKept s.store st' K) (hwf : st'.WF) (hb : EnvOK st' fe'.base P)
    (hv : EnvOKV st' fe' env)
    (hbits : ∀ g, st'.resBit g = true → s.store.resBit g = true ∧ K g = true) (hctx : st'.ctx = []) :
    KOK P env fe' (s.flushT K st') :=
  KOK.flushT h hk hwf hb hv (ResOK.of_kept h.res hk hbits) hctx

end ConLecheX86.Link.Kept
