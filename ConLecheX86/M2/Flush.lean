module

public import ConLecheX86.M2.KOK

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The decodes kept on a set of handles -/

/-- **Every decode of `st` at a handle of `K` is a decode of `st'`**, at every kind `KOK` reads. -/
structure DecKept (st st' : Store) (K : Handle → Bool) : Prop where
  e : ∀ h x, K h = true → st.decodeE h = some x → st'.decodeE h = some x
  n : ∀ h x, K h = true → st.decodeN h = some x → st'.decodeN h = some x
  l : ∀ h x, K h = true → st.decodeL h = some x → st'.decodeL h = some x
  ls : ∀ h x, K h = true → st.decodeLs h = some x → st'.decodeLs h = some x

/-- A list of expression handles of `K`, pointwise. -/
theorem DecKept.list {st st' : Store} {K : Handle → Bool} (hk : DecKept st st' K) :
    ∀ {hs : List Handle} {es : List Expr}, (∀ x ∈ hs, K x = true) →
      st.decodeList hs = some es → st'.decodeList hs = some es
  | [], es, _, h => by simpa [Store.decodeList] using h
  | x :: hs, es, hK, h => by
    have ih : ∀ {es : List Expr}, st.decodeList hs = some es → st'.decodeList hs = some es :=
      fun h' => DecKept.list hk (fun y hy => hK y (List.mem_cons_of_mem _ hy)) h'
    unfold Store.decodeList at h ih ⊢
    rw [List.mapM_cons] at h ⊢
    cases hx : st.decodeE x with
    | none => simp [hx] at h
    | some a =>
      cases hr : hs.mapM st.decodeE with
      | none => simp [hx, hr] at h
      | some as =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        cases h
        have h1 := hk.e x a (hK x List.mem_cons_self) hx
        have h2 := ih hr
        simp [h1, h2]

/-- The identity keeps every decode. -/
theorem DecKept.refl (st : Store) (K : Handle → Bool) : DecKept st st K :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

/-- Kept on `K`, then grown (`Store.Ext`: the promotion's interns, M1's `decode*_ext`), is kept on `K`. -/
theorem DecKept.trans {st₁ st₂ st₃ : Store} {K : Handle → Bool} (h₁ : DecKept st₁ st₂ K)
    (h₂ : ∀ h, K h = true → (∀ x, st₂.decodeE h = some x → st₃.decodeE h = some x) ∧
      (∀ x, st₂.decodeN h = some x → st₃.decodeN h = some x) ∧
      (∀ x, st₂.decodeL h = some x → st₃.decodeL h = some x) ∧
      (∀ x, st₂.decodeLs h = some x → st₃.decodeLs h = some x)) : DecKept st₁ st₃ K :=
  ⟨fun h x hK hd => (h₂ h hK).1 x (h₁.e h x hK hd),
   fun h x hK hd => (h₂ h hK).2.1 x (h₁.n h x hK hd),
   fun h x hK hd => (h₂ h hK).2.2.1 x (h₁.l h x hK hd),
   fun h x hK hd => (h₂ h hK).2.2.2 x (h₁.ls h x hK hd)⟩

/-! ## A sub-state: every probe answer of `s'` is one of `s`, on handles of `K` -/

/-- **`s'` answers only what `s` answers, and only on handles of `K`**, at every table `KOK` reads. -/
structure SubT (K : Handle → Bool) (s s' : RState) : Prop where
  u : ∀ eager sl k v, s'.getU eager sl k = some v →
    s.getU eager sl k = some v ∧ K k = true ∧ K v = true
  b : ∀ eager a b r, s'.getB eager (a, b) = some r →
    s.getB eager (a, b) = some r ∧ K a = true ∧ K b = true
  constTy : ∀ k i, s'.constTy.get? k = some i → s.constTy.get? k = some i ∧ K k = true ∧ K i = true
  constVal : ∀ k i, s'.constVal.get? k = some i → s.constVal.get? k = some i ∧ K k = true ∧ K i = true
  ruleBody : ∀ c j ls i, s'.ruleBody.get? (c, j, ls) = some i →
    s.ruleBody.get? (c, j, ls) = some i ∧ K c = true ∧ K j = true ∧ K ls = true ∧ K i = true
  lsimp : ∀ u v, s'.lsimp.get? u = some v → s.lsimp.get? u = some v ∧ K u = true ∧ K v = true
  lnz : ∀ u b, s'.lnz.get? u = some b → s.lnz.get? u = some b ∧ K u = true
  eqv : ∀ u v b, s'.eqv.get? (u, v) = some b → s.eqv.get? (u, v) = some b ∧ K u = true ∧ K v = true
  inst : ∀ k vs d r, s'.inst.get? (k, vs, d) = some r →
    s.inst.get? (k, vs, d) = some r ∧ K k = true ∧ (∀ x ∈ vs, K x = true) ∧ K r = true

/-- A slot's memo of a tower is the unary probe at that slot. -/
theorem memos_get (s : RState) (eager : Bool) (sl : Slot) (k : Handle) :
    ((s.memos eager).get sl).get? k = s.getU eager sl k := by
  cases sl <;> rfl

/-- **One tower's memo set at a sub-state.** -/
theorem MemoSetOK.sub {P env : Env} {eager : Bool} {s s' : RState} {K : Handle → Bool}
    (hm : MemoSetOK P eager env s.store (s.memos eager)) (hk : DecKept s.store s'.store K)
    (hs : SubT K s s') : MemoSetOK P eager env s'.store (s'.memos eager) := by
  refine ⟨fun sl k v hkv => ?_, fun a b r hab => ?_⟩
  · rw [memos_get] at hkv
    obtain ⟨h0, hK, hV⟩ := hs.u eager sl k v hkv
    obtain ⟨a, b, hda, hdb, hra, hop⟩ := hm.slot sl k v (by rw [memos_get]; exact h0)
    exact ⟨a, b, hk.e k a hK hda, hk.e v b hV hdb, hra, hop⟩
  · obtain ⟨h0, hA, hB⟩ := hs.b eager a b r hab
    obtain ⟨ea, eb, hda, hdb, hra, hrb, hop⟩ := hm.defeq a b r h0
    exact ⟨ea, eb, hk.e a ea hA hda, hk.e b eb hB hdb, hra, hrb, hop⟩

/-- **THE KNOT'S INVARIANT AT A SUB-STATE**: every clause of `KOK` speaks of the decodes of a row's own
handles, so a state whose rows are rows of `s` on handles of `K`, over a store that keeps the decodes on
`K`, satisfies it once its store part holds (`WF`, the two environment views, the R bits). -/
theorem KOK.sub {P env : Env} {fe fe' : EnvV} {s s' : RState} {K : Handle → Bool}
    (h : KOK P env fe s) (hk : DecKept s.store s'.store K) (hs : SubT K s s')
    (hwf : s'.store.WF) (hb : EnvOK s'.store fe'.base P) (hv : EnvOKV s'.store fe' env)
    (hres : s'.store.ResOK P) : KOK P env fe' s' := by
  refine ⟨hwf, hb, hv, hres, MemoSetOK.sub h.plain hk hs, MemoSetOK.sub h.eagerM hk hs,
    fun k i hki => ?_, fun k i hki => ?_, fun c j ls i hki => ?_, fun u v huv => ?_,
    fun u b hub => ?_, fun u v b huv => ?_, fun k vs d r hk' => ?_, h.tabP, h.tabC⟩
  · obtain ⟨h0, hK, hI⟩ := hs.constTy k i hki
    obtain ⟨n, us, ci, hd, hres', hf, hi⟩ := h.constTy k i h0
    exact ⟨n, us, ci, hk.e k _ hK hd, hres', hf, hk.e i _ hI hi⟩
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
    obtain ⟨e, es, he, hes, hr⟩ := h.inst k vs d r h0
    exact ⟨e, es, hk.e k _ hK he, hk.list hVs hes, hk.e r _ hR hr⟩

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
    constTy := s.constTy.keep fun k v => K k && K v
    constVal := s.constVal.keep fun k v => K k && K v
    ruleC := {}
    lsimp := s.lsimp.keep fun k v => K k && K v
    lnz := s.lnz.keep fun k _ => K k
    leqvC := {}
    inst := {} }

/-- **The flushed tables are a sub-state**: every row left has its handles in `K` and was a row before. -/
theorem SubT.flushT (K : Handle → Bool) (st' : Store) (s : RState) : SubT K s (s.flushT K st') := by
  refine ⟨fun eager sl k v h => ?_, fun eager a b r h => ?_, fun k i h => ?_, fun k i h => ?_,
    fun c j ls i h => ?_, fun u v h => ?_, fun u b h => ?_, fun u v b h => ?_, fun k vs d r h => ?_⟩
  · cases eager <;> cases sl <;>
      simp only [RState.getU, RState.flushT, Std.HashMap.getElem?_empty, Option.bind_none,
        reduceCtorEq] at h ⊢
    · obtain ⟨h0, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h0, hp⟩
    · obtain ⟨h0, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h0, hp⟩
  · have hz : ∀ t : RState, t.pair = {} → t.getB eager (a, b) = none := by
      intro t ht
      simp only [RState.getB, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT K st') rfl] at h
    cases h
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.constTy) h
    simp only [Bool.and_eq_true] at hp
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
    (hv : EnvOKV st' fe' env) (hres : st'.ResOK P) : KOK P env fe' (s.flushT K st') :=
  KOK.sub h hk (SubT.flushT K st' s) hwf hb hv hres

/-- The same with the R bits read off the kept store (`ResOK.of_kept`). -/
theorem KOK.flushT_bits {P env : Env} {fe fe' : EnvV} {s : RState} {K : Handle → Bool} {st' : Store}
    (h : KOK P env fe s) (hk : DecKept s.store st' K) (hwf : st'.WF) (hb : EnvOK st' fe'.base P)
    (hv : EnvOKV st' fe' env)
    (hbits : ∀ g, st'.resBit g = true → s.store.resBit g = true ∧ K g = true) :
    KOK P env fe' (s.flushT K st') :=
  KOK.flushT h hk hwf hb hv (ResOK.of_kept h.res hk hbits)

end ConLecheX86.Link.Kept
