module

public import ConLecheX86.M3k.Iface
public import ConLecheX86.M1.Link
public import ConLecheX86.M2.Ext

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- A nonzero name word denotes a stored constant (the `const` clause of the R bit). -/
def DeclRes (st : Store) (env : Env) : Prop :=
  ∀ n, st.declOf n ≠ 0 → ∃ N, st.decodeN n = some N ∧ (env.find? N).isSome = true

/-- The store's literal bits are con-leche's literal flags (the literal clauses of the R bit). -/
structure LitRes (st : Store) (env : Env) : Prop where
  nat : st.natRes = true → natLitStored env = true
  str : (st.strRes.1 = true → strLitKept env = true) ∧ (st.strRes.2 = true → byteLitStored env = true)

theorem EnvOK.declRes {st : Store} {E : EnvT} {env : Env} (h : EnvOK st E env) : DeclRes st env := by
  intro n hn
  obtain ⟨N, c, hN, hc, hci⟩ := h.word n hn
  have hf := h.find n N hN
  rw [hc] at hf
  obtain ⟨ci, hci'⟩ := Option.isSome_iff_exists.mp hci
  simp only [Option.bind_some, hci'] at hf
  exact ⟨N, hN, by rw [← hf]; rfl⟩

theorem EnvOK.litRes {st : Store} {E : EnvT} {env : Env} (h : EnvOK st E env) : LitRes st env :=
  ⟨h.natRes, h.strRes⟩

/-- Resolution only grows along kept lookups. -/
theorem res_of_find {env env' : Env} (hf : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    {e : Expr} (he : ResT env e) : ResT env' e :=
  resolves_mono (fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hf n ci hci]; rfl) he

/-! ## The bit of a new node -/

/-- **The bit `intern` gives a new node is sound**: if `resOf` says 1, the node decodes (in the store
after the intern) to a term whose constants resolve. -/
theorem resOf_sound {st st' : Store} {env : Env} {v : Node} {h : Handle} (hwf' : st'.WF)
    (hx : Ext st st') (hR : ResOK env st) (hD : DeclRes st env) (hL : LitRes st env)
    (hk : st.KidsOK v) (hv : st'.node? h = some v) (hb : st.resOf v = true) :
    ∃ e, st'.decodeE h = some e ∧ ResT env e := by
  cases v with
  | e x =>
    have hview : st'.viewE? h = some x := by simp [Store.viewE?, hv]
    rw [decodeE_of_view hwf' hview]
    cases x with
    | bvar i => exact ⟨_, rfl, by simp [ResT, resolves]⟩
    | fvar idx ty =>
      simp only [Store.resOf] at hb
      obtain ⟨ety, hety, hres⟩ := hR ty hb
      refine ⟨.fvar (Store.numIn st'.ctx h idx) ety, ?_, by simpa [ResT, resolves] using hres⟩
      simp [decodeE_ext hx hety]
    | sort u =>
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (show (st.decodeL u).isSome = true from hk)
      exact ⟨.sort U, by simp [decodeL_ext hx hU], by simp [ResT, resolves]⟩
    | const n us =>
      simp only [Store.resOf, bne_iff_ne, ne_eq] at hb
      obtain ⟨N, hN, hfind⟩ := hD n hb
      obtain ⟨Ls, hLs⟩ := Option.isSome_iff_exists.mp
        (show (st.decodeLs us).isSome = true from hk.2)
      refine ⟨.const N Ls, ?_, by simpa [ResT, resolves] using hfind⟩
      simp [decodeN_ext hx hN, decodeLs_ext hx hLs, opt2]
    | app f a =>
      simp only [Store.resOf, Bool.and_eq_true] at hb
      obtain ⟨ef, hef, hrf⟩ := hR f hb.1
      obtain ⟨ea, hea, hra⟩ := hR a hb.2
      refine ⟨.app ef ea, ?_, ?_⟩
      · simp [decodeE_ext hx hef, decodeE_ext hx hea, opt2]
      · simp only [ResT, resolves, Bool.and_eq_true] at hrf hra ⊢; exact ⟨hrf, hra⟩
    | lam ty b =>
      simp only [Store.resOf, Bool.and_eq_true] at hb
      obtain ⟨et, het, hrt⟩ := hR ty hb.1
      obtain ⟨eb, heb, hrb⟩ := hR b hb.2
      refine ⟨.lam et eb, ?_, ?_⟩
      · simp [decodeE_ext hx het, decodeE_ext hx heb, opt2]
      · simp only [ResT, resolves, Bool.and_eq_true] at hrt hrb ⊢; exact ⟨hrt, hrb⟩
    | forallE ty b =>
      simp only [Store.resOf, Bool.and_eq_true] at hb
      obtain ⟨et, het, hrt⟩ := hR ty hb.1
      obtain ⟨eb, heb, hrb⟩ := hR b hb.2
      refine ⟨.forallE et eb, ?_, ?_⟩
      · simp [decodeE_ext hx het, decodeE_ext hx heb, opt2]
      · simp only [ResT, resolves, Bool.and_eq_true] at hrt hrb ⊢; exact ⟨hrt, hrb⟩
    | letE ty w b =>
      simp only [Store.resOf, Bool.and_eq_true] at hb
      obtain ⟨et, het, hrt⟩ := hR ty hb.1.1
      obtain ⟨ew, hew, hrw⟩ := hR w hb.1.2
      obtain ⟨eb, heb, hrb⟩ := hR b hb.2
      refine ⟨.letE et ew eb, ?_, ?_⟩
      · simp [decodeE_ext hx het, decodeE_ext hx hew, decodeE_ext hx heb, opt3]
      · simp only [ResT, resolves, Bool.and_eq_true] at hrt hrw hrb ⊢
        exact ⟨⟨hrt, hrw⟩, hrb⟩
    | natLit k =>
      simp only [Store.resOf] at hb
      have := hL.nat hb
      refine ⟨_, rfl, ?_⟩
      simpa [ResT, resolves, natLitStored] using this
    | strLit s =>
      simp only [KidsOK] at hk
      by_cases hm : s < byteMark
      · simp only [Store.resOf, hm, ite_true] at hb hk
        obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hk
        exact ⟨.lit (.strVal S), by simp [hm, decodeS_ext hx hS], hL.str.1 hb⟩
      · simp only [Store.resOf, hm, ite_false] at hb hk
        obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hk
        exact ⟨.lit (.byteArrayVal S), by simp [hm, decodeB_ext hx hS], hL.str.2 hb⟩
    | proj sn i y =>
      simp only [Store.resOf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
      obtain ⟨N, hN, hfind⟩ := hD sn hb.1
      obtain ⟨ey, hey, hry⟩ := hR y hb.2
      refine ⟨.proj N i ey, ?_, ?_⟩
      · simp [decodeN_ext hx hN, decodeE_ext hx hey, opt2]
      · simp only [ResT, resolves, Bool.and_eq_true] at hry ⊢; exact ⟨hfind, hry⟩
  | l _ => simp [Store.resOf] at hb
  | ls _ => simp [Store.resOf] at hb
  | n _ => simp [Store.resOf] at hb
  | s _ => simp [Store.resOf] at hb
  | bs _ => simp [Store.resOf] at hb

/-! ## The writers -/

/-- **`intern` keeps the invariant**, given the environment's two facts at the prefix. -/
theorem ResOK.intern {st st' : Store} {env : Env} {v : Node} {h : Handle} (hwf : st.WF)
    (hR : ResOK env st) (hD : DeclRes st env) (hL : LitRes st env) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : ResOK env st' := by
  obtain ⟨hwf', hx, hv, -⟩ := intern_spec hwf hk hi
  rcases intern_res hwf hi with rfl | ⟨rfl, hbits⟩
  · exact hR
  · intro g hg
    rw [hbits g] at hg
    by_cases hgt : g = st.top
    · subst hgt
      simp only [↓reduceIte] at hg
      exact resOf_sound hwf' hx hR hD hL hk hv hg
    · simp only [hgt, ↓reduceIte] at hg
      obtain ⟨e, hd, hr⟩ := hR g hg
      exact ⟨e, decodeE_ext hx hd, hr⟩

/-- A writer that changes no decode and sets no new bit keeps the invariant (`setDecl`, `setLitRes`). -/
theorem ResOK.of_bits {st st' : Store} {env : Env} (hR : ResOK env st) (hx : Ext st st')
    (hbits : ∀ g, st'.resBit g = true → st.resBit g = true) : ResOK env st' := by
  intro g hg
  obtain ⟨e, hd, hr⟩ := hR g (hbits g hg)
  exact ⟨e, decodeE_ext hx hd, hr⟩

theorem ResOK.setDecl {st : Store} {env : Env} (hR : ResOK env st) (n : Handle) (d : Nat) :
    ResOK env (st.setDecl n d) :=
  ResOK.of_bits hR ⟨fun _ _ hh => hh, Nat.le_refl _, rfl, rfl⟩ (fun _ hg => hg)

theorem ResOK.setLitRes {st : Store} {env : Env} (hR : ResOK env st) (nat : Bool)
    (str : Bool × Bool) : ResOK env (st.setLitRes nat str) :=
  ResOK.of_bits hR ⟨fun _ _ hh => hh, Nat.le_refl _, rfl, rfl⟩ (fun _ hg => hg)

/-- **The front door's writer**: setting the bit of a node whose decode resolves keeps the invariant. -/
theorem ResOK.setRes {st : Store} {env : Env} {h : Handle} (hR : ResOK env st)
    (he : ∃ e, st.decodeE h = some e ∧ ResT env e) : ResOK env (st.setRes h) := by
  have hx : Ext st (st.setRes h) := ⟨fun _ _ hh => hh, Nat.le_refl _, rfl, rfl⟩
  intro g hg
  simp only [Store.resBit, Store.setRes, Std.HashSet.contains_insert, Bool.or_eq_true,
    beq_iff_eq] at hg
  rcases hg with rfl | hold
  · obtain ⟨e, hd, hr⟩ := he
    exact ⟨e, decodeE_ext hx hd, hr⟩
  · obtain ⟨e, hd, hr⟩ := hR g hold
    exact ⟨e, decodeE_ext hx hd, hr⟩

/-! ## The environment grows -/

theorem ResOK.mono {st : Store} {env env' : Env} (hR : ResOK env st)
    (hf : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) : ResOK env' st := by
  intro g hg
  obtain ⟨e, hd, hr⟩ := hR g hg
  exact ⟨e, hd, res_of_find hf hr⟩

/-- **Along any extension** (a boundary step of the fold: `envExt_of_run`; a block phase:
`envExt_pushDelta`). -/
theorem ResOK.ext {st : Store} {env env' : Env} (hR : ResOK env st) (hx : EnvExtT env env') :
    ResOK env' st :=
  ResOK.mono hR hx.find

/-- **Along an accepted segment of the pure fold.** -/
theorem ResOK.run {pins : List NatOpPinSet} {ds : List Declaration} {st : Store} {env env' : Env}
    (hR : ResOK env st) (h : PureRun pins ds env env') : ResOK env' st :=
  ResOK.mono hR (pureRun_find h)

/-- The empty store has no bit set. -/
theorem ResOK.empty (env : Env) (cap : Nat) : ResOK env (Store.empty cap) := by
  intro g hg
  simp [Store.resBit, Store.empty] at hg

/-! ## The store grows: one relation for intern and every walk -/

theorem DeclRes.ext {st st' : Store} {env : Env} (hD : DeclRes st env) (hx : Ext st st')
    (hdecl : st'.decl = st.decl) : DeclRes st' env := by
  intro n hn
  have hn' : st.declOf n ≠ 0 := by simpa [Store.declOf, hdecl] using hn
  obtain ⟨N, hN, hf⟩ := hD n hn'
  exact ⟨N, decodeN_ext hx hN, hf⟩

theorem LitRes.ext {st st' : Store} {env : Env} (hL : LitRes st env) (hn : st'.natRes = st.natRes)
    (hs : st'.strRes = st.strRes) : LitRes st' env :=
  ⟨fun h => hL.nat (hn ▸ h), hs ▸ hL.str⟩

/-- **The store grows**: the node map grows (`Ext`), the name words and the literal bits are unchanged,
and every new R bit is sound wherever the old ones were (at any environment the name words and the
literal bits speak of). -/
structure Grows (st st' : Store) : Prop where
  ext : Ext st st'
  decl : st'.decl = st.decl
  natRes : st'.natRes = st.natRes
  strRes : st'.strRes = st.strRes
  res : ∀ env, ResOK env st → DeclRes st env → LitRes st env → ResOK env st'

theorem Grows.refl (st : Store) : Grows st st :=
  ⟨Store.Ext.refl st, rfl, rfl, rfl, fun _ hR _ _ => hR⟩

theorem Grows.trans {a b c : Store} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  ⟨h₁.ext.trans h₂.ext, h₂.decl.trans h₁.decl, h₂.natRes.trans h₁.natRes,
    h₂.strRes.trans h₁.strRes, fun env hR hD hL =>
      h₂.res env (h₁.res env hR hD hL) (hD.ext h₁.ext h₁.decl) (hL.ext h₁.natRes h₁.strRes)⟩

/-- `intern` touches neither the name words nor the literal bits. -/
theorem intern_fields {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  unfold Store.intern at hi
  split at hi
  · cases hi; exact ⟨rfl, rfl, rfl⟩
  · split at hi
    · cases hi; exact ⟨rfl, rfl, rfl⟩
    · exact nomatch hi

/-- **`intern` grows the store.** -/
theorem intern_grows {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : Grows st st' :=
  have hf := intern_fields hi
  ⟨(intern_spec hwf hk hi).2.1, hf.1, hf.2.1, hf.2.2,
    fun _ hR hD hL => ResOK.intern hwf hR hD hL hk hi⟩

/-- **The front door's bit grows the store**, when the node's decode resolves at every environment the
name words speak of (e.g. a parsed term checked to resolve at the prefix: give `he` for that prefix
through `Grows.res`'s hypotheses). -/
theorem setRes_grows {st : Store} {h : Handle}
    (he : ∀ env, DeclRes st env → LitRes st env → ∃ e, st.decodeE h = some e ∧ ResT env e) :
    Grows st (st.setRes h) :=
  ⟨⟨fun _ _ hh => hh, Nat.le_refl _, rfl, rfl⟩, rfl, rfl, rfl,
    fun env hR hD hL => ResOK.setRes hR (he env hD hL)⟩

end ConLecheX86.Link.Kept
