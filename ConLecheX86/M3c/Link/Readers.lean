-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3c.Link.Base
public import ConLecheX86.M3k.Caches
public import ConLecheX86.M3k.Grow
public import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {s₀ : RState}

/-- Reading a node whose view is known. -/
theorem rd_bind_view {β : Type} {e : H} {X : NodeE} {f : NodeE → RM β} {Q : Store → β → Prop}
    (hX : s₀.store.viewE? e = some X) (h : Runs P env fe s₀ (f X) Q) :
    Runs P env fe s₀ (viewE e >>= f) Q :=
  Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) fun v hv => by
    have := (viewE_ok.mp hv).1; rw [hX] at this; cases this; exact h

/-- The view of a decoding handle, by the shape of its decode. -/
macro "rd_inv" he:ident hX:ident : tactic => `(tactic| first
  | have $hX := decodeE_bvar_inv $he
  | obtain ⟨_, _, -, $hX:ident, _, _⟩ := decodeE_fvar_inv $he
  | obtain ⟨_, $hX:ident, _, _⟩ := decodeE_sort_inv $he
  | obtain ⟨_, _, $hX:ident, _, _, _, _⟩ := decodeE_const_inv $he
  | obtain ⟨_, _, $hX:ident, _, _, _, _⟩ := decodeE_app_inv $he
  | obtain ⟨_, _, $hX:ident, _, _, _, _⟩ := decodeE_lam_inv $he
  | obtain ⟨_, _, $hX:ident, _, _, _, _⟩ := decodeE_forallE_inv $he
  | obtain ⟨_, _, _, $hX:ident, _, _, _, _, _, _⟩ := decodeE_letE_inv $he
  | have $hX := decodeE_natLit_inv $he
  | obtain ⟨_, $hX:ident, _, _⟩ := decodeE_strLit_inv $he
  | obtain ⟨_, $hX:ident, _, _, _⟩ := decodeE_byteLit_inv $he
  | obtain ⟨_, _, $hX:ident, _, _, _, _⟩ := decodeE_proj_inv $he)

/-! ## Store reads in run form -/

theorem rd_readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rm_simp [hv, eq_comm]

theorem rd_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {r : α} :
    Red.runW f s = .ok (r, s') ↔ ∃ st', f s.store = some (r, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rm_simp [hf]
  | some p =>
    obtain ⟨a, st'⟩ := p; rm_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

theorem rd_levelsNilQH_ok {us : H} {s s' : RState} {b : Bool} :
    levelsNilQH us s = .ok (b, s') ↔ b = (s.store.viewLs? us == some []) ∧ s' = s := by
  unfold levelsNilQH; rm_simp [eq_comm]

theorem rd_levelsNil {st : Store} {us : H} {US : List Level} (hd : st.decodeLs us = some US) :
    (st.viewLs? us == some []) = US.isEmpty := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  have := decodeLList_length hl
  rw [hv]; cases hs <;> cases US <;> simp_all

/-- A decoding handle has a view. -/
theorem rd_view_some {st : Store} {h : H} {E : Expr} (hd : st.decodeE h = some E) :
    ∃ X, st.viewE? h = some X := by
  cases E with
  | lit l => cases l <;> (rd_inv hd hX; exact ⟨_, hX⟩)
  | _ => rd_inv hd hX; exact ⟨_, hX⟩

/-! ## The spine on handles (`Red.appFnS`, `Red.appArgsAccS`, `Red.numArgsS`) -/

theorem rd_appFnS {st : Store} {E : Expr} {h : H} (hd : st.decodeE h = some E) :
    ∃ f, Red.appFnS st h = some f ∧ st.decodeE f = some E.getAppFn := by
  induction E generalizing h with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, -⟩ := decodeE_app_inv hd
    obtain ⟨g, hg, hdg⟩ := ihF hdf
    exact ⟨g, by rw [Red.appFnS, hv]; simp [hf, hg], hdg⟩
  | lit l => cases l <;> (rd_inv hd hX; exact ⟨h, by rw [Red.appFnS, hX], hd⟩)
  | _ => rd_inv hd hX; exact ⟨h, by rw [Red.appFnS, hX], hd⟩

theorem rd_appArgsAccS {st : Store} {E : Expr} {h : H} {acc : List H} {As : List Expr}
    (hd : st.decodeE h = some E) (ha : st.decodeList acc = some As) :
    ∃ l, Red.appArgsAccS st h acc = some l ∧ st.decodeList l = some (E.getAppArgs ++ As) := by
  induction E generalizing h acc As with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, hda⟩ := decodeE_app_inv hd
    have ha' : st.decodeList (a :: acc) = some (A :: As) := by
      unfold Store.decodeList at ha ⊢; simp [List.mapM_cons, hda, ha]
    obtain ⟨l, hl, hdl⟩ := ihF hdf ha'
    refine ⟨l, by rw [Red.appArgsAccS, hv]; simp [hf, hl], ?_⟩
    rw [hdl]; simp [Expr.getAppArgs]
  | lit l => cases l <;> (rd_inv hd hX; exact ⟨acc, by rw [Red.appArgsAccS, hX], ha⟩)
  | _ => rd_inv hd hX; exact ⟨acc, by rw [Red.appArgsAccS, hX], ha⟩

theorem rd_numArgsS {st : Store} {E : Expr} {h : H} {n : Nat} (hd : st.decodeE h = some E) :
    Red.numArgsS st h n = some (E.getAppArgs.length + n) := by
  induction E generalizing h n with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, -⟩ := decodeE_app_inv hd
    rw [Red.numArgsS, hv]; simp only [hf, ↓reduceIte, ihF hdf, Expr.getAppArgs, List.length_append,
      List.length_singleton]
    congr 1; omega
  | lit l => cases l <;> (rd_inv hd hX; rw [Red.numArgsS, hX]; simp [Expr.getAppArgs])
  | _ => rd_inv hd hX; rw [Red.numArgsS, hX]; simp [Expr.getAppArgs]

theorem rd_bind_appFn {β : Type} {e : H} {E : Expr} {g : H → RM β} {Q : Store → β → Prop}
    (he : s₀.store.decodeE e = some E)
    (h : ∀ f, s₀.store.decodeE f = some E.getAppFn → Runs P env fe s₀ (g f) Q) :
    Runs P env fe s₀ (Red.appFn e >>= g) Q :=
  Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun f hf => by
    obtain ⟨f', hf', hd'⟩ := rd_appFnS he
    have := (rd_readS_ok.mp hf).1; rw [hf'] at this; cases this; exact h _ hd'

theorem rd_bind_numArgs {β : Type} {e : H} {E : Expr} {g : Nat → RM β} {Q : Store → β → Prop}
    (he : s₀.store.decodeE e = some E) (h : Runs P env fe s₀ (g E.getAppArgs.length) Q) :
    Runs P env fe s₀ (Red.numArgs e >>= g) Q :=
  Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun n hn => by
    have := (rd_readS_ok.mp hn).1; rw [rd_numArgsS he] at this; cases this; exact h

theorem rd_bind_headView {β : Type} {e : H} {E : Expr} {g : NodeE → RM β} {Q : Store → β → Prop}
    (he : s₀.store.decodeE e = some E)
    (h : ∀ f X, s₀.store.decodeE f = some E.getAppFn → s₀.store.viewE? f = some X →
      Runs P env fe s₀ (g X) Q) :
    Runs P env fe s₀ (headViewH e >>= g) Q := by
  unfold headViewH; rw [bind_assoc]
  refine rd_bind_appFn he fun f hf => ?_
  obtain ⟨X, hX⟩ := rd_view_some hf
  exact rd_bind_view hX (h f X hf hX)

/-! ## A node's decode, read off its view -/

/-- The decode of a node, read off its view (`decodeE_of_view` in the solved form). -/
theorem rd_shape {st : Store} {h : H} {X : NodeE} {E : Expr} (hX : st.viewE? h = some X)
    (hd : st.decodeE h = some E) :
    match X with
    | .bvar i => E = .bvar i
    | .fvar idx ty => ∃ T, st.decodeE ty = some T ∧ E = .fvar (Store.numIn st.ctx h idx) T
    | .sort u => ∃ U, st.decodeL u = some U ∧ E = .sort U
    | .const n us => ∃ N US, st.decodeN n = some N ∧ st.decodeLs us = some US ∧ E = .const N US
    | .app f a => ∃ F A, st.decodeE f = some F ∧ st.decodeE a = some A ∧ E = .app F A
    | .lam t b => ∃ T B, st.decodeE t = some T ∧ st.decodeE b = some B ∧ E = .lam T B
    | .forallE t b => ∃ T B, st.decodeE t = some T ∧ st.decodeE b = some B ∧ E = .forallE T B
    | .letE t v b => ∃ T V B, st.decodeE t = some T ∧ st.decodeE v = some V ∧
        st.decodeE b = some B ∧ E = .letE T V B
    | .natLit n => E = .lit (.natVal n)
    | .strLit _ => ∃ l, (∀ n, l ≠ .natVal n) ∧ E = .lit l
    | .proj sn i e => ∃ N Y, st.decodeN sn = some N ∧ st.decodeE e = some Y ∧ E = .proj N i Y := by
  cases E with
  | bvar i => have hY := decodeE_bvar_inv hd; rw [hY] at hX; cases hX; rfl
  | fvar idx T =>
    obtain ⟨_, _, rfl, hY, -, h1⟩ := decodeE_fvar_inv hd; rw [hY] at hX; cases hX; exact ⟨_, h1, rfl⟩
  | sort U =>
    obtain ⟨_, hY, -, h1⟩ := decodeE_sort_inv hd; rw [hY] at hX; cases hX; exact ⟨_, h1, rfl⟩
  | const N US =>
    obtain ⟨_, _, hY, -, -, h1, h2⟩ := decodeE_const_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, h1, h2, rfl⟩
  | app F A =>
    obtain ⟨_, _, hY, -, -, h1, h2⟩ := decodeE_app_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, h1, h2, rfl⟩
  | lam T B =>
    obtain ⟨_, _, hY, -, -, h1, h2⟩ := decodeE_lam_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, h1, h2, rfl⟩
  | forallE T B =>
    obtain ⟨_, _, hY, -, -, h1, h2⟩ := decodeE_forallE_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, h1, h2, rfl⟩
  | letE T V B =>
    obtain ⟨_, _, _, hY, -, -, -, h1, h2, h3⟩ := decodeE_letE_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, _, h1, h2, h3, rfl⟩
  | lit l =>
    cases l with
    | natVal n => have hY := decodeE_natLit_inv hd; rw [hY] at hX; cases hX; rfl
    | strVal x =>
      obtain ⟨_, hY, -, -⟩ := decodeE_strLit_inv hd; rw [hY] at hX; cases hX; exact ⟨_, (fun _ h => by cases h), rfl⟩
    | byteArrayVal x =>
      obtain ⟨_, hY, -⟩ := decodeE_byteLit_inv hd; rw [hY] at hX; cases hX; exact ⟨_, (fun _ h => by cases h), rfl⟩
  | proj N i Y =>
    obtain ⟨_, _, hY, -, -, h1, h2⟩ := decodeE_proj_inv hd; rw [hY] at hX; cases hX
    exact ⟨_, _, h1, h2, rfl⟩

/-! ## The environment view against `env.find?` -/

/-- The view's lookup at a decoding name handle. -/
theorem rd_findV {st : Store} {V : EnvV} {n : H} {N : Name} (hV : EnvOKV st V env)
    (hN : st.decodeN n = some N) :
    match V.findV st n with
    | none => env.find? N = none
    | some c => ∃ ci, st.decCI c = some ci ∧ env.find? N = some ci := by
  have h := hV.find n N hN
  cases hf : V.findV st n with
  | none => rw [hf] at h; exact h.symm
  | some c =>
    rw [hf] at h
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV hf)
    exact ⟨ci, hci, by rw [← h]; simp [hci]⟩

theorem rd_decCV {st : Store} {v : CValH} {cv : ConstantVal} (h : st.decCV v = some cv) :
    st.decodeN v.name = some cv.name ∧ st.decNs v.lps = some cv.levelParams ∧
      st.decodeE v.type = some cv.type := by
  simp only [Store.decCV, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, h1, b, h2, c, h3, rfl⟩ := h
  exact ⟨h1, h2, h3⟩

/-- The decode of a constant record, by its kind. -/
theorem rd_decCI {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    match c with
    | .axiomInfo v => ∃ cv, st.decCV v = some cv ∧ ci = .axiomInfo cv
    | .defnInfo v x hint => ∃ cv val, st.decCV v = some cv ∧ st.decodeE x = some val ∧
        ci = .defnInfo cv val hint
    | .thmInfo v => ∃ cv, st.decCV v = some cv ∧ ci = .thmInfo cv
    | .indInfo v caps => ∃ cv cs, st.decCV v = some cv ∧ st.decCaps caps = some cs ∧ ci = .indInfo cv cs
    | .ctorInfo v nP nF T => ∃ cv TN, st.decCV v = some cv ∧ st.decodeN T = some TN ∧
        ci = .ctorInfo cv nP nF TN
    | .recInfo v mI rP isK rs => ∃ cv rules, st.decCV v = some cv ∧ rs.mapM st.decRule = some rules ∧
        ci = .recInfo cv mI rP isK rules := by
  cases c <;> simp only [Store.decCI, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢ <;>
    obtain ⟨a, h1, h⟩ := h <;>
    first
    | (subst h; exact ⟨_, h1, rfl⟩)
    | (obtain ⟨b, h2, rfl⟩ := h; exact ⟨_, _, h1, h2, rfl⟩)

theorem rd_decCaps {st : Store} {c : IndCapsH} {cs : IndCaps} (h : st.decCaps c = some cs) :
    cs.eta = c.eta ∧ cs.neverZero = c.neverZero := by
  simp only [Store.decCaps, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, -, b, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem rd_mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a <;> cases hl : l.mapM f <;> simp_all [bind, Option.bind, pure]
    subst h; simp [rd_mapM_length hl]

theorem rd_bind_findC {β : Type} {n : H} {N : Name} {g : Option CInfoH → RM β} {Q : Store → β → Prop}
    (hs : KOKL P env fe s₀) (hN : s₀.store.decodeN n = some N)
    (h : ∀ o, (match o with
      | none => env.find? N = none
      | some c => ∃ ci, s₀.store.decCI c = some ci ∧ env.find? N = some ci) →
      Runs P env fe s₀ (g o) Q) :
    Runs P env fe s₀ (findC fe n >>= g) Q :=
  Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) fun o ho => by
    obtain ⟨rfl, -⟩ := findC_ok.mp ho
    exact h _ (rd_findV hs.view hN)

/-- The destructuring of an existential/conjunction chain ending in an equation of a variable. -/
macro "rd_dest" h:ident : tactic => `(tactic| repeat (first | subst $h:ident | obtain ⟨_, $h:ident⟩ := $h:ident))

theorem rd_hasFvarH_ok {h : H} {s s' : RState} {b : Bool} :
    hasFvarH h s = .ok (b, s') ↔ b = s.store.hasFV h ∧ s' = s := by
  unfold M3c.hasFvarH; rm_simp [eq_comm]

theorem rd_lsLen_eq {us : H} {US : List Level} (hUS : s₀.store.decodeLs us = some US) {n : Nat}
    {s₁ : RState} (h : lsLen us s₀ = .ok (n, s₁)) : n = US.length ∧ s₁ = s₀ := by
  obtain ⟨h1, h2⟩ := lsLen_ok.mp h
  rw [lsLen_spec hUS] at h1; cases h1; exact ⟨rfl, h2⟩

/-! ## The projection-table view against `env.findTable?` -/

theorem rd_mapM_cons {α β : Type} {f : α → Option β} {a : α} {l : List α} {l' : List β}
    (h : (a :: l).mapM f = some l') : ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ l' = b :: bs := by
  rw [List.mapM_cons] at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b, hb, bs, hbs, rfl⟩ := h
  exact ⟨b, bs, hb, hbs, rfl⟩

theorem rd_mapM_reverse {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.reverse.mapM f = some l'.reverse
  | [], l', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | a :: l, l', h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := rd_mapM_cons h
    simp [List.mapM_append, rd_mapM_reverse hbs, hb]

theorem rd_find?_mapM {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, f x = some y → p x = q y) : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    match l.find? p with
    | none => l'.find? q = none
    | some x => ∃ y, f x = some y ∧ l'.find? q = some y
  | [], l', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | a :: l, l', h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := rd_mapM_cons h
    have ih := rd_find?_mapM hpq hbs
    have hab := hpq a b hb
    simp only [List.find?_cons, ← hab]
    cases hpa : p a with
    | false => exact ih
    | true => exact ⟨b, hb, rfl⟩

theorem rd_decPT {st : Store} {t : ProjTableH} {pt : ProjTable} (h : st.decPT t = some pt) :
    st.decodeN t.structName = some pt.structName ∧ st.decodeN t.ctor = some pt.ctor := by
  simp only [Store.decPT, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, h1, b, -, c, h3, d, -, rfl⟩ := h
  exact ⟨h1, h3⟩

/-- The view's projection table at a decoding name handle. -/
theorem rd_findTableV {st : Store} {V : EnvV} {T : H} {TN : Name} (hwf : st.WF)
    (hV : EnvOKV st V env) (hT : st.decodeN T = some TN) :
    match V.findTableV st T with
    | none => env.findTable? TN = none
    | some t => ∃ pt, st.decPT t = some pt ∧ env.findTable? TN = some pt := by
  have hd := hV.decode
  simp only [EnvV.decode, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
  obtain ⟨benv, hb, os, -, henv⟩ := hd
  simp only [EnvT.decode, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hb
  obtain ⟨cs, -, ts, hts, hbenv⟩ := hb
  have htab : env.tables = ts.reverse := by rw [← henv, ← hbenv]
  unfold EnvV.findTableV Env.findTable?
  rw [findV_isSome_iff hV hT]
  cases (env.find? TN).isSome with
  | false => rfl
  | true =>
    simp only [↓reduceIte, htab]
    have hr := rd_mapM_reverse hts
    have := rd_find?_mapM (p := (·.structName == T)) (q := (·.structName == TN))
      (fun x y hxy => (beq_decodeN hwf (rd_decPT hxy).1 hT).symm) hr
    cases hf : List.find? (fun x => x.structName == T) V.base.tables.toList.reverse <;>
      simp only [hf] at this ⊢ <;> exact this

/-- `recMajorEta` on the view. -/
theorem rd_recMajorEtaH {rules : List RecRuleH} {rs : List RecRule} (hs : KOKL P env fe s₀)
    (hr : rules.mapM s₀.store.decRule = some rs) :
    Runs P env fe s₀ (recMajorEtaH fe rules) (fun _ b => b = recMajorEta env.find? rs) := by
  match rules, hr with
  | [], hr =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hr; subst hr
    unfold recMajorEtaH; exact Runs.pure' hs rfl
  | [rl], hr =>
    obtain ⟨r, bs, hrl, hbs, rfl⟩ := rd_mapM_cons hr
    simp only [List.mapM_nil, pure, Option.some.injEq] at hbs; subst hbs
    have hc : s₀.store.decodeN rl.ctor = some r.ctor := by
      simp only [Store.decRule, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hrl
      obtain ⟨a, h1, b, -, c, -, rfl⟩ := hrl
      exact h1
    unfold recMajorEtaH recMajorEta
    refine rd_bind_findC hs hc fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases c with
      | ctorInfo v nP nF T =>
        obtain ⟨cv, TN, -, hT, rfl⟩ := hd
        simp only [hfind]
        refine rd_bind_findC hs hT fun o ho => ?_
        cases o with
        | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
        | some c' =>
          obtain ⟨cj, hcj, hfind'⟩ := ho
          have hd' := rd_decCI hcj
          cases c' with
          | indInfo v' caps =>
            obtain ⟨cv', cs, -, hcs, rfl⟩ := hd'
            exact Runs.pure' hs (by simp [hfind', (rd_decCaps hcs).1])
          | _ => simp only at hd'; rd_dest hd'; exact Runs.pure' hs (by simp [hfind'])
      | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
  | r₁ :: r₂ :: rest, hr =>
    obtain ⟨b₁, bs, -, hbs, rfl⟩ := rd_mapM_cons hr
    obtain ⟨b₂, bs', -, -, rfl⟩ := rd_mapM_cons hbs
    unfold recMajorEtaH; exact Runs.pure' hs rfl

/-! ## Interning in run form -/

theorem rd_kok_intern {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOKL P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  hs.grow (intern_spec hs.wf hk hi).1 (Kept.intern_grows hs.wf hk hi)

/-- An intern keeps `KOKL` and grows the store; `Q` from the intern's equation. -/
theorem rd_intern_runs {v : Node} {Q : Store → H → Prop} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK v) (hq : ∀ st' r, s₀.store.intern v = some (r, st') → Q st' r) :
    Runs P env fe s₀ (liftW (·.intern v)) Q := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  exact ⟨rd_kok_intern hs hk hi, (intern_spec hs.wf hk hi).2.1, hq st' r hi⟩

theorem rd_mkApp {f a : H} {F A : Expr} (hs : KOKL P env fe s₀) (hf : s₀.store.decodeE f = some F)
    (ha : s₀.store.decodeE a = some A) :
    Runs P env fe s₀ (mkAppH f a) (fun st r => st.decodeE r = some (.app F A)) :=
  rd_intern_runs (v := .e (.app f a)) hs (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self])
    fun _ _ hi => (mkApp_spec hs.wf hf ha hi).2.2

theorem rd_mkNatLit {n : Nat} (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitH n) (fun st r => st.decodeE r = some (.lit (.natVal n))) :=
  rd_intern_runs (v := .e (.natLit n)) hs trivial fun _ _ hi => (mkNatLit_spec hs.wf hi).2.2

theorem rd_mkConstWk {w : WkN} {us : H} {US : List Level} (hs : KOKL P env fe s₀)
    (hus : s₀.store.decodeLs us = some US) :
    Runs P env fe s₀ (mkConstWk fe w us) (fun st r => st.decodeE r = some (.const w.name US)) :=
  have hn := hs.view.wk w
  rd_intern_runs (v := .e (.const (fe.wk.get w) us)) hs
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self])
    fun _ _ hi => (mkConst_spec hs.wf hn hus hi).2.2

theorem rd_lsNil (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ lsNil (fun st r => st.decodeLs r = some []) :=
  rd_intern_runs (v := .ls []) hs (by simp [Store.KidsOK])
    fun _ _ hi => (internLs_spec hs.wf rfl hi).2.2

theorem rd_levelsZero1H (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ levelsZero1H (fun st r => st.decodeLs r = some [.zero]) := by
  unfold levelsZero1H levelZeroH mkL
  refine Runs.bind (rd_intern_runs (v := .l .zero) (Q := fun st r => st.decodeL r = some .zero) hs trivial
    fun _ _ hi => (mkLZero_spec hs.wf hi).2.2) fun z s₁ _ hs₁ _ hz => ?_
  have hd : s₁.store.decodeLList [z] = some [.zero] := by
    simp [Store.decodeLList, hz, opt2]
  exact rd_intern_runs (v := .ls [z]) hs₁ (by simp [Store.KidsOK, hz])
    fun _ _ hi => (internLs_spec hs₁.wf hd hi).2.2

/-! ## The definition unfolding (the const cache, the spine rebuilt) -/

theorem rd_decodeList_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List H} {es : List Expr}, st.decodeList hs = some es → st'.decodeList hs = some es
  | [], es, h => h
  | a :: hs, es, h => by
    unfold Store.decodeList at h ⊢
    obtain ⟨b, bs, hb, hbs, rfl⟩ := rd_mapM_cons h
    have := rd_decodeList_ext hx (hs := hs) (es := bs) hbs
    unfold Store.decodeList at this
    simp [List.mapM_cons, decodeE_ext hx hb, this]

theorem rd_redMkApp {f a : H} {F A : Expr} (hs : KOKL P env fe s₀) (hf : s₀.store.decodeE f = some F)
    (ha : s₀.store.decodeE a = some A) :
    Runs P env fe s₀ (Red.mkApp f a) (fun st r => st.decodeE r = some (.app F A)) := by
  intro r s' h
  unfold Red.mkApp Red.mkE at h
  obtain ⟨st', hi, rfl⟩ := rd_runW_ok.mp h
  have hk : s₀.store.KidsOK (.e (.app f a)) := by
    simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]
  exact ⟨rd_kok_intern hs hk hi, (intern_spec hs.wf hk hi).2.1, (mkApp_spec hs.wf hf ha hi).2.2⟩

theorem rd_mkAppN : ∀ (args : List H) {s₀ : RState} {f : H} {F : Expr} {As : List Expr},
    KOKL P env fe s₀ → s₀.store.decodeE f = some F → s₀.store.decodeList args = some As →
    Runs P env fe s₀ (Red.mkAppN f args) (fun st r => st.decodeE r = some (Expr.mkAppN F As))
  | [], s₀, f, F, As, hs, hf, ha => by
    simp only [Store.decodeList, List.mapM_nil, pure, Option.some.injEq] at ha; subst ha
    exact Runs.pure' hs hf
  | a :: args, s₀, f, F, As, hs, hf, ha => by
    unfold Store.decodeList at ha
    obtain ⟨A, As', hA, hAs, rfl⟩ := rd_mapM_cons ha
    unfold Red.mkAppN
    refine Runs.bind (rd_redMkApp hs hf hA) fun g s₁ _ hs₁ x₁ hg => ?_
    exact rd_mkAppN args (F := .app F A) (As := As') hs₁ hg (rd_decodeList_ext x₁ hAs)

theorem rd_constValMiss : ConstValSpec P env fe (constValMissH fe) := by
  intro s₀ k n us hs hk
  refine triple_iff_run.mpr (?_ : Runs P env fe s₀ (constValMissH fe k) (fun st r => ∃ cv val hint,
    env.find? n = some (.defnInfo cv val hint) ∧
      st.decodeE r = some (val.instantiateLevelParams cv.levelParams us)))
  unfold constValMissH
  obtain ⟨nh, ush, hX, -, -, hN, hUS⟩ := decodeE_const_inv hk
  refine rd_bind_view hX ?_
  refine rd_bind_findC hs hN fun o ho => ?_
  cases o with
  | none => exact Runs.throw'
  | some c =>
    obtain ⟨ci, hci, hfind⟩ := ho
    have hd := rd_decCI hci
    cases c with
    | defnInfo v x hint =>
      obtain ⟨cv, val, hcv, hx, rfl⟩ := hd
      exact (runs_of_step (instLevelParamsH_spec hs (rd_decCV hcv).2.1 hUS hx)).mono
        fun _ _ _ h => ⟨cv, val, hint, hfind, h⟩
    | _ => exact Runs.throw'

/-! ## The statements -/

theorem rawNatLitH?_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (rawNatLitH? fe e) (fun o _ => o = rawNatLitC? E) := by
  apply step_of_runs; unfold rawNatLitH?
  cases E with
  | lit l => cases l <;> (rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl))
  | const N US =>
    obtain ⟨n, us, hX, -, -, hN, hUS⟩ := decodeE_const_inv he
    refine rd_bind_view hX ?_
    refine Runs.bind_read (fun _ _ h => (rd_levelsNilQH_ok.mp h).2) fun b hb => ?_
    obtain ⟨rfl, -⟩ := rd_levelsNilQH_ok.mp hb
    rw [rd_levelsNil hUS]
    have hz : wkIs fe n .natZeroName = (N == natZeroName) := nameIs_iff hs.wf hs.view.wk hN _
    cases US with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, hz]
      cases hc : (N == natZeroName) with
      | false => exact Runs.pure' hs (by simp [rawNatLitC?, hc])
      | true =>
        simp only [↓reduceIte]
        exact Runs.bind (rd_mkNatLit hs) fun _ _ _ hs₁ _ _ => Runs.pure' hs₁ (by simp [rawNatLitC?, hc])
    | cons u us' => exact Runs.pure' hs rfl
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

theorem isLitH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (isLitH e) (fun o _ => o = E.isLit) := by
  apply step_of_runs; unfold isLitH
  cases E with
  | lit l => cases l <;> (rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl))
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

theorem natLitV_spec (hs : KOKL P env fe s₀) :
    Step P env fe s₀ (natLitV fe) (fun o _ => o = natLitStored env) := by
  rw [step_iff_run]; intro r s' h
  simp only [natLitV, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind] at h
  cases h; exact ⟨hs, Store.Ext.refl _, natLitH_eq hs.wf hs.view.wk hs.view⟩

theorem strLitV_spec (hs : KOKL P env fe s₀) :
    Step P env fe s₀ (strLitV fe) (fun o _ => o = strLitKept env) := by
  rw [step_iff_run]; intro r s' h
  simp only [strLitV, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind] at h
  cases h; exact ⟨hs, Store.Ext.refl _, strLitH_eq hs.wf hs.view.wk hs.view⟩

theorem unfoldDefinitionH_spec {d : Nat} {e : H} {E : Expr} (henv : EnvWF env) (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (unfoldDefinitionH fe e) (fun o st => OptSim d st o (unfoldDefinition env E)) := by
  apply step_of_runs; unfold unfoldDefinitionH
  refine rd_bind_appFn he fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  generalize hGv : E.getAppFn = G at hhd
  have sG := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none =>
      simp only at ho
      exact Runs.pure' hs (by simp only [OptSim]; unfold unfoldDefinition; rw [hGv]; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hdc := rd_decCI hci
      cases c with
      | defnInfo v x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) fun k hk => ?_
        obtain ⟨rfl, -⟩ := rd_lsLen_eq hUS hk
        have hl := rd_mapM_length (rd_decCV hcv).2.1
        by_cases hlen : US.length = v.lps.length
        · simp only [hlen, ↓reduceIte]
          unfold constValH
          have hcvr : Runs P env fe s₀ (constValAtFH fe (constValMissH fe) hd) (fun st r => ∃ cv val hint,
              env.find? N = some (.defnInfo cv val hint) ∧
                st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
            triple_iff_run.mp (constValAtFH_step rd_constValMiss s₀ hd N US hs hhd fun _ _ _ hf' => by
              rw [hfind] at hf'; cases hf'; exact hlen.trans hl.symm)
          refine Runs.bind hcvr fun w s₁ _ hs₁ x₁ hw₁ => ?_
          obtain ⟨cv', val', hint', hf', hw'⟩ := hw₁
          rw [hfind] at hf'; cases hf'
          refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun args hargs => ?_
          obtain ⟨l, hl', hdl⟩ := rd_appArgsAccS (decodeE_ext x₁ he) (acc := []) (As := []) rfl
          have := (rd_readS_ok.mp hargs).1; rw [hl'] at this; cases this
          refine Runs.bind (rd_mkAppN _ hs₁ hw' hdl) fun r s₂ _ hs₂ _ hr => ?_
          have hu' : unfoldDefinition env E = some (Expr.mkAppN (val.instantiateLevelParams
              cv.levelParams US) (E.getAppArgs ++ [])) := by
            unfold unfoldDefinition; rw [hGv]; simp [hfind, hlen, hl]
          exact Runs.pure' hs₂ ⟨_, hr, hu', unfoldDefinition_WScoped henv hu' hw⟩
        · simp only [hlen, ↓reduceIte]
          exact Runs.pure' hs (by
            simp only [OptSim]; unfold unfoldDefinition; rw [hGv]; simp [hfind, hl, hlen])
      | _ =>
        simp only at hdc; rd_dest hdc
        exact Runs.pure' hs (by simp only [OptSim]; unfold unfoldDefinition; rw [hGv]; simp [hfind])
  | _ =>
    simp only at sG; rd_dest sG
    exact Runs.pure' hs (by simp only [OptSim]; unfold unfoldDefinition; rw [hGv])

theorem headHintH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (headHintH fe e) (fun o _ => o = headHint env E) := by
  apply step_of_runs; unfold headHintH headHint
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, -, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases c <;> simp only at hd <;> rd_dest hd <;> exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

theorem unfoldableHeadH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (unfoldableHeadH fe e) (fun o _ => o = unfoldableHead env E) := by
  apply step_of_runs; unfold unfoldableHeadH unfoldableHead
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases c with
      | defnInfo v x hint =>
        obtain ⟨cv, val, hcv, -, rfl⟩ := hd
        refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) fun k hk => ?_
        obtain ⟨rfl, -⟩ := rd_lsLen_eq hUS hk
        have hl := rd_mapM_length (rd_decCV hcv).2.1
        exact Runs.pure' hs (by simp [hfind, hl])
      | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

theorem sameConstHeadsH_spec {a b : H} {A B : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B) :
    Step P env fe s₀ (sameConstHeadsH a b) (fun o _ => o = sameConstHeads A B) := by
  apply step_of_runs; unfold sameConstHeadsH
  obtain ⟨X, hX⟩ := rd_view_some ha
  refine rd_bind_view hX ?_
  obtain ⟨Y, hY⟩ := rd_view_some hb
  refine rd_bind_view hY ?_
  have sA := rd_shape hX ha
  have sB := rd_shape hY hb
  cases X with
  | app f₁ x₁ =>
    obtain ⟨F₁, A₁, hF₁, -, rfl⟩ := sA
    cases Y with
    | app f₂ x₂ =>
      obtain ⟨F₂, A₂, hF₂, -, rfl⟩ := sB
      simp only [sameConstHeads]
      refine rd_bind_headView hF₁ fun g₁ Z₁ hg₁ hZ₁ => ?_
      refine rd_bind_headView hF₂ fun g₂ Z₂ hg₂ hZ₂ => ?_
      generalize F₁.getAppFn = G₁ at hg₁ ⊢
      generalize F₂.getAppFn = G₂ at hg₂ ⊢
      have s1 := rd_shape hZ₁ hg₁
      have s2 := rd_shape hZ₂ hg₂
      cases Z₁ with
      | const n₁ u₁ =>
        obtain ⟨N₁, U₁, hN₁, -, rfl⟩ := s1
        cases Z₂ with
        | const n₂ u₂ =>
          obtain ⟨N₂, U₂, hN₂, -, rfl⟩ := s2
          exact Runs.pure' hs (beq_decodeN hs.wf hN₁ hN₂).symm
        | _ => simp only at s2; rd_dest s2; exact Runs.pure' hs rfl
      | _ =>
        simp only at s1; rd_dest s1
        cases Z₂ <;> simp only at s2 <;> rd_dest s2 <;> exact Runs.pure' hs rfl
    | _ => simp only at sB; rd_dest sB; exact Runs.pure' hs rfl
  | _ => simp only at sA; rd_dest sA; exact Runs.pure' hs rfl

theorem etaCtorShapeH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (etaCtorShapeH fe e) (fun o _ => o = etaCtorShape env E) := by
  apply step_of_runs; unfold etaCtorShapeH etaCtorShape
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases c with
      | ctorInfo v nP nF T =>
        obtain ⟨cv, TN, -, -, rfl⟩ := hd
        refine rd_bind_numArgs he ?_
        exact Runs.pure' hs (by simp [hfind])
      | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

theorem etaCtorPartialH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (etaCtorPartialH fe e) (fun o _ => o = etaCtorPartial env E) := by
  apply step_of_runs; unfold etaCtorPartialH etaCtorPartial
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const c us =>
    obtain ⟨C, US, hC, -, rfl⟩ := sG
    refine rd_bind_findC hs hC fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some ci₀ =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases ci₀ with
      | ctorInfo v nP nF T =>
        obtain ⟨cv, TN, -, hT, rfl⟩ := hd
        refine rd_bind_numArgs he ?_
        simp only [hfind]
        by_cases hlt : E.getAppArgs.length < nP + nF
        · simp only [hlt, ↓reduceIte]
          refine rd_bind_findC hs hT fun o ho => ?_
          cases o with
          | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
          | some ci₁ =>
            obtain ⟨cj, hcj, hfind'⟩ := ho
            have hd' := rd_decCI hcj
            cases ci₁ with
            | indInfo v' caps =>
              obtain ⟨cv', cs, -, hcs, rfl⟩ := hd'
              simp only [hfind']
              refine Runs.bind_read (fun _ _ h => (findTableC_ok.mp h).2) fun ot hot => ?_
              obtain ⟨rfl, -⟩ := findTableC_ok.mp hot
              have hT' := rd_findTableV hs.wf hs.view hT
              cases ht : fe.findTableV s₀.store T with
              | none => rw [ht] at hT'; exact Runs.pure' hs (by simp [hT'])
              | some t =>
                rw [ht] at hT'
                obtain ⟨pt, hpt, hft⟩ := hT'
                simp only [hft]
                have hbq := beq_decodeN hs.wf (rd_decPT hpt).2 hC
                have hct : (t.ctor = c) ↔ (pt.ctor = C) := by
                  rw [← beq_iff_eq (a := t.ctor), ← hbq, beq_iff_eq]
                have hce : cs.eta = caps.eta := (rd_decCaps hcs).1
                by_cases hcond : caps.eta = true ∧ t.ctor = c
                · have hcond' : cs.eta = true ∧ pt.ctor = C := ⟨hce ▸ hcond.1, hct.mp hcond.2⟩
                  simp only [hcond, hcond', and_self, ↓reduceIte]
                  exact Runs.pure' hs rfl
                · have hcond' : ¬ (cs.eta = true ∧ pt.ctor = C) := fun h' =>
                    hcond ⟨hce ▸ h'.1, hct.mpr h'.2⟩
                  simp only [hcond, hcond', ↓reduceIte]
                  exact Runs.pure' hs rfl
            | _ => simp only at hd'; rd_dest hd'; exact Runs.pure' hs (by simp [hfind'])
        · simp only [hlt, ↓reduceIte]; exact Runs.pure' hs rfl
      | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

theorem recEtaPartialH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (recEtaPartialH fe e) (fun o _ => o = recEtaPartial env E) := by
  apply step_of_runs; unfold recEtaPartialH recEtaPartial
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const c us =>
    obtain ⟨C, US, hC, -, rfl⟩ := sG
    refine rd_bind_findC hs hC fun o ho => ?_
    cases o with
    | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
    | some ci₀ =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hd := rd_decCI hci
      cases ci₀ with
      | recInfo v mI rP isK rules =>
        obtain ⟨cv, rs, -, hrs, rfl⟩ := hd
        refine rd_bind_numArgs he ?_
        simp only [hfind]
        refine Runs.bind (rd_recMajorEtaH hs hrs) fun b s₁ _ hs₁ _ hb => ?_
        subst hb
        split <;> exact Runs.pure' hs₁ (by simp_all)
      | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

theorem ioNeutralH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (ioNeutralH e) (fun o _ => o = E.ioNeutral) := by
  apply step_of_runs; unfold ioNeutralH Expr.ioNeutral
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  cases G with
  | lit l => cases l <;> (rd_inv hf hY; rw [hY] at hX; cases hX; exact Runs.pure' hs rfl)
  | _ => rd_inv hf hY; rw [hY] at hX; cases hX; exact Runs.pure' hs rfl

theorem isForallEH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (isForallEH e) (fun o _ => o = E.isForallE) := by
  apply step_of_runs; unfold isForallEH
  cases E with
  | lit l => cases l <;> (rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl))
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

theorem isNatZeroH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (isNatZeroH fe e) (fun o _ => o = E.isNatZero) := by
  apply step_of_runs; unfold isNatZeroH
  cases E with
  | lit l => cases l with
    | natVal n => rd_inv he hX; refine rd_bind_view hX ?_; cases n <;> exact Runs.pure' hs rfl
    | strVal _ | byteArrayVal _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)
  | const N US =>
    obtain ⟨n, us, hX, -, -, hN, hUS⟩ := decodeE_const_inv he
    refine rd_bind_view hX ?_
    refine Runs.bind_read (fun _ _ h => (rd_levelsNilQH_ok.mp h).2) fun b hb => ?_
    obtain ⟨rfl, -⟩ := rd_levelsNilQH_ok.mp hb
    rw [rd_levelsNil hUS]
    have hz : wkIs fe n .natZeroName = (N == natZeroName) := nameIs_iff hs.wf hs.view.wk hN _
    cases US with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte, hz]; exact Runs.pure' hs rfl
    | cons u us' => exact Runs.pure' hs rfl
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

theorem natPredH?_spec {d : Nat} {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (natPredH? fe e) (fun o st => OptSim d st o E.natPred?) := by
  apply step_of_runs; unfold natPredH?
  cases E with
  | lit l =>
    cases l with
    | natVal n =>
      rd_inv he hX
      refine rd_bind_view hX ?_
      cases n with
      | zero => exact Runs.pure' hs rfl
      | succ m =>
        refine Runs.bind (rd_mkNatLit hs) fun r s₁ _ hs₁ _ hr => ?_
        exact Runs.pure' hs₁ ⟨_, hr, rfl, by simp [Expr.WScoped]⟩
    | strVal _ | byteArrayVal _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)
  | app F A =>
    obtain ⟨f, x, hX, -, -, hF, hA⟩ := decodeE_app_inv he
    refine rd_bind_view hX ?_
    obtain ⟨Y, hY⟩ := rd_view_some hF
    refine rd_bind_view hY ?_
    have sF := rd_shape hY hF
    cases Y with
    | const c us =>
      obtain ⟨N, US, hN, hUS, rfl⟩ := sF
      refine Runs.bind_read (fun _ _ h => (rd_levelsNilQH_ok.mp h).2) fun b hb => ?_
      obtain ⟨rfl, -⟩ := rd_levelsNilQH_ok.mp hb
      rw [rd_levelsNil hUS]
      have hz : wkIs fe c .natSuccName = (N == natSuccName) := nameIs_iff hs.wf hs.view.wk hN _
      cases US with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, hz]
        cases hc : (N == natSuccName) with
        | true =>
          have hNe : N = natSuccName := beq_iff_eq.mp hc
          simp only [↓reduceIte]
          have hwA : Expr.WScoped d A := by simp only [Expr.WScoped] at hw; exact hw.2
          exact Runs.pure' hs ⟨A, hA, by simp [Expr.natPred?, hNe], hwA⟩
        | false =>
          have hNe : N ≠ natSuccName := fun h' => by simp [h'] at hc
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Runs.pure' hs (by simp [OptSim, Expr.natPred?, hNe])
      | cons u us' => exact Runs.pure' hs rfl
    | _ => simp only at sF; rd_dest sF; exact Runs.pure' hs rfl
  | _ => rd_inv he hX; exact rd_bind_view hX (Runs.pure' hs rfl)

theorem headIsProjH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (headIsProjH e) (fun o _ => o = E.headIsProj) := by
  apply step_of_runs; unfold headIsProjH Expr.headIsProj
  refine rd_bind_headView he fun f X hf hX => ?_
  generalize E.getAppFn = G at hf ⊢
  cases G with
  | lit l => cases l <;> (rd_inv hf hY; rw [hY] at hX; cases hX; exact Runs.pure' hs rfl)
  | _ => rd_inv hf hY; rw [hY] at hX; cases hX; exact Runs.pure' hs rfl

theorem binderPairH?_spec {lam : Bool} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B) :
    Step P env fe s₀ (binderPairH? lam a b) (fun o st =>
      match o, Expr.binderPair? lam A B with
      | none, none => True
      | some (t₁, b₁, t₂, b₂), some (T₁, B₁, T₂, B₂) =>
        st.decodeE t₁ = some T₁ ∧ st.decodeE b₁ = some B₁ ∧ st.decodeE t₂ = some T₂ ∧
          st.decodeE b₂ = some B₂
      | _, _ => False) := by
  apply step_of_runs; unfold binderPairH?
  obtain ⟨X, hX⟩ := rd_view_some ha
  refine rd_bind_view hX ?_
  obtain ⟨Y, hY⟩ := rd_view_some hb
  refine rd_bind_view hY ?_
  have sA := rd_shape hX ha
  have sB := rd_shape hY hb
  cases lam <;> cases X <;> cases Y <;> simp only at sA sB <;>
    repeat (first | subst sA | obtain ⟨_, sA⟩ := sA | subst sB | obtain ⟨_, sB⟩ := sB)
  all_goals exact Runs.pure' hs (by simp_all [Expr.binderPair?])

theorem ctorTargetH_spec {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (ctorTargetH fe e) (fun o st => o.bind st.decodeN = ctorTarget env E ∧
      (o.isSome = (ctorTarget env E).isSome)) := by
  apply step_of_runs; unfold ctorTargetH ctorTarget
  refine Runs.bind_read (fun _ _ h => (rd_hasFvarH_ok.mp h).2) fun b hb => ?_
  obtain ⟨rfl, -⟩ := rd_hasFvarH_ok.mp hb
  rw [hasFV_spec hs.wf he]
  cases hfv : E.hasFvar with
  | true => exact Runs.pure' hs ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine rd_bind_headView he fun f X hf hX => ?_
    generalize E.getAppFn = G at hf ⊢
    have sG := rd_shape hX hf
    cases X with
    | const c us =>
      obtain ⟨C, US, hC, -, rfl⟩ := sG
      refine rd_bind_findC hs hC fun o ho => ?_
      cases o with
      | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
      | some ci₀ =>
        obtain ⟨ci, hci, hfind⟩ := ho
        have hd := rd_decCI hci
        cases ci₀ with
        | ctorInfo v nP nF T =>
          obtain ⟨cv, TN, -, hT, rfl⟩ := hd
          refine rd_bind_numArgs he ?_
          have hnat : wkIs fe T .natName = (TN == natName) := nameIs_iff hs.wf hs.view.wk hT _
          simp only [hfind, hnat]
          cases hcond : (!(TN == natName) && E.getAppArgs.length == nP + nF) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Runs.pure' hs (by simp [bne, hcond])
          | true =>
            simp only [↓reduceIte]
            have hcond' : (TN != natName && E.getAppArgs.length == nP + nF) = true := hcond
            simp only [hcond', ↓reduceIte]
            refine rd_bind_findC hs hT fun o ho => ?_
            cases o with
            | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
            | some ci₁ =>
              obtain ⟨cj, hcj, hfind'⟩ := ho
              have hd' := rd_decCI hcj
              cases ci₁ with
              | indInfo v' caps =>
                obtain ⟨cv', cs, -, hcs, rfl⟩ := hd'
                obtain ⟨he1, he2⟩ := rd_decCaps hcs
                simp only [hfind', he1, he2]
                cases (caps.neverZero && !caps.eta) with
                | true => exact Runs.pure' hs (by simp [hC])
                | false => exact Runs.pure' hs (by simp)
              | _ => simp only at hd'; rd_dest hd'; exact Runs.pure' hs (by simp [hfind'])
        | _ => simp only at hd; rd_dest hd; exact Runs.pure' hs (by simp [hfind])
    | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs ⟨rfl, rfl⟩

theorem ctorTargetForH_spec {eager : Bool} {o e : H} {O E : Expr} (hs : KOKL P env fe s₀)
    (ho : s₀.store.decodeE o = some O) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (ctorTargetForH fe eager o e) (fun r st => r.bind st.decodeN =
      ctorTargetFor env eager O E ∧ (r.isSome = (ctorTargetFor env eager O E).isSome)) := by
  apply step_of_runs; unfold ctorTargetForH ctorTargetFor
  refine Runs.bind_read (fun _ _ h => (rd_hasFvarH_ok.mp h).2) fun b hb => ?_
  obtain ⟨rfl, -⟩ := rd_hasFvarH_ok.mp hb
  rw [hasFV_spec hs.wf ho]
  cases hc : (eager || !O.hasFvar) with
  | true => simp only [↓reduceIte]; exact runs_of_step (ctorTargetH_spec hs he)
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Runs.pure' hs ⟨rfl, rfl⟩

theorem ctorHeadAgainstH_spec {c w : H} {C : Name} {W : Expr} (hs : KOKL P env fe s₀)
    (hc : s₀.store.decodeN c = some C) (hw : s₀.store.decodeE w = some W) :
    Step P env fe s₀ (ctorHeadAgainstH fe c w) (fun o _ => o = ctorHeadAgainst env C W) := by
  apply step_of_runs; unfold ctorHeadAgainstH ctorHeadAgainst
  refine rd_bind_headView hw fun f X hf hX => ?_
  generalize W.getAppFn = G at hf ⊢
  have sG := rd_shape hX hf
  cases X with
  | const d us =>
    obtain ⟨D, US, hD, -, rfl⟩ := sG
    have hb : (D == C) = (d == c) := beq_decodeN hs.wf hD hc
    simp only [← hb]
    cases hdc : (D == C) with
    | true => exact Runs.pure' hs rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine rd_bind_findC hs hD fun o ho => ?_
      cases o with
      | none => exact Runs.pure' hs (by simp only at ho; simp [ho])
      | some c =>
        obtain ⟨ci, hci, hfind⟩ := ho
        have hd := rd_decCI hci
        cases c <;> simp only at hd <;> rd_dest hd <;> exact Runs.pure' hs (by simp [hfind])
  | _ => simp only at sG; rd_dest sG; exact Runs.pure' hs rfl

end ConLecheX86.Link.M3c
