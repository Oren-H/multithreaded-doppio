-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M3k.EnvGrow
public import ConLecheX86.M4a.NamesLink

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## Store-only facts: lists, finds and decodes -/

/-- A `find?` on a decoded list is the `find?` on the raw list, when the two predicates agree on every
element and its decode. -/
theorem EnvAux.find?_mapM {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      (∀ a b, a ∈ l → f a = some b → p a = q b) →
      (l'.find? q = none ∧ l.find? p = none) ∨
        ∃ a b, l.find? p = some a ∧ f a = some b ∧ l'.find? q = some b := by
  intro l
  induction l with
  | nil =>
    intro l' hm _
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    exact Or.inl ⟨rfl, rfl⟩
  | cons a l ih =>
    intro l' hm hpq
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨b, hb, bs, hbs, rfl⟩ := hm
    have hab := hpq a b (List.mem_cons_self ..) hb
    cases hp : p a with
    | true =>
      have hq : q b = true := by rw [← hab]; exact hp
      exact Or.inr ⟨a, b, by simp [hp], hb, by simp [hq]⟩
    | false =>
      have hq : q b = false := by rw [← hab]; exact hp
      rcases ih hbs (fun a' b' ha' hb' => hpq a' b' (List.mem_cons_of_mem _ ha') hb') with
        ⟨h1, h2⟩ | ⟨a', b', h1, h2, h3⟩
      · exact Or.inl ⟨by simp [hq, h1], by simp [hp, h2]⟩
      · exact Or.inr ⟨a', b', by simp [hp, h1], h2, by simp [hq, h3]⟩

/-- `mapM` in `Option` commutes with `reverse`. -/
theorem EnvAux.mapM_reverse {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.reverse.mapM f = some r.reverse := by
  intro l
  induction l with
  | nil => intro r h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons a l ih =>
    intro r h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [List.mapM_append, ih hbs, hb]

/-- `mapM` in `Option` keeps the length. -/
theorem EnvAux.mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length := by
  intro l
  induction l with
  | nil => intro r h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons a l ih =>
    intro r h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [ih hbs]

/-- The overlay part of a view's decode and the table part. -/
theorem EnvAux.decode_parts {st : Store} {V : EnvV} {env : Env} (h : V.decode st = some env) :
    ∃ os envb, V.ovl.mapM st.decCI = some os ∧ V.base.decode st = some envb ∧
      env = ⟨os ++ envb.consts, envb.tables⟩ := by
  simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨envb, henvb, os, hos, rfl⟩ := h
  exact ⟨os, envb, hos, henvb, rfl⟩

/-- The table part of a table's decode. -/
theorem EnvAux.tdecode_parts {st : Store} {E : EnvT} {env : Env} (h : E.decode st = some env) :
    ∃ ts, E.tables.toList.mapM st.decPT = some ts ∧ env.tables = ts.reverse := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨cs, hcs, ts, hts, rfl⟩ := h
  exact ⟨ts, hts, rfl⟩

/-- A projection table's decode, inverted (the parts the table lookups read). -/
theorem EnvAux.decPT_inv {st : Store} {t : ProjTableH} {pt : ProjTable} (h : st.decPT t = some pt) :
    st.decodeN t.structName = some pt.structName ∧ pt.numFields = t.numFields ∧
      pt.bodies.size = t.bodies.size := by
  simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  refine ⟨ha, rfl, ?_⟩
  simp only [List.size_toArray]
  rw [EnvAux.mapM_length hd, Array.length_toList]

/-- con-ron `denoteNL`: a list of name handles denotes a list of names, pointwise. -/
def denoteNL (st : Store) : List Handle → List Name → Prop
  | [], [] => True
  | h :: hs, x :: xs => st.decodeN h = some x ∧ denoteNL st hs xs
  | _, _ => False

/-- con-ron `denoteCV_inv`: a constant header's decode, inverted. -/
theorem denoteCV_inv {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) :
    st.decodeN cv.name = some c.name ∧
      st.decNs cv.levelParams = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := h
  exact ⟨ha, hb, hd⟩

/-- con-ron `denoteCV_type`. -/
theorem denoteCV_type {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) : st.decodeE cv.type = some c.type :=
  (denoteCV_inv h).2.2

/-- con-ron `denoteCV_lps`; con-ron's `Frontend.denoteNList st.ns` is M4a's
`st.decNs`. -/
theorem denoteCV_lps {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) :
    st.decNs cv.levelParams = some c.levelParams :=
  (denoteCV_inv h).2.1

/-- con-ron `denoteCV_name`. -/
theorem denoteCV_name {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) :
    st.decodeN cv.name = some c.name :=
  (denoteCV_inv h).1

/-- con-ron `denoteCI_toConstantVal`; M3k's `EnvGrow.decCI_cv`. -/
theorem denoteCI_toConstantVal {st : Store} {ci : CInfoH}
    {c : ConstantInfo} (h : st.decCI ci = some c) :
    st.decCV ci.toConstantVal = some c.toConstantVal :=
  ConLecheX86.Link.EnvGrow.decCI_cv h

theorem EnvV.find?_eq (st : Store) (fe : EnvV) (n : Handle) :
    fe.findV st n = match fe.ovl.find? (fun c => c.cv.name == n) with
      | some ci => some ci
      | none => fe.base.findH st n := by
  unfold EnvV.findV
  cases fe.ovl.find? (fun c => c.cv.name == n) <;> rfl

/-- con-ron's `fe.find? n` (monadic in the model) runs to the view's pure lookup at the state's store. -/
theorem EnvAux.find?_run {σ : Type} [IndCtx σ] (fe : EnvV) (n : Handle) (s : σ) :
    (fe.find? n : AM σ (Option CInfoH)) s = .ok (fe.findV (IndCtx.store s) n, s) := by
  rfl

/-- con-ron's `fe.findTable? n` runs to the view's pure table lookup at the state's store. -/
theorem EnvAux.findTable?_run {σ : Type} [IndCtx σ] (fe : EnvV) (n : Handle) (s : σ) :
    (fe.findTable? n : AM σ (Option ProjTableH)) s = .ok (fe.findTableV (IndCtx.store s) n, s) := by
  rfl

/-- An accepting run of `fe.find? n`, inverted. -/
theorem EnvAux.find?_ok {σ : Type} [IndCtx σ] {fe : EnvV} {n : Handle} {s s' : σ} {r : Option CInfoH}
    (h : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    r = fe.findV (IndCtx.store s) n ∧ s' = s := by
  rw [EnvAux.find?_run] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- An accepting run of `fe.findTable? n`, inverted. -/
theorem EnvAux.findTable?_ok {σ : Type} [IndCtx σ] {fe : EnvV} {n : Handle} {s s' : σ}
    {r : Option ProjTableH}
    (h : (fe.findTable? n : AM σ (Option ProjTableH)) s = .ok (r, s')) :
    r = fe.findTableV (IndCtx.store s) n ∧ s' = s := by
  rw [EnvAux.findTable?_run] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- The lookup at a view with one more overlay constant. -/
theorem EnvAux.findV_push (st : Store) (fe : EnvV) (ci : CInfoH) (n : Handle) :
    (fe.push ci).findV st n = if ci.cv.name == n then some ci else fe.findV st n := by
  simp only [EnvV.push, EnvV.pushOvl, EnvV.findV, List.find?_cons]
  cases ci.cv.name == n <;> rfl

/-- The lookup at a view whose overlay finds the handle. -/
theorem EnvAux.findV_ovl {st : Store} {V : EnvV} {n : Handle} {c : CInfoH}
    (h : V.ovl.find? (fun c => c.cv.name == n) = some c) : V.findV st n = some c := by
  unfold EnvV.findV; rw [h]

/-- The lookup at a view whose overlay misses the handle. -/
theorem EnvAux.findV_base {st : Store} {V : EnvV} {n : Handle}
    (h : V.ovl.find? (fun c => c.cv.name == n) = none) : V.findV st n = V.base.findH st n := by
  unfold EnvV.findV; rw [h]

theorem EnvAux.transport {st st' : Store} {V : EnvV} {env P : Env} (h : EnvOKV st V env)
    (hb' : EnvOK st' V.base P) (hwf' : st'.WF) (hx : Store.Ext st st') : EnvOKV st' V env where
  decode := ConLecheX86.Link.EnvV.decode_ext hx h.decode
  wk := ConLecheX86.Link.WkOK.ext hx h.wk
  find := by
    intro n N hN
    obtain ⟨os, envb, hos, henvb, henv⟩ := EnvAux.decode_parts h.decode
    have hPb : envb = P := by
      have := ConLecheX86.Link.EnvT.decode_ext hx henvb
      rw [hb'.decode] at this
      exact (Option.some.inj this).symm
    cases hov : V.ovl.find? (fun c => c.cv.name == n) with
    | some c =>
      rw [EnvAux.findV_ovl hov]
      have hmem := List.mem_of_find?_eq_some hov
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp
        (ConLecheX86.Link.EnvGrow.mapM_some_isSome hos hmem)
      have hn : c.cv.name = n := by simpa using List.find?_some hov
      have hdn := ConLecheX86.Link.EnvGrow.decCI_name hci
      rw [hn] at hdn
      have hNe : N = ci.name := by
        have := ConLecheX86.Link.decodeN_ext hx hdn
        rw [hN] at this; exact Option.some.inj this
      subst hNe
      have hf := h.find n ci.name hdn
      rw [EnvAux.findV_ovl hov] at hf
      simp only [Option.bind_some] at hf ⊢
      rw [ConLecheX86.Link.decCI_ext hx hci, ← hf, hci]
    | none =>
      rw [EnvAux.findV_base hov, hb'.find n N hN, henv, ← hPb]
      have hno : os.find? (fun c => c.name == N) = none := by
        rw [List.find?_eq_none]
        intro x hx' hxN
        obtain ⟨c, hc, hcx⟩ := ConLecheX86.Link.EnvGrow.mapM_some_mem hos hx'
        have hxN' : x.name = N := by simpa using hxN
        have hdc := ConLecheX86.Link.decodeN_ext hx (ConLecheX86.Link.EnvGrow.decCI_name hcx)
        rw [hxN'] at hdc
        have hcn : c.cv.name = n := ConLecheX86.Link.decodeN_inj hwf' hdc hN
        have := List.find?_eq_none.mp hov c hc
        simp [hcn] at this
      show envb.consts.find? (fun c => c.name == N) = (os ++ envb.consts).find? (fun c => c.name == N)
      rw [List.find?_append, hno]
      rfl

/-- **M4a's `EnvOKV` past an overlay push**: the pushed view denotes the environment with the constant in
front (hash-consing makes the overlay's handle compare exact). -/
theorem EnvAux.envOKV_push {st : Store} {fe : EnvV} {env : Env} {ci : CInfoH} {c : ConstantInfo}
    (h : EnvOKV st fe env) (hwf : st.WF) (hci : st.decCI ci = some c) :
    EnvOKV st (fe.push ci) ⟨c :: env.consts, env.tables⟩ where
  decode := by
    obtain ⟨os, envb, hos, henvb, henv⟩ := EnvAux.decode_parts h.decode
    subst henv
    simp only [EnvV.push, EnvV.pushOvl, EnvV.decode, List.mapM_cons, hci, hos, henvb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.cons_append]
  wk := h.wk
  find := by
    intro n N hN
    rw [EnvAux.findV_push]
    have hcn := ConLecheX86.Link.EnvGrow.decCI_name hci
    cases hb : ci.cv.name == n with
    | true =>
      have hn : ci.cv.name = n := by simpa using hb
      rw [hn, hN] at hcn
      obtain rfl := Option.some.inj hcn
      simp only [ite_true, Option.bind_some, hci, Env.find?, List.find?_cons, beq_self_eq_true]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : (c.name == N) = false := by
        cases hcN : c.name == N with
        | false => rfl
        | true =>
          have hcN' : c.name = N := by simpa using hcN
          rw [hcN'] at hcn
          have := ConLecheX86.Link.decodeN_inj hwf hcn hN
          rw [this] at hb; simp at hb
      rw [h.find n N hN]
      simp only [Env.find?, List.find?_cons, hne]

/-! ## The environment's own facts (con-leche side) -/

/-- con-ron `TablesStored`: every stored table belongs to a stored structure. -/
def TablesStored (env : Env) : Prop :=
  ∀ pt ∈ env.tables, (env.find? pt.structName).isSome = true

/-- con-ron `TablesStored.of_envWF`. -/
theorem TablesStored.of_envWF {env : Env} (h : EnvWF env) : TablesStored env :=
  fun pt hp => (h.tables pt hp).1

/-- con-ron `TablesStored.cons`. -/
theorem TablesStored.cons {env : Env} {c : ConstantInfo} (h : TablesStored env) :
    TablesStored ⟨c :: env.consts, env.tables⟩ := by
  intro pt hp
  show ((c :: env.consts).find? (·.name == pt.structName)).isSome = true
  rw [List.find?_cons]
  split
  · rfl
  · exact h pt hp

/-! ## The view's table-side facts -/

/-- con-ron `IProjTableOK`: a stored projection table's body column has
`numFields` entries. -/
structure IProjTableOK (t : ProjTableH) : Prop where
  bodies : t.bodies.size = t.numFields

def TblGate (_fe : EnvV) : Prop := True

/-- con-ron `TblGate.push`. -/
theorem TblGate.push {fe : EnvV} (h : TblGate fe) (ci : CInfoH) :
    TblGate (fe.push ci) := trivial

def FlagsOK (_fe : EnvV) : Prop := True

/-- con-ron `FlagsOK.of_same`: con-ron's "the same literal names" is "the same
table" here. -/
theorem FlagsOK.of_same {fe fe0 : EnvV} (h : FlagsOK fe0) (hb : fe.base = fe0.base)
    (hf : ∀ st n, fe.findV st n = fe0.findV st n) (hn : fe.natLit = fe0.natLit)
    (hs : fe.strLit = fe0.strLit) : FlagsOK fe := trivial

/-- `FlagsOK` of any view. -/
theorem EnvAux.flagsOK (fe : EnvV) : FlagsOK fe := trivial

/-! ## The view spec (con-ron `IFEnvOK`) -/

section Spec

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `IFEnvOK env fe s`: **the view `fe` denotes `env` at the state's
store** (M4a's `EnvOKV`), and the core's invariant holds at the state at a view of the SAME table (which
gives the store's `WF` and the table's `EnvOK`: what the lookups need). -/
structure IFEnvOK (env : Env) (fe : EnvV) (s : σ) : Prop where
  view : EnvOKV (IndCtx.store s) fe env
  kok : ∃ (P env₀ : Env) (fe₀ : EnvV), KOK P env₀ fe₀ s ∧ fe₀.base = fe.base

/-- The store is well formed where `IFEnvOK` holds. -/
theorem EnvAux.IFEnvOK_wf {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    (IndCtx.store s).WF := by
  obtain ⟨P, env₀, fe₀, hk, -⟩ := h.kok
  exact (hI (σ := σ)).wf hk

/-- The view's table denotes a prefix where `IFEnvOK` holds. -/
theorem EnvAux.IFEnvOK_base {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    ∃ P, EnvOK (IndCtx.store s) fe.base P := by
  obtain ⟨P, env₀, fe₀, hk, hb⟩ := h.kok
  exact ⟨P, hb ▸ (hI (σ := σ)).base hk⟩

/-- A record the view finds decodes, and so does the handle it was found by. -/
theorem EnvAux.IFEnvOK_found {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) {n : Handle}
    {ci : CInfoH} (hf : fe.findV (IndCtx.store s) n = some ci) :
    ∃ N x, (IndCtx.store s).decodeN n = some N ∧ (IndCtx.store s).decCI ci = some x := by
  cases hov : fe.ovl.find? (fun c => c.cv.name == n) with
  | some c =>
    rw [EnvAux.findV_ovl hov] at hf
    have hcc : c = ci := Option.some.inj hf
    subst hcc
    obtain ⟨os, envb, hos, -, -⟩ := EnvAux.decode_parts h.view.decode
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      (ConLecheX86.Link.EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hov))
    have hn : c.cv.name = n := by simpa using List.find?_some hov
    exact ⟨x.name, x, hn ▸ ConLecheX86.Link.EnvGrow.decCI_name hx, hx⟩
  | none =>
    rw [EnvAux.findV_base hov] at hf
    obtain ⟨P, hb⟩ := EnvAux.IFEnvOK_base h
    obtain ⟨⟨N, hN⟩, ⟨x, hx⟩⟩ := ConLecheX86.Link.EnvOK.findH_dec hb hf
    exact ⟨N, x, hN, hx⟩

/-- con-ron `IFEnvOK.hit`: a constant the view finds is named by the handle and denotes the
environment's constant of that name. -/
theorem IFEnvOK.hit {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    ∀ n ci, fe.findV (IndCtx.store s) n = some ci →
      ∃ nm c, (IndCtx.store s).decodeN n = some nm ∧
        (IndCtx.store s).decCI ci = some c ∧ env.find? nm = some c := by
  intro n ci hf
  obtain ⟨N, x, hN, hx⟩ := EnvAux.IFEnvOK_found h hf
  have hfind := h.view.find n N hN
  rw [hf, Option.bind_some, hx] at hfind
  exact ⟨N, x, hN, hx, hfind.symm⟩

/-- con-ron `IFEnvOK.flags` (a field there): `FlagsOK` is `True` in the model. -/
theorem IFEnvOK.flags {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) : FlagsOK fe := trivial

/-- con-ron `IFEnvOK.cover`: every constant of the environment is found by a handle of its name. -/
theorem IFEnvOK.cover {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    ∀ nm c, env.find? nm = some c →
      ∃ n ci, (IndCtx.store s).decodeN n = some nm ∧ fe.findV (IndCtx.store s) n = some ci ∧
        (IndCtx.store s).decCI ci = some c := by
  intro nm c he
  obtain ⟨os, envb, hos, henvb, henv⟩ := EnvAux.decode_parts h.view.decode
  obtain ⟨hm, hname⟩ := ConLecheX86.Link.EnvGrow.find?_name he
  rw [henv] at hm
  have hr : ∃ r, (IndCtx.store s).decCI r = some c := by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨r, -, hr⟩ := ConLecheX86.Link.EnvGrow.mapM_some_mem hos hm
      exact ⟨r, hr⟩
    · obtain ⟨r, -, hr⟩ := ConLecheX86.Link.EnvT.decode_mem henvb hm
      exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := hr
  have hdn := ConLecheX86.Link.EnvGrow.decCI_name hr
  rw [hname] at hdn
  have hfind := h.view.find r.cv.name nm hdn
  rw [he] at hfind
  obtain ⟨ci, hci, hdec⟩ := Option.bind_eq_some_iff.mp hfind
  exact ⟨r.cv.name, ci, hdn, hci, hdec⟩

/-- con-ron `IFEnvOK.miss`: a handle the view does not know names no constant of
the environment. -/
theorem IFEnvOK.miss {env : Env} {fe : EnvV} {s : σ}
    (hok : StateOK s) (h : IFEnvOK env fe s) {n : Handle} {nm : Name}
    (hd : (IndCtx.store s).decodeN n = some nm) (hf : fe.findV (IndCtx.store s) n = none) :
    env.find? nm = none := by
  have := h.view.find n nm hd
  rw [hf] at this
  exact this.symm

/-- Under `WF`, a table's name handle is `n` exactly when its decoded name is `n`'s name. -/
theorem EnvAux.tbl_agree {st : Store} (hwf : st.WF) {n : Handle} {nm : Name}
    (hN : st.decodeN n = some nm) (l : List ProjTableH) :
    ∀ a b, a ∈ l → st.decPT a = some b → (a.structName == n) = (b.structName == nm) := by
  intro a b _ hab
  have hd := (EnvAux.decPT_inv hab).1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro e; rw [e, hN] at hd; exact (Option.some.inj hd).symm
  · intro e; rw [e] at hd; exact ConLecheX86.Link.decodeN_inj hwf hd hN

/-- con-ron `IFEnvOK.tblHit`: a table the view finds is named by the handle and denotes the
environment's table of that name; it is well shaped (one more argument `henv`: the shape is con-leche's
`TableWF` size clause). -/
theorem IFEnvOK.tblHit {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) (henv : EnvWF env) :
    ∀ n t, fe.findTableV (IndCtx.store s) n = some t →
      ∃ nm pt, (IndCtx.store s).decodeN n = some nm ∧
        (IndCtx.store s).decPT t = some pt ∧ env.findTable? nm = some pt ∧
        IProjTableOK t := by
  intro n t hf
  unfold EnvV.findTableV at hf
  split at hf
  · rename_i hsome
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨nm, c, hN, -, hfind⟩ := h.hit n ci hci
    obtain ⟨os, envb, -, henvb, heq⟩ := EnvAux.decode_parts h.view.decode
    obtain ⟨ts, hts, htabs⟩ := EnvAux.tdecode_parts henvb
    have hwf := EnvAux.IFEnvOK_wf h
    rcases EnvAux.find?_mapM (EnvAux.mapM_reverse hts) (EnvAux.tbl_agree hwf hN _) with
      ⟨_, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [h2] at hf; cases hf
    · rw [h1] at hf
      have hat : a = t := Option.some.inj hf
      subst hat
      have hbt : env.tables = ts.reverse := by rw [heq]; exact htabs
      have hft : env.findTable? nm = some b := by
        unfold Env.findTable?
        rw [hfind, hbt]
        simp only [Option.isSome_some, ite_true]
        exact h3
      refine ⟨nm, b, hN, h2, hft, ⟨?_⟩⟩
      have hmem : b ∈ env.tables := by rw [hbt]; exact List.mem_of_find?_eq_some h3
      have hsz : b.bodies.size = b.numFields := (henv.tables b hmem).2.1
      obtain ⟨-, hnf, hbs⟩ := EnvAux.decPT_inv h2
      omega
  · cases hf

/-- con-ron `IFEnvOK.tblCover`: every table the environment finds is found by a handle of its name. -/
theorem IFEnvOK.tblCover {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    ∀ nm pt, env.findTable? nm = some pt →
      ∃ n t, (IndCtx.store s).decodeN n = some nm ∧ fe.findTableV (IndCtx.store s) n = some t ∧
        (IndCtx.store s).decPT t = some pt := by
  intro nm pt he
  unfold Env.findTable? at he
  split at he
  · rename_i hsome
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨n, ci, hN, hfv, -⟩ := h.cover nm c hc
    obtain ⟨os, envb, -, henvb, heq⟩ := EnvAux.decode_parts h.view.decode
    obtain ⟨ts, hts, htabs⟩ := EnvAux.tdecode_parts henvb
    have hwf := EnvAux.IFEnvOK_wf h
    have hbt : env.tables = ts.reverse := by rw [heq]; exact htabs
    rw [hbt] at he
    rcases EnvAux.find?_mapM (EnvAux.mapM_reverse hts) (EnvAux.tbl_agree hwf hN _) with
      ⟨h1, _⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [h1] at he; cases he
    · rw [h3] at he
      have hb : b = pt := Option.some.inj he
      subst hb
      refine ⟨n, a, hN, ?_, h2⟩
      unfold EnvV.findTableV
      rw [hfv]
      simp only [Option.isSome_some, ite_true]
      exact h1
  · cases he

/-- `IFEnvOK.mono` along `Ext`, given the core's invariant at the new state at a view of the same table. -/
theorem EnvAux.IFEnvOK_monoK {P env env₀ : Env} {fe fe₀ : EnvV} {s s' : σ}
    (h : IFEnvOK env fe s) (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hk : KOK P env₀ fe₀ s') (hb : fe₀.base = fe.base) : IFEnvOK env fe s' := by
  refine ⟨?_, ⟨P, env₀, fe₀, hk, hb⟩⟩
  have hb' : EnvOK (IndCtx.store s') fe.base P := hb ▸ (hI (σ := σ)).base hk
  exact EnvAux.transport h.view hb' ((hI (σ := σ)).wf hk) hx

theorem IFEnvOK.mono {env : Env} {fe : EnvV} {s s' : σ}
    (h : IFEnvOK env fe s) (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hk : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s') : IFEnvOK env fe s' := by
  obtain ⟨P, env₀, fe₀, hk0, hb⟩ := h.kok
  exact EnvAux.IFEnvOK_monoK h hx (hk P env₀ fe₀ hk0) hb

/-- `IFEnvOK.mono` past a CORE step at a view of the same table. -/
theorem EnvAux.IFEnvOK_monoC {P env env₁ : Env} {fe fe₁ : EnvV} {s s' : σ}
    (h : IFEnvOK env fe s) (c : CoreStep P env₁ fe₁ s s') (hb : fe₁.base = fe.base) :
    IFEnvOK env fe s' :=
  EnvAux.IFEnvOK_monoK h c.ext c.ok.kok hb

theorem IFEnvOK.pushStored {env : Env} {fe : EnvV} {s : σ}
    {ci : CInfoH} {c : ConstantInfo}
    (h : IFEnvOK env fe s) (hst : StateOK s) (hgate : TblGate fe)
    (hstored : TablesStored env)
    (hci : (IndCtx.store s).decCI ci = some c) :
    IFEnvOK ⟨c :: env.consts, env.tables⟩ (fe.push ci) s := by
  refine ⟨EnvAux.envOKV_push h.view hst.wf hci, ?_⟩
  obtain ⟨P, env₀, fe₀, hk, hb⟩ := h.kok
  exact ⟨P, env₀, fe₀, hk, hb⟩

/-- con-ron `IFEnvOK.congr_lookup`: the view spec for a view that answers alike.
con-ron's raw-table premise is "the same table" (`ht : fe'.base = fe.base`), its literal-name premise is
"the overlay decodes alike, the same well-known table" (`hl`). -/
theorem IFEnvOK.congr_lookup {env : Env} {fe fe' : EnvV} {s : σ}
    (h : IFEnvOK env fe s) (hf : ∀ n, fe'.findV (IndCtx.store s) n = fe.findV (IndCtx.store s) n)
    (ht : fe'.base = fe.base) (hfl : FlagsOK fe')
    (hl : fe'.ovl.mapM (IndCtx.store s).decCI = fe.ovl.mapM (IndCtx.store s).decCI ∧ fe'.wk = fe.wk) :
    IFEnvOK env fe' s := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hd : fe'.decode (IndCtx.store s) = fe.decode (IndCtx.store s) := by
      simp only [EnvV.decode, ht, hl.1]
    rw [hd]; exact h.view.decode
  · intro n N hN; rw [hf]; exact h.view.find n N hN
  · rw [hl.2]; exact h.view.wk
  · obtain ⟨P, env₀, fe₀, hk, hb⟩ := h.kok
    exact ⟨P, env₀, fe₀, hk, hb.trans ht.symm⟩

/-- From Frame's `ReadOK`. -/
theorem EnvAux.IFEnvOK_ofRead {P env : Env} {fe : EnvV} {s : σ} (h : ReadOK P env fe s) :
    IFEnvOK env fe s :=
  ⟨h.ienv, ⟨P, env, fe, h.kok, rfl⟩⟩

/-- From Frame's `EnvRel`, with the core's invariant at a view of the same table. -/
theorem EnvAux.IFEnvOK_ofRel {P P₀ env env₀ : Env} {fe fe₀ : EnvV} {s : σ}
    (h : EnvRel P env fe (IndCtx.store s)) (hk : KOK P₀ env₀ fe₀ s) (hb : fe₀.base = fe.base) :
    IFEnvOK env fe s :=
  ⟨h.ienv, ⟨P₀, env₀, fe₀, hk, hb⟩⟩

/-- The view spec gives Frame's `EnvRel` at every extension of a prefix. -/
theorem EnvAux.IFEnvOK_toRel {P env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s)
    (he : Kept.EnvExtT P env) : EnvRel P env fe (IndCtx.store s) :=
  ⟨h.view, he⟩

theorem EnvAux.envRel_push {P env : Env} {fe : EnvV} {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : EnvRel P env fe st) (hwf : st.WF) (hci : st.decCI ci = some c)
    (hfresh : P.find? c.name = none) :
    EnvRel P ⟨c :: env.consts, env.tables⟩ (fe.push ci) st where
  ienv := EnvAux.envOKV_push h.ienv hwf hci
  ext := by
    have hne : ∀ n, (P.find? n).isSome = true → (c.name == n) = false := by
      intro n hn
      cases hb : c.name == n with
      | false => rfl
      | true =>
        have : c.name = n := by simpa using hb
        rw [← this, hfresh] at hn
        cases hn
    have hfind : ∀ n, (P.find? n).isSome = true →
        (⟨c :: env.consts, env.tables⟩ : Env).find? n = env.find? n := by
      intro n hn
      show (c :: env.consts).find? (·.name == n) = env.consts.find? (·.name == n)
      rw [List.find?_cons, hne n hn]
    refine ⟨?_, ?_, h.ext.facts⟩
    · intro n x hx
      rw [hfind n (by rw [hx]; rfl)]
      exact h.ext.find n x hx
    · intro T hT
      have := h.ext.table T hT
      rw [← this]
      have hT' : (env.find? T).isSome = true := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
        rw [h.ext.find T x hx]; rfl
      unfold Env.findTable?
      rw [hfind T hT]

/-! ## The checking invariant (con-ron `CheckOK`'s other projections) -/

/-- con-ron `CheckOK.ienv` (a field there): the view spec, from the core's invariant. -/
theorem _root_.ConLecheX86.Link.Ind.CheckOK.ienv {P env : Env} {fe : EnvV} {s : σ} (h : CheckOK P env fe s) :
    IFEnvOK env fe s :=
  ⟨(hI (σ := σ)).view h.kok, ⟨P, env, fe, h.kok, rfl⟩⟩

theorem _root_.ConLecheX86.Link.Ind.CheckOK.mono {P env : Env} {fe : EnvV}
    {s s' : σ} (h : CheckOK P env fe s) (hok : StateOK s')
    (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hk : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s') : CheckOK P env fe s' :=
  ⟨hok, hk P env fe h.kok, h.ext⟩

/-- con-ron `CheckOK.pins` replaced: the well-known name handles decode (pins are interned names). -/
theorem EnvAux.checkOK_wk {P env : Env} {fe : EnvV} {s : σ} (h : CheckOK P env fe s) :
    WkOK (IndCtx.store s) fe.wk :=
  ((hI (σ := σ)).view h.kok).wk

/-! ## The fold-step invariant (con-ron `FoldOK`) -/

structure FoldOK (P env : Env) (fe : EnvV) (s : σ) : Prop where
  check : CheckOK P env fe s
  envWF : EnvWF env
  gate : TblGate fe

end Spec

/-! ## The intern frame (con-ron `Frontend.IStepS`) -/

/-- con-ron `Frontend.IStepS`: **Frame's `PStep`** (group Specs states
con-ron's `IStepS` conclusions, `paramLevels_run`, as `PStep`); its `ok` and `ext` are `PStep`'s, con-ron's
`scratch`, `memos`, `caches`, `pins` clauses vanish. -/
abbrev Frontend.IStepS {σ : Type} [IndCtx σ] [IndLaw σ] (s s' : σ) : Prop := PStep s s'

/-- `IStepS.ok` and `.ext` are `PStep`'s fields (a check that dot notation reaches them). -/
theorem EnvAux.IStepS_fields {σ : Type} [IndCtx σ] [IndLaw σ] {s s' : σ} (h : Frontend.IStepS s s') :
    StateOK s' ∧ (IndCtx.store s).Ext (IndCtx.store s') :=
  ⟨h.ok, h.ext⟩

end ConLecheX86.Link.Ind.Facts
