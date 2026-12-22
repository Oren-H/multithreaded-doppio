module

public import ConLecheX86.M4a.Env
public import ConLecheX86.M1.LinkHC
public import ConLecheX86.M3k.EnvGrow
public import ConLecheX86.M4b.Install

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLecheX86.Model

set_option autoImplicit false

/-- One constant consed onto the overlay: the view denotes the environment with its decode consed. -/
theorem EnvOKV.pushOvl {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (h : EnvOKV st V env)
    {c : CInfoH} {cP : ConstantInfo} (hc : st.decCI c = some cP) :
    EnvOKV st (V.pushOvl c) ⟨cP :: env.consts, env.tables⟩ where
  decode := by
    have hd := h.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd ⊢
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd
    refine ⟨envb, henvb, cP :: os, ?_, rfl⟩
    simp only [EnvV.pushOvl, List.mapM_cons, hc, hos, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  find := by
    intro n N hN
    have hname := EnvGrow.decCI_name hc
    simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, Env.find?]
    by_cases hcn : c.cv.name = n
    · subst hcn
      have hNe : cP.name = N := by rw [hname] at hN; exact Option.some.inj hN
      simp only [beq_self_eq_true, Option.bind_some, hc, hNe]
    · have hb : (c.cv.name == n) = false := by simpa using hcn
      have hNe : (cP.name == N) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he; subst he
        exact hcn (decodeN_inj hwf hname hN)
      rw [hb, hNe]
      have hf := h.find n N hN
      simp only [EnvV.findV, Env.find?] at hf
      exact hf
  wk := h.wk

/-- `EnvV.pushAll` (head first) denotes the environment with the decodes consed in reverse. -/
theorem EnvOKV.pushAll {st : Store} (hwf : st.WF) :
    ∀ {L : List CInfoH} {LP : List ConstantInfo} {V : EnvV} {env : Env},
      EnvOKV st V env → L.mapM st.decCI = some LP →
      EnvOKV st (EnvV.pushAll L V) ⟨LP.reverse ++ env.consts, env.tables⟩
  | [], LP, V, env, h, hL => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hL
    subst hL
    exact h
  | c :: L, LP, V, env, h, hL => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hL
    obtain ⟨cP, hc, LP', hL', rfl⟩ := hL
    have h1 := EnvOKV.pushOvl hwf h hc
    have h2 := EnvOKV.pushAll hwf (L := L) (V := V.pushOvl c) h1 hL'
    simp only [EnvV.pushAll, EnvV.push, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h2

/-- A table appended to the view's table: the view denotes the environment with its decode consed on the
tables (con-leche's tables are newest first). -/
theorem EnvOKV.pushTable {st : Store} {V : EnvV} {env : Env} (h : EnvOKV st V env)
    {t : ProjTableH} {tP : ProjTable} (ht : st.decPT t = some tP) :
    EnvOKV st (V.pushTable t) ⟨env.consts, tP :: env.tables⟩ where
  decode := by
    have hd := h.decode
    simp only [EnvV.decode, EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd ⊢
    obtain ⟨envb, ⟨cs, hcs, ts, hts, rfl⟩, os, hos, rfl⟩ := hd
    refine ⟨⟨cs.reverse, (ts ++ [tP]).reverse⟩, ⟨cs, hcs, ts ++ [tP], ?_, rfl⟩, os, hos, ?_⟩
    · simp only [EnvV.pushTable, Array.toList_push, List.mapM_append, hts, List.mapM_cons, ht,
        List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
  find := by
    intro n N hN
    have hf := h.find n N hN
    simp only [EnvV.findV, EnvT.findH, EnvV.pushTable, Env.find?] at hf ⊢
    exact hf
  wk := h.wk

/-- `EnvV.pushTables` (in order) denotes the environment with the decodes consed on the tables in reverse. -/
theorem EnvOKV.pushTables {st : Store} :
    ∀ {Q : List ProjTableH} {QP : List ProjTable} {V : EnvV} {env : Env},
      EnvOKV st V env → Q.mapM st.decPT = some QP →
      EnvOKV st (EnvV.pushTables Q V) ⟨env.consts, QP.reverse ++ env.tables⟩
  | [], QP, V, env, h, hQ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hQ
    subst hQ
    exact h
  | t :: Q, QP, V, env, h, hQ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hQ
    obtain ⟨tP, ht, QP', hQ', rfl⟩ := hQ
    have h1 := EnvOKV.pushTable h ht
    have h2 := EnvOKV.pushTables (Q := Q) (V := V.pushTable t) h1 hQ'
    simp only [EnvV.pushTables, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h2

/-- **The view after the block's install denotes con-leche's `env.pushDelta LP QP`.** -/
theorem EnvOKV.pushDelta {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (h : EnvOKV st V env)
    {L : List CInfoH} {LP : List ConstantInfo} {Q : List ProjTableH} {QP : List ProjTable}
    (hL : L.mapM st.decCI = some LP) (hQ : Q.mapM st.decPT = some QP) :
    EnvOKV st (V.pushDelta L Q) (env.pushDelta LP QP) := by
  have h1 := EnvOKV.pushAll hwf h hL
  exact EnvOKV.pushTables h1 hQ

/-- The base of the view after the install: its constants are the input's (only tables are appended). -/
theorem EnvV.pushDelta_base_consts (V : EnvV) (L : List CInfoH) (Q : List ProjTableH) :
    (V.pushDelta L Q).base.consts = V.base.consts := by
  have hA : ∀ (L : List CInfoH) (V : EnvV), (EnvV.pushAll L V).base = V.base := by
    intro L; induction L with
    | nil => intro V; rfl
    | cons c L ih => intro V; simp only [EnvV.pushAll, ih, EnvV.push, EnvV.pushOvl]
  have hT : ∀ (Q : List ProjTableH) (V : EnvV), (EnvV.pushTables Q V).base.consts = V.base.consts := by
    intro Q; induction Q with
    | nil => intro V; rfl
    | cons t Q ih => intro V; simp only [EnvV.pushTables, ih, EnvV.pushTable]
  simp only [EnvV.pushDelta, hT, hA]

end ConLecheX86.Link.Ind
