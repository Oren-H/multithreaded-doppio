module

public import ConLecheX86.M4a.InstallLink
public import ConLecheX86.M4a.NamesLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-! ## Small facts -/

/-- Two partial functions that agree on every success are equal. -/
theorem Install.opt_eq {α β : Type} {f g : α → Option β} (h₁ : ∀ a b, f a = some b → g a = some b)
    (h₂ : ∀ a b, g a = some b → f a = some b) (a : α) : g a = f a := by
  cases hf : f a with
  | some b => exact h₁ a b hf
  | none =>
    cases hg : g a with
    | none => rfl
    | some b => rw [h₂ a b hg] at hf; cases hf

/-- The declaration word after `setDecl`. -/
theorem Install.declOf_setDecl (st : Store) (n : Handle) (d : Nat) (m : Handle) :
    (st.setDecl n d).declOf m = if m = n then d else st.declOf m := by
  by_cases h : m = n
  · subst h; simp [Store.declOf, Store.setDecl]
  · simp [Store.declOf, Store.setDecl, Std.HashMap.getD_insert, h, Ne.symm h]

/-- con-leche's lookup on a consed environment. -/
theorem Install.find?_cons (ci : ConstantInfo) (cs : List ConstantInfo) (ts : List ProjTable) (N : Name) :
    Env.find? ⟨ci :: cs, ts⟩ N = if ci.name = N then some ci else Env.find? ⟨cs, ts⟩ N := by
  by_cases h : ci.name = N
  · simp [Env.find?, h]
  · simp [Env.find?, h]

/-- con-leche's lookup only grows along a cons. -/
theorem Install.find?_cons_isSome (ci : ConstantInfo) (P : Env) (N : Name)
    (h : (P.find? N).isSome = true) : (Env.find? ⟨ci :: P.consts, P.tables⟩ N).isSome = true := by
  rw [Install.find?_cons]
  split
  · rfl
  · exact h

theorem Install.natLitStored_cons (ci : ConstantInfo) (P : Env) (h : natLitStored P = true) :
    natLitStored ⟨ci :: P.consts, P.tables⟩ = true := by
  simp only [natLitStored, Bool.and_eq_true] at h ⊢
  exact ⟨⟨Install.find?_cons_isSome ci P _ h.1.1, Install.find?_cons_isSome ci P _ h.1.2⟩,
    Install.find?_cons_isSome ci P _ h.2⟩

theorem Install.strLitKept_cons (ci : ConstantInfo) (P : Env) (h : strLitKept P = true) :
    strLitKept ⟨ci :: P.consts, P.tables⟩ = true :=
  resolves_mono (e := .lit (.strVal "")) (fun n => Install.find?_cons_isSome ci P n) h

theorem Install.byteLitStored_cons (ci : ConstantInfo) (P : Env) (h : byteLitStored P = true) :
    byteLitStored ⟨ci :: P.consts, P.tables⟩ = true :=
  byteLitStored_of_find (fun n => Install.find?_cons_isSome ci P n) h

/-! ## The lookup after the push -/

/-- **The table's lookup after the push**: the pushed record at the new name, the old lookup elsewhere
(at any store whose name words are those `pushConst` writes). -/
theorem Install.findH_push {st st' : Store} {E : EnvT} {P : Env} (hok : EnvOK st E P) (c : CInfoH)
    (hdecl : st'.decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl) (m : Handle) :
    (E.pushConst st c).2.findH st' m = if m = c.cv.name then some c else E.findH st m := by
  simp only [EnvT.pushConst]
  unfold EnvT.findH
  rw [EnvGrow.declOf_eq hdecl m, Install.declOf_setDecl]
  by_cases h : m = c.cv.name
  · simp [h]
  · simp only [h, ite_false]
    cases hd : st.declOf m with
    | zero => rfl
    | succ i =>
      obtain ⟨N, c', -, hc', -⟩ := hok.word m (by rw [hd]; exact Nat.succ_ne_zero i)
      unfold EnvT.findH at hc'
      rw [hd] at hc'
      have hi : i < E.consts.size := (Array.getElem?_eq_some_iff.mp hc').1
      simp only
      rw [Array.getElem?_push_lt hi]
      exact (Array.getElem?_eq_getElem hi).symm

/-! ## The table's invariant after the install -/

/-- **`EnvOK` after the push**, at any store that differs from `st` only in the meta words, whose name
words are those `pushConst` writes, and whose literal bits claim only con-leche's flags at `P'`. -/
theorem Install.envOK {st st' : Store} {E : EnvT} {P : Env} {c : CInfoH} {ci : ConstantInfo}
    (hwf : st.WF) (hok : EnvOK st E P) (hci : st.decCI c = some ci) (hm : st.MetaOnly st')
    (hdecl : st'.decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl)
    (hnat : st'.natRes = true → natLitStored ⟨ci :: P.consts, P.tables⟩ = true)
    (hstr : (st'.strRes.1 = true → strLitKept ⟨ci :: P.consts, P.tables⟩ = true) ∧
      (st'.strRes.2 = true → byteLitStored ⟨ci :: P.consts, P.tables⟩ = true)) :
    EnvOK st' (E.pushConst st c).2 ⟨ci :: P.consts, P.tables⟩ := by
  obtain ⟨hx, hx'⟩ := Kept.meta_ext hm
  have eN : ∀ n, st'.decodeN n = st.decodeN n :=
    Install.opt_eq (fun _ _ => decodeN_ext hx) (fun _ _ => decodeN_ext hx')
  have eCI : ∀ c, st'.decCI c = st.decCI c :=
    Install.opt_eq (fun _ _ => decCI_ext hx) (fun _ _ => decCI_ext hx')
  have hname : st.decodeN c.cv.name = some ci.name := EnvGrow.decCI_name hci
  refine ⟨?_, ?_, ?_, hnat, hstr⟩
  ·
    have hd := hok.decode
    simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨cs, hcs, ts, hts, rfl⟩ := hd
    have hcs' : E.consts.toList.mapM st'.decCI = some cs :=
      EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) hcs
    have hts' : E.tables.toList.mapM st'.decPT = some ts :=
      EnvGrow.mapM_some_mono (fun _ _ => decPT_ext hx) hts
    simp only [EnvT.decode, EnvT.pushConst, Array.toList_push, List.mapM_append, hcs', hts',
      List.mapM_cons, List.mapM_nil, eCI, hci]
    simp
  ·
    intro n N hN
    rw [Install.findH_push hok c hdecl n, Install.find?_cons]
    rw [eN] at hN
    by_cases h : n = c.cv.name
    · subst h
      rw [hname] at hN
      cases hN
      simp [eCI, hci]
    · simp only [h, ite_false]
      have hne : ci.name ≠ N := by
        intro he
        rw [he] at hname
        exact h (decodeN_inj hwf hN hname)
      simp only [hne, ite_false]
      rw [← hok.find n N hN]
      cases E.findH st n with
      | none => rfl
      | some c' => simp [eCI]
  ·
    intro n hn
    rw [EnvGrow.declOf_eq hdecl, Install.declOf_setDecl] at hn
    by_cases h : n = c.cv.name
    · subst h
      refine ⟨ci.name, c, by rw [eN]; exact hname, ?_, by rw [eCI, hci]; rfl⟩
      rw [Install.findH_push hok c hdecl]
      simp
    · simp only [h, ite_false] at hn
      obtain ⟨N, c', hN, hc', hci'⟩ := hok.word n hn
      refine ⟨N, c', by rw [eN]; exact hN, ?_, by rw [eCI]; exact hci'⟩
      rw [Install.findH_push hok c hdecl]
      simp [h, hc']

/-- The view of a table with an empty overlay keeps the table's invariant. -/
theorem Install.envOKV_ofT {st : Store} {E : EnvT} {env : Env} {wk : Wk} (h : EnvOK st E env)
    (hwk : WkOK st wk) : EnvOKV st (EnvV.ofT E wk) env where
  decode := by
    simp [EnvV.decode, EnvV.ofT, h.decode]
  find := fun n N hN => by
    have := h.find n N hN
    simpa [EnvV.findV, EnvV.ofT] using this
  wk := hwk

/-! ## The link -/

set_option linter.unusedVariables false in
theorem installH_store_spec' {st : Store} {E : EnvT} {wk : Wk} {P : Env} {c : CInfoH}
    {ci : ConstantInfo} (hwf : st.WF) (hok : EnvOK st E P) (hwk : WkOK st wk) (hres : st.ResOK P)
    (hci : st.decCI c = some ci) (hfresh : P.find? ci.name = none) :
    st.MetaOnly (installStore st E wk c) ∧ (installStore st E wk c).ResOK P ∧
      EnvOK (installStore st E wk c) (E.pushConst st c).2 ⟨ci :: P.consts, P.tables⟩ ∧
      EnvOKV (installStore st E wk c) (EnvV.ofT (E.pushConst st c).2 wk) ⟨ci :: P.consts, P.tables⟩ ∧
      ((E.pushConst st c).2.consts.toList.drop E.consts.size).mapM (installStore st E wk c).decCI =
        some [ci] ∧
      ((E.pushConst st c).2.tables.toList.drop E.tables.size).mapM (installStore st E wk c).decPT =
        some [] := by
  have hm₁ : st.MetaOnly (E.pushConst st c).1 := rfl
  have hdecl₁ : (E.pushConst st c).1.decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl := rfl
  have hok₁ : EnvOK (E.pushConst st c).1 (E.pushConst st c).2 ⟨ci :: P.consts, P.tables⟩ :=
    Install.envOK hwf hok hci hm₁ hdecl₁
      (fun h => Install.natLitStored_cons ci P (hok.natRes h))
      ⟨fun h => Install.strLitKept_cons ci P (hok.strRes.1 h),
        fun h => Install.byteLitStored_cons ci P (hok.strRes.2 h)⟩
  have hwf₁ : (E.pushConst st c).1.WF := Kept.meta_WF hwf hm₁
  have hwk₁ : WkOK (E.pushConst st c).1 wk := ConLecheX86.Link.WkOK.ext (Kept.meta_ext hm₁).1 hwk
  have hV₁ : EnvOKV (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk)
      ⟨ci :: P.consts, P.tables⟩ := Install.envOKV_ofT hok₁ hwk₁
  have hm : st.MetaOnly (installStore st E wk c) := by
    unfold installStore
    split <;> rfl
  have hdecl : (installStore st E wk c).decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl := by
    unfold installStore
    split <;> rfl
  have hlit : ((installStore st E wk c).natRes = true →
        natLitStored ⟨ci :: P.consts, P.tables⟩ = true) ∧
      (((installStore st E wk c).strRes.1 = true → strLitKept ⟨ci :: P.consts, P.tables⟩ = true) ∧
        ((installStore st E wk c).strRes.2 = true → byteLitStored ⟨ci :: P.consts, P.tables⟩ = true)) := by
    unfold installStore
    split
    · simp only [Store.setLitRes]
      rw [natLitH_eq hwf₁ hwk₁ hV₁, litFlagsH_eq hwf₁ hwk₁ hV₁]
      exact ⟨id, id, id⟩
    · exact ⟨hok₁.natRes, hok₁.strRes⟩
  have hok' : EnvOK (installStore st E wk c) (E.pushConst st c).2 ⟨ci :: P.consts, P.tables⟩ :=
    Install.envOK hwf hok hci hm hdecl hlit.1 hlit.2
  have hx := (Kept.meta_ext hm).1
  refine ⟨hm, ?_, hok', Install.envOKV_ofT hok' (WkOK.ext hx hwk), ?_, ?_⟩
  ·
    unfold installStore
    split
    · exact Kept.ResOK.setLitRes (Kept.ResOK.setDecl hres _ _) _ _
    · exact Kept.ResOK.setDecl hres _ _
  ·
    simp only [EnvT.pushConst, Array.toList_push, List.drop_left' (Array.length_toList)]
    simp [decCI_ext hx hci]
  ·
    simp only [EnvT.pushConst]
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl

end ConLecheX86.Link
