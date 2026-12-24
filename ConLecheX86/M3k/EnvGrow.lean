-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
module
public import ConLecheX86.M4a.Env
public import ConLecheX86.M1.LinkHC

@[expose] public section

namespace ConLecheX86.Link
open ConLeche ConLecheX86.Model

/-! ## `List.mapM` on `Option` -/

theorem EnvGrow.mapM_some_mono {α β : Type} {f g : α → Option β}
    (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.mapM g = some r
  | [], r, h => by simpa using h
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg a b hb, bs, EnvGrow.mapM_some_mono hfg hbs, rfl⟩

theorem EnvGrow.mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ {y : β}, y ∈ r → ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by simp at h; subst h; simp at hy
  | a :: l, r, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨x, hx, hfx⟩ := EnvGrow.mapM_some_mem hbs hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem EnvGrow.mapM_some_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ {x : α}, x ∈ l → (f x).isSome
  | [], r, h, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hb]
    · exact EnvGrow.mapM_some_isSome hbs hx

/-! ## Monotonicity of M4a's record decodes along `Store.Ext` -/

section ext
variable {st st' : Store}

theorem decNs_ext (hx : Store.Ext st st') {hs : List Handle} {ns : List Name}
    (h : st.decNs hs = some ns) : st'.decNs hs = some ns :=
  EnvGrow.mapM_some_mono (fun _ _ => decodeN_ext hx) h

theorem decLs_ext (hx : Store.Ext st st') {hs : List Handle} {us : List Level}
    (h : st.decLs hs = some us) : st'.decLs hs = some us :=
  EnvGrow.mapM_some_mono (fun _ _ => decodeL_ext hx) h

theorem decEs_ext (hx : Store.Ext st st') {hs : List Handle} {es : List Expr}
    (h : st.decEs hs = some es) : st'.decEs hs = some es :=
  EnvGrow.mapM_some_mono (fun _ _ => decodeE_ext hx) h

theorem decCV_ext (hx : Store.Ext st st') {cv : CValH} {y : ConstantVal}
    (h : st.decCV cv = some y) : st'.decCV cv = some y := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨a, decodeN_ext hx ha, b, decNs_ext hx hb, c, decodeE_ext hx hc, rfl⟩

theorem decFire_ext (hx : Store.Ext st st') {f : RecRuleFireH} {y : RecRuleFire}
    (h : st.decFire f = some y) : st'.decFire f = some y := by
  cases f with
  | plain => simpa [Store.decFire] using h
  | nested lv ps =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decLs_ext hx ha, b, decEs_ext hx hb, rfl⟩
  | levels lv =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, decLs_ext hx ha, rfl⟩

theorem decRule_ext (hx : Store.Ext st st') {r : RecRuleH} {y : RecRule}
    (h : st.decRule r = some y) : st'.decRule r = some y := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨a, decodeN_ext hx ha, b, decFire_ext hx hb, c, decodeE_ext hx hc, rfl⟩

theorem decCaps_ext (hx : Store.Ext st st') {c : IndCapsH} {y : IndCaps}
    (h : st.decCaps c = some y) : st'.decCaps c = some y := by
  simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, decNs_ext hx ha, b, decNs_ext hx hb, rfl⟩

theorem decPT_ext (hx : Store.Ext st st') {t : ProjTableH} {y : ProjTable}
    (h : st.decPT t = some y) : st'.decPT t = some y := by
  simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  exact ⟨a, decodeN_ext hx ha, b, decNs_ext hx hb, c, decodeN_ext hx hc, d,
    EnvGrow.mapM_some_mono (fun _ _ => decodeE_ext hx) hd, rfl⟩

theorem decCI_ext (hx : Store.Ext st st') {c : CInfoH} {y : ConstantInfo}
    (h : st.decCI c = some y) : st'.decCI c = some y := by
  cases c with
  | axiomInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, rfl⟩
  | defnInfo v x hint =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decodeE_ext hx hb, rfl⟩
  | thmInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, rfl⟩
  | indInfo v caps =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decCaps_ext hx hb, rfl⟩
  | ctorInfo v nP nF T =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decodeN_ext hx hb, rfl⟩
  | recInfo v mI rP isK rs =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, EnvGrow.mapM_some_mono (fun _ _ => decRule_ext hx) hb, rfl⟩

theorem EnvT.decode_ext (hx : Store.Ext st st') {E : EnvT} {env : Env}
    (h : E.decode st = some env) : E.decode st' = some env := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) ha, b,
    EnvGrow.mapM_some_mono (fun _ _ => decPT_ext hx) hb, rfl⟩

theorem EnvV.decode_ext (hx : Store.Ext st st') {V : EnvV} {env : Env}
    (h : V.decode st = some env) : V.decode st' = some env := by
  simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, EnvT.decode_ext hx ha, b, EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) hb, rfl⟩

end ext

/-! ## Facts about the lookups -/

theorem EnvGrow.decCI_cv {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decCV c.cv = some ci.toConstantVal := by
  cases c <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h <;>
    · obtain ⟨a, ha, _⟩ := h
      first
        | (subst_vars; exact ha)
        | (obtain ⟨_, _, rfl⟩ := ‹∃ _, _›; exact ha)

/-- A constant record that decodes to `ci` has a name handle that decodes to `ci.name`. -/
theorem EnvGrow.decCI_name {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decodeN c.cv.name = some ci.name := by
  have hv := EnvGrow.decCI_cv h
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hv
  obtain ⟨a, ha, b, hb, d, hd, he⟩ := hv
  rw [ConstantInfo.name, ← he]; exact ha

theorem EnvGrow.declOf_eq {st st' : Store} (hdecl : st'.decl = st.decl) (n : Handle) :
    st'.declOf n = st.declOf n := by
  simp only [Store.declOf, hdecl]

theorem EnvGrow.findH_eq {st st' : Store} (hdecl : st'.decl = st.decl) (E : EnvT) (n : Handle) :
    E.findH st' n = E.findH st n := by
  unfold EnvT.findH; rw [EnvGrow.declOf_eq hdecl n]

theorem EnvGrow.findH_declOf {st : Store} {E : EnvT} {n : Handle} {c : CInfoH} (h : E.findH st n = some c) :
    st.declOf n ≠ 0 := by
  unfold EnvT.findH at h
  intro h0; rw [h0] at h; cases h

/-- Under `EnvOK`, a record the table finds decodes, and so does the handle it was found by. -/
theorem EnvOK.findH_dec {st : Store} {E : EnvT} {env : Env} (h : EnvOK st E env) {n : Handle}
    {c : CInfoH} (hc : E.findH st n = some c) :
    (∃ N, st.decodeN n = some N) ∧ ∃ ci, st.decCI c = some ci := by
  obtain ⟨N, c', hN, hc', hci⟩ := h.word n (EnvGrow.findH_declOf hc)
  rw [hc] at hc'; cases hc'
  exact ⟨⟨N, hN⟩, Option.isSome_iff_exists.mp hci⟩

/-- A constant of the decoded environment named `N` has a record of the table whose name handle decodes
to `N`. -/
theorem EnvT.decode_mem {st : Store} {E : EnvT} {env : Env} (h : E.decode st = some env)
    {ci : ConstantInfo} (hm : ci ∈ env.consts) : ∃ c ∈ E.consts.toList, st.decCI c = some ci := by
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact EnvGrow.mapM_some_mem ha (List.mem_reverse.1 hm)

theorem EnvGrow.find?_name {env : Env} {N : Name} {ci : ConstantInfo} (h : env.find? N = some ci) :
    ci ∈ env.consts ∧ ci.name = N := by
  unfold Env.find? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## The invariants are kept -/

/-- EnvOK is kept when the store grows without touching the name words or the literal flags. -/
theorem EnvOK.grow {st st' : Store} {E : EnvT} {env : Env} (h : EnvOK st E env) (hwf : st'.WF)
    (hx : Store.Ext st st') (hdecl : st'.decl = st.decl) (hnat : st'.natRes = st.natRes)
    (hstr : st'.strRes = st.strRes) : EnvOK st' E env where
  decode := EnvT.decode_ext hx h.decode
  find := by
    intro n N hN
    rw [EnvGrow.findH_eq hdecl]
    by_cases hA : st.decodeN n = some N
    · have hf := h.find n N hA
      cases hc : E.findH st n with
      | none => rw [hc] at hf; exact hf
      | some c =>
        rw [hc] at hf
        obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec h hc
        simp only [Option.bind_some] at hf ⊢
        rw [decCI_ext hx hci, ← hf, hci]
    · have hnone : ∀ N', st.decodeN n ≠ some N' := by
        intro N' hN'
        have := decodeN_ext hx hN'
        rw [hN] at this; cases this; exact hA hN'
      have hl : E.findH st n = none := by
        cases hc : E.findH st n with
        | none => rfl
        | some c =>
          obtain ⟨⟨N', hN'⟩, -⟩ := EnvOK.findH_dec h hc
          exact absurd hN' (hnone N')
      have hr : env.find? N = none := by
        cases hf : env.find? N with
        | none => rfl
        | some ci =>
          obtain ⟨hm, hname⟩ := EnvGrow.find?_name hf
          obtain ⟨c, -, hci⟩ := EnvT.decode_mem h.decode hm
          have h1 := EnvGrow.decCI_name hci
          rw [hname] at h1
          have heq : n = c.cv.name := decodeN_inj hwf hN (decodeN_ext hx h1)
          subst heq
          exact absurd h1 (hnone N)
      rw [hl, hr]; rfl
  word := by
    intro n hn
    rw [EnvGrow.declOf_eq hdecl] at hn
    obtain ⟨N, c, hN, hc, hci⟩ := h.word n hn
    obtain ⟨ci, hci'⟩ := Option.isSome_iff_exists.mp hci
    exact ⟨N, c, decodeN_ext hx hN, by rw [EnvGrow.findH_eq hdecl]; exact hc,
      by rw [decCI_ext hx hci']; rfl⟩
  natRes := by rw [hnat]; exact h.natRes
  strRes := by rw [hstr]; exact h.strRes

theorem EnvV.findV_eq {st st' : Store} (hdecl : st'.decl = st.decl) (V : EnvV) (n : Handle) :
    V.findV st' n = V.findV st n := by
  unfold EnvV.findV; rw [EnvGrow.findH_eq hdecl]

theorem EnvOKV.grow {st st' : Store} {V : EnvV} {P env : Env} (hb : EnvOK st V.base P)
    (h : EnvOKV st V env) (hwf : st'.WF) (hx : Store.Ext st st') (hdecl : st'.decl = st.decl) :
    EnvOKV st' V env where
  decode := EnvV.decode_ext hx h.decode
  wk := fun k => decodeN_ext hx (h.wk k)
  find := by
    intro n N hN
    rw [EnvV.findV_eq hdecl]
    have hd := h.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd
    have hfound : ∀ c, V.findV st n = some c → ∃ ci, st.decCI c = some ci := by
      intro c hc
      unfold EnvV.findV at hc
      split at hc
      · rename_i c' hc'
        cases hc
        exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc'))
      · exact (EnvOK.findH_dec hb hc).2
    by_cases hA : st.decodeN n = some N
    · have hf := h.find n N hA
      cases hc : V.findV st n with
      | none => rw [hc] at hf; exact hf
      | some c =>
        rw [hc] at hf
        obtain ⟨ci, hci⟩ := hfound c hc
        simp only [Option.bind_some] at hf ⊢
        rw [decCI_ext hx hci, ← hf, hci]
    · have hnone : ∀ N', st.decodeN n ≠ some N' := by
        intro N' hN'
        have := decodeN_ext hx hN'
        rw [hN] at this; cases this; exact hA hN'
      have hl : V.findV st n = none := by
        unfold EnvV.findV
        split
        · rename_i c hc
          exfalso
          have hp := List.find?_some hc
          simp only [beq_iff_eq] at hp
          obtain ⟨ci, hci⟩ :=
            Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc))
          have h1 := EnvGrow.decCI_name hci
          rw [hp] at h1
          exact hnone _ h1
        · cases hc : V.base.findH st n with
          | none => rfl
          | some c =>
            obtain ⟨⟨N', hN'⟩, -⟩ := EnvOK.findH_dec hb hc
            exact absurd hN' (hnone N')
      have hr : Env.find? ⟨os ++ envb.consts, envb.tables⟩ N = none := by
        cases hf : Env.find? ⟨os ++ envb.consts, envb.tables⟩ N with
        | none => rfl
        | some ci =>
          obtain ⟨hm, hname⟩ := EnvGrow.find?_name hf
          have hc : ∃ c, st.decCI c = some ci := by
            rcases List.mem_append.1 hm with hm | hm
            · obtain ⟨c, -, hci⟩ := EnvGrow.mapM_some_mem hos hm
              exact ⟨c, hci⟩
            · obtain ⟨c, -, hci⟩ := EnvT.decode_mem henvb hm
              exact ⟨c, hci⟩
          obtain ⟨c, hci⟩ := hc
          have h1 := EnvGrow.decCI_name hci
          rw [hname] at h1
          have heq : n = c.cv.name := decodeN_inj hwf hN (decodeN_ext hx h1)
          subst heq
          exact absurd h1 (hnone N)
      rw [hl, hr]; rfl

end ConLecheX86.Link
