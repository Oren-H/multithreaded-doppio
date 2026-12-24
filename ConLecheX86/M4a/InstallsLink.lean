module

public import ConLecheX86.M4a.ArmLinks

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

variable (C)

/-! ## The store and the table after a list of installs -/

/-- The store and the table after the installs of `L`, in order (`installStore`, `EnvT.pushConst`). -/
def installsH (st : Store) (E : EnvT) (wk : Wk) : List CInfoH → Store × EnvT
  | [] => (st, E)
  | c :: L => installsH (installStore st E wk c) (E.pushConst st c).2 wk L

/-- The table after the installs: the constants grow by exactly `L`, the tables are unchanged. -/
theorem installsH_tables (wk : Wk) (L : List CInfoH) : ∀ (st : Store) (E : EnvT),
    (installsH st E wk L).2.consts.toList = E.consts.toList ++ L ∧
      (installsH st E wk L).2.tables = E.tables := by
  induction L with
  | nil => intro st E; simp [installsH]
  | cons c L ih =>
    intro st E
    obtain ⟨h1, h2⟩ := ih (installStore st E wk c) (E.pushConst st c).2
    simp only [installsH]
    refine ⟨?_, h2⟩
    rw [h1]
    simp [EnvT.pushConst]

/-- The fold of `installH` over a nonempty list of records. -/
theorem installs_fold (hC : CoreSpec C KOK) (L : List CInfoH) : ∀ (s σ₂ : DS C), L ≠ [] →
    L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok σ₂ →
    σ₂ = { s with core := C.withStore s.core (installsH (C.store s.core) s.env s.wk L).1,
                  env := (installsH (C.store s.core) s.env s.wk L).2 } := by
  induction L with
  | nil => intro s σ₂ hne; exact absurd rfl hne
  | cons c L ih =>
    intro s σ₂ _ h
    rw [List.foldlM_cons, installH_eq] at h
    simp only [bind, Except.bind] at h
    cases L with
    | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl
    | cons c' L' =>
      have := ih _ σ₂ (List.cons_ne_nil _ _) h
      rw [this]
      simp only [hC.store_with, hC.with_with]
      rfl

/-! ## The store-level induction -/

/-- An install keeps the R bits at any environment (it writes the name word and the literal bits). -/
theorem installStore_resOK {st : Store} {E : EnvT} {wk : Wk} {c : CInfoH} {R : Env}
    (h : st.ResOK R) : (installStore st E wk c).ResOK R := by
  unfold installStore
  split
  · exact Kept.ResOK.setLitRes (Kept.ResOK.setDecl h _ _) _ _
  · exact Kept.ResOK.setDecl h _ _

/-- Two meta-only changes are one. -/
theorem Store.MetaOnly.trans' {a b c : Store} (h1 : a.MetaOnly b) (h2 : b.MetaOnly c) :
    a.MetaOnly c := by
  unfold Store.MetaOnly at *
  refine h2.trans ?_
  rw [h1]

theorem installsH_spec {wk : Wk} {P : Env} (L : List CInfoH) : ∀ {st : Store} {E : EnvT} {Pc : Env}
    {Ld : List ConstantInfo},
    st.WF → EnvOK st E Pc → WkOK st wk → st.ResOK P → st.ResOK Pc →
    L.mapM st.decCI = some Ld → (∀ c ∈ Ld, Pc.find? c.name = none) → (Ld.map (·.name)).Nodup →
    st.MetaOnly (installsH st E wk L).1 ∧ (installsH st E wk L).1.ResOK P ∧
      EnvOK (installsH st E wk L).1 (installsH st E wk L).2 ⟨Ld.reverse ++ Pc.consts, Pc.tables⟩ := by
  induction L with
  | nil =>
    intro st E Pc Ld _ hok _ hres _ hL _ _
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hL
    subst hL
    exact ⟨rfl, hres, by simpa [installsH] using hok⟩
  | cons c L ih =>
    intro st E Pc Ld hwf hok hwk hres hresc hL hfresh hnd
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hL
    obtain ⟨ci, hci, Ld', hL', rfl⟩ := hL
    have hfci : Pc.find? ci.name = none := hfresh ci (List.mem_cons_self ..)
    obtain ⟨hm1, hres1, hok1, -, -, -⟩ := installH_store_spec' hwf hok hwk hresc hci hfci
    have hx1 := (Kept.meta_ext hm1).1
    have hwf1 := Kept.meta_WF hwf hm1
    have hwk1 : WkOK (installStore st E wk c) wk := WkOK.ext hx1 hwk
    have hresc1 : (installStore st E wk c).ResOK (push1 Pc ci) :=
      Kept.ResOK.mono hres1 (fun _ _ hx => push1_find hfci hx)
    have hL1 : L.mapM (installStore st E wk c).decCI = some Ld' :=
      EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx1) hL'
    rw [List.map_cons, List.nodup_cons] at hnd
    have hfresh1 : ∀ c' ∈ Ld', (push1 Pc ci).find? c'.name = none := by
      intro c' hc'
      have hne : ¬ ci.name = c'.name := fun he => hnd.1 (he ▸ List.mem_map_of_mem hc')
      rw [Install.find?_cons, ite_eq_right hne]
      exact hfresh c' (List.mem_cons_of_mem _ hc')
    obtain ⟨hm2, hres2, hok2⟩ :=
      ih hwf1 hok1 hwk1 (installStore_resOK hres) hresc1 hL1 hfresh1 hnd.2
    refine ⟨Store.MetaOnly.trans' hm1 hm2, hres2, ?_⟩
    simp only [installsH]
    simpa [List.reverse_cons, List.append_assoc] using hok2

/-! ## The tables -/

/-- **Appending decoded tables** to the table: con-leche's `pushDelta` of them (newest first). -/
theorem EnvOK.addTables {st : Store} {E : EnvT} {env : Env} {Q : List ProjTableH}
    {Qd : List ProjTable} (h : EnvOK st E env) (hQ : Q.mapM st.decPT = some Qd) :
    EnvOK st { E with tables := E.tables ++ Q.toArray } ⟨env.consts, Qd.reverse ++ env.tables⟩ := by
  have hd := h.decode
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hd
  obtain ⟨cs, hcs, ts, hts, rfl⟩ := hd
  refine ⟨?_, h.find, h.word, h.natRes, h.strRes⟩
  simp only [EnvT.decode, Array.toList_append, List.mapM_append, hcs, hts, hQ]
  simp

/-! ## The end of the inductive arm -/

theorem installHs_finish (hC : CoreSpec C KOK) {σ σ' σ₂ : DS C} {c4 : C.CS} {P : Env} {d : Declaration}
    {L : List CInfoH} {Q : List ProjTableH} {Ld : List ConstantInfo} {Qd : List ProjTable}
    (hB : BInv C KOK σ P) (hk4 : KOK P P (view σ) c4) (hx4 : (C.store σ.core).Ext (C.store c4))
    (hL : L.mapM (C.store c4).decCI = some Ld) (hQ : Q.mapM (C.store c4).decPT = some Qd)
    (hfresh : ∀ c ∈ Ld, P.find? c.name = none) (hnd : (Ld.map (·.name)).Nodup)
    (hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok (P.pushDelta Ld Qd))
    (hRL : ∀ c ∈ Ld, Kept.ConstResT (P.pushDelta Ld Qd) c)
    (hRQ : ∀ t ∈ Qd, ∀ b ∈ t.bodies, ResT (P.pushDelta Ld Qd) b)
    (h : L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) { σ with core := c4 } = .ok σ₂)
    (hσ' : σ' = { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } })
    (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true) (hbn : basisNamesOk d = true) :
    ∃ P', BInv C KOK σ' P' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧
      (C.store σ.core).Ext (C.store σ'.core) ∧ checkDeclKind (pureOps .verified) σ.pins P d = .ok P' := by
  have hwf4 := hC.wf hk4
  have hbase4 : EnvOK (C.store c4) σ.env P := hC.base hk4
  have hwk4 : WkOK (C.store c4) σ.wk := (hC.view hk4).wk
  have hres4 := hC.res hk4
  cases L with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hL
    subst hL
    have hp := (Kept.kind_pushes_fresh hpure).1
    simp only [Env.pushDelta, Env.mk.injEq] at hp
    obtain ⟨hpc, hpt⟩ := hp
    have hc0 : declConstants d = [] := by
      have := List.append_cancel_right hpc
      simpa using this.symm
    have hQd : Qd = [] := by
      have hq : Qd = declTables d := by
        have := List.append_cancel_right hpt
        simpa using this
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      rw [hq] at ht
      obtain ⟨cv, caps, hm, -⟩ := Cached.declTables_former ht
      rw [hc0] at hm
      exact List.not_mem_nil hm
    subst hQd
    have hQ0 : Q = [] := by
      cases Q with
      | nil => rfl
      | cons q Q' =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hQ
        obtain ⟨_, _, _, _, hc⟩ := hQ
        exact absurd hc (List.cons_ne_nil _ _)
    subst hQ0
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hσ1 : σ' = { σ with core := c4 } := by
      rw [hσ']
      simp
    have hP : P.pushDelta [] [] = P := by simp [Env.pushDelta]
    rw [hP] at hpure
    rw [hσ1]
    exact skip_finish C hB hk4 hx4 hpure
  | cons c L' =>
    have hσ₂ := installs_fold C hC (c :: L') { σ with core := c4 } σ₂ (List.cons_ne_nil _ _) h
    obtain ⟨hm, hR, hok⟩ :=
      installsH_spec (wk := σ.wk) (c :: L') hwf4 hbase4 hwk4 hres4 hres4 hL hfresh hnd
    obtain ⟨hcs, hts⟩ := installsH_tables σ.wk (c :: L') (C.store c4) σ.env
    simp only at hσ₂
    generalize installsH (C.store c4) σ.env σ.wk (c :: L') = r at hσ₂ hm hR hok hcs hts
    obtain ⟨st', E2⟩ := r
    simp only at hσ₂ hm hR hok hcs hts
    subst hσ₂
    subst hσ'
    simp only [hC.store_with] at hf ⊢
    have hx := (Kept.meta_ext hm).1
    have hwk' : WkOK st' σ.wk := WkOK.ext hx hwk4
    have hQ' : Q.mapM st'.decPT = some Qd := EnvGrow.mapM_some_mono (fun _ _ => decPT_ext hx) hQ
    have hok' : EnvOK st' { E2 with tables := E2.tables ++ Q.toArray } (P.pushDelta Ld Qd) := by
      have := EnvOK.addTables hok hQ'
      simpa [Env.pushDelta] using this
    have hv' := Install.envOKV_ofT hok' hwk'
    have hwfP' : EnvWF (P.pushDelta Ld Qd) := Kept.kind_envWF hB.envWF hpure
    have hfind : ∀ n ci, P.find? n = some ci → (P.pushDelta Ld Qd).find? n = some ci := by
      intro n ci hn
      simp only [Env.pushDelta, Env.find?, List.find?_append] at hn ⊢
      have hnone : Ld.reverse.find? (·.name == n) = none := by
        apply List.find?_eq_none.mpr
        intro x hx
        have hxf := hfresh x (List.mem_reverse.mp hx)
        intro hb
        have he : x.name = n := beq_iff_eq.mp hb
        rw [he] at hxf
        simp only [Env.find?] at hxf
        rw [hxf] at hn
        cases hn
      rw [hnone, hn]
      rfl
    have hLs : ((E2.consts.toList).drop σ.env.consts.size).mapM st'.decCI = some Ld := by
      rw [hcs, List.drop_left' (Array.length_toList)]
      exact EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) hL
    have hQs : ((E2.tables ++ Q.toArray).toList.drop σ.env.tables.size).mapM st'.decPT = some Qd := by
      rw [Array.toList_append, hts, List.drop_left' (Array.length_toList)]
      simpa using hQ'
    have hH : HeadEnv (P.pushDelta Ld Qd) := Kept.kind_headEnv hB.facts.tables hB.envWF (Kept.natTrioB_of hB.facts.stored.natTrio) hpure
      (Kept.factsOkH_sound hok' hwk' hLs hQs hf).1 hbn
    have hfacts : Kept.Facts (P.pushDelta Ld Qd) :=
      Kept.Facts.of_factsOkH hB.facts hwfP' rfl hfind hok' hwk' hLs hQs hf hRL hRQ hH
    have hkok := hC.install (V' := EnvV.ofT { E2 with tables := E2.tables ++ Q.toArray } σ.wk) hk4 rfl
      (Kept.envExt_of_kind hB.facts.storedT hpure) hm hR hok' hv' hH hfacts.storedT
    refine ⟨P.pushDelta Ld Qd, ⟨?_, ?_, hfacts, hwfP', ?_⟩, trivial, trivial, ?_, hpure⟩
    · exact hkok
    · simp only [hC.store_with]
      exact hok'.decode
    · simp only [hC.store_with]
      exact hB.inl.ext (hx4.trans hx)
    · exact hx4.trans hx

end ConLecheX86.Link
