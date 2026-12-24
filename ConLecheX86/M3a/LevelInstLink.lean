module

public import ConLecheX86.M3a.LevelInst
public import ConLecheX86.M3a.WalkLinkBase
public import ConLecheX86.M3a.WalkGrowLink
public import ConLecheX86.M3a.LevelGrowLink
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The name handles -/

inductive NamesDec (st : Store) : List Handle → List Name → Prop
  | nil : NamesDec st [] []
  | cons {k : Handle} {K : Name} {ks : List Handle} {Ks : List Name} :
      st.decodeN k = some K → NamesDec st ks Ks → NamesDec st (k :: ks) (K :: Ks)

theorem NamesDec.ext {st st' : Store} (hx : Ext st st') {ks : List Handle} {Ks : List Name}
    (h : NamesDec st ks Ks) : NamesDec st' ks Ks := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (decodeN_ext hx hk) ih

/-- The `mapM` form of the hypothesis gives the pointwise form. -/
theorem namesDec_of_mapM {st : Store} :
    ∀ {ks : List Handle} {Ks : List Name}, ks.mapM st.decodeN = some Ks → NamesDec st ks Ks
  | [], Ks, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact .nil
  | k :: ks, Ks, h => by
    simp only [List.mapM_cons] at h
    cases hk : st.decodeN k with
    | none => simp [hk] at h
    | some K =>
      cases hr : ks.mapM st.decodeN with
      | none => simp [hk, hr] at h
      | some Ks' =>
        simp only [hk, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact .cons hk (namesDec_of_mapM hr)

/-! ## `Level.subst.go`: the lookup -/

theorem lpLookupS_spec {st : Store} (hwf : st.WF) {n : Handle} {N : Name}
    (hn : st.decodeN n = some N) {h : Handle} (hh : st.decodeL h = some (.param N))
    {ks : List Handle} {Ks : List Name} (hks : NamesDec st ks Ks) :
    ∀ {us : List Handle} {Us : List Level}, st.decodeLList us = some Us →
    st.decodeL ((lpLookupS ks us n).getD h) = some (Level.subst.go Ks Us N) := by
  induction hks with
  | nil =>
    intro us Us _
    simp only [lpLookupS, Option.getD_none, Level.subst.go]
    exact hh
  | @cons k K ks Ks hk _ ih =>
    intro us Us hus
    cases us with
    | nil =>
      simp only [decodeLList, Option.some.injEq] at hus
      subst hus
      simp only [lpLookupS, Option.getD_none, Level.subst.go]
      exact hh
    | cons u us =>
      simp only [decodeLList] at hus
      obtain ⟨U, Us', hu, hus', rfl⟩ := opt2_eq_some.1 hus
      by_cases hkn : k = n
      · subst hkn
        rw [hk] at hn
        cases hn
        simp only [lpLookupS, beq_self_eq_true, if_true, Option.getD_some, Level.subst.go]
        exact hu
      · have hKN : K ≠ N := fun e => hkn (decodeN_inj hwf hk (e ▸ hn))
        have hb : (k == n) = false := by simpa using hkn
        simp only [lpLookupS, hb, Bool.false_eq_true, if_false, Level.subst.go, if_neg hKN]
        exact ih hus'

/-! ## `Level.subst` on a level handle -/

/-- A cut level (no parameter) is its own substitution. -/
theorem substL_cut {st : Store} (hwf : st.WF) {h : Handle} {U : Level} {Ks : List Name}
    {Us : List Level} (hd : st.decodeL h = some U) (hcut : (!st.hasLP h) = true) :
    st.decodeL h = some (U.subst Ks Us) := by
  have hp : U.hasParam = false := by
    rw [← hasLP_specL hwf hd]; simpa using hcut
  rw [Level.subst_eq_self hp]; exact hd

/-- **`substLW` computes `Level.subst`**, or gives up. -/
theorem substLW_spec {ks us : List Handle} {Ks : List Name} {Us : List Level} :
    ∀ (U : Level) (h : Handle) (st : Store) (r : Handle) (st' : Store),
    st.WF → NamesDec st ks Ks → st.decodeLList us = some Us → st.decodeL h = some U →
    substLW st ks us h = some (r, st') →
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeL r = some (U.subst Ks Us) := by
  intro U
  induction U with
  | zero =>
    intro h st r st' hwf _ _ hd hrun
    rw [substLW] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, substL_cut hwf hd hcut⟩
    · have hv := decodeL_inv hd
      simp only at hv
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hwf, Kept.Grows.refl _, by simpa [Level.subst] using hd⟩
  | succ U' ih =>
    intro h st r st' hwf hks hus hd hrun
    rw [substLW] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, substL_cut hwf hd hcut⟩
    · obtain ⟨a, hv, hlt, ha⟩ := decodeL_inv hd
      simp only [hv, dif_pos hlt] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih a st a' st₁ hwf hks hus ha hr₁
        obtain ⟨hwf₂, hx₂, hd₂⟩ := grows_mkLSucc hwf₁ ha' hrun
        exact ⟨hwf₂, hx₁.trans hx₂, by simpa [Level.subst] using hd₂⟩
  | max U₁ U₂ ih₁ ih₂ =>
    intro h st r st' hwf hks hus hd hrun
    rw [substLW] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, substL_cut hwf hd hcut⟩
    · obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
      simp only [hv, dif_pos hla, dif_pos hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih₁ a st a' st₁ hwf hks hus ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          obtain ⟨hwf₂, hx₂, hb'⟩ := ih₂ b st₁ b' st₂ hwf₁ (hks.ext hx₁.ext)
            (decodeLList_ext hx₁.ext hus) (decodeL_ext hx₁.ext hb) hr₂
          obtain ⟨hwf₃, hx₃, hd₃⟩ := grows_mkLMax hwf₂ (decodeL_ext hx₂.ext ha') hb' hrun
          exact ⟨hwf₃, (hx₁.trans hx₂).trans hx₃, by simpa [Level.subst] using hd₃⟩
  | imax U₁ U₂ ih₁ ih₂ =>
    intro h st r st' hwf hks hus hd hrun
    rw [substLW] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, substL_cut hwf hd hcut⟩
    · obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
      simp only [hv, dif_pos hla, dif_pos hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih₁ a st a' st₁ hwf hks hus ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          obtain ⟨hwf₂, hx₂, hb'⟩ := ih₂ b st₁ b' st₂ hwf₁ (hks.ext hx₁.ext)
            (decodeLList_ext hx₁.ext hus) (decodeL_ext hx₁.ext hb) hr₂
          obtain ⟨hwf₃, hx₃, hd₃⟩ := grows_mkLIMax hwf₂ (decodeL_ext hx₂.ext ha') hb' hrun
          exact ⟨hwf₃, (hx₁.trans hx₂).trans hx₃, by simpa [Level.subst] using hd₃⟩
  | param N =>
    intro h st r st' hwf hks hus hd hrun
    rw [substLW] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, substL_cut hwf hd hcut⟩
    · obtain ⟨nh, hv, _, hn⟩ := decodeL_inv hd
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hwf, Kept.Grows.refl _, by simpa [Level.subst] using lpLookupS_spec hwf hn hd hks hus⟩

/-- **`substLsW` computes `List.map (Level.subst Ks Us)`** on a decoded list of level handles. -/
theorem substLsW_spec {ks us : List Handle} {Ks : List Name} {Us : List Level} :
    ∀ (hs : List Handle) (Vs : List Level) (st : Store) (hs' : List Handle) (st' : Store),
    st.WF → NamesDec st ks Ks → st.decodeLList us = some Us → st.decodeLList hs = some Vs →
    substLsW ks us st hs = some (hs', st') →
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLList hs' = some (Vs.map (Level.subst Ks Us))
  | [], Vs, st, hs', st', hwf, _, _, hd, hrun => by
    simp only [decodeLList, Option.some.injEq] at hd
    subst hd
    simp only [substLsW, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Kept.Grows.refl _, rfl⟩
  | v :: vs, Vs, st, hs', st', hwf, hks, hus, hd, hrun => by
    simp only [decodeLList] at hd
    obtain ⟨V, Vs', hv, hvs, rfl⟩ := opt2_eq_some.1 hd
    simp only [substLsW] at hrun
    split at hrun
    · cases hrun
    · rename_i v' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hv'⟩ := substLW_spec V v st v' st₁ hwf hks hus hv hr₁
      split at hrun
      · cases hrun
      · rename_i vs' st₂ hr₂
        obtain ⟨hwf₂, hx₂, hvs'⟩ := substLsW_spec vs Vs' st₁ vs' st₂ hwf₁ (hks.ext hx₁.ext)
          (decodeLList_ext hx₁.ext hus) (decodeLList_ext hx₁.ext hvs) hr₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨hwf₂, hx₁.trans hx₂, ?_⟩
        simp only [decodeLList, List.map_cons]
        exact opt2_eq_some.2 ⟨_, _, decodeL_ext hx₂.ext hv', hvs', rfl⟩

/-- `List.map (Level.subst Ks Us)` is the identity on a parameter-free list. -/
theorem map_subst_eq_self {Ks : List Name} {Us : List Level} :
    ∀ {Vs : List Level}, Vs.any Level.hasParam = false → Vs.map (Level.subst Ks Us) = Vs
  | [], _ => rfl
  | V :: Vs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, Level.subst_eq_self h.1, map_subst_eq_self h.2]

/-- **`substLsNodeW` computes `List.map (Level.subst Ks Us)`** on a level-list node. -/
theorem substLsNodeW_spec {ks us : List Handle} {Ks : List Name} {Us : List Level}
    {ush : Handle} {Vs : List Level} {st : Store} {r : Handle} {st' : Store}
    (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hd : st.decodeLs ush = some Vs) (hrun : substLsNodeW st ks us ush = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeLs r = some (Vs.map (Level.subst Ks Us)) := by
  unfold substLsNodeW at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : Vs.any Level.hasParam = false := by
      rw [← hasLP_specLs hwf hd]; simpa using hcut
    exact ⟨hwf, Kept.Grows.refl _, by rw [map_subst_eq_self hp]; exact hd⟩
  · obtain ⟨hs, hv, _, hl⟩ := decodeLs_inv hd
    simp only [hv] at hrun
    split at hrun
    · cases hrun
    · rename_i hs' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hl'⟩ := substLsW_spec hs Vs st hs' st₁ hwf hks hus hl hr₁
      obtain ⟨hwf₂, hx₂, hd₂⟩ := grows_internLs hwf₁ hl' hrun
      exact ⟨hwf₂, hx₁.trans hx₂, hd₂⟩

/-! ## The expression walk -/

/-- The walk's invariant: a well-formed store, the substitution's handles decode, the memo is backed
(an entry `(k, _) ↦ r` says `r` decodes to the instantiation of `k`'s term). -/
structure LPInv (Ks : List Name) (Us : List Level) (ks us : List Handle) (s : WS) : Prop where
  wf : s.st.WF
  hks : NamesDec s.st ks Ks
  hus : s.st.decodeLList us = some Us
  memo : MemoOK (fun K _ => K.instantiateLevelParams Ks Us) s

theorem LPInv.ext {Ks : List Name} {Us : List Level} {ks us : List Handle} {s : WS}
    (hi : LPInv Ks Us ks us s) {st' : Store} (hwf : st'.WF) (hx : Ext s.st st') :
    LPInv Ks Us ks us { s with st := st' } :=
  ⟨hwf, hi.hks.ext hx, decodeLList_ext hx hi.hus, hi.memo.ext hx⟩

/-- The post of one walk step. -/
def LPPost (Ks : List Name) (Us : List Level) (ks us : List Handle) (s : WS) (E : Expr) (r : Handle)
    (s' : WS) : Prop :=
  LPInv Ks Us ks us s' ∧ Kept.Grows s.st s'.st ∧
    s'.st.decodeE r = some (E.instantiateLevelParams Ks Us)

/-- The memo step: a hit is backed; a miss records a backed answer. -/
theorem lp_withMemo {Ks : List Name} {Us : List Level} {ks us : List Handle}
    {useMemo : MemoPolicy} {h : Handle} {s : WS} {E : Expr}
    {descend : WS → Option (Handle × WS)} {r : Handle} {s' : WS}
    (hi : LPInv Ks Us ks us s) (hd : s.st.decodeE h = some E)
    (hdesc : ∀ r s', descend s = some (r, s') → LPPost Ks Us ks us s E r s')
    (hrun : withMemo useMemo h 0 s descend = some (r, s')) : LPPost Ks Us ks us s E r s' := by
  unfold withMemo at hrun
  by_cases hu : useMemo s.st h = true
  · rw [if_pos hu] at hrun
    cases hm : s.memo[(h, 0)]? with
    | some r₀ =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h 0 r₀ hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    | none =>
      simp only [hm] at hrun
      cases hq : descend s with
      | none => simp only [hq, reduceCtorEq] at hrun
      | some p =>
        obtain ⟨r₁, s₁⟩ := p
        simp only [hq, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨hi₁, hx₁, hv₁⟩ := hdesc r₁ s₁ hq
        exact ⟨⟨hi₁.wf, hi₁.hks, hi₁.hus, hi₁.memo.record (decodeE_ext hx₁.ext hd) hv₁⟩, hx₁, hv₁⟩
  · rw [if_neg hu] at hrun
    exact hdesc r s' hrun

/-- The enter step: the cutoff, else the walk. -/
theorem lp_enter {Ks : List Name} {Us : List Level} {ks us : List Handle}
    {useMemo : MemoPolicy} {c : Handle} {s : WS} {E : Expr} {r : Handle} {s' : WS}
    (hgo : ∀ r s', instLPGo useMemo ks us c s = some (r, s') → LPPost Ks Us ks us s E r s')
    (hi : LPInv Ks Us ks us s) (hd : s.st.decodeE c = some E)
    (hrun : instLPEnter useMemo ks us c s = some (r, s')) : LPPost Ks Us ks us s E r s' := by
  rw [instLPEnter] at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : E.hasLevelParam = false := by
      rw [← hasLP_spec hi.wf hd]; simpa using hcut
    exact ⟨hi, Kept.Grows.refl _, by rw [Expr.instantiateLevelParams_eq_self hp]; exact hd⟩
  · exact hgo r s' hrun

/-- The intern step at the end of a node. -/
theorem lp_intern {Ks : List Name} {Us : List Level} {ks us : List Handle} {s s₁ : WS} {v : NodeE}
    {r : Handle} {s' : WS} {X : Expr} (hi₁ : LPInv Ks Us ks us s₁) (hx : Kept.Grows s.st s₁.st)
    (hspec : ∀ st', s₁.st.internE v = some (r, st') →
      st'.WF ∧ Kept.Grows s₁.st st' ∧ st'.decodeE r = some X)
    (hrun : s₁.intern v = some (r, s')) :
    LPInv Ks Us ks us s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some X := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq hrun
  obtain ⟨hwf', hx', hd'⟩ := hspec st' hin
  exact ⟨hi₁.ext hwf' hx'.ext, hx.trans hx', hd'⟩

/-- **`instLPGo` computes `Expr.instantiateLevelParams`**, or gives up. -/
theorem instLPGo_spec {useMemo : MemoPolicy} {ks us : List Handle} {Ks : List Name}
    {Us : List Level} :
    ∀ (E : Expr) (h : Handle) (s : WS) (r : Handle) (s' : WS),
    LPInv Ks Us ks us s → s.st.decodeE h = some E → instLPGo useMemo ks us h s = some (r, s') →
    LPPost Ks Us ks us s E r s' := by
  intro E
  induction E with
  | bvar i =>
    intro h s r s' hi hd hrun
    have hv := decodeE_bvar_inv hd
    rw [instLPGo] at hrun
    simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
  | lit l =>
    intro h s r s' hi hd hrun
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      rw [instLPGo] at hrun
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
    | strVal x =>
      obtain ⟨sh, hv, _, _⟩ := decodeE_strLit_inv hd
      rw [instLPGo] at hrun
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
    | byteArrayVal b =>
      obtain ⟨w, hv, _, _, _⟩ := decodeE_byteLit_inv hd
      rw [instLPGo] at hrun
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
  | sort u =>
    intro h s r s' hi hd hrun
    obtain ⟨uh, hv, _, hu⟩ := decodeE_sort_inv hd
    rw [instLPGo] at hrun
    simp only [hv] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i u' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hu'⟩ := substLW_spec u uh s.st u' st₁ hi.wf hi.hks hi.hus hu hr₁
      exact lp_intern (hi.ext hwf₁ hx₁.ext) hx₁
        (fun st' hin => by simpa [Expr.instantiateLevelParams] using grows_mkSort hwf₁ hu' hin) hdesc
  | const n vs =>
    intro h s r s' hi hd hrun
    obtain ⟨nh, ush, hv, _, _, hn, hvs⟩ := decodeE_const_inv hd
    rw [instLPGo] at hrun
    simp only [hv] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i vs' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hvs'⟩ := substLsNodeW_spec hi.wf hi.hks hi.hus hvs hr₁
      exact lp_intern (hi.ext hwf₁ hx₁.ext) hx₁
        (fun st' hin => by
          simpa [Expr.instantiateLevelParams] using
            grows_mkConst hwf₁ (decodeN_ext hx₁.ext hn) hvs' hin)
        hdesc
  | fvar idx ety ih =>
    intro h s r s' hi hd hrun
    obtain ⟨i, ty, rfl, hv, hlt, hty⟩ := decodeE_fvar_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hlt] at hrun
    split at hrun
    case isFalse => cases hrun
    rename_i hlow
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enter (fun r₉ s₉ => ih ty s r₉ s₉ hi hty) hi hty hr₁
      exact lp_intern hi₁ hx₁
        (fun st' hin => by
          have h1 := grows_mkFVar hi₁.wf hty' hin
          rw [hx₁.ext.ctx, numIn_plain (h' := h) hlow] at h1
          simpa [Expr.instantiateLevelParams] using h1)
        hdesc
  | app F A ihf iha =>
    intro h s r s' hi hd hrun
    obtain ⟨f, a, hv, hlf, hla, hf, ha⟩ := decodeE_app_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hlf, dif_pos hla] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i f' s₁ hr₁
      obtain ⟨hi₁, hx₁, hf'⟩ := lp_enter (fun r₉ s₉ => ihf f s r₉ s₉ hi hf) hi hf hr₁
      split at hdesc
      · cases hdesc
      · rename_i a' s₂ hr₂
        obtain ⟨hi₂, hx₂, ha'⟩ :=
          lp_enter (fun r₉ s₉ => iha a s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext ha))
            hi₁ (decodeE_ext hx₁.ext ha) hr₂
        exact lp_intern hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkApp hi₂.wf (decodeE_ext hx₂.ext hf') ha' hin)
          hdesc
  | lam T B iht ihb =>
    intro h s r s' hi hd hrun
    obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_lam_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hlt, dif_pos hlb] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enter (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i b' s₂ hr₂
        obtain ⟨hi₂, hx₂, hb'⟩ :=
          lp_enter (fun r₉ s₉ => ihb b s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hb))
            hi₁ (decodeE_ext hx₁.ext hb) hr₂
        exact lp_intern hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkLam hi₂.wf (decodeE_ext hx₂.ext hty') hb' hin)
          hdesc
  | forallE T B iht ihb =>
    intro h s r s' hi hd hrun
    obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_forallE_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hlt, dif_pos hlb] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enter (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i b' s₂ hr₂
        obtain ⟨hi₂, hx₂, hb'⟩ :=
          lp_enter (fun r₉ s₉ => ihb b s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hb))
            hi₁ (decodeE_ext hx₁.ext hb) hr₂
        exact lp_intern hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkForallE hi₂.wf (decodeE_ext hx₂.ext hty') hb' hin)
          hdesc
  | letE T V B iht ihv ihb =>
    intro h s r s' hi hd hrun
    obtain ⟨ty, x, b, hv, hlt, hlx, hlb, hty, hx, hb⟩ := decodeE_letE_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hlt, dif_pos hlx, dif_pos hlb] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enter (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i x' s₂ hr₂
        obtain ⟨hi₂, hx₂, hx'⟩ :=
          lp_enter (fun r₉ s₉ => ihv x s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hx))
            hi₁ (decodeE_ext hx₁.ext hx) hr₂
        split at hdesc
        · cases hdesc
        · rename_i b' s₃ hr₃
          obtain ⟨hi₃, hx₃, hb'⟩ :=
            lp_enter (fun r₉ s₉ => ihb b s₂ r₉ s₉ hi₂ (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)))
              hi₂ (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)) hr₃
          exact lp_intern hi₃ ((hx₁.trans hx₂).trans hx₃)
            (fun st' hin => by
              simpa [Expr.instantiateLevelParams] using
                grows_mkLetE hi₃.wf (decodeE_ext hx₃.ext (decodeE_ext hx₂.ext hty'))
                  (decodeE_ext hx₃.ext hx') hb' hin)
            hdesc
  | proj sn i e ih =>
    intro h s r s' hi hd hrun
    obtain ⟨nh, eh, hv, _, hle, hn, he⟩ := decodeE_proj_inv hd
    rw [instLPGo] at hrun
    simp only [hv, dif_pos hle] at hrun
    refine lp_withMemo hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i e' s₁ hr₁
      obtain ⟨hi₁, hx₁, he'⟩ := lp_enter (fun r₉ s₉ => ih eh s r₉ s₉ hi he) hi he hr₁
      exact lp_intern hi₁ hx₁
        (fun st' hin => by
          simpa [Expr.instantiateLevelParams] using
            grows_mkProj hi₁.wf (decodeN_ext hx₁.ext hn) he' hin)
        hdesc

/-- **`instLPW` computes `Expr.instantiateLevelParams`** (the kernel form). -/
theorem instLPW_spec' {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF) (he : st.decodeE e = some E)
    (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiateLevelParams Ks Us) := by
  unfold instLPW at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : E.hasLevelParam = false := by
      rw [← hasLP_spec hwf he]; simpa using hcut
    exact ⟨hwf, Kept.Grows.refl _, by rw [Expr.instantiateLevelParams_eq_self hp]; exact he⟩
  · cases hq : instLPGo useMemo ks us e { st := st } with
    | none => simp only [hq, reduceCtorEq] at hrun
    | some p =>
      obtain ⟨r₀, w⟩ := p
      simp only [hq, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨hi, hx, hr⟩ := instLPGo_spec E e { st := st } r₀ w
        ⟨hwf, hks, hus, MemoOK.empty _ _⟩ he hq
      exact ⟨hi.wf, hx, hr⟩

theorem instLPW_spec {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF) (he : st.decodeE e = some E)
    (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) := by
  rw [Expr.instLevelParams_spec]
  exact instLPW_spec' hwf he hks hus hrun

/-- The same, with the names given by `mapM` (the environment's `levelParams` read). -/
theorem instLPW_spec_mapM {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : ks.mapM st.decodeN = some Ks)
    (hus : st.decodeLList us = some Us) (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  instLPW_spec hwf he (namesDec_of_mapM hks) hus hrun

/-- The same, with the levels given as a level-list NODE `ush` (a `const`'s level list). -/
theorem instLPW_spec_node {useMemo : MemoPolicy} {st st' : Store} {ks : List Handle}
    {ush e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} {us : List Handle}
    (hwf : st.WF) (he : st.decodeE e = some E) (hks : NamesDec st ks Ks)
    (hush : st.decodeLs ush = some Us) (hv : st.viewLs? ush = some us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) := by
  obtain ⟨hs, hv', _, hl⟩ := decodeLs_inv hush
  rw [hv] at hv'; cases hv'
  exact instLPW_spec hwf he hks hl hrun

theorem substLW_spec_ext {ks us : List Handle} {Ks : List Name} {Us : List Level} :
    ∀ (U : Level) (h : Handle) (st : Store) (r : Handle) (st' : Store),
    st.WF → NamesDec st ks Ks → st.decodeLList us = some Us → st.decodeL h = some U →
    substLW st ks us h = some (r, st') →
    st'.WF ∧ Ext st st' ∧ st'.decodeL r = some (U.subst Ks Us) :=
  fun U h st r st' hwf hks hus hd hrun =>
    have h3 := substLW_spec U h st r st' hwf hks hus hd hrun
    ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem substLsW_spec_ext {ks us : List Handle} {Ks : List Name} {Us : List Level} :
    ∀ (hs : List Handle) (Vs : List Level) (st : Store) (hs' : List Handle) (st' : Store),
    st.WF → NamesDec st ks Ks → st.decodeLList us = some Us → st.decodeLList hs = some Vs →
    substLsW ks us st hs = some (hs', st') →
    st'.WF ∧ Ext st st' ∧ st'.decodeLList hs' = some (Vs.map (Level.subst Ks Us)) :=
  fun hs Vs st hs' st' hwf hks hus hd hrun =>
    have h3 := substLsW_spec hs Vs st hs' st' hwf hks hus hd hrun
    ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem substLsNodeW_spec_ext {ks us : List Handle} {Ks : List Name} {Us : List Level}
    {ush : Handle} {Vs : List Level} {st : Store} {r : Handle} {st' : Store}
    (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hd : st.decodeLs ush = some Vs) (hrun : substLsNodeW st ks us ush = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs r = some (Vs.map (Level.subst Ks Us)) :=
  have h3 := substLsNodeW_spec hwf hks hus hd hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPGo_spec_ext {useMemo : MemoPolicy} {ks us : List Handle} {Ks : List Name}
    {Us : List Level} :
    ∀ (E : Expr) (h : Handle) (s : WS) (r : Handle) (s' : WS),
    LPInv Ks Us ks us s → s.st.decodeE h = some E → instLPGo useMemo ks us h s = some (r, s') →
    LPInv Ks Us ks us s' ∧ Ext s.st s'.st ∧
      s'.st.decodeE r = some (E.instantiateLevelParams Ks Us) :=
  fun E h s r s' hi hd hrun =>
    have h3 := instLPGo_spec E h s r s' hi hd hrun
    ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPW_spec'_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.instantiateLevelParams Ks Us) :=
  have h3 := instLPW_spec' hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPW_spec hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPW_spec_mapM_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : ks.mapM st.decodeN = some Ks)
    (hus : st.decodeLList us = some Us) (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPW_spec_mapM hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPW_spec_node_ext {useMemo : MemoPolicy} {st st' : Store} {ks : List Handle}
    {ush e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} {us : List Handle}
    (hwf : st.WF) (he : st.decodeE e = some E) (hks : NamesDec st ks Ks)
    (hush : st.decodeLs ush = some Us) (hv : st.viewLs? ush = some us)
    (hrun : instLPW useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPW_spec_node hwf he hks hush hv hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

end ConLecheX86.Link
