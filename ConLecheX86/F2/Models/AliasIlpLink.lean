module

public import ConLecheX86.F2.Models.AliasIlp
public import ConLecheX86.M3a.LevelInstLink

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Link

open ConLecheX86.Model.Store

/-! ## The identity cut -/

/-- Identity pairs on con-leche's side: every pair maps a name to its own parameter (up to the shorter list). -/
def LIdPairs : List Name → List Level → Prop
  | k :: ks, v :: vs => v = .param k ∧ LIdPairs ks vs
  | _, _ => True

theorem substGo_idPairs : ∀ {ks : List Name} {vs : List Level} (n : Name), LIdPairs ks vs →
    Level.subst.go ks vs n = .param n
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, v :: vs, n, h => by
    obtain ⟨hv, h⟩ := h
    subst hv
    show (if k = n then Level.param k else Level.subst.go ks vs n) = Level.param n
    by_cases hk : k = n
    · subst hk; simp
    · simp only [hk, ↓reduceIte]; exact substGo_idPairs n h

theorem subst_idPairs {ks : List Name} {vs : List Level} (h : LIdPairs ks vs) :
    ∀ l : Level, Level.subst ks vs l = l
  | .zero => rfl
  | .succ l => by rw [Level.subst, subst_idPairs h l]
  | .max l r => by rw [Level.subst, subst_idPairs h l, subst_idPairs h r]
  | .imax l r => by rw [Level.subst, subst_idPairs h l, subst_idPairs h r]
  | .param n => by rw [Level.subst, substGo_idPairs n h]

theorem map_subst_idPairs {ks : List Name} {vs : List Level} (h : LIdPairs ks vs) :
    ∀ us : List Level, us.map (Level.subst ks vs) = us
  | [] => rfl
  | u :: us => by rw [List.map_cons, subst_idPairs h u, map_subst_idPairs h us]

/-- **Con-leche's `Expr.instantiateLevelParams` at identity pairs is the identity.** -/
theorem instantiateLevelParams_idPairs {ks : List Name} {vs : List Level} (h : LIdPairs ks vs) :
    ∀ E : Expr, E.instantiateLevelParams ks vs = E := by
  intro E
  induction E with
  | bvar i => rfl
  | lit l => rfl
  | sort u => simp only [Expr.instantiateLevelParams, subst_idPairs h u]
  | const nm us => simp only [Expr.instantiateLevelParams, map_subst_idPairs h us]
  | fvar idx ty ih => simp only [Expr.instantiateLevelParams, ih]
  | app f a ihf iha => simp only [Expr.instantiateLevelParams, ihf, iha]
  | lam ty b iht ihb => simp only [Expr.instantiateLevelParams, iht, ihb]
  | forallE ty b iht ihb => simp only [Expr.instantiateLevelParams, iht, ihb]
  | letE ty v b iht ihv ihb => simp only [Expr.instantiateLevelParams, iht, ihv, ihb]
  | proj s i e ih => simp only [Expr.instantiateLevelParams, ih]

/-- The store's test gives con-leche's identity pairs on the decoded lists. -/
theorem lIdPairs_of_lpIdPairs {st : Store} :
    ∀ {ks us : List Handle} {Ks : List Name} {Us : List Level}, NamesDec st ks Ks →
    st.decodeLList us = some Us → lpIdPairs st ks us = true → LIdPairs Ks Us
  | [], _, [], _, _, _, _ => trivial
  | _ :: _, [], _ :: _, Us, _, hus, _ => by
    simp only [decodeLList, Option.some.injEq] at hus
    subst hus; trivial
  | k :: ks, u :: us, K :: Ks, Us, hks, hus, hid => by
    cases hks with
    | cons hk hks =>
      rw [decodeLList, opt2_eq_some] at hus
      obtain ⟨U, Us', hu, hus', rfl⟩ := hus
      simp only [lpIdPairs] at hid
      split at hid
      · rename_i n hv
        rw [Bool.and_eq_true, beq_iff_eq] at hid
        obtain ⟨rfl, hid⟩ := hid
        have hinv := decodeL_inv hu
        cases U with
        | param N =>
          obtain ⟨nh, hv', _, hn⟩ := hinv
          rw [hv] at hv'
          cases hv'
          rw [hk] at hn
          cases hn
          exact ⟨rfl, lIdPairs_of_lpIdPairs hks hus' hid⟩
        | zero => rw [hv] at hinv; cases hinv
        | succ _ => obtain ⟨_, hv', _⟩ := hinv; rw [hv] at hv'; cases hv'
        | max _ _ => obtain ⟨_, _, hv', _⟩ := hinv; rw [hv] at hv'; cases hv'
        | imax _ _ => obtain ⟨_, _, hv', _⟩ := hinv; rw [hv] at hv'; cases hv'
      · cases hid

/-! ## The walk over the table -/

/-- The table is BACKED: every slot `(k, r)` says that `k` decodes to some `K` and `r` to its instantiation. -/
def TabOK (Ks : List Name) (Us : List Level) (s : ILPS) : Prop :=
  ∀ i k r, s.tab i = some (k, r) →
    ∃ K, s.st.decodeE k = some K ∧ s.st.decodeE r = some (K.instantiateLevelParams Ks Us)

theorem TabOK.empty (Ks : List Name) (Us : List Level) (st : Store) : TabOK Ks Us { st := st } := by
  intro i k r h
  cases h

/-- The walk's invariant: a well-formed store, the substitution's handles decode, the table is backed. -/
structure LPInvT (Ks : List Name) (Us : List Level) (ks us : List Handle) (s : ILPS) : Prop where
  wf : s.st.WF
  hks : NamesDec s.st ks Ks
  hus : s.st.decodeLList us = some Us
  tab : TabOK Ks Us s

theorem LPInvT.ext {Ks : List Name} {Us : List Level} {ks us : List Handle} {s : ILPS}
    (hi : LPInvT Ks Us ks us s) {st' : Store} (hwf : st'.WF) (hx : Ext s.st st') :
    LPInvT Ks Us ks us { s with st := st' } := by
  refine ⟨hwf, hi.hks.ext hx, decodeLList_ext hx hi.hus, ?_⟩
  intro i k r h
  obtain ⟨K, hk, hr⟩ := hi.tab i k r h
  exact ⟨K, decodeE_ext hx hk, decodeE_ext hx hr⟩

/-- The write at the arm's end keeps the table backed, whatever the slot held. -/
theorem LPInvT.put {Ks : List Name} {Us : List Level} {ks us : List Handle} {s : ILPS}
    (hi : LPInvT Ks Us ks us s) {h r : Handle} {E : Expr} (hh : s.st.decodeE h = some E)
    (hr : s.st.decodeE r = some (E.instantiateLevelParams Ks Us)) :
    LPInvT Ks Us ks us (s.put h r) := by
  refine ⟨hi.wf, hi.hks, hi.hus, ?_⟩
  intro i k r' hl
  simp only [ILPS.put] at hl
  split at hl
  · cases hl
    exact ⟨E, hh, hr⟩
  · exact hi.tab i k r' hl

/-- The post of one walk step. -/
def LPPostT (Ks : List Name) (Us : List Level) (ks us : List Handle) (s : ILPS) (E : Expr) (r : Handle)
    (s' : ILPS) : Prop :=
  LPInvT Ks Us ks us s' ∧ Kept.Grows s.st s'.st ∧
    s'.st.decodeE r = some (E.instantiateLevelParams Ks Us)

/-- A hit of the probe is backed (the state is unchanged). -/
theorem lp_hitT {Ks : List Name} {Us : List Level} {ks us : List Handle} {h : Handle} {s : ILPS}
    {E : Expr} {r₀ r : Handle} {s' : ILPS}
    (hi : LPInvT Ks Us ks us s) (hd : s.st.decodeE h = some E) (hh : s.hit h = some r₀)
    (hrun : instLPGoT ks us h s = some (r, s')) : LPPostT Ks Us ks us s E r s' := by
  rw [instLPGoT, hh] at hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  unfold ILPS.hit at hh
  split at hh
  · rename_i k r₁ hslot
    split at hh
    · rename_i hk
      cases hh
      subst hk
      obtain ⟨K, hk, hr⟩ := hi.tab _ _ _ hslot
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · cases hh
  · cases hh

/-- The arm's end: an answer of the arm is backed, and recording it keeps the table backed. -/
theorem lp_outT {Ks : List Name} {Us : List Level} {ks us : List Handle} {h : Handle} {s : ILPS}
    {E : Expr} {X : Option (Handle × ILPS)} {r : Handle} {s' : ILPS}
    (hi : LPInvT Ks Us ks us s) (hd : s.st.decodeE h = some E)
    (hdesc : ∀ r s', X = some (r, s') → LPPostT Ks Us ks us s E r s')
    (hrun : ilpOut h X = some (r, s')) : LPPostT Ks Us ks us s E r s' := by
  cases hq : X with
  | none => rw [hq] at hrun; cases hrun
  | some p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hq] at hrun
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨hi₁, hx₁, hv₁⟩ := hdesc r₁ s₁ hq
    exact ⟨hi₁.put (decodeE_ext hx₁.ext hd) hv₁, hx₁, hv₁⟩

/-- The enter step: the cutoff, else the walk. -/
theorem lp_enterT {Ks : List Name} {Us : List Level} {ks us : List Handle}
    {c : Handle} {s : ILPS} {E : Expr} {r : Handle} {s' : ILPS}
    (hgo : ∀ r s', instLPGoT ks us c s = some (r, s') → LPPostT Ks Us ks us s E r s')
    (hi : LPInvT Ks Us ks us s) (hd : s.st.decodeE c = some E)
    (hrun : instLPEnterT ks us c s = some (r, s')) : LPPostT Ks Us ks us s E r s' := by
  rw [instLPEnterT] at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : E.hasLevelParam = false := by
      rw [← hasLP_spec hi.wf hd]; simpa using hcut
    exact ⟨hi, Kept.Grows.refl _, by rw [Expr.instantiateLevelParams_eq_self hp]; exact hd⟩
  · exact hgo r s' hrun

/-- `ILPS.intern` is the store's intern with the table untouched. -/
theorem ILPS.intern_eq {s : ILPS} {v : NodeE} {r : Handle} {s' : ILPS} (hi : s.intern v = some (r, s')) :
    ∃ st', s.st.internE v = some (r, st') ∧ s' = { s with st := st' } := by
  unfold ILPS.intern at hi
  split at hi
  · rename_i h st' heq
    cases hi
    exact ⟨st', heq, rfl⟩
  · cases hi

/-- The intern step at the end of a node. -/
theorem lp_internT {Ks : List Name} {Us : List Level} {ks us : List Handle} {s s₁ : ILPS} {v : NodeE}
    {r : Handle} {s' : ILPS} {X : Expr} (hi₁ : LPInvT Ks Us ks us s₁) (hx : Kept.Grows s.st s₁.st)
    (hspec : ∀ st', s₁.st.internE v = some (r, st') →
      st'.WF ∧ Kept.Grows s₁.st st' ∧ st'.decodeE r = some X)
    (hrun : s₁.intern v = some (r, s')) :
    LPInvT Ks Us ks us s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some X := by
  obtain ⟨st', hin, rfl⟩ := ILPS.intern_eq hrun
  obtain ⟨hwf', hx', hd'⟩ := hspec st' hin
  exact ⟨hi₁.ext hwf' hx'.ext, hx.trans hx', hd'⟩

/-- **`instLPGoT` computes `Expr.instantiateLevelParams`**, or gives up. -/
theorem instLPGoT_spec {ks us : List Handle} {Ks : List Name}
    {Us : List Level} :
    ∀ (E : Expr) (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS),
    LPInvT Ks Us ks us s → s.st.decodeE h = some E → instLPGoT ks us h s = some (r, s') →
    LPPostT Ks Us ks us s E r s' := by
  intro E
  induction E with
  | bvar i =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    have hv := decodeE_bvar_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
  | lit l =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      rw [instLPGoT] at hrun
      simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
    | strVal x =>
      obtain ⟨sh, hv, _, _⟩ := decodeE_strLit_inv hd
      rw [instLPGoT] at hrun
      simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
    | byteArrayVal b =>
      obtain ⟨w, hv, _, _, _⟩ := decodeE_byteLit_inv hd
      rw [instLPGoT] at hrun
      simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hi, Kept.Grows.refl _, by simpa [Expr.instantiateLevelParams] using hd⟩
  | sort u =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨uh, hv, _, hu⟩ := decodeE_sort_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i u' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hu'⟩ := substLW_spec u uh s.st u' st₁ hi.wf hi.hks hi.hus hu hr₁
      exact lp_internT (hi.ext hwf₁ hx₁.ext) hx₁
        (fun st' hin => by simpa [Expr.instantiateLevelParams] using grows_mkSort hwf₁ hu' hin) hdesc
  | const n vs =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨nh, ush, hv, _, _, hn, hvs⟩ := decodeE_const_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i vs' st₁ hr₁
      obtain ⟨hwf₁, hx₁, hvs'⟩ := substLsNodeWMk_spec hi.wf hi.hks hi.hus hvs hr₁
      exact lp_internT (hi.ext hwf₁ hx₁.ext) hx₁
        (fun st' hin => by
          simpa [Expr.instantiateLevelParams] using
            grows_mkConst hwf₁ (decodeN_ext hx₁.ext hn) hvs' hin)
        hdesc
  | fvar idx ety ih =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨i, ty, rfl, hv, hlt, hty⟩ := decodeE_fvar_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hlt] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enterT (fun r₉ s₉ => ih ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      case isFalse => cases hdesc
      rename_i hlow
      exact lp_internT hi₁ hx₁
        (fun st' hin => by
          have h1 := grows_mkFVar hi₁.wf hty' hin
          rw [hx₁.ext.ctx, numIn_plain (h' := h) hlow] at h1
          simpa [Expr.instantiateLevelParams] using h1)
        hdesc
  | app F A ihf iha =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨f, a, hv, hlf, hla, hf, ha⟩ := decodeE_app_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hlf, dif_pos hla] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i f' s₁ hr₁
      obtain ⟨hi₁, hx₁, hf'⟩ := lp_enterT (fun r₉ s₉ => ihf f s r₉ s₉ hi hf) hi hf hr₁
      split at hdesc
      · cases hdesc
      · rename_i a' s₂ hr₂
        obtain ⟨hi₂, hx₂, ha'⟩ :=
          lp_enterT (fun r₉ s₉ => iha a s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext ha))
            hi₁ (decodeE_ext hx₁.ext ha) hr₂
        exact lp_internT hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkApp hi₂.wf (decodeE_ext hx₂.ext hf') ha' hin)
          hdesc
  | lam T B iht ihb =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_lam_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hlt, dif_pos hlb] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enterT (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i b' s₂ hr₂
        obtain ⟨hi₂, hx₂, hb'⟩ :=
          lp_enterT (fun r₉ s₉ => ihb b s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hb))
            hi₁ (decodeE_ext hx₁.ext hb) hr₂
        exact lp_internT hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkLam hi₂.wf (decodeE_ext hx₂.ext hty') hb' hin)
          hdesc
  | forallE T B iht ihb =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_forallE_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hlt, dif_pos hlb] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enterT (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i b' s₂ hr₂
        obtain ⟨hi₂, hx₂, hb'⟩ :=
          lp_enterT (fun r₉ s₉ => ihb b s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hb))
            hi₁ (decodeE_ext hx₁.ext hb) hr₂
        exact lp_internT hi₂ (hx₁.trans hx₂)
          (fun st' hin => by
            simpa [Expr.instantiateLevelParams] using
              grows_mkForallE hi₂.wf (decodeE_ext hx₂.ext hty') hb' hin)
          hdesc
  | letE T V B iht ihv ihb =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨ty, x, b, hv, hlt, hlx, hlb, hty, hx, hb⟩ := decodeE_letE_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hlt, dif_pos hlx, dif_pos hlb] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, hty'⟩ := lp_enterT (fun r₉ s₉ => iht ty s r₉ s₉ hi hty) hi hty hr₁
      split at hdesc
      · cases hdesc
      · rename_i x' s₂ hr₂
        obtain ⟨hi₂, hx₂, hx'⟩ :=
          lp_enterT (fun r₉ s₉ => ihv x s₁ r₉ s₉ hi₁ (decodeE_ext hx₁.ext hx))
            hi₁ (decodeE_ext hx₁.ext hx) hr₂
        split at hdesc
        · cases hdesc
        · rename_i b' s₃ hr₃
          obtain ⟨hi₃, hx₃, hb'⟩ :=
            lp_enterT (fun r₉ s₉ => ihb b s₂ r₉ s₉ hi₂ (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)))
              hi₂ (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)) hr₃
          exact lp_internT hi₃ ((hx₁.trans hx₂).trans hx₃)
            (fun st' hin => by
              simpa [Expr.instantiateLevelParams] using
                grows_mkLetE hi₃.wf (decodeE_ext hx₃.ext (decodeE_ext hx₂.ext hty'))
                  (decodeE_ext hx₃.ext hx') hb' hin)
            hdesc
  | proj sn i e ih =>
    intro h s r s' hi hd hrun
    cases hh : s.hit h
    case some r₀ => exact lp_hitT hi hd hh hrun
    obtain ⟨nh, eh, hv, _, hle, hn, he⟩ := decodeE_proj_inv hd
    rw [instLPGoT] at hrun
    simp only [hh, hv, dif_pos hle] at hrun
    refine lp_outT hi hd ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i e' s₁ hr₁
      obtain ⟨hi₁, hx₁, he'⟩ := lp_enterT (fun r₉ s₉ => ih eh s r₉ s₉ hi he) hi he hr₁
      exact lp_internT hi₁ hx₁
        (fun st' hin => by
          simpa [Expr.instantiateLevelParams] using
            grows_mkProj hi₁.wf (decodeN_ext hx₁.ext hn) he' hin)
        hdesc

/-! ## The entry -/

/-- **`instLPWT` computes `Expr.instantiateLevelParams`** (the kernel form): twin of `instLPW_spec'`. -/
theorem instLPWT_spec' {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF) (he : st.decodeE e = some E)
    (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiateLevelParams Ks Us) := by
  unfold instLPWT at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    have hp : E.hasLevelParam = false := by
      rw [← hasLP_spec hwf he]; simpa using hcut
    exact ⟨hwf, Kept.Grows.refl _, by rw [Expr.instantiateLevelParams_eq_self hp]; exact he⟩
  · split at hrun
    · rename_i hid
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by
        rw [instantiateLevelParams_idPairs (lIdPairs_of_lpIdPairs hks hus hid)]; exact he⟩
    · cases hq : instLPGoT ks us e { st := st } with
      | none => simp only [hq, reduceCtorEq] at hrun
      | some p =>
        obtain ⟨r₀, w⟩ := p
        simp only [hq, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨hi, hx, hr⟩ := instLPGoT_spec E e { st := st } r₀ w
          ⟨hwf, hks, hus, TabOK.empty _ _ _⟩ he hq
        exact ⟨hi.wf, hx, hr⟩

theorem instLPWT_spec {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF) (he : st.decodeE e = some E)
    (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) := by
  rw [Expr.instLevelParams_spec]
  exact instLPWT_spec' hwf he hks hus hrun

/-- Twin of `instLPW_spec_mapM`. -/
theorem instLPWT_spec_mapM {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : ks.mapM st.decodeN = some Ks)
    (hus : st.decodeLList us = some Us) (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  instLPWT_spec hwf he (namesDec_of_mapM hks) hus hrun

/-- Twin of `instLPW_spec_node`. -/
theorem instLPWT_spec_node {useMemo : MemoPolicy} {st st' : Store} {ks : List Handle}
    {ush e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} {us : List Handle}
    (hwf : st.WF) (he : st.decodeE e = some E) (hks : NamesDec st ks Ks)
    (hush : st.decodeLs ush = some Us) (hv : st.viewLs? ush = some us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) := by
  obtain ⟨hs, hv', _, hl⟩ := decodeLs_inv hush
  rw [hv] at hv'; cases hv'
  exact instLPWT_spec hwf he hks hl hrun

theorem instLPGoT_spec_ext {ks us : List Handle} {Ks : List Name} {Us : List Level} :
    ∀ (E : Expr) (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS),
    LPInvT Ks Us ks us s → s.st.decodeE h = some E → instLPGoT ks us h s = some (r, s') →
    LPInvT Ks Us ks us s' ∧ Ext s.st s'.st ∧
      s'.st.decodeE r = some (E.instantiateLevelParams Ks Us) :=
  fun E h s r s' hi hd hrun =>
    have h3 := instLPGoT_spec E h s r s' hi hd hrun
    ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPWT_spec'_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.instantiateLevelParams Ks Us) :=
  have h3 := instLPWT_spec' hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPWT_spec_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPWT_spec hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPWT_spec_mapM_ext {useMemo : MemoPolicy} {st st' : Store} {ks us : List Handle}
    {e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hks : ks.mapM st.decodeN = some Ks)
    (hus : st.decodeLList us = some Us) (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPWT_spec_mapM hwf he hks hus hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instLPWT_spec_node_ext {useMemo : MemoPolicy} {st st' : Store} {ks : List Handle}
    {ush e r : Handle} {Ks : List Name} {Us : List Level} {E : Expr} {us : List Handle}
    (hwf : st.WF) (he : st.decodeE e = some E) (hks : NamesDec st ks Ks)
    (hush : st.decodeLs ush = some Us) (hv : st.viewLs? ush = some us)
    (hrun : instLPWT useMemo st ks us e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instLevelParams Ks Us E) :=
  have h3 := instLPWT_spec_node hwf he hks hush hv hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

end ConLecheX86.Link
