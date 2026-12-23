-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.Abstract
public import ConLecheX86.M3a.WalkLinkB
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- No side property for the abstraction walks. -/
abbrev QT : Store → Prop := fun _ => True

/-- The header's fvar cutoff is sound: a cut term has no fvar. -/
theorem fvCut_hasFvar {st : Store} (hwf : st.WF) {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) (hc : fvCut st h = true) : E.hasFvar = false := by
  simp only [fvCut, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  rw [← hasFV_spec hwf hd]; exact hc

theorem fvarRange_le_of_fvr8R {e : Expr} (h : fvr8R e = false) : e.fvarRange ≤ 8 := by
  induction e with
  | lit l => cases l <;> simp [Expr.fvarRange]
  | _ => simp_all [fvr8R, Expr.fvarRange] <;> omega

theorem fvrOf_range {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E)
    (hc : fvrOf st h = false) : E.fvarRange ≤ 8 := by
  unfold fvrOf at hc
  simp only [hd] at hc
  exact fvarRange_le_of_fvr8R hc

theorem absCut_range {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat}
    (hd : st.decodeE h = some E) (hc : absCut st d h = true) : E.fvarB ≤ d := by
  rw [Expr.fvarB_eq]
  unfold absCut at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Expr.hasFvar_eq_false_iff.mp (fvCut_hasFvar hwf hd h1)]
    exact Nat.zero_le _
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    have hr := fvrOf_range hd h2.2
    omega

/-! ## `abstract1` -/

/-- The spec of the `abstract1` walk at cursor `k` (`d` fixed). -/
abbrev SAbs1 (d : Nat) : Expr → Nat → Expr := fun K k => K.abstract1 d k

/-- con-leche's `abstract1` leaves an fvar-free term unchanged. -/
theorem abstract1_cut {E : Expr} {d k : Nat} (h : E.hasFvar = false) : E.abstract1 d k = E := by
  rw [← Expr.abstract1P_spec]
  exact Expr.abstract1P_cut (by rw [Expr.fvarB_eq, Expr.hasFvar_eq_false_iff.mp h]; exact Nat.zero_le _)

theorem absCut_abstract1 {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d k : Nat}
    (hd : st.decodeE h = some E) (hc : absCut st d h = true) : E.abstract1 d k = E := by
  rw [← Expr.abstract1P_spec]
  exact Expr.abstract1P_cut (absCut_range hwf hd hc)

/-- **`abs1Go` computes `Expr.abstract1`**, or gives up. -/
theorem abs1Go_spec {useMemo : MemoPolicy} {d : Nat} :
    ∀ h : Handle, WalkStepOK (SAbs1 d) QT (abs1Go useMemo d) h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → WalkStepOK (SAbs1 d) QT (abs1Enter useMemo d) x := by
    intro x hx c s X r s' hi hd hrun
    rw [abs1Enter] at hrun
    exact walk_enter_ok (S := SAbs1 d) (Q := QT) (cut := fun st x _ => absCut st d x)
      (fun _ _ _ _ hwf hd hc => absCut_abstract1 hwf hd hc) (ih x hx) c s X r s' hi hd hrun
  intro c s E r s' hi hd hrun
  rw [abs1Go] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
  | fvar idx T =>
    obtain ⟨ty, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    split at hrun
    · rename_i heq
      exact WalkRes.cast (by simp [Expr.abstract1, heq]) (walk_intern_bvar walkMono_true hi hrun)
    · rename_i hne
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstract1, hne]) (WalkRes.refl hi hd)
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
  | const n us =>
    obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstract1]) (WalkRes.refl hi hd)
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstract1])
      (walk_desc_app walkMono_true (henter f hfl) (henter a hal) hi hf ha hq)) hrun
  | lam T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstract1])
        (walk_desc_lam walkMono_true (henter t htl) (henter b hbl) hi ht hb hq)) hrun
    · cases hrun
  | forallE T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstract1])
        (walk_desc_forallE walkMono_true (henter t htl) (henter b hbl) hi ht hb hq)) hrun
    · cases hrun
  | letE T X B =>
    obtain ⟨t, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstract1])
        (walk_desc_letE walkMono_true (henter t htl) (henter x hxl) (henter b hbl) hi ht hx hb hq)) hrun
    · cases hrun
  | proj N i P =>
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstract1])
      (walk_desc_proj walkMono_true (henter eh hel) hi hn he hq)) hrun

theorem abs1W_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr} {d k : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (hrun : abs1W useMemo st e d k = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.abstract1 d k) := by
  unfold abs1W at hrun
  split at hrun
  · rename_i hc
    cases hrun
    rw [absCut_abstract1 hwf he hc]
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · cases hq : abs1Go useMemo d e k { st := st } with
    | none => rw [hq] at hrun; cases hrun
    | some p =>
      obtain ⟨r₀, w⟩ := p
      rw [hq] at hrun
      cases hrun
      obtain ⟨hi, hx, hr⟩ := abs1Go_spec e k { st := st } E _ _ (HWalkInv.empty hwf trivial) he hq
      exact ⟨hi.wf, hx, hr⟩
  · cases hrun

/-! ## `abstractRange` -/

/-- The spec of the `abstractRange` walk at cursor `c` (`d`, `k` fixed). -/
abbrev SAbsR (d k : Nat) : Expr → Nat → Expr := fun K c => K.abstractRange d k c

/-- An empty range abstracts nothing (con-leche's `abstractRange_zero`, proof text repeated). -/
theorem abstractRange_zero' : ∀ (e : Expr) (d c : Nat), e.abstractRange d 0 c = e := by
  intro e
  induction e <;> intro d c <;> simp_all [Expr.abstractRange] <;> omega

/-- con-leche's `abstractRange` leaves an fvar-free term unchanged. -/
theorem abstractRange_cut {E : Expr} {d k c : Nat} (h : E.hasFvar = false) :
    E.abstractRange d k c = E := by
  rw [← Expr.abstractRangeP_spec]
  exact Expr.abstractRangeP_cut
    (by rw [Expr.fvarB_eq, Expr.hasFvar_eq_false_iff.mp h]; exact Nat.zero_le _)

theorem absCut_abstractRange {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d k c : Nat}
    (hd : st.decodeE h = some E) (hc : absCut st d h = true) : E.abstractRange d k c = E := by
  rw [← Expr.abstractRangeP_spec]
  exact Expr.abstractRangeP_cut (absCut_range hwf hd hc)

/-- **`absRangeGo` computes `Expr.abstractRange`**, or gives up. -/
theorem absRangeGo_spec {useMemo : MemoPolicy} {d k : Nat} :
    ∀ h : Handle, WalkStepOK (SAbsR d k) QT (absRangeGo useMemo d k) h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → WalkStepOK (SAbsR d k) QT (absRangeEnter useMemo d k) x := by
    intro x hx c s X r s' hi hd hrun
    rw [absRangeEnter] at hrun
    exact walk_enter_ok (S := SAbsR d k) (Q := QT) (cut := fun st x _ => absCut st d x)
      (fun _ _ _ _ hwf hd hc => absCut_abstractRange hwf hd hc) (ih x hx) c s X r s' hi hd hrun
  intro c s E r s' hi hd hrun
  rw [absRangeGo] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
  | fvar idx T =>
    obtain ⟨ty, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    split at hrun
    · rename_i heq
      exact WalkRes.cast (by simp [Expr.abstractRange, heq]) (walk_intern_bvar walkMono_true hi hrun)
    · rename_i hne
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstractRange, hne]) (WalkRes.refl hi hd)
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
  | const n us =>
    obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.abstractRange]) (WalkRes.refl hi hd)
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstractRange])
      (walk_desc_app walkMono_true (henter f hfl) (henter a hal) hi hf ha hq)) hrun
  | lam T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstractRange])
        (walk_desc_lam walkMono_true (henter t htl) (henter b hbl) hi ht hb hq)) hrun
    · cases hrun
  | forallE T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstractRange])
        (walk_desc_forallE walkMono_true (henter t htl) (henter b hbl) hi ht hb hq)) hrun
    · cases hrun
  | letE T X B =>
    obtain ⟨t, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    split at hrun
    · exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstractRange])
        (walk_desc_letE walkMono_true (henter t htl) (henter x hxl) (henter b hbl) hi ht hx hb hq)) hrun
    · cases hrun
  | proj N i P =>
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.abstractRange])
      (walk_desc_proj walkMono_true (henter eh hel) hi hn he hq)) hrun

theorem absRangeW_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {d k c : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hrun : absRangeW useMemo st e d k c = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.abstractRange d k c) := by
  unfold absRangeW at hrun
  split at hrun
  · rename_i hk
    cases hrun
    subst hk
    rw [abstractRange_zero']
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · rename_i hc
    cases hrun
    rw [absCut_abstractRange hwf he hc]
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · cases hq : absRangeGo useMemo d k e c { st := st } with
    | none => rw [hq] at hrun; cases hrun
    | some p =>
      obtain ⟨r₀, w⟩ := p
      rw [hq] at hrun
      cases hrun
      obtain ⟨hi, hx, hr⟩ := absRangeGo_spec e c { st := st } E _ _ (HWalkInv.empty hwf trivial) he hq
      exact ⟨hi.wf, hx, hr⟩
  · cases hrun

/-! ## The old post (`Ext`), as corollaries -/

theorem abs1W_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {d k : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hrun : abs1W useMemo st e d k = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.abstract1 d k) :=
  have h := abs1W_spec hwf he hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

theorem absRangeW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {d k c : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hrun : absRangeW useMemo st e d k c = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.abstractRange d k c) :=
  have h := absRangeW_spec hwf he hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

end ConLecheX86.Link
