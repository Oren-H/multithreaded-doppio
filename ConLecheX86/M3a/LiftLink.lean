-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.Lift
public import ConLecheX86.M3a.WalkLinkB
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- No side property for the lift walk. -/
abbrev QL : Store → Prop := fun _ => True

/-! ## `liftLooseBVars` -/

/-- The spec of the lift walk at cursor `c` (`amount` fixed). -/
abbrev SLift (amount : Nat) : Expr → Nat → Expr := fun K c => Expr.liftLooseBVars amount c K

/-- con-leche's `liftLooseBVars` leaves a term with no loose bvar at or above the cursor unchanged. -/
theorem liftLooseBVars_cut {E : Expr} {amount c : Nat} (h : E.bvarB ≤ c) :
    Expr.liftLooseBVars amount c E = E := by
  rw [← Expr.liftLooseBVarsP_spec]
  exact Expr.liftLooseBVarsP_cut h

theorem walk_body_ok {S : Expr → Nat → Expr} {Q : Store → Prop} {enter : Handle → Nat → WS → Option (Handle × WS)}
    (hcut : ∀ (X : Expr) (c : Nat), X.bvarB ≤ c → S X c = X) {x : Handle} (he : WalkStepOK S Q enter x) :
    WalkStepOK S Q (fun x c s => if c ≤ satLbr then enter x c s else some (x, s)) x := by
  intro c s X r s' hi hd hrun
  simp only at hrun
  split at hrun
  · exact he c s X r s' hi hd hrun
  · rename_i hc
    cases hrun
    have hb := decodeE_bvarBound_le hi.wf hd
    rw [hcut X c (by rw [Expr.bvarB_eq]; omega)]
    exact WalkRes.refl hi hd

/-- **`liftGo` computes `Expr.liftLooseBVars`**, or gives up. -/
theorem liftGo_spec {useMemo : MemoPolicy} {amount : Nat} :
    ∀ h : Handle, WalkStepOK (SLift amount) QL (liftGo useMemo amount) h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → WalkStepOK (SLift amount) QL (liftEnter useMemo amount) x := by
    intro x hx c s X r s' hi hd hrun
    rw [liftEnter] at hrun
    exact walk_enter_ok (S := SLift amount) (Q := QL) (cut := fun st x c => lbrCut st x c)
      (fun _ _ _ _ hwf hd hc => liftLooseBVars_cut (lbrCut_bvarB hwf hd hc)) (ih x hx)
      c s X r s' hi hd hrun
  have hbody := fun x hx => walk_body_ok (S := SLift amount) (fun _ _ h => liftLooseBVars_cut h) (henter x hx)
  intro c s E r s' hi hd hrun
  rw [liftGo] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    split at hrun
    · rename_i heq
      exact WalkRes.cast (by simp [Expr.liftLooseBVars, heq]) (walk_intern_bvar walkMono_true hi hrun)
    · rename_i hne
      cases hrun
      exact WalkRes.cast (by simp [Expr.liftLooseBVars, hne]) (WalkRes.refl hi hd)
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
  | const n us =>
    obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.liftLooseBVars]) (WalkRes.refl hi hd)
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.liftLooseBVars])
      (walk_desc_app walkMono_true (henter f hfl) (henter a hal) hi hf ha hq)) hrun
  | lam T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.liftLooseBVars])
      (walk_desc_lam walkMono_true (henter t htl) (hbody b hbl) hi ht hb hq)) hrun
  | forallE T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.liftLooseBVars])
      (walk_desc_forallE walkMono_true (henter t htl) (hbody b hbl) hi ht hb hq)) hrun
  | letE T X B =>
    obtain ⟨t, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.liftLooseBVars])
      (walk_desc_letE walkMono_true (henter t htl) (henter x hxl) (hbody b hbl) hi ht hx hb hq)) hrun
  | proj N i P =>
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.liftLooseBVars])
      (walk_desc_proj walkMono_true (henter eh hel) hi hn he hq)) hrun

theorem liftLooseBVars_zero_amount : ∀ (e : Expr) (c : Nat), e.liftLooseBVars 0 c = e := by
  intro e
  induction e with
  | bvar i =>
    intro c
    simp only [Expr.liftLooseBVars]
    split <;> simp
  | _ => intro c; simp_all [Expr.liftLooseBVars]

theorem liftLBW_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {amount c : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hrun : liftLBW useMemo st amount e c = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.liftLooseBVars amount c E) := by
  unfold liftLBW at hrun
  split at hrun
  · rename_i h0
    cases hrun
    subst h0
    rw [liftLooseBVars_zero_amount]
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · rename_i hc
    cases hrun
    rw [liftLooseBVars_cut (lbrCut_bvarB hwf he hc)]
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · cases hq : liftGo useMemo amount e c { st := st } with
    | none => rw [hq] at hrun; cases hrun
    | some p =>
      obtain ⟨r₀, w⟩ := p
      rw [hq] at hrun
      cases hrun
      obtain ⟨hi, hx, hr⟩ := liftGo_spec e c { st := st } E _ _ (HWalkInv.empty hwf trivial) he hq
      exact ⟨hi.wf, hx, hr⟩
  · cases hrun

/-! ## `instantiateLift` -/

/-- The values decode: handle `vs[i]` decodes to `Vs[i]` (innermost first), same length. -/
def ValsDec (st : Store) (vs : Array Handle) (Vs : List Expr) : Prop :=
  vs.size = Vs.length ∧
    ∀ (i : Nat) (h₁ : i < vs.size) (h₂ : i < Vs.length), st.decodeE vs[i] = some Vs[i]

theorem ValsDec.mono {vs : Array Handle} {Vs : List Expr} : WalkMono (fun st => ValsDec st vs Vs) := by
  intro st st' h hx
  exact ⟨h.1, fun i h₁ h₂ => decodeE_ext hx (h.2 i h₁ h₂)⟩

/-- The side property of the `instantiateLift` walk: the values decode. -/
abbrev QV (vs : Array Handle) (Vs : List Expr) : Store → Prop := fun st => ValsDec st vs Vs

/-- The spec of the `instantiateLift` walk at cursor `d` (the values fixed). -/
abbrev SInstL (Vs : List Expr) : Expr → Nat → Expr := fun K d => K.instantiateLift Vs d

/-- con-leche's `instantiateLift` leaves a term with no loose bvar at or above the cursor unchanged. -/
theorem instantiateLift_cut {E : Expr} {Vs : List Expr} {d : Nat} (h : E.bvarB ≤ d) :
    E.instantiateLift Vs d = E :=
  Expr.instantiateLift_of_bvarBound_le Vs E d (by rw [← Expr.bvarB_eq]; exact h)

/-- **`instLiftGo` computes `Expr.instantiateLift`**, or gives up. -/
theorem instLiftGo_spec {useMemo : MemoPolicy} {vs : Array Handle} {Vs : List Expr} :
    ∀ h : Handle, WalkStepOK (SInstL Vs) (QV vs Vs) (instLiftGo useMemo vs) h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → WalkStepOK (SInstL Vs) (QV vs Vs) (instLiftEnter useMemo vs) x := by
    intro x hx c s X r s' hi hd hrun
    rw [instLiftEnter] at hrun
    exact walk_enter_ok (S := SInstL Vs) (Q := QV vs Vs) (cut := fun st x c => lbrCut st x c)
      (fun _ _ _ _ hwf hd hc => instantiateLift_cut (lbrCut_bvarB hwf hd hc)) (ih x hx)
      c s X r s' hi hd hrun
  have hbody := fun x hx => walk_body_ok (S := SInstL Vs) (fun _ _ h => instantiateLift_cut h) (henter x hx)
  intro c s E r s' hi hd hrun
  rw [instLiftGo] at hrun
  cases E with
  | bvar j =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    have hsz : vs.size = Vs.length := hi.q.1
    split at hrun
    · rename_i hjd
      cases hrun
      exact WalkRes.cast (by simp [Expr.instantiateLift, hjd]) (WalkRes.refl hi hd)
    · rename_i hjd
      split at hrun
      · rename_i hj
        have hj' : j - c < Vs.length := hsz ▸ hj
        split at hrun
        · cases hrun
        · rename_i r₀ st₀ hq
          cases hrun
          obtain ⟨hwf', hx, hr⟩ := liftLBW_spec hi.wf (hi.q.2 (j - c) hj hj') hq
          exact WalkRes.cast (by simp [Expr.instantiateLift, hjd, hj'])
            ⟨hi.ext ValsDec.mono hwf' hx.ext, hx, hr⟩
      · rename_i hj
        have hj' : ¬ j - c < Vs.length := hsz ▸ hj
        exact WalkRes.cast (by simp [Expr.instantiateLift, hjd, hj', hsz])
          (walk_intern_bvar ValsDec.mono hi hrun)
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
  | const n us =>
    obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact WalkRes.cast (by simp [Expr.instantiateLift]) (WalkRes.refl hi hd)
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.instantiateLift])
      (walk_desc_app ValsDec.mono (henter f hfl) (henter a hal) hi hf ha hq)) hrun
  | lam T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.instantiateLift])
      (walk_desc_lam ValsDec.mono (henter t htl) (hbody b hbl) hi ht hb hq)) hrun
  | forallE T B =>
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.instantiateLift])
      (walk_desc_forallE ValsDec.mono (henter t htl) (hbody b hbl) hi ht hb hq)) hrun
  | letE T X B =>
    obtain ⟨t, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.instantiateLift])
      (walk_desc_letE ValsDec.mono (henter t htl) (henter x hxl) (hbody b hbl) hi ht hx hb hq)) hrun
  | proj N i P =>
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    exact walk_withMemo hi hd (fun r s' hq => WalkRes.cast (by simp [Expr.instantiateLift])
      (walk_desc_proj ValsDec.mono (henter eh hel) hi hn he hq)) hrun

theorem instLiftW_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {vs : Array Handle}
    {E : Expr} {Vs : List Expr} {d : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hvs : ValsDec st vs Vs) (hrun : instLiftW useMemo st e vs d = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiateLift Vs d) := by
  unfold instLiftW at hrun
  split at hrun
  · rename_i hc
    cases hrun
    rw [instantiateLift_cut (lbrCut_bvarB hwf he hc)]
    exact ⟨hwf, Kept.Grows.refl _, he⟩
  split at hrun
  · cases hq : instLiftGo useMemo vs e d { st := st } with
    | none => rw [hq] at hrun; cases hrun
    | some p =>
      obtain ⟨r₀, w⟩ := p
      rw [hq] at hrun
      cases hrun
      obtain ⟨hi, hx, hr⟩ :=
        instLiftGo_spec (Vs := Vs) e d { st := st } E _ _ (HWalkInv.empty hwf hvs) he hq
      exact ⟨hi.wf, hx, hr⟩
  · cases hrun

/-! ## The old post (`Ext`), as corollaries -/

theorem liftLBW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {amount c : Nat} (hwf : st.WF) (he : st.decodeE e = some E)
    (hrun : liftLBW useMemo st amount e c = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.liftLooseBVars amount c E) :=
  have h := liftLBW_spec hwf he hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

theorem instLiftW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle}
    {vs : Array Handle} {E : Expr} {Vs : List Expr} {d : Nat} (hwf : st.WF)
    (he : st.decodeE e = some E) (hvs : ValsDec st vs Vs)
    (hrun : instLiftW useMemo st e vs d = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (E.instantiateLift Vs d) :=
  have h := instLiftW_spec hwf he hvs hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

end ConLecheX86.Link
