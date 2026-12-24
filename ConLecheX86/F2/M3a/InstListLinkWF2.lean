import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.M3a.Inst1LinkWF2
import ConLecheX86.M3a.InstListLink

open Kraken.X64

namespace ConLecheX86.F2.M3a.InstListLinkWF2

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.M3a.Inst1LinkWF2

/-! ## The walk's invariant and post, WF2 form -/

/-- The walk's invariant at the live entries `vs`, WF2 form: a `WF2` store, the arguments decode, the memo is
backed. -/
structure RevInv2 (As : Array Expr) (args : Array Handle) (vs : List Expr) (s : WS) : Prop where
  wf : s.st.WF2
  args : ArgsDec s.st args As
  memo : MemoOK (fun K c => K.instantiateList vs c) s

theorem RevInv2.ext {As : Array Expr} {args : Array Handle} {vs : List Expr} {s : WS}
    (hi : RevInv2 As args vs s) {st' : Store} (hwf : st'.WF2) (hx : Ext s.st st') :
    RevInv2 As args vs { s with st := st' } :=
  ⟨hwf, hi.args.ext hx, hi.memo.ext hx⟩

/-- The post of one walk step at the live entries `vs`, WF2 form. -/
def RevPost2 (As : Array Expr) (args : Array Handle) (vs : List Expr) (s : WS) (E : Expr) (d : Nat)
    (r : Handle) (s' : WS) : Prop :=
  RevInv2 As args vs s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some (E.instantiateList vs d)

theorem withMemo_post_WF2 {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle}
    {vs : List Expr} {h : Handle} {c : Nat} {s : WS} {E : Expr} {descend : WS → Option (Handle × WS)}
    {r : Handle} {s' : WS} (hi : RevInv2 As args vs s) (hd : s.st.decodeE h = some E)
    (hdesc : ∀ r₁ s₁, descend s = some (r₁, s₁) → RevPost2 As args vs s E c r₁ s₁)
    (hrun : withMemo useMemo h c s descend = some (r, s')) : RevPost2 As args vs s E c r s' := by
  unfold withMemo at hrun
  split at hrun
  · split at hrun
    · rename_i r₀ hm
      cases hrun
      obtain ⟨K, hk, hr⟩ := hi.memo h c r hm
      rw [hd] at hk; cases hk
      exact ⟨hi, Kept.Grows.refl _, hr⟩
    · split at hrun
      · cases hrun
      · rename_i r₁ s₁ hr₁
        cases hrun
        obtain ⟨hi₁, hx₁, hr⟩ := hdesc _ _ hr₁
        exact ⟨⟨hi₁.wf, hi₁.args, hi₁.memo.record (decodeE_ext hx₁.ext hd) hr⟩, hx₁, hr⟩
  · exact hdesc _ _ hrun

/-- A leaf: the input handle is the answer. -/
theorem rev_leaf_WF2 {As : Array Expr} {args : Array Handle} {vs : List Expr} {s : WS} {h : Handle}
    {E : Expr} {d : Nat} (hi : RevInv2 As args vs s) (hd : s.st.decodeE h = some E)
    (hE : E.instantiateList vs d = E) : RevPost2 As args vs s E d h s :=
  ⟨hi, Kept.Grows.refl _, by rw [hE]; exact hd⟩

/-! ## The walk under `WF2` -/

/-- The spec of `instListGoF2` at the prefix `k` and the handle `h`, WF2 form. -/
def LGoSpecAt_WF2 (useMemo : MemoPolicy) (As : Array Expr) (args : Array Handle) (k : Nat) (h : Handle) :
    Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv2 As args (As.toList.take k) s → s.st.decodeE h = some E →
    instListGoF2 useMemo args k h d s = some (r, s') → RevPost2 As args (As.toList.take k) s E d r s'

/-- `enter` meets the post wherever `go` does. -/
theorem lenter_spec_WF2 {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {k : Nat}
    {c : Handle} (hgo : LGoSpecAt_WF2 useMemo As args k c) {d : Nat} {s : WS} {C : Expr} {r : Handle}
    {s' : WS} (hi : RevInv2 As args (As.toList.take k) s)
    (hc : s.st.decodeE c = some C) (hrun : instListEnterF2 useMemo args k c d s = some (r, s')) :
    RevPost2 As args (As.toList.take k) s C d r s' := by
  rw [instListEnterF2] at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    exact ⟨hi, Kept.Grows.refl _, by rw [iL_cut hi.wf.toWF hc hcut]; exact hc⟩
  · exact hgo d s C r s' hi hc hrun

/-- A binder's body meets the post: through `enter` below the saturation, as it is from there on. -/
theorem lbody_spec_WF2 {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {k : Nat}
    {c : Handle} (hgo : LGoSpecAt_WF2 useMemo As args k c) {d : Nat} {s : WS} {C : Expr} {r : Handle}
    {s' : WS} (hi : RevInv2 As args (As.toList.take k) s)
    (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instListEnterF2 useMemo args k c (d + 1) s else some (c, s)) = some (r, s')) :
    RevPost2 As args (As.toList.take k) s C (d + 1) r s' := by
  split at hrun
  · exact lenter_spec_WF2 hgo hi hc hrun
  · rename_i hdl
    cases hrun
    exact ⟨hi, Kept.Grows.refl _, by rw [iL_deep hi.wf.toWF hc hdl]; exact hc⟩

/-- **`instListGoF2` computes `Expr.instantiateList` at the live prefix**, or gives up, and keeps `WF2`. -/
theorem instListGo_spec_WF2 {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} :
    ∀ k, k ≤ args.size → ∀ h, LGoSpecAt_WF2 useMemo As args k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hka h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hd hrun
  have hkA : k ≤ As.size := hi.args.1 ▸ hka
  rw [instListGoF2] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    split at hrun
    · rename_i hlt
      cases hrun
      exact rev_leaf_WF2 hi hd (iL_bvar_below hlt)
    rename_i hdi
    replace hdi : d ≤ i := Nat.le_of_not_lt hdi
    by_cases hj : i - d < k
    · have hlt : i - d < args.size := by omega
      rw [dif_pos hj, dif_pos hlt] at hrun
      have hw := hi.args.2 (i - d) hlt (by omega)
      have hjl : i - d < (As.toList.take k).length := by rw [pre_length hkA]; exact hj
      have hval : (Expr.bvar i).instantiateList (As.toList.take k) d =
          (As[i - d]'(by omega)).instantiateList (As.toList.take (i - d)) d := by
        rw [iL_bvar_lo hdi hjl, pre_getElem, pre_take (Nat.le_of_lt hj)]
      split at hrun
      · rename_i hc
        cases hrun
        refine ⟨hi, Kept.Grows.refl _, ?_⟩
        rw [hval, hw]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with h0 | hc
        · rw [show As.toList.take (i - d) = [] by rw [h0]; exact List.take_zero,
            Expr.instantiateList_nil]
        · rw [iL_cut hi.wf.toWF hw hc]
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
        split at hrun
        · cases hrun
        · rename_i r₁ s₁ hr₁
          cases hrun
          obtain ⟨hi₁, hx₁, hr⟩ := ihk (i - d) hj (by omega) _ d { s with memo := {} } _ _ _
            ⟨hi.wf, hi.args, MemoOK.empty _ _⟩ hw hr₁
          exact ⟨⟨hi₁.wf, hi₁.args, hi.memo.ext hx₁.ext⟩, hx₁, by rw [hval]; exact hr⟩
    · rw [dif_neg hj] at hrun
      obtain ⟨st', hin, rfl⟩ := WS.intern_eqF2 hrun
      obtain ⟨hwf', hx, hb⟩ := grows_mkBVar_WF2 hi.wf hin
      refine ⟨hi.ext hwf' hx.ext, hx, ?_⟩
      have hjl : ¬ i - d < (As.toList.take k).length := by rw [pre_length hkA]; exact hj
      rw [iL_bvar_hi hdi hjl, pre_length hkA]; exact hb
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf_WF2 hi hd (by simp only [Expr.instantiateList])
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    refine withMemo_post_WF2 hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i f' s₁ hr₁
    obtain ⟨hi₁, hx₁, hf'⟩ := lenter_spec_WF2 (ihh f hfl) hi hf hr₁
    split at hdesc
    · cases hdesc
    rename_i a' s₂ hr₂
    obtain ⟨hi₂, hx₂, ha'⟩ := lenter_spec_WF2 (ihh a hal) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eqF2 hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkApp_WF2 hi₂.wf (decodeE_ext hx₂.ext hf') ha' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    refine withMemo_post_WF2 hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := lenter_spec_WF2 (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := lbody_spec_WF2 (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eqF2 hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkLam_WF2 hi₂.wf (decodeE_ext hx₂.ext ht') hb' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    refine withMemo_post_WF2 hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := lenter_spec_WF2 (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := lbody_spec_WF2 (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eqF2 hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkForallE_WF2 hi₂.wf (decodeE_ext hx₂.ext ht') hb' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    refine withMemo_post_WF2 hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := lenter_spec_WF2 (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i x' s₂ hr₂
    obtain ⟨hi₂, hx₂, hx'⟩ := lenter_spec_WF2 (ihh x hxl) hi₁ (decodeE_ext hx₁.ext hx) hr₂
    split at hdesc
    · cases hdesc
    rename_i b' s₃ hr₃
    have hx₁₂ := Kept.Grows.trans hx₁ hx₂
    obtain ⟨hi₃, hx₃, hb'⟩ := lbody_spec_WF2 (ihh b hbl) hi₂ (decodeE_ext hx₁₂.ext hb) hr₃
    obtain ⟨st₄, hin, rfl⟩ := WS.intern_eqF2 hdesc
    obtain ⟨hwf₄, hx₄, hr⟩ := grows_mkLetE_WF2 hi₃.wf (decodeE_ext (Kept.Grows.trans hx₂ hx₃).ext ht')
      (decodeE_ext hx₃.ext hx') hb' hin
    refine ⟨hi₃.ext hwf₄ hx₄.ext, Kept.Grows.trans (Kept.Grows.trans hx₁₂ hx₃) hx₄, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    refine withMemo_post_WF2 hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i e' s₁ hr₁
    obtain ⟨hi₁, hx₁, he'⟩ := lenter_spec_WF2 (ihh eh hel) hi he hr₁
    obtain ⟨st₂, hin, rfl⟩ := WS.intern_eqF2 hdesc
    obtain ⟨hwf₂, hx₂, hr⟩ := grows_mkProj_WF2 hi₁.wf (decodeN_ext hx₁.ext hn') he' hin
    refine ⟨hi₁.ext hwf₂ hx₂.ext, Kept.Grows.trans hx₁ hx₂, ?_⟩
    simp only [Expr.instantiateList]; exact hr

/-! ## The entry -/

theorem instListW_spec_WF2 {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {d : Nat}
    (hwf : st.WF2) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instListWF2 useMemo st e args d = some (r, st')) :
    st'.WF2 ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiateList As.toList d) := by
  have hsz := ha.1
  unfold instListWF2 at hrun
  split at hrun
  · rename_i h0
    cases hrun
    refine ⟨hwf, Kept.Grows.refl _, ?_⟩
    have hnil : As.toList = [] := by
      apply List.eq_nil_of_length_eq_zero; simp only [Array.length_toList]; omega
    rw [hnil, Expr.instantiateList_nil]; exact he
  · rename_i h0
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by rw [iL_cut hwf.toWF he hcut]; exact he⟩
    · rename_i hcut
      split at hrun
      · rename_i hdl
        split at hrun
        · rename_i r₀ w hq
          cases hrun
          obtain ⟨hi, hx, hr⟩ := instListGo_spec_WF2 args.size (Nat.le_refl _) e d { st := st } E _ _
            ⟨hwf, ha, MemoOK.empty _ _⟩ he hq
          refine ⟨hi.wf, hx, ?_⟩
          rw [hsz, List.take_of_length_le (by simp)] at hr
          exact hr
        · cases hrun
      · cases hrun

theorem instListW_spec_ext_WF2 {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {d : Nat}
    (hwf : st.WF2) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instListWF2 useMemo st e args d = some (r, st')) :
    st'.WF2 ∧ st.Ext st' ∧ st'.decodeE r = some (E.instantiateList As.toList d) :=
  have h := instListW_spec_WF2 hwf he ha hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

end ConLecheX86.F2.M3a.InstListLinkWF2
