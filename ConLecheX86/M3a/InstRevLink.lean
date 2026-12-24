module

public import ConLecheX86.M3a.InstRev
public import ConLecheX86.M3a.WalkLinkBase
public import ConLecheX86.M3a.WalkGrowLink
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The arguments and the live prefix -/

/-- The argument handles decode, one for one, to `As` (the bound `i < As.size` is the second
hypothesis, so that `As[i]` needs no cast). -/
def ArgsDec (st : Store) (args : Array Handle) (As : Array Expr) : Prop :=
  args.size = As.size ∧ ∀ i (h : i < args.size) (h' : i < As.size), st.decodeE args[i] = some As[i]

theorem ArgsDec.ext {st st' : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As)
    (hx : Ext st st') : ArgsDec st' args As :=
  ⟨ha.1, fun i h h' => decodeE_ext hx (ha.2 i h h')⟩

/-- The `k` live entries of the range ending at `n`, innermost first: `[As[n-1], …, As[n-k]]`. -/
def vsOf (As : Array Expr) (n k : Nat) : List Expr := (As.extract (n - k) n).toList.reverse

theorem vsOf_length {As : Array Expr} {n k : Nat} (hk : k ≤ n) (hn : n ≤ As.size) :
    (vsOf As n k).length = k := by
  simp [vsOf]; omega

theorem arr_getElem_idx {α : Type} {a : Array α} {i j : Nat} (h : i = j) (hi : i < a.size) :
    a[i] = a[j]'(h ▸ hi) := by subst h; rfl

theorem vsOf_getElem {As : Array Expr} {n k j : Nat} (hk : k ≤ n) (hn : n ≤ As.size)
    (hj : j < (vsOf As n k).length) :
    (vsOf As n k)[j] = As[n - 1 - j]'(by have := vsOf_length hk hn; omega) := by
  have hl := vsOf_length hk hn
  simp only [vsOf, List.getElem_reverse, Array.getElem_toList, Array.getElem_extract]
  apply arr_getElem_idx
  simp [vsOf] at hl hj ⊢
  omega

theorem vsOf_take {As : Array Expr} {n k j : Nat} (hk : k ≤ n) (hn : n ≤ As.size) (hj : j ≤ k) :
    (vsOf As n k).take j = vsOf As n j := by
  apply List.ext_getElem
  · simp [vsOf_length hk hn, vsOf_length (Nat.le_trans hj hk) hn]; omega
  · intro i h1 h2
    rw [List.getElem_take, vsOf_getElem hk hn, vsOf_getElem (Nat.le_trans hj hk) hn]

theorem vsOf_zero (As : Array Expr) (n : Nat) (hn : n ≤ As.size) : vsOf As n 0 = [] :=
  List.eq_nil_of_length_eq_zero (vsOf_length (Nat.zero_le _) hn)

/-! ## con-leche's value at a bound variable and at a cut term -/

theorem iL_bvar_lo {vs : List Expr} {i d : Nat} (hdi : d ≤ i) (hj : i - d < vs.length) :
    (Expr.bvar i).instantiateList vs d = vs[i - d].instantiateList (vs.take (i - d)) d := by
  rw [Expr.instantiateList, if_neg (by omega), dif_pos hj]

theorem iL_bvar_hi {vs : List Expr} {i d : Nat} (hdi : d ≤ i) (hj : ¬ i - d < vs.length) :
    (Expr.bvar i).instantiateList vs d = .bvar (i - vs.length) := by
  rw [Expr.instantiateList, if_neg (by omega), dif_neg hj]

/-- A cut term is left unchanged by `instantiateList`. -/
theorem iL_cut {st : Store} (hwf : st.WF) {c : Handle} {C : Expr} {d : Nat} {vs : List Expr}
    (hc : st.decodeE c = some C) (hcut : lbrCut st c d = true) : C.instantiateList vs d = C :=
  Expr.instantiateList_eq_self (Expr.bvarB_le (lbrCut_bvarB hwf hc hcut))

theorem iL_bvar_below {vs : List Expr} {i d : Nat} (hdi : i < d) :
    (Expr.bvar i).instantiateList vs d = .bvar i := by
  rw [Expr.instantiateList, if_pos hdi]

theorem iL_deep {st : Store} (hwf : st.WF) {c : Handle} {C : Expr} {d : Nat} {vs : List Expr}
    (hc : st.decodeE c = some C) (hdl : ¬ d < satLbr) : C.instantiateList vs (d + 1) = C := by
  have hb := decodeE_bvarBound_le hwf hc
  refine Expr.instantiateList_eq_self (Expr.bvarB_le ?_)
  rw [Expr.bvarB_eq]
  omega

/-- A bound variable that is not cut at a cursor below the saturation lies at or above the cursor. -/
theorem not_cut_bvar {st : Store} (hwf : st.WF) {h : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.bvar i)) (hcut : lbrCut st h d = false) (hdl : d < satLbr) : d ≤ i := by
  have hl : st.lbr h = lbrSucc i := by simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]
  simp only [lbrCut, hl, lbrSucc, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcut
  simp only [satLbr] at hdl hcut
  omega

/-! ## The walk's invariant and post -/

/-- The walk's invariant at the live entries `vs` (the Rev walk: `vsOf As n k`; the list walk of
`InstListLink`: `As.toList.take k`). -/
structure RevInv (As : Array Expr) (args : Array Handle) (vs : List Expr) (s : WS) : Prop where
  wf : s.st.WF
  args : ArgsDec s.st args As
  memo : MemoOK (fun K c => K.instantiateList vs c) s

theorem RevInv.ext {As : Array Expr} {args : Array Handle} {vs : List Expr} {s : WS}
    (hi : RevInv As args vs s) {st' : Store} (hwf : st'.WF) (hx : Ext s.st st') :
    RevInv As args vs { s with st := st' } :=
  ⟨hwf, hi.args.ext hx, hi.memo.ext hx⟩

/-- The post of one walk step at the live entries `vs`. -/
def RevPost (As : Array Expr) (args : Array Handle) (vs : List Expr) (s : WS) (E : Expr) (d : Nat)
    (r : Handle) (s' : WS) : Prop :=
  RevInv As args vs s' ∧ Kept.Grows s.st s'.st ∧ s'.st.decodeE r = some (E.instantiateList vs d)

/-- The spec of `instRevGo` at the prefix `k` and the handle `h`, at every cursor `d`. -/
def GoSpecAt (useMemo : MemoPolicy) (As : Array Expr) (args : Array Handle) (n k : Nat) (h : Handle) :
    Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv As args (vsOf As n k) s → s.st.decodeE h = some E →
    instRevGo useMemo args n k h d s = some (r, s') → RevPost As args (vsOf As n k) s E d r s'

theorem withMemo_post {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle}
    {vs : List Expr} {h : Handle} {c : Nat} {s : WS} {E : Expr} {descend : WS → Option (Handle × WS)}
    {r : Handle} {s' : WS} (hi : RevInv As args vs s) (hd : s.st.decodeE h = some E)
    (hdesc : ∀ r₁ s₁, descend s = some (r₁, s₁) → RevPost As args vs s E c r₁ s₁)
    (hrun : withMemo useMemo h c s descend = some (r, s')) : RevPost As args vs s E c r s' := by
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

/-- `enter` meets the post wherever `go` does. -/
theorem enter_spec {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat}
    {c : Handle} (hgo : GoSpecAt useMemo As args n k c) {d : Nat} {s : WS} {C : Expr} {r : Handle}
    {s' : WS} (hi : RevInv As args (vsOf As n k) s)
    (hc : s.st.decodeE c = some C) (hrun : instRevEnter useMemo args n k c d s = some (r, s')) :
    RevPost As args (vsOf As n k) s C d r s' := by
  rw [instRevEnter] at hrun
  split at hrun
  · rename_i hcut
    cases hrun
    exact ⟨hi, Kept.Grows.refl _, by rw [iL_cut hi.wf hc hcut]; exact hc⟩
  · exact hgo d s C r s' hi hc hrun

/-- A binder's body meets the post: through `enter` below the saturation, as it is from there on. -/
theorem body_spec {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {n k : Nat}
    {c : Handle} (hgo : GoSpecAt useMemo As args n k c) {d : Nat} {s : WS} {C : Expr} {r : Handle}
    {s' : WS} (hi : RevInv As args (vsOf As n k) s) (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instRevEnter useMemo args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    RevPost As args (vsOf As n k) s C (d + 1) r s' := by
  split at hrun
  · exact enter_spec hgo hi hc hrun
  · rename_i hdl
    cases hrun
    exact ⟨hi, Kept.Grows.refl _, by rw [iL_deep hi.wf hc hdl]; exact hc⟩

/-- A leaf: the input handle is the answer. -/
theorem rev_leaf {As : Array Expr} {args : Array Handle} {vs : List Expr} {s : WS} {h : Handle}
    {E : Expr} {d : Nat} (hi : RevInv As args vs s) (hd : s.st.decodeE h = some E)
    (hE : E.instantiateList vs d = E) : RevPost As args vs s E d h s :=
  ⟨hi, Kept.Grows.refl _, by rw [hE]; exact hd⟩

/-! ## The walk -/

/-- **`instRevGo` computes `Expr.instantiateList` at the live prefix**, or gives up. -/
theorem instRevGo_spec {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {n : Nat}
    (hn : n ≤ args.size) : ∀ k, k ≤ n → ∀ h, GoSpecAt useMemo As args n k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hd hrun
  have hnA : n ≤ As.size := hi.args.1 ▸ hn
  rw [instRevGo] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    split at hrun
    · rename_i hlt
      cases hrun
      exact rev_leaf hi hd (iL_bvar_below hlt)
    rename_i hdi
    replace hdi : d ≤ i := Nat.le_of_not_lt hdi
    by_cases hj : i - d < k
    · have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
      rw [dif_pos hj, dif_pos hlt] at hrun
      have hw := hi.args.2 (n - 1 - (i - d)) (by omega) (by omega)
      have hjl : i - d < (vsOf As n k).length := by rw [vsOf_length hkn hnA]; exact hj
      have hval : (Expr.bvar i).instantiateList (vsOf As n k) d =
          (As[n - 1 - (i - d)]'(by omega)).instantiateList (vsOf As n (i - d)) d := by
        rw [iL_bvar_lo hdi hjl, vsOf_getElem hkn hnA, vsOf_take hkn hnA (Nat.le_of_lt hj)]
      split at hrun
      · rename_i hc
        cases hrun
        refine ⟨hi, Kept.Grows.refl _, ?_⟩
        rw [hval, hw]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with h0 | hc
        · rw [show vsOf As n (i - d) = [] by rw [h0]; exact vsOf_zero As n hnA,
            Expr.instantiateList_nil]
        · rw [iL_cut hi.wf hw hc]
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
      obtain ⟨st', hin, rfl⟩ := WS.intern_eq hrun
      obtain ⟨hwf', hx, hb⟩ := grows_mkBVar hi.wf hin
      refine ⟨hi.ext hwf' hx.ext, hx, ?_⟩
      have hjl : ¬ i - d < (vsOf As n k).length := by rw [vsOf_length hkn hnA]; exact hj
      rw [iL_bvar_hi hdi hjl, vsOf_length hkn hnA]; exact hb
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf hi hd (by simp only [Expr.instantiateList])
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf hi hd (by simp only [Expr.instantiateList])
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun
    exact rev_leaf hi hd (by simp only [Expr.instantiateList])
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf hi hd (by simp only [Expr.instantiateList])
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf hi hd (by simp only [Expr.instantiateList])
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact rev_leaf hi hd (by simp only [Expr.instantiateList])
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    refine withMemo_post hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i f' s₁ hr₁
    obtain ⟨hi₁, hx₁, hf'⟩ := enter_spec (ihh f hfl) hi hf hr₁
    split at hdesc
    · cases hdesc
    rename_i a' s₂ hr₂
    obtain ⟨hi₂, hx₂, ha'⟩ := enter_spec (ihh a hal) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkApp hi₂.wf (decodeE_ext hx₂.ext hf') ha' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    refine withMemo_post hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_spec (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := body_spec (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkLam hi₂.wf (decodeE_ext hx₂.ext ht') hb' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    refine withMemo_post hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_spec (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := body_spec (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq hdesc
    obtain ⟨hwf₃, hx₃, hr⟩ := grows_mkForallE hi₂.wf (decodeE_ext hx₂.ext ht') hb' hin
    refine ⟨hi₂.ext hwf₃ hx₃.ext, Kept.Grows.trans (Kept.Grows.trans hx₁ hx₂) hx₃, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    refine withMemo_post hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_spec (ihh ty htl) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i x' s₂ hr₂
    obtain ⟨hi₂, hx₂, hx'⟩ := enter_spec (ihh x hxl) hi₁ (decodeE_ext hx₁.ext hx) hr₂
    split at hdesc
    · cases hdesc
    rename_i b' s₃ hr₃
    have hx₁₂ := Kept.Grows.trans hx₁ hx₂
    obtain ⟨hi₃, hx₃, hb'⟩ := body_spec (ihh b hbl) hi₂ (decodeE_ext hx₁₂.ext hb) hr₃
    obtain ⟨st₄, hin, rfl⟩ := WS.intern_eq hdesc
    obtain ⟨hwf₄, hx₄, hr⟩ := grows_mkLetE hi₃.wf
      (decodeE_ext (Kept.Grows.trans hx₂ hx₃).ext ht')
      (decodeE_ext hx₃.ext hx') hb' hin
    refine ⟨hi₃.ext hwf₄ hx₄.ext, Kept.Grows.trans (Kept.Grows.trans hx₁₂ hx₃) hx₄, ?_⟩
    simp only [Expr.instantiateList]; exact hr
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, dif_pos hel] at hrun
    refine withMemo_post hi hd ?_ hrun
    intro r₀ s₀ hdesc
    split at hdesc
    · cases hdesc
    rename_i e' s₁ hr₁
    obtain ⟨hi₁, hx₁, he'⟩ := enter_spec (ihh eh hel) hi he hr₁
    obtain ⟨st₂, hin, rfl⟩ := WS.intern_eq hdesc
    obtain ⟨hwf₂, hx₂, hr⟩ := grows_mkProj hi₁.wf (decodeN_ext hx₁.ext hn') he' hin
    refine ⟨hi₁.ext hwf₂ hx₂.ext, Kept.Grows.trans hx₁ hx₂, ?_⟩
    simp only [Expr.instantiateList]; exact hr

/-! ## The entries -/

theorem instRevRangeW_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {s n d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeW useMemo st e args s n d = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧
      st'.decodeE r = some (E.instantiateList ((As.extract s n).toList.reverse) d) := by
  have hsz := ha.1
  have hext : As.extract s n = As.extract s (min n args.size) := by
    apply Array.toList_inj.mp
    simp [List.take_eq_take_iff]; omega
  rw [hext]
  unfold instRevRangeW at hrun
  simp only at hrun
  split at hrun
  · rename_i h0
    cases hrun
    refine ⟨hwf, Kept.Grows.refl _, ?_⟩
    have hnil : (As.extract s (min n args.size)).toList.reverse = [] := by simp; omega
    rw [hnil, Expr.instantiateList_nil]; exact he
  · rename_i h0
    split at hrun
    · rename_i hcut
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by rw [iL_cut hwf he hcut]; exact he⟩
    · split at hrun
      · split at hrun
        · rename_i r₀ w hq
          cases hrun
          obtain ⟨hi, hx, hr⟩ := instRevGo_spec (Nat.min_le_right _ _) (min n args.size - s)
            (Nat.sub_le _ _) e d { st := st } E _ _
            ⟨hwf, ha, MemoOK.empty _ _⟩ he hq
          refine ⟨hi.wf, hx, ?_⟩
          have hvs : vsOf As (min n args.size) (min n args.size - s) =
              (As.extract s (min n args.size)).toList.reverse := by
            simp only [vsOf, show min n args.size - (min n args.size - s) = s by omega]
          rw [← hvs]; exact hr
        · cases hrun
      · cases hrun

/-- **`instRevRangeW` computes `Expr.instantiateRevRange`** (con-leche's function itself). -/
theorem instRevRangeW_spec' {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {s n d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeW useMemo st e args s n d = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instantiateRevRange E As s n d) := by
  rw [Expr.instantiateRevRange_spec]
  exact instRevRangeW_spec hwf he ha hrun

/-- **`instRevW` computes `Expr.instantiateRev`** (the whole array). -/
theorem instRevW_spec {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevW useMemo st e args d = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instantiateRev E As d) := by
  have h := instRevRangeW_spec hwf he ha hrun
  rw [ha.1, Array.extract_size] at h
  rw [Expr.instantiateRev_spec]
  exact h

theorem instRevRangeW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {s n d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeW useMemo st e args s n d = some (r, st')) :
    st'.WF ∧ Ext st st' ∧
      st'.decodeE r = some (E.instantiateList ((As.extract s n).toList.reverse) d) :=
  have h := instRevRangeW_spec hwf he ha hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

theorem instRevRangeW_spec'_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {s n d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeW useMemo st e args s n d = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instantiateRevRange E As s n d) :=
  have h := instRevRangeW_spec' hwf he ha hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

theorem instRevW_spec_ext {useMemo : MemoPolicy} {st st' : Store} {e r : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {d : Nat}
    (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevW useMemo st e args d = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instantiateRev E As d) :=
  have h := instRevW_spec hwf he ha hrun
  ⟨h.1, h.2.1.ext, h.2.2⟩

end ConLecheX86.Link
