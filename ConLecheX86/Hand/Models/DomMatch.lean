module

public import ConLecheX86.M3a.InstRevLink
public import ConLecheX86.M3a.RMLink
public import ConLecheX86.M3b.Spine

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## The match -/

/-- The match of `h` at cursor `d` against `t`, in the steps of the bulk substitution walk (`instRevGo`,
its entry cutoff at the head): a cut term (its loose bound variables all below the cursor) is its own
instance, so it matches exactly the same handle; a bound variable `i` (`j = i - d`) below the live prefix
`k` is the argument `args[n-1-j]`, compared by handle when it is put in as it is (`j = 0`, or the argument
is cut at `d`); a compound node matches a node of the same kind whose children match, a binder body at
`d + 1` below the saturation. Everything else is "not known" (`false`): a bound variable above the prefix,
an argument the walk would re-enter, a node of another kind, a cursor at the saturation. -/
def domMatchGo (st : Store) (args : Array Handle) (n k : Nat) (h : Handle) (d : Nat) (t : Handle) :
    Bool :=
  if lbrCut st h d then h == t else
  match st.viewE? h with
  | none => false
  | some (.bvar i) =>
    if hj : i - d < k ∧ i - d < n ∧ n ≤ args.size then
      if i - d = 0 || lbrCut st (args[n - 1 - (i - d)]'(by omega)) d then
        args[n - 1 - (i - d)]'(by omega) == t
      else false
    else false
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) => h == t
  | some (.app f a) =>
    if f < h then if a < h then
      match st.viewE? t with
      | some (.app f' a') => domMatchGo st args n k a d a' && domMatchGo st args n k f d f'
      | _ => false
    else false else false
  | some (.lam ty b) =>
    if ty < h then if b < h then
      match st.viewE? t with
      | some (.lam ty' b') =>
        domMatchGo st args n k ty d ty' && decide (d + 1 < satLbr) && domMatchGo st args n k b (d + 1) b'
      | _ => false
    else false else false
  | some (.forallE ty b) =>
    if ty < h then if b < h then
      match st.viewE? t with
      | some (.forallE ty' b') =>
        domMatchGo st args n k ty d ty' && decide (d + 1 < satLbr) && domMatchGo st args n k b (d + 1) b'
      | _ => false
    else false else false
  | some (.letE ty x b) =>
    if ty < h then if x < h then if b < h then
      match st.viewE? t with
      | some (.letE ty' x' b') =>
        domMatchGo st args n k ty d ty' && domMatchGo st args n k x d x' && decide (d + 1 < satLbr) &&
          domMatchGo st args n k b (d + 1) b'
      | _ => false
    else false else false else false
  | some (.proj sn i e) =>
    if e < h then
      match st.viewE? t with
      | some (.proj sn' i' e') => sn == sn' && i == i' && domMatchGo st args n k e d e'
      | _ => false
    else false
termination_by h

/-- The match at the top level, in `instRevRangeW`'s steps: `n` clamped to the array, an empty range is the
term itself, a cursor at the saturation is "not known". A term cut at the cursor is its own instance. -/
def domMatchRange (st : Store) (e : Handle) (args : Array Handle) (s n : Nat) (d : Nat) (t : Handle) : Bool :=
  let n := min n args.size
  if n - s = 0 then e == t
  else if d < satLbr then
    if lbrCut st e d then e == t
    else domMatchGo st args n (n - s) e d t
  else false

/-- The match against the whole array (`instRevW`). -/
def domMatchRev (st : Store) (e : Handle) (args : Array Handle) (d : Nat) (t : Handle) : Bool :=
  domMatchRange st e args 0 args.size d t

/-- The match the function `dom_match` is held to (range `vs`, cursor `0`): an empty range is the term itself;
else the walk-shaped match. The function may answer "not known" where this answers `true` (its contract is
one-sided: an answer `1` means this is `true`). -/
def domMatchCall (st : Store) (e : Handle) (vs : Array Handle) (t : Handle) : Bool :=
  if vs.size = 0 then e == t
  else domMatchGo st vs vs.size vs.size e 0 t

/-- The value the inference loop takes (its cases before the call of `dom_match`, in the text's order): an empty
range; a closed domain (range `0`) is its own instance; a domain that is a bound variable `c` is the range's entry
`c`, compared as it is, when `c` is in the range; else `dom_match`. -/
def domMatchSl (st : Store) (e : Handle) (vs : Array Handle) (t : Handle) : Bool :=
  if vs.size = 0 then e == t
  else if st.lbr e = 0 then e == t
  else match st.viewE? e with
    | some (.bvar c) =>
      if hc : c < vs.size then vs[vs.size - 1 - c]'(by omega) == t
      else false
    | _ => domMatchCall st e vs t

end ConLecheX86.Model

end

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-! ## (1) The match is sound -/

/-- **The match is sound at a node**: a `true` answer means `t` decodes to the term `instRevGo` computes,
con-leche's `instantiateList` of the decoded node at the live entries `vsOf As n k`. -/
theorem domMatchGo_sound {st : Store} (hwf : st.WF) {args : Array Handle} {As : Array Expr}
    (ha : ArgsDec st args As) {n k : Nat} (hkn : k ≤ n) (hn : n ≤ args.size) :
    ∀ (h : Handle) (d : Nat) (t : Handle) (E : Expr), d < satLbr → st.decodeE h = some E →
      domMatchGo st args n k h d t = true →
      st.decodeE t = some (E.instantiateList (vsOf As n k) d) := by
  have hnA : n ≤ As.size := ha.1 ▸ hn
  intro h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d t E hdl hd hm
  rw [domMatchGo] at hm
  split at hm
  · rename_i hcut
    have he := beq_iff_eq.mp hm
    subst he
    rw [iL_cut hwf hd hcut]; exact hd
  rename_i hcut
  have hcut : lbrCut st h d = false := by simpa using hcut
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    have hdi : d ≤ i := not_cut_bvar hwf hv hcut hdl
    simp only [hv] at hm
    by_cases hj : i - d < k ∧ i - d < n ∧ n ≤ args.size
    · rw [dite_cond_eq_true (eq_true hj)] at hm
      have hw := ha.2 (n - 1 - (i - d)) (by omega) (by omega)
      have hjl : i - d < (vsOf As n k).length := by rw [vsOf_length hkn hnA]; exact hj.1
      have hval : (Expr.bvar i).instantiateList (vsOf As n k) d =
          (As[n - 1 - (i - d)]'(by omega)).instantiateList (vsOf As n (i - d)) d := by
        rw [iL_bvar_lo hdi hjl, vsOf_getElem hkn hnA, vsOf_take hkn hnA (Nat.le_of_lt hj.1)]
      split at hm
      · rename_i hc
        have he := beq_iff_eq.mp hm
        subst he
        rw [hval]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with h0 | hc
        · rw [show vsOf As n (i - d) = [] by rw [h0]; exact vsOf_zero As n hnA,
            Expr.instantiateList_nil]
          exact hw
        · rw [iL_cut hwf hw hc]; exact hw
      · cases hm
    · rw [dite_cond_eq_false (eq_false hj)] at hm; cases hm
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hm
    have he := beq_iff_eq.mp hm; subst he
    simp only [Expr.instantiateList]; exact hd
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hm
    have he := beq_iff_eq.mp hm; subst he
    simp only [Expr.instantiateList]; exact hd
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv] at hm
    have he := beq_iff_eq.mp hm; subst he
    simp only [Expr.instantiateList]; exact hd
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hm
      have he := beq_iff_eq.mp hm; subst he
      simp only [Expr.instantiateList]; exact hd
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hm
      have he := beq_iff_eq.mp hm; subst he
      simp only [Expr.instantiateList]; exact hd
    | byteArrayVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hm
      have he := beq_iff_eq.mp hm; subst he
      simp only [Expr.instantiateList]; exact hd
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha'⟩ := decodeE_app_inv hd
    simp only [hv, hfl, hal, ↓reduceIte] at hm
    split at hm
    · rename_i f' a' hvt
      rw [Bool.and_eq_true] at hm
      have h2 := ihh a hal d a' A hdl ha' hm.1
      have h1 := ihh f hfl d f' F hdl hf hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateList]
    · cases hm
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, htl, hbl, ↓reduceIte] at hm
    split at hm
    · rename_i ty' b' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := ihh ty htl d ty' T hdl ht hm.1.1
      have h2 := ihh b hbl (d + 1) b' B hm.1.2 hb hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateList]
    · cases hm
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, htl, hbl, ↓reduceIte] at hm
    split at hm
    · rename_i ty' b' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := ihh ty htl d ty' T hdl ht hm.1.1
      have h2 := ihh b hbl (d + 1) b' B hm.1.2 hb hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateList]
    · cases hm
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, htl, hxl, hbl, ↓reduceIte] at hm
    split at hm
    · rename_i ty' x' b' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := ihh ty htl d ty' T hdl ht hm.1.1.1
      have h2 := ihh x hxl d x' X hdl hx hm.1.1.2
      have h3 := ihh b hbl (d + 1) b' B hm.1.2 hb hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, h3, opt3, Expr.instantiateList]
    · cases hm
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, hel, ↓reduceIte] at hm
    split at hm
    · rename_i sn' i' e' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true] at hm
      have hs := beq_iff_eq.mp hm.1.1
      have hi := beq_iff_eq.mp hm.1.2
      subst hs hi
      have h1 := ihh eh hel d e' X hdl he hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, hn', opt2, Expr.instantiateList]
    · cases hm

/-- **The match is sound** (top level, the walk's form): a `true` answer means `t` decodes to con-leche's
`instantiateList` of the decoded term at the range's decoded arguments, innermost first. -/
theorem domMatchRange_sound_list {st : Store} (hwf : st.WF) {e t : Handle} {E : Expr}
    {args : Array Handle} {As : Array Expr} {s n d : Nat}
    (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hm : domMatchRange st e args s n d t = true) :
    st.decodeE t = some (E.instantiateList ((As.extract s n).toList.reverse) d) := by
  have hsz := ha.1
  have hext : As.extract s n = As.extract s (min n args.size) := by
    apply Array.toList_inj.mp
    simp [List.take_eq_take_iff]; omega
  rw [hext]
  unfold domMatchRange at hm
  simp only at hm
  split at hm
  · rename_i h0
    have h := beq_iff_eq.mp hm; subst h
    have hnil : (As.extract s (min n args.size)).toList.reverse = [] := by simp; omega
    rw [hnil, Expr.instantiateList_nil]; exact he
  · rename_i h0
    split at hm
    · rename_i hdl
      have hg : domMatchGo st args (min n args.size) (min n args.size - s) e d t = true := by
        split at hm
        · rename_i hcut
          rw [domMatchGo]; simp only [hcut, ↓reduceIte]; exact hm
        · exact hm
      have hr := domMatchGo_sound hwf ha (Nat.sub_le (min n args.size) s) (Nat.min_le_right _ _)
        e d t E hdl he hg
      have hvs : vsOf As (min n args.size) (min n args.size - s) =
          (As.extract s (min n args.size)).toList.reverse := by
        simp only [vsOf, show min n args.size - (min n args.size - s) = s by omega]
      rw [← hvs]; exact hr
    · cases hm

/-- **The match is sound** (the whole array, the form the spine uses). -/
theorem domMatchRev_sound {st : Store} (hwf : st.WF) {e t : Handle} {E : Expr}
    {vs : Array Handle} {Vs : List Expr}
    (he : st.decodeE e = some E) (hvs : vs.toList.map st.decodeE = Vs.map some)
    (hm : domMatchRev st e vs 0 t = true) :
    st.decodeE t = some (E.instantiateList Vs.reverse) := by
  have ha := RML.argsDec_of_map hvs
  have h := domMatchRange_sound_list hwf he ha hm
  rw [ha.1, Array.extract_size] at h
  simpa using h

/-- The cut at cursor `0` is a range of `0`. -/
theorem lbrCut_zero (st : Store) (h : Handle) : lbrCut st h 0 = decide (st.lbr h = 0) := by
  unfold lbrCut; unfold satLbr
  by_cases h0 : st.lbr h = 0 <;> simp [h0]

/-- **At a domain that is not a bound variable the inference loop's value is the match** (`domMatchSl` =
`domMatchRev` at cursor `0`): the cases before the call are the match's own first steps (the empty range, the cut
at the root). -/
theorem domMatchSl_eq_of_not_bvar (st : Store) (e : Handle) (vs : Array Handle) (t : Handle)
    (hnb : ∀ c, st.viewE? e ≠ some (.bvar c)) :
    domMatchSl st e vs t = domMatchRev st e vs 0 t := by
  unfold domMatchSl domMatchRev domMatchRange
  simp only [Nat.min_self, Nat.sub_zero]
  by_cases hk : vs.size = 0
  · simp [hk]
  simp only [hk, ↓reduceIte, show (0 : Nat) < satLbr by unfold satLbr; omega, lbrCut_zero]
  by_cases hl : st.lbr e = 0
  · simp [hl]
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases hv : st.viewE? e with
  | none =>
    simp only [domMatchCall, hk, ↓reduceIte]
    all_goals (split <;> first | rfl | (rw [domMatchGo]; simp [lbrCut_zero, hl, hv]))
  | some v =>
    cases v with
    | bvar c => exact absurd hv (hnb c)
    | _ => simp only [domMatchCall, hk, ↓reduceIte]

/-- **The inference loop's value is sound when every entry is closed**: a `true` answer means `t` decodes to
con-leche's `instantiateList` of the decoded domain at the decoded entries, innermost first. A bound variable `c`
in the range is its entry, which a closed entry is under any instantiation. -/
theorem domMatchSl_sound {st : Store} (hwf : st.WF) {e t : Handle} {E : Expr}
    {vs : Array Handle} {Vs : List Expr}
    (he : st.decodeE e = some E) (hvs : vs.toList.map st.decodeE = Vs.map some)
    (hcl : ∀ V ∈ Vs, V.looseBVarsBounded 0 = true)
    (hm : domMatchSl st e vs t = true) :
    st.decodeE t = some (E.instantiateList Vs.reverse) := by
  by_cases hb : ∃ c, st.viewE? e = some (.bvar c)
  · obtain ⟨c, hv⟩ := hb
    have hlen : vs.size = Vs.length := by
      have := RML.length_of_map hvs
      simpa using this
    unfold domMatchSl at hm
    by_cases hk : vs.size = 0
    · rw [if_pos hk] at hm
      have h := beq_iff_eq.mp hm
      subst h
      have hV : Vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hV
      simpa [Expr.instantiateList_nil] using he
    rw [if_neg hk] at hm
    by_cases hl : st.lbr e = 0
    · rw [if_pos hl] at hm
      have h := beq_iff_eq.mp hm
      subst h
      rw [iL_cut hwf he (by rw [lbrCut_zero]; simpa using hl)]
      exact he
    rw [if_neg hl, hv] at hm
    simp only at hm
    split at hm
    · rename_i hc
      have heq := beq_iff_eq.mp hm
      subst heq
      have hE : E = .bvar c := by
        have h := decodeE_of_view hwf hv
        simp only at h
        rw [he] at h
        exact Option.some.inj h
      subst hE
      have hcV : c - 0 < Vs.reverse.length := by simp; omega
      rw [iL_bvar_lo (Nat.zero_le c) hcV]
      have hmem : Vs.reverse[c - 0] ∈ Vs := List.mem_reverse.mp (List.getElem_mem hcV)
      rw [Expr.instantiateList_eq_self (hcl _ hmem)]
      have hd := RML.getElem_of_map hvs (vs.size - 1 - c) (by simp; omega) (by omega)
      simp only [Array.getElem_toList] at hd
      rw [hd, List.getElem_reverse]
      congr 2
      omega
    · cases hm
  · have hnb : ∀ c, st.viewE? e ≠ some (.bvar c) := fun c hc => hb ⟨c, hc⟩
    rw [domMatchSl_eq_of_not_bvar st e vs t hnb] at hm
    exact domMatchRev_sound hwf he hvs hm

end ConLecheX86.Link

end
