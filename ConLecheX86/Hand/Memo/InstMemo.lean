import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.Inst1Model

namespace ConLecheX86.F2.Prove.Walk.InstMemo

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.Prove.Walk

/-! ## The re-walk lemma -/

/-- The memo-free top level that returns from `st` reaches a store that extends `st`. -/
theorem range_ext {st st' : Store} {e r : Handle} {E : Expr} {args : Array Handle} {As : Array Expr}
    {n d : Nat} (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeWF2 memoNever st e args 0 n d = some (r, st')) : Ext st st' := by
  unfold instRevRangeWF2 at hrun
  simp only at hrun
  split at hrun
  · cases hrun; exact Ext.refl _
  · split at hrun
    · cases hrun; exact Ext.refl _
    · rename_i hc
      split at hrun
      · rename_i hd
        split at hrun
        · rename_i w hq
          cases hrun
          have hspec := instRevGo_specF2 (useMemo := memoNever) (As := As) (Nat.min_le_right n args.size)
            (min n args.size - 0) (Nat.sub_le _ _) e d { st := st } E r w hd (by simpa using hc)
            ⟨hwf, ha, MemoOK.empty _ _⟩ he hq
          exact hspec.2.1.ext
        · cases hrun
      · cases hrun

/-- **The re-walk lemma.** A memo-free top-level walk from `st` that returned `r` and left `st'` returns `r` again
from EVERY well-formed store `t` that extends `st'`, and leaves `t` as it is. -/
theorem range_rewalk {st st' t : Store} {e r : Handle} {E : Expr} {args : Array Handle} {As : Array Expr}
    {n d : Nat} (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeWF2 memoNever st e args 0 n d = some (r, st'))
    (hwt : t.WF) (hxt : Ext st' t) :
    instRevRangeWF2 memoNever t e args 0 n d = some (r, t) := by
  have hx : Ext st t := Ext.trans (range_ext hwf he ha hrun) hxt
  unfold instRevRangeWF2 at hrun ⊢
  simp only at hrun ⊢
  rw [lbrCut_ext hx he d]
  split at hrun
  · rename_i h0
    cases hrun
    simp only [h0, ↓reduceIte]
  · rename_i h0
    simp only [h0, ↓reduceIte]
    split at hrun
    · rename_i hc
      cases hrun
      simp [hc]
    · rename_i hc
      simp only [hc]
      split at hrun
      · rename_i hd
        simp only [hd, ↓reduceIte]
        split at hrun
        · rename_i w hq
          cases hrun
          have hst := instRevGo_stable (As := As) (Nat.min_le_right n args.size) (min n args.size - 0)
            (Nat.sub_le _ _) e d { st := st } E r w hd (by simpa using hc) ⟨hwf, ha, MemoOK.empty _ _⟩ he hq
            { st := t } hwt hxt
          simp only [Nat.sub_zero] at hst
          simp [hst]
        · cases hrun
      · cases hrun

/-! ## The key of a call -/

/-- **The key words of a call** `(e, vs, d)` as the written top level forms them, for `1 ≤ |vs| ≤ 4` (`none`
otherwise): the first word is `(k + 8 d) · 2^32 + e` with `k = |vs|`; the entries `vs = [v₀, …, v_{k-1}]` (in the
order of the argument cells, `v_{k-1}` the cell just below the top) fill the second word from `v_{k-1}`, two per
word, the higher cell in the high half, and the third word with what is left (`0` when nothing is left). -/
def imKeyN (e d : Nat) : List Nat → Option (Nat × Nat × Nat)
  | [a] => some ((1 + 8 * d) * 2 ^ 32 + e, a, 0)
  | [a, b] => some ((2 + 8 * d) * 2 ^ 32 + e, b * 2 ^ 32 + a, 0)
  | [a, b, c] => some ((3 + 8 * d) * 2 ^ 32 + e, c * 2 ^ 32 + b, a)
  | [a, b, c, x] => some ((4 + 8 * d) * 2 ^ 32 + e, x * 2 ^ 32 + c, b * 2 ^ 32 + a)
  | _ => none

/-- The first key word of a call is never 0 (the count `k ≥ 1` sits above the term handle). -/
theorem imKeyN_w0_ne {e d : Nat} {vs : List Nat} {K : Nat × Nat × Nat} (hk : imKeyN e d vs = some K) :
    K.1 ≠ 0 := by
  match vs, hk with
  | [_], hk => simp only [imKeyN, Option.some.injEq] at hk; subst hk; simp; omega
  | [_, _], hk => simp only [imKeyN, Option.some.injEq] at hk; subst hk; simp; omega
  | [_, _, _], hk => simp only [imKeyN, Option.some.injEq] at hk; subst hk; simp; omega
  | [_, _, _, _], hk => simp only [imKeyN, Option.some.injEq] at hk; subst hk; simp; omega

/-- **The key is injective** on terms and entries below `2^32` and cursors below the saturation: two calls with
the same key words are the same call. -/
theorem imKeyN_inj {e d e' d' : Nat} {vs vs' : List Nat} {K : Nat × Nat × Nat}
    (he : e < 2 ^ 32) (he' : e' < 2 ^ 32) (_hd : d < satLbr) (_hd' : d' < satLbr)
    (hv : ∀ v ∈ vs, v < 2 ^ 32) (hv' : ∀ v ∈ vs', v < 2 ^ 32)
    (hk : imKeyN e d vs = some K) (hk' : imKeyN e' d' vs' = some K) :
    e = e' ∧ d = d' ∧ vs = vs' := by
  have hs : satLbr = 65535 := rfl
  match vs, vs', hk, hk' with
  | [a], [a'], hk, hk' =>
    simp only [imKeyN, Option.some.injEq] at hk hk'; subst hk
    simp only [Prod.mk.injEq] at hk'
    refine ⟨by omega, by omega, by simp; omega⟩
  | [a, b], [a', b'], hk, hk' =>
    simp only [imKeyN, Option.some.injEq] at hk hk'; subst hk
    simp only [Prod.mk.injEq] at hk'
    have := hv a (by simp); have := hv b (by simp); have := hv' a' (by simp); have := hv' b' (by simp)
    refine ⟨by omega, by omega, by simp; omega⟩
  | [a, b, c], [a', b', c'], hk, hk' =>
    simp only [imKeyN, Option.some.injEq] at hk hk'; subst hk
    simp only [Prod.mk.injEq] at hk'
    have := hv a (by simp); have := hv b (by simp); have := hv c (by simp)
    have := hv' a' (by simp); have := hv' b' (by simp); have := hv' c' (by simp)
    refine ⟨by omega, by omega, by simp; omega⟩
  | [a, b, c, x], [a', b', c', x'], hk, hk' =>
    simp only [imKeyN, Option.some.injEq] at hk hk'; subst hk
    simp only [Prod.mk.injEq] at hk'
    have := hv a (by simp); have := hv b (by simp); have := hv c (by simp); have := hv x (by simp)
    have := hv' a' (by simp); have := hv' b' (by simp); have := hv' c' (by simp); have := hv' x' (by simp)
    refine ⟨by omega, by omega, by simp; omega⟩
  | [_], [_, _], hk, hk' | [_], [_, _, _], hk, hk' | [_], [_, _, _, _], hk, hk'
  | [_, _], [_], hk, hk' | [_, _], [_, _, _], hk, hk' | [_, _], [_, _, _, _], hk, hk'
  | [_, _, _], [_], hk, hk' | [_, _, _], [_, _], hk, hk' | [_, _, _], [_, _, _, _], hk, hk'
  | [_, _, _, _], [_], hk, hk' | [_, _, _, _], [_, _], hk, hk' | [_, _, _, _], [_, _, _], hk, hk' =>
    simp only [imKeyN, Option.some.injEq] at hk hk'; subst hk
    simp only [Prod.mk.injEq] at hk'
    omega

/-! ## The slot invariant -/

/-- Word `c` (`0 ≤ c < 4`) of slot `i` of the table's word list, as a number (`0` past the list's end). -/
def slotW (ws : List (BitVec 64)) (i c : Nat) : Nat := (ws.getD (4 * i + c) 0).toNat

/-- **The invariant of the cross-call instantiation memo** at the store `st`, over the table's 64-bit words `ws`
(slot `i` = words `4i .. 4i+3`): for every slot and every call `(e, vs, d)` (term and entries below `2^32`, cursor
below the saturation) whose key words are the slot's first three words, the call's term and entries decode in
`st`, and the memo-free top level answers the slot's fourth word from `st` and leaves `st` unchanged. -/
def IMInv (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ (i e d : Nat) (vs : List Nat), e < 2 ^ 32 → d < satLbr → (∀ v ∈ vs, v < 2 ^ 32) →
    imKeyN e d vs = some (slotW ws i 0, slotW ws i 1, slotW ws i 2) →
    (∃ E As, st.decodeE e = some E ∧ ArgsDec st vs.toArray As) ∧
      instRevRangeWF2 memoNever st e vs.toArray 0 vs.length d = some (slotW ws i 3, st)

/-- **A hit is the memo-free walk's answer with the store unchanged** (the post of the top level's contract on the
hit path: the handle read from the slot, the store as it was). -/
theorem IMInv.hit {st : Store} {ws : List (BitVec 64)} (hm : IMInv st ws) {i e d : Nat} {vs : List Nat}
    (he : e < 2 ^ 32) (hd : d < satLbr) (hv : ∀ v ∈ vs, v < 2 ^ 32)
    (hk : imKeyN e d vs = some (slotW ws i 0, slotW ws i 1, slotW ws i 2)) :
    instRevRangeWF2 memoNever st e vs.toArray 0 vs.length d = some (slotW ws i 3, st) :=
  (hm i e d vs he hd hv hk).2

/-- **The invariant survives growth of the store** (by the re-walk lemma). -/
theorem IMInv.ext {st t : Store} {ws : List (BitVec 64)} (hm : IMInv st ws) (hwf : st.WF) (hwt : t.WF)
    (hx : Ext st t) : IMInv t ws := by
  intro i e d vs he hd hv hk
  obtain ⟨⟨E, As, hdec, ha⟩, hrun⟩ := hm i e d vs he hd hv hk
  refine ⟨⟨E, As, decodeE_ext hx hdec, ha.ext hx⟩, ?_⟩
  exact range_rewalk hwf hdec ha hrun hwt hx

/-- **The miss's write keeps the invariant.** From a store `st` with the invariant, a call `(e, vs, d)` whose term
and entries decode, whose memo-free top level returns `r` and leaves `st'`, and a table `ws'` that differs from
`ws` only in slot `i`, where it holds the call's key words and `r` in its fourth word: the invariant holds at
`st'` for `ws'`. -/
theorem IMInv.write {st st' : Store} {ws ws' : List (BitVec 64)} (hm : IMInv st ws) (hwf : st.WF) (hwf' : st'.WF)
    {e d r i : Nat} {vs : List Nat} {E : Expr} {As : Array Expr}
    (he : e < 2 ^ 32) (hd : d < satLbr) (hv : ∀ v ∈ vs, v < 2 ^ 32)
    (hdec : st.decodeE e = some E) (ha : ArgsDec st vs.toArray As)
    (hrun : instRevRangeWF2 memoNever st e vs.toArray 0 vs.length d = some (r, st'))
    (hk : imKeyN e d vs = some (slotW ws' i 0, slotW ws' i 1, slotW ws' i 2))
    (hr : slotW ws' i 3 = r)
    (hother : ∀ j, j ≠ i → ∀ c, c < 4 → slotW ws' j c = slotW ws j c) :
    IMInv st' ws' := by
  have hx : Ext st st' := range_ext hwf hdec ha hrun
  intro j e₁ d₁ vs₁ he₁ hd₁ hv₁ hk₁
  by_cases hji : j = i
  · subst hji
    obtain ⟨rfl, rfl, rfl⟩ := imKeyN_inj he he₁ hd hd₁ hv hv₁ hk hk₁
    refine ⟨⟨E, As, decodeE_ext hx hdec, ha.ext hx⟩, ?_⟩
    rw [hr]
    exact range_rewalk hwf hdec ha hrun hwf' (Ext.refl _)
  · have hk₀ : imKeyN e₁ d₁ vs₁ = some (slotW ws j 0, slotW ws j 1, slotW ws j 2) := by
      rw [← hother j hji 0 (by omega), ← hother j hji 1 (by omega), ← hother j hji 2 (by omega)]; exact hk₁
    have h := (IMInv.ext hm hwf hwf' hx) j e₁ d₁ vs₁ he₁ hd₁ hv₁ hk₀
    rw [hother j hji 3 (by omega)]
    exact h

/-- **A hit of the one-value top level** (instantiate1 shares the bulk walk's key at one entry): the slot's result
is `inst1W`'s answer with the store unchanged. -/
theorem IMInv.hit1 {st : Store} {ws : List (BitVec 64)} (hm : IMInv st ws) (hwf : st.WF) {i e v d : Nat}
    (he : e < 2 ^ 32) (hv : v < 2 ^ 32) (hd : d < satLbr)
    (hdv : (st.decodeE v).isSome) (hde : (st.decodeE e).isSome)
    (hk : imKeyN e d [v] = some (slotW ws i 0, slotW ws i 1, slotW ws i 2)) :
    inst1WF2 st e v d = some (slotW ws i 3, st) :=
  inst1W_of_instRev memoNever hwf hde hdv
    (hm.hit he hd (by simpa using hv) hk)

/-! ## The top levels with the memo, as functions of the store and the table -/

theorem getD_set_eq (l : List (BitVec 64)) (j k : Nat) (a : BitVec 64) :
    (l.set j a).getD k 0 = if j = k ∧ j < l.length then a else l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : j = k
  · subst h1
    by_cases h2 : j < l.length
    · simp [h2]
    · simp [h2]
  · simp [h1]

end ConLecheX86.F2.Prove.Walk.InstMemo
