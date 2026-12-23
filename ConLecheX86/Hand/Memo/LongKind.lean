import ConLecheX86.Hand.Memo.MemoTable

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.InstMemo

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-- The words per slot. -/
abbrev longW : Nat := 18

/-- The number of pairs beside the oldest one. -/
def longN (k : Nat) : Nat := (k - 1) / 2

/-- The pair of the entries `j` (low half) and `j + 1` (high half). -/
def pairAt (vs : List Nat) (j : Nat) : Nat := vs.getD (j + 1) 0 * 2 ^ 32 + vs.getD j 0

/-- The positions of the key's words at the count `k`: word 0, word 2, then the pairs from the oldest to the newest. -/
def longPos (k : Nat) : List Nat := 0 :: 2 :: (List.range (longN k)).map fun a => 18 - longN k + a

/-- The key's words: the term and the count; the oldest pair; the pair `i = longN k - a` at the place `a`. -/
def longKey (e : Nat) (vs : List Nat) : List Nat :=
  (vs.length * 2 ^ 32 + e) :: pairAt vs 0 ::
    (List.range (longN vs.length)).map fun a => pairAt vs (vs.length - 2 * (longN vs.length - a))

/-- The key of a call at the count `k`: depth 0, a term and entries below `2^32`, 13 to 32 entries. -/
def longKeyOf (k : Nat) (c : InstCall) : Option (List Nat) :=
  if c.e < 2 ^ 32 ∧ c.d = 0 ∧ (∀ v ∈ c.vs, v < 2 ^ 32) ∧ c.vs.length = k ∧ 13 ≤ k ∧ k ≤ 32 then some (longKey c.e c.vs)
  else none

theorem longKeyOf_some {k : Nat} {c : InstCall} {ks : List Nat} (h : longKeyOf k c = some ks) :
    (c.e < 2 ^ 32 ∧ c.d = 0 ∧ (∀ v ∈ c.vs, v < 2 ^ 32) ∧ c.vs.length = k ∧ 13 ≤ k ∧ k ≤ 32) ∧ ks = longKey c.e c.vs := by
  unfold longKeyOf at h
  split at h
  · rename_i hg
    exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

theorem getD_lt {vs : List Nat} (hv : ∀ v ∈ vs, v < 2 ^ 32) (j : Nat) : vs.getD j 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : vs[j]? with
  | none => simp
  | some v => simpa using hv v (List.mem_of_getElem? h)

theorem pairAt_inj {vs vs' : List Nat} (hv : ∀ v ∈ vs, v < 2 ^ 32) (hv' : ∀ v ∈ vs', v < 2 ^ 32) {j : Nat}
    (h : pairAt vs j = pairAt vs' j) : vs.getD j 0 = vs'.getD j 0 ∧ vs.getD (j + 1) 0 = vs'.getD (j + 1) 0 := by
  unfold pairAt at h
  have h1 := getD_lt hv j
  have h2 := getD_lt hv' j
  omega

/-- Two lists of the same count with the same key words are the same list. -/
theorem longKey_vs {e e' : Nat} {vs vs' : List Nat} (hv : ∀ v ∈ vs, v < 2 ^ 32) (hv' : ∀ v ∈ vs', v < 2 ^ 32)
    (hl : vs.length = vs'.length) (h : longKey e vs = longKey e' vs') : vs = vs' := by
  unfold longKey at h
  simp only [List.cons.injEq] at h
  obtain ⟨-, h0, hp⟩ := h
  rw [← hl] at hp
  have hget : ∀ j, vs.getD j 0 = vs'.getD j 0 := by
    intro j
    by_cases hj : j < vs.length
    · by_cases h1 : j ≤ 1
      · have h01 := pairAt_inj hv hv' h0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl
        · exact h01.1
        · exact h01.2
      ·
        have hi : ∃ i, 1 ≤ i ∧ i ≤ longN vs.length ∧ (j = vs.length - 2 * i ∨ j = vs.length - 2 * i + 1) := by
          refine ⟨(vs.length - j + 1) / 2, ?_, ?_, ?_⟩
          · omega
          · unfold longN; omega
          · omega
        obtain ⟨i, hi1, hin, hij⟩ := hi
        have ha : longN vs.length - i < longN vs.length := by omega
        have hq := congrArg (fun l => l.getD (longN vs.length - i) 0) hp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
          at hq
        rw [show longN vs.length - (longN vs.length - i) = i by omega] at hq
        have hpq := pairAt_inj hv hv' hq
        rcases hij with rfl | rfl
        · exact hpq.1
        · exact hpq.2
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  apply List.ext_getElem hl
  intro j h1 h2
  have := hget j
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact this

/-- **The kind of the calls with `k` entries**, 13 to 32, at the depth 0: slots of 18 words, the answer in word 1. -/
def longKind (k : Nat) : MemoKind where
  Call := InstCall
  kpos := longPos k
  rpos := 1
  key := longKeyOf k
  Holds := instHolds
  holds_ext {st t c r} hwf hwt hx h := by
    obtain ⟨⟨E, As, he, ha⟩, hrun⟩ := h
    exact ⟨⟨E, As, decodeE_ext hx he, ha.ext hx⟩, range_rewalk hwf he ha hrun hwt hx⟩
  key_inj {c c' ks} h h' := by
    obtain ⟨⟨he, hd, hv, hk, hk1, hk2⟩, rfl⟩ := longKeyOf_some h
    obtain ⟨⟨he', hd', hv', hk', -, -⟩, hks⟩ := longKeyOf_some h'
    obtain ⟨e, d, vs⟩ := c
    obtain ⟨e', d', vs'⟩ := c'
    simp only at he hd hv hk he' hd' hv' hk' hks
    have hvs := longKey_vs hv hv' (hk.trans hk'.symm) hks
    subst hvs hd hd'
    have h0 : vs.length * 2 ^ 32 + e = vs.length * 2 ^ 32 + e' := (List.cons.inj hks).1
    have hee : e = e' := by omega
    rw [hee]
  key_len {c ks} h := by
    obtain ⟨⟨_, _, _, hk, _, _⟩, rfl⟩ := longKeyOf_some h
    simp only [longKey, longPos, List.length_cons, List.length_map, List.length_range, hk]
  key_head {c ks} h := by
    obtain ⟨⟨_, _, _, hk, hk1, _⟩, rfl⟩ := longKeyOf_some h
    simp only [longKey, List.headD_cons]
    omega

/-- **The third table's invariant**: that of every count. -/
def LongInv (st : Store) (ws : List (BitVec 64)) : Prop := ∀ k, TblInvW (longKind k) longW st ws

theorem LongInv.replicate (st : Store) (m : Nat) : LongInv st (List.replicate m 0) :=
  fun k => TblInvW.replicate (longKind k) longW st m

theorem LongInv.ext {st t : Store} {ws : List (BitVec 64)} (hm : LongInv st ws) (hwf : st.WF) (hx : Ext st t) :
    LongInv t ws := fun k => (hm k).ext hwf hx

/-- **A hit**: the slot's words at the call's positions are its key: the answer word is the call's answer. -/
theorem LongInv.hit {st : Store} {ws : List (BitVec 64)} (hm : LongInv st ws) (hwf : st.WF) {i : Nat} {c : InstCall}
    (hk : longKeyOf c.vs.length c = some (slotKey ws longW (longPos c.vs.length) i)) :
    instHolds st c (slotRes ws longW 1 i) :=
  (hm c.vs.length hwf).hit (K := longKind c.vs.length) (c := c) hk

/-- Word 0 of a key of the count `k` has the count in its upper half. -/
theorem longKey_count {k : Nat} {c : InstCall} {ks : List Nat} (h : longKeyOf k c = some ks) : ks.headD 0 / 2 ^ 32 = k := by
  obtain ⟨⟨he, _, _, hk, _, _⟩, rfl⟩ := longKeyOf_some h
  simp only [longKey, List.headD_cons, hk]
  omega

theorem longPos_lt {k : Nat} (h1 : 13 ≤ k) (h2 : k ≤ 32) : ∀ p ∈ longPos k, p < longW := by
  intro p hp
  unfold longPos at hp
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | rfl | ⟨a, ha, rfl⟩
  · decide
  · decide
  · unfold longN at *; show _ < 18; omega

/-- **A miss's writes keep the invariant**: a growth to `st'`, at which `r` is the call's answer, and a table that differs only in
the words of slot `i`, where the call's key and the answer stand. -/
theorem LongInv.write {st st' : Store} {ws ws' : List (BitVec 64)} (hm : LongInv st ws) (hwf : st.WF) (hx : Ext st st')
    {i r : Nat} {c : InstCall} (hkc : longKeyOf c.vs.length c = some (slotKey ws' longW (longPos c.vs.length) i))
    (hc : instHolds st' c r) (hr : slotRes ws' longW 1 i = r)
    (hother : ∀ n, (n < longW * i ∨ longW * i + longW ≤ n) → ws'.getD n 0 = ws.getD n 0) : LongInv st' ws' := by
  obtain ⟨⟨-, -, -, -, h13, h32⟩, -⟩ := longKeyOf_some hkc
  intro k hwf'
  by_cases hkk : k = c.vs.length
  · subst hkk
    exact (hm c.vs.length hwf).write (K := longKind c.vs.length) hwf hwf' hx (longPos_lt h13 h32) (show 1 < 18 by decide) (c := c) hkc hc
      rfl hr hother
  · intro j c' hk'
    have hh0 : (slotKey ws' longW (longPos c.vs.length) j).headD 0 = (slotKey ws' longW (longPos k) j).headD 0 := rfl
    by_cases hji : j = i
    · subst hji
      have h1 := longKey_count hkc
      have h2 := longKey_count (k := k) (c := c') hk'
      rw [hh0] at h1
      exact absurd (h2.symm.trans h1) hkk
    · have hjn : ∀ m, m < longW → ws'.getD (longW * j + m) 0 = ws.getD (longW * j + m) 0 := by
        intro m hm'
        apply hother
        simp only [longW] at *
        omega
      obtain ⟨⟨-, -, -, -, h13', h32'⟩, -⟩ := longKeyOf_some (k := k) (c := c') hk'
      have hks : slotKey ws' longW (longPos k) j = slotKey ws longW (longPos k) j := by
        unfold slotKey
        apply List.map_congr_left
        intro p hp
        rw [hjn p (longPos_lt h13' h32' p hp)]
      have hrs : slotRes ws' longW 1 j = slotRes ws longW 1 j := by
        unfold slotRes
        rw [hjn 1 (by decide)]
      have hk'' : (longKind k).key c' = some (slotKey ws longW (longPos k) j) := by rw [← hks]; exact hk'
      show instHolds st' c' (slotRes ws' longW 1 j)
      rw [hrs]
      exact (longKind k).holds_ext hwf hwf' hx (hm k hwf j c' hk'')

end ConLecheX86.F2.Prove.Kept.MemoTable
