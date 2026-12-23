import ConLecheX86.Hand.Memo.InstMemo

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.InstMemo

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-- **A kind of call that the kept memo answers.** -/
structure MemoKind where
  /-- the calls of the kind -/
  Call : Type
  /-- the slot's word positions of the key words, in order -/
  kpos : List Nat
  /-- the slot's word position of the answer -/
  rpos : Nat
  /-- the key words of a call (`none`: the call is not memoized) -/
  key : Call → Option (List Nat)
  /-- `r` is the call's memo-free answer at the store, with the store unchanged -/
  Holds : Store → Call → Nat → Prop
  /-- the kind's re-walk lemma: a growth of a well-formed store to a well-formed store keeps an answer -/
  holds_ext : ∀ {st t : Store} {c : Call} {r : Nat}, st.WF → t.WF → Ext st t → Holds st c r → Holds t c r
  /-- two calls with the same key words are the same call -/
  key_inj : ∀ {c c' : Call} {ks : List Nat}, key c = some ks → key c' = some ks → c = c'
  /-- every key has a word for each key position -/
  key_len : ∀ {c : Call} {ks : List Nat}, key c = some ks → ks.length = kpos.length
  /-- a key's first word is not 0 -/
  key_head : ∀ {c : Call} {ks : List Nat}, key c = some ks → ks.headD 0 ≠ 0

/-- The key words of slot `i` (`W` words per slot, key positions `kp`), as numbers (`0` past the list's end). -/
def slotKey (ws : List (BitVec 64)) (W : Nat) (kp : List Nat) (i : Nat) : List Nat :=
  kp.map fun j => (ws.getD (W * i + j) 0).toNat

/-- The answer word of slot `i` (answer position `rp`), as a number. -/
def slotRes (ws : List (BitVec 64)) (W rp i : Nat) : Nat := (ws.getD (W * i + rp) 0).toNat

/-- **The kept memo's invariant** at the store `st` over the table's words `ws`: every slot whose key words are a
call's key holds the call's memo-free answer at `st`. -/
def TblInv (K : MemoKind) (W : Nat) (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ (i : Nat) (c : K.Call), K.key c = some (slotKey ws W K.kpos i) → K.Holds st c (slotRes ws W K.rpos i)

/-- **The invariant as a kept-table clause carries it**: at a well-formed store (a store step of the knot's view
gives the well-formedness of the store it starts from). -/
def TblInvW (K : MemoKind) (W : Nat) (st : Store) (ws : List (BitVec 64)) : Prop :=
  st.WF → TblInv K W st ws

/-- **A table whose words are all 0 holds the invariant** at every store. -/
theorem TblInv.of_zero {K : MemoKind} {W : Nat} {st : Store} {ws : List (BitVec 64)}
    (hz : ∀ n, (ws.getD n 0).toNat = 0) : TblInv K W st ws := by
  intro i c hk
  have h := K.key_head hk
  have h0 : (slotKey ws W K.kpos i).headD 0 = 0 := by
    unfold slotKey
    cases K.kpos with
    | nil => rfl
    | cons j r => simp only [List.map_cons, List.headD_cons]; exact hz _
  exact (h h0).elim

/-- A zero table holds the invariant (the first call; every flush). -/
theorem TblInv.replicate (K : MemoKind) (W : Nat) (st : Store) (m : Nat) :
    TblInv K W st (List.replicate m 0) := by
  apply TblInv.of_zero
  intro n
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem TblInvW.replicate (K : MemoKind) (W : Nat) (st : Store) (m : Nat) :
    TblInvW K W st (List.replicate m 0) :=
  fun _ => TblInv.replicate K W st m

/-- **Every growth of a well-formed store keeps the invariant.** -/
theorem TblInv.ext {K : MemoKind} {W : Nat} {st t : Store} {ws : List (BitVec 64)} (hm : TblInv K W st ws)
    (hwf : st.WF) (hwt : t.WF) (hx : Ext st t) : TblInv K W t ws :=
  fun i c hk => K.holds_ext hwf hwt hx (hm i c hk)

theorem TblInvW.ext {K : MemoKind} {W : Nat} {st t : Store} {ws : List (BitVec 64)} (hm : TblInvW K W st ws)
    (hwf : st.WF) (hx : Ext st t) : TblInvW K W t ws :=
  fun hwt => (hm hwf).ext hwf hwt hx

/-- **A hit**: a call whose key words are slot `i`'s has the slot's answer word as its memo-free answer. -/
theorem TblInv.hit {K : MemoKind} {W : Nat} {st : Store} {ws : List (BitVec 64)} (hm : TblInv K W st ws)
    {i : Nat} {c : K.Call} (hk : K.key c = some (slotKey ws W K.kpos i)) : K.Holds st c (slotRes ws W K.rpos i) :=
  hm i c hk

/-- **A miss's writes keep the invariant**: from a store `st` with the invariant, a growth to the well-formed `st'`
at which `r` is the call `c`'s answer, and a table `ws'` that differs from `ws` only in the words of slot `i`, where
it holds `c`'s key words and the answer `r`: the invariant holds at `st'` for `ws'`. -/
theorem TblInv.write {K : MemoKind} {W : Nat} {st st' : Store} {ws ws' : List (BitVec 64)}
    (hm : TblInv K W st ws) (hwf : st.WF) (hwf' : st'.WF) (hx : Ext st st') (hW : ∀ p ∈ K.kpos, p < W)
    (hR : K.rpos < W) {i r : Nat} {c : K.Call} {ks : List Nat} (hkc : K.key c = some ks) (hc : K.Holds st' c r)
    (hk : slotKey ws' W K.kpos i = ks) (hr : slotRes ws' W K.rpos i = r)
    (hother : ∀ n, (n < W * i ∨ W * i + W ≤ n) → ws'.getD n 0 = ws.getD n 0) :
    TblInv K W st' ws' := by
  intro j c' hk'
  by_cases hji : j = i
  · subst hji
    rw [hk] at hk'
    have := K.key_inj hkc hk'
    subst this
    rw [hr]; exact hc
  · have hjn : ∀ m, m < W → ws'.getD (W * j + m) 0 = ws.getD (W * j + m) 0 := by
      intro m hm'
      apply hother
      rcases Nat.lt_or_gt_of_ne hji with h | h
      · left
        have : W * j + W ≤ W * i := by
          have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
          simpa [Nat.mul_succ] using this
        omega
      · right
        have : W * i + W ≤ W * j := by
          have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
          simpa [Nat.mul_succ] using this
        omega
    have hks : slotKey ws' W K.kpos j = slotKey ws W K.kpos j := by
      unfold slotKey
      apply List.map_congr_left
      intro m hm'
      rw [hjn m (hW m hm')]
    have hrs : slotRes ws' W K.rpos j = slotRes ws W K.rpos j := by
      unfold slotRes; rw [hjn K.rpos hR]
    rw [hks] at hk'
    rw [hrs]
    exact K.holds_ext hwf hwf' hx (hm j c' hk')

/-! ## Two kinds in one table -/

/-! ## The instantiation memo's kind -/

/-- A call of the instantiation memo: the term `e`, the cursor `d`, the entries `vs` (the bulk top level's
`(e, args, 0, |args|, d)`; `inst1`'s `(e, v, d)` is the call `(e, d, [v])`). -/
structure InstCall where
  e : Nat
  d : Nat
  vs : List Nat

/-- Its key words: `imKeyN`'s three, for a term and entries below `2^32` and a cursor below the saturation. -/
def instKey (c : InstCall) : Option (List Nat) :=
  if c.e < 2 ^ 32 ∧ c.d < satLbr ∧ (∀ v ∈ c.vs, v < 2 ^ 32) then
    (imKeyN c.e c.d c.vs).map fun k => [k.1, k.2.1, k.2.2]
  else none

/-- Its answer: the term and entries decode, and the memo-free top level answers `r` with the store unchanged. -/
def instHolds (st : Store) (c : InstCall) (r : Nat) : Prop :=
  (∃ E As, st.decodeE c.e = some E ∧ ArgsDec st c.vs.toArray As) ∧
    instRevRangeWF2 memoNever st c.e c.vs.toArray 0 c.vs.length c.d = some (r, st)

theorem instKey_some {c : InstCall} {ks : List Nat} (h : instKey c = some ks) :
    c.e < 2 ^ 32 ∧ c.d < satLbr ∧ (∀ v ∈ c.vs, v < 2 ^ 32) ∧
      ∃ k, imKeyN c.e c.d c.vs = some k ∧ ks = [k.1, k.2.1, k.2.2] := by
  unfold instKey at h
  split at h
  · rename_i hg
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hg.1, hg.2.1, hg.2.2, k, hk, rfl⟩
  · cases h

/-- **The instantiation memo's kind.** -/
def instKind : MemoKind where
  Call := InstCall
  kpos := [0, 1, 2]
  rpos := 3
  key := instKey
  Holds := instHolds
  holds_ext {st t c r} hwf hwt hx h := by
    obtain ⟨⟨E, As, he, ha⟩, hrun⟩ := h
    exact ⟨⟨E, As, decodeE_ext hx he, ha.ext hx⟩, range_rewalk hwf he ha hrun hwt hx⟩
  key_inj {c c' ks} h h' := by
    obtain ⟨he, hd, hv, k, hk, rfl⟩ := instKey_some h
    obtain ⟨he', hd', hv', k', hk', hks⟩ := instKey_some h'
    have hkk : k = k' := by
      obtain ⟨a, b, x⟩ := k
      obtain ⟨a', b', x'⟩ := k'
      simp only [List.cons.injEq, and_true] at hks
      obtain ⟨rfl, rfl, rfl⟩ := hks
      rfl
    subst hkk
    obtain ⟨h1, h2, h3⟩ := imKeyN_inj he he' hd hd' hv hv' hk hk'
    cases c; cases c'
    simp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  key_len {c ks} h := by
    obtain ⟨_, _, _, k, _, rfl⟩ := instKey_some h
    rfl
  key_head {c ks} h := by
    obtain ⟨_, _, _, k, hk, rfl⟩ := instKey_some h
    exact imKeyN_w0_ne hk

/-- The instantiation memo's slot is 4 words: three key words and the answer word. -/
abbrev instW : Nat := 4

/-- **The two forms of the instantiation memo's invariant are one**: `IMInv` (over `imKeyN` and `slotW`) is
`TblInv instKind 4`. -/
theorem iminv_iff (st : Store) (ws : List (BitVec 64)) : IMInv st ws ↔ TblInv instKind instW st ws := by
  have hsk : ∀ i, slotKey ws 4 [0, 1, 2] i = [slotW ws i 0, slotW ws i 1, slotW ws i 2] := fun i => rfl
  have hsr : ∀ i, slotRes ws 4 3 i = slotW ws i 3 := fun i => rfl
  constructor
  · intro hm i c hk
    show instHolds st c (slotRes ws 4 3 i)
    have hk' : instKey c = some (slotKey ws 4 [0, 1, 2] i) := hk
    obtain ⟨he, hd, hv, k, hkn, hks⟩ := instKey_some hk'
    rw [hsk] at hks
    obtain ⟨a, b, x⟩ := k
    simp only [List.cons.injEq, and_true] at hks
    obtain ⟨rfl, rfl, rfl⟩ := hks
    rw [hsr]
    exact hm i c.e c.d c.vs he hd hv hkn
  · intro hm i e d vs he hd hv hk
    have hkey : instKey ⟨e, d, vs⟩ = some (slotKey ws 4 [0, 1, 2] i) := by
      rw [hsk]; unfold instKey
      rw [ite_eq_left ⟨he, hd, hv⟩, hk]
      rfl
    have := hm i ⟨e, d, vs⟩ hkey
    exact this

/-! ## The instantiation memo's second kind: five to twelve entries -/

/-- The entries' words, from a list of entries read from the last down: two per word, the first of a pair in the
high half (`a · 2^32 + b`), a last single entry alone. -/
def packW : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: r => (a * 2 ^ 32 + b) :: packW r

theorem packW_length : ∀ l : List Nat, (packW l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [packW]
  | _ :: _ :: r => by simp only [packW, List.length_cons, packW_length r]; omega

/-- Entries below `2^32` are read back from their words, for lists of one length. -/
theorem packW_inj : ∀ (l l' : List Nat), l.length = l'.length → (∀ v ∈ l, v < 2 ^ 32) →
    (∀ v ∈ l', v < 2 ^ 32) → packW l = packW l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [a], [a'], _, _, _, h => by simp only [packW, List.cons.injEq, and_true] at h; rw [h]
  | a :: b :: r, a' :: b' :: r', hl, hv, hv', h => by
    simp only [packW, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hb : b < 2 ^ 32 := hv b (by simp)
    have hb' : b' < 2 ^ 32 := hv' b' (by simp)
    have hab : a = a' ∧ b = b' := by omega
    obtain ⟨rfl, rfl⟩ := hab
    have hr := packW_inj r r' (by simp only [List.length_cons] at hl; omega)
      (fun v hm => hv v (by simp [hm])) (fun v hm => hv' v (by simp [hm])) h2
    rw [hr]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _, _, _ => by simp at hl

/-- **The second table's key words** of the call `(e, d, vs)`: word 0 `(|vs| + 8 d) · 2^32 + e`, then six words of
entries, read from the last entry down, two per word, zeros past the entries. -/
def imKey2 (e d : Nat) (vs : List Nat) : List Nat :=
  ((vs.length + 8 * d) * 2 ^ 32 + e) ::
    (packW vs.reverse ++ List.replicate (6 - (packW vs.reverse).length) 0)

/-- Its key: for a term and entries below `2^32`, a cursor below the saturation and five to twelve entries. -/
def inst2Key (c : InstCall) : Option (List Nat) :=
  if c.e < 2 ^ 32 ∧ c.d < satLbr ∧ (∀ v ∈ c.vs, v < 2 ^ 32) ∧ 5 ≤ c.vs.length ∧ c.vs.length ≤ 12 then
    some (imKey2 c.e c.d c.vs)
  else none

theorem inst2Key_some {c : InstCall} {ks : List Nat} (h : inst2Key c = some ks) :
    (c.e < 2 ^ 32 ∧ c.d < satLbr ∧ (∀ v ∈ c.vs, v < 2 ^ 32) ∧ 5 ≤ c.vs.length ∧ c.vs.length ≤ 12) ∧
      ks = imKey2 c.e c.d c.vs := by
  unfold inst2Key at h
  split at h
  · rename_i hg
    exact ⟨hg, (Option.some.inj h).symm⟩
  · cases h

/-- **The instantiation memo's second kind**: slots of eight words, the key in words 0-3 and 5-7, the answer in
word 4. -/
def inst2Kind : MemoKind where
  Call := InstCall
  kpos := [0, 1, 2, 3, 5, 6, 7]
  rpos := 4
  key := inst2Key
  Holds := instHolds
  holds_ext {st t c r} hwf hwt hx h := by
    obtain ⟨⟨E, As, he, ha⟩, hrun⟩ := h
    exact ⟨⟨E, As, decodeE_ext hx he, ha.ext hx⟩, range_rewalk hwf he ha hrun hwt hx⟩
  key_inj {c c' ks} h h' := by
    obtain ⟨⟨he, hd, hv, hk5, hk12⟩, rfl⟩ := inst2Key_some h
    obtain ⟨⟨he', hd', hv', hk5', hk12'⟩, hks⟩ := inst2Key_some h'
    obtain ⟨e, d, vs⟩ := c
    obtain ⟨e', d', vs'⟩ := c'
    simp only at he hd hv hk5 hk12 he' hd' hv' hk5' hk12' hks
    unfold imKey2 at hks
    simp only [List.cons.injEq] at hks
    obtain ⟨h0, hw⟩ := hks
    have hs : satLbr = 65535 := rfl
    have hee : e = e' ∧ vs.length + 8 * d = vs'.length + 8 * d' := by omega
    obtain ⟨rfl, hkd⟩ := hee
    have hk : vs.length = vs'.length := by omega
    have hdd : d = d' := by omega
    subst hdd
    have hpl : (packW vs.reverse).length = (packW vs'.reverse).length := by
      rw [packW_length, packW_length, List.length_reverse, List.length_reverse, hk]
    have hp : packW vs.reverse = packW vs'.reverse := (List.append_inj hw.symm hpl.symm).1.symm
    have hr := packW_inj vs.reverse vs'.reverse (by simp [hk])
      (fun v hm => hv v (List.mem_reverse.mp hm)) (fun v hm => hv' v (List.mem_reverse.mp hm)) hp
    rw [List.reverse_inj.mp hr]
  key_len {c ks} h := by
    obtain ⟨⟨_, _, _, _, hk12⟩, rfl⟩ := inst2Key_some h
    have hl := packW_length c.vs.reverse
    rw [List.length_reverse] at hl
    simp only [imKey2, List.length_cons, List.length_append, List.length_replicate]
    show _ = 7
    omega
  key_head {c ks} h := by
    obtain ⟨⟨_, _, _, hk5, _⟩, rfl⟩ := inst2Key_some h
    simp only [imKey2, List.headD_cons]
    have : 5 * 2 ^ 32 ≤ (c.vs.length + 8 * c.d) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The second table's slot is 8 words. -/
abbrev inst2W : Nat := 8

/-! ## The knot's kept memo tables -/

/-- **The kind of the knot's first kept memo table**: the instantiation memo's first kind. -/
def keptMemo : MemoKind := instKind

/-- The first kept memo table's words per slot. -/
def keptMemoW : Nat := instW

/-- **The kind of the knot's second kept memo table**: the instantiation memo's second kind. -/
def keptMemo2 : MemoKind := inst2Kind

/-- The second kept memo table's words per slot. -/
def keptMemoW2 : Nat := inst2W

end ConLecheX86.F2.Prove.Kept.MemoTable
