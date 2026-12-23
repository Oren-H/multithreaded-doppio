import ConLecheX86.Hand.Memo.MemoTable

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.InstMemo

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-- The bit that names an entry of `inst_lr` in word 0 of a slot. -/
def lrBit (w : BitVec 64) : Bool := decide (w.toNat / 2 ^ 55 % 2 = 1)

/-- The key words of slot `q`. -/
def lrWords (ws : List (BitVec 64)) (q : Nat) : List (BitVec 64) :=
  [0, 1, 2, 3, 5, 6, 7].map fun c => ws.getD (8 * q + c) 0

/-- **The other entries' clause**: every slot with the bit has its meaning. -/
def LrInv (P : List (BitVec 64) → BitVec 64 → Prop) (ws : List (BitVec 64)) : Prop :=
  ∀ q, lrBit (ws.getD (8 * q) 0) = true → P (lrWords ws q) (ws.getD (8 * q + 4) 0)

/-- **The other entries kept**: a slot with the bit is the slot it was. -/
def LrKeep (ws ws' : List (BitVec 64)) : Prop :=
  ∀ q, lrBit (ws'.getD (8 * q) 0) = true → ∀ c, c < 8 → ws'.getD (8 * q + c) 0 = ws.getD (8 * q + c) 0

theorem LrKeep.refl (ws : List (BitVec 64)) : LrKeep ws ws := fun _ _ _ _ => rfl

theorem LrKeep.trans {a b c : List (BitVec 64)} (h1 : LrKeep a b) (h2 : LrKeep b c) : LrKeep a c := by
  intro q hq i hi
  have e0 := h2 q hq 0 (by decide)
  rw [Nat.add_zero] at e0
  rw [h2 q hq i hi]
  exact h1 q (by rw [← e0]; exact hq) i hi

theorem LrInv.mono {P P' : List (BitVec 64) → BitVec 64 → Prop} {ws : List (BitVec 64)} (h : LrInv P ws)
    (hP : ∀ k r, P k r → P' k r) : LrInv P' ws := fun q hq => hP _ _ (h q hq)

/-- Entries kept keep their meaning. -/
theorem LrInv.keep {P : List (BitVec 64) → BitVec 64 → Prop} {ws ws' : List (BitVec 64)} (h : LrInv P ws)
    (hk : LrKeep ws ws') : LrInv P ws' := by
  intro q hq
  have e := hk q hq
  have e0 := e 0 (by decide)
  rw [Nat.add_zero] at e0
  have hw : lrWords ws' q = lrWords ws q := by
    unfold lrWords
    apply List.map_congr_left
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    exact e c (by omega)
  rw [hw, e 4 (by decide)]
  exact h q (by rw [← e0]; exact hq)

theorem getD_replicate_zero (n i : Nat) : (List.replicate n (0 : BitVec 64)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- A zero table has no entry with the bit. -/
theorem LrInv.zero (P : List (BitVec 64) → BitVec 64 → Prop) (n : Nat) : LrInv P (List.replicate n 0) := by
  intro q hq
  rw [getD_replicate_zero] at hq
  exact absurd hq (by decide)

/-- **A kept answer read**: the slot's words are the key, bit and all: the answer word has the meaning. -/
theorem LrInv.read {P : List (BitVec 64) → BitVec 64 → Prop} {ws : List (BitVec 64)} (h : LrInv P ws) {q : Nat}
    {key : List (BitVec 64)} (hk : lrWords ws q = key) (hb : lrBit (ws.getD (8 * q) 0) = true) :
    P key (ws.getD (8 * q + 4) 0) := by
  rw [← hk]; exact h q hb

/-- **An answer kept**: the slot `q` holds the key and the answer, every other slot is as it was. -/
theorem LrInv.write {P : List (BitVec 64) → BitVec 64 → Prop} {ws ws' : List (BitVec 64)} (h : LrInv P ws) {q : Nat}
    {key : List (BitVec 64)} {r : BitVec 64} (hk : lrWords ws' q = key) (hr : ws'.getD (8 * q + 4) 0 = r) (hP : P key r)
    (hout : ∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → ws'.getD n 0 = ws.getD n 0) : LrInv P ws' := by
  intro j hj
  by_cases hjq : j = q
  · subst hjq; rw [hk, hr]; exact hP
  · have e : ∀ c, c < 8 → ws'.getD (8 * j + c) 0 = ws.getD (8 * j + c) 0 := fun c hc => hout _ (by omega)
    have e0 := e 0 (by decide)
    rw [Nat.add_zero] at e0
    have hw : lrWords ws' j = lrWords ws j := by
      unfold lrWords
      apply List.map_congr_left
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact e c (by omega)
    rw [hw, e 4 (by decide)]
    exact h j (by rw [← e0]; exact hj)

/-- Word 0 of a key of the instantiation memo's second kind has not the bit. -/
theorem lrBit_key2 {w : BitVec 64} {c : InstCall} {ks : List Nat} (h : inst2Key c = some ks) (hw : w.toNat = ks.headD 0) :
    lrBit w = false := by
  obtain ⟨⟨he, hd, -, -, h12⟩, rfl⟩ := inst2Key_some h
  have hs : satLbr = 65535 := rfl
  unfold imKey2 at hw
  rw [List.headD_cons] at hw
  unfold lrBit
  rw [hw]
  apply decide_eq_false
  omega

/-- A write of the second kind's entry in slot `q` keeps the other entries. -/
theorem LrKeep.key2 {ws ws' : List (BitVec 64)} {q : Nat} (hb : lrBit (ws'.getD (8 * q) 0) = false)
    (hout : ∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → ws'.getD n 0 = ws.getD n 0) : LrKeep ws ws' := by
  intro j hj c hc
  by_cases hjq : j = q
  · subst hjq; rw [hb] at hj; cases hj
  · exact hout _ (by omega)

/-- **The second kind's own clause under a write of `inst_lr`'s entry** in slot `q`: no key of that kind has the bit. -/
theorem TblInvW.lrWrite {st : Store} {ws ws' : List (BitVec 64)} (h : TblInvW inst2Kind 8 st ws) {q : Nat}
    (hb : lrBit (ws'.getD (8 * q) 0) = true)
    (hout : ∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → ws'.getD n 0 = ws.getD n 0) : TblInvW inst2Kind 8 st ws' := by
  intro hwf j c hk
  by_cases hjq : j = q
  · subst hjq
    have := lrBit_key2 (w := ws'.getD (8 * j) 0) hk rfl
    rw [hb] at this; cases this
  · have e : ∀ c, c < 8 → ws'.getD (8 * j + c) 0 = ws.getD (8 * j + c) 0 := fun c hc => hout _ (by omega)
    have hs : slotKey ws' 8 inst2Kind.kpos j = slotKey ws 8 inst2Kind.kpos j := by
      unfold slotKey
      apply List.map_congr_left
      intro p hp
      rw [e p (by simp only [inst2Kind, List.mem_cons, List.not_mem_nil, or_false] at hp; omega)]
    have hr : slotRes ws' 8 inst2Kind.rpos j = slotRes ws 8 inst2Kind.rpos j := by
      unfold slotRes
      rw [e _ (by show 4 < 8; decide)]
    rw [hr]
    exact h hwf j c (by rw [← hs]; exact hk)

end ConLecheX86.F2.Prove.Kept.MemoTable
