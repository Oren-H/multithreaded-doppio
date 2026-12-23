import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F5c

/-- **The table of kind 14 that the area `ws` holds at the generation `gen`**: slot `i < 2^16` holds the slot's key
and result when its stamp is `gen`, nothing otherwise. -/
def lpTabOf (gen : BitVec 32) (ws : List (BitVec 64)) (i : Nat) : Option (Handle × Handle) :=
  if i < kSlots ∧ wGen ws (kslot ConLecheX86.Prove.F5c.kILP i) = gen then
    some ((wKey ws (kslot ConLecheX86.Prove.F5c.kILP i)).toNat, (wRes ws (kslot ConLecheX86.Prove.F5c.kILP i)).toNat)
  else none

theorem kslot_ilp_lt {j : Nat} (hj : j < kSlots) : 2 * kslot ConLecheX86.Prove.F5c.kILP j + 1 < aWords := by
  show 2 * (14 * kSlots + j) + 1 < 16 * kWords
  simp only [kSlots, kWords] at *
  omega

/-- **The slot write is the model's overwrite**: writing `(key, gen, res)` at slot `j` of kind 14 sets the image's
slot `j` to `(key, res)` and keeps every other slot. -/
theorem lpTabOf_put {gen : BitVec 32} {ws : List (BitVec 64)} (hlen : ws.length = aWords) {j : Nat}
    (hj : j < kSlots) (key : BitVec 64) (res : BitVec 32) (i : Nat) :
    lpTabOf gen (wPut ws (kslot ConLecheX86.Prove.F5c.kILP j) key gen res) i =
      if i = j then some (key.toNat, res.toNat) else lpTabOf gen ws i := by
  have hj' : 2 * kslot ConLecheX86.Prove.F5c.kILP j + 1 < ws.length := by rw [hlen]; exact kslot_ilp_lt hj
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    unfold lpTabOf
    rw [wGen_wPut_same _ _ _ _ _ hj', wKey_wPut_same _ _ _ _ _ hj', wRes_wPut_same _ _ _ _ _ hj']
    simp [hj]
  · rw [if_neg hij]
    have hne : kslot ConLecheX86.Prove.F5c.kILP i ≠ kslot ConLecheX86.Prove.F5c.kILP j := by
      simp only [kslot]; omega
    unfold lpTabOf
    rw [wGen_wPut_ne _ _ _ _ hne, wKey_wPut_ne _ _ _ _ hne, wRes_wPut_ne _ _ _ _ hne]

/-- **A new generation is the empty table**: when no slot of kind 14 is live at `gen`. -/
theorem lpTabOf_dead {gen : BitVec 32} {ws : List (BitVec 64)}
    (hd : MemoOK (fun _ _ => False) ConLecheX86.Prove.F5c.kILP gen ws) : lpTabOf gen ws = fun _ => none := by
  funext i
  unfold lpTabOf
  rw [if_neg]
  rintro ⟨hi, hg⟩
  exact hd i hi hg

/-- The probe's hit: the slot's key word is `h` and its stamp the generation. -/
theorem lpTabOf_some {gen : BitVec 32} {ws : List (BitVec 64)} {j h : Nat} (hj : j < kSlots)
    (hk : wKey ws (kslot ConLecheX86.Prove.F5c.kILP j) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64)
    (hg : wGen ws (kslot ConLecheX86.Prove.F5c.kILP j) = gen) :
    lpTabOf gen ws j = some (h, (wRes ws (kslot ConLecheX86.Prove.F5c.kILP j)).toNat) := by
  unfold lpTabOf
  rw [if_pos ⟨hj, hg⟩, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]

/-- The probe's miss: the key word is not `h` or the stamp is not the generation; then the image's slot holds no
entry of key `h`. -/
theorem lpTabOf_ne {gen : BitVec 32} {ws : List (BitVec 64)} {j h : Nat} (hh : h < 2 ^ 64)
    (hm : wKey ws (kslot ConLecheX86.Prove.F5c.kILP j) ≠ BitVec.ofNat 64 h ∨
      wGen ws (kslot ConLecheX86.Prove.F5c.kILP j) ≠ gen) (r : Handle) :
    lpTabOf gen ws j ≠ some (h, r) := by
  unfold lpTabOf
  split
  · rename_i hc
    intro he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rcases hm with hm | hm
    · apply hm
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]
      exact he.1
    · exact hm hc.2
  · exact fun he => by cases he

/-- **The table's results decode** (what the code needs of a hit: the parent's maker reads the child's answer as an
expression). Weaker than model-ilp's `TabOK` (which says what they decode to); the contract carries it. -/
def LPTabDec (st : Store) (tab : Nat → Option (Handle × Handle)) : Prop :=
  ∀ i k r, tab i = some (k, r) → (st.decodeE r).isSome

theorem LPTabDec.empty (st : Store) : LPTabDec st (fun _ => none) := by
  intro i k r h; cases h

theorem LPTabDec.ext {st st' : Store} {tab : Nat → Option (Handle × Handle)} (h : LPTabDec st tab)
    (hx : Ext st st') : LPTabDec st' tab :=
  fun i k r hi => ConLecheX86.Link.isSome_decodeE_ext hx (h i k r hi)

/-- The slot write keeps the results decoding when the written result decodes. -/
theorem LPTabDec.put {st : Store} {gen : BitVec 32} {ws : List (BitVec 64)} (hlen : ws.length = aWords) {j : Nat}
    (hj : j < kSlots) (h : LPTabDec st (lpTabOf gen ws)) (key : BitVec 64) {res : BitVec 32}
    (hr : (st.decodeE res.toNat).isSome) :
    LPTabDec st (lpTabOf gen (wPut ws (kslot ConLecheX86.Prove.F5c.kILP j) key gen res)) := by
  intro i k r hi
  rw [lpTabOf_put hlen hj] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]; exact hr
  · exact h i k r hi

end ConLecheX86.F2.Prove.F5c
