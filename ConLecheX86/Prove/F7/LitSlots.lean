import ConLecheX86.M4a.Env
import ConLecheX86.M4a.ResWalk
import ConLecheX86.M4a.Names

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Prove.F7.LitOk

/-- The three names of a `Nat` literal, with their H slots. -/
def natSlots : List (Nat × Name) := [(3, natName), (4, natZeroName), (5, natSuccName)]

/-- The nine further names of a byte array literal, with their H slots. -/
def byteSlots : List (Nat × Name) :=
  [(94, byteArrayName), (95, byteArrayMkName), (96, arrayName), (97, arrayMkName), (98, uint8Name),
    (99, uint8OfNatName), (18, listName), (19, listNilName), (20, listConsName)]

/-- The three further names of a string literal, with their H slots. -/
def strSlots : List (Nat × Name) :=
  [(16, stringName), (100, stringOfByteArrayName), (22, charOfNatName)]

/-- The slots a mask looks up: three for mask 1, twelve for mask 4, fifteen for mask 2. -/
def slotsOf (mask : Nat) : List (Nat × Name) :=
  if mask = 1 then natSlots else if mask = 4 then natSlots ++ byteSlots else natSlots ++ byteSlots ++ strSlots

/-- The handle in u32 slot `i` of the H area. -/
def slotH (hs : List (BitVec 32)) (i : Nat) : Handle := (hs.getD i 0#32).toNat

/-- Every slot of `sl` is found at the view. -/
def found (st : Store) (V : EnvV) (hs : List (BitVec 32)) (sl : List (Nat × Name)) : Bool :=
  sl.all fun p => (V.findV st (slotH hs p.1)).isSome

/-- Every slot of `sl` is found in the table (the prefix, no overlay). -/
def foundBase (st : Store) (V : EnvV) (hs : List (BitVec 32)) (sl : List (Nat × Name)) : Bool :=
  sl.all fun p => (V.base.findH st (slotH hs p.1)).isSome

/-- The slots of `sl` hold the handles of their names. -/
def NamesAt (st : Store) (hs : List (BitVec 32)) (sl : List (Nat × Name)) : Prop :=
  ∀ p ∈ sl, st.decodeN (slotH hs p.1) = some p.2

/-- The literal basis at the view: bit 0 of `S_LIT_RES` is set iff the names of a `Nat` literal are found in the
table; bit 1 iff those of a string literal are; bit 2 iff those of a byte array literal are. -/
def LitBasis (st : Store) (V : EnvV) (lr : BitVec 64) (hs : List (BitVec 32)) : Prop :=
  (lr.getLsbD 0 = foundBase st V hs (slotsOf 1)) ∧
    (lr.getLsbD 1, lr.getLsbD 2) = (foundBase st V hs (slotsOf 2), foundBase st V hs (slotsOf 4))

/-- A name found in the table is found at the view (the overlay first, else the table's answer). -/
theorem findV_of_base {st : Store} {V : EnvV} {h : Handle} (hb : (V.base.findH st h).isSome) :
    (V.findV st h).isSome := by
  delta EnvV.findV
  split <;> simp_all

/-- With an empty overlay the view is the table. -/
theorem findV_nil {st : Store} {V : EnvV} (ho : V.ovl = []) (h : Handle) : V.findV st h = V.base.findH st h := by
  delta EnvV.findV; rw [ho]; rfl

theorem found_of_base {st : Store} {V : EnvV} {hs : List (BitVec 32)} {sl : List (Nat × Name)}
    (hb : foundBase st V hs sl = true) : found st V hs sl = true := by
  simp only [foundBase, found, List.all_eq_true] at hb ⊢
  exact fun p hp => findV_of_base (hb p hp)

theorem found_nil {st : Store} {V : EnvV} (ho : V.ovl = []) (hs : List (BitVec 32)) (sl : List (Nat × Name)) :
    found st V hs sl = foundBase st V hs sl := by
  simp only [found, foundBase, findV_nil ho]

theorem slotsOf_one : slotsOf 1 = natSlots := rfl
theorem slotsOf_four : slotsOf 4 = natSlots ++ byteSlots := rfl
theorem slotsOf_two : slotsOf 2 = natSlots ++ byteSlots ++ strSlots := rfl

end ConLecheX86.Prove.F7.LitOk
