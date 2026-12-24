import ConLecheX86.F2.Prove.Env.TestModelLink
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.M6.BiSlots

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Model.Builtin

namespace ConLecheX86.F2.Prove.Env.Tests

variable {st : Store} {V : EnvV} {env : Env} {hs : List (BitVec 32)}

/-- The handle in the fixed slot `i`. -/
def slotM (hs : List (BitVec 32)) (i : Nat) : Handle := (hs.getD i 0#32).toNat

/-! ## What the slots hold -/

/-- The slot of a well-known name. -/
theorem slot_wk (h : PinsOK st hs) (k : WkN) : st.decodeN (slotM hs k.idx) = some k.name := h.name (gN_wk k)

theorem slot_nat (h : PinsOK st hs) : st.decodeN (slotM hs 3) = some natName := slot_wk h .natName
theorem slot_natZero (h : PinsOK st hs) : st.decodeN (slotM hs 4) = some natZeroName := slot_wk h .natZeroName
theorem slot_natSucc (h : PinsOK st hs) : st.decodeN (slotM hs 5) = some natSuccName := slot_wk h .natSuccName
theorem slot_string (h : PinsOK st hs) : st.decodeN (slotM hs 16) = some stringName := slot_wk h .stringName
theorem slot_list (h : PinsOK st hs) : st.decodeN (slotM hs 18) = some listName := slot_wk h .listName
theorem slot_listNil (h : PinsOK st hs) : st.decodeN (slotM hs 19) = some listNilName := slot_wk h .listNilName
theorem slot_listCons (h : PinsOK st hs) : st.decodeN (slotM hs 20) = some listConsName := slot_wk h .listConsName
theorem slot_byteArray (h : PinsOK st hs) : st.decodeN (slotM hs 94) = some byteArrayName := slot_wk h .byteArrayName
theorem slot_byteArrayMk (h : PinsOK st hs) : st.decodeN (slotM hs 95) = some byteArrayMkName :=
  slot_wk h .byteArrayMkName
theorem slot_array (h : PinsOK st hs) : st.decodeN (slotM hs 96) = some arrayName := slot_wk h .arrayName
theorem slot_arrayMk (h : PinsOK st hs) : st.decodeN (slotM hs 97) = some arrayMkName := slot_wk h .arrayMkName
theorem slot_uint8 (h : PinsOK st hs) : st.decodeN (slotM hs 98) = some uint8Name := slot_wk h .uint8Name
theorem slot_stringOfByteArray (h : PinsOK st hs) : st.decodeN (slotM hs 100) = some stringOfByteArrayName :=
  slot_wk h .stringOfByteArrayName
theorem slot_bitVec (h : PinsOK st hs) : st.decodeN (slotM hs 1701) = some bitVecName := slot_wk h .bitVecName
theorem slot_fin (h : PinsOK st hs) : st.decodeN (slotM hs 1702) = some finName := slot_wk h .finName

/-- A term slot of `litSlots`. -/
theorem slot_lit (h : PinsOK st hs) {i : Nat} {e : Expr} (hp : (i, BV.e e) ∈ litSlots) (hx : e.hasFvar = false := by first | rfl | decide) :
    st.decodeE (slotM hs i) = some e := by
  refine h.expr ?_ hx
  obtain ⟨g, hg, -, -⟩ := gRun_some
  have hH : gH = g.H := by unfold gH; rw [hg]
  rw [hH]
  exact gE_of_rdS (litSlot_at hg hp)

/-- The term `Nat`. -/
theorem slot_tyNat (h : PinsOK st hs) : st.decodeE (slotM hs 69) = some (.const natName []) :=
  slot_lit h (by simp [litSlots])
/-- The term `Sort 1`. -/
theorem slot_tyType (h : PinsOK st hs) : st.decodeE (slotM hs 73) = some (.sort (.succ .zero)) :=
  slot_lit h (by simp [litSlots])
theorem natSuccTy_ok :
    ((runG biStrs biSteps ⟨emptyG, []⟩).map fun g =>
      decide (rdS g.H 74 = some (.e (.forallE (.const natName []) (.const natName []))))) = some true := by
  decide +kernel

/-- The type `Nat → Nat`. -/
theorem slot_tyNatSucc (h : PinsOK st hs) :
    st.decodeE (slotM hs 74) = some (.forallE (.const natName []) (.const natName [])) := by
  refine h.expr ?_
  obtain ⟨g, hg, -, -⟩ := gRun_some
  have hH : gH = g.H := by unfold gH; rw [hg]
  have ho := natSuccTy_ok
  unfold gRun at hg
  rw [hg] at ho
  simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at ho
  rw [hH]
  exact gE_of_rdS ho
/-- The type `Nat → Char`. -/
theorem slot_tyCharOfNat (h : PinsOK st hs) :
    st.decodeE (slotM hs 75) = some (.forallE (.const natName []) (.const charName [])) :=
  slot_lit h (by simp [litSlots])
/-- The type `List.{0} Char → String`. -/
theorem slot_tyOfList (h : PinsOK st hs) :
    st.decodeE (slotM hs 76) = some (.forallE listCharTy (.const stringName [])) :=
  slot_lit h (by simp [litSlots, listCharTy])

/-! ## The routines' answers -/

/-- **`nat_lit_ok` answers `natLitSupported env`.** -/
theorem natLit_slots (hwf : st.WF) (hV : EnvOKV st V env) (h : PinsOK st hs) :
    natLitM st V (slotM hs 3) (slotM hs 4) (slotM hs 5) (slotM hs 73) (slotM hs 69) (slotM hs 74) =
      natLitSupported env :=
  natLitM_eq hwf hV (slot_nat h) (slot_natZero h) (slot_natSucc h) (slot_tyType h) (slot_tyNat h) (slot_tyNatSucc h)

/-- **`str_table_ok` answers `strTableOk env`.** -/
theorem strTable_slots (hwf : st.WF) (hV : EnvOKV st V env) (h : PinsOK st hs) :
    tableM st V (slotM hs 16) 1 (slotM hs 100) 2 = strTableOk env :=
  tableM_str hwf hV (slot_string h) (slot_stringOfByteArray h)

/-- **`byte_tower_ok` answers `byteTowerOk env`.** -/
theorem byteTower_slots (hwf : st.WF) (hV : EnvOKV st V env) (hB : BodiesOK st V) (h : PinsOK st hs) :
    byteTowerM st V (slotM hs 98) (slotM hs 1701) (slotM hs 1702) (slotM hs 69) = byteTowerOk env :=
  byteTowerM_eq hwf hV hB (slot_uint8 h) (slot_bitVec h) (slot_fin h) (slot_tyNat h)

/-- Tests in turn: the first that is false answers `false`, a give-up gives up. -/
def allM : List (Option Bool) → Option Bool
  | [] => some true
  | some true :: l => allM l
  | some false :: _ => some false
  | none :: _ => none

theorem allM_some : ∀ l : List Bool, allM (l.map some) = some (l.all id)
  | [] => rfl
  | true :: l => by rw [List.map_cons, allM, allM_some l]; simp
  | false :: l => by rw [List.map_cons, allM]; simp

/-- **What `byte_arr_ok` computes**: `nat_lit_ok`, then `lit_name_ok` at the eight names in the code's order. -/
def byteArrM (st : Store) (V : EnvV) (hs : List (BitVec 32)) : Option Bool :=
  allM [some (natLitM st V (slotM hs 3) (slotM hs 4) (slotM hs 5) (slotM hs 73) (slotM hs 69) (slotM hs 74)),
    nameOkM st V (slotM hs 94), nameOkM st V (slotM hs 95), nameOkM st V (slotM hs 96), nameOkM st V (slotM hs 97),
    nameOkM st V (slotM hs 98), nameOkM st V (slotM hs 18), nameOkM st V (slotM hs 19), nameOkM st V (slotM hs 20)]

/-- **`lit_name_ok` at a slot answers `litShapeOk` of the constant stored at the slot's name.** -/
theorem nameOk_slot (hV : EnvOKV st V env) {i : Nat} {N : Name} (h : st.decodeN (slotM hs i) = some N) :
    nameOkM st V (slotM hs i) = some (nameOk env N) := nameOkM_eq hV h

/-- **`byte_arr_ok` answers `byteArraySupported env`.** -/
theorem byteArr_slots (hwf : st.WF) (hV : EnvOKV st V env) (h : PinsOK st hs) :
    byteArrM st V hs = some (byteArraySupported env) := by
  rw [byteArraySupported_eq]
  unfold byteArrM
  rw [natLit_slots hwf hV h, nameOk_slot hV (slot_byteArray h), nameOk_slot hV (slot_byteArrayMk h),
    nameOk_slot hV (slot_array h), nameOk_slot hV (slot_arrayMk h), nameOk_slot hV (slot_uint8 h),
    nameOk_slot hV (slot_list h), nameOk_slot hV (slot_listNil h), nameOk_slot hV (slot_listCons h)]
  refine (allM_some [_, _, _, _, _, _, _, _, _]).trans ?_
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_assoc]

/-! ## The tables of the environment's image -/

/-- **Every table that the view finds has a body for each field**, when the environment's words stand for the view. -/
theorem bodiesOK_of_rep {img : ConLecheX86.Prove.Store.StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) : BodiesOK st V := by
  intro T t ht
  unfold EnvV.findTableV at ht
  split at ht
  · have hm := List.mem_of_find?_eq_some ht
    rw [List.mem_reverse, hr.tables, List.mem_filterMap] at hm
    obtain ⟨k, -, hk⟩ := hm
    unfold ConLecheX86.Prove.Env.tableOfK at hk
    split at hk
    · split at hk
      · simp only [Option.some.injEq] at hk
        subst hk
        simp [ConLecheX86.Prove.Env.tableAt]
      · cases hk
    · cases hk
  · cases ht

end ConLecheX86.F2.Prove.Env.Tests
