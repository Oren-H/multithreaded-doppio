import ConLecheX86.Prove.F7.LitSlots
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.LitOk

variable {st : Store} {V : EnvV} {wk : Wk} {hs : List (BitVec 32)}

theorem found_byteLitH (hw : ∀ k : WkN, slotH hs k.idx = wk.get k) : found st V hs (slotsOf 4) = byteLitH st V wk := by
  have h3 : slotH hs 3 = _ := hw .natName
  have h4 : slotH hs 4 = _ := hw .natZeroName
  have h5 : slotH hs 5 = _ := hw .natSuccName
  have h94 : slotH hs 94 = _ := hw .byteArrayName
  have h95 : slotH hs 95 = _ := hw .byteArrayMkName
  have h96 : slotH hs 96 = _ := hw .arrayName
  have h97 : slotH hs 97 = _ := hw .arrayMkName
  have h98 : slotH hs 98 = _ := hw .uint8Name
  have h99 : slotH hs 99 = _ := hw .uint8OfNatName
  have h18 : slotH hs 18 = _ := hw .listName
  have h19 : slotH hs 19 = _ := hw .listNilName
  have h20 : slotH hs 20 = _ := hw .listConsName
  simp only [slotsOf_four, found, natSlots, byteSlots, byteLitH, natLitH, List.cons_append, List.nil_append,
    List.all_cons, List.all_nil, h3, h4, h5, h94, h95, h96, h97, h98, h99, h18, h19, h20, Bool.and_true, Bool.and_assoc]

theorem found_strLitH (hw : ∀ k : WkN, slotH hs k.idx = wk.get k) : found st V hs (slotsOf 2) = strLitH st V wk := by
  have h16 : slotH hs 16 = _ := hw .stringName
  have h100 : slotH hs 100 = _ := hw .stringOfByteArrayName
  have h22 : slotH hs 22 = _ := hw .charOfNatName
  have hb := found_byteLitH (st := st) (V := V) hw
  unfold found at hb ⊢
  rw [slotsOf_two, List.all_append, ← slotsOf_four, hb]
  simp only [strSlots, strLitH, List.all_cons, List.all_nil, h16, h100, h22, Bool.and_true, Bool.and_assoc]

/-- One bit of a word as a one-bit field. -/
theorem fld_one_iff (lr : BitVec 64) (i : Nat) : fld lr i 1 = 1 ↔ lr.getLsbD i = true := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  rfl

/-- **`LitResOK` bit by bit**: the bits of `S_LIT_RES` are the store's literal flags. -/
theorem litResOK_iff {lr : BitVec 64} :
    LitResOK st lr ↔ lr.getLsbD 0 = st.natRes ∧ (lr.getLsbD 1, lr.getLsbD 2) = st.strRes := by
  unfold LitResOK
  rw [fld_one_iff, fld_one_iff, fld_one_iff, ← Bool.eq_iff_iff, ← Bool.eq_iff_iff, ← Bool.eq_iff_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by rw [h1, h2]⟩
  · rintro ⟨h0, h12⟩
    exact ⟨h0, congrArg Prod.fst h12, congrArg Prod.snd h12⟩

end ConLecheX86.Prove.F7.LitOk
