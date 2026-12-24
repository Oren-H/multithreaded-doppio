import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnWay
import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MkApp2Kids

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid any_absorb binNode bvar_noLP cut_of_jbe cut_of_ne enter_bvar_arg eq_of_range frame2 frame5 hot_call kid_binL kid_binR nocut_of_eq nocut_of_jbe node_at node_span range_of_eq stack_kid stage_tag tag_of_eq units_pos' view_tag1)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
/-- The children of a binder node in the image: units h+1 (the type) and h+2 (the body), inside the image. -/
theorem rbin_units {us : List (BitVec 32)} {h : Nat} {lam : Bool} {ty b : Nat}
    (hf : FieldsOK2 us h (.e (binNode lam ty b))) (hu : h + (Node.e (binNode lam ty b)).units ≤ us.length) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧ h + 3 ≤ us.length := by
  cases lam
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩

/-- The tag byte of a unit through the zero-extension. -/
theorem rbin_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

/-- A decodable handle whose header's tag byte is 1 (`cmpb $1, 0(%r15,%c,4)` equal) is a bound variable. -/
theorem rbin_bv_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) (h : BitVec.setWidth 8 (img.us.getD c 0#32) = 1#8) :
    ∃ i, st.viewE? c = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  have h' : (BitVec.setWidth 64 (img.us.getD c 0#32)).setWidth 8 = BitVec.ofNat 8 1 := by
    rw [rbin_sw8]; exact h
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by omega) ht h')
  exact ⟨i, hv⟩

/-- The argument handle at a position of the argument words. -/
theorem rbin_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [GoMArgs.args, List.getD_eq_getElem?_getD, hi]

/-- An argument handle decodes. -/
theorem rbin_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

variable [XHost]

end ConLecheX86.F2.Prove.Walk.GoN
