import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb bvar_noLP cut_of_jbe enter_bvar_arg frame3 nocut_of_jbe node_at node_span stack_kid stage_word tag_of_eq view_tag1 wpS_open2')

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-! ## Facts the three regions share -/

omit [XHost] in
/-- The low byte of a unit, zero-extended to 64 bits first or not. -/
theorem af_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

omit [XHost] in
/-- A node whose header unit has the low byte 1 (`cmpb $1, 0(%r15,%r,4); je` taken) is a bound variable. -/
theorem af_tag1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {E : Expr}
    (hd : st.decodeE h = some E) (h1 : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) :
    ∃ i, st.viewE? h = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by decide) ht ((af_sw8 _).trans h1))
  exact ⟨i, hv⟩

omit [XHost] in
/-- The argument handles read at an index below their count. -/
theorem af_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [GoMArgs.args, List.getD_eq_getElem?_getD, hi]

/-! ## `appFc`: the first child cut -/

/-! ## A call of `st_mk_app_swk` from the app arm's frame -/

/-! ## The argument cells -/

omit [XHost] in
/-- The argument cell `i` of the walk's arguments. -/
theorem app_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [GoMArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- An argument decodes in every store the arguments decode in. -/
theorem app_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

/-! ## The zero flag of `negq` and the one 64-bit compare of the probe -/

end ConLecheX86.F2.Prove.Walk.GoN
