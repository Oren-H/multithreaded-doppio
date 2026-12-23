import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Field
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.Prove.F11.Tbl.CheckTablesHdr

/-- **(1a) the range field**: bits 16..31 of the header word of a live node are `st.lbr h`. -/
theorem hdr_lbr {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, he, -⟩ := live_ent hv
  rw [Store.lbr, hdrD_of_ent he]
  exact (hok.arena.node h ent he).1.lbr

/-- **(1a) the F_FVAR bit**: bit 8 of the header word of a live node is `st.hasFV h`. -/
theorem hdr_fv {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) := by
  obtain ⟨ent, he, -⟩ := live_ent hv
  rw [Store.hasFV, hdrD_of_ent he]
  exact (hok.arena.node h ent he).1.fv

/-- A live node: `1 ≤ h`, `h + 2 ≤ |ws|` (its header and one more word in the arena), `h < 2^32`. -/
theorem live_bounds {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    1 ≤ h ∧ h + 2 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := live_ent hv
  have h1 := hok.wf.span h ent hent
  have h2 := ConLecheX86.Prove.Store.two_le_words ent.node
  have h3 := hok.wf.top_le
  have h4 := hok.wf.cap_le
  have h5 := hok.arena.len
  simp only [Handle] at h1 ⊢
  omega

/-- F_FVAR clear in the header word of a live node (`testl $256` zero): the node has no fvar. -/
theorem nofv_of_bit {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt img.us h) &&& 256#32 = 0#32) : st.hasFV h = false := by
  have e : (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) := hdr_fv hok hv
  generalize ConLecheX86.Prove.Store.hdrAt img.us h = W at hb e
  have h0 : ConLecheX86.Prove.Store.fld W 8 1 = 0 := by
    have := congrArg BitVec.toNat hb
    rw [bit8_toNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
  cases hf : st.hasFV h
  · rfl
  · have : ConLecheX86.Prove.Store.fld W 8 1 = 1 := by rw [e]; exact hf
    omega

/-! ## New: the bit-8 flag and the range field as `ib_check_tables` tests them -/

theorem lo32_hdrAt_ct (us : List (BitVec 32)) (h : Nat) :
    BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt us h) = us.getD h 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.Prove.Store.hdrAt, BitVec.toNat_setWidth]
  have := (us.getD h 0#32).isLt
  show (us.getD h 0#32).toNat % 2 ^ 64 % 2 ^ 32 = (us.getD h 0#32).toNat
  omega

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
