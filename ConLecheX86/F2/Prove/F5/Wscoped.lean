import ConLecheX86.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped

/-- The low 32 bits of the header word are the header unit. -/
theorem lo32_hdrAt (us : List (BitVec 32)) (h : Nat) : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [hdrAt, BitVec.toNat_setWidth]
  have := (us.getD h 0#32).isLt
  show (us.getD h 0#32).toNat % 2 ^ 64 % 2 ^ 32 = (us.getD h 0#32).toNat
  omega

/-- **The F_FVAR bit (bit 8 of the header unit) is the store's `hasFV`** (`HdrOK.fv` on `hdrAt`). -/
theorem rd_fv {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    (BitVec.setWidth 32 (hdrAt us h) &&& 256#32 = 0#32) ↔ st.hasFV h = false := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hfv : (ConLecheX86.Prove.Store.fld (hdrAt us h) 8 1 = 1) = (ent.hdr.fv = true) :=
    (har.node h ent hent).1.fv
  have hh : st.hasFV h = ent.hdr.fv := by
    simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  rw [ConLecheX86.Prove.F5.Wscoped.rd_and256_iff, hh, hfv]
  simp

/-- The tag byte of a live node. -/
theorem rd_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : BitVec.setWidth 8 (hdrAt us h) = BitVec.ofNat 8 (tagOf v) := by
  have ht : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf v := by
    obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
    exact (har.node h ent hent).1.tag
  unfold ConLecheX86.Prove.Store.fld at ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← ht]
  simp

/-- The field units of a live node. -/
theorem rd_fields {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : FieldsOK2 us h v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).2

theorem fv_on {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) (hb : (BitVec.setWidth 32 (hdrAt us h) &&& 256#32 == 0#32) = false) :
    st.hasFV h = true := by
  cases e : st.hasFV h
  · have := (rd_fv har hv).2 e
    rw [this] at hb; simp at hb
  · rfl

/-- A live node's units lie inside the arena units. -/
theorem node_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hn : st.node? h = some v) : h + v.units ≤ img.us.length := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hn
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h5 := hok.arena.len
  simp only [Handle] at *
  omega

/-- A handle that decodes lies inside the arena units with its header and the next two units. -/
theorem kid_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) :
    h + 3 ≤ img.us.length := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Store.live_of_decodeE hd
  have h1 := node_len hok hv
  have h2 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (.e v)
  omega

end ConLecheX86.F2.Prove.F5.Wscoped
