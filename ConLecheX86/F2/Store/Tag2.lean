import ConLecheX86.F2.Store.Views2

open Kraken.X64

namespace ConLecheX86.Prove.Store

open ConLecheX86.Model

theorem tagOf_ne_zero (v : Node) : tagOf v ≠ 0 := by
  unfold tagOf; split <;> simp

theorem tagOf_pos (v : Node) : 0 < tagOf v := Nat.pos_of_ne_zero (tagOf_ne_zero v)

theorem HdrOK.fld_tag_ne_zero {w : BitVec 64} {v : Node} {hd : Hdr} {r : Bool} (hh : HdrOK w v hd r) :
    fld w 0 8 ≠ 0 := by
  rw [hh.tag]; exact tagOf_ne_zero v

theorem fld_hdrAt_tag (us : List (BitVec 32)) (j : Nat) :
    fld (hdrAt us j) 0 8 = (us.getD j 0).toNat % 256 := by
  simp [fld, hdrAt, BitVec.toNat_setWidth]

/-- The low byte of a live node's first unit is its tag. -/
theorem ArenaOK2.tag_byte {st : Store} {us : List (BitVec 32)} (ha : ArenaOK2 st us) {h : Handle} {ent : Entry}
    (hn : st.nodes[h]? = some ent) : (us.getD h 0).toNat % 256 = tagOf ent.node := by
  rw [← fld_hdrAt_tag]; exact (ha.node h ent hn).1.tag

end ConLecheX86.Prove.Store
