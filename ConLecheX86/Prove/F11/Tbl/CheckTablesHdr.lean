import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Field
import ConLecheX86.M1.LinkBase

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesHdr

theorem live_ent {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  ConLecheX86.Prove.Store.node?_eq_some (WalkPureAux.node_of_viewE hv)

theorem hdrD_of_ent {st : Store} {h : Handle} {ent : Entry} (he : st.nodes[h]? = some ent) :
    st.hdrD h = ent.hdr := by
  simp [Store.hdrD, Store.hdr?, he]

/-- `testl $256` of a header word: bit 8 (F_FVAR), in place. -/
theorem bit8_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32).toNat = ConLecheX86.Prove.Store.fld w 8 1 * 2 ^ 8 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (256 : Nat) % 2 ^ 32 = (2 ^ 1 - 1) * 2 ^ 8 by decide,
    X86WP.Heap.land_shifted_mask _ 1 8 rfl, X86WP.Heap.fld_mod_low (by decide)]
  rfl

theorem fld8_lt (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 8 1 < 2 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

/-! ## New: the bit-8 flag and the range field as `ib_check_tables` tests them -/

/-- The high half of the low 32 bits, masked in place (`andl $0xFFFF0000`): its number. -/
theorem hi16_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 4294901760#32).toNat = ConLecheX86.Prove.Store.fld w 16 16 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4294901760 : Nat) % 2 ^ 32 = (2 ^ 16 - 1) * 2 ^ 16 by decide,
    X86WP.Heap.land_shifted_mask _ 16 16 rfl, X86WP.Heap.fld_mod_low (by decide)]
  rfl

theorem fld16_lt (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 16 16 < 2 ^ 16 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

/-- `cmpl $0xFFFF0000` after the mask: equal iff the range field is `0xFFFF`. -/
theorem hi16_eq_iff (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 4294901760#32 = 4294901760#32) ↔ ConLecheX86.Prove.Store.fld w 16 16 = 65535 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [hi16_toNat] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hi16_toNat, h]; rfl

/-- `shrl $16` after the mask: the range field. -/
theorem hi16_shr (w : BitVec 64) :
    ((BitVec.setWidth 32 w &&& 4294901760#32) >>> 16).toNat = ConLecheX86.Prove.Store.fld w 16 16 := by
  rw [BitVec.toNat_ushiftRight, hi16_toNat, Nat.shiftRight_eq_div_pow]
  simp

/-- A name that decodes still decodes in an extension of the store. -/
theorem liveNm_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeN h).isSome) :
    (st'.decodeN h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeN_ext hx hn]; rfl

end ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
