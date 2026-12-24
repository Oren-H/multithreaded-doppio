import ConLecheX86.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F10.FrMainLayout

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout

namespace ConLecheX86.F2.Prove.F10.FrMainFlagRead

/-- **The address of directive 21**: `B + n * 4 + c` lies `4 n + c` bytes past `B`. -/
theorem addr4 (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a).toNat = 4 * n + c := by
  have e : a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

/-- **The masked flag byte**: `movzbl` of byte 0 of a unit, then `andl $31`, is the unit's low five bits. -/
theorem ra_flag_u (u : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 u) &&& 31#32) = BitVec.ofNat 32 (u.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

/-- The same, in the form with the shift by `8 * 0` that `MemRd.of_words32_unitU` gives at byte offset 0. -/
theorem ra_flag_u0 (u : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (u >>> (8 * 0))) &&& 31#32) = BitVec.ofNat 32 (u.toNat % 32) := by
  rw [Nat.mul_zero, BitVec.ushiftRight_zero]; exact ra_flag_u u

theorem fm_units_of_decodeN {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle}
    (hd : (st.decodeN h).isSome) : h + NW_NAME ≤ img.us.length := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.F10.FrMainC16.fm_node_of_decodeN hd
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h4 := hok.arena.len
  have h5 : 6 ≤ ent.node.units := by
    rw [he]; unfold Node.units; cases v <;> simp [Node.small, Node.words]
  have h6 : NW_NAME = 6 := ConLecheX86.F2.Prove.F10.FrMainLayout.flag_byte.2.2.2.2.1
  simp only [Handle] at h1 ⊢
  lia

end ConLecheX86.F2.Prove.F10.FrMainFlagRead
