import ConLecheX86.F2.Prove.F11.WalkArena

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Store.BvarNeg

theorem sext_neg {i : Nat} (hi : i < 65536) : (-BitVec.ofNat 32 i).signExtend 64 = -BitVec.ofNat 64 i := by
  have e : BitVec.ofNat 32 i = (BitVec.ofNat 16 i).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 16 from hi)]
  have e' : BitVec.ofNat 64 i = (BitVec.ofNat 16 i).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 16 from hi)]
  rw [e, e']
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_neg, BitVec.toInt_neg, BitVec.toInt_setWidth, BitVec.toInt_setWidth]
  have := (BitVec.ofNat 16 i).isLt
  simp only [Int.bmod_def]
  lia

theorem neg_of_view {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {i : Nat} (hv : st.viewE? h = some (.bvar i)) (hi : i < 65536) :
    (us.getD (h + 1) 0).signExtend 64 = -BitVec.ofNat 64 i := by
  rw [(ConLecheX86.F2.Prove.F11.viewE_fields har hv).2]
  exact sext_neg hi

end ConLecheX86.F2.Store.BvarNeg
