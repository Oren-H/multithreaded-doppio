import ConLecheX86.FlushCone.Cap16.TopEnvFrame

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.EnvFrame

/-- The count half and the `n` handle halves of a list at word offset `off`. -/
theorem halves_list (ws : List (BitVec 64)) (off n : Nat) (h : 2 * off + 1 + n ≤ 2 * ws.length) :
    (halves ws).extract (2 * off) (2 * off + (1 + n)) =
      (halves ws).getD (2 * off) 0 :: (halves ws).extract (2 * off + 1) (2 * off + 1 + n) := by
  have hl := length_halves ws
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    List.drop_eq_getElem_cons (by omega), Nat.add_comm 1 n, List.take_succ_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem addr_list (a : BitVec 64) (off : Nat) :
    a + BitVec.ofNat 64 (4 * (2 * off)) = a + BitVec.ofNat 64 (8 * off) := by
  congr 2; omega

theorem addr_list4 (a : BitVec 64) (off : Nat) :
    a + BitVec.ofNat 64 (4 * (2 * off)) + 4#64 = a + BitVec.ofNat 64 (8 * off + 4) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (4 * (2 * off)) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (8 * off + 4)
  rw [BitVec.ofNat_add_ofNat]; congr 1; omega

/-- **The list's cells out of `EnvCells`**: the count half at `eb + 8 off`, the `n` handle halves from
`eb + 8 off + 4`, and the hole. -/
theorem env_carve_list (S : BitVec 64) (e : EnvImg) (off n : Nat) (h : 2 * off + 1 + n ≤ 2 * e.ews.length) :
    EnvCells S e = (((e.eb + BitVec.ofNat 64 (8 * off)) ↦₃₂ (halves e.ews).getD (2 * off) 0) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (8 * off + 4))
        ((halves e.ews).extract (2 * off + 1) (2 * off + 1 + n)) ∗ EnvHole S e (2 * off) (1 + n))) := by
  rw [env_carve S e (2 * off) (1 + n) (by omega), halves_list e.ews off n h, ConLecheX86.Prove.Store.pointsToWords32_cons,
    addr_list4, addr_list, sepConj_assoc]

/-- **The promoted handles back**: the count half, the new handles and the hole are `EnvCells` of the image
with the handle halves rewritten (the count half is rewritten with itself). -/
theorem env_fill_list (S : BitVec 64) (e : EnvImg) (off : Nat) (hs' : List (BitVec 32))
    (h : 2 * off + 1 + hs'.length ≤ 2 * e.ews.length) :
    (((e.eb + BitVec.ofNat 64 (8 * off)) ↦₃₂ (halves e.ews).getD (2 * off) 0) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (e.eb + BitVec.ofNat 64 (8 * off + 4)) hs' ∗
        EnvHole S e (2 * off) (1 + hs'.length))) =
      EnvCells S (e.setHalves (2 * off) ((halves e.ews).getD (2 * off) 0 :: hs')) := by
  have hlen : ((halves e.ews).getD (2 * off) 0 :: hs').length = 1 + hs'.length := by
    simp only [List.length_cons]; omega
  rw [← env_fill S e (2 * off) _ (by rw [hlen]; omega), hlen, ConLecheX86.Prove.Store.pointsToWords32_cons, addr_list4, addr_list]
  ac_rfl

end ConLecheX86.Prove.Cap16.EnvFrame
