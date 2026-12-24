import ConLecheX86.F2.Prove.Walk.WnMemo

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.Wn

/-- **The number set back by one behind a walk over the same values.** -/
theorem NumReady.again {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (h : NumOK c) (h1 : 1 ≤ c.num) (hi : NInv args n B st c.num c.wn) :
    NumReady args n B st { c with num := c.num - 1, old := 0 } := by
  have e : c.num - 1 + 1 = c.num := by omega
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.num, Nat.zero_le _, h.len, fun _ => ?_⟩
  show NInv args n B st (c.num - 1 + 1) c.wn ∧ NFresh (c.num - 1 + 1) c.wn
  rw [e]
  exact ⟨hi, h.fresh⟩

/-- The word of the number set back by one. -/
theorem numW_pred {N : Nat} (h1 : 1 ≤ N) (h : N < 2 ^ 16) : numW N - 65536#32 = numW (N - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, numW_toNat h, numW_toNat (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

end ConLecheX86.F2.Prove.Walk.Wn
