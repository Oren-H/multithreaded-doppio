import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.Kept.PmPut

/-- The value qword `pm_put__write` forms in `rdx`: `(rdx & 1) | tower << 8`, zero-extended. -/
theorem val_eq {rdx : BitVec 64} {e r : Bool} (hdx : rdx.toNat % 2 = r.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 rdx &&& 1#32 |||
      BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) <<< 8) = PairImg.val e r := by
  have h1 : BitVec.setWidth 32 rdx &&& 1#32 = BitVec.ofNat 32 r.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_one_is_mod]
    have := Bool.toNat_le r
    omega
  rw [h1]
  cases e <;> cases r <;> decide

end ConLecheX86.Prove.Kept.PmPut
