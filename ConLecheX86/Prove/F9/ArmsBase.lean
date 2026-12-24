import ConLecheX86.Prove.F9.ArmsIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.Arms

/-! ## The model side -/

/-! ## The stack area -/

/-- The stack area `[lo, r)` split at `r - n`: the part below, and the `n` bytes below `r`. -/
theorem stack_split (lo r : BitVec 64) (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : lo + BitVec.ofNat 64 ((r - BitVec.ofNat 64 n).toNat - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [e1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk : r.toNat - lo.toNat = ((r - BitVec.ofNat 64 n).toNat - lo.toNat) + n := by rw [e1]; omega
  rw [hk, memRegion_split _ _ _ (by omega), e2]

/-! ## Opening a callee's post -/

/-! ## The ends of an `amC` contract -/

variable [XHost] (A : ArmsI)

end ConLecheX86.Prove.F9.Arms
