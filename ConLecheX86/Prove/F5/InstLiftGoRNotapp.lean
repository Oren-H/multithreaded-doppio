import ConLecheX86.Prove.F5.InstLiftGoROut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-- The reservation with its top two words apart. -/
theorem il_region2 (q : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 dd) dd =
      memRegion (q - 8#64) 8 ∗ (memRegion (q - 16#64) 8 ∗ memRegion (q - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [il_top8 (q := q) (by lia) hd]
  rw [il_top8 (q := q - 8#64) (D := dd - 8) (by lia) (by lia), show q - 8#64 - 8#64 = q - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 8 - 8 = dd - 16 := by lia
  have ea : q - 16#64 - BitVec.ofNat 64 (dd - 8 - 8) = q - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := q.isLt
    lia
  rw [ea, e]

/-- `il_region2` at `q = r + 16`, in the stepper's normal form. -/
theorem il_region2' (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [il_region2 _ h16 hd, show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 16#64 - 16#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

variable [XHost]

end ConLecheX86.Prove.F5.InstLift.Go
