import ConLecheX86.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-- The reservation with its top five words apart, in the stepper's normal form. -/
theorem ig_region5 (q : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 dd) dd =
      memRegion (q - 8#64) 8 ∗ (memRegion (q - 16#64) 8 ∗ (memRegion (q - 24#64) 8 ∗ (memRegion (q - 32#64) 8 ∗
        (memRegion (q - 40#64) 8 ∗ memRegion (q - BitVec.ofNat 64 dd) (dd - 40))))) := by
  have e := il_region5 (q - 40#64) h40 hd
  rw [show q - 40#64 + 40#64 = q by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q - 40#64 + 32#64 = q - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q - 40#64 + 24#64 = q - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q - 40#64 + 16#64 = q - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q - 40#64 + 8#64 = q - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e
  exact e

/-- The reservation below two words, with its top three words apart. -/
theorem ig_region3 (q : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (q - 24#64) 8 ∗ (memRegion (q - 32#64) 8 ∗ (memRegion (q - 40#64) 8 ∗
        memRegion (q - BitVec.ofNat 64 dd) (dd - 40))) := by
  have ea : ∀ n : Nat, n ≤ dd → q - BitVec.ofNat 64 dd = (q - BitVec.ofNat 64 n) - BitVec.ofNat 64 (dd - n) := by
    intro n hn
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := q.isLt; lia
  conv => lhs; rw [ea 16 (by lia)]
  rw [il_top8 (q := q - 16#64) (D := dd - 16) (by lia) (by lia),
    show q - 16#64 - 8#64 = q - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 16 - 8 = dd - 24 by lia,
    il_top8 (q := q - 24#64) (D := dd - 24) (by lia) (by lia),
    show q - 24#64 - 8#64 = q - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 24 - 8 = dd - 32 by lia,
    il_top8 (q := q - 32#64) (D := dd - 32) (by lia) (by lia),
    show q - 32#64 - 8#64 = q - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 32 - 8 = dd - 40 by lia,
    ← ea 40 h40]

/-- The rest of a compound arm's grant with the callee's return cell and the callee's reservation `dd - 48` apart. -/
theorem ig_go_room (q : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (q - 48#64) 8 ∗ memRegion (q - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have e := il_top8 (q := q - 40#64) (D := dd - 40) (by lia) (by lia)
  have ea : q - 40#64 - BitVec.ofNat 64 (dd - 40) = q - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := q.isLt; lia
  rw [ea, show q - 40#64 - 8#64 = q - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 40 - 8 = dd - 48 by lia] at e
  exact e

theorem ig_call48 [XHost] {d : Nat} {r : BitVec 64} (h : StackAt (d + 48) r) (_hd : d + 48 < 2 ^ 64) :
    StackAt d (r - 48#64) := by
  have e : r - 48#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 48) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

variable [XHost]

end ConLecheX86.Prove.F5.InstLift.Go
