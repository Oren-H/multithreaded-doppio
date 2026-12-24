import ConLecheX86.Prove.F11.Iota.PartsOfModel
import ConLecheX86.Prove.F11.Iota.PartsOfMem
import ConLecheX86.Prove.F11.Iota.PartsOfCode
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)

/-! ## Names -/

section Names

variable {T : TierI}

end Names

/-! ## The frame -/

/-- The frame below the entry's `rsp` (`b = rsp - 72`): the return cell, the four saved registers, the five local
cells `c4 .. c0` (at `b + 32 .. b`). -/
def FrameP (ra : Int64) (t : MachineData) (b : BitVec 64) (c0 c1 c2 c3 c4 : SepProp) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ c4 ∗ c3 ∗ c2 ∗ c1 ∗ c0

/-- An `8 (k + 1)`-byte region is its first word and the rest. -/
theorem sp8 (a : BitVec 64) (n : Nat) (h : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n := memRegion_split a 8 n h

/-- The stack area at the frame of nine words (`[r - 72, r)`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have e1 : r - BitVec.ofNat 64 72 = r - 72#64 := rfl
  have e2 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 64#64 + 8#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e10, sp8 (r - 72#64) 64 (by decide), e2, sp8 (r - 64#64) 56 (by decide), e3,
    sp8 (r - 56#64) 48 (by decide), e4, sp8 (r - 48#64) 40 (by decide), e5, sp8 (r - 40#64) 32 (by decide), e6,
    sp8 (r - 32#64) 24 (by decide), e7, sp8 (r - 24#64) 16 (by decide), e8, sp8 (r - 16#64) 8 (by decide), e9]
  simp only [sepConj_assoc]

/-! ## The cut table -/

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Iota.PartsOf
