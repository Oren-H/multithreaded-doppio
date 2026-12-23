module

public import X86WP.Rules.Int2

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Isa

open X86WP

/-- The carry (borrow) flag of `sbb`, as the rule library defines it. -/
theorem sbb_cf {w : Width} (b a : w.type) (c : Bool) :
    (Flags.sbb b a c).cf = ((b - a - BitVec.ofNat w.bits c.toNat).unsigned !=
      b.unsigned - a.unsigned - (c.toNat : Int)) := by
  simp only [Flags.sbb, StatusFlags.from_result]

/-- The borrow out of `sbb` at 64 bits: `x - y - c` borrows exactly when `x < y + c`. -/
theorem sbb_cf_64 (x y : BitVec 64) (c : Bool) :
    (Flags.sbb (w := .W64) x y c).cf = decide (x.toNat < y.toNat + c.toNat) := by
  rw [sbb_cf]
  simp only [BitVec.unsigned]
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have e : (x - y - BitVec.ofNat 64 c.toNat).toNat = (x.toNat + 2 ^ 64 * 2 - y.toNat - c.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  show ((((x - y - BitVec.ofNat 64 c.toNat).toNat : Nat) : Int) != (x.toNat : Int) - (y.toNat : Int) -
    (c.toNat : Int)) = _
  rw [e]
  by_cases h : x.toNat < y.toNat + c.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq]; omega

end ConLecheX86.Isa
