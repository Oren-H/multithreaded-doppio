module

public import X86WP.Core
public import X86WP.Operand

open Kraken.X64

@[expose] public section

namespace X86WP.Mech

open X86WP

/-- A displacement alone (`0`, `16`): the effective address is the displacement. -/
theorem AddrEq_disp [Kraken.Labels] {regs : Reg64s} {d : Int64} :
    AddrEq regs ⟨none, none, .int64 d⟩ d.toBitVec := by
  intro p
  simp only [AddrExpr.interp, ConstExpr.interp!, Width.bits, Int.zero_add]
  simp only [BitVec.ofInt_toInt, Int64.toInt, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]

end X86WP.Mech
