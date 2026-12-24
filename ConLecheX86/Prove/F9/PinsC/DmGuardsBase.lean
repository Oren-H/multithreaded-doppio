import ConLecheX86.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.Prove.F9.PinsC.PinTermGuard

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Decl (stack_split frame32)

namespace ConLecheX86.Prove.F9.PinsC.DmBase

open ConLecheX86.Prove.F9.PinsC

/-! ## The ghost steps -/

/-! ## A Bool answer in `rax` (`testl %eax, %eax`) -/

theorem b_false {b : Bool} {w : BitVec 64} (hw : w = if b = true then 1#64 else 0#64)
    (h : BitVec.setWidth 32 w = 0#32) : b = false := by
  subst hw; cases b
  · rfl
  · exact absurd h (by decide)

theorem b_true {b : Bool} {w : BitVec 64} (hw : w = if b = true then 1#64 else 0#64)
    (h : (BitVec.setWidth 32 w == 0#32) = false) : b = true := by
  subst hw; cases b
  · exact absurd h (by decide)
  · rfl

theorem zext32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]

variable [XHost]

/-! ## The return -/

end ConLecheX86.Prove.F9.PinsC.DmBase
