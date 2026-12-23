import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Hand.Prove.F0.PwmLayout

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (at')

namespace ConLecheX86.Hand.Prove.F0.PwmWords

/-- PWM's 64-bit word that `entry_layout` writes: `S_PWM_BASE := W' + M.pwm`. -/
def pwmWordsM (M : LMap) (W : BitVec 64) (_inl : Nat) : List (Nat × BitVec 64) :=
  [(ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, at' W M.pwm)]

/-- Its offset. -/
def pwmOffs : List Nat := [ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE]

end ConLecheX86.Hand.Prove.F0.PwmWords
