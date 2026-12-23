import ConLecheX86.Prove.F5c.LiftGap
import ConLecheX86.Prove.View.RBits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F5c.CtAt
open ConLecheX86.Prove.Kept.Fresh (NameOK)
open ConLecheX86.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.Prove.F5c.Lift.Facts
open ConLecheX86.Prove.Kept (cvalRead)

namespace ConLecheX86.Prove.F5c.Lift.Cval

variable [XHost]

omit [XHost] in
/-- The value of a definition's record. -/
theorem defnVal_some {c : CInfoH} {tm : Handle} (h : defnVal c = some tm) :
    ∃ cv hint, c = .defnInfo cv tm hint := by
  cases c <;> simp [defnVal] at h
  subst h; exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F5c.Lift.Cval
