import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Extra
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86Text.Checker3C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD DeclShape room stack_split grant_pad_call
  giveUpAt_of wpS_open1 cells_post)

namespace ConLecheX86.Prove.F9.Flush.Code

open ConLecheX86.Prove.F9.Flush

/-- The top 16 bytes below `r` as two words (the pad, the parts' return slot). -/
theorem frame16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 := by
  have := grant_pad_call r 0 (by omega)
  rw [memRegion_zero, sepConj_emp] at this
  exact this

/-- A compare's fall-through (`ja` not taken) is the unsigned `≤`. -/
theorem le_of_ult_false {a b : BitVec 64} (h : b.ult a = false) : a.toNat ≤ b.toNat := by
  first
    | (simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h)
    | (simp [BitVec.ult] at h; omega)

variable [XHost] (I : Iface) (F : FlushI I)

end ConLecheX86.Prove.F9.Flush.Code
