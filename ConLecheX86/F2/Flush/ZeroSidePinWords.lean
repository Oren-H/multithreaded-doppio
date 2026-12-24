import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.Hand.Flush.ZeroSidePWCode

open Kraken.X64

namespace ConLecheX86.F2.Flush.ZeroSidePin

open ConLecheX86.F2.Flush.ZeroSide

open Kraken.X64.Parser in
/-- **The file `cap_zero_side.s` is the words routine followed by the side routine that also zeroes LX, WSC, LLQ
and PWM and writes `S_ARENA_LIMIT_APP`** (by `rfl`). -/
theorem fileSplit703 : ConLecheX86.Text.Version37.fn.cap_zero_side
    = ConLecheX86.Prove.Cap16.ZeroSide.code ++ ConLecheX86.Hand.Flush.ZeroSidePW.Side.codePW := by rfl

theorem file_placed_f2 {ro : Program} : ∀ [XHost] [ConLecheX86.Compose.HostOf
    ConLecheX86.Text.Version37.code ro],
    ∃ k, XInfixAt ConLecheX86.Text.Version37.fn.cap_zero_side k := by
  intro _ _
  exact ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_zero_side

/-- **The side routine is placed** at a placement of the file: the right half of the file's split. -/
theorem side_placed_703 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.cap_zero_side k) :
    XInfixAt ConLecheX86.Hand.Flush.ZeroSidePW.Side.codePW (k + ConLecheX86.Prove.Cap16.ZeroSide.code.length) := by
  rw [fileSplit703] at hk
  exact ConLecheX86.Check.Final.xinfix_append_right hk

end ConLecheX86.F2.Flush.ZeroSidePin
