import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.ZeroSide
import ConLecheX86.Hand.Flush.ZeroSidePW

open Kraken.X64

namespace ConLecheX86.F2.Flush.ZeroSidePin

open ConLecheX86.F2.Flush.ZeroSide

/-- **The file `cap_zero_side.s` is the words routine followed by the side routine that also zeroes LX, WSC, LLQ
and PWM and writes `S_ARENA_LIMIT_APP`** (by `rfl`). -/
theorem fileSplit703 : ConLecheX86.Text.Version14.fn.cap_zero_side
    = ConLecheX86.Prove.Cap16.ZeroSide.code ++ ConLecheX86.Hand.Flush.ZeroSidePW.Side.codePW := by rfl

theorem file_placed_f2 {ro : Program} : ∀ [XHost] [ConLecheX86.Compose.HostOf
    ConLecheX86.Text.Version14.code ro],
    ∃ k, XInfixAt ConLecheX86.Text.Version14.fn.cap_zero_side k := by
  intro _ _
  exact ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_zero_side

/-- **The side routine is placed** at a placement of the file: the right half of the file's split. -/
theorem side_placed_703 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.cap_zero_side k) :
    XInfixAt ConLecheX86.Hand.Flush.ZeroSidePW.Side.codePW (k + ConLecheX86.Prove.Cap16.ZeroSide.code.length) := by
  rw [fileSplit703] at hk
  exact ConLecheX86.Check.Final.xinfix_append_right hk

/-- **The `cap_zero_words` routine is placed** at the file's own index: the left half of the split. -/
theorem words_placed_703 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.cap_zero_side k) :
    XInfixAt ConLecheX86.Prove.Cap16.ZeroSide.code k := by
  rw [fileSplit703] at hk
  exact ConLecheX86.Check.Final.xinfix_append_left hk

theorem wrap_takeF2 : (ConLecheX86.Text.F2.fn.walk_wrap).take
    ConLecheX86.Prove.Walk.Wrap.code.length = ConLecheX86.Prove.Walk.Wrap.code := by rfl

theorem wrap_placed_f2 :
    ConLecheX86.Prove.Walk.Wrap.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (List.IsPrefix.isInfix (wrap_takeF2 ▸ List.take_prefix _ _))
    ConLecheX86.F2.Flush.Placed.inf_walk_wrap

/-- **`cap_zero_side` meets `zsCPW`** at a placement of the file and of `walk_wrap`'s routine. -/
theorem zero_side_meets_703 [XHost] {k k2 : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.cap_zero_side k)
    (hk2 : XInfixAt ConLecheX86.Prove.Walk.Wrap.code k2) :
    ConLecheX86.Hand.Flush.ZeroSidePW.zsCPW.Meets ConLecheX86.Prove.Cap16.ZeroSide.zsReserve
      (Kraken.Labels.label! "cap_zero_side") :=
  ConLecheX86.Hand.Flush.ZeroSidePW.Side.zsPW_meets_code (side_placed_703 hk)
    (ConLecheX86.Prove.Cap16.ZeroSide.zw_meets_code (words_placed_703 hk))
    (ConLecheX86.Prove.Walk.Wrap.wrap_meets_code hk2)

/-- **The words leaf meets its contract** at a placement of the file. -/
theorem zw_meets_703 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.cap_zero_side k) :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") :=
  ConLecheX86.Prove.Cap16.ZeroSide.zw_meets_code (words_placed_703 hk)

/-- **`cap_zero_side` meets `zsCPW` at the text**, given the equation of the text's file with the file read open. -/
theorem zero_side_meets_pw {ro : Program}
    (hv : ConLecheX86.Text.Version14.fn.cap_zero_side = ConLecheX86.Text.Version14.fn.cap_zero_side) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro],
    ConLecheX86.Hand.Flush.ZeroSidePW.zsCPW.Meets ConLecheX86.Prove.Cap16.ZeroSide.zsReserve
      (Kraken.Labels.label! "cap_zero_side") := by
  intro _ _
  obtain ⟨_, hk⟩ := file_placed_f2 (ro := ro)
  rw [hv] at hk
  obtain ⟨_, hk2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) wrap_placed_f2
  exact zero_side_meets_703 hk hk2

theorem zw_meets_f2 {ro : Program}
    (hv : ConLecheX86.Text.Version14.fn.cap_zero_side = ConLecheX86.Text.Version14.fn.cap_zero_side) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro],
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") := by
  intro _ _
  obtain ⟨_, hk⟩ := file_placed_f2 (ro := ro)
  rw [hv] at hk
  exact zw_meets_703 hk

end ConLecheX86.F2.Flush.ZeroSidePin
