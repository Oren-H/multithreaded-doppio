import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.ZeroSide
import ConLecheX86.F2.Flush.ZeroSidePinWords
import ConLecheX86.F2.Flush.ZeroSeenPin
import ConLecheX86.Hand.Flush.ZeroSideX2

open Kraken.X64

namespace ConLecheX86.F2.Flush.ZeroSidePin

open ConLecheX86.F2.Flush.ZeroSide

theorem wrap_takeF2 : (ConLecheX86.Text.F2.fn.walk_wrap).take
    ConLecheX86.Prove.Walk.Wrap.code.length = ConLecheX86.Prove.Walk.Wrap.code := by rfl

theorem wrap_placed_f2 :
    ConLecheX86.Prove.Walk.Wrap.code <:+: ConLecheX86.Text.Version30.code :=
  List.IsInfix.trans (List.IsPrefix.isInfix (wrap_takeF2 ▸ List.take_prefix _ _))
    ConLecheX86.F2.Flush.Placed.inf_walk_wrap

theorem zero_side_meets_703 [XHost] {k k2 : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.cap_zero_side k)
    (hk2 : XInfixAt ConLecheX86.Prove.Walk.Wrap.code k2)
    (hz : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hc : ConLecheX86.F2.Prove.Kept.SecondX.zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules")) :
    ConLecheX86.Hand.Flush.ZeroSideX2.zsCX2.Meets ConLecheX86.Hand.Flush.ZeroSideX2.zsReserveX2
      (Kraken.Labels.label! "cap_zero_side") :=
  ConLecheX86.Hand.Flush.ZeroSideX2.zsX2_meets_code (side_placed_703 hk)
    hz
    (ConLecheX86.Prove.Walk.Wrap.wrap_meets_code hk2) hc

theorem zero_side_meets_pw {ro : Program}
    (hv : ConLecheX86.Text.Version30.fn.cap_zero_side = ConLecheX86.Text.Version30.fn.cap_zero_side) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ro],
    ConLecheX86.F2.Prove.Kept.SecondX.zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules") →
    ConLecheX86.Hand.Flush.ZeroSideX2.zsCX2.Meets ConLecheX86.Hand.Flush.ZeroSideX2.zsReserveX2
      (Kraken.Labels.label! "cap_zero_side") := by
  intro _ _ hc
  obtain ⟨_, hk⟩ := file_placed_f2 (ro := ro)
  rw [hv] at hk
  obtain ⟨_, hk2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) wrap_placed_f2
  exact zero_side_meets_703 hk hk2 (ConLecheX86.F2.Flush.ZeroSeenPin.zs_meets_f2 (ro := ro)) hc

end ConLecheX86.F2.Flush.ZeroSidePin
