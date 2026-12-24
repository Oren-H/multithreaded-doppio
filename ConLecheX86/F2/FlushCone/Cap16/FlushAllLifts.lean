import ConLecheX86Text.Version30
import ConLecheX86.F2.FlushCone.Cap16.FlushAll
import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.FlushCone.Cap16.PromoteFromGen
import ConLecheX86.F2.FlushCone.Cap16.PromotePrologue
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.F2.FlushCone.Cap16.PromoteFromGenText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

/-- **`cap_promote` at the flush view**, the walk area in its contract, on a host of the text, from the makers' lifts. -/
theorem capPromoteW_pv [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (LF : ConLecheX86.F2.Prove.Cap16.Makers54C16.Lifts) :
    ConLecheX86.F2.Flush.Promote.CapPromoteMeetsW ConLecheX86.F2.Prove.Cap16.Part119.PV := by
  obtain ⟨⟨_, hk⟩, -⟩ := ConLecheX86.F2.Prove.Cap16.Code648PlacedC16.placed8 (ro := ConLecheX86.Text.Version30.rodata)
  obtain ⟨_, hw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Prove.Cap16.Top.Prologue.capPromote_meetsW hk
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hw) (fromGen_pv LF)

theorem flushC_meets_capFlush_lifts
    (DF : ∀ a : CallArgs, DeclFacts2 (L2a a))
    (hpads : ∀ [XHost] a, PadsAt DF a)
    (LF : ∀ [XHost], ConLecheX86.F2.Prove.Cap16.Makers54C16.Lifts) :
    ∀ (a : CallArgs) [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata],
      (flushCR (ConLecheX86.F2.Compose.ValueM.IMc a) (ConLecheX86.F2.Compose.ValueM.LMc DF a)).Meets 0
        (Kraken.Labels.label! "cap_flush") :=
  flushC_meets_capFlush_all DF hpads (capPromoteW_pv LF)

end ConLecheX86.F2.Prove.Cap16.FlushAll
