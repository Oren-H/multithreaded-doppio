import ConLecheX86Text.Version37
import ConLecheX86.F2.FlushCone.Cap16.FlushAllLifts
import ConLecheX86.F2.FlushCone.Cap16.LiftsB11All
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

theorem flushC_meets_capFlush_hot
    (DF : ∀ a : ConLecheX86.Check.CallArgs, DeclFacts2 (L2a a))
    (hpads : ∀ [XHost] a, PadsAt DF a)
    (R : ∀ [XHost], ConLecheX86.F2.Prove.Cap16.Makers54C16.LiftsSHot) :
    ∀ (a : ConLecheX86.Check.CallArgs) [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (flushCR (ConLecheX86.F2.Compose.ValueM.IMc a) (ConLecheX86.F2.Compose.ValueM.LMc DF a)).Meets 0
        (Kraken.Labels.label! "cap_flush") :=
  flushC_meets_capFlush_lifts DF hpads (ConLecheX86.F2.Prove.Cap16.Makers54C16.lifts_of_hot R)

end ConLecheX86.F2.Prove.Cap16.FlushAll
