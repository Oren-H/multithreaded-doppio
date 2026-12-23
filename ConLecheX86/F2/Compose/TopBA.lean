import ConLecheX86.F2.Compose.TopBHF
import ConLecheX86.F2.Compose.Supply.AF2Top
import ConLecheX86.Hand.Own.Top

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Prove.Cap16.FlushAll (PadsAt)

namespace ConLecheX86.F2.Compose.TopB

theorem twoStepF2_A
    (hpads : ∀ [XHost] a, PadsAt ConLecheX86.F2.Compose.ATop.dfOfH a) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_HF ConLecheX86.F2.Compose.ATop.aH ConLecheX86.F2.Compose.ATop.aDF
    ConLecheX86.F2.Compose.ATop.aHstep
    (ConLecheX86.F2.Compose.ATop.aHflush hpads)

end ConLecheX86.F2.Compose.TopB
