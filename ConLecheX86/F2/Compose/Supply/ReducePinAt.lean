import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9Pins
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsText

open Kraken.X64

set_option autoImplicit false

open X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.ReducePinAt

theorem reducePin_at_closed [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (P : MapAt) (n : Nat)
    (hD : (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F9.Arms.reducePinCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.reducePin_at (ro := ro) P.M P.is n
    (fun {A} T => ConLecheX86.F2.Compose.Values.F9Pins.C16.reducePin_of (A := A) T) hD

theorem reducePin_at_binder :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata], ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.Arms.reducePinCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  fun P n hD => reducePin_at_closed (ro := ConLecheX86.Text.Version26.rodata) P n hD

end ConLecheX86.F2.Compose.Supply.ReducePinAt
