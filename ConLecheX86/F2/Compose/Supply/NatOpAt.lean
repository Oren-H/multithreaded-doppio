import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9Pins
import ConLecheX86.F2.Compose.Closed.HkindIMc
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.NatOpAt

theorem natOp_at [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]
    (P : MapAt) (n : Nat)
    (hD : (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.natOp_at (ro := ro) P.M P.is n
    (fun {A} T => ConLecheX86.F2.Compose.Values.F9Pins.C16.natOp_of (A := A) T) hD

theorem natOp_at_top : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.F2.Compose.Closed.HkindIMc.RO],
    ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  fun P n hD => natOp_at (ro := ConLecheX86.F2.Compose.Closed.HkindIMc.RO) P n hD

end ConLecheX86.F2.Compose.Supply.NatOpAt
