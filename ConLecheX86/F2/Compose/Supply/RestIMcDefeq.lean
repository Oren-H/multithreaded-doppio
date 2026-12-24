import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.RestIMc
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (DefeqAt)

namespace ConLecheX86.F2.Compose.Supply.RestIMcDefeq

/-- **`defeq` at a map's arms table, from the knot's `defeq` at the map** (record: `rest_at`'s field `defeq`). -/
theorem defeq_bridge_closed [XHost] (P : MapAt) (n : Nat) (h : DefeqAt P n) :
    (ConLecheX86.F2.Prove.F9.Arms.defeqCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") :=
  ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.defeq_bridge_at P.M
    (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) h

theorem defeq_bridge_closedH :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      ∀ (P : MapAt) (n : Nat), DefeqAt P n →
      (ConLecheX86.F2.Prove.F9.Arms.defeqCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") :=
  fun P n h => defeq_bridge_closed P n h

end ConLecheX86.F2.Compose.Supply.RestIMcDefeq
