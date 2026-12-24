import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.RestIMc
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.F2.Compose.Bridge.KnotArmsInferM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.InferBridgeAt

theorem infer_bridge_at [XHost] (P : MapAt) (n : Nat)
    (h : ConLecheX86.F2.Compose.Supply.RestIMc.InferAt P n) :
    (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") :=
  ConLecheX86.F2.Compose.Bridge.KnotArmsInferM.infer_bridge_at P.M
    (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) h

theorem infer_bridge_top :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata], ∀ (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.Supply.RestIMc.InferAt P n →
      (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") :=
  fun P n h => infer_bridge_at P n h

end ConLecheX86.F2.Compose.Supply.InferBridgeAt
