import ConLecheX86.F2.Compose.Bridge.MakerKMLz
import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Bridge.KnotArmsPcM.Native
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.MkLZeroAt

theorem mkLZero_armsAt [XHost] (P : MapAt) (n : Nat) {d : Nat} {l : Int64}
    (hd : d ≤ ConLecheX86.F2.Prove.F9.Arms.calleeNeed)
    (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsAt P n)).Meets 0 l :=
  ConLecheX86.F2.Compose.Bridge.KnotArmsPcM.mkLZero_bridge_native_closed P.M
    (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR (viewsAt P.M P.Lw P.is n).WL
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n) hd hc

theorem mkLZero_bridge [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] (P : MapAt) (n : Nat)
    (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero")) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  mkLZero_armsAt P n (Nat.zero_le _) hc

end ConLecheX86.F2.Compose.Supply.MkLZeroAt
