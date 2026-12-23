import ConLecheX86.F2.Compose.Bridge.KnotArmsPcM
import ConLecheX86.F2.Compose.Bridge.MakerKMLz
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsPcM

/-- **`st_mk_lzero`'s arm from the native contract, with no open premise**. -/
theorem mkLZero_bridge_native_closed [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}
    (WL : WholeLaws L2) (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O) {d : Nat}
    (hd : d ≤ ConLecheX86.F2.Prove.F9.Arms.calleeNeed) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l) :
    (ConLecheX86.F2.Prove.F9.Arms.mkLZeroCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  mkLZero_bridge_native_at M O L
    (fun M' {_} WL' {_} {_} hd' hc' => ConLecheX86.F2.Compose.Bridge.MakerKM.lzK_of_nativeM M' WL' hd' hc') WL hO hd hc

end ConLecheX86.F2.Compose.Bridge.KnotArmsPcM
