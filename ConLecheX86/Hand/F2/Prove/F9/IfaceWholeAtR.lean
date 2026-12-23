import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap SepProp

open X86WP (XHost)

open ConLeche

open ConLecheX86.Model

open ConLecheX86.Prove.F0.LayoutMap

open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR)

namespace ConLecheX86.F2.Prove.F9.IfaceWholeAt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- R copy of `ifaceWholeAt` (the marking resolve step). -/
noncomputable def ifaceWholeAtR [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS) : ConLecheX86.Prove.F9.Decl.Iface :=
  { F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L with
    P := ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init }

/-- R copy of `ifaceWholeMapAt` (the marking resolve step). -/
noncomputable def ifaceWholeMapAtR [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLawsR L2 rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface :=
  ifaceWholeAtR M O L (initOf M)

end ConLecheX86.F2.Prove.F9.IfaceWholeAt
