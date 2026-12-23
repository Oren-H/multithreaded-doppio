import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Compose.Supply.InitAtEntry
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)

open ConLecheX86.Check

open ConLecheX86.Model

open ConLecheX86.Prove.F9.Top (TopModel)

open ConLecheX86.F2.Prove.F9.IfaceWholeAt (initOf)

namespace ConLecheX86.F2.Compose.Supply.TopModelM3At

variable [XHost]

/-- R copy of `topModelM3At` with the marking resolve step. -/
def topModelM3AtR (I : ConLecheX86.Prove.F9.Decl.Iface) (L2 : Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (_hP : I.P = ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB (initOf M))
    (_hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (_hcap1 : 1 ≤ cap) (_hcap2 : cap ≤ 2 ^ 32) : TopModel where
  I := I

/-- R copy of `topModelM3At_iface` with the marking resolve step. -/
noncomputable def topModelM3At_ifaceR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) : TopModel :=
  topModelM3AtR (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L) L2 M rfl hrd hcap1 hcap2

end ConLecheX86.F2.Compose.Supply.TopModelM3At
