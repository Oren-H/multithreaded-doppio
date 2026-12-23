import ConLecheX86.F2.Compose.FrPost.TwinCarry
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)

open ConLeche ConLecheX86.Model

open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLawsR)

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

open ConLecheX86.Compose.FrPost.TwinCarry (withFront stepXC_meets_withFront flushC_meets_withFront)

namespace ConLecheX86.F2.Compose.FrPost.TwinCarry

section Tie

variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- R copy of `stepXC_meets_twin` with the marking resolve step. -/
theorem stepXC_meets_twinR (l : Int64)
    (h : (ConLecheX86.Prove.F9.ArmX.stepXC
            (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0 l) :
    (ConLecheX86.Prove.F9.ArmX.stepXC
        (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L)).Meets 0 l :=
  stepXC_meets_withFront _ _ l h

/-- R copy of `flushC_meets_twin` with the marking resolve step, at `flushCR`. -/
theorem flushC_meets_twinR (l : Int64)
    (F1 : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (F2 : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L))
    (hFl : F2.Fl = F1.Fl) (hbnd : F2.bnd = F1.bnd) (hTiled : F2.Tiled = F1.Tiled)
    (h : (ConLecheX86.F2.Prove.F9.FlushR.flushCR
            (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) F1).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.FlushR.flushCR
        (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M O L) F2).Meets 0 l :=
  flushCR_meets_withFront _ _ l F1 F2 hFl hbnd hTiled h

end Tie

end ConLecheX86.F2.Compose.FrPost.TwinCarry
