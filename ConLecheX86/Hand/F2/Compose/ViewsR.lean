import ConLecheX86.F2.Compose.Views
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.M4a.IfaceWholeFactsR

open Kraken.X64

namespace ConLecheX86.F2.Compose

open ConLecheX86.Model (Lim2)

open ConLecheX86.F2.Prove.F9.IfaceWhole (IfaceWholeLawsR)

theorem Views.LR (V : Views) : IfaceWholeLawsR V.L2 V.rd V.room V.cap V.preB :=
  ConLecheX86.F2.Link.IfaceWholeFacts.ifaceWholeLawsR V.L2 V.rd V.room V.cap V.preB

end ConLecheX86.F2.Compose
