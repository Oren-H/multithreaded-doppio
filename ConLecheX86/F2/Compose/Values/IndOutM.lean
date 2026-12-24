import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Compose.Values.IndOutOvl
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Values.IndOutM

abbrev WM [X86WP.XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL

noncomputable abbrev KnM [X86WP.XHost] (L2 : Lim2) :
    ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH :=
  ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)

end ConLecheX86.F2.Compose.Values.IndOutM
