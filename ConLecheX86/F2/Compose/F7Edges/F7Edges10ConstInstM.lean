import ConLecheX86.F2.Compose.Views
import ConLecheX86.Hand.Lx.LiftCinstMX
import ConLecheX86.F2.Prove.F5c.CinstAtText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.F7Edges10

open ConLecheX86.F2.Compose (Views)

variable [XHost]

/-- **The edge `proj_lazy → const_inst_at`** at the view over the map. -/
theorem constInstAtK_of_placed {V : Views} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (hcc : ∀ i0, ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.const_val_at k) :
    (ConLecheX86.Hand.Prove.F7.ConstInst.constInstAtK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_inst_at") :=
  ConLecheX86.F2.Prove.F5c.Lift.CinstM.cinstK_plain_dwM M V.WL
    (fun i0 => ConLecheX86.F2.Prove.F5c.CtAt.const_inst_at_meets hk (hcc i0))

end ConLecheX86.F2.Compose.F7Edges10
