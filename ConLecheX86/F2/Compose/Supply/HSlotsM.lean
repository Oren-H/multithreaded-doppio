import ConLecheX86.Prove.View.HView
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply

variable [X86WP.XHost] {L2 : ConLecheX86.Model.Lim2} {L : ConLecheX86.F2.Prove.View.WholeLaws L2}

theorem hslots_of_hOKWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    ConLecheX86.F2.Prove.F7.Arm.HSlots
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
  fun _fe _st _img _hs hok h => ConLecheX86.Prove.View.hslots_of_pins hok.wf h.wkOK h.bi

end ConLecheX86.F2.Compose.Supply
