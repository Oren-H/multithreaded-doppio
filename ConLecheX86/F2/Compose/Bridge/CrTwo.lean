import ConLecheX86.F2.Compose.Bridge.CrBC
import ConLecheX86.F2.Prove.F9.CrBridge
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.Hand.F2.Prove.F9.UcLinkWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.F2.Prove.F9.Resolve (constsResolveDC)
open ConLecheX86.F2.Prove.F9.CrHrun (rBitsOK_of_rbase)
open ConLecheX86.F2.Prove.F9.CrHrunM (hrun_of_viewM rbase_of_viewM)

namespace ConLecheX86.F2.Compose.Bridge.CrTwo

variable [XHost] (hC : ConLecheX86.F2.Prove.F9.Cr.crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve"))
include hC

theorem constsResolveDC_two {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 64 ≤ nd) : (constsResolveDC T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  have hr : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → ConLecheX86.Prove.View.RBase σ.store fe :=
    fun _ _ _ hrep => hrep.2.2.2.2.2.res
  have hrun := hrun_of_viewM M T L hV fun fe x σ hrep => rBitsOK_of_rbase hrep.1.wf (hr fe x σ hrep)
  exact ConLecheX86.F2.Prove.F9.Uc.constsResolveDC_of_both T (hV ▸ ConLecheX86.F2.Prove.F9.Uc.cvLinkOfWholeM M L) hnd hrun (rbase_of_viewM M T L hV hr) hC

theorem crC_two (T : Tables2) : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve") := ConLecheX86.F2.Compose.Bridge.CrBC.crC_of_both T hC

end ConLecheX86.F2.Compose.Bridge.CrTwo
