import ConLecheX86.F2.Compose.Values.MapPiecesM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.CcvMissesR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Values.MapPiecesMDis

theorem ccvMissesM_tierOfM_dis [XHost] (M : LMap) (VS : Views) :
    ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      (ConLecheX86.F2.Compose.TierM.tierOfMR M VS).I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false :=
  ConLecheX86.F2.Compose.Values.MapPiecesM.ccvMissesM_tierOfM M VS
    @ConLecheX86.F2.Compose.PartCcvMisses.ccvMisses_tierOfR

end ConLecheX86.F2.Compose.Values.MapPiecesMDis
