import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Prove.F11.Drv.FreshProducer
import ConLecheX86.F2.Compose.KeepsFlagsTheTier
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.F2.Compose.ViewsR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Values.MapPiecesM

/-! ## The arms' three table laws at the map (`IndOut.sw`, `.ww`, `.ws`) -/

/-! ## The three `fresh` tier statements at the map's tier -/

theorem ccvMissesM_tierOfM [XHost] (M : LMap) (VS : Views)
    (ccvMisses_tierOf : ∀ [XHost] (VS : Views),
      ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        (ConLecheX86.F2.Compose.Tier.tierOfR VS).I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false) :
    ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      (ConLecheX86.F2.Compose.TierM.tierOfMR M VS).I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false :=
  ccvMisses_tierOf VS

theorem keepsFlagsM_tierOfM [XHost] (M : LMap) (V : Views)
    (bodiesKeep_m3Bodies : ConLecheX86.F2.Compose.KeepsFlagsTheTier.BodiesKeepM3F2) :
    ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) :=
  let h := ConLecheX86.F2.Compose.KeepsFlagsTheTier.keepsFlags_tierOf bodiesKeep_m3Bodies V
  ⟨h.1, h.2⟩

/-- `UndeclRow` at the map's tier: the same proposition, since it reads `T.I` alone; `UndeclRow` is an
`abbrev`, so plain application closes it. -/
theorem undeclRowM_tierOfM [XHost] (M : LMap) (V : Views)
    (undeclRow_tierOf : ∀ [XHost] (VS : Views),
      ConLecheX86.F2.Prove.F11.Drv.PartFresh.UndeclRow (ConLecheX86.F2.Compose.Tier.tierOfR VS)) :
    ConLecheX86.F2.Prove.F11.Drv.PartFresh.UndeclRow (ConLecheX86.F2.Compose.TierM.tierOfMR M V) :=
  undeclRow_tierOf V

end ConLecheX86.F2.Compose.Values.MapPiecesM

/-! ## The axioms of what this file adds (guarded) -/
