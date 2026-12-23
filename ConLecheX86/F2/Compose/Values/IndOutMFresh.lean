import ConLecheX86.F2.Compose.Values.KnotBodiesKeep
import ConLecheX86.F2.Prove.F11.Blk.PartNodupRow
import ConLecheX86.F2.Compose.Values.MapPiecesMDis
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Supply.FreshAsm
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Values.IndOutMFresh

theorem nodup_wholeM [XHost] (M : LMap) (V : Views) :
    ConLecheX86.F2.Prove.F11.Drv.PartFresh.NodupRow
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Compose.Values.IndOutM.WM M V)
        (ConLecheX86.F2.Compose.Values.IndOutM.KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) :=
  ConLecheX86.F2.Prove.F11.Blk.PartNodupRow.nodup_row _
    (ConLecheX86.F2.Compose.Values.MapPiecesMDis.ccvMissesM_tierOfM_dis M V)
    (let h := ConLecheX86.F2.Compose.Values.MapPiecesM.keepsFlagsM_tierOfM M V
        ConLecheX86.F2.Compose.Values.HeadKeepsF2.bodiesKeep_Km
     ⟨h.1, h.2⟩)

theorem undecl_wholeM [XHost] (M : LMap) (V : Views) :
    ConLecheX86.F2.Prove.F11.Drv.PartFresh.UndeclRow
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Compose.Values.IndOutM.WM M V)
        (ConLecheX86.F2.Compose.Values.IndOutM.KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) :=
  ConLecheX86.F2.Compose.Values.MapPiecesM.undeclRowM_tierOfM M V
    @ConLecheX86.F2.Compose.Supply.FreshAsm.undeclRow_tierOf

theorem fresh_wholeM [XHost] (M : LMap) (V : Views) :
    ConLecheX86.F2.Prove.F11.Drv.FreshPremise
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Compose.Values.IndOutM.WM M V)
        (ConLecheX86.F2.Compose.Values.IndOutM.KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) :=
  ConLecheX86.F2.Prove.F11.Drv.PartFresh.fresh_of_rows _ (undecl_wholeM M V) (nodup_wholeM M V)

end ConLecheX86.F2.Compose.Values.IndOutMFresh
