import ConLecheX86.F2.Compose.Values.IndGlueM
import ConLecheX86.F2.Prove.F11.Blk.IndGlueCsLive202
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Values.IndGlueMDis

theorem indGlueWholeM_of_closed [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.Blk.IndGlue (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
      ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
      ConLecheX86.Prove.F11.Blk.GlueCb.faW ConLecheX86.Prove.F11.Blk.GlueCb.psW
      ConLecheX86.Prove.F11.Blk.CR0 :=
  ConLecheX86.F2.Compose.Values.IndGlueM.indGlueWholeM_of
    (fun {_σ} _ _ {_st _p _cs _c0 _c1} hwf hSL hDA hrcv hrc hctor hrun =>
      ConLecheX86.F2.Prove.F11.Blk.csLive_of_premises hwf hSL hDA hrcv hrc hctor hrun)
    M V

end ConLecheX86.F2.Compose.Values.IndGlueMDis
