import ConLecheX86.F2.Compose.Values.IndDeclC3
import ConLecheX86.F2.Prove.F11.Blk.IndDeclStated

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Blk

theorem ib_check_ind_decl_meets160 : ConLecheX86.F2.Compose.Values.PartInd.IbCheckIndDeclMeetsF2 :=
  by
  unfold ConLecheX86.F2.Compose.Values.PartInd.IbCheckIndDeclMeetsF2
  intro _ _ hk _ _ _ _ _ _ hAt _ _ _ _ _ _ H
  exact ib_check_ind_decl_meets hk hAt H

end ConLecheX86.F2.Prove.F11.Blk
