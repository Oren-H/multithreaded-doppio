import ConLecheX86.Prove.F11.G0.NameNodup
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.G0.NameNodupText

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F11.G0.NameNodup

variable [XHost]

theorem ib_name_nodup_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") :=
  ConLecheX86.Prove.F11.G0.NameNodup.ib_name_nodup_meets
    (by rw [← ConLecheX86.Compose.CutTieC3.F11G0_1_ib_name_nodup_c3,
        ← ConLecheX86.F2.Tie.Checker5_ib_name_nodup_f2]; exact hk) hlh

end ConLecheX86.F2.Prove.F11.G0.NameNodup
