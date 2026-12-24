import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.F9.LpsNodupRO
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.LpsNodupROText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.LpsNodup

theorem code_f2 : ConLecheX86.Text.F2.fn.lps_nodup = ConLecheX86.Text.F9A2.fn.lps_nodup :=
  ConLecheX86.F2.Tie.Checker5_lps_nodup_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_lps_nodup_c3

variable [XHost]

theorem lps_nodup_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k) :
    ConLecheX86.Prove.F9.LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  ConLecheX86.Prove.F9.LpsNodup.lps_nodup_meets (code_f2 ▸ hk)

theorem lps_nodupRO_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_nodup k) :
    ConLecheX86.Prove.F9.LpsNodup.lpsNodupRC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  ConLecheX86.Prove.F9.LpsNodup.lps_nodupRO_meets (code_f2 ▸ hk)

end ConLecheX86.F2.Prove.F9.LpsNodup
