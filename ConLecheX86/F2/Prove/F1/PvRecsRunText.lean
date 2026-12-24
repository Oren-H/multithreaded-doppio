import ConLecheX86.F2.Prove.F1.PvRecsRun
import ConLecheX86.F2.Prove.F1.PvRecsText
import ConLecheX86.F2.Prove.F1.PvTeleText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvRecs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvRecs (D wpS_rd rec_bytes rec_size entry_of_node meas_next Cut grant64 any_of
  ofNat_toNat64)
variable [XHost]

theorem pv_recs_meets {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_recs k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.pv_tele k') :
    pvRecsC.Meets D (Kraken.Labels.label! "pv_recs") :=
  pvRecs_meets_code (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.F1.PvTele.pv_tele_meets hk')

end ConLecheX86.F2.Prove.F1.PvRecs
