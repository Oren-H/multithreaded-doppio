import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.DmatchTcmText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Dmatch.TcmEC

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost]

theorem tcm_meets_env {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_class_match k)
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd nl nf np : Nat)
    (hnl : 80 + nl ≤ nd) (hnf : 80 + nf ≤ nd) (hnp : 80 + np ≤ nd)
    (hlv : (lvlEqListK T nl).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfv : (mkFVarK T.V nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (htpd : (tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq")) :
    (tcmEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_class_match") :=
  tcm_meets_codeE T (ConLecheX86.F2.Prove.F11.Dmatch.Tcm.code_eq_textF2 ▸ hk) nd nl nf np hnl hnf hnp hlv
    hia hfv htpd

end ConLecheX86.F2.Prove.F11.Dmatch.TcmEC
