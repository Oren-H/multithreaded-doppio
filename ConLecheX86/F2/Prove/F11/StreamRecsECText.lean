import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.StreamRecsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs.EC

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.StreamRecs
open ConLecheX86.F2.Prove.F11.StreamRecs
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost] (T : TierI)

theorem ib_class_stream_recs_meets_env {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_stream_recs k) (mode : ConLeche.CheckMode) (nc : Nat)
    (hcv : (ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val")) :
    (srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs") :=
  sr_meets_codeE T (code_eq_text ▸ hk) mode nc hcv

end ConLecheX86.F2.Prove.F11.StreamRecs.EC
