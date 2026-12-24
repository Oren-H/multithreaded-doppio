import ConLecheX86.F2.Prove.F7.EtaCertMeets
import ConLecheX86.F2.Prove.F7.G7aEtaText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.EtaCert

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.EtaCert
variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

theorem eta_cert_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.eta_cert k) (n : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets V K n) (nd : Nat) (hnd : nd ≤ 65536)
    (hfree : CtxFree V) (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (ConLecheX86.F2.Prove.F7.inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (ConLecheX86.F2.Prove.F7.mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (ConLecheX86.F2.Prove.F7.etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert") :=
  eta_cert_meets_code V K (ConLecheX86.F2.Prove.F7.EtaCert.code_eq_text ▸ hk) n hK nd hnd hfree hF hIn hA

end ConLecheX86.F2.Prove.F7.EtaCert
