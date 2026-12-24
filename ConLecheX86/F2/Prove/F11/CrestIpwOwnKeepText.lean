import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeep
import ConLecheX86.F2.Prove.F11.InstPisWithText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest
open_if_ns ConLecheX86.Prove.F11.InstPis
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.InstPis
variable [XHost]
variable (T : TierI)

theorem ib_inst_pis_with_meets_own_keep (T : TierI) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_inst_pis_with k)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwOKC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  IpwO.ipwo_meets_codeK T (ConLecheX86.F2.Prove.F11.InstPis.code_eq_text ▸ hk) nd hi1

end ConLecheX86.F2.Prove.F11.Crest
