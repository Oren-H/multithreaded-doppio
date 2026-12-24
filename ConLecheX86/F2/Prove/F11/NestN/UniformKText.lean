import ConLecheX86.F2.Prove.F11.NestN.UniformK
import ConLecheX86.F2.Prove.F11.NestN.UniformCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsRO)
open ConLecheX86.F2.Prove.F11.NestN.UniCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section ResultK

variable [XHost] (T : TierI)

theorem uni_meetsK {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_uniform k) (n1 n2 n3 : Nat)
    (h1 : n1 + 128 ≤ cStackSlack) (h2 : n2 + 128 ≤ cStackSlack) (h3 : n3 + 128 ≤ cStackSlack)
    (hpd : (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ"))
    (hilp : (instLPK T n1).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T n2).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest"))
    (hocc : (nestOccKR T n3).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform") :=
  uni_meets_codeK T (ConLecheX86.F2.Prove.F11.NestN.UniCode.code_eq_text ▸ hk) n1 n2 n3 h1 h2 h3 hpd hilp hcc hocc

end ResultK

end ConLecheX86.F2.Prove.F11.NestN
