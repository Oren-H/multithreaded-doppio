import ConLecheX86.F2.Prove.F11.NestN.PiDomsOcc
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
open ConLecheX86.F2.Prove.F11.NestN.UniCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section Result

variable [XHost] (T : TierI)

theorem pdK_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_uniform k) (nd : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hocc : (nestOccKR T nd).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ") :=
  pdK_meets_code T (ConLecheX86.F2.Prove.F11.NestN.UniCode.code_eq_text ▸ hk) nd hnd hocc

end Result

end ConLecheX86.F2.Prove.F11.NestN
