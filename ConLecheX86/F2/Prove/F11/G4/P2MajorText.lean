import ConLecheX86.F2.Prove.F11.G4.P2Major
import ConLecheX86.F2.Prove.F11.G4.PiecesCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P2.Major

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P2
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G4.P2
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
variable [XHost] (T : TierI)

theorem ib_gen_major_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd nb : Nat) (hnb : nb + 16 ≤ nd)
    (hgd : (ConLecheX86.F2.Prove.F11.G4.P1.getDC T nb).Meets 0 (Kraken.Labels.label! "ib_gen_get_d"))
    (hip : (ConLecheX86.F2.Prove.F11.G4.instPisWithIC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (han : (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n")) :
    (majorIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_major") :=
  major_meets_code T (code_eq_text ▸ hk) nd nb hnb hgd hip hop hmc han

end ConLecheX86.F2.Prove.F11.G4.P2.Major
