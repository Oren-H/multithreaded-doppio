import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgreeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.F2.Prove.F11
variable (T : TierI)

open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree in
theorem ib_class_nodes_agree_meetsE [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_agree k) (nd nd1 nd2 : Nat)
    (hnd1 : 64 + nd1 ≤ nd) (hnd2 : 64 + nd2 ≤ nd)
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hk53 : (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd2).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (nodesAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_nodes_agree") :=
  NodesE.naE_meets_code T (XInfixAt.append_right (a := faCode) (code_split ▸ code_eq_text ▸ hk)) nd nd1 nd2
    hnd1 hnd2 hpd hk53

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
