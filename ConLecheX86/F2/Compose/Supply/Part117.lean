import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.B17
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.OpenPis
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.OpenPisText
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.Part117

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)

theorem ib_open_pis_clauses [XHost] (σ : Type) [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ]
    (W : ConLecheX86.F2.Prove.F11.G0.SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k)
    (hil : (ConLecheX86.F2.Prove.F11.G0.instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (ConLecheX86.F2.Prove.F11.G0.mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (ConLecheX86.F2.Prove.F11.G0.openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  ConLecheX86.F2.Prove.F11.G0.OpenPis.ib_open_pis_meets W hk hil hfv

theorem stripPisBodyIC_text [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_sp : Nat}
    (h_sp : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp) :
    (ConLecheX86.F2.Prove.F11.stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") :=
  ConLecheX86.F2.Compose.Bridge.B17.stripPisBodyIC_of_stripPisBodyC (T := T) (Nat.zero_le nd)
    (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets _ _ T.I k_sp h_sp)

theorem stripLamsBodyIC_text [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_sp : Nat}
    (h_sp : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp) :
    (ConLecheX86.F2.Prove.F11.stripLamsBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body") :=
  ConLecheX86.F2.Compose.Bridge.B17.stripLamsBodyIC_of_stripLamsBodyC (T := T) (Nat.zero_le nd)
    (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_lams_body_meets _ _ T.I k_sp h_sp)


end ConLecheX86.F2.Compose.Supply.Part117
