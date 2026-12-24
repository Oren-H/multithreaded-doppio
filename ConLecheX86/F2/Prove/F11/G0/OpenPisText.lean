import ConLecheX86.F2.Prove.F11.G0.OpenPis
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G0.OpenPis

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
variable [XHost]

theorem ib_open_pis_meets_of {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k)
    (hil : (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) (hIL : OpenPisLoop.IlWF2 σ) :
    (openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  OpenPisCut.meets_of W (ConLecheX86.F2.Prove.F11.G0.OpenPisCode.code_eq_text ▸ hk) hil hfv (OpenPisEntry.r_entry σ W)
    (OpenPisLoop.r_loop σ W hIL) (OpenPisDone.r_done σ W)

theorem ib_open_pis_meets {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k)
    (hil : (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") :=
  ib_open_pis_meets_of W hk hil hfv ilWF2_holds

end ConLecheX86.F2.Prove.F11.G0.OpenPis
