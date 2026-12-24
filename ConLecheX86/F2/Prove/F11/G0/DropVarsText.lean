import ConLecheX86.F2.Prove.F11.G0.DropVars
import ConLecheX86.F2.Prove.F11.G0.Code2Text

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.DropVars

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.F2.Prove.F11.G0
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)
open ConLecheX86.F2.Prove.F11.G0.DropVarsCode (code)
variable [XHost]

theorem ib_drop_vars_meets_of {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_drop_vars k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) (hI1 : Inst1WF2) :
    (dropVarsC σ W).Meets 0 (Kraken.Labels.label! "ib_drop_vars") :=
  dv_meets_code σ W (ConLecheX86.F2.Prove.F11.G0.DropVarsCode.code_eq_text ▸ hk) hlz hso hi1 hI1

theorem ib_drop_vars_meets {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_drop_vars k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (dropVarsC σ W).Meets 0 (Kraken.Labels.label! "ib_drop_vars") :=
  ib_drop_vars_meets_of W hk hlz hso hi1 inst1WF2_holds

end ConLecheX86.F2.Prove.F11.G0.DropVars
