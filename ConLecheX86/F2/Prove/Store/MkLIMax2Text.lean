import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkLIMax

variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.st_mk_limax := by rfl

theorem st_mk_limax_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") :=
  mkLIMax_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLIMax
