import ConLecheX86.F2.Prove.Store.GenMk2Base
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk

open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove
set_option linter.unusedSectionVars false
variable [XHost]

omit [XHost] in
theorem sort_eq_text : sortCode = ConLecheX86.Text.Version30.fn.st_mk_sort := by rfl

theorem st_mk_sort_meets_f2 {k} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_sort k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") :=
  sort_meets_code (sort_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.Store.GenMk
