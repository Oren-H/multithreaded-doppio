import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkLParam

variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.st_mk_lparam := by rfl

theorem st_mk_lparam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k)
    (hfix : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") :=
  mkLParam_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLParam
