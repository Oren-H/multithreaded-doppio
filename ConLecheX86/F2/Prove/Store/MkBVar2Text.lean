import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkBVar

open_if_ns ConLecheX86.Prove.Store.MkBVar ConLecheX86.Prove.Store ConLecheX86.Prove
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.st_mk_bvar := by rfl

theorem st_mk_bvar_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k) :
    mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") :=
  mkBVar_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkBVar
