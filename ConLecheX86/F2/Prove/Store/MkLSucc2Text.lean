import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.MakerTail
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Store.MakerTail

namespace ConLecheX86.F2.Prove.Store.MkLSucc

variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.st_mk_lsucc := by rfl

theorem st_mk_lsucc_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc k)
    (hfix : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") :=
  mkLSucc_meets_code (code_eq_text ▸ hk) hfix

end ConLecheX86.F2.Prove.Store.MkLSucc
