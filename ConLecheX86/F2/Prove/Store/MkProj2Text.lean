import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkProj

open_if_ns ConLecheX86.Prove.Store.MkProj ConLecheX86.Prove.Store ConLecheX86.Prove
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.st_mk_proj := by rfl

theorem st_mk_proj_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k) :
    mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") :=
  mkProj_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkProj
