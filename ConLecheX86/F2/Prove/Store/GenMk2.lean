import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Store.GenMk2Base
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2Text
import ConLecheX86.F2.Prove.Store.GenMk2BaseText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk

set_option linter.unusedSectionVars false

variable [XHost]

set_option linter.unusedVariables false in
theorem st_mk_const_meets_f2 {k} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") :=
  cs_meets_code (csCode_eq_text ▸ hk)

omit [XHost] in
theorem fvCode_eq_text : fvCode = ConLecheX86.Text.Version37.fn.st_mk_fvar := by rfl

set_option linter.unusedVariables false in
/-- **`st_mk_fvar` meets `mkFVarC`** at every placement of the text. -/
theorem st_mk_fvar_meets_f2 {k} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") :=
  fv_meets_code (fvCode_eq_text ▸ hk)

/-- **`st_mk_fvar_n` meets `mkFVarNC`**: the second entry of `st_mk_fvar`'s text. -/
theorem st_mk_fvar_n_meets_f2 {k} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarNC.Meets 0 (Kraken.Labels.label! "st_mk_fvar_n") :=
  fvn_meets_code (fvCode_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.GenMk
