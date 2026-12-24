import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86Text.F2
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Store.GenMk (lit_and1 lit_and2 flag_set flag_clear hdr_lit limbs_le_one freshW_natLit
  sat_lit live_of_decodeS pack0_of)

namespace ConLecheX86.F2.Prove.Store.GenMkLit

set_option linter.unusedSectionVars false
variable [XHost]

omit [XHost] in
theorem natlit_eq_text : natlitCode = ConLecheX86.Text.Version29.fn.st_mk_natlit := by rfl

omit [XHost] in
theorem strlit_eq_text : strlitCode = ConLecheX86.Text.F2.fn.st_mk_strlit := by rfl

theorem st_mk_natlit_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_natlit k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") :=
  natlit_meets_code (natlit_eq_text ▸ hk) hgf

theorem st_mk_strlit_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_strlit k)
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") :=
  strlit_meets_code (strlit_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.Store.GenMkLit
