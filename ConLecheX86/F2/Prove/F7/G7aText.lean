import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7

theorem IsPropType.code_eq_text : IsPropType.code = ConLecheX86.Text.F2.fn.is_prop_type := by rfl
theorem FormerSortLoop.code_eq_text : FormerSortLoop.code = ConLecheX86.Text.F2.fn.former_sort_loop := by rfl
theorem FormerNeverZero.code_eq_text :
    FormerNeverZero.code = ConLecheX86.Text.Version14.fn.former_never_zero := by rfl
theorem UnitLikeLoop.code_eq_text :
    UnitLikeLoop.code ++ UnitLikeStruct.codeX = ConLecheX86.Text.Version14.fn.unit_like_loop := by rfl
theorem StructUnitCert.code_eq_text : StructUnitCert.code = ConLecheX86.Text.F2.fn.struct_unit_cert := by rfl
set_option maxRecDepth 100000 in
theorem PropPw.code_eq_text : PropPw.code ++ PropPwLsub.code = ConLecheX86.Text.Version14.fn.prop_pw := by rfl

end ConLecheX86.F2.Prove.F7
