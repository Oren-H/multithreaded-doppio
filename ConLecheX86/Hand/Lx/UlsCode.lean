import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Gen.OpenIf
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct

/-- `unit_like_struct__nok:` (2 instructions), calling `inst_lparams_x`. -/
def b1X : Program := ⸨prog|
unit_like_struct__nok:
  callq inst_lparams_x
  movq %r12, %rcx⸩

/-- `unit_like_struct` with the block `b1X`. -/
def codeX : Program := b0 ++ b1X ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

end ConLecheX86.F2.Prove.F7.UnitLikeStruct

namespace ConLecheX86.F2.Prove.F7

end ConLecheX86.F2.Prove.F7
