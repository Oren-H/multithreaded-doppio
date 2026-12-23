import ConLecheX86Text.Version14
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86.Prove.Store.GenMk
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Store.MkAppCode
import ConLecheX86.Prove.Store.MkBVar
import AsmRead
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenVarCode2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86.F2.Prove.Store.MkLetCode2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkPiCode
import ConLecheX86.F2.Prove.Store.MkProjCode2
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.Hand.Memo.RangeCode
import ConLecheX86.Hand.Memo.Inst1Code

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

set_option maxRecDepth 1000000 in
theorem inf3l_Walk_LiftCode_code : ConLecheX86.F2.Prove.Walk.LiftCode.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.Version14.fn.lift_loose).take 0, (ConLecheX86.Text.Version14.fn.lift_loose).drop 292, rfl⟩ : ConLecheX86.F2.Prove.Walk.LiftCode.code <:+: ConLecheX86.Text.Version14.fn.lift_loose) inf3_lift_loose

end ConLecheX86.F2.Compose.Placed3
