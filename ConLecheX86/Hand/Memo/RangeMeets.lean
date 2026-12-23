import ConLecheX86.Hand.Memo.RangeClosed
import ConLecheX86.Hand.Memo.RangeEntMiss
import ConLecheX86.Hand.Memo.RangeKba
import ConLecheX86.Hand.Memo.RangeKb
import ConLecheX86.Hand.Memo.RangeIma

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
variable [X86WP.XHost]

/-- The range top level of the INST memo meets its contract on the code. -/
theorem rangeMF3_meets_tab : rangeMF3_meets_tab_stmt :=
  rangeMF3_meets_tab_of_rest (fun hk x R ra t => r_entry hk x R ra t) T2.r_ima
    (fun hk x R ra t Y => r_miss1 hk x R ra t Y) T2.r_kb T2.r_kba

/-- The base's contract. -/
theorem rangeMF3_meets_code : rangeMF3_meets_code_stmt := fun hk _ _ _ cal hgo dd => ConLecheX86.F2.Prove.Walk.Range.rangeC_of_tab (rangeMF3_meets_tab hk cal hgo dd [])

end ConLecheX86.F2.Prove.Kept.RangeMF3
