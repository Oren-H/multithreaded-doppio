import ConLecheX86.Hand.Memo.RangeClosed
import ConLecheX86.Hand.Memo.RangeEntMiss
import ConLecheX86.Hand.Memo.RangeKba
import ConLecheX86.Hand.Memo.RangeKb
import ConLecheX86.Hand.Memo.RangeIma

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
variable [X86WP.XHost]

/-- The range top level of the INST memo meets its contract on the code. -/
theorem rangeMF3_meets_num : rangeMF3_meets_num_stmt :=
  rangeMF3_meets_num_of_rest (fun hk hl x R ra t => r_entry hk hl x R ra t) T2.r_ima
    (fun hk x R ra t Y => r_miss1 hk x R ra t Y) T2.r_kb T2.r_kba

end ConLecheX86.F2.Prove.Kept.RangeMF3
