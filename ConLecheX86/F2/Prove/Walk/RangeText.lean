import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Walk.GoText
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86Text.F2
import ConLecheX86.Hand.Memo.RangeCode
import ConLecheX86.Hand.Memo.Inst1Code
import ConLecheX86.Hand.Memo.RangeMeets

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

open X86WP

theorem range_text_take : ConLecheX86.Text.Version14.fn.inst_rev_m.take 380 =
    ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m ++
      ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m := by
  rfl

theorem text_split : ConLecheX86.Text.Version14.fn.inst_rev_m =
    (ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m ++
      ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m) ++
      (GoCode.code_inst_rev_go_m ++ (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e)) := by
  rw [← range_text_take, ← go_text_drop, List.take_append_drop]

end ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.Range

open X86WP ConLecheX86.Prove.Store

variable [XHost]

theorem memo_range_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) :
    XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_m k := by
  rw [text_split] at hk
  exact hk.append_left.append_left

/-- **`inst_rev_range_m` meets `rangeC (imT V g) dm dd`** at every reservation and every image `g` of the kept
memo tables, given the callees and both walks at every reservation at `V`. -/
theorem rangeM_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm)
    (hgo : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_code (memo_range_infix hk) cal hgo dd

end ConLecheX86.F2.Prove.Walk.Range
