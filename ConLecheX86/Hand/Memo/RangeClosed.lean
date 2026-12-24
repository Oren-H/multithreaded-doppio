import ConLecheX86.Hand.Memo.RangeGen
import ConLecheX86.Hand.Memo.RangeLongCmp
import ConLecheX86.Hand.Memo.RangeLongPut
import ConLecheX86.Hand.Memo.RangeJoin
import ConLecheX86.Hand.Memo.RangeCalls
import ConLecheX86.Hand.Memo.RangePendPost
import ConLecheX86.Hand.Memo.RangeImrun
import ConLecheX86.Hand.Memo.RangeT2HitB
import ConLecheX86.Hand.Memo.RangeGo
import ConLecheX86.Hand.Memo.RangeLow
import ConLecheX86.Hand.Memo.RangeT2HitC
import ConLecheX86.Hand.Memo.RangeT2Miss

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3

variable [XHost]

/-- `r_go` (explicit binders) in the cut file's form. -/
theorem r_go_s : r_go_stmt := fun hk x R ra t => r_go hk x R ra t

theorem r_kept_s : r_kept_stmt := fun hk x R ra t => r_kept hk x R ra t

/-- **The join with the regions that are in**: the five regions still out give the final statement. -/
theorem rangeMF3_meets_num_of_rest
    (h_entry : r_entry_stmt) (h_ima : r_ima_stmt) (h_miss1 : r_miss1_stmt)
    (h_kb : r_kb_stmt) (h_kba : r_kba_stmt) :
    rangeMF3_meets_num_stmt :=
  rangeMF3_meets_num_of h_entry r_go_s r_low r_kept_s h_ima h_miss1 r_imrun r_mmrun r_mmplain h_kb h_kba r_kz5 r_kz6 r_kc
    r_kc4 r_kc5 r_kc6 r_kbobs r_kzm4 r_kzm5 r_kzm6 r_kcobs r_kcm4 r_kcm5 r_kcm6 T3.r_kl T3.r_klcmp T3.r_klobs T3.r_klput r_base r_run r_plain r_gen (r_genm_of pend_post)

end ConLecheX86.F2.Prove.Kept.RangeMF3
