module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.Labels
public import Leap.Bytes.Binary.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 15 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary of record: 20 parts, the
directives 34830 to 37301 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.Version5.fn.unfold_def :
    Holds Binary.labels Binary.text 119174 ConLecheX86.Text.Version5.fn.unfold_def 119784 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.unit_like_loop :
    Holds Binary.labels Binary.text 119784 ConLecheX86.Text.Version5.fn.unit_like_loop 120305 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.unres_class :
    Holds Binary.labels Binary.text 120305 ConLecheX86.Text.Version5.fn.unres_class 120860 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.walk_wrap :
    Holds Binary.labels Binary.text 120860 ConLecheX86.Text.Version5.fn.walk_wrap 120918 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.whnf :
    Holds Binary.labels Binary.text 120918 ConLecheX86.Text.Version5.fn.whnf 121153 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.whnf_core.seg0 :
    Holds Binary.labels Binary.text 121153 ConLecheX86.Text.Version5.fn.whnf_core.seg0 122043 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.whnf_core.seg1 :
    Holds Binary.labels Binary.text 122043 ConLecheX86.Text.Version5.fn.whnf_core.seg1 122651 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.wscoped :
    Holds Binary.labels Binary.text 122651 ConLecheX86.Text.Version5.fn.wscoped 123083 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_bvar_sweep :
    Holds Binary.labels Binary.text 123083 ConLecheX86.Text.Version5.fn.cap_bvar_sweep 123130 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_flush :
    Holds Binary.labels Binary.text 123130 ConLecheX86.Text.Version5.fn.cap_flush 123256 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_promote.seg0 :
    Holds Binary.labels Binary.text 123256 ConLecheX86.Text.Version5.fn.cap_promote.seg0 123931 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_promote.seg1 :
    Holds Binary.labels Binary.text 123931 ConLecheX86.Text.Version5.fn.cap_promote.seg1 124819 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_promote.seg2 :
    Holds Binary.labels Binary.text 124819 ConLecheX86.Text.Version5.fn.cap_promote.seg2 125060 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_rehash :
    Holds Binary.labels Binary.text 125060 ConLecheX86.Text.Version5.fn.cap_rehash 126052 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_tiers :
    Holds Binary.labels Binary.text 126052 ConLecheX86.Text.Version5.fn.cap_tiers 126162 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.cap_zero_side :
    Holds Binary.labels Binary.text 126162 ConLecheX86.Text.Version5.fn.cap_zero_side 126644 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.lm_get :
    Holds Binary.labels Binary.text 126644 ConLecheX86.Text.Version5.fn.lm_get 126728 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.lm_put :
    Holds Binary.labels Binary.text 126728 ConLecheX86.Text.Version5.fn.lm_put 126814 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.pn_data :
    Holds Binary.labels Binary.text 126814 ConLecheX86.Text.Version5.fn.pn_data 126814 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.lpu :
    Holds Binary.labels Binary.text 126814 ConLecheX86.Text.Version5.fn.lpu 127559 := by
  decide +kernel
