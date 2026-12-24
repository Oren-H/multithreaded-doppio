module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code14

The parts from 249 on, before 266, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code249 : Laid false labels text 93419 ConLecheX86.Text.Version26.fn.lift_loose.seg1 93537 :=
  .of_fast binary_wf (by decide +kernel)

theorem code250 : Laid false labels text 93537 ConLecheX86.Text.Version26.fn.lit_major_to_ctor 93940 :=
  .of_fast binary_wf (by decide +kernel)

theorem code251 : Laid false labels text 93940 ConLecheX86.Text.Version26.fn.lit_ok 94291 :=
  .of_fast binary_wf (by decide +kernel)

theorem code252 : Laid false labels text 94291 ConLecheX86.Text.Version26.fn.byte_env 94980 :=
  .of_fast binary_wf (by decide +kernel)

theorem code253 : Laid false labels text 94980 ConLecheX86.Text.Version26.fn.byte_lit 95289 :=
  .of_fast binary_wf (by decide +kernel)

theorem code254 : Laid false labels text 95289 ConLecheX86.Text.Version26.fn.lit_shape_ok 95606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code255 : Laid false labels text 95606 ConLecheX86.Text.Version26.fn.lps_eq 95641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code256 : Laid false labels text 95641 ConLecheX86.Text.Version26.fn.lps_has 95668 :=
  .of_fast binary_wf (by decide +kernel)

theorem code257 : Laid false labels text 95668 ConLecheX86.Text.Version26.fn.lps_nodup 95713 :=
  .of_fast binary_wf (by decide +kernel)

theorem code258 : Laid false labels text 95713 ConLecheX86.Text.Version26.fn.lvl_equiv 95903 :=
  .of_fast binary_wf (by decide +kernel)

theorem code259 : Laid false labels text 95903 ConLecheX86.Text.Version26.fn.lvl_equiv_list 96009 :=
  .of_fast binary_wf (by decide +kernel)

theorem code260 : Laid false labels text 96009 ConLecheX86.Text.Version26.fn.lvl_flat 96593 :=
  .of_fast binary_wf (by decide +kernel)

theorem code261 : Laid false labels text 96593 ConLecheX86.Text.Version26.fn.lvl_leq.seg0 97447 :=
  .of_fast binary_wf (by decide +kernel)

theorem code262 : Laid false labels text 97447 ConLecheX86.Text.Version26.fn.lvl_leq.seg1 97641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code263 : Laid false labels text 97641 ConLecheX86.Text.Version26.fn.lvl_leq_split 98047 :=
  .of_fast binary_wf (by decide +kernel)

theorem code264 : Laid false labels text 98047 ConLecheX86.Text.Version26.fn.lvl_nf.seg0 99292 :=
  .of_fast binary_wf (by decide +kernel)

theorem code265 : Laid false labels text 99292 ConLecheX86.Text.Version26.fn.lvl_nf.seg1 100105 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
