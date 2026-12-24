module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version29

/-!
# A text over the bytes of its section: Code14

The parts from 250 on, before 267, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code250 : Laid false labels text 93537 ConLecheX86.Text.Version29.fn.lit_major_to_ctor 93940 :=
  .of_fast binary_wf (by decide +kernel)

theorem code251 : Laid false labels text 93940 ConLecheX86.Text.Version29.fn.lit_ok 94291 :=
  .of_fast binary_wf (by decide +kernel)

theorem code252 : Laid false labels text 94291 ConLecheX86.Text.Version29.fn.byte_env 94980 :=
  .of_fast binary_wf (by decide +kernel)

theorem code253 : Laid false labels text 94980 ConLecheX86.Text.Version29.fn.byte_lit 95289 :=
  .of_fast binary_wf (by decide +kernel)

theorem code254 : Laid false labels text 95289 ConLecheX86.Text.Version29.fn.lit_shape_ok 95606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code255 : Laid false labels text 95606 ConLecheX86.Text.Version29.fn.lps_eq 95641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code256 : Laid false labels text 95641 ConLecheX86.Text.Version29.fn.lps_has 95668 :=
  .of_fast binary_wf (by decide +kernel)

theorem code257 : Laid false labels text 95668 ConLecheX86.Text.Version29.fn.lps_nodup 95713 :=
  .of_fast binary_wf (by decide +kernel)

theorem code258 : Laid false labels text 95713 ConLecheX86.Text.Version29.fn.lvl_equiv 95903 :=
  .of_fast binary_wf (by decide +kernel)

theorem code259 : Laid false labels text 95903 ConLecheX86.Text.Version29.fn.lvl_equiv_list 96009 :=
  .of_fast binary_wf (by decide +kernel)

theorem code260 : Laid false labels text 96009 ConLecheX86.Text.Version29.fn.lvl_flat 96593 :=
  .of_fast binary_wf (by decide +kernel)

theorem code261 : Laid false labels text 96593 ConLecheX86.Text.Version29.fn.lvl_leq.seg0 97447 :=
  .of_fast binary_wf (by decide +kernel)

theorem code262 : Laid false labels text 97447 ConLecheX86.Text.Version29.fn.lvl_leq.seg1 97641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code263 : Laid false labels text 97641 ConLecheX86.Text.Version29.fn.lvl_leq_split 98047 :=
  .of_fast binary_wf (by decide +kernel)

theorem code264 : Laid false labels text 98047 ConLecheX86.Text.Version29.fn.lvl_nf.seg0 99292 :=
  .of_fast binary_wf (by decide +kernel)

theorem code265 : Laid false labels text 99292 ConLecheX86.Text.Version29.fn.lvl_nf.seg1 100105 :=
  .of_fast binary_wf (by decide +kernel)

theorem code266 : Laid false labels text 100105 ConLecheX86.Text.Version29.fn.lvl_nf.seg2 100374 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
