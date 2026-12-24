module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code01

The parts from 15 on, before 29, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code15 : Laid false labels text 7091 ConLecheX86.Text.Version26.fn.decl_arms.seg0 7865 :=
  .of_fast binary_wf (by decide +kernel)

theorem code16 : Laid false labels text 7865 ConLecheX86.Text.Version26.fn.decl_arms.seg1 8423 :=
  .of_fast binary_wf (by decide +kernel)

theorem code17 : Laid false labels text 8423 ConLecheX86.Text.Version26.fn.decl_kind 8498 :=
  .of_fast binary_wf (by decide +kernel)

theorem code18 : Laid false labels text 8498 ConLecheX86.Text.Version26.fn.decl_step 8558 :=
  .of_fast binary_wf (by decide +kernel)

theorem code19 : Laid false labels text 8558 ConLecheX86.Text.Version26.fn.defeq.seg0 9439 :=
  .of_fast binary_wf (by decide +kernel)

theorem code20 : Laid false labels text 9439 ConLecheX86.Text.Version26.fn.defeq.seg1 10263 :=
  .of_fast binary_wf (by decide +kernel)

theorem code21 : Laid false labels text 10263 ConLecheX86.Text.Version26.fn.defeq.seg2 10648 :=
  .of_fast binary_wf (by decide +kernel)

theorem code22 : Laid false labels text 10648 ConLecheX86.Text.Version26.fn.defeq_binders 11169 :=
  .of_fast binary_wf (by decide +kernel)

theorem code23 : Laid false labels text 11169 ConLecheX86.Text.Version26.fn.defeq_list 11278 :=
  .of_fast binary_wf (by decide +kernel)

theorem code24 : Laid false labels text 11278 ConLecheX86.Text.Version26.fn.defeq_offset 11670 :=
  .of_fast binary_wf (by decide +kernel)

theorem code25 : Laid false labels text 11670 ConLecheX86.Text.Version26.fn.defeq_proj_pair 11759 :=
  .of_fast binary_wf (by decide +kernel)

theorem code26 : Laid false labels text 11759 ConLecheX86.Text.Version26.fn.defeq_spine 11948 :=
  .of_fast binary_wf (by decide +kernel)

theorem code27 : Laid false labels text 11948 ConLecheX86.Text.Version26.fn.defeq_stuck 12549 :=
  .of_fast binary_wf (by decide +kernel)

theorem code28 : Laid false labels text 12549 ConLecheX86.Text.Version26.fn.div_mod_pin 13145 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
