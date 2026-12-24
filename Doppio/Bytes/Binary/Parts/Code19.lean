module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code19

The parts from 354 on, before 370, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code354 : Laid false labels text 126127 ConLecheX86.Text.Version26.fn.pm_get_l 126280 :=
  .of_fast binary_wf (by decide +kernel)

theorem code355 : Laid false labels text 126280 ConLecheX86.Text.Version26.fn.pn_blob 127184 :=
  .of_fast binary_wf (by decide +kernel)

theorem code356 : Laid false labels text 127184 ConLecheX86.Text.Version26.fn.pn_dump 127816 :=
  .of_fast binary_wf (by decide +kernel)

theorem code357 : Laid false labels text 127816 ConLecheX86.Text.Version26.fn.pn_entry.seg0 128950 :=
  .of_fast binary_wf (by decide +kernel)

theorem code358 : Laid false labels text 128950 ConLecheX86.Text.Version26.fn.pn_entry.seg1 129495 :=
  .of_fast binary_wf (by decide +kernel)

theorem code359 : Laid false labels text 129495 ConLecheX86.Text.Version26.fn.pn_idname 129669 :=
  .of_fast binary_wf (by decide +kernel)

theorem code360 : Laid false labels text 129669 ConLecheX86.Text.Version26.fn.pn_init 129706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code361 : Laid false labels text 129706 ConLecheX86.Text.Version26.fn.pn_lit 129755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code362 : Laid false labels text 129755 ConLecheX86.Text.Version26.fn.pn_op 130319 :=
  .of_fast binary_wf (by decide +kernel)

theorem code363 : Laid false labels text 130319 ConLecheX86.Text.Version26.fn.pn_ref 130491 :=
  .of_fast binary_wf (by decide +kernel)

theorem code364 : Laid false labels text 130491 ConLecheX86.Text.Version26.fn.pn_sarr 130550 :=
  .of_fast binary_wf (by decide +kernel)

theorem code365 : Laid false labels text 130550 ConLecheX86.Text.Version26.fn.pn_str 130594 :=
  .of_fast binary_wf (by decide +kernel)

theorem code366 : Laid false labels text 130594 ConLecheX86.Text.Version26.fn.pn_variant 130914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code367 : Laid false labels text 130914 ConLecheX86.Text.Version26.fn.pr_hoist.seg0 132001 :=
  .of_fast binary_wf (by decide +kernel)

theorem code368 : Laid false labels text 132001 ConLecheX86.Text.Version26.fn.pr_hoist.seg1 133252 :=
  .of_fast binary_wf (by decide +kernel)

theorem code369 : Laid false labels text 133252 ConLecheX86.Text.Version26.fn.pr_hoist.seg2 133630 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
