module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code17

The parts from 349 on, before 370, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code349 : Laid false labels text 128476 ConLecheX86.Text.Version37.fn.pin_list_ok.seg1 128530 :=
  .of_fast binary_wf (by decide +kernel)

theorem code350 : Laid false labels text 128530 ConLecheX86.Text.Version37.fn.pin_matches 128561 :=
  .of_fast binary_wf (by decide +kernel)

theorem code351 : Laid false labels text 128561 ConLecheX86.Text.Version37.fn.pin_term_guard 128611 :=
  .of_fast binary_wf (by decide +kernel)

theorem code352 : Laid false labels text 128611 ConLecheX86.Text.Version37.fn.pm_get 128720 :=
  .of_fast binary_wf (by decide +kernel)

theorem code353 : Laid false labels text 128720 ConLecheX86.Text.Version37.fn.pm_put 128947 :=
  .of_fast binary_wf (by decide +kernel)

theorem code354 : Laid false labels text 128947 ConLecheX86.Text.Version37.fn.pm_far 129282 :=
  .of_fast binary_wf (by decide +kernel)

theorem code355 : Laid false labels text 129282 ConLecheX86.Text.Version37.fn.pm_get_l 129435 :=
  .of_fast binary_wf (by decide +kernel)

theorem code356 : Laid false labels text 129435 ConLecheX86.Text.Version37.fn.pn_blob 130339 :=
  .of_fast binary_wf (by decide +kernel)

theorem code357 : Laid false labels text 130339 ConLecheX86.Text.Version37.fn.pn_dump 130971 :=
  .of_fast binary_wf (by decide +kernel)

theorem code358 : Laid false labels text 130971 ConLecheX86.Text.Version37.fn.pn_entry.seg0 132105 :=
  .of_fast binary_wf (by decide +kernel)

theorem code359 : Laid false labels text 132105 ConLecheX86.Text.Version37.fn.pn_entry.seg1 132650 :=
  .of_fast binary_wf (by decide +kernel)

theorem code360 : Laid false labels text 132650 ConLecheX86.Text.Version37.fn.pn_idname 132824 :=
  .of_fast binary_wf (by decide +kernel)

theorem code361 : Laid false labels text 132824 ConLecheX86.Text.Version37.fn.pn_init 132861 :=
  .of_fast binary_wf (by decide +kernel)

theorem code362 : Laid false labels text 132861 ConLecheX86.Text.Version37.fn.pn_lit 132910 :=
  .of_fast binary_wf (by decide +kernel)

theorem code363 : Laid false labels text 132910 ConLecheX86.Text.Version37.fn.pn_op 133474 :=
  .of_fast binary_wf (by decide +kernel)

theorem code364 : Laid false labels text 133474 ConLecheX86.Text.Version37.fn.pn_ref 133646 :=
  .of_fast binary_wf (by decide +kernel)

theorem code365 : Laid false labels text 133646 ConLecheX86.Text.Version37.fn.pn_sarr 133705 :=
  .of_fast binary_wf (by decide +kernel)

theorem code366 : Laid false labels text 133705 ConLecheX86.Text.Version37.fn.pn_str 133749 :=
  .of_fast binary_wf (by decide +kernel)

theorem code367 : Laid false labels text 133749 ConLecheX86.Text.Version37.fn.pn_variant 134069 :=
  .of_fast binary_wf (by decide +kernel)

theorem code368 : Laid false labels text 134069 ConLecheX86.Text.Version37.fn.pr_hoist.seg0 135156 :=
  .of_fast binary_wf (by decide +kernel)

theorem code369 : Laid false labels text 135156 ConLecheX86.Text.Version37.fn.pr_hoist.seg1 136407 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
