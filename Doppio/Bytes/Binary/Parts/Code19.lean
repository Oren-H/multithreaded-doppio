module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code19

The parts from 356 on, before 374, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code356 : Laid false labels text 127184 ConLecheX86.Text.Version30.fn.pn_dump 127816 :=
  .of_fast binary_wf (by decide +kernel)

theorem code357 : Laid false labels text 127816 ConLecheX86.Text.Version30.fn.pn_entry.seg0 128950 :=
  .of_fast binary_wf (by decide +kernel)

theorem code358 : Laid false labels text 128950 ConLecheX86.Text.Version30.fn.pn_entry.seg1 129495 :=
  .of_fast binary_wf (by decide +kernel)

theorem code359 : Laid false labels text 129495 ConLecheX86.Text.Version30.fn.pn_idname 129669 :=
  .of_fast binary_wf (by decide +kernel)

theorem code360 : Laid false labels text 129669 ConLecheX86.Text.Version30.fn.pn_init 129706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code361 : Laid false labels text 129706 ConLecheX86.Text.Version30.fn.pn_lit 129755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code362 : Laid false labels text 129755 ConLecheX86.Text.Version30.fn.pn_op 130319 :=
  .of_fast binary_wf (by decide +kernel)

theorem code363 : Laid false labels text 130319 ConLecheX86.Text.Version30.fn.pn_ref 130491 :=
  .of_fast binary_wf (by decide +kernel)

theorem code364 : Laid false labels text 130491 ConLecheX86.Text.Version30.fn.pn_sarr 130550 :=
  .of_fast binary_wf (by decide +kernel)

theorem code365 : Laid false labels text 130550 ConLecheX86.Text.Version30.fn.pn_str 130594 :=
  .of_fast binary_wf (by decide +kernel)

theorem code366 : Laid false labels text 130594 ConLecheX86.Text.Version30.fn.pn_variant 130914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code367 : Laid false labels text 130914 ConLecheX86.Text.Version30.fn.pr_hoist.seg0 132001 :=
  .of_fast binary_wf (by decide +kernel)

theorem code368 : Laid false labels text 132001 ConLecheX86.Text.Version30.fn.pr_hoist.seg1 133252 :=
  .of_fast binary_wf (by decide +kernel)

theorem code369 : Laid false labels text 133252 ConLecheX86.Text.Version30.fn.pr_hoist.seg2 133630 :=
  .of_fast binary_wf (by decide +kernel)

theorem code370 : Laid false labels text 133630 ConLecheX86.Text.Version30.fn.pr_prepare 134154 :=
  .of_fast binary_wf (by decide +kernel)

theorem code371 : Laid false labels text 134154 ConLecheX86.Text.Version30.fn.prepare_major 134357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code372 : Laid false labels text 134357 ConLecheX86.Text.Version30.fn.proof_irrel 134546 :=
  .of_fast binary_wf (by decide +kernel)

theorem code373 : Laid false labels text 134546 ConLecheX86.Text.Version30.fn.prop_irrel 134643 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
