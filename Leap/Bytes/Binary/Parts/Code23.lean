module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code23

The parts from 332 on, before 345, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code332 : Laid false labels text 103358 ConLecheX86.Text.Version9.fn.pn_entry.seg1 103903 :=
  .of_fast binary_wf (by decide +kernel)

theorem code333 : Laid false labels text 103903 ConLecheX86.Text.Version9.fn.pn_idname 104077 :=
  .of_fast binary_wf (by decide +kernel)

theorem code334 : Laid false labels text 104077 ConLecheX86.Text.Version9.fn.pn_init 104114 :=
  .of_fast binary_wf (by decide +kernel)

theorem code335 : Laid false labels text 104114 ConLecheX86.Text.Version9.fn.pn_lit 104163 :=
  .of_fast binary_wf (by decide +kernel)

theorem code336 : Laid false labels text 104163 ConLecheX86.Text.Version9.fn.pn_op 104727 :=
  .of_fast binary_wf (by decide +kernel)

theorem code337 : Laid false labels text 104727 ConLecheX86.Text.Version9.fn.pn_ref 104899 :=
  .of_fast binary_wf (by decide +kernel)

theorem code338 : Laid false labels text 104899 ConLecheX86.Text.Version9.fn.pn_sarr 104958 :=
  .of_fast binary_wf (by decide +kernel)

theorem code339 : Laid false labels text 104958 ConLecheX86.Text.Version9.fn.pn_str 105002 :=
  .of_fast binary_wf (by decide +kernel)

theorem code340 : Laid false labels text 105002 ConLecheX86.Text.Version9.fn.pn_variant 105300 :=
  .of_fast binary_wf (by decide +kernel)

theorem code341 : Laid false labels text 105300 ConLecheX86.Text.Version9.fn.pr_hoist.seg0 106401 :=
  .of_fast binary_wf (by decide +kernel)

theorem code342 : Laid false labels text 106401 ConLecheX86.Text.Version9.fn.pr_hoist.seg1 107647 :=
  .of_fast binary_wf (by decide +kernel)

theorem code343 : Laid false labels text 107647 ConLecheX86.Text.Version9.fn.pr_hoist.seg2 107992 :=
  .of_fast binary_wf (by decide +kernel)

theorem code344 : Laid false labels text 107992 ConLecheX86.Text.Version9.fn.pr_prepare 108516 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
