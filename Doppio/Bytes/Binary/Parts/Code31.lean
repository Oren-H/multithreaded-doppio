module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code31

The parts from 567 on, before 580, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code567 : Laid false labels text 245364 ConLecheX86.Text.Version37.fn.walks_b.seg3 246206 :=
  .of_fast binary_wf (by decide +kernel)

theorem code568 : Laid false labels text 246206 ConLecheX86.Text.Version37.fn.walks_b.seg4 247055 :=
  .of_fast binary_wf (by decide +kernel)

theorem code569 : Laid false labels text 247055 ConLecheX86.Text.Version37.fn.walks_b.seg5 247935 :=
  .of_fast binary_wf (by decide +kernel)

theorem code570 : Laid false labels text 247935 ConLecheX86.Text.Version37.fn.walks_b.seg6 248727 :=
  .of_fast binary_wf (by decide +kernel)

theorem code571 : Laid false labels text 248727 ConLecheX86.Text.Version37.fn.walks_b.seg7 248784 :=
  .of_fast binary_wf (by decide +kernel)

theorem code572 : Laid false labels text 248784 ConLecheX86.Text.Version37.fn.lift_keep.seg0 249659 :=
  .of_fast binary_wf (by decide +kernel)

theorem code573 : Laid false labels text 249659 ConLecheX86.Text.Version37.fn.lift_keep.seg1 249943 :=
  .of_fast binary_wf (by decide +kernel)

theorem code574 : Laid false labels text 249943 ConLecheX86.Text.Version37.fn.ps_lines_more.seg0 251117 :=
  .of_fast binary_wf (by decide +kernel)

theorem code575 : Laid false labels text 251117 ConLecheX86.Text.Version37.fn.ps_lines_more.seg1 251308 :=
  .of_fast binary_wf (by decide +kernel)

theorem code576 : Laid false labels text 251308 ConLecheX86.Text.Version37.fn.dq_last 251621 :=
  .of_fast binary_wf (by decide +kernel)

theorem code577 : Laid false labels text 251621 ConLecheX86.Text.Version37.fn.unres_walk 252248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code578 : Laid false labels text 252248 ConLecheX86.Text.Version37.fn.walk_back 252524 :=
  .of_fast binary_wf (by decide +kernel)

theorem code579 : Laid false labels text 252524 ConLecheX86.Text.Version37.fn.walk_back2 252718 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
