module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code30

The parts from 558 on, before 567, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code558 : Laid false labels text 238131 ConLecheX86.Text.Version37.fn.walk_was.seg2 239059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code559 : Laid false labels text 239059 ConLecheX86.Text.Version37.fn.walk_was.seg3 240031 :=
  .of_fast binary_wf (by decide +kernel)

theorem code560 : Laid false labels text 240031 ConLecheX86.Text.Version37.fn.walk_was.seg4 240979 :=
  .of_fast binary_wf (by decide +kernel)

theorem code561 : Laid false labels text 240979 ConLecheX86.Text.Version37.fn.walk_was.seg5 241579 :=
  .of_fast binary_wf (by decide +kernel)

theorem code562 : Laid false labels text 241579 ConLecheX86.Text.Version37.fn.block_keep.seg0 242461 :=
  .of_fast binary_wf (by decide +kernel)

theorem code563 : Laid false labels text 242461 ConLecheX86.Text.Version37.fn.block_keep.seg1 243036 :=
  .of_fast binary_wf (by decide +kernel)

theorem code564 : Laid false labels text 243036 ConLecheX86.Text.Version37.fn.walks_b.seg0 243882 :=
  .of_fast binary_wf (by decide +kernel)

theorem code565 : Laid false labels text 243882 ConLecheX86.Text.Version37.fn.walks_b.seg1 244610 :=
  .of_fast binary_wf (by decide +kernel)

theorem code566 : Laid false labels text 244610 ConLecheX86.Text.Version37.fn.walks_b.seg2 245364 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
