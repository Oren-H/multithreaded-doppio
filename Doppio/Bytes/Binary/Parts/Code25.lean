module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code25

The parts from 456 on, before 467, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code456 : Laid false labels text 171695 ConLecheX86.Text.Version26.fn.trust_compiler_ok 171800 :=
  .of_fast binary_wf (by decide +kernel)

theorem code457 : Laid false labels text 171800 ConLecheX86.Text.Version26.fn.unfold_def.seg0 172601 :=
  .of_fast binary_wf (by decide +kernel)

theorem code458 : Laid false labels text 172601 ConLecheX86.Text.Version26.fn.unfold_def.seg1 173450 :=
  .of_fast binary_wf (by decide +kernel)

theorem code459 : Laid false labels text 173450 ConLecheX86.Text.Version26.fn.unfold_def.seg2 173964 :=
  .of_fast binary_wf (by decide +kernel)

theorem code460 : Laid false labels text 173964 ConLecheX86.Text.Version26.fn.unit_like_loop 174545 :=
  .of_fast binary_wf (by decide +kernel)

theorem code461 : Laid false labels text 174545 ConLecheX86.Text.Version26.fn.unres_class 175101 :=
  .of_fast binary_wf (by decide +kernel)

theorem code462 : Laid false labels text 175101 ConLecheX86.Text.Version26.fn.walk_wrap 175159 :=
  .of_fast binary_wf (by decide +kernel)

theorem code463 : Laid false labels text 175159 ConLecheX86.Text.Version26.fn.whnf 175542 :=
  .of_fast binary_wf (by decide +kernel)

theorem code464 : Laid false labels text 175542 ConLecheX86.Text.Version26.fn.whnf_core.seg0 176415 :=
  .of_fast binary_wf (by decide +kernel)

theorem code465 : Laid false labels text 176415 ConLecheX86.Text.Version26.fn.whnf_core.seg1 177299 :=
  .of_fast binary_wf (by decide +kernel)

theorem code466 : Laid false labels text 177299 ConLecheX86.Text.Version26.fn.whnf_core.seg2 178155 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
