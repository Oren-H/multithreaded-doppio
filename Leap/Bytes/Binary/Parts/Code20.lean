module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code20

The parts from 280 on, before 302, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code280 : Laid false labels text 88791 ConLecheX86.Text.Version9.fn.pa_ind_res 89307 :=
  .of_fast binary_wf (by decide +kernel)

theorem code281 : Laid false labels text 89307 ConLecheX86.Text.Version9.fn.pa_lam 89410 :=
  .of_fast binary_wf (by decide +kernel)

theorem code282 : Laid false labels text 89410 ConLecheX86.Text.Version9.fn.pa_let 89527 :=
  .of_fast binary_wf (by decide +kernel)

theorem code283 : Laid false labels text 89527 ConLecheX86.Text.Version9.fn.pa_limax 89629 :=
  .of_fast binary_wf (by decide +kernel)

theorem code284 : Laid false labels text 89629 ConLecheX86.Text.Version9.fn.pa_lmax 89731 :=
  .of_fast binary_wf (by decide +kernel)

theorem code285 : Laid false labels text 89731 ConLecheX86.Text.Version9.fn.pa_lparam 89825 :=
  .of_fast binary_wf (by decide +kernel)

theorem code286 : Laid false labels text 89825 ConLecheX86.Text.Version9.fn.pa_lps 89938 :=
  .of_fast binary_wf (by decide +kernel)

theorem code287 : Laid false labels text 89938 ConLecheX86.Text.Version9.fn.pa_lsucc 90028 :=
  .of_fast binary_wf (by decide +kernel)

theorem code288 : Laid false labels text 90028 ConLecheX86.Text.Version9.fn.pa_natval 90211 :=
  .of_fast binary_wf (by decide +kernel)

theorem code289 : Laid false labels text 90211 ConLecheX86.Text.Version9.fn.pa_nnum 90304 :=
  .of_fast binary_wf (by decide +kernel)

theorem code290 : Laid false labels text 90304 ConLecheX86.Text.Version9.fn.pa_nstr 90403 :=
  .of_fast binary_wf (by decide +kernel)

theorem code291 : Laid false labels text 90403 ConLecheX86.Text.Version9.fn.pa_pi 90506 :=
  .of_fast binary_wf (by decide +kernel)

theorem code292 : Laid false labels text 90506 ConLecheX86.Text.Version9.fn.pa_proj 90637 :=
  .of_fast binary_wf (by decide +kernel)

theorem code293 : Laid false labels text 90637 ConLecheX86.Text.Version9.fn.pa_push 90698 :=
  .of_fast binary_wf (by decide +kernel)

theorem code294 : Laid false labels text 90698 ConLecheX86.Text.Version9.fn.pa_rlist 90747 :=
  .of_fast binary_wf (by decide +kernel)

theorem code295 : Laid false labels text 90747 ConLecheX86.Text.Version9.fn.pa_sort 90841 :=
  .of_fast binary_wf (by decide +kernel)

theorem code296 : Laid false labels text 90841 ConLecheX86.Text.Version9.fn.pa_strval 90925 :=
  .of_fast binary_wf (by decide +kernel)

theorem code297 : Laid false labels text 90925 ConLecheX86.Text.Version9.fn.pf_nat 91269 :=
  .of_fast binary_wf (by decide +kernel)

theorem code298 : Laid false labels text 91269 ConLecheX86.Text.Version9.fn.pg_ind 91439 :=
  .of_fast binary_wf (by decide +kernel)

theorem code299 : Laid false labels text 91439 ConLecheX86.Text.Version9.fn.pg_line.seg0 92690 :=
  .of_fast binary_wf (by decide +kernel)

theorem code300 : Laid false labels text 92690 ConLecheX86.Text.Version9.fn.pg_line.seg1 93839 :=
  .of_fast binary_wf (by decide +kernel)

theorem code301 : Laid false labels text 93839 ConLecheX86.Text.Version9.fn.pg_line.seg2 94797 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
