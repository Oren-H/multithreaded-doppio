module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version29

/-!
# A text over the bytes of its section: Code15

The parts from 267 on, before 283, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code267 : Laid false labels text 100374 ConLecheX86.Text.Version29.fn.lvl_simplify 100708 :=
  .of_fast binary_wf (by decide +kernel)

theorem code268 : Laid false labels text 100708 ConLecheX86.Text.Version29.fn.lvl_subst 101001 :=
  .of_fast binary_wf (by decide +kernel)

theorem code269 : Laid false labels text 101001 ConLecheX86.Text.Version29.fn.lvl_subst_m 101334 :=
  .of_fast binary_wf (by decide +kernel)

theorem code270 : Laid false labels text 101334 ConLecheX86.Text.Version29.fn.lvl_zero_where_zero 101677 :=
  .of_fast binary_wf (by decide +kernel)

theorem code271 : Laid false labels text 101677 ConLecheX86.Text.Version29.fn.lvl_zeroness 101839 :=
  .of_fast binary_wf (by decide +kernel)

theorem code272 : Laid false labels text 101839 ConLecheX86.Text.Version29.fn.major_is_proof 101977 :=
  .of_fast binary_wf (by decide +kernel)

theorem code273 : Laid false labels text 101977 ConLecheX86.Text.Version29.fn.major_to_ctor 102868 :=
  .of_fast binary_wf (by decide +kernel)

theorem code274 : Laid false labels text 102868 ConLecheX86.Text.Version29.fn.mk_app_n 102955 :=
  .of_fast binary_wf (by decide +kernel)

theorem code275 : Laid false labels text 102955 ConLecheX86.Text.Version29.fn.moved 103648 :=
  .of_fast binary_wf (by decide +kernel)

theorem code276 : Laid false labels text 103648 ConLecheX86.Text.Version29.fn.names_consts 104438 :=
  .of_fast binary_wf (by decide +kernel)

theorem code277 : Laid false labels text 104438 ConLecheX86.Text.Version29.fn.names_pass 104555 :=
  .of_fast binary_wf (by decide +kernel)

theorem code278 : Laid false labels text 104555 ConLecheX86.Text.Version29.fn.names_first 104863 :=
  .of_fast binary_wf (by decide +kernel)

theorem code279 : Laid false labels text 104863 ConLecheX86.Text.Version29.fn.check_constant_val 105196 :=
  .of_fast binary_wf (by decide +kernel)

theorem code280 : Laid false labels text 105196 ConLecheX86.Text.Version29.fn.pa_lparam 105494 :=
  .of_fast binary_wf (by decide +kernel)

theorem code281 : Laid false labels text 105494 ConLecheX86.Text.Version29.fn.nat_and 105638 :=
  .of_fast binary_wf (by decide +kernel)

theorem code282 : Laid false labels text 105638 ConLecheX86.Text.Version29.fn.nat_big.seg0 106512 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
