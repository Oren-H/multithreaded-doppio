module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code27

The parts from 386 on, before 413, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code386 : Laid false labels text 122818 ConLecheX86.Text.Version9.fn.st_gen_var 123081 :=
  .of_fast binary_wf (by decide +kernel)

theorem code387 : Laid false labels text 123081 ConLecheX86.Text.Version9.fn.st_intern_str 123238 :=
  .of_fast binary_wf (by decide +kernel)

theorem code388 : Laid false labels text 123238 ConLecheX86.Text.Version9.fn.st_mk_app 123582 :=
  .of_fast binary_wf (by decide +kernel)

theorem code389 : Laid false labels text 123582 ConLecheX86.Text.Version9.fn.st_mk_bignat 123748 :=
  .of_fast binary_wf (by decide +kernel)

theorem code390 : Laid false labels text 123748 ConLecheX86.Text.Version9.fn.st_mk_bvar 123872 :=
  .of_fast binary_wf (by decide +kernel)

theorem code391 : Laid false labels text 123872 ConLecheX86.Text.Version9.fn.st_mk_const 124166 :=
  .of_fast binary_wf (by decide +kernel)

theorem code392 : Laid false labels text 124166 ConLecheX86.Text.Version9.fn.st_mk_fvar 124479 :=
  .of_fast binary_wf (by decide +kernel)

theorem code393 : Laid false labels text 124479 ConLecheX86.Text.Version9.fn.st_mk_lam 124687 :=
  .of_fast binary_wf (by decide +kernel)

theorem code394 : Laid false labels text 124687 ConLecheX86.Text.Version9.fn.st_mk_let 125078 :=
  .of_fast binary_wf (by decide +kernel)

theorem code395 : Laid false labels text 125078 ConLecheX86.Text.Version9.fn.st_mk_limax 125116 :=
  .of_fast binary_wf (by decide +kernel)

theorem code396 : Laid false labels text 125116 ConLecheX86.Text.Version9.fn.st_mk_llist 125587 :=
  .of_fast binary_wf (by decide +kernel)

theorem code397 : Laid false labels text 125587 ConLecheX86.Text.Version9.fn.st_mk_lmax 125625 :=
  .of_fast binary_wf (by decide +kernel)

theorem code398 : Laid false labels text 125625 ConLecheX86.Text.Version9.fn.st_mk_lparam 125649 :=
  .of_fast binary_wf (by decide +kernel)

theorem code399 : Laid false labels text 125649 ConLecheX86.Text.Version9.fn.st_mk_lsucc 125679 :=
  .of_fast binary_wf (by decide +kernel)

theorem code400 : Laid false labels text 125679 ConLecheX86.Text.Version9.fn.st_mk_lzero 125697 :=
  .of_fast binary_wf (by decide +kernel)

theorem code401 : Laid false labels text 125697 ConLecheX86.Text.Version9.fn.st_mk_nanon 125720 :=
  .of_fast binary_wf (by decide +kernel)

theorem code402 : Laid false labels text 125720 ConLecheX86.Text.Version9.fn.st_mk_natlit 125755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code403 : Laid false labels text 125755 ConLecheX86.Text.Version9.fn.st_mk_nnum 125784 :=
  .of_fast binary_wf (by decide +kernel)

theorem code404 : Laid false labels text 125784 ConLecheX86.Text.Version9.fn.st_mk_nstr 125807 :=
  .of_fast binary_wf (by decide +kernel)

theorem code405 : Laid false labels text 125807 ConLecheX86.Text.Version9.fn.st_mk_pi 126015 :=
  .of_fast binary_wf (by decide +kernel)

theorem code406 : Laid false labels text 126015 ConLecheX86.Text.Version9.fn.st_mk_proj 126342 :=
  .of_fast binary_wf (by decide +kernel)

theorem code407 : Laid false labels text 126342 ConLecheX86.Text.Version9.fn.st_mk_sort 126372 :=
  .of_fast binary_wf (by decide +kernel)

theorem code408 : Laid false labels text 126372 ConLecheX86.Text.Version9.fn.st_mk_strlit 126412 :=
  .of_fast binary_wf (by decide +kernel)

theorem code409 : Laid false labels text 126412 ConLecheX86.Text.Version9.fn.std_axiom_ok 126738 :=
  .of_fast binary_wf (by decide +kernel)

theorem code410 : Laid false labels text 126738 ConLecheX86.Text.Version9.fn.str_lit_to_ctor 127091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code411 : Laid false labels text 127091 ConLecheX86.Text.Version9.fn.str_of_list 127290 :=
  .of_fast binary_wf (by decide +kernel)

theorem code412 : Laid false labels text 127290 ConLecheX86.Text.Version9.fn.struct_eta_cert 127568 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
