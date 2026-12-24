module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code24

The parts from 427 on, before 456, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code427 : Laid false labels text 164418 ConLecheX86.Text.Version26.fn.st_mk_bvar 164542 :=
  .of_fast binary_wf (by decide +kernel)

theorem code428 : Laid false labels text 164542 ConLecheX86.Text.Version26.fn.st_mk_const 164953 :=
  .of_fast binary_wf (by decide +kernel)

theorem code429 : Laid false labels text 164953 ConLecheX86.Text.Version26.fn.st_mk_fvar 165385 :=
  .of_fast binary_wf (by decide +kernel)

theorem code430 : Laid false labels text 165385 ConLecheX86.Text.Version26.fn.st_mk_lam 165841 :=
  .of_fast binary_wf (by decide +kernel)

theorem code431 : Laid false labels text 165841 ConLecheX86.Text.Version26.fn.st_mk_let 166552 :=
  .of_fast binary_wf (by decide +kernel)

theorem code432 : Laid false labels text 166552 ConLecheX86.Text.Version26.fn.st_mk_limax 166590 :=
  .of_fast binary_wf (by decide +kernel)

theorem code433 : Laid false labels text 166590 ConLecheX86.Text.Version26.fn.st_mk_llist 167250 :=
  .of_fast binary_wf (by decide +kernel)

theorem code434 : Laid false labels text 167250 ConLecheX86.Text.Version26.fn.st_mk_lmax 167288 :=
  .of_fast binary_wf (by decide +kernel)

theorem code435 : Laid false labels text 167288 ConLecheX86.Text.Version26.fn.st_mk_lparam 167312 :=
  .of_fast binary_wf (by decide +kernel)

theorem code436 : Laid false labels text 167312 ConLecheX86.Text.Version26.fn.st_mk_lsucc 167342 :=
  .of_fast binary_wf (by decide +kernel)

theorem code437 : Laid false labels text 167342 ConLecheX86.Text.Version26.fn.st_mk_lzero 167360 :=
  .of_fast binary_wf (by decide +kernel)

theorem code438 : Laid false labels text 167360 ConLecheX86.Text.Version26.fn.st_mk_nanon 167383 :=
  .of_fast binary_wf (by decide +kernel)

theorem code439 : Laid false labels text 167383 ConLecheX86.Text.Version26.fn.st_mk_natlit 167418 :=
  .of_fast binary_wf (by decide +kernel)

theorem code440 : Laid false labels text 167418 ConLecheX86.Text.Version26.fn.st_mk_nnum 167447 :=
  .of_fast binary_wf (by decide +kernel)

theorem code441 : Laid false labels text 167447 ConLecheX86.Text.Version26.fn.st_mk_nstr 167470 :=
  .of_fast binary_wf (by decide +kernel)

theorem code442 : Laid false labels text 167470 ConLecheX86.Text.Version26.fn.st_mk_pi 167926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code443 : Laid false labels text 167926 ConLecheX86.Text.Version26.fn.st_mk_proj 168361 :=
  .of_fast binary_wf (by decide +kernel)

theorem code444 : Laid false labels text 168361 ConLecheX86.Text.Version26.fn.st_mk_sort 168391 :=
  .of_fast binary_wf (by decide +kernel)

theorem code445 : Laid false labels text 168391 ConLecheX86.Text.Version26.fn.st_mk_strlit 168431 :=
  .of_fast binary_wf (by decide +kernel)

theorem code446 : Laid false labels text 168431 ConLecheX86.Text.Version26.fn.std_axiom_ok 168757 :=
  .of_fast binary_wf (by decide +kernel)

theorem code447 : Laid false labels text 168757 ConLecheX86.Text.Version26.fn.str_lit_to_ctor 169110 :=
  .of_fast binary_wf (by decide +kernel)

theorem code448 : Laid false labels text 169110 ConLecheX86.Text.Version26.fn.str_of_list 169309 :=
  .of_fast binary_wf (by decide +kernel)

theorem code449 : Laid false labels text 169309 ConLecheX86.Text.Version26.fn.struct_eta_cert 169587 :=
  .of_fast binary_wf (by decide +kernel)

theorem code450 : Laid false labels text 169587 ConLecheX86.Text.Version26.fn.struct_eta_expand 169741 :=
  .of_fast binary_wf (by decide +kernel)

theorem code451 : Laid false labels text 169741 ConLecheX86.Text.Version26.fn.struct_eta_full 170344 :=
  .of_fast binary_wf (by decide +kernel)

theorem code452 : Laid false labels text 170344 ConLecheX86.Text.Version26.fn.struct_unit_cert 170540 :=
  .of_fast binary_wf (by decide +kernel)

theorem code453 : Laid false labels text 170540 ConLecheX86.Text.Version26.fn.stuck_irrel 170816 :=
  .of_fast binary_wf (by decide +kernel)

theorem code454 : Laid false labels text 170816 ConLecheX86.Text.Version26.fn.subst_const0 171071 :=
  .of_fast binary_wf (by decide +kernel)

theorem code455 : Laid false labels text 171071 ConLecheX86.Text.Version26.fn.subst_const_all 171695 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
