module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code13

The parts from 254 on, before 273, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code254 : Laid false labels text 98135 ConLecheX86.Text.Version37.fn.byte_lit 98444 :=
  .of_fast binary_wf (by decide +kernel)

theorem code255 : Laid false labels text 98444 ConLecheX86.Text.Version37.fn.lit_shape_ok 98761 :=
  .of_fast binary_wf (by decide +kernel)

theorem code256 : Laid false labels text 98761 ConLecheX86.Text.Version37.fn.lps_eq 98796 :=
  .of_fast binary_wf (by decide +kernel)

theorem code257 : Laid false labels text 98796 ConLecheX86.Text.Version37.fn.lps_has 98823 :=
  .of_fast binary_wf (by decide +kernel)

theorem code258 : Laid false labels text 98823 ConLecheX86.Text.Version37.fn.lps_nodup 98868 :=
  .of_fast binary_wf (by decide +kernel)

theorem code259 : Laid false labels text 98868 ConLecheX86.Text.Version37.fn.lvl_equiv 99058 :=
  .of_fast binary_wf (by decide +kernel)

theorem code260 : Laid false labels text 99058 ConLecheX86.Text.Version37.fn.lvl_equiv_list 99164 :=
  .of_fast binary_wf (by decide +kernel)

theorem code261 : Laid false labels text 99164 ConLecheX86.Text.Version37.fn.lvl_flat 99748 :=
  .of_fast binary_wf (by decide +kernel)

theorem code262 : Laid false labels text 99748 ConLecheX86.Text.Version37.fn.lvl_leq.seg0 100602 :=
  .of_fast binary_wf (by decide +kernel)

theorem code263 : Laid false labels text 100602 ConLecheX86.Text.Version37.fn.lvl_leq.seg1 100796 :=
  .of_fast binary_wf (by decide +kernel)

theorem code264 : Laid false labels text 100796 ConLecheX86.Text.Version37.fn.lvl_leq_split 101202 :=
  .of_fast binary_wf (by decide +kernel)

theorem code265 : Laid false labels text 101202 ConLecheX86.Text.Version37.fn.lvl_nf.seg0 102447 :=
  .of_fast binary_wf (by decide +kernel)

theorem code266 : Laid false labels text 102447 ConLecheX86.Text.Version37.fn.lvl_nf.seg1 103260 :=
  .of_fast binary_wf (by decide +kernel)

theorem code267 : Laid false labels text 103260 ConLecheX86.Text.Version37.fn.lvl_nf.seg2 103529 :=
  .of_fast binary_wf (by decide +kernel)

theorem code268 : Laid false labels text 103529 ConLecheX86.Text.Version37.fn.lvl_simplify 103863 :=
  .of_fast binary_wf (by decide +kernel)

theorem code269 : Laid false labels text 103863 ConLecheX86.Text.Version37.fn.lvl_subst 104156 :=
  .of_fast binary_wf (by decide +kernel)

theorem code270 : Laid false labels text 104156 ConLecheX86.Text.Version37.fn.lvl_subst_m 104489 :=
  .of_fast binary_wf (by decide +kernel)

theorem code271 : Laid false labels text 104489 ConLecheX86.Text.Version37.fn.lvl_zero_where_zero 104832 :=
  .of_fast binary_wf (by decide +kernel)

theorem code272 : Laid false labels text 104832 ConLecheX86.Text.Version37.fn.lvl_zeroness 104994 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
