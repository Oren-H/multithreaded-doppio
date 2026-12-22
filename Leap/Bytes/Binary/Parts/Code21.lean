module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code21

The parts from 302 on, before 317, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code302 : Laid false labels text 94797 ConLecheX86.Text.Version9.fn.pg_line.seg3 94934 :=
  .of_fast binary_wf (by decide +kernel)

theorem code303 : Laid false labels text 94934 ConLecheX86.Text.Version9.fn.pg_apply 95226 :=
  .of_fast binary_wf (by decide +kernel)

theorem code304 : Laid false labels text 95226 ConLecheX86.Text.Version9.fn.rn_front 95525 :=
  .of_fast binary_wf (by decide +kernel)

theorem code305 : Laid false labels text 95525 ConLecheX86.Text.Version9.fn.rn_parse 95691 :=
  .of_fast binary_wf (by decide +kernel)

theorem code306 : Laid false labels text 95691 ConLecheX86.Text.Version9.fn.rn_line 96136 :=
  .of_fast binary_wf (by decide +kernel)

theorem code307 : Laid false labels text 96136 ConLecheX86.Text.Version9.fn.rn_ids 96204 :=
  .of_fast binary_wf (by decide +kernel)

theorem code308 : Laid false labels text 96204 ConLecheX86.Text.Version9.fn.rn_ind 96622 :=
  .of_fast binary_wf (by decide +kernel)

theorem code309 : Laid false labels text 96622 ConLecheX86.Text.Version9.fn.pg_meta.seg0 97481 :=
  .of_fast binary_wf (by decide +kernel)

theorem code310 : Laid false labels text 97481 ConLecheX86.Text.Version9.fn.pg_meta.seg1 97578 :=
  .of_fast binary_wf (by decide +kernel)

theorem code311 : Laid false labels text 97578 ConLecheX86.Text.Version9.fn.pi_bool 97625 :=
  .of_fast binary_wf (by decide +kernel)

theorem code312 : Laid false labels text 97625 ConLecheX86.Text.Version9.fn.pi_desc 97685 :=
  .of_fast binary_wf (by decide +kernel)

theorem code313 : Laid false labels text 97685 ConLecheX86.Text.Version9.fn.pi_key 98004 :=
  .of_fast binary_wf (by decide +kernel)

theorem code314 : Laid false labels text 98004 ConLecheX86.Text.Version9.fn.pi_natlist 98194 :=
  .of_fast binary_wf (by decide +kernel)

theorem code315 : Laid false labels text 98194 ConLecheX86.Text.Version9.fn.pi_obj 98510 :=
  .of_fast binary_wf (by decide +kernel)

theorem code316 : Laid false labels text 98510 ConLecheX86.Text.Version9.fn.pi_objlist 98788 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
