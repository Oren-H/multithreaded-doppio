module

public import Leap.Start.Text
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.StartText
import all Leap.Start.Text

/-!
# The text over the bytes: file 1 of 1 of `ConLecheX86.Text.Start.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Start.code` over the section `.text` of the binary `leap-asm`: 1 part, the directives 0
to 239 of 239. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Start.fn._start :
    Holds LeapAsm.labels LeapAsm.startText 0 ConLecheX86.Text.Start.fn._start 967 := by
  decide +kernel
