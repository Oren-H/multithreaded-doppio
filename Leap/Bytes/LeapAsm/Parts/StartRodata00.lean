module

public import Leap.Start.Text
public import Leap.Bytes.Fast
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.StartRodata
import all Leap.Start.Text

/-!
# The text over the bytes: file 1 of 1 of `ConLecheX86.Text.Start.rodata`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Start.rodata` over the section `.rodata` of the binary `leap-asm`: 2 parts, the
directives 0 to 472 of 472. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Start.rodata.seg0 :
    Holds LeapAsm.labels LeapAsm.startRodata 0 ConLecheX86.Text.Start.rodata.seg0 248 :=
  .of_fast (by decide +kernel)

theorem Leap.Bytes.LeapAsm.Start.rodata.seg1 :
    Holds LeapAsm.labels LeapAsm.startRodata 248 ConLecheX86.Text.Start.rodata.seg1 460 :=
  .of_fast (by decide +kernel)
