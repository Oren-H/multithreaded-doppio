module

public import Leap.Bytes.Section
public import Leap.Bytes.Binary.Rodata

/-!
# The section `.hand.rodata` of the binary `leap-asm`

Written by `checker/maker/bytes_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/bytes_lean.py --check` compares this file with what the script writes.

`rodata`: the address of the section's first byte in the running program (the binary is not
relocated: the loader maps the section's segment at this address), its size, and its bytes.
The bytes are those of the section `.hand.rodata` of `checker/bin/leap`, at the same address: the script
compares the two sections, and the bytes are taken from `Leap.Bytes.Binary.rodata`, where they are
written.
-/

@[expose] public section

namespace Leap.Bytes.LeapAsm

/-- The section `.hand.rodata`: 2688800 bytes at `0x30000000`. -/
def rodata : Section where
  sha256 := "f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df"
  name := ".hand.rodata"
  addr := 0x30000000
  size := 2688800
  rows := Leap.Bytes.Binary.rodata.rows

end Leap.Bytes.LeapAsm
