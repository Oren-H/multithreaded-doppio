module

public import Leap.Bytes.Section
public import Leap.Bytes.Binary.Text

/-!
# The section `.hand.text` of the binary `leap-asm`

Written by `checker/maker/bytes_lean.py` from `checker/bin/leap-asm`,
sha256 `f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df`. Not to be edited:
`python3 -I -B checker/maker/bytes_lean.py --check` compares this file with what the script writes.

`text`: the address of the section's first byte in the running program (the binary is not
relocated: the loader maps the section's segment at this address), its size, and its bytes.
The bytes are those of the section `.hand.text` of `checker/bin/leap`, at the same address: the script
compares the two sections, and the bytes are taken from `Leap.Bytes.Binary.text`, where they are
written.
-/

@[expose] public section

namespace Leap.Bytes.LeapAsm

/-- The section `.hand.text`: 128156 bytes at `0x20000000`. -/
def text : Section where
  sha256 := "f00ffb0aad291c9fc285c9c23d96e3ff2b0d7ac0c708f8337fec8017f86976df"
  name := ".hand.text"
  addr := 0x20000000
  size := 128156
  rows := Leap.Bytes.Binary.text.rows

end Leap.Bytes.LeapAsm
