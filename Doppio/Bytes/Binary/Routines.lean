module

/-!
# Where the six system-call routines begin

The routines of `checker/start/os.s` follow the start code in the section `.text`.

Written by `checker/maker/bytes_layer.py`; not to be edited.
-/

@[expose] public section

namespace Doppio.Bytes.Binary

/-- The offset at which the start code ends and the first routine begins. -/
def osStart : Nat := 841

end Doppio.Bytes.Binary
