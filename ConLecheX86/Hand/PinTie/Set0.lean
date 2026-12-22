import ConLecheX86.Hand.PinTie.SetOk0a
import ConLecheX86.Hand.PinTie.SetOk0b
import ConLecheX86.Hand.PinTie.SetOk0c
import ConLecheX86.Hand.PinTie.SetOk0d

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

#set_blobs 0

#set_all 0 rel_v0

set_option maxRecDepth 1000000 in
#kernel_rfl setV_v0 (setV vLit0) (some natOpPinSet_v0)

/-- **Variant 0**: the scanned dump `dLit0` decodes to con-leche's `natOpPinSet_v0`. -/
theorem set_v0 : setE dLit0 = some natOpPinSet_v0 := setE_of_rel rel_v0 setV_v0

end ConLecheX86.Hand.PinTie
