import ConLecheX86.Hand.PinTie.SetOk1a
import ConLecheX86.Hand.PinTie.SetOk1b
import ConLecheX86.Hand.PinTie.SetOk1c
import ConLecheX86.Hand.PinTie.SetOk1d

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

#set_blobs 1

#set_all 1 rel_v1

set_option maxRecDepth 1000000 in
#kernel_rfl setV_v1 (setV vLit1) (some natOpPinSet_v1)

/-- **Variant 1**: the scanned dump `dLit1` decodes to con-leche's `natOpPinSet_v1`. -/
theorem set_v1 : setE dLit1 = some natOpPinSet_v1 := setE_of_rel rel_v1 setV_v1

end ConLecheX86.Hand.PinTie
