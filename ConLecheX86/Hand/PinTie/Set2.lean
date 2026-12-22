import ConLecheX86.Hand.PinTie.SetOk2a
import ConLecheX86.Hand.PinTie.SetOk2b
import ConLecheX86.Hand.PinTie.SetOk2c
import ConLecheX86.Hand.PinTie.SetOk2d

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

#set_blobs 2

#set_all 2 rel_v2

set_option maxRecDepth 1000000 in
#kernel_rfl setV_v2 (setV vLit2) (some natOpPinSet_v2)

/-- **Variant 2**: the scanned dump `dLit2` decodes to con-leche's `natOpPinSet_v2`. -/
theorem set_v2 : setE dLit2 = some natOpPinSet_v2 := setE_of_rel rel_v2 setV_v2

end ConLecheX86.Hand.PinTie
