import ConLecheX86.Hand.PinTie.SetOk4a
import ConLecheX86.Hand.PinTie.SetOk4b
import ConLecheX86.Hand.PinTie.SetOk4c
import ConLecheX86.Hand.PinTie.SetOk4d

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

#set_blobs 4

#set_all 4 rel_v4

set_option maxRecDepth 1000000 in
#kernel_rfl setV_v4 (setV vLit4) (some natOpPinSet_v4)

/-- **Variant 4**: the scanned dump `dLit4` decodes to con-leche's `natOpPinSet_v4`. -/
theorem set_v4 : setE dLit4 = some natOpPinSet_v4 := setE_of_rel rel_v4 setV_v4

end ConLecheX86.Hand.PinTie
