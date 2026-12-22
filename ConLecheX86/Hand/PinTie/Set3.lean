import ConLecheX86.Hand.PinTie.SetOk3a
import ConLecheX86.Hand.PinTie.SetOk3b
import ConLecheX86.Hand.PinTie.SetOk3c
import ConLecheX86.Hand.PinTie.SetOk3d

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

#set_blobs 3

#set_all 3 rel_v3

set_option maxRecDepth 1000000 in
#kernel_rfl setV_v3 (setV vLit3) (some natOpPinSet_v3)

/-- **Variant 3**: the scanned dump `dLit3` decodes to con-leche's `natOpPinSet_v3`. -/
theorem set_v3 : setE dLit3 = some natOpPinSet_v3 := setE_of_rel rel_v3 setV_v3

end ConLecheX86.Hand.PinTie
