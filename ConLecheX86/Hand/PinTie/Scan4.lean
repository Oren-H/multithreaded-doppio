import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.ScanOk4a
import ConLecheX86.Hand.PinTie.ScanOk4b
import ConLecheX86.Hand.PinTie.ScanOk4c
import ConLecheX86.Hand.PinTie.ScanOk4d

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

#scan_all dump4 toks_ok_v4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
#kernel_rfl items_v4 (scanItK 64 (itemsOf dump4.toks)) (some dLit4)

/-- **Dump 4**: the scanner gives the literal `dLit4`. -/
theorem scan_v4 : scanDumpL dump4 = some dLit4 := scan_of_toksK bytesOf_toks4 toks_ok_v4 items_v4

end ConLecheX86.Hand.PinTie
