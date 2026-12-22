import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.ScanOk1a
import ConLecheX86.Hand.PinTie.ScanOk1b
import ConLecheX86.Hand.PinTie.ScanOk1c
import ConLecheX86.Hand.PinTie.ScanOk1d

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

#scan_all dump1 toks_ok_v1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
#kernel_rfl items_v1 (scanItK 64 (itemsOf dump1.toks)) (some dLit1)

/-- **Dump 1**: the scanner gives the literal `dLit1`. -/
theorem scan_v1 : scanDumpL dump1 = some dLit1 := scan_of_toksK bytesOf_toks1 toks_ok_v1 items_v1

end ConLecheX86.Hand.PinTie
