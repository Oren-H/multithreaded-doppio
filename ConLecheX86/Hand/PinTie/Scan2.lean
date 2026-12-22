import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.ScanOk2a
import ConLecheX86.Hand.PinTie.ScanOk2b
import ConLecheX86.Hand.PinTie.ScanOk2c
import ConLecheX86.Hand.PinTie.ScanOk2d

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

#scan_all dump2 toks_ok_v2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
#kernel_rfl items_v2 (scanItK 64 (itemsOf dump2.toks)) (some dLit2)

/-- **Dump 2**: the scanner gives the literal `dLit2`. -/
theorem scan_v2 : scanDumpL dump2 = some dLit2 := scan_of_toksK bytesOf_toks2 toks_ok_v2 items_v2

end ConLecheX86.Hand.PinTie
