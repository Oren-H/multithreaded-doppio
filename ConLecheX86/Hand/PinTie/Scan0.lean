import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.ScanOk0a
import ConLecheX86.Hand.PinTie.ScanOk0b
import ConLecheX86.Hand.PinTie.ScanOk0c
import ConLecheX86.Hand.PinTie.ScanOk0d

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

#scan_all dump0 toks_ok_v0

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
#kernel_rfl items_v0 (scanItK 64 (itemsOf dump0.toks)) (some dLit0)

/-- **Dump 0**: the scanner gives the literal `dLit0`. -/
theorem scan_v0 : scanDumpL dump0 = some dLit0 := scan_of_toksK bytesOf_toks0 toks_ok_v0 items_v0

end ConLecheX86.Hand.PinTie
