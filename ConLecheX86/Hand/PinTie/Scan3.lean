import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.ScanOk3a
import ConLecheX86.Hand.PinTie.ScanOk3b
import ConLecheX86.Hand.PinTie.ScanOk3c
import ConLecheX86.Hand.PinTie.ScanOk3d

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

#scan_all dump3 toks_ok_v3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
#kernel_rfl items_v3 (scanItK 64 (itemsOf dump3.toks)) (some dLit3)

/-- **Dump 3**: the scanner gives the literal `dLit3`. -/
theorem scan_v3 : scanDumpL dump3 = some dLit3 := scan_of_toksK bytesOf_toks3 toks_ok_v3 items_v3

end ConLecheX86.Hand.PinTie
