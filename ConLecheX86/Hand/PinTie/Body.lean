import ConLecheX86.Hand.PinTie.BodyCmd
import ConLecheX86Text.PinData_7dff9c53

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Hand.Own.PinCarve (blockDirs)

#pin_words_len pinWords_length

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#pin_body ConLecheX86.Text.PinData_7dff9c53.body body_eq

end ConLecheX86.Hand.PinTie
