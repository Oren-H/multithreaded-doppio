import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Values.F9PinsComp.C16

variable [XHost]

/-- The pins' one tables view (`PinsCIGeo.TG`). -/
abbrev TC (i0 : StoreTImg) : Tables2 := ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)

end ConLecheX86.F2.Compose.Values.F9PinsComp.C16
