import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open ConLecheX86.Model

open ConLecheX86.F2.Prove.F9.IfaceWhole

open ConLecheX86.Link (BasisExt.node_isSome_ext BasisExt.decodeE_isSome_ext BasisExt.decD_isSome_ext)

namespace ConLecheX86.F2.Link.IfaceWholeFacts

variable {L2 : Lim2}

/-- R copy of `ifaceWholeLaws` (the marking resolve step).
 **`IfaceWholeLawsR` holds** (no hypothesis): both laws by the store's growth alone. -/
theorem ifaceWholeLawsR (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) :
    IfaceWholeLawsR L2 rd room cap preB where
  basis_stable _ _ _ hl hx _ h := ConLecheX86.F2.Link.basisOkM3RU5_stableR L2 hx hl.1 h
  live_kind _ _ _ hl hx := recLiveW_ext hx hl

end ConLecheX86.F2.Link.IfaceWholeFacts
