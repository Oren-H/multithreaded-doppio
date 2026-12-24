import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.WalkArena
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11.G0.StripModel

namespace ConLecheX86.Prove.F11.G0.Strip

variable [XHost]

/-! ## Facts about the bits the loop reads -/

/-! ## keep = 0: `ib_strip_pis_body`, `ib_strip_lams_body` -/

/-! ## keep = 1: `ib_strip_pis`, `ib_strip_lams` -/

open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)

/-! ### The W_IB list and room, as the loop leaves them -/

omit [XHost] in
theorem cells32_length (hs : List Handle) : (cells32 hs).length = hs.length := List.length_map _

end ConLecheX86.Prove.F11.G0.Strip
