import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.Prove.F9.ArmsWholeFacts
import ConLecheX86.Prove.F9.ArmsWholeRead
import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.TierF11

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KImg KRep KCells KAcc KnotWords fuelTop cStackSlack)
open ConLecheX86.Prove.F11 (TierI IGeom IbRoomOK IbRoom IbRoomAcc)
open ConLecheX86.Prove.F11.Blk (ArmBridge EnvGrows EnvGrowImg)
open ConLecheX86.Prove.F9.Arms (ArmsI)
open ConLecheX86.Prove.F9.IfaceWhole (CW DG GrowsW LoOKW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (Views)

namespace ConLecheX86.Compose.Values.ArmBridgeWholeM

variable [XHost]

omit [XHost] in
/-- `Except.map` of the identity on pairs. -/
theorem except_map_pair_id {ε α β : Type} (e : Except ε (α × β)) :
    e = Except.map (fun p => (p.1, p.2)) e := by
  cases e <;> rfl

section Fields
variable (M : LMap) (V : Views)

end Fields

end ConLecheX86.Compose.Values.ArmBridgeWholeM
