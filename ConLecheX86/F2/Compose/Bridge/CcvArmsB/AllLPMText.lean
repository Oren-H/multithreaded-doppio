import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
import ConLecheX86.Carry.Tie

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 HotCells HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice slice_split
  declRest declCells_split resZ_of_toNat)
open ConLecheX86.Hand.Prove.Lpu2.Top (allLPU2)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)

set_option maxRecDepth 100000 in
theorem inf3t_G9c1_all_lparams_defined_c16 :
    ConLecheX86.Text.Version29.fn.all_lparams_defined <:+: ConLecheX86.Text.Version29.code := by
  delta ConLecheX86.Text.Version29.code
  infix_tree

set_option maxRecDepth 100000 in
theorem inf3t_InstRev3_walk_wrap_c16 :
    ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version29.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version29.code
  infix_tree

theorem allLP_c16 [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) {ro : Program}
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hU : allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined")) :
    (ConLecheX86.F2.Prove.F9.Arms.allLPCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") :=
  allLP_bridge M O L hU

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
