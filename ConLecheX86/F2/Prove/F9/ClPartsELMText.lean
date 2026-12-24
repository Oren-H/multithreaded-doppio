import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutJoinMText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI W_STACK_HI_SM C_STACK_SLACK W_END W_SMALL_MIN)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck
open ConLecheX86.Prove.F9.Decl (room)
open ConLecheX86.Prove.F9.ClCheck.ELM (addr_hole_slotM addr_hole_topM addr_slotM)

namespace ConLecheX86.F2.Prove.F9.ClCheck.ELM

variable [XHost]
open ConLecheX86.Prove.F0.Layout (at' cellsAt cellsAt_filter)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (Args2 entryLayoutJoinC EntryLayoutJoinMeets writesJoinM)
open ConLecheX86.F2.Model.Layout (S_STACK_TOP S_ARENA_B)

/-- The text meets the contract, from the named obligation. -/
theorem el (hEL : EntryLayoutJoinMeets) {k k2 k3 : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.entry_layout k)
    (hk2 : XInfixAt ConLecheX86.F2.Prove.F0.EntryLayoutX.code k2) (hk3 : XInfixAt ConLecheX86.F2.Prove.F0.WkEntry.code k3) :
    entryLayoutJoinC.Meets 32 (Kraken.Labels.label! "wk_entry") :=
  hEL hk hk2 hk3

end ConLecheX86.F2.Prove.F9.ClCheck.ELM
