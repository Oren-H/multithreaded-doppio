import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.EntryLayoutJoinSlices
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes ArgCellsOf ArgCells)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutT)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F0.Layout (Args cellsAt nb at' cellsAt_append cellsAt_filter)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.Model.Layout (S_OVL_GEN S_LOCAL_BASE S_LOCAL_MASK S_LOCAL_SHIFT S_LBV_BASE S_STACK_TOP S_ARENA_B
  S_WBASE S_IN_LEN S_WORK_LEN)

namespace ConLecheX86.Prove.F9.ClCheck.ELJ

theorem z_setWidth : (0#64).setWidth 32 = 0#32 := by decide
theorem z_lo : (0#64).extractLsb' 0 32 = 0#32 := by decide
theorem z_hi : (0#64).extractLsb' 32 32 = 0#32 := by decide

variable [XHost]

/-! ## The fields -/

/-! ## Axiom prints -/


end ConLecheX86.Prove.F9.ClCheck.ELJ
