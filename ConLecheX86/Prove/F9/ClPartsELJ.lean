import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.EntryLayoutJoinSlices
import ConLecheX86Text.Checker5
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes Gaps ArgCellsOf ArgCells)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheckCap (PartsC FrontOutT)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F0.Layout (Args readCells cellsAt nb at' cellsAt_append cellsAt_filter)
open ConLecheX86.Prove.F0.LayoutJoinM (entryLayoutJoinC writesJoinM offsJoinM_eq memoOffs memoWordsM genCell)
open ConLecheX86.Model.Layout (S_OVL_GEN S_LOCAL_BASE S_LOCAL_MASK S_LOCAL_SHIFT S_LBV_BASE S_STACK_TOP S_ARENA_B
  S_WBASE S_IN_LEN S_WORK_LEN)

namespace ConLecheX86.Prove.F9.ClCheck.ELJ

/-- The word at the generation cell and the four memo words, in the order of the state block. -/
def memoZ : List Nat := [S_OVL_GEN, S_LOCAL_MASK, S_LOCAL_SHIFT, S_LOCAL_BASE, S_LBV_BASE]

def zeroOffsJ : List Nat := ELM.zeroOffsC.filter (· ∉ memoZ)

theorem z_setWidth : (0#64).setWidth 32 = 0#32 := by decide
theorem z_lo : (0#64).extractLsb' 0 32 = 0#32 := by decide
theorem z_hi : (0#64).extractLsb' 32 32 = 0#32 := by decide

variable [XHost]

/-! ## The fields -/

/-- The ghost values of the call. -/
def elx (a : CallArgs) : Args := ELM.elx a

/-- The frame the joined `entry_layout` leaves alone: the four argument words it does not read, the zero words
of `zeroOffsJ`, and the high u32 half (S_WALK_GEN) of the word at the generation cell. -/
def ElF (a : CallArgs) : SepProp :=
  ((Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 1416#64) ↦₆₄ a.pins) ∗
    ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗ cellsAt (Wof a) (zeroOffsJ.map (·, 0#64)) ∗
    ((Wof a + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ 0#32)

/-- What the joined `entry_layout` leaves beside the stack top and arena base words: the three words it read,
`ELM`'s other words over the map the call's L chose, the four memo words, the generation cell at `1`, the
frame. -/
def ElOut (a : CallArgs) : SepProp :=
  readCells (Wof a) (elx a) ∗ cellsAt (Wof a) (ELM.writesNoTopB (ELM.mapOf a) (Wof a) a.b.size (Lof a)) ∗
    cellsAt (Wof a) (memoWordsM (ELM.mapOf a) (Wof a) a.b.size) ∗ genCell (Wof a) (BitVec.ofNat 32 1) ∗ ElF a

/-! ## `PartsC` from these fields and the ones of `drv_fold`, `fr_main` and `cap_tiers` -/

/-! ## Axiom prints -/


end ConLecheX86.Prove.F9.ClCheck.ELJ
