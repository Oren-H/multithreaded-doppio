import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.StateBlock

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F0.Layout (at' cellsAt)
open ConLecheX86.Prove.F9.ClCheck (zbytes ArgCells saved0 exitCells_def)
open ConLecheX86.Prove.Exit (ExitCells)

namespace ConLecheX86.F2.Prove.F9.ClCheck

open ConLecheX86.F2.Model.Layout (S_FUEL S_WBASE S_IN S_IN_LEN S_PINS S_PINS_LEN S_WORK_LEN S_SIZE W_S)

/-- The fourteen words split off the state block before `entry_layout`: the
seven saved words S+0..48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_WORK_LEN, S_PINS, S_PINS_LEN
(zero: at a text that holds its pin data no entry writes them). -/
def clOffs : List Nat :=
  [0, 8, 16, 24, 32, 40, 48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS, S_PINS_LEN, S_WORK_LEN]

/-- Every other word of the state block (`S_SIZE` bytes): zero at the call (the work region is zero, `callPre`). -/
def gapOffs : List Nat :=
  ((List.range (S_SIZE / 8)).map (8 * ·)).filter (· ∉ clOffs)

def Gaps (S : BitVec 64) : SepProp :=
  cellsAt S (gapOffs.map (·, 0#64))

/-- The two lists together are every multiple of 8 below `S_SIZE`, each once. -/
theorem stateOffs_perm : (clOffs ++ (gapOffs ++ [])).Perm ((List.range 512).map (8 * ·)) := by
  decide +kernel

/-- **The zero state block** is the fourteen words (zero) and the gaps. -/
theorem block0 (S : BitVec 64) :
    zbytes S 4096 ⊢ ExitCells S saved0 ∗ ArgCells S 0 0 0 0 0 0 0 ∗ Gaps S := by
  have e0 : at' S W_S = S := by
    simp [at', W_S]
  have hz : S + BitVec.ofNat 64 0 = S := by simp
  have h := ConLecheX86.F2.Prove.F0.Layout.state_block_cells_of_perm S clOffs gapOffs [] stateOffs_perm
  rw [e0] at h
  unfold zbytes
  rw [show (4096 : Nat) = S_SIZE from rfl, show (0#8 : BitVec 8) = 0 from rfl, h]
  simp only [clOffs, List.map_cons, List.map_nil, cellsAt, sepConj_emp, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS,
    S_PINS_LEN, S_WORK_LEN, hz, exitCells_def, ArgCells, Gaps, saved0]
  xent

open ConLecheX86.Prove.F9.ClCheck (Wof Lof) in
abbrev ArgCellsOfW (a : ConLecheX86.Check.CallArgs) : SepProp :=
  ArgCells (Wof a) 4611686018427387904#64 (Wof a) (BitVec.ofNat 64 a.b.size) (BitVec.ofNat 64 (Lof a)) a.inp
    0#64 0#64

end ConLecheX86.F2.Prove.F9.ClCheck
