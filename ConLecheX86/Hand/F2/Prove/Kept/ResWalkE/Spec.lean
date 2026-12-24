import ConLecheX86.Hand.F2.Prove.Kept.ResWalkX
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Call

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E

variable [XHost]

/-- **What the walk has done** where it stops with the answer `b`: the R set, the arena's words, the memory. -/
def Got (x : RArgs) (b : Bool) (R : SepProp) (ra : Int64) (t s : MachineData) : Prop :=
  ∃ (vis' : HSet) (us' : List (BitVec 32)), RwRes x b vis' ∧ ArenaOK2 { x.st with res := vis' } us' ∧ FreshW x.st x.us us' ∧
    s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x us' t.regs.rsp.toBitVec ∗ R)

/-- **Where a run of `res_walk_set` stops.** -/
def SetOut (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧ st.data.regs.rdx = t.regs.rdx ∧
      st.data.regs.rax.toBitVec = 1#64 ∧ Got x true R ra t st.data) ∨
  (st.pc = Kraken.Labels.label! "res_walk_set__no" ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧ st.data.regs.rdx = t.regs.rdx ∧ Got x false R ra t st.data) ∨
  (GiveUpAt t.noMem st.pc st.data.noMem ∧ st.pc = Kraken.Labels.label! "cl_exhausted" ∧ st.data.dmem ⊨ anyHeap ∗ R)

/-- What a call of `res_walk_set` is given. -/
structure SetPre (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop where
  args : (resWalkXB n).args x t.noMem
  new : x.vis.contains x.h = false
  acc : (resWalkXB n).acc x t.noMem
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  rax : t.regs.rax.toBitVec = 1#64
  mem : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.us t.regs.rsp.toBitVec ∗ R)

/-- **Every call of `res_walk_set` below the height `n` ends in `SetOut`.** -/
def SetRuns (n : Nat) : Prop :=
  ∀ (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData), SetPre n x R ra t → Runs (Kraken.Labels.label! "res_walk_set") t (SetOut x R ra t)

end ConLecheX86.F2.Prove.Kept.Fresh.E
