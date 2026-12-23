import ConLecheX86.Hand.Prove.F7.InlineKnot
import ConLecheX86.F2.Prove.F5.MkAppNK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KAt KCells KRep KGeom KAcc KPadsKept StoreStep2)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Prove.F5.InlineLoops

namespace ConLecheX86.Hand.Prove.F7.InlineKnot

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

variable [XHost] (V : KView)

/-! ## B. The loop of `mk_app_n` -/

/-- The state after the loop, as `afterCall` is after a call: the registers the loop keeps (`KeptMk`) those of `s`,
the others, the flags and the memory those of the loop's end state `s'`, `df` clear. -/
def mkOut (s s' : MachineData) : MachineData :=
  { regs := { s'.regs with rsp := s.regs.rsp, rbp := s.regs.rbp, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }
    zmms := s'.zmms
    status := s'.status
    df := false
    dmem := s'.dmem }

omit [XHost] in
theorem mkOut_eq {s s' : MachineData} (hK : KeptMk s s') : mkOut s s' = s' := by
  obtain ⟨hsp, hbp, h12, h13, h14, h15, hdf, -⟩ := hK
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only at hsp hbp h12 h13 h14 h15 hdf
    simp only [mkOut, hsp, hbp, h12, h13, h14, h15, hdf]

end ConLecheX86.Hand.Prove.F7.InlineKnot
