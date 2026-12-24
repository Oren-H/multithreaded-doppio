import ConLecheX86.F2.Prove.Walk.WnGMark
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.GoM (frame2 any_absorb any_frame)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- The state with the key and the slot's address pushed, above the stack's limit. -/
def Saved2 {V : Tables2} (x : GoMArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

set_option maxHeartbeats 4000000 in
/-- **The look at the stack and the two pushes.** -/
theorem wpS_look {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp}
    {ra : BitVec 64} {t s : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hh : Head x t s)
    (hE : ∀ s' : MachineData, Head x t s' → (s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)) → E (Kraken.Labels.label! "inst_rev_go_d") s')
    (h : ∀ s' : MachineData, Saved2 x t s' → wpS rest Q E s' (Satisfies (frame2 t.regs.rsp.toBitVec ra (keyOf x t) (slotAddr x t) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)))) :
    wpS (⸨prog|
      cmpq 96(%r14), %rsp
      jb inst_rev_go_d
      pushq %rdx
      pushq %rcx⸩ ++ rest) Q E s (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := hh
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, -⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlim, hrsp, -⟩ := id hargs
  simp only [MachineData.noMem] at hrsp hsa
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  refine wpS_law fun hlaw => ?_
  simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
  rw [← h14, ← h15, ← hsp]
  show wpS (_ :: _ :: _ :: _ :: rest) Q E s (Satisfies _)
  xstep 2
  ·
    intro m hm
    refine hE _ ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ ?_
    rw [hsp, h14, h15] at hm
    simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm
  · rename_i hlt
    have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact Nat.le_trans hlaw hlt
    have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
    have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
    xstep 2
    refine wpS_conseq (fun m' hm' => ?_) (h _ ⟨by rw [hsp], hsaved, hdf, hkept, hdi, hsi, hg⟩)
    rw [hdx, hcx, hsp, h14, h15, show dd - 8 - 8 = dd - 16 by lia] at hm'
    simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_mark]
    xsep hm'

end ConLecheX86.F2.Prove.Walk.GoN
