import ConLecheX86.F2.Prove.Walk.GoPVar

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

theorem r_bvar {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (_hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, i, hv⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, -, -, hkn, -, -, htop, -, hdec, hbpL, hcut, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, -, -, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, _⟩ := hstk'
  simp only [EntryMem, goPC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xstep 1
  refine var_step (y := Mid.of x) hkn htop hy0 hok.wf hv hdec hcut hbpL hfit (by rw [hdi]) (by rw [hbp])
    (by dsimp only [Mid.of]; xent) (by xent) (by xent) hsa'.arena hsa'.state hrA (fun W C fl hW hrunW => ?_)
  xrun hk
  xend
  refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ((enter_go hcut).symm.trans hrunW) hy0 ?_
  show m ⊨ _
  simp only [MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← hspB, ← h14, ← h15]
  xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
