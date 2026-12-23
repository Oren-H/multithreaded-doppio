import ConLecheX86.F2.Prove.Walk.LiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__last`**. -/
theorem r_last {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (ih : Below dd) (c : Nat) (ws : List (BitVec 64)) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.last c ws) := by
  xenter hk
  obtain ⟨h3, hdi, hdec, hself, hw⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  have hkf := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdec).2.1
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; omega
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    ·
      have he : Edge x c := edge_of_ne hx.img hdec (by rw [← hdi]; assumption)
      xcut (.out ws)
      · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hself he, hw⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xsep hm
    ·
      refine ask_kid (x := x) (t := t) (R := R) (ra := ra) (ws := ws) (c := c) ih hx
        ⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩ hw hdi hdec (by xtgt) ?_ ?_ ?_
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xent
      · intro a' s' hends hm'
        exact Runs.done (Or.inl (e_end hends hm'))
      · intro s' ws' he hw'
        simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        xrun hk
        xcut (.out ws')
        · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, rfl, h3.kept, h3.lim, h3.rbx⟩, hself he, hw'⟩
        · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
