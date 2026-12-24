import ConLecheX86.F2.Prove.Walk.GoEEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx, hnb⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hc0 : GoM.StOK x t.regs.r14.toBitVec (GoM.St.init x) := StOK.initE hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  obtain ⟨v, hv, htg, hfl, hspan⟩ := GoM.node_at hok hdec
  rw [← hdi] at hdec hv htg hfl hspan hdi32
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have := GoM.units_pos' v; (try simp only [Handle] at hspan); omega
  simp only [GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xend
    exact GoM.go_exh (dm := dm) h14 h15 hdf hkept (GoM.any_absorb (GoM.any_absorb (GoM.any_frame hm)))
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact hlt
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  xrun hk
  ·
    have h' : (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 5#8 := by assumption
    obtain ⟨f, a, rfl⟩ := GoM.view_tag5 (GoM.tag_of_eq (by omega) htg h')
    xcut (.app f a)
    · exact ⟨⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi⟩, by rw [← hdi]; exact hv⟩
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have h' : (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 6#8 := by assumption
    obtain ⟨ty, b, rfl⟩ := GoM.view_tag6 (GoM.tag_of_eq (by omega) htg h')
    xcut (.bin true ty b)
    · exact ⟨⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi⟩, by rw [← hdi]; exact hv⟩
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have h' : (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 7#8 := by assumption
    obtain ⟨ty, b, rfl⟩ := GoM.view_tag7 (GoM.tag_of_eq (by omega) htg h')
    xcut (.bin false ty b)
    · exact ⟨⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi⟩, by rw [← hdi]; exact hv⟩
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have h' : (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 8#8 := by assumption
    obtain ⟨ty, y, b, rfl⟩ := GoM.view_tag8 (GoM.tag_of_eq (by omega) htg h')
    xcut (.letE ty y b)
    · exact ⟨⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi⟩, by rw [← hdi]; exact hv⟩
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have h' : (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 11#8 := by assumption
    obtain ⟨sn, i, e, rfl⟩ := GoM.view_tag11 (GoM.tag_of_eq (by omega) htg h')
    xcut (.proj sn i e)
    · exact ⟨⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hdi, hsi⟩, by rw [← hdi]; exact hv⟩
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have hn : ∀ n, ((BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 == BitVec.ofNat 8 n) = false →
        tagOf (.e v) ≠ n := fun n h => GoM.tag_of_ne htg h
    have h1 : tagOf (.e v) ≠ 1 := by
      intro h1
      obtain ⟨i, rfl⟩ := GoM.view_tag1 h1
      exact hnb i (by rw [← hdi]; exact hv)
    have hrun := go_leaf (args := x.args) (n := x.vs.length) (k := x.k) (d := t.regs.rbp.toBitVec.toNat) hv
      h1 (hn 5 (by assumption)) (hn 6 (by assumption)) (hn 7 (by assumption)) (hn 8 (by assumption)) (hn 11 (by assumption))
    have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
    xcut (.out (GoM.St.init x) s.regs.rdi.toBitVec.toNat)
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, e1, ?_, hc0⟩
      show GoM.Run x t s.regs.rdi.toBitVec.toNat x.st
      rw [GoM.Run, ← hdi]; exact hrun
    · rw [hdx, hcx, hbx, hbp, h12, hsp, h14, h15, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
