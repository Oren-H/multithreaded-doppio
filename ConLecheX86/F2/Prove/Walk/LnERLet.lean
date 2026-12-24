import ConLecheX86.F2.Prove.Walk.LnECuts
import ConLecheX86.F2.Prove.Walk.LiftGoERLet
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln.E
export ConLecheX86.F2.Prove.Walk.LiftGoE (let_units)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_lett {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LnEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.nst) (ih : Below dd) (ty v b : Nat) :
    (cuts dd x R ra t).Region (LnEPost dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨h3, hv⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  obtain ⟨hdt, -, -⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hx.img.wf hv
  have hkf := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdt).2.1
  obtain ⟨hty, -, hspan⟩ := let_units hx.img hv (r := s.regs.rbx.toBitVec) (by rw [h3.rbx])
  have hwj : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hty]; lia
  simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    ·
      have he : Edge x ty := edge_of_ne hx.img hdt (by rw [← hty]; assumption)
      xcut (.letV ty v b x.nst)
      · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw⟩
      · simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xsep hm
    ·
      refine ask_kid (x := x) (t := t) (R := R) (ra := ra) (nst := x.nst) (c := ty) ih hx
        ⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩ hw hty hdt (by xtgt) ?_ ?_ ?_ ?_
      · simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xent
      · intro a' s' hends hm'
        exact Runs.done (Or.inl (e_end hends hm'))
      · intro st h
        exact Runs.done (Or.inl (Or.inr h))
      · intro s' nst' he hw'
        simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
        xrun hk
        xcut (.letV ty v b nst')
        · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, rfl, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw'⟩
        · simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

set_option maxHeartbeats 1000000 in
theorem r_letV {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LnEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (ty v b : Nat) (nst : Wn.NumSt) :
    (cuts dd x R ra t).Region (LnEPost dd x R ra t) (.letV ty v b nst) := by
  xenter hk
  obtain ⟨h3, hv, het, hw⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  obtain ⟨-, hdv, -⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hx.img.wf hv
  obtain ⟨-, hvv, hspan⟩ := let_units hx.img hv (r := s.regs.rbx.toBitVec) (by rw [h3.rbx])
  have hwj : s.regs.rbx.toBitVec.toNat + 3 < x.img.us.length := by lia
  simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    xcut (.last v nst)
    · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hvv, hdv,
        fun he => edge_letE hx.img.wf hv het he, hw⟩
    · simp only [Mem3, Cells, LnCells, StoreCells2, HotCellsApp2, HotCells]
      rw [← h3.r14, ← h3.r15]
      xsep hm

end ConLecheX86.F2.Prove.Walk.Ln.E
