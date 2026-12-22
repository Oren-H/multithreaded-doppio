import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable [XHost]

/-! ## Windows -/

theorem LoopRegs.same {V : Tables2} {W : RestView} {room : Room} {dc : Nat} {x : LsArgs V W}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V W} {s s' : MachineData}
    (h : LoopRegs room dc x t k p q s) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx = s.regs.rbx) (hr12 : s'.regs.r12 = s.regs.r12) (hr13 : s'.regs.r13 = s.regs.r13) :
    LoopRegs room dc x t k p q s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, h20⟩ := h
  refine ⟨?_, ?_, h14.trans h3, h15.trans h4, hdf, Kept.trans' h6 hk, ?_, ?_, h9, h10, h11, h12, h13, h14',
    h15', h16, h17, h18, h19, ?_⟩
  · rw [hrsp]; exact h1
  · rw [hrsp]; exact h2
  · rw [hbp]; exact h7
  · rw [hbx]; exact h8
  · rw [hr12, hr13]; exact h20

/-- `LoopRegs` at a state whose prediction registers changed: the rest as at `s`, the new prediction `hP`. -/
theorem LoopRegs.setP {V : Tables2} {W : RestView} {room : Room} {dc : Nat} {x : LsArgs V W}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V W} {s s' : MachineData}
    (h : LoopRegs room dc x t k p q s) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx = s.regs.rbx)
    (hP : ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred s'.regs.r12.toBitVec s'.regs.r13.toBitVec) :
    LoopRegs room dc x t k p q s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, -⟩ := h
  refine ⟨?_, ?_, h14.trans h3, h15.trans h4, hdf, Kept.trans' h6 hk, ?_, ?_, h9, h10, h11, h12, h13, h14',
    h15', h16, h17, h18, h19, hP⟩
  · rw [hrsp]; exact h1
  · rw [hrsp]; exact h2
  · rw [hbp]; exact h7
  · rw [hbx]; exact h8

/-! ## A load inside the memory assertion of a WP goal -/

end ConLecheX86.F2.Prove.F1.PsLines
