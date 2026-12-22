import ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
import ConLecheX86.F2.Prove.F1.PaApp

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
open ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off off_lt Win win_cmp stk_call drop7 wpS_open4 nat_in_line in_bytes rd_at_off
  cursor_eq_iff wob_eq wob_low32 bytesU_take)
open ConLecheX86.Prove.F1.PsNat (not_isDigit_of)
open ConLecheX86.Prove.F1.PfNat (nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit.resolve)

variable {V : Tables2} {W : RestView} [XHost]

/-- The cut: the index's join. -/
inductive SCut (V : Tables2) (W : RestView) where
  | aj (n1 v1 n2 v2 : Nat)

/-- From `ps_lines__t6j_app` of line `j` (`st_mk_app`'s contract). -/
def scuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts (SCut V W) where
  lab
    | .aj .. => "ps_lines__t6j_app"
  pre
    | .aj n1 v1 n2 v2 => fun s => AjF room dc x t j p q n1 v1 n2 v2 s
  mem
    | .aj .. => fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .aj .. => fun _ => 1

/-- The loop invariant at line `j + 1`, at a state whose registers are those of a state `s` of line `j` but `rbx`,
which holds the next line's address. -/
theorem loopRegs_succ {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p p' : PState}
    {q q' : PImg V W} {s s' : MachineData} (hL : LoopRegs room dc x t j p q s)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hkept : Kept t s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)))
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (hj : j < x.ls.length)
    (hlm : linesM room x.p (x.ls.take (j + 1)) = .ok p') (hok : POK V W p' q')
    (hacc : PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q') (hgr : Grow2 x.q.img q'.img)
    (hkp : W.keep x.q.wi q'.wi) : LoopRegs room dc x t (j + 1) p' q' s' := by
  obtain ⟨hsp0, hal, h140, h150, -, -, hbp0, -, -, -, -, -, -, -, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  refine ⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept,
    by rw [hbp]; exact hbp0, hbx, by omega, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, ?_⟩
  rw [h12, h13]; exact hP

/-- `xdrop_s h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_s " ident : tactic
macro_rules
  | `(tactic| xdrop_s $h) => `(tactic| first | exact $h | (have h' := ConLecheX86.Prove.F1.Apply.any_absorb $h; xdrop_s h'))

end ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
