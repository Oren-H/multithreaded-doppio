import ConLecheX86.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.Hand.Prove.F1.PsLinesPred2
import ConLecheX86.Hand.Prove.F1.PsLinesPred627

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView}

/-! ## The code: the blocks of the version's text -/

/-! ## The cursor view -/

/-! ## The cut table -/

variable [XHost]

/-- What holds at every cut of the loop, before or inside line `k`: the frame (`rsp` 56 below the entry's, aligned
for a call; r14, r15, DF, the machine constants kept), `rbp` = e, `rbx` = line `k`'s first byte, the parse state `p`
after the first `k` lines with its image `q`, the access facts, and the prediction in `r12`, `r13`. -/
def LoopRegs (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (k : Nat) (p : PState) (q : PImg V W)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbp.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧
  k ≤ x.ls.length ∧ linesM room x.p (x.ls.take k) = .ok p ∧ POK V W p q ∧
  PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧
  ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L ∧ RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
  StackAt (dc + 64) t.regs.rsp.toBitVec ∧ dc + 72 < 2 ^ 64 ∧
  ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred s.regs.r12.toBitVec s.regs.r13.toBitVec

end ConLecheX86.F2.Prove.F1.PsLines
