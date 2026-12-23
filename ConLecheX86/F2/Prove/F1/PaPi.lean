import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.PaPi
open_if_ns ConLecheX86.Prove.F1.PaPi

theorem code_eq_text : ConLecheX86.Prove.F1.PaPi.code = ConLecheX86.Text.Version14.fn.pa_pi := by rfl

variable [XHost]

abbrev paPiC (V : Tables2) : Contract (Args V ExprRec) := applyC V exprEntryF2 ConLecheX86.Prove.F1.PaPi.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaPi.Cut where
  lab | .entry => "pa_pi"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paPiC V).args x s ∧ (paPiC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paPiC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells wpS_open2 any_absorb)

omit [XHost] in
theorem exprEntry_forallE {p : PState} {i n f a : Nat} {bi : BinderInfoRec} {h : Handle} {st' : Store}
    (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32) (hf : f < p.exprs.size) (ha : a < p.exprs.size)
    (hmk : p.st.mkForallE2 p.exprs[f] p.exprs[a] = some (h, st')) :
    exprEntryF2 p i (.forallE n bi f a) = .ok { p with st := st', exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, lk, liftO, Array.getElem?_eq_getElem hf,
    Array.getElem?_eq_getElem ha, h32, and_self, ite_true, bind, Except.bind, hmk]
  rfl

end ConLecheX86.F2.Prove.F1.PaPi
