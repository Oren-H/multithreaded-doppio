import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaSort
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.PaBVar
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

namespace ConLecheX86.F2.Prove.F1.PaSort
open_if_ns ConLecheX86.Prove.F1.PaSort

theorem code_eq_text : ConLecheX86.Prove.F1.PaSort.code = ConLecheX86.Text.Version14.fn.pa_sort := by rfl

variable [XHost]

abbrev paSortC (V : Tables2) : Contract (Args V ExprRec) := applyC V exprEntryF2 ConLecheX86.Prove.F1.PaSort.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaSort.Cut where
  lab | .entry => "pa_sort"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paSortC V).args x s ∧ (paSortC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paSortC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

omit [XHost] in
/-- M5's step on a `sort` record whose maker succeeds. -/
theorem exprEntry_sort {p : PState} {i u : Nat} {h : Handle} {st' : Store} (hi : i = p.exprs.size)
    (hi32 : i < 2 ^ 32) (hu : u < p.levels.size) (hmk : p.st.mkSort2 p.levels[u] = some (h, st')) :
    exprEntryF2 p i (.sort u) = .ok { p with st := st', exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, lk, liftO, Array.getElem?_eq_getElem hu, h32, and_self, ite_true, bind,
    Except.bind, hmk]
  rfl

end ConLecheX86.F2.Prove.F1.PaSort
