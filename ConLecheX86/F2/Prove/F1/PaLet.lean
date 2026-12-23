import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaLet
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.PaBVar
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.MakersVC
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

namespace ConLecheX86.F2.Prove.F1.PaLet
open_if_ns ConLecheX86.Prove.F1.PaLet

theorem code_eq_text : ConLecheX86.Prove.F1.PaLet.code = ConLecheX86.Text.Version14.fn.pa_let := by rfl

variable [XHost]

abbrev paLetC (V : Tables2) : Contract (Args V ExprRec) := applyC V exprEntryF2 ConLecheX86.Prove.F1.PaLet.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaLet.Cut where
  lab | .entry => "pa_let"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paLetC V).args x s ∧ (paLetC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLetC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

omit [XHost] in
/-- M5's step on a `letE` record whose children are bound and whose maker succeeds. -/
theorem exprEntry_letE {p : PState} {i n ty vl bd : Nat} {nd : Bool} {h : Handle} {st' : Store}
    (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32) (ht : ty < p.exprs.size) (hv : vl < p.exprs.size)
    (hb : bd < p.exprs.size) (hmk : p.st.mkLetE2 p.exprs[ty] p.exprs[vl] p.exprs[bd] = some (h, st')) :
    exprEntryF2 p i (.letE n ty vl bd nd) = .ok { p with st := st', exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, lk, liftO, Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem hv,
    Array.getElem?_eq_getElem hb, h32, and_self, ite_true, bind, Except.bind, hmk]
  rfl

omit [XHost] in
/-- A cell of the expression map read at a register's index, as the handle it holds. -/
theorem cell_at {p : PState} {ids : IdImg} {img : StoreImg2} (hok : ImgOK p img ids) {r : BitVec 64} {j : Nat}
    (hr : r.toNat = j) (hj : j < p.exprs.size) :
    (BitVec.setWidth 64 (ids.ex.cells.getD ((r * 4#64).toNat / 4) 0#32)).toNat = p.exprs[j] := by
  have hs := hok.ex.size
  have hle := hok.ex.le
  have hcap := hok.cap
  have i1 : (r * 4#64).toNat / 4 = j := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
  rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (ids.ex.cells.getD j 0#32).isLt; omega)]
  exact hok.ex.cell j hj

end ConLecheX86.F2.Prove.F1.PaLet
