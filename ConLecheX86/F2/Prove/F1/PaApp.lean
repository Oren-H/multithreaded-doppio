import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2C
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

namespace ConLecheX86.F2.Prove.F1.PaApp
open_if_ns ConLecheX86.Prove.F1.PaApp

theorem code_eq_text : ConLecheX86.Prove.F1.PaApp.code = ConLecheX86.Text.Version14.fn.pa_app := by rfl

variable [XHost]

abbrev paAppC (V : Tables2) : Contract (Args V ExprRec) := applyC V exprEntryF2 ConLecheX86.Prove.F1.PaApp.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V ExprRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaApp.Cut where
  lab | .entry => "pa_app"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paAppC V).args x s ∧ (paAppC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paAppC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The proof -/

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells wpS_open2 any_absorb)

end ConLecheX86.F2.Prove.F1.PaApp
