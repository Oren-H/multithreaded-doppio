import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaLMax
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.PaBVar
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F1.ApplyStepsF102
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

namespace ConLecheX86.F2.Prove.F1.PaLMax
open_if_ns ConLecheX86.Prove.F1.PaLMax

theorem code_eq_text : ConLecheX86.Prove.F1.PaLMax.code = ConLecheX86.Text.Version14.fn.pa_lmax := by rfl

variable [XHost]

abbrev paLMaxC (V : Tables2) : Contract (Args V LevelRec) := applyC V levelEntryF2 ConLecheX86.Prove.F1.PaLMax.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaLMax.Cut where
  lab | .entry => "pa_lmax"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paLMaxC V).args x s ∧ (paLMaxC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLMaxC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

end ConLecheX86.F2.Prove.F1.PaLMax
