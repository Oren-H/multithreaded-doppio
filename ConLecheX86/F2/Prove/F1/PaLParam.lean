import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaLParam
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.ApplySteps2F104
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F1.ApplyLN

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')

namespace ConLecheX86.F2.Prove.F1.PaLParam
open_if_ns ConLecheX86.Prove.F1.PaLParam

theorem code_eq_text : ConLecheX86.Prove.F1.PaLParam.code = ConLecheX86.Text.Version14.fn.pa_lparam := by rfl

variable [XHost]

abbrev paLParamC (V : Tables2) : Contract (Args V LevelRec) := applyC V levelEntryF2 ConLecheX86.Prove.F1.PaLParam.regs

def cuts (V : Tables2) (dg : Nat) (x : Args V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.F1.PaLParam.Cut where
  lab | .entry => "pa_lparam"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paLParamC V).args x s ∧ (paLParamC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLParamC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

end ConLecheX86.F2.Prove.F1.PaLParam
