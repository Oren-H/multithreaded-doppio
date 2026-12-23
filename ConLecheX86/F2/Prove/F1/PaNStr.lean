import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaNStr
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)

namespace ConLecheX86.F2.Prove.F1.PaNStr
open_if_ns ConLecheX86.Prove.F1.PaNStr

theorem code_eq_text : ConLecheX86.Prove.F1.PaNStr.code = ConLecheX86.Text.Version14.fn.pa_nstr := by rfl

variable [XHost]

abbrev paNStrC (V : Tables2) : Contract (Args V NameRec) :=
  applyBC V nameEntryMkF2 ConLecheX86.Prove.F1.PaNStr.regs ConLecheX86.Prove.F1.PaNStr.buf
    ConLecheX86.Prove.F1.PaNStr.buf ConLecheX86.Prove.F1.PaNStr.bufAcc

def cuts (V : Tables2) (dg : Nat) (x : Args V NameRec) (xs : String) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts ConLecheX86.Prove.F1.PaNStr.Cut where
  lab | .entry => "pa_nstr"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdx = t.regs.rdx ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paNStrC V).args x s ∧ (paNStrC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          (IdCells t.regs.r14.toBitVec x.ids ∗ (s.regs.rdx.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec))))) ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The proof -/

open ConLecheX86.Prove.F1.Apply (IdCells any_absorb drop3)

end ConLecheX86.F2.Prove.F1.PaNStr
