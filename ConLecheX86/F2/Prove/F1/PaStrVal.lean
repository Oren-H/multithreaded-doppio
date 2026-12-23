import ConLecheX86.Prove.F1.PaStrVal
import ConLecheX86.F2.Prove.F1.ApplyStepsWalk02
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)

namespace ConLecheX86.F2.Prove.F1.PaStrVal
open_if_ns ConLecheX86.Prove.F1.PaStrVal

theorem code_eq_text : ConLecheX86.Prove.F1.PaStrVal.code = ConLecheX86.Text.F2.fn.pa_strval := by rfl

variable [XHost]

abbrev paStrValC (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  applyBIC V exprEntryF2 ConLecheX86.Prove.F1.PaStrVal.regs (ConLecheX86.Prove.F1.PaStrVal.buf lr)
    (ConLecheX86.Prove.F1.PaStrVal.buf lr) ConLecheX86.Prove.F1.PaStrVal.bufAcc (fun p => LitResOK p.st lr)

def cuts (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : Args V ExprRec) (xs : String) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts ConLecheX86.Prove.F1.PaStrVal.Cut where
  lab | .entry => "pa_strval"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paStrValC V lr).args x s ∧ (paStrValC V lr).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          (IdCells t.regs.r14.toBitVec x.ids ∗ ((s.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗
            LitCell t.regs.r14.toBitVec lr)))) ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The proof -/

open ConLecheX86.Prove.F1.Apply (IdCells any_absorb drop3)

end ConLecheX86.F2.Prove.F1.PaStrVal
