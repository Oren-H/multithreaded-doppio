import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.DrvFold
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.EntryLayoutSlices
import AsmRead
import ConLecheX86Text.F9A2
import ConLecheX86Text.G6b1
import ConLecheX86.Prove.F9.DeclTbl30
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F10.PrepCuts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Values.PartFrSideM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (FrontOut TopModel)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Model.Layout (W_STACK_LO)

namespace ConLecheX86.Compose.ValuesM

/-- Dropping a middle conjunct into `anyHeap`. -/
theorem sep_drop_mid {P Q : SepProp} : (P ∗ Q) ∗ anyHeap ⊢ P ∗ anyHeap := by
  rw [sepConj_assoc]
  exact sepConj_mono_right (sepConj_anyHeap Q)

variable {code ro : Program} [XHost]

end ConLecheX86.Compose.ValuesM

/-! ## The axioms of what this file adds -/
