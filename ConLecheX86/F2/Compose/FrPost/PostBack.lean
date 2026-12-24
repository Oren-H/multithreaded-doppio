import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.Bridge.StackMasks

open Kraken.X64
open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.Prove.F9.Decl (StackCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top lo)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out)
open ConLecheX86.F2.Compose.FrPost.PostJ (postCellsJ postCellsN postCellsJ_eq)
open ConLecheX86.F2.Compose.Bridge.StackMasks (loR)

namespace ConLecheX86.F2.Compose.FrPost.PostBack

variable [XHost] {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {preB : List (BitVec 8)} {x : Args T F H}

/-- **The reader's stack is the call stack's region.** -/
theorem post_back {a : CallArgs} {B : BitVec 64} {e : MachineData} {φ : Out T F H → Prop} :
    (∃∗ g, ⌜φ g⌝ ∗ postCellsJ preB x g (Wof a) B) ∗ StackCells (loR a) e ⊢
      (∃∗ g, ⌜φ g⌝ ∗ postCellsN preB x g (Wof a) B) ∗ StackCells (lo a) e := by
  rw [ConLecheX86.F2.Compose.Bridge.StackMasks.loR_lo]
  simp only [postCellsJ_eq]
  exact entails_refl _

end ConLecheX86.F2.Compose.FrPost.PostBack
