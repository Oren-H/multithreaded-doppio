import ConLecheX86.Prove.F11.G2.SumCtorCuts
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section R3

variable [XHost] (T : TierI)

omit [XHost] in
/-- The sixteenth factor of a right-nested chain replaced (the chunks `ROCells` of a loop head's memory). -/
theorem r_doms_at16 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 X Y Z : SepProp} (h : X ⊢ Y) :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ X ∗ Z ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ Y ∗ Z := by
  iterate 15 apply sepConj_mono_right
  exact sepConj_mono_left h

omit [XHost] in
/-- A give-up's memory: the 25 parts of a loop head's memory (after the call) dropped into `anyHeap`. -/
theorem r_doms_drop {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25
    R : SepProp} {m : DataMem}
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16 ∗ A17 ∗ A18 ∗
      A19 ∗ A20 ∗ A21 ∗ A22 ∗ A23 ∗ A24 ∗ A25 ∗ R) : m ⊨ anyHeap ∗ R := by
  iterate 24 apply any_absorb
  exact any_frame hm

end R3

end ConLecheX86.Prove.F11.G2.SumCtor
