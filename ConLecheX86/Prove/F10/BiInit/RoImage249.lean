import ConLecheX86.Isa.RoImage
import ConLecheX86.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage

namespace ConLecheX86.Prove.F10.BiInit.PartRo

/-- **The four groups are `RoCells`**: the `.rodata` names them nsteps, strlen, steps, strs, `RoCells` names
them steps, nsteps, strlen, strs, and this is the one place that says the two orders are the same assertion. -/
theorem roCells_of_groups [XHost] {P F : SepProp} {ws : List (BitVec 64)} {bs : List UInt8}
    (h : P ⊢ (stepsA ↦₆₄ᵣ* ws) ∗ ((nstepsA ↦₆₄ᵣ BitVec.ofNat 64 ws.length) ∗
      ((strlenA ↦₆₄ᵣ BitVec.ofNat 64 bs.length) ∗ ((strsA ↦ᵣ bs.map UInt8.toBitVec) ∗ F)))) :
    P ⊢ RoCells ws bs ∗ F := by
  refine entails_trans h ?_
  unfold RoCells
  xent

end ConLecheX86.Prove.F10.BiInit.PartRo
