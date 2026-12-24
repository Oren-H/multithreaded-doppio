import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWhole
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTwo
import ConLecheX86.FlushCone.Cap16.PromoteGoTwoModel
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top.Meets110
open_if_ns ConLecheX86.Prove.Cap16.Top.Meets110

open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Prove.Cap16.GoTable (LoopCuts)
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

variable [XHost]

/-- **go-two in the form `Two V Ls`.** -/
theorem two_built (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) : Two V Ls :=
  GoTwoArms.two_built V hk hmk Ls

theorem goKid_two (W : Tables2) (Ls : Nat → LoopCuts W) {kg kk : Nat}
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk) (hmk : Makers W) (hleaf2 : Leaf2 W Ls)
    (hrows : Rows W Ls) : GoM W ∧ KidM W :=
  goKid_built W Ls hkg hkk hmk hleaf2 (two_built W Ls hkg hmk) hrows

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
