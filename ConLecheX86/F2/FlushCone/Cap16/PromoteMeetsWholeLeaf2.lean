import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeTwo
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoLeaf2Two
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

/-- **go-leaf2 in the form `Leaf2 V Ls`.** -/
theorem leaf2_built (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) : Leaf2 V Ls :=
  fun n hkid x R ra t =>
    ⟨GoLeaf2.r_fvar hk V n _ _ hmk hkid x R ra t, GoLeaf2.r_const hk V n _ _ hmk hkid x R ra t,
     GoLeaf2.r_nstr hk V n _ _ hmk hkid x R ra t⟩

theorem goKid_leaf2 (W : Tables2) (Ls : Nat → LoopCuts W) {kg kk : Nat}
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk) (hmk : Makers W) (hrows : Rows W Ls) :
    GoM W ∧ KidM W :=
  goKid_two W Ls hkg hkk hmk (leaf2_built W Ls hkg hmk) hrows

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
