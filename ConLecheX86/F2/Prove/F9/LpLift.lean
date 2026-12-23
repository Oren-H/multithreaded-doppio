import ConLecheX86.F2.Prove.F9.LpTopC
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F9.LpLift
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

section Lift

open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (limbW)

/-- The store's cells other than the arena units. -/
def storeRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

end Lift

end ConLecheX86.F2.Prove.F9.Lp
