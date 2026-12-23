import ConLecheX86.F2.Compose.Bridge.NatK
import ConLecheX86.F2.Prove.View.LimbView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (limbW oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (LimbPart limbPartWhole keptNoLimbW KeptW WholeLaws wholeKView)

namespace ConLecheX86.F2.Compose.Bridge.NatK

variable [XHost]

/-- The kept cells of the whole view other than the limb space, the bool words and `S_LIT_RES`. -/
def keptNoLimbLitW (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗
    ConLecheX86.F2.Prove.View.irTailW S k

omit [XHost] in
theorem keptNoLimbW_lit (S B : BitVec 64) (k : KeptW) :
    keptNoLimbW S B k = (LitCell S k.lr ∗ keptNoLimbLitW S B k) := by
  unfold keptNoLimbW keptNoLimbLitW
  rw [sepConj_left_comm (LGCells S k.l), sepConj_left_comm (PairCells S k.p),
    sepConj_left_comm (XCells S k.x)]

end ConLecheX86.F2.Compose.Bridge.NatK
