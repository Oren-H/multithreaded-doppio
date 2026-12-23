import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.KeptLit

variable [X86WP.XHost]

/-- The kept tables' cells besides the walk's three and the literal word, over the map. -/
abbrev keptRestLM (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗
    ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ ConLecheX86.Prove.Store.T1MCells S k.t1m ∗ ConLecheX86.Prove.Store.T2MCells S k.t2m ∗
    ConLecheX86.F2.Prove.View.irTailW S k

/-- The literal word apart from the kept tables' other cells. -/
theorem keptRestW_lit (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptRestW M S k =
      (ConLecheX86.Prove.Store.LitCell S k.lr ∗ keptRestLM M S k) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptRestW keptRestLM
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.KeptLit
