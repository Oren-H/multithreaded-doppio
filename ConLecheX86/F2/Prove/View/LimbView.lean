import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Nat.NatNode

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

/-! ## At the whole view -/

/-- The kept cells of the whole view other than the limb space and the bool words (T15's `LGCells` third and LBV's
cells last, as in `keptCellsW`). -/
def keptNoLimbW (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

omit [XHost] in
/-- An interned node is found by `intern2` (find first: H2's image of `intern`), the store unchanged. -/
theorem intern_of_node {st : Store} {r : Handle} {v : Node} (hwf : st.WF) (hn : st.node? r = some v) :
    st.intern2 v = some (r, st) := by
  have hidx : st.index[v]? = some r := (hwf.index v r).mpr hn
  unfold Store.intern2
  rw [hidx]

omit [XHost] in
/-- **The natives' `BoolsOK` from the whole view's `KeptMore.bools`** at a well-formed store. -/
theorem boolsOK_of_keptMore {fe : EnvV} {k : KeptW} {σ : RState} (h : KeptMore fe k σ) (hwf : σ.store.WF) :
    ConLecheX86.F2.Prove.Nat.Node.BoolsOK σ.store (fe.wk.get .boolTrueName) (fe.wk.get .boolFalseName) k.bt k.bf := by
  obtain ⟨nil, h0, h1, h2⟩ := h.bools
  exact ⟨nil, intern_of_node hwf h0, intern_of_node hwf h1, intern_of_node hwf h2⟩

end ConLecheX86.F2.Prove.View
