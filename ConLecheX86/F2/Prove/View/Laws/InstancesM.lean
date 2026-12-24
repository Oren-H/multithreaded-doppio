import ConLecheX86.F2.Prove.View.Laws.FreshEnvCells
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Compose.Bridge.Kept
open_if_ns ConLecheX86.F2.Compose.Bridge.Kept

namespace ConLecheX86.F2.Prove.View.InstancesM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

def krestWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    SepProp :=
  DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗
    ConLecheX86.F2.Prove.Kept.MemoTable.tblNoHome S k.mem

/-- **What `kr_fresh` reads besides the store**, at the whole view over the map. No hypothesis. -/
noncomputable def wholeFreshEnvM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.Kept.FreshEnv L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L) where
  ovl := ConLecheX86.F2.Prove.View.ovlW
  rest := ConLecheX86.F2.Prove.View.restW
  cells := ConLecheX86.F2.Prove.View.whole_fresh_cells
  lit := fun k => k.lr
  krest := fun S _ k => krestWM M S k
  litCells := fun _ _ _ => rfl
  ok := ConLecheX86.F2.Prove.View.whole_fresh_ok
  len := ConLecheX86.F2.Prove.View.whole_fresh_len
  litOK := fun _ hk => (ConLecheX86.F2.Prove.View.litResOK_iff _ _).mp hk.2.lit.2

end ConLecheX86.F2.Prove.View.InstancesM
