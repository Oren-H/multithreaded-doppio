import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.Compose.OuterPins
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)

namespace ConLecheX86.F2.Compose.OuterAll
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.OuterAll

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- **The product of two parts**: the pair of ghosts, the cells side by side, both parts kept. -/
def prod (A B : Outer L2) : Outer L2 where
  O := A.O × B.O
  cells S B' σ o := A.cells S B' σ o.1 ∗ B.cells S B' σ o.2
  grows σ o σ' o' := A.grows σ o.1 σ' o'.1 ∧ B.grows σ o.2 σ' o'.2
  grows_refl σ o := ⟨A.grows_refl σ o.1, B.grows_refl σ o.2⟩
  grows_trans h1 h2 := ⟨A.grows_trans h1.1 h2.1, B.grows_trans h1.2 h2.2⟩

end ConLecheX86.F2.Compose.OuterAll
