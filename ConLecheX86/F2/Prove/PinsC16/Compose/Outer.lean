import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.F2.Compose.Outer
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

namespace ConLecheX86.F2.Compose.OuterAll.C16
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.OuterAll ConLecheX86.Compose.OuterAll.C16

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- **The product of two parts**: the pair of ghosts, the cells side by side, both parts kept. -/
def prod (A B : Outer L2) : Outer L2 where
  O := A.O × B.O
  cells S B' σ o := A.cells S B' σ o.1 ∗ B.cells S B' σ o.2
  grows σ o σ' o' := A.grows σ o.1 σ' o'.1 ∧ B.grows σ o.2 σ' o'.2
  grows_refl σ o := ⟨A.grows_refl σ o.1, B.grows_refl σ o.2⟩
  grows_trans h1 h2 := ⟨A.grows_trans h1.1 h2.1, B.grows_trans h1.2 h2.2⟩

/-- **The outer areas of the checker**: the pins' part, F11's part, the front's / parser's part. -/
def theOuter (F11 Front : Outer L2) : Outer L2 :=
  prod ConLecheX86.F2.Compose.OuterPins.C16.outer (prod F11 Front)

/-- The pins' part of `theOuter`'s cells, unfolded. -/
theorem theOuter_cells (F11 Front : Outer L2) (S B' : BitVec 64) (σ : St L2) (o : (theOuter F11 Front).O) :
    (theOuter F11 Front).cells S B' σ o =
      (ConLecheX86.F2.Compose.OuterPins.C16.cells S B' σ o.1 ∗ (F11.cells S B' σ o.2.1 ∗ Front.cells S B' σ o.2.2)) :=
  rfl

end ConLecheX86.F2.Compose.OuterAll.C16
