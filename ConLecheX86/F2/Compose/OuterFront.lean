import ConLecheX86.Compose.OuterKeep
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.F2.Compose.OuterAll (Laws)

namespace ConLecheX86.F2.Compose.OuterFront
open_if_ns ConLecheX86.Compose

variable {L2 : ConLecheX86.Model.Lim2}

/-- **What a step keeps of the part**: the slot itself. -/
def grows (_σ : St L2) (P : SepProp) (_σ' : St L2) (P' : SepProp) : Prop := P' = P

theorem grows_refl (σ : St L2) (P : SepProp) : grows σ P σ P := rfl

theorem grows_trans {a b c : St L2} {pa pb pc : SepProp} (h1 : grows a pa b pb) (h2 : grows b pb c pc) :
    grows a pa c pc :=
  h2.trans h1

variable [XHost]

/-- **The cells of the part** at `(S, B)` = (r14, r15): the slot's assertion. -/
def cells (_S _B : BitVec 64) (_σ : St L2) (P : SepProp) : SepProp := P

/-- **The front's part as an `Outer L2`.** -/
def outer : Outer L2 where
  O := SepProp
  cells := cells
  grows := grows
  grows_refl := grows_refl
  grows_trans h1 h2 := grows_trans h1 h2

/-- `grows` is reflexive and transitive. -/
theorem laws : Laws (outer (L2 := L2)) :=
  ⟨grows_refl, @fun a b c _ _ _ h1 h2 => grows_trans (a := a) (b := b) (c := c) h1 h2⟩

/-- The part's cells, unfolded: the slot's assertion. -/
theorem cells_eq (S B : BitVec 64) (σ : St L2) (P : outer.O) : outer.cells S B σ P = P :=
  rfl

end ConLecheX86.F2.Compose.OuterFront
