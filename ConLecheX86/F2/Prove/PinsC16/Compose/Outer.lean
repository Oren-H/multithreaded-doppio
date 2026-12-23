import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.F2.Compose.Outer
import ConLecheX86Text.F2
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

/-- **The laws of an outer part**: what an install keeps is reflexive and transitive. -/
structure Laws (O : Outer L2) : Prop where
  refl : ∀ (σ : St L2) (o : O.O), O.grows σ o σ o
  trans : ∀ {a b c : St L2} {oa ob oc : O.O}, O.grows a oa b ob → O.grows b ob c oc → O.grows a oa c oc

/-- **The part with no area.** -/
def unit : Outer L2 where
  O := PUnit
  cells _ _ _ _ := SepProp.emp
  grows _ _ _ _ := True
  grows_refl _ _ := trivial
  grows_trans _ _ := trivial

/-- **The product of two parts**: the pair of ghosts, the cells side by side, both parts kept. -/
def prod (A B : Outer L2) : Outer L2 where
  O := A.O × B.O
  cells S B' σ o := A.cells S B' σ o.1 ∗ B.cells S B' σ o.2
  grows σ o σ' o' := A.grows σ o.1 σ' o'.1 ∧ B.grows σ o.2 σ' o'.2
  grows_refl σ o := ⟨A.grows_refl σ o.1, B.grows_refl σ o.2⟩
  grows_trans h1 h2 := ⟨A.grows_trans h1.1 h2.1, B.grows_trans h1.2 h2.2⟩

theorem unit_laws : Laws (unit (L2 := L2)) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem prod_laws {A B : Outer L2} (hA : Laws A) (hB : Laws B) : Laws (prod A B) :=
  ⟨fun σ o => ⟨hA.refl σ o.1, hB.refl σ o.2⟩,
   fun h1 h2 => ⟨hA.trans h1.1 h2.1, hB.trans h1.2 h2.2⟩⟩

/-- The pins' part satisfies the laws. -/
theorem pins_laws : Laws (ConLecheX86.F2.Compose.OuterPins.C16.outer (L2 := L2)) :=
  ⟨ConLecheX86.F2.Compose.OuterPins.C16.grows_refl, ConLecheX86.F2.Compose.OuterPins.C16.grows_trans⟩

/-- **A step that keeps each part's cells keeps the product's.** -/
theorem prod_cells_mono {A B : Outer L2} {S B' : BitVec 64} {σ σ' : St L2} {o o' : (prod A B).O}
    (hA : A.cells S B' σ o.1 ⊢ A.cells S B' σ' o'.1) (hB : B.cells S B' σ o.2 ⊢ B.cells S B' σ' o'.2) :
    (prod A B).cells S B' σ o ⊢ (prod A B).cells S B' σ' o' :=
  sepConj_mono hA hB

/-- **The outer areas of the checker**: the pins' part, F11's part, the front's / parser's part. -/
def theOuter (F11 Front : Outer L2) : Outer L2 :=
  prod ConLecheX86.F2.Compose.OuterPins.C16.outer (prod F11 Front)

theorem theOuter_laws {F11 Front : Outer L2} (hF : Laws F11) (hP : Laws Front) : Laws (theOuter F11 Front) :=
  prod_laws pins_laws (prod_laws hF hP)

/-- The pins' part of `theOuter`'s cells, unfolded. -/
theorem theOuter_cells (F11 Front : Outer L2) (S B' : BitVec 64) (σ : St L2) (o : (theOuter F11 Front).O) :
    (theOuter F11 Front).cells S B' σ o =
      (ConLecheX86.F2.Compose.OuterPins.C16.cells S B' σ o.1 ∗ (F11.cells S B' σ o.2.1 ∗ Front.cells S B' σ o.2.2)) :=
  rfl

end ConLecheX86.F2.Compose.OuterAll.C16
