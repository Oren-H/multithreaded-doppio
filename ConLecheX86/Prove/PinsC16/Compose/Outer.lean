import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Compose.Outer
import ConLecheX86Text.Checker3C16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.IfaceWhole (St Outer)

namespace ConLecheX86.Compose.OuterAll.C16

variable [XHost]

/-- **The laws of an outer part**: what an install keeps is reflexive and transitive. -/
structure Laws (O : Outer) : Prop where
  refl : ∀ (σ : St) (o : O.O), O.grows σ o σ o
  trans : ∀ {a b c : St} {oa ob oc : O.O}, O.grows a oa b ob → O.grows b ob c oc → O.grows a oa c oc

/-- **The part with no area.** -/
def unit : Outer where
  O := PUnit
  cells _ _ _ _ := SepProp.emp
  grows _ _ _ _ := True
  grows_refl _ _ := trivial
  grows_trans _ _ := trivial

/-- **The product of two parts**: the pair of ghosts, the cells side by side, both parts kept. -/
def prod (A B : Outer) : Outer where
  O := A.O × B.O
  cells S B' σ o := A.cells S B' σ o.1 ∗ B.cells S B' σ o.2
  grows σ o σ' o' := A.grows σ o.1 σ' o'.1 ∧ B.grows σ o.2 σ' o'.2
  grows_refl σ o := ⟨A.grows_refl σ o.1, B.grows_refl σ o.2⟩
  grows_trans h1 h2 := ⟨A.grows_trans h1.1 h2.1, B.grows_trans h1.2 h2.2⟩

theorem unit_laws : Laws unit :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem prod_laws {A B : Outer} (hA : Laws A) (hB : Laws B) : Laws (prod A B) :=
  ⟨fun σ o => ⟨hA.refl σ o.1, hB.refl σ o.2⟩,
   fun h1 h2 => ⟨hA.trans h1.1 h2.1, hB.trans h1.2 h2.2⟩⟩

/-- The pins' part satisfies the laws. -/
theorem pins_laws : Laws ConLecheX86.Compose.OuterPins.C16.outer :=
  ⟨ConLecheX86.Compose.OuterPins.C16.grows_refl, ConLecheX86.Compose.OuterPins.C16.grows_trans⟩

/-- **A step that keeps each part's cells keeps the product's.** -/
theorem prod_cells_mono {A B : Outer} {S B' : BitVec 64} {σ σ' : St} {o o' : (prod A B).O}
    (hA : A.cells S B' σ o.1 ⊢ A.cells S B' σ' o'.1) (hB : B.cells S B' σ o.2 ⊢ B.cells S B' σ' o'.2) :
    (prod A B).cells S B' σ o ⊢ (prod A B).cells S B' σ' o' :=
  sepConj_mono hA hB

/-- **The outer areas of the checker**: the pins' part, F11's part, the front's / parser's part. -/
def theOuter (F11 Front : Outer) : Outer :=
  prod ConLecheX86.Compose.OuterPins.C16.outer (prod F11 Front)

theorem theOuter_laws {F11 Front : Outer} (hF : Laws F11) (hP : Laws Front) : Laws (theOuter F11 Front) :=
  prod_laws pins_laws (prod_laws hF hP)

/-- The pins' part of `theOuter`'s cells, unfolded. -/
theorem theOuter_cells (F11 Front : Outer) (S B' : BitVec 64) (σ : St) (o : (theOuter F11 Front).O) :
    (theOuter F11 Front).cells S B' σ o =
      (ConLecheX86.Compose.OuterPins.C16.cells S B' σ o.1 ∗ (F11.cells S B' σ o.2.1 ∗ Front.cells S B' σ o.2.2)) :=
  rfl

end ConLecheX86.Compose.OuterAll.C16
