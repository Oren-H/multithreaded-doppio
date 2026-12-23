import ConLecheX86.Compose.OuterKeep

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.Compose.OuterAll (KeepAcross PinsSame Laws theOuter)

namespace ConLecheX86.Compose.OuterFront

/-- **What a step keeps of the part**: the slot itself. -/
def grows (_σ : St) (P : SepProp) (_σ' : St) (P' : SepProp) : Prop := P' = P

theorem grows_refl (σ : St) (P : SepProp) : grows σ P σ P := rfl

theorem grows_trans {a b c : St} {pa pb pc : SepProp} (h1 : grows a pa b pb) (h2 : grows b pb c pc) :
    grows a pa c pc :=
  h2.trans h1

variable [XHost]

/-- **The cells of the part** at `(S, B)` = (r14, r15): the slot's assertion. -/
def cells (_S _B : BitVec 64) (_σ : St) (P : SepProp) : SepProp := P

/-- **The front's part as an `Outer`.** -/
def outer : Outer where
  O := SepProp
  cells := cells
  grows := grows
  grows_refl := grows_refl
  grows_trans h1 h2 := grows_trans h1 h2

/-- `grows` is reflexive and transitive. -/
theorem laws : Laws outer :=
  ⟨grows_refl, @fun a b c _ _ _ h1 h2 => grows_trans (a := a) (b := b) (c := c) h1 h2⟩

/-- The part's cells, unfolded: the slot's assertion. -/
theorem cells_eq (S B : BitVec 64) (σ : St) (P : outer.O) : outer.cells S B σ P = P :=
  rfl

end ConLecheX86.Compose.OuterFront
