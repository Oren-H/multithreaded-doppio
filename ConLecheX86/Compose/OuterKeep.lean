import ConLecheX86.Compose.Outer
import ConLecheX86.M4a.Arms
import ConLecheX86.M4a.QuotGrows
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole (St Outer CW)

namespace ConLecheX86.Compose.OuterAll

/-- **A step that only grows the store and keeps the pins.** -/
def PinsSame (σ σ' : St) : Prop :=
  Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl

variable [XHost]

/-- **A part is kept across every step related by `R`.** -/
def KeepAcross (O : Outer) (R : St → St → Prop) : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St) (o : O.O), R σ σ' →
    ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

end ConLecheX86.Compose.OuterAll
