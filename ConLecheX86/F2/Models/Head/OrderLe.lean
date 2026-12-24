module

public import ConLecheX86.F2.Models.Head.Order
import all Init.Internal.Order.Basic

@[expose] public section

namespace ConLecheX86.Model

theorem Stop.of_ok_le {α : Type} {a : α} {y : Except Stop α} (h : Lean.Order.PartialOrder.rel (Except.ok a : Except Stop α) y) : y = .ok a := by
  cases h
  rfl

end ConLecheX86.Model
