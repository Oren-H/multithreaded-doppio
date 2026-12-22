module

@[expose] public section

namespace ConLecheX86.Model

/-- The model's exits. Every one
claims nothing in a link theorem. -/
inductive Stop where
  | reject
  | decline
  | exhausted
deriving Repr, DecidableEq, Inhabited

end ConLecheX86.Model
