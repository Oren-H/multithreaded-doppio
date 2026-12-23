import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M4b.Positivity
import ConLecheX86.M3a.RedBase

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.InstPis

open ConLecheX86.Prove.F11

/-! ## The model at the tier's context, one argument at a time -/

variable (T : TierI)

/-- The kind of an expression node, as M4b's `tagOf` answers it. -/
def tagE : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const
  | .app _ _ => .app | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit | .proj _ _ _ => .proj

end ConLecheX86.Prove.F11.InstPis
