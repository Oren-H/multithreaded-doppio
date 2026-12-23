import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11

/-- **The working model's context, marking**: at the knot and the plain tower, `indCtxK` at the marking constant
check is the context `Arms.indCtxR` the marking inductive arm runs M4b in. -/
theorem indCtxK_modelR (L : Lim2) (mkB : EnvV → Bodies) (Kc : ColdI (knotCoreF2 L mkB)) :
    indCtxK (theKnot L mkB) (Arms.checkConstantValAtR (knotCoreF2 L mkB) Kc) false =
      Arms.indCtxR (knotCoreF2 L mkB) Kc :=
  rfl

end ConLecheX86.F2.Prove.F11
