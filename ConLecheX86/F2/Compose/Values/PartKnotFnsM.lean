import ConLecheX86.F2.Compose.Supply.HeadSupply

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Values.PartKnotFnsM

/-- **`infer`'s kept-table bundle at the laws**: `HeadSupply.InferOutH`. -/
abbrev InferOutLM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : Prop :=
  ConLecheX86.F2.Compose.Supply.HeadSupply.InferOutH M L

end ConLecheX86.F2.Compose.Values.PartKnotFnsM
