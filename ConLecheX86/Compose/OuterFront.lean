import ConLecheX86.Compose.Outer

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.Compose.OuterAll (theOuter)

namespace ConLecheX86.Compose.OuterFront

/-- **What a step keeps of the part**: the slot itself. -/
def grows (_σ : St) (P : SepProp) (_σ' : St) (P' : SepProp) : Prop := P' = P

theorem grows_refl (σ : St) (P : SepProp) : grows σ P σ P := rfl

theorem grows_trans {a b c : St} {pa pb pc : SepProp} (h1 : grows a pa b pb) (h2 : grows b pb c pc) :
    grows a pa c pc :=
  h2.trans h1

variable [XHost]

end ConLecheX86.Compose.OuterFront
