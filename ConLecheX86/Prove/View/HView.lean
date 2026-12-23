import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.Prove.View.HSlotFacts

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.View

variable {fe : EnvV} {st : Store} {img : StoreImg} {hs : List (BitVec 32)}

theorem hsLen_of_hOKW (h : HOKW fe st hs) : 83 ≤ hs.length := hsLen_of_pins h.bi

end ConLecheX86.Prove.View
