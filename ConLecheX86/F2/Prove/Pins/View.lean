import ConLecheX86.Prove.Store.Whole
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Pins.Tabs
import ConLecheX86.M6.PinsFused
import ConLecheX86.M6.InlineMk
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Pins.View

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Pins
open_if_ns ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Pins

/-! ## The pin buffer, as the machine reads it -/

/-! ## The pin words of `S` -/

/-! ## A record of PNSET -/

/-! ## The scratch of the pin reader (R0 `PN_LL_OFF`, `PN_TMP_OFF`, `S_PN_SLOT`) -/

/-! ## The entry slots of a blob -/

/-! ## Lines -/

/-! ## One entry line, without its line end (the part `pn_entry` reads) -/

/-! ## The dump, on its bytes -/

/-! ## The op objects in the file's order -/

/-! ## The handles of a call (bi_init's) -/

/-- The four facts every reader of the pin data needs of the store: the image stands for it, and the two inline
handles decode to the anonymous name and the zero level. -/
def StoreOK (st : Store) (w : WholeImg2) (anonH lzH : Handle) : Prop :=
  WholeOK2 st w ∧ ConLecheX86.Link.InlineOK st anonH lzH

end ConLecheX86.F2.Prove.Pins
