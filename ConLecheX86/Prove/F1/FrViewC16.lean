import ConLecheX86.Prove.F1.PsView
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView

namespace ConLecheX86.Prove.F1.FrViewC16

/-- The ghost values of `fr_parse`'s call: the parse state and its image, the stream's address and bytes, TAIL's
base and TAIL's size `pb` (the word `S_PBUF_BYTES`), which is below `2 ^ 32`. -/
structure FrArgs (V : Tables) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  B : List (BitVec 8)
  tb : BitVec 64
  pb : Nat
  hpb : pb < 2 ^ 32

/-- TAIL's size fits a word. -/
theorem FrArgs.pb_lt {V : Tables} {W : RestView} (x : FrArgs V W) : x.pb < 2 ^ 64 := by
  have := x.hpb; omega

variable {V : Tables} {W : RestView} [XHost]

end ConLecheX86.Prove.F1.FrViewC16
