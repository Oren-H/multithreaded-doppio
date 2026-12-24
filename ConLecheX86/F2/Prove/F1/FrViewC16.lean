import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.Lines
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.FrViewC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.FrViewC16
open_if_ns ConLecheX86.Prove.F1.FrViewC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The ghost values of `fr_parse`'s call: the parse state and its image, the stream's address and bytes, TAIL's
base and TAIL's size `pb` (the word `S_PBUF_BYTES`), which is below `2 ^ 32`. -/
structure FrArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  B : List (BitVec 8)
  tb : BitVec 64
  pb : Nat
  hpb : pb < 2 ^ 32

/-- TAIL's size fits a word. -/
theorem FrArgs.pb_lt {V : Tables2} {W : RestView} (x : FrArgs V W) : x.pb < 2 ^ 64 := by
  have := x.hpb; omega

variable {V : Tables2} {W : RestView} [XHost]

end ConLecheX86.F2.Prove.F1.FrViewC16
