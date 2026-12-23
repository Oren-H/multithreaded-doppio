import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.Pins.Fresh
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins.Ref

/-- M6's reference lookup at a slot of sort `srt`. -/
def getRef (anonH lzH : Handle) (tab : Array HVal) (srt : Nat) (r : PRef) : Option Handle :=
  if srt = 1 then getNH anonH tab r else if srt = 2 then getLH lzH tab r else if srt = 3 then getEH tab r
  else none

variable [XHost]

end ConLecheX86.Prove.Pins.Ref
