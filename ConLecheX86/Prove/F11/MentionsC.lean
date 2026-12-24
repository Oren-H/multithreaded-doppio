import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import X86WP.Core
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.M4b.Shim

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.MentionsGo

open ConLecheX86.Prove.F11

abbrev mentKind : Nat := 1

/-- The name handles of the u32 list. -/
def names (as : List (BitVec 32)) : List Handle := as.map BitVec.toNat

/-- A Boolean as the walk's answer word. -/
def bw (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- **What a live slot of kind 1 holds**: the answer for the key's node, as a u32. -/
def MentSlot (st : Store) (nm : List Handle) (key : BitVec 64) (res : BitVec 32) : Prop :=
  res.setWidth 64 = bw (mentP st nm key.toNat)

variable [XHost]

end ConLecheX86.Prove.F11.MentionsGo

namespace ConLecheX86.Prove.F11.MentionsGo
open ConLecheX86.Model.Ind

end ConLecheX86.Prove.F11.MentionsGo
