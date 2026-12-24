import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.Prove.F11

/-- The T14 kind of the depth walk (R0 `WM_OFF_DEPTH` = 9 * C_WALK_BYTES). -/
abbrev depthKind : Nat := 9

/-- **What a live slot of kind 9 holds**: the memo-free depth of the key's node. -/
def DepthSlot (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop := res.toNat = depthP st key.toNat

variable [XHost]

end ConLecheX86.Prove.F11.DepthGo
