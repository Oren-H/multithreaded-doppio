import ConLecheX86.FlushCone.Prove.Cap16.RehashWord
import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar

namespace ConLecheX86.Prove.Cap16

/-- The start of the hash is below the arm that reaches it, in the shape the two measures have
(`hash_lt_arm` of the cuts file, with the chunk's end only `≤ 2 ^ 32`). -/
theorem hash_start_room {P h e j : Nat} (he : e ≤ 2 ^ 32) :
    (P - h - 1) * MW + MH + (e - j) < (P - h - 1) * MW + MF := by
  have h2 : MH + (e - j) < MF := by unfold MF MH; omega
  omega

variable [XHost]

end ConLecheX86.Prove.Cap16
