import ConLecheX86.FlushCone.Prove.Cap16.RehashProbe
import ConLecheX86.FlushCone.Prove.Cap16.PartRehash
import ConLecheX86.Prove.Store.GenFixProof

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

/-- A node of T_GEN is in none of the three hot tables. -/
theorem keys_of_inGen {v : Node} (hin : inGen v = true) :
    keyApp v = none ∧ keyLam v = none ∧ keyPi v = none := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|(_|_|_)|_) <;>
    simp_all [inGen, genFixed, genVar, keyApp, keyLam, keyPi]

variable [XHost]

end ConLecheX86.Prove.Cap16
