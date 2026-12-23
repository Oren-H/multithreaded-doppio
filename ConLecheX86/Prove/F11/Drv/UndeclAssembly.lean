import ConLecheX86.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeepPremFree
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockConstNames
import ConLecheX86.Prove.F11.Drv.FreshCtors33
import ConLecheX86.Prove.F11.Drv.MissRecs

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.Undecl

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.Env

/-- A `findV` miss is a miss of the table: the overlay is scanned first, and on its miss `findV` is
`findH`, whose `isSome` is `declared`. -/
theorem declared_false_of_findV {st : Store} {V : EnvV} {n : Handle}
    (h : (V.findV st n).isSome = false) : V.base.declared st n = false := by
  unfold EnvV.findV at h
  unfold EnvT.declared
  split at h
  · simp at h
  · exact h

variable [X86WP.XHost]

end ConLecheX86.Prove.F11.Drv.Undecl

namespace ConLecheX86.Prove.F11.Drv.Undecl

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.Env

variable [X86WP.XHost]

end ConLecheX86.Prove.F11.Drv.Undecl
