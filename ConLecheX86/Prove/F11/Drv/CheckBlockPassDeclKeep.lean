import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.DeclKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA (DK)
open scoped ConLecheX86.Prove.F11.DeclKeepA

end ConLecheX86.Prove.F11.Drv.DeclKeep
