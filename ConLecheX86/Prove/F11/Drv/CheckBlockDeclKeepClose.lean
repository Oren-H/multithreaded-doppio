import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockTablesDeclKeep
import ConLecheX86.Prove.F11.Drv.CheckBlockTailDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCBClose

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

end ConLecheX86.Prove.F11.Drv.DeclKeepCBClose
