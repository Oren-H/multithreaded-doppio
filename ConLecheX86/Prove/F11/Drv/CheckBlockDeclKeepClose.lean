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

theorem dk_checkBlockQ' (hT : KeepsFlags T)
    (h_pass : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) p isRec,
      DK (@checkBlockPass RState T.I mode fe p isRec))
    (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    DK (@checkBlockQ RState T.I mode fe block p₀) :=
  DeclKeep.dk_checkBlockQ T mode fe block p₀
    (DeclKeepRM.dk_reduceMembers T hT mode fe p₀.nP)
    (h_pass mode fe)
    (BlockTablesKeep.dk_blockTables T)
    (DeclKeepTail.dk_checkBlockTail T hT mode block)

end ConLecheX86.Prove.F11.Drv.DeclKeepCBClose
