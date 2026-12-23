import ConLecheX86.Prove.F11.Drv.CheckBlockPassDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockNestCtxDeclKeep
import ConLecheX86.Prove.F11.Drv.DkInds
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep
import ConLecheX86.Prove.F11.Drv.NestWalkDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep
import ConLecheX86.Prove.F11.Drv.PositivityDeclKeep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA (DK)
open scoped ConLecheX86.Prove.F11.DeclKeepA

namespace ConLecheX86.Prove.F11.Drv.DeclKeepPassClose

open ConLecheX86.Prove.F11.Drv.DeclKeep (dk_checkBlockPass)

variable (T : TierI)

/-- **`checkBlockPass` keeps the declaration words**: all seven callee hypotheses discharged, the tier law the
only premise left. -/
theorem dk_checkBlockPass_closed (hT : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    DK (@checkBlockPass RState T.I mode fe p₀ isRec) :=
  dk_checkBlockPass T mode fe p₀ isRec
    (ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockInds T hT mode)
    (fun fe₀ fe' p' ms =>
      ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkBlockCtors T hT mode fe₀ fe' p' ms)
    (ConLecheX86.Prove.F11.Drv.DeclKeepNC.dk_blockNestCtx T)
    (ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep.dk_checkBlockClasses_closed T hT mode)
    (fun fe' p' =>
      ConLecheX86.Prove.F11.Drv.DeclKeepPos.dk_checkBlockPositivity_closed T hT mode fe' p')
    (ConLecheX86.Prove.F11.Drv.DeclKeepRepl.dk_classSeeds T)
    (fun fe' ctx seeds pos =>
      ConLecheX86.Prove.F11.Drv.NestWalkDK.dk_nestSeeds T hT mode fe' ctx seeds pos)

end ConLecheX86.Prove.F11.Drv.DeclKeepPassClose
