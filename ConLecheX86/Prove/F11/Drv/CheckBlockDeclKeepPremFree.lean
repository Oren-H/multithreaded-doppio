import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeepFinal
import ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCBFree

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

/-- **`checkBlockPass`'s model declares nothing**, given the tier's law and nothing else. -/
theorem dk_checkBlockPass_closed (hT : KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    DK (@checkBlockPass RState T.I mode fe p₀ isRec) :=
  DeclKeepCBFinal.dk_checkBlockPass' T hT
    (TargetMajorDeclKeep.dk_checkBlockClasses_closed T hT) mode fe p₀ isRec

/-- **`ib_check_block`'s model declares nothing**, given the tier's law and nothing else: an accepting run of
the block check leaves the store's three declaration words as it found them, for every mode, every view of the
environment, every block and every shape. -/
theorem dk_checkBlockQ_closed (hT : KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    DK (@checkBlockQ RState T.I mode fe block p₀) :=
  DeclKeepCBFinal.dk_checkBlockQ'' T hT
    (TargetMajorDeclKeep.dk_checkBlockClasses_closed T hT) mode fe block p₀

end ConLecheX86.Prove.F11.Drv.DeclKeepCBFree
