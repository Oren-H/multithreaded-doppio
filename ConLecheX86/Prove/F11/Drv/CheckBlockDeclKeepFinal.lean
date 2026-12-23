import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeepClose
import ConLecheX86.Prove.F11.Drv.CheckBlockPassDeclKeep
import ConLecheX86.Prove.F11.Drv.DkInds
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.BlockNestCtxDeclKeep
import ConLecheX86.Prove.F11.Drv.PositivityDeclKeep
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep
import ConLecheX86.Prove.F11.Drv.NestWalkDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCBFinal

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

theorem dk_checkBlockPass' (hT : KeepsFlags T)
    (h_cls : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) ps,
      DK (@checkBlockClasses RState T.I mode fe p ps))
    (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    DK (@checkBlockPass RState T.I mode fe p₀ isRec) :=
  DeclKeep.dk_checkBlockPass T mode fe p₀ isRec
    (fun fe' p' r => DkInds.dk_checkBlockInds T hT mode fe' p' r)
    (fun fe' fe'' p' ms => DeclKeepShared.dk_checkBlockCtors T hT mode fe' fe'' p' ms)
    (fun p' => DeclKeepNC.dk_blockNestCtx T p')
    (h_cls mode)
    (fun fe' p' =>
      DeclKeepPos.dk_checkBlockPositivity T hT
        (fun names us n cty => NestWalkDK.dk_nestCanonCrest T names us n cty)
        (fun mode' fe'' ctx root fuel prog hi us ds names holes cs ns outs =>
          NestWalkDK.dk_nestCtors T hT mode' fe'' ctx root fuel cs prog hi us ds names holes ns outs)
        mode fe' p')
    (fun ctx holes ms => DeclKeepRepl.dk_classSeeds T ctx holes ms)
    (fun fe' ctx seeds pos => NestWalkDK.dk_nestSeeds T hT mode fe' ctx seeds pos)

/-- **`ib_check_block`'s model declares nothing**, given the tier's law and `checkBlockClasses`'s own clause:
the whole block check, with the pass's six callee clauses discharged as well. -/
theorem dk_checkBlockQ'' (hT : KeepsFlags T)
    (h_cls : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) ps,
      DK (@checkBlockClasses RState T.I mode fe p ps))
    (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    DK (@checkBlockQ RState T.I mode fe block p₀) :=
  DeclKeepCBClose.dk_checkBlockQ' T hT
    (fun mode' fe' p' isRec => dk_checkBlockPass' T hT h_cls mode' fe' p' isRec)
    mode fe block p₀

end ConLecheX86.Prove.F11.Drv.DeclKeepCBFinal
