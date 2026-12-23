import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA

namespace ConLecheX86.F2.Prove.F11.Drv.DeclKeepCBFree

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem dk_checkBlockPositivityAt (hT : KeepsFlagsF2 T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (holes : List Handle) (p : BlockShape) :
    DK (@checkBlockPositivityAtF2 RState T.I mode fe ctx holes p) := by
  have hu := ConLecheX86.Prove.F11.Drv.DeclKeepPos.dk_nestUniformF2 T
    (ConLecheX86.Prove.F11.Drv.NestWalkDK.dk_nestCanonCrestF2 T)
  have hr := ConLecheX86.Prove.F11.Drv.DeclKeepPos.dk_nestRootF2 T
    (fun mode fe ctx root fuel prog hi us ds names holes cs ns outs =>
      ConLecheX86.Prove.F11.Drv.NestWalkDK.dk_nestCtorsF2 T hT mode fe ctx root fuel cs prog hi us ds names holes
        ns outs) mode fe
  have hz := ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_zeroLevelF2 T
  have hl := ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_lvlEqQF2 T
  have ha := ConLecheX86.Prove.F11.Drv.DeclKeepPos.dk_checkAbsCtorSortsAllF2 T hT mode fe
  unfold checkBlockPositivityAtF2
  dkA

theorem dk_checkBlockPass_closed (hT : KeepsFlagsF2 T) (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape)
    (isRec : Bool) :
    DK (@checkBlockPassOnceF2 RState T.I mode fe p₀ isRec) := by
  have h1 := ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockIndsF2 T hT mode
  have h2 := ConLecheX86.Prove.F11.DgenDeclKeepC.dk_flushCaches
  have h3 := ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_checkBlockCtorsF2 T hT mode
  have h4 := ConLecheX86.Prove.F11.Drv.DeclKeepNCMk.dk_blockNestCtxMkF2 T
  have h5 := ConLecheX86.Prove.F11.Drv.TargetMajorDeclKeep.dk_checkBlockClasses_closedF2 T hT mode
  have h6 := dk_checkBlockPositivityAt T hT mode
  have h7 := ConLecheX86.Prove.F11.Drv.DeclKeepRepl.dk_classSeedsF2 T
  have h8 := ConLecheX86.Prove.F11.Drv.NestWalkDK.dk_nestSeedsF2 T hT mode
  unfold checkBlockPassOnceF2
  dkA

theorem dk_checkBlockQ_closed (hT : KeepsFlagsF2 T) (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH)
    (p₀ : BlockShape) :
    DK (@ConLecheX86.F2.Prove.F11.Drv.checkBlockQ RState T.I mode fe block p₀) := by
  have h1 := ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2 T
  have h2 := ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2 T
  have h3 := ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T hT mode fe
  have h4 := ConLecheX86.Prove.F11.DgenDeclKeepC.dk_flushCaches
  have h5 := ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T
  have h6 := dk_checkBlockPass_closed T hT mode fe
  have h7 := ConLecheX86.Prove.F11.Drv.BlockTablesKeep.dk_blockTablesF2 T
  have h8 := @ConLecheX86.Prove.F11.Drv.DeclKeep.dk_unwrapOr
  have h9 := ConLecheX86.Prove.F11.Drv.DeclKeepTail.dk_checkBlockTailF2 T hT mode block
  have h10 := ConLecheX86.Prove.F11.DgenDeclKeepC.dk_bumpLGenNF2 T
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ
  dkA

end ConLecheX86.F2.Prove.F11.Drv.DeclKeepCBFree
