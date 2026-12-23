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

theorem dk_checkBlockPass (T : TierI)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool)
    (h_inds : ∀ fe' p' r, DK (@checkBlockInds RState T.I mode fe' p' r))
    (h_ctors : ∀ fe' fe'' p' ms, DK (@checkBlockCtors RState T.I mode fe' fe'' p' ms))
    (h_nctx : ∀ p', DK (@blockNestCtx RState T.I p'))
    (h_cls : ∀ fe' p' ps, DK (@checkBlockClasses RState T.I mode fe' p' ps))
    (h_pos : ∀ fe' p', DK (@checkBlockPositivity RState T.I mode fe' p'))
    (h_seeds : ∀ ctx holes ms, DK (@classSeeds RState T.I ctx holes ms))
    (h_nest : ∀ fe' ctx seeds pos, DK (@nestSeeds RState T.I mode fe' ctx seeds pos)) :
    DK (@checkBlockPass RState T.I mode fe p₀ isRec) := by
  unfold checkBlockPass flushCaches
  dkA

end ConLecheX86.Prove.F11.Drv.DeclKeep
