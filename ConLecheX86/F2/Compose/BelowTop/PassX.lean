import ConLecheX86.F2.Compose.BelowTop.Leaves
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.PassX

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem dkx_checkBlockPositivityAt (C : Leaves T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
    (p : BlockShape) : DKX (@checkBlockPositivityAtF2 RState T.I mode fe ctx holes p) := by
  have hu := C.nestUniformF2
  have hr := C.nestRootF2
  have hz := C.zeroLevelF2
  have hl := C.lvlEq
  have ha := C.checkAbsCtorSortsAllF2
  letI : IndCtx RState := T.I
  unfold checkBlockPositivityAtF2
  dkY

theorem dkx_checkBlockPass (C : Leaves T) (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    DKX (@checkBlockPassOnceF2 RState T.I mode fe p₀ isRec) := by
  have h1 := C.checkBlockIndsF2
  have h2 : DKX (@flushCaches RState) := IndRoute.dkx_flushCaches
  have h3 := C.checkBlockCtorsF2
  have h4 := C.blockNestCtxMkF2
  have h5 := C.checkBlockClassesF2
  have h6 := dkx_checkBlockPositivityAt T C
  have h7 := C.classSeedsF2
  have h8 := C.nestSeedsF2
  letI : IndCtx RState := T.I
  unfold checkBlockPassOnceF2
  dkY

end ConLecheX86.F2.Compose.BelowTop.PassX
