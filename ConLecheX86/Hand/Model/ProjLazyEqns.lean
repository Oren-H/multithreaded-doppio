module
public import ConLecheX86.Hand.Model.ProjLazy

@[expose] public section

namespace ConLecheX86.Hand.Model.ProjLazy

open ConLecheX86.Model

/-- `whnfCoreLoopP` with no budget left. -/
theorem whnfCoreLoopP_zero (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (cheap : Bool) (pend : List Handle)
    (e : Handle) : whnfCoreLoopP fe eager k d cheap 0 pend e = throw .exhausted := by
  have h := @whnfCoreLoopP.eq_def
  clear h
  rw [whnfCoreLoopP]

/-- `peelLamsH` with no lambda to peel. -/
theorem peelLamsH_zero (t : Handle) : peelLamsH 0 t = pure (some t) := by
  have h := @peelLamsH.eq_def
  clear h
  rw [peelLamsH]

end ConLecheX86.Hand.Model.ProjLazy
