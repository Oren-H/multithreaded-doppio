import ConLecheX86.F2.Flush.Below.DeclStepBelow2
import ConLecheX86.Prove.F11.BelowKeep.Arms

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep (liftC_extTop pinC_extTop)

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- **The install of one constant extends the store**. -/
theorem installH_extTop {L2 : Lim2} {mkB : EnvV → Bodies} {c : CInfoH} {σ σ' : DS (CWB L2 mkB)} (h : installH (CWB L2 mkB) c σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  show ExtTop σ.core.store (if _ then _ else _)
  split
  · exact ExtTop.of_same rfl rfl rfl rfl rfl
  · exact ExtTop.of_same rfl rfl rfl rfl rfl

/-- **`installBasisDecl` extends the store**. -/
theorem installBasisH_extTop {L2 : Lim2} {mkB : EnvV → Bodies} {c : CInfoH} {σ σ' : DS (CWB L2 mkB)}
    (h : installBasisH (CWB L2 mkB) c σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold installBasisH at h
  split at h
  · cases h
  · exact installH_extTop h

/-- **`checkQuotRecord` extends the store**. -/
theorem quotM_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hq : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
      (KWB L2 mkB).quotAtH st k cv = some (c, st') → ExtTop st st')
    {k : QuotKind} {cv : CValH} {σ σ' : DS (CWB L2 mkB)}
    (h : quotM (CWB L2 mkB) (KWB L2 mkB) k cv σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold quotM at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (hq _ _ _ _ _ ‹(KWB L2 mkB).quotAtH _ _ _ = some _›).trans
        (installBasisH_extTop h)

end ConLecheX86.F2.Compose.BelowTop.DeclStep
