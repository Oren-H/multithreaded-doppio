import ConLecheX86.F2.Flush.Below.ArmsBelow2
import ConLecheX86.F2.Flush.Below.Levels2

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- **A theorem's type is a proposition: the check extends the store**. -/
theorem propM_extTop {L2 : Lim2} {mkB : EnvV → Bodies}
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L2 fe (mkB fe) knotFuel false))
    {cv : CValH} {σ σ' : DS (CWB L2 mkB)} (h : propMF2 (CWB L2 mkB) cv σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold propMF2 at h
  dsimp only at h
  repeat' split at h
  all_goals try cases h
  all_goals
    have e1 := (hk (EnvV.ofT σ.env σ.wk)).infer _ _ _ _ _
      ‹(CWB L2 mkB).infer _ _ _ _ = .ok _›
    have e2 := TierLaw.kExtKeep_ensureSortK (hk (EnvV.ofT σ.env σ.wk)) _ _ _ _ _
      ‹(CWB L2 mkB).ensureSort _ _ _ _ = .ok _›
    have e3 := ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop (v := .l .zero) ‹Store.mkLZero2 _ = some _›
    have e4 := ConLecheX86.F2.Prove.F11.BelowKeep.Levels.isEquivLH_dkX _ _ _ _ _
      ‹(CWB L2 mkB).isEquivL _ _ _ = .ok _›
    exact e1.trans (e2.trans (e3.trans e4))

end ConLecheX86.F2.Compose.BelowTop.DeclStep
