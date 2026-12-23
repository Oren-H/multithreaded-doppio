import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.PartCcvMisses

theorem ccvAt_missesR {L2 : Lim2} {mkB : EnvV → Bodies} (Kc : ColdI (knotCoreF2 L2 mkB)) (V : EnvV) (cv : CValH)
    (aO aR aS : Bool) (s s' : RState) (u : Unit)
    (h : Arms.checkConstantValAtR (knotCoreF2 L2 mkB) Kc V cv aO aR aS s = .ok (u, s')) :
    (V.findV s.store cv.name).isSome = false := by
  cases hf : (V.findV s.store cv.name).isSome with
  | false => rfl
  | true =>
    exfalso
    simp only [Arms.checkConstantValAtR] at h
    have hf' : (V.findV ((knotCoreF2 L2 mkB).store s) cv.name).isSome = true := hf
    rw [if_pos hf'] at h
    exact nomatch h

variable [X86WP.XHost]

theorem ccvMisses_theTierR {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      (ConLecheX86.F2.Compose.Tier.theTierR L).I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false :=
  fun V cv aO aR aS s s' u h =>
    ccvAt_missesR (ConLecheX86.F2.Compose.Tier.theColdM3 L2) V cv aO aR aS s s' u h

/-- The same at the marking tier of a `Views` record (`Tier.tierOfR`). -/
theorem ccvMisses_tierOfR (VS : ConLecheX86.F2.Compose.Views) :
    ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
      (ConLecheX86.F2.Compose.Tier.tierOfR VS).I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
        (V.findV s.store cv.name).isSome = false :=
  ccvMisses_theTierR VS.WL

end ConLecheX86.F2.Compose.PartCcvMisses
