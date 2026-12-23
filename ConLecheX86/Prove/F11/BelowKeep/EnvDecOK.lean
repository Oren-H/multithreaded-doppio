import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.View.Whole

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Prove.F7
open X86WP (XHost)

namespace ConLecheX86.Prove.F11.BelowKeep.TierLaw

/-- **The tier's view decodes its environment**: whatever `T.V.envOK` holds of, the overlay and the table decode. -/
def EnvDecOK (T : TierI) : Prop :=
  ∀ fe st img en, T.V.envOK fe st img en → OvlDec st fe ∧ EnvDec st fe

/-- **`EnvDecOK` at the whole view**: `wholeKView`'s `envOK` is `EnvOKW`, whose `ovlDec` and `envDec` are the two
decodes. -/
theorem envDecOK_of_whole [XHost] {T : TierI} {L : ConLecheX86.Prove.View.WholeLaws}
    (h : T.V = ConLecheX86.Prove.View.wholeKView L) : EnvDecOK T := by
  obtain ⟨V, K, I, I_eq, cells_noRO⟩ := T
  dsimp only at h
  subst h
  exact fun fe st img en he => ⟨EnvOKW.ovlDec he, EnvOKW.envDec he⟩

end ConLecheX86.Prove.F11.BelowKeep.TierLaw
