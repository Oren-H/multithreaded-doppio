import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.ExtKeep.Base

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model

namespace ConLecheX86.Prove.F11.BelowKeep.TierLaw

/-- **The marking resolve step extends the store** (`BelowKeep.ExtTop`): at most the `res` field changes. -/
theorem resolveAtR_extTop {C : CoreI} {Kc : ConLecheX86.Model.ColdI C} {fe : EnvV} {i : Handle} {σ σ' : C.CS}
    {u : Unit} (h : Arms.resolveAtR C Kc fe i σ = .ok (u, σ'))
    (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st := by intros; rfl) :
    ExtTop (C.store σ) (C.store σ') := by
  obtain ⟨ln, ls, p, hp, he⟩ := ConLecheX86.Model.Arms.resolveAtR_store_of hsw h
  rw [he]
  exact Knot.resMarkH_extTop hp

end ConLecheX86.Prove.F11.BelowKeep.TierLaw

namespace ConLecheX86.Prove.F11.ExtKeep.TierLaw

/-- **The marking resolve step extends the store** (`ExtKeep.ExtTop`): at most the `res` field changes. -/
theorem resolveAtR_extTop {C : CoreI} {Kc : ConLecheX86.Model.ColdI C} {fe : EnvV} {i : Handle} {σ σ' : C.CS}
    {u : Unit} (h : Arms.resolveAtR C Kc fe i σ = .ok (u, σ'))
    (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st := by intros; rfl) :
    ExtTop (C.store σ) (C.store σ') := by
  obtain ⟨ln, ls, p, hp, he⟩ := ConLecheX86.Model.Arms.resolveAtR_store_of hsw h
  rw [he]
  exact Knot.resMarkH_extTop hp

end ConLecheX86.Prove.F11.ExtKeep.TierLaw
