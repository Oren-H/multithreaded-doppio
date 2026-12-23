import ConLecheX86.FlushCone.Cap16.EnvRetop
import ConLecheX86.F2.FlushCone.Cap16.FlushZero
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.EnvKView

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.F2.Prove.Cap16.PartZero (zeroSt)

namespace ConLecheX86.F2.Prove.Cap16.EnvRetop207

open ConLecheX86.Prove.Cap16.EnvRetop207 (wkOK_retop dec_retop pinsOK_retop)

variable [XHost]

theorem store_zeroSt {L2 : Lim2} (Z A : Nat) (σ : St L2) :
    (zeroSt Z A σ).core.store = σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) Z A := rfl

/-- **The zero step does not touch the environment view.** -/
theorem fvW_zeroSt {L2 : Lim2} (Z A : Nat) (σ : St L2) : fvW (zeroSt Z A σ) = fvW σ := rfl

theorem envOKW_zeroSt {L2 : Lim2} {σ : St L2} {img img' : StoreImg2} {e : EnvImg}
    (h : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.core.store img e) (hwf : σ.core.store.WF2) (Z A : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 32), j < σ.core.store.top → img'.us.getD j d = img.us.getD j d) :
    ConLecheX86.F2.Prove.F7.EnvOKW (fvW (zeroSt Z A σ)) (zeroSt Z A σ).core.store img' e := by
  rw [fvW_zeroSt, store_zeroSt]
  exact ConLecheX86.F2.Prove.F9.ClCheckCap.envOKW_retop h hwf Z A hag

/-- **The H area at the state after the zero step.** -/
theorem hOKW_zeroSt {L2 : Lim2} {σ : St L2} {hs : List (BitVec 32)}
    (h : ConLecheX86.Prove.View.hOKW (fvW σ) σ.core.store hs) (hwf : σ.core.store.WF) (Z A : Nat) :
    ConLecheX86.Prove.View.hOKW (fvW (zeroSt Z A σ)) (zeroSt Z A σ).core.store hs := by
  rw [fvW_zeroSt, store_zeroSt]
  exact ⟨h.wk, wkOK_retop h.wkOK hwf Z A, pinsOK_retop h.bi hwf Z A⟩

end ConLecheX86.F2.Prove.Cap16.EnvRetop207
