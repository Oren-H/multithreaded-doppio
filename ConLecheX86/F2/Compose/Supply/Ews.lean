import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Supply.Ews

section
variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView}

theorem ews_of_krep (fe : EnvV) (im : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (σ : RState) (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe im σ) :
    (im.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32 :=
  (ConLecheX86.F2.Prove.F7.EnvOKW.rep h.2.2.1).ews_cap

theorem ews_tierE (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) :
    ∀ (fe : EnvV) (im : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V)
      (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe im σ →
      (im.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32 :=
  fun fe im σ h => ews_of_krep (W := W) fe im σ h

end

end ConLecheX86.F2.Compose.Supply.Ews
