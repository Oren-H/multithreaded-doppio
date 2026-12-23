import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.FACopyFA
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.Drv.PassSizeQProof
import ConLecheX86.F2.Prove.F11.Drv.PassCtorSizeQProof
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CbProdM

/-- **`EnvDecOK` at a map-view tier**: the map's `envOK` is
`wEnvOK` = `EnvOKW`. -/
theorem envDecOK_of_wholeM [XHost] {T : ConLecheX86.F2.Prove.F11.TierI}
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : ConLecheX86.Model.Lim2}
    {L : ConLecheX86.F2.Prove.View.WholeLaws L2}
    (h : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.EnvDecOK T := by
  obtain ⟨V, K, I, I_eq, cells_noRO⟩ := T
  dsimp only at h
  subst h
  exact fun fe st img en he => ⟨ConLecheX86.F2.Prove.F7.EnvOKW.ovlDec he, ConLecheX86.F2.Prove.F7.EnvOKW.envDec he⟩

/-- **`KeepsExtTop` at the map's tier**, relative to the named
hypothesis `keepsExtTop_theTier`: the law reads only the knot `K` and the context `I`, which do not move with the
map (`TierM.theTierM_K`, `TierM.theTierM_I`). -/
theorem keepsExtTop_tierOfM [XHost]
    (keepsExtTop_theTier : ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop (ConLecheX86.F2.Compose.Tier.theTierR L))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop (ConLecheX86.F2.Compose.TierM.tierOfMR M V) := by
  have h := keepsExtTop_theTier V.WL
  show ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop (ConLecheX86.F2.Compose.TierM.theTierMR M V.WL)
  unfold ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop at h ⊢
  rw [ConLecheX86.F2.Compose.TierM.theTierM_KR, ConLecheX86.F2.Compose.TierM.theTierM_IR]
  exact h

/-- **The pass's two tier laws at the map's tier**, relative to
the named hypothesis `keepsExtTop_theTier`. -/
theorem passLaws_tierOfM [XHost]
    (keepsExtTop_theTier : ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw.KeepsExtTop (ConLecheX86.F2.Compose.Tier.theTierR L))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.Drv.PassLaws (ConLecheX86.F2.Compose.TierM.tierOfMR M V) :=
  ⟨keepsExtTop_tierOfM keepsExtTop_theTier M V,
    envDecOK_of_wholeM (M := M) (L := V.WL) (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL)⟩

end ConLecheX86.F2.Compose.Supply.CbProdM
