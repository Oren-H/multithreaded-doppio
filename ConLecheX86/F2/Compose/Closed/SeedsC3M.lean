import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.NestN.Seeds
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.NestN.SeedsText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.SeedsC3M

theorem ib_nest_seeds_closed_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata],
      (ConLecheX86.F2.Prove.F11.NestN.walkFuelK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
          (Kraken.Labels.label! "ib_walk_fuel") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_inst_type")) →
      (ConLecheX86.F2.Prove.F11.Nest.nckC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
          (Kraken.Labels.label! "ib_nest_cont_key") →
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := by
  intro _ _ hwf hit hck
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nroot1_ib_nest_seeds
  exact ConLecheX86.F2.Prove.F11.NestN.Seeds.ib_nest_seeds_meets
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk 1024 1024 1024
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    hwf hit hck

end ConLecheX86.F2.Compose.Closed.SeedsC3M
