import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86Text.F2
import ConLecheX86.F2.Roots.TieRodata

open Kraken.X64

open X86WP (XHost XInfixAt RdOK)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Supply.PayRo

theorem pay_hdata :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ∀ d ∈ ConLecheX86.Text.Version14.rodata, ConLecheX86.Check.isInstrDir d = false := by
  intro _ _
  exact ConLecheX86.F2.Roots.TieRodata.rodata_data_f2

theorem pay_htab :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ConLecheX86.Prove.F1.PgTables.TabAcc := by
  intro inst hh
  obtain ⟨h, j0, j1, a₀, t₀, _hc, hr, e⟩ := hh.out
  subst e
  have H := @ConLecheX86.F2.Tables.FrAccImage.image_facts_of_hX h ConLecheX86.Text.Version14.code j0 j1 a₀ t₀ hr
    (@ConLecheX86.Engine.xhostOf h ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata j0 j1 a₀ t₀) rfl
  exact H.1

theorem pay_hdesc :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ConLecheX86.Prove.F1.Desc.DescAcc := by
  intro inst hh
  obtain ⟨h, j0, j1, a₀, t₀, _hc, hr, e⟩ := hh.out
  subst e
  have H := @ConLecheX86.F2.Tables.FrAccImage.image_facts_of_hX h ConLecheX86.Text.Version14.code j0 j1 a₀ t₀ hr
    (@ConLecheX86.Engine.xhostOf h ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata j0 j1 a₀ t₀) rfl
  exact H.2.1

theorem pay_hcls :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512 := by
  intro inst hh
  obtain ⟨h, j0, j1, a₀, t₀, _hc, hr, e⟩ := hh.out
  subst e
  have H := @ConLecheX86.F2.Tables.FrAccImage.image_facts_of_hX h ConLecheX86.Text.Version14.code j0 j1 a₀ t₀ hr
    (@ConLecheX86.Engine.xhostOf h ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata j0 j1 a₀ t₀) rfl
  exact H.2.2.1

theorem pay_hk :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ∃ k, X86WP.XInfixAt ConLecheX86.Text.Version14.fn.fr_main k := by
  intro _ hh
  exact @HostOf.placed _ ConLecheX86.Text.Version14.rodata _ _ hh ConLecheX86.F2.Compose.Placed3.inf3_fr_main

def StreamOKAll : Prop :=
  System.Platform.numBits = 64 → ∀ room, ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK room

theorem pay_hstream (h243x : StreamOKAll) (h64 : System.Platform.numBits = 64) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK (fun _ _ => true) := by
  intro _ _
  exact h243x h64 (fun _ _ => true)

end ConLecheX86.F2.Compose.Supply.PayRo
