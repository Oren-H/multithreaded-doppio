import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Values.HrnPlugged
import ConLecheX86.F2.Compose.Values.RnCalls
import ConLecheX86.F2.Prove.F1.Rn.RnLineText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.HrnPlugged

/-- **`rn_front` in the text's host**, with no premise. -/
theorem hrn_plugged :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
      (mp : ConLecheX86.F2.Compose.ValueM.MapAt)
      (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img) pre,
      (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT
        (ConLecheX86.F2.Prove.F10.FrMainC16.frV
          (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M)
            (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP mp.M i0)))
        ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
        (Kraken.Labels.label! "rn_front") := by
  intro _ _ mp i0 pre
  obtain ⟨_, hkl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_rn_line
  obtain ⟨_, hki⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_rn_ids
  obtain ⟨_, hkd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_rn_ind
  obtain ⟨hpg, hap⟩ := ConLecheX86.F2.Compose.Values.RnCalls.calls_plugged mp i0 pre
  have hrl := ConLecheX86.F2.Prove.F1.Rn.rn_line_meets hkl hkd hki
  exact hrn_of mp i0 pre (ConLecheX86.F2.Compose.Values.HpaPluggedB.hpa_plugged mp i0 pre)
    (hpg.mono_room (by decide) (by decide)) (hrl.mono_room (by decide) (by decide))
    (hap.mono_room (by decide) (by decide))

end ConLecheX86.F2.Compose.Values.HrnPlugged
