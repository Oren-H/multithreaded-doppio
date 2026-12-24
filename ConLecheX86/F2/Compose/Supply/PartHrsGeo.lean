import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F1.Gap.ResetMeets
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Compose.Supply.FrontMakers
import ConLecheX86.F2.Prove.F10.TabsGeo
import ConLecheX86.F2.Prove.F1.Gap.ResetMeetsText

open Kraken.X64

open ConLecheX86.F2.Prove.F10.FrMain (frV)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiMakers0)
open ConLecheX86.F2.Prove.F10.FrMainC16.Keep (tabsWithOk geoP)

namespace ConLecheX86.F2.Compose.Supply.HrsGeo

variable [XHost]

/-- **`fr_reset_ids` at `frV T`**, from bi_init's makers at `T`. -/
theorem hrs_frV {T : BiTabs} (hmk : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.fr_reset_ids k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.Gap.frResetG (frV T)).Meets (dg + 16)
      (Kraken.Labels.label! "fr_reset_ids") :=
  ConLecheX86.F2.Prove.F1.Gap.Reset.fr_reset_ids_meetsG hk hdg
    (ConLecheX86.F2.Compose.Supply.PartFront.mk_nanon_frV hmk dg)
    (ConLecheX86.F2.Compose.Supply.PartFront.mk_lzero_frV hmk dg)

end ConLecheX86.F2.Compose.Supply.HrsGeo
