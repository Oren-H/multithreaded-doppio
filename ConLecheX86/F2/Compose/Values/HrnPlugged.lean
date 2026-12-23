import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.Rn.Join
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.TabsGeo
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.HrnPlugged

/-- The tables' view of the composition at the map `M` and the front tables' image `i0`. -/
local notation "VW[" M ", " i0 "]" =>
  ConLecheX86.F2.Prove.F10.FrMainC16.frV
    (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0))

/-- **`rn_front` in the text's host**, given `fr_parse` at 496 bytes and `pg_line`'s read-only
call, `rn_line` and `pg_apply` at 464 bytes, with the line reader's own memory lent. -/
theorem hrn_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (mp : ConLecheX86.F2.Compose.ValueM.MapAt) (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M).V.Img)
    (pre : Array ConLecheX86.Model.DeclH)
    (hfr : (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT VW[mp.M, i0]
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
      (Kraken.Labels.label! "fr_parse"))
    (hpg : (ConLecheX86.F2.Prove.F1.Rn.pgReadCT VW[mp.M, i0] mp.M.cStrbuf pre).Meets 464
      (Kraken.Labels.label! "pg_line"))
    (hrl : ConLecheX86.Prove.F1.Rn.lineC.Meets 464 (Kraken.Labels.label! "rn_line"))
    (hap : (ConLecheX86.F2.Prove.F1.Rn.pgApplyCT VW[mp.M, i0] mp.M.cStrbuf pre (fun _ _ => true)).Meets 464
      (Kraken.Labels.label! "pg_apply")) :
    (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT VW[mp.M, i0]
      ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB mp.M.cStrbuf).view pre) (fun _ _ => true))).Meets 496
      (Kraken.Labels.label! "rn_front") := by
  obtain ⟨_, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_rn_front
  obtain ⟨_, hkp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_rn_parse
  exact ConLecheX86.F2.Prove.F1.Rn.rn_front_join VW[mp.M, i0] mp.M.cStrbuf pre (fun _ _ => true) (dc := 464) (by decide)
    VW[mp.M, i0].noro hfr hpg hrl hap hkf hkp

end ConLecheX86.F2.Compose.Values.HrnPlugged
