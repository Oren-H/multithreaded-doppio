import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.Compose.Values.PinsCIGeo
import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR)

namespace ConLecheX86.F2.Compose.Values.PinsVIGeo

variable [XHost]

/-- **`PinsCIR` at a restriction**: the split is the base's, and each closing layout keeps the predicate (the base's
closures grow the layout, and `Grows` keeps `Gk`). -/
theorem pinsCI_restrictR {T : Tables2} (A : ArmsIR) (Gk : A.G → Prop)
    (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g') (h : PinsCIR A T) :
    PinsCIR (restrictLoR A Gk hk) T where
  split S B σ g lo hlo hv := by
    obtain ⟨x, F, hV, hS, hB, hst, hfv, hlo', hrep, hacc, hchk, hmk⟩ := h.split S B σ g lo hlo.1 hv
    refine ⟨x, F, hV, hS, hB, hst, hfv, hlo', hrep, hacc, fun x' hc hq => ?_, fun x' hm hq => ?_⟩
    · obtain ⟨g', h1, h2, h3, h4⟩ := hchk x' hc hq
      exact ⟨g', h1, h2, h3, h4, hk _ _ _ _ h2 hlo.2⟩
    · obtain ⟨g', h1, h2, h3, h4⟩ := hmk x' hm hq
      exact ⟨g', h1, h2, h3, h4, hk _ _ _ _ h2 hlo.2⟩
  live_mp := h.live_mp
  live_mpr := h.live_mpr
  res := h.res

end ConLecheX86.F2.Compose.Values.PinsVIGeo
