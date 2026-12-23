import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.Values.F9PinsCompM
import ConLecheX86.F2.Compose.Values.F9PinsCapM
import ConLecheX86.F2.Compose.Values.PinsCIGeoM
import ConLecheX86.F2.Compose.Supply.CapKeepStep
import ConLecheX86.F2.Compose.Values.PinsVIM
import ConLecheX86.F2.Compose.Values.PinsVIProdM
import ConLecheX86.Hand.F2.Compose.Values.PinsVIGeoR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer St)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.PinsVICapM

variable [XHost]

section Cap

variable (L2 : Lim2) (M : LMap)

/-- The checker's three outer parts at the map, as `outerAt` composes them: the C16 pins' part, F11's part over
the map, the front's part. -/
abbrev PO : Outer L2 :=
  ConLecheX86.F2.Compose.OuterAll.C16.theOuter (ConLecheX86.F2.Compose.OuterF11M.outer M)
    ConLecheX86.F2.Compose.OuterFront.outer

theorem keep_all_f11M (R : St L2 → St L2 → Prop) :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := L2) M) R :=
  fun _ _ σ _ o _ => ⟨o, (ConLecheX86.F2.Compose.OuterF11M.outer M).grows_refl σ o, fun _ h => h⟩

theorem keep_same_PO :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (PO L2 M) ConLecheX86.F2.Compose.OuterAll.PinsSame := by
  intro S B σ σ' o hr
  obtain ⟨hx, hp, hv, hl⟩ := hr
  refine ⟨o, ⟨⟨rfl, rfl, congrArg ConLecheX86.Model.Pins.PinSt.buf hp, ⟨rfl, rfl, rfl⟩⟩,
      (ConLecheX86.F2.Compose.OuterF11M.outer M).grows_refl σ o.2.1,
      ConLecheX86.F2.Compose.OuterFront.grows_refl σ o.2.2⟩, ?_⟩
  exact sepConj_mono (ConLecheX86.F2.Compose.OuterPins.C16.cells_ext (S := S) (B := B) hx hp hv hl)
    (sepConj_mono (fun _ h => h) (fun _ h => h))

end Cap

section CapFacts

variable (L2 : Lim2) (M : LMap) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

theorem pinsVI_cap {Lw' : Nat} (hM : M.Is Lw') (i0 : ConLecheX86.Prove.Store.StoreTImg) (W : BitVec 64) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L
      (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw) i0 W
      (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap_keep L2 M Lw L i0))
      (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) W :=
  ConLecheX86.F2.Compose.Values.PinsVIProdM.C16.pinsVI_prod M (PO L2 M)
    (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw) L i0 W
    (ConLecheX86.F2.Compose.Values.PinsVIM.C16.areaPins
      (ConLecheX86.F2.Compose.OuterF11M.outer M) ConLecheX86.F2.Compose.OuterFront.outer)
    (ConLecheX86.F2.Compose.Values.PinsVIM.C16.areaPins_keep M
      (ConLecheX86.F2.Compose.OuterF11M.outer M) ConLecheX86.F2.Compose.OuterFront.outer L i0)
    (ConLecheX86.F2.Compose.Supply.CapKeepStep.capOuterM_keep_pinStepC16 M Lw)
    (ConLecheX86.F2.Compose.Supply.CapKeepStep.capOuterM_keep_same M Lw)
    (ConLecheX86.F2.Compose.Values.PinsVIM.C16.pinsVI_AM M
      (ConLecheX86.F2.Compose.OuterF11M.outer M) ConLecheX86.F2.Compose.OuterFront.outer L i0 W hM
      (keep_same_PO L2 M) (keep_all_f11M L2 M _)
      (fun _ _ σ _ P _ => ⟨P, ConLecheX86.F2.Compose.OuterFront.grows_refl σ P, fun _ h => h⟩))

/-- **`PinsCI` at the assembly's outer**: `pinsCI_geoM` at the whole outer, whose `PinsSame`
keep is the first component's and the cap words' one, restricted to the area. -/
theorem pinsCI_cap (i0 : ConLecheX86.Prove.Store.StoreTImg) (W : BitVec 64) :
    ConLecheX86.F2.Prove.F9.PinsC.PinsCIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L
      (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw) i0 W
      (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap_keep L2 M Lw L i0))
      (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) :=
  ConLecheX86.F2.Compose.Values.PinsVIGeo.pinsCI_restrictR _ _ _
    (ConLecheX86.F2.Compose.Values.PinsCIGeoM.pinsCI_geoM M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L
      (ConLecheX86.F2.Compose.OuterAll.prod_keep (keep_same_PO L2 M)
        (ConLecheX86.F2.Compose.Supply.CapKeepStep.capOuterM_keep_same M Lw)) i0)

end CapFacts

end ConLecheX86.F2.Compose.Values.PinsVICapM
