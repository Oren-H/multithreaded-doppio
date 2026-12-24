import ConLecheX86.F2.Compose.Values.ArmsGeoDivModM
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9Pins
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsComp
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.MkFQWTg
import ConLecheX86.F2.Prove.PinsC16.Compose.Bridge.ScaHypsDw
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.F9PinsCompM.C16

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AtDecl AtDeclR)
open ConLecheX86.F2.Prove.F9.PinsC (divModXCR defeqDC defeqDCR inferDCR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR DG)
open ConLecheX86.F2.Compose.Values.F9Pins.C16 (Laws)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR divMod_restrictR defeqDC_restrictR inferDC_restrictR)
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Compose.Values.ArmsGeoDivModM (defeqDC_geoM inferDC_geoM)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost]

variable (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The pins area pinned to `W`, with the area as a parameter**. -/
def AtAreaM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (g : (armsGeoM M O L i0).G) : Prop :=
  area (show DG O from g) = W

/-- The keep is the premise. -/
theorem atAreaM_grows (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      AtAreaM M O L area i0 W g → AtAreaM M O L area i0 W g' := by
  intro σ g σ' g' hg h
  unfold AtAreaM at h ⊢
  exact (hkeep σ g σ' g' hg).symm.trans h

/-- **`armsGeoM M O L i0` restricted to the pins area `W`**. -/
noncomputable abbrev AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) : ArmsIR :=
  restrictLoR (armsGeoM M O L i0) (AtAreaM M O L area i0 W)
    (atAreaM_grows M O L area i0 W hkeep)

theorem laws_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    Laws (AAM M O L area i0 W hkeep).C :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem atDecl_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    AtDeclR (AAM M O L area i0 W hkeep) := fun _ _ => rfl

/-- Every ghost has its area. -/
theorem atAreaM_all (area : DG O → BitVec 64) (i0 : StoreTImg) :
    ∀ g, ∃ W, AtAreaM M O L area i0 W g := fun _ => ⟨_, rfl⟩

/-- **`div_mod_pin` at `armsGeoM M O L i0`** from its values at every pins area. -/
theorem divMod_areasM {d : Nat} {e : Int64} (area : DG O → BitVec 64) (i0 : StoreTImg)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    (h : ∀ W, (divModXCR (AAM M O L area i0 W hkeep)).Meets d e) :
    (divModXCR (armsGeoM M O L i0)).Meets d e :=
  divMod_restrictR (armsGeoM M O L i0) (fun W => AtAreaM M O L area i0 W)
    (fun W => atAreaM_grows M O L area i0 W hkeep) (atAreaM_all M O L area i0) h

/-- **`defeq` at `AAM`** from its value at `armsWhole M O L`. -/
theorem defeqDC_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    {d : Nat} {e : Int64} (h : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (defeqDCR (AAM M O L area i0 W hkeep)).Meets d e :=
  defeqDC_restrictR (armsGeoM M O L i0) _ (atAreaM_grows M O L area i0 W hkeep)
    (defeqDC_geoM M O L i0 h)

/-- **`infer` at `AAM`** from its value at `armsWhole M O L`. -/
theorem inferDC_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    {d : Nat} {e : Int64} (h : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (inferDCR (AAM M O L area i0 W hkeep)).Meets d e :=
  inferDC_restrictR (armsGeoM M O L i0) _ (atAreaM_grows M O L area i0 W hkeep)
    (inferDC_geoM M O L i0 h)

theorem letEOfNative_closed :
    ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.LetEOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart :=
  fun G _ h dm => ConLecheX86.F2.Compose.Bridge.ScaHyps.letE_of_native G h dm

theorem projOfNative_closed :
    ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.ProjOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart :=
  fun G _ h dm => ConLecheX86.F2.Compose.Bridge.ScaHyps.proj_of_native G h dm

end ConLecheX86.F2.Compose.Values.F9PinsCompM.C16
