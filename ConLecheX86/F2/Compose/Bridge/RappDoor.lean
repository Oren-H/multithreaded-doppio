import ConLecheX86.F2.Compose.Bridge.RappKM
import ConLecheX86.F2.Compose.Supply.OldForms
import ConLecheX86.F2.Prove.F11.RappRow
import ConLecheX86.F2.Prove.Walk.TwoWaysAt

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.RfvK (rfvV)

namespace ConLecheX86.F2.Compose.Bridge.RappTwoWays

variable [XHost]

def RappDoor (V : Tables2) (dm dd : Nat) : Prop := (Rapp.rappBothC V dm dd).Meets (dd + 96) (Kraken.Labels.label! "ib_replace_apps")

theorem rappDoor_of [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_apps k) (V : Tables2) (dm : Nat)
    (hc : Rapp.RappCallees V dm) (dd : Nat) : RappDoor V dm dd := by
  have hk' : XInfixAt RappsCode.code k := by rw [RappsCode.code_eq_text]; exact hk
  exact Rapp.rapp_two (ConLecheX86.F2.Prove.Walk.test_infix rfl hk') (Rapp.Row.ib_replace_apps_door hk V dm hc dd)
    (ConLecheX86.F2.Compose.Supply.ZeroWords.replaceApps_b hc (Rapp.PhCsM.ph_app_meets_code hk') (Rapp.PhCsM.canon_sub_meets_code hk' V dm hc) (dd + 48))

theorem replaceAppsK_of_door (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat} (hnd : 96 ≤ nd) (hdm : 144 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat), RappDoor (rfvV vi0 st0) dm dd) :
    (ReplaceK.replaceAppsK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps") :=
  RappKM.replaceAppsK_of_bothCM M L T hV hnd hdm hwfit hD h

end ConLecheX86.F2.Compose.Bridge.RappTwoWays
