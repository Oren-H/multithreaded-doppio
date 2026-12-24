import ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM
import ConLecheX86.F2.Compose.Bridge.RfvG4M
import ConLecheX86.F2.Compose.Bridge.RfvTopKM
import ConLecheX86.F2.Compose.Bridge.CbcXM
import ConLecheX86.F2.Compose.Supply.OldForms
import ConLecheX86.F2.Prove.F11.RfvRow
import ConLecheX86.F2.Prove.F11.RfvText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.RfvK (rfvV)

namespace ConLecheX86.F2.Compose.Bridge.RfvTwo

variable [XHost]

structure RfvDoor (V : Tables2) (dm dd : Nat) : Prop where
  meets : (Rfv.rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")

theorem rfvDoor_of [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k) (V : Tables2) (dm : Nat)
    (hc : Rfv.RfvCallees V dm) (dd : Nat) : RfvDoor V dm dd :=
  ⟨Rfv.Row.ib_replace_fvars_meets hk V dm hc dd (ConLecheX86.F2.Compose.Supply.ZeroWords.replaceFVars_b hc dd)⟩

theorem replaceFVarsRK_of_door (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat} (hnd : 80 ≤ nd) (hdm : 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat), RfvDoor (rfvV vi0 st0) dm dd) : (RfvG4.replaceFVarsRK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  RfvG4M.replaceFVarsRK_of_rfvTopCM M L T hV hnd hdm hwfit hD fun vi0 st0 dd => (h vi0 st0 dd).meets

theorem replaceFVarsIC_of_door (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat} (hnd : 80 ≤ nd) (hdm : 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat), RfvDoor (rfvV vi0 st0) dm dd) : (G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  CbcXM.replaceFVarsIC_wholeM M L T hV hnd hdm hD fun vi0 st0 dd => (h vi0 st0 dd).meets

variable {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
  (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat} (hnd : 80 ≤ nd) (hdm : 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
  (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
    x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
  (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
  (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat), RfvDoor (rfvV vi0 st0) dm dd)
include hV hnd hdm hwfit hD h

theorem replaceFVarsK_of_door : (ReplaceK.replaceFVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  RfvTopKM.replaceFVarsK_of_rfvTopCM M L T hV hnd hdm hwfit hD fun vi0 st0 dd => (h vi0 st0 dd).meets

theorem replaceCanonK_of_door : (replaceCanonK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  RfvCanonEraseKM.replaceCanonK_of_rfvTopCM M L T hV hnd hdm hwfit hD fun vi0 st0 dd => (h vi0 st0 dd).meets

theorem replaceEraseK_of_door : (replaceEraseK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  RfvCanonEraseKM.replaceEraseK_of_rfvTopCM M L T hV hnd hdm hwfit hD fun vi0 st0 dd => (h vi0 st0 dd).meets

end ConLecheX86.F2.Compose.Bridge.RfvTwo
