import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.WkGenM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.CbcXMR

theorem cbcX_ofMR {ro : Program} {V : Views} (M : LMap) {Lb : Nat} (hM : M.Is Lb)
    (cbcX_ofM : ∀ (M : LMap), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (∀ nd : Nat, 432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_class_read")) →
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes"))
    (ib_class_read_tierM_of : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
      (M : LMap) {Lb : Nat}, M.Is Lb →
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      ∀ {nd : Nat}, 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") := by
  intro _ _ G hmj
  exact cbcX_ofM M (fun nd hnd => ib_class_read_tierM_of M hM G hnd) hmj

theorem cbcX_ofMT {ro : Program} {V : Views} (M : LMap) {Lb : Nat} (hM : M.Is Lb)
    (cbcX_ofM : ∀ (M : LMap), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (∀ nd : Nat, 432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_class_read")) →
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes"))
    (ib_class_read_tierM_of : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
      (M : LMap) {Lb : Nat}, M.Is Lb →
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      ∀ {nd : Nat}, 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") := by
  intro _ _ hmj
  exact cbcX_ofMR (ro := ro) (V := V) M hM cbcX_ofM ib_class_read_tierM_of
    (ConLecheX86.F2.Compose.Bridge.WkGenM.tgenWholeM M V.WL) hmj

end ConLecheX86.F2.Compose.Closed.CbcXMR
