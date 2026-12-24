import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.CcvCompose
import ConLecheX86.F2.Compose.Supply.CcvEMFacts
import ConLecheX86Text.F2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Supply.CcvICM

variable [XHost]

noncomputable abbrev theCcvM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    CcvI :=
  (ConLecheX86.F2.Compose.TierM.theTierMR M L).toCcvR (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
    (fun st h => (ConLecheX86.Model.looseBVarInS st (2 ^ 32 - 1) h 0).getD true)
    (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) cap

/-- **`check_constant_val` meets `ccvIC` at the map's tier**, with
nothing left but the eight callee facts and the text placement. -/
theorem ccvIC_tier_of_eightM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nc : Nat} (hnc : ccvNeed ≤ nc) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.check_constant_val k)
    (hF : ∀ cap, (CcvI.envFindW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hFi : ∀ cap, (CcvI.namesFirstWR (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "names_first"))
    (hN : ∀ cap, (CcvI.namesConstsWR (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "names_consts"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (CcvI.inferW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (CcvI.ensureSortW (theCcvM M L cap)).Meets 0
      (Kraken.Labels.label! "ensure_sort"))
    : (ConLecheX86.F2.Prove.F11.ccvIC (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
      (Kraken.Labels.label! "check_constant_val") :=
  ConLecheX86.F2.Prove.F11.ccvIC_meets (ConLecheX86.F2.Compose.TierM.theTierMR M L)
    (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
    (fun st h => (ConLecheX86.Model.looseBVarInS st (2 ^ 32 - 1) h 0).getD true)
    (ConLecheX86.F2.Compose.Supply.CcvEM.ccvFactsM M L) hnc hk hF hLS hND hH hFi hN hA hR hI hE

end ConLecheX86.F2.Compose.Supply.CcvICM
