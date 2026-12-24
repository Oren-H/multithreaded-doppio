import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.DgenOvl
import ConLecheX86.F2.Prove.F11.Drv.PopLookupLaw
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Prove.Env.OvlPopToText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Supply.OvlPopM

variable [XHost]

theorem ovlCellT_tierOfM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.Dgen.Ovl.OvlCellT (ConLecheX86.F2.Compose.TierM.tierOfMR M V) :=
  ConLecheX86.F2.Prove.F11.Dgen.Ovl.ovlCellT_tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO

theorem popLookup_tierOfM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.PopLookup (ConLecheX86.F2.Compose.TierM.tierOfMR M V) :=
  ConLecheX86.F2.Prove.F11.Drv.popLookup_law (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO

theorem ovlPopToN_meets_tierOfM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (nd : Nat) {k ke : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k) (he : XInfixAt ConLecheX86.Text.Version37.fn.x2_ends ke) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ovl_pop_to") :=
  ConLecheX86.F2.Compose.Bridge.ovlPopToIC_of_ovlPopToC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL) nd
    (ConLecheX86.F2.Prove.Env.ovl_pop_to_meets hk he)

/-! ## The tie-backs to the full map -/

end ConLecheX86.F2.Compose.Supply.OvlPopM

/-! Axiom print. -/
