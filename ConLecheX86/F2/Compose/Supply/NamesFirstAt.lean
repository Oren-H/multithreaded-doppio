import ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.ArmsM
import ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.TierM
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsMText
import ConLecheX86.F2.Compose.Supply.CcvICM
import ConLecheX86.F2.Compose.Supply.CcvEMFacts
import ConLecheX86.F2.Compose.Bridge.WalkFitM

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.Hand.Prove.Lpu2.Top (firstC)

namespace ConLecheX86.F2.Compose.Supply.NamesFirstAt

variable [XHost]

/-- **`names_first` in the arms' form**, at every map and input length. -/
theorem first_at (h : firstC.Meets 0 (Kraken.Labels.label! "names_first")) (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "names_first") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.first_arms P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR h

/-- **`names_first` at the tier, environment kept**, at every map and arena size. -/
theorem firstWE_atM (h : firstC.Meets 0 (Kraken.Labels.label! "names_first")) (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    (CcvI.namesFirstWR (ConLecheX86.F2.Compose.Supply.CcvEM.theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_first") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.first_tierE M L _ (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) _ _ _ cap
    (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) (fun _ _ _ => rfl) h

/-- **`names_first` at the tier**, at every map and arena size. -/
theorem firstW_atM (h : firstC.Meets 0 (Kraken.Labels.label! "names_first")) (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    (CcvI.namesFirstWR (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0 (Kraken.Labels.label! "names_first") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.first_tierR _ _ _ cap (firstWE_atM h M L cap)

end ConLecheX86.F2.Compose.Supply.NamesFirstAt
