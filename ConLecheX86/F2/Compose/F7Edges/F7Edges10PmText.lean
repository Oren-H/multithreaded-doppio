import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmL
import ConLecheX86.F2.Prove.Kept.PairTwoText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- **`pm_get` meets the knot form** in every host that holds the text's `pm_get` and `pm_far`. -/
theorem pmGetK_meets_f2 (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) {nd : Nat} (hn : 48 ≤ nd) {k kf : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_get k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK V nd).Meets 0 (Kraken.Labels.label! "pm_get") :=
  pmGetK_of_meets K hn (ConLecheX86.F2.Prove.Kept.PairTwo.pm_get_meets_text hk hf)

/-- **`pm_get_l` meets the knot form** in every host that holds the text's `pm_get_l` and `pm_far`. -/
theorem pmGetLK_meets (K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 V) (F : ConLecheX86.F2.Compose.Bridge.Kept.FreshEnv L2 V K) {nd : Nat} (hn : 48 ≤ nd) {k kf : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_get_l k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK V nd).Meets 0 (Kraken.Labels.label! "pm_get_l") :=
  pmGetLK_of_meets K F hn (ConLecheX86.F2.Prove.Kept.PairTwo.pm_get_l_meets_text hk hf)

end ConLecheX86.F2.Compose.F7Edges10
