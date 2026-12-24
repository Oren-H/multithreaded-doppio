import ConLecheX86.F2.Compose.F7Edges.F7Edges10PmPut
import ConLecheX86.F2.Prove.Kept.PairTwoText
import ConLecheX86.F2.Prove.Kept.PutClosed

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)
set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel FreshEnv PutLaws PutWords StorePut PutStep
  storePut_refl putWords_refl putWords_of_freshW geom_of_put)
open ConLecheX86.Compose.Bridge.Kept (PutShape MemoLive isE_res ext_of_res envV_ovl_nil freshFor_shape
  stackArea_top area48)
variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- **`pm_put` meets the knot form** in every host that holds the text's `pm_put` and `pm_far` and whose `kr_fresh` meets its contract. -/
theorem pmPutK_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 64 ≤ np) {k kf : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_put k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf)
    (hr : ConLecheX86.F2.Prove.Kept.Fresh.freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put") :=
  pmPutK_of_meets K F L hn (ConLecheX86.F2.Prove.Kept.PairTwo.pm_put_meets_text hk hf hr ConLecheX86.F2.Prove.Kept.FreshUse.freshNext)

end ConLecheX86.F2.Compose.F7Edges10
