import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part207

open X86WP (XHost XInfixAt)

variable [XHost]

/-- **`has_loose_bvar_in` at the knot's `rmC` form, from the text alone**. -/
theorem hasLooseBVarInK_of_text {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k)
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat)
    (Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V) :
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in") :=
  ConLecheX86.F2.Prove.F5.HasLooseBVarF11.hasLooseBVarInK_of_readC T Lb
    (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets hk
      (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hk))

end ConLecheX86.F2.Compose.F11Edges.Part207
