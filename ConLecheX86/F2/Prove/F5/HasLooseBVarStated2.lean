import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5.HLB

open X86WP

variable [XHost]

/-- **`has_loose_bvar_in_go_m` meets `HLB.goMC`**, from the placement of the whole text (`HLB.goMC_meets`). -/
theorem goMC_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m") :=
  goMC_meets hk

/-- **`has_loose_bvar_in` meets `hasLooseBVarInC`** (`HLB.has_loose_bvar_in_meets`, its memo premise from
`goMC_meets_f2`). -/
theorem has_loose_bvar_in_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  has_loose_bvar_in_meets hk (goMC_meets_f2 hk)

/-- **`has_loose_bvar` meets `hasLooseBVarC`** (`HLB.has_loose_bvar_meets`, its memo premise from
`goMC_meets_f2`). -/
theorem has_loose_bvar_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") :=
  has_loose_bvar_meets hk (goMC_meets_f2 hk)

end ConLecheX86.F2.Prove.F5.HLB
