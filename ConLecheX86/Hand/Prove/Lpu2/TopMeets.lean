import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.Lpu2.Top
import ConLecheX86.Hand.Prove.Lpu2.Meets
import ConLecheX86.Hand.Prove.Lpu2.Subset
import ConLecheX86.Hand.Prove.Lpu.Meets
import ConLecheX86.Hand.Prove.Lpu.Subset
import ConLecheX86.F2.Prove.F9.LpGo

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Walk.Wrap (wrapC)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

variable [XHost]

/-- **`all_lparams_defined` meets `allLPU2`** at every placement of the texts of `all_lparams_defined.s`, `lpu.s`
and `lpu2.s`, given `walk_wrap`'s contract. -/
theorem all_lparams_defined_meets_u2 {kA kL k2 : Nat}
    (hkA : XInfixAt ConLecheX86.Text.Version14.fn.all_lparams_defined kA)
    (hkL : XInfixAt ConLecheX86.Text.Version14.fn.lpu kL) (hk2 : XInfixAt ConLecheX86.Text.Version14.fn.lpu2 k2)
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined") :=
  allLPU2_meets_of hkA hw (fun ans => ConLecheX86.F2.Prove.F9.Lp.lp_go_meets_all hkA ans)
    (ConLecheX86.Hand.Prove.Lpu.lpu_go_set_meets hkL) (ConLecheX86.Hand.Prove.Lpu.Sub.lpu_subset_meets hkL)
    (ConLecheX86.Hand.Prove.Lpu2.lpu2_go_meets hk2) (Sub.lpu2_subset_meets hk2)

end ConLecheX86.Hand.Prove.Lpu2.Top
