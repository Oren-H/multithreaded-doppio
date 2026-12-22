import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept.PmGet

namespace ConLecheX86.F2.Prove.Kept.PmGet

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.pm_get = ConLecheX86.Text.F8Tower1.fn.pm_get :=
  (ConLecheX86.F2.Tie.Checker5_pm_get_f2.trans ConLecheX86.Compose.CutTieC3.F8Tower1_pm_get_c3)

theorem pm_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pm_get k) :
    pmGetC.Meets 0 (Kraken.Labels.label! "pm_get") :=
  ConLecheX86.Prove.Kept.PmGet.pm_get_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.PmGet
