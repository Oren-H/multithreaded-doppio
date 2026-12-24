import ConLecheX86.F2.Prove.Kept.PairFarText
import ConLecheX86.F2.Prove.Kept.PairGetL
import ConLecheX86.F2.Prove.Kept.PairPut

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.PairTwo

theorem get_eq_text : ConLecheX86.Text.Version26.fn.pm_get = PairGet.code := by rfl
theorem getL_eq_text : ConLecheX86.Text.Version26.fn.pm_get_l = PairGetL.code := by rfl
theorem put_eq_text : ConLecheX86.Text.Version26.fn.pm_put = PairPut.code := by rfl

variable [XHost]

/-- **`pm_get` at the text's placement.** -/
theorem pm_get_meets_text {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_get k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf) :
    getC.Meets 48 (Kraken.Labels.label! "pm_get") := by
  rw [get_eq_text] at hk
  exact PairGet.get_meets_code hk (PairFar.pm_far_meets_text hf)

/-- **`pm_get_l` at the text's placement.** -/
theorem pm_get_l_meets_text {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_get_l k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf) :
    getLC.Meets 48 (Kraken.Labels.label! "pm_get_l") := by
  rw [getL_eq_text] at hk
  exact PairGetL.getL_meets_code hk (PairFar.pm_far_meets_text hf)

/-- **`pm_put` at the text's placement**, from `kr_fresh`'s contract. -/
theorem pm_put_meets_text {k kf : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pm_put k) (hf : XInfixAt ConLecheX86.Text.Version26.fn.pm_far kf)
    (hr : ConLecheX86.F2.Prove.Kept.Fresh.freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) (hn : ConLecheX86.F2.Prove.Kept.FreshUse.FreshNext) :
    putC.Meets 64 (Kraken.Labels.label! "pm_put") := by
  rw [put_eq_text] at hk
  exact PairPut.put_meets_code hk (PairFar.pm_over_meets_text hf) hr hn

end ConLecheX86.F2.Prove.Kept.PairTwo
