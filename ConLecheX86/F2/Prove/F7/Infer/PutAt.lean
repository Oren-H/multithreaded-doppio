import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.Kept.PutT1M

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F7.InferE

theorem code_split_put : code = (b0 ++ b1 ++ b2 ++ b3 ++ b3n ++ b3g ++ b4) ++
    (ConLecheX86.F2.Prove.Kept.InferPut.code ++ (b4c ++ b5 ++ b6 ++ b6g ++ b7 ++ b8)) := by
  simp only [code, ConLecheX86.F2.Prove.Kept.InferPut.code, List.append_assoc]
  rfl

theorem put_at [XHost] {k : Nat} (hk : XInfixAt code k) :
    XInfixAt ConLecheX86.F2.Prove.Kept.InferPut.code (k + (b0 ++ b1 ++ b2 ++ b3 ++ b3n ++ b3g ++ b4).length) := by
  rw [code_split_put] at hk
  exact (XInfixAt.append_right hk).append_left

end ConLecheX86.F2.Prove.F7.InferE
