import ConLecheX86.F2.Prove.Walk.TwoWays

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem test_infix {code : Program} {X B A : String} (h : code.take 4 = testP X B A) {k : Nat} (hk : XInfixAt code k) : XInfixAt (testP X B A) k := by
  rw [← h]
  rw [← List.take_append_drop 4 code] at hk
  exact hk.append_left

end ConLecheX86.F2.Prove.Walk
