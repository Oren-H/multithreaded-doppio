import ConLecheX86.Prove.F11.View

open Kraken.X64

open X86WP

namespace ConLecheX86.Prove.F11.NestN.PosRoom

variable [XHost]

/-- The OUTS array's `8 * m` bytes from `rt1` (`m = 2 n` words) are readable, when `rt1` sits at or above the
entry's room top `rt` and the array's end `rt1 + 16 n` is at most a top `rt2` that is at most the limit `rl`. -/
theorem outs_rdOK {S rt rt1 rt2 rl : BitVec 64} {n m : Nat}
    (hracc : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt1.toNat) (h2 : rt1.toNat + 16 * n ≤ rt2.toNat)
    (h3 : rt2.toNat ≤ rl.toNat) (hm : m = 2 * n) : RdOK rt1 (8 * m) := by
  subst hm
  apply RdOK.within_wr hracc.2.2.2
  have := rt.isLt; have := rt1.isLt; have := rl.isLt
  rw [BitVec.toNat_sub]; omega

/-- The same in the call site's form: `rt2 = rt1 + 16 n`, a later top `rt3 ≥ rt2`, and the room invariant at
`rt3` (which gives `rt3 ≤ rl`). -/
theorem outs_rdOK_room {S rb rt rt1 rt2 rt3 rl : BitVec 64} {n m : Nat}
    (hracc : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt1.toNat) (h2 : rt2.toNat = rt1.toNat + 16 * n)
    (h3 : rt2.toNat ≤ rt3.toNat) (hroom : IbRoomOK rb rt3 rl) (hm : m = 2 * n) : RdOK rt1 (8 * m) :=
  outs_rdOK (rt2 := rt2) hracc h1 (by omega) (by have := hroom.le2; omega) hm

end ConLecheX86.Prove.F11.NestN.PosRoom
