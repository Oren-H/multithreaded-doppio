import ConLecheX86.FlushCone.Prove.Cap16.RehashW3Key
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- The home slot at distance zero is the home slot. -/
theorem walk_zero (t : HotImg) (k : BitVec 64) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) :
    t.walk (t.home k) 0 = t.home k := by
  unfold HotImg.walk
  rw [Nat.add_zero, Nat.mod_eq_of_lt (HotImg.home_lt _ _ h1 h2)]

omit [XHost] in
/-- A hot table of this checker is small enough for a probe count to sit inside a step's room. -/
theorem hot_room {t : HotImg} (h2 : t.lg ≤ 56) : t.n - 0 < MF + 2 := by
  have hn : t.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h2
  unfold MF MH
  omega

end ConLecheX86.Prove.Cap16
