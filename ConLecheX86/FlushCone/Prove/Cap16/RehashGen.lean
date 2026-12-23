import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.GenLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

/-- The home slot at distance zero is the home slot. -/
theorem gwalk_zero (t : GenImg) (v : Node) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) :
    t.walk (t.home v) 0 = t.home v := by
  unfold GenImg.walk
  rw [Nat.add_zero, Nat.mod_eq_of_lt (GenImg.home_lt _ _ h1 h2)]

/-- T_GEN is small enough for a probe count to sit below the arm that reaches it. -/
theorem gen_room {t : GenImg} (h2 : t.lg ≤ 56) : t.n - 0 < MH - 1 := by
  have hn : t.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h2
  unfold MH
  omega

variable [XHost]

end ConLecheX86.Prove.Cap16
