import ConLecheX86.FlushCone.Prove.Cap16.RehashL3
import ConLecheX86.FlushCone.Prove.Cap16.RehashStep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- The expression tags the dispatch sends to `cap_rehash__fix` with an empty third key word: a free variable
(2), a sort (3) and a string literal (10). All three are of FIXED shape, have no third key word, and take
three words. -/
theorem fix_facts {v : Node} (h11 : tagOf v ≤ 11) (h1 : tagOf v ≠ 1) (h4 : tagOf v ≠ 4)
    (h5 : tagOf v ≠ 5) (h6 : tagOf v ≠ 6) (h7 : tagOf v ≠ 7) (h8 : tagOf v ≠ 8) (h9 : tagOf v ≠ 9)
    (h11' : tagOf v ≠ 11) : genFixed v = true ∧ genW3 v = 0#64 ∧ v.words = 3 := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at * <;> first | omega | exact ⟨rfl, rfl, rfl⟩
  | l l => cases l <;> simp only [tagOf] at h11 <;> omega
  | ls us => simp only [tagOf] at h11; omega
  | n n => cases n <;> simp only [tagOf] at h11 <;> omega
  | s y => simp only [tagOf] at h11; omega
  | bs y => simp only [tagOf] at h11; omega

omit [XHost] in
/-- A tag the dispatch's `je` did not take is not that tag. -/
theorem tag_ne_of {w : BitVec 64} {ta n : Nat} (ht : (BitVec.setWidth 32 w).toNat = ta)
    (hu : (BitVec.setWidth 32 w == BitVec.ofNat 32 n) = false) (hn : n < 2 ^ 32) : ta ≠ n := by
  intro hc
  have hne : BitVec.setWidth 32 w ≠ BitVec.ofNat 32 n := by simpa using hu
  apply hne
  apply BitVec.toNat_inj.mp
  rw [ht, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end ConLecheX86.Prove.Cap16
