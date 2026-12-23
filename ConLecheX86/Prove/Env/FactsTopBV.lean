import ConLecheX86.Prove.Env.FactsBits

open Kraken.X64

namespace ConLecheX86.Prove.Env.FactsOk

/-- **The next CREC's address as a word**: from `a = eb + 8 o` (as numbers) and a size word `v` of value `n`,
`a + v * 8 = eb + 8 (o + n)` as 64-bit words, whatever the sum. -/
theorem next_bv {a v eb : BitVec 64} {o n : Nat} (ha : a.toNat = eb.toNat + 8 * o) (hv : v.toNat = n) :
    a + v * 8#64 = eb + BitVec.ofNat 64 (8 * (o + n)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, ha, hv]
  have := a.isLt
  omega

/-- **Below the end an ENV address does not wrap**: `eb + 8 L ≤ 2^64` and `s < L` give
`(eb + 8 s).toNat = eb.toNat + 8 s`. -/
theorem addr_toNat {eb : BitVec 64} {L s : Nat} (hg : eb.toNat + 8 * L ≤ 2 ^ 64) (hs : s < L) :
    (eb + BitVec.ofNat 64 (8 * s)).toNat = eb.toNat + 8 * s :=
  add_c (by omega)

/-- **ENV addresses are equal as words only at the same word** (the end `L` included): needs `0 < eb`. -/
theorem addr_inj {eb : BitVec 64} {L s t : Nat} (hp : 0 < eb.toNat) (hg : eb.toNat + 8 * L ≤ 2 ^ 64)
    (hs : s ≤ L) (ht : t ≤ L) (h : eb + BitVec.ofNat 64 (8 * s) = eb + BitVec.ofNat 64 (8 * t)) : s = t := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * t < 2 ^ 64 by omega)] at h2
  omega

/-- **The end test's "not equal" outcome**: two words that stand for ENV words `s` and `t` and compare unequal
give `s ≠ t`. -/
theorem ne_of_beq_addr {a b eb : BitVec 64} {s t : Nat} (ha : a = eb + BitVec.ofNat 64 (8 * s))
    (hb : b = eb + BitVec.ofNat 64 (8 * t)) (h : (a == b) = false) : s ≠ t := by
  intro he; subst he; rw [ha, hb] at h; simp at h

end ConLecheX86.Prove.Env.FactsOk
