import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkProj

/-- `word_toNat` for a tag below 256. -/
theorem word_toNat8p (x y r c tg : BitVec 32) {m k : Nat} (hr : r.toNat = 65536 * m) (hm : m < 65536)
    (hc : c.toNat = 4096 * k) (hk : k < 16) (htg : tg.toNat < 256) :
    (BitVec.setWidth 64 ((((x ||| y) &&& 1792#32 ||| r) ||| c) ||| tg)).toNat =
      tg.toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 3) + 4096 * k + 65536 * m := by
  have hlt := BitVec.isLt ((((x ||| y) &&& 1792#32 ||| r) ||| c) ||| tg)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_or, BitVec.toNat_and, hr, hc]
  have h1792 : (1792#32).toNat = (2 ^ 3 - 1) <<< 8 := by decide
  rw [h1792, and_mask]
  generalize hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 3 = g
  have hg8 : g < 8 := by rw [← hg]; exact Nat.mod_lt _ (by decide)
  generalize tg.toNat = q at htg ⊢
  have e0 : g * 2 ^ 8 ||| 65536 * m ||| 4096 * k = (65536 * m ||| 4096 * k) ||| g * 2 ^ 8 := by
    rw [Nat.or_assoc, Nat.or_comm]
  have e1 : 65536 * m ||| 4096 * k = 65536 * m + 4096 * k :=
    (Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) m).symm
  have e2 : 65536 * m + 4096 * k ||| g * 2 ^ 8 = 65536 * m + 4096 * k + g * 2 ^ 8 := by
    have e : 65536 * m + 4096 * k = 2 ^ 12 * (16 * m + k) := by omega
    rw [e]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 12) (by omega) _).symm
  have e3 : 65536 * m + 4096 * k + g * 2 ^ 8 = 2 ^ 8 * (256 * m + 16 * k + g) := by omega
  rw [e0, e1, e2, e3, ← Nat.two_pow_add_eq_or_of_lt (by omega : q < 2 ^ 8)]
  omega

def hcProj (y : BitVec 32) : BitVec 32 :=
  if (61440#32).ult ((y &&& 61440#32) + 4096#32) = true then 61440#32 else (y &&& 61440#32) + 4096#32

theorem hcProj_toNat (y : BitVec 32) : ∃ k, k < 16 ∧ (hcProj y).toNat = 4096 * k := by
  have hH : (61440#32).toNat = 61440 := by decide
  have h4 : (4096#32).toNat = 4096 := by decide
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have ec : ((y &&& 61440#32) + 4096#32).toNat = 4096 * (y.toNat / 4096 % 16 + 1) := by
    rw [BitVec.toNat_add, ey, h4]; omega
  unfold hcProj
  split
  · exact ⟨15, by decide, by rw [hH]⟩
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hH, ec] at h
    exact ⟨_, by omega, ec⟩

/-- The F_NRES contribution of the declaration word (`cmpl $0, 16(%r15,%rdi,8); sete %al; movzbl %al, %eax;
shll $10, %eax`), as the stepper writes it. -/
def nresB (dw : BitVec 64) : BitVec 32 :=
  BitVec.setWidth 32 (BitVec.ofNat 8 (BitVec.setWidth 32 dw == 0#32).toNat) <<< 10

theorem nresB_cases (dw : BitVec 64) :
    (dw.toNat % 2 ^ 32 = 0 ∧ nresB dw = 1024#32) ∨ (dw.toNat % 2 ^ 32 ≠ 0 ∧ nresB dw = 0#32) := by
  by_cases h : dw.toNat % 2 ^ 32 = 0
  · refine Or.inl ⟨h, ?_⟩
    have e : BitVec.setWidth 32 dw = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, h]; rfl
    unfold nresB
    rw [e]
    decide
  · refine Or.inr ⟨h, ?_⟩
    have e : (BitVec.setWidth 32 dw == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_setWidth] at this
      exact h this
    unfold nresB
    rw [e]
    decide

/-- The header word of a new proj node (upper half zero), from the child's header word `he` and the name's
declaration word `dw`. -/
def hdrProj (he dw : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (((BitVec.setWidth 32 he &&& 4294903552#32 ||| nresB dw) ||| hcProj (BitVec.setWidth 32 he)) |||
    11#32)

/-- The header in `word_toNat8p`'s shape: flags `(y | nres) & 0x700`, range `y & 0xFFFF0000`. -/
theorem hdrProj_eq (he dw : BitVec 64) : hdrProj he dw =
    BitVec.setWidth 64 ((((BitVec.setWidth 32 he ||| nresB dw) &&& 1792#32 |||
      (BitVec.setWidth 32 he &&& 4294901760#32)) ||| hcProj (BitVec.setWidth 32 he)) ||| 11#32) := by
  unfold hdrProj
  generalize hcProj (BitVec.setWidth 32 he) = c
  generalize BitVec.setWidth 32 he = y
  have hB : nresB dw &&& 1792#32 = nresB dw := by
    rcases nresB_cases dw with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide
  have hM : (4294903552#32 : BitVec 32) = 1792#32 ||| 4294901760#32 := by decide
  rw [hM, BitVec.and_or_distrib_left, BitVec.and_or_distrib_right, hB]
  ac_rfl

theorem hdrProj_toNat (he dw : BitVec 64) : ∃ k, k < 16 ∧ (hdrProj he dw).toNat =
    11 + 256 * (((BitVec.setWidth 32 he).toNat ||| (nresB dw).toNat) / 2 ^ 8 % 2 ^ 3) + 4096 * k +
      65536 * ((BitVec.setWidth 32 he).toNat / 65536 % 65536) := by
  obtain ⟨k, hk, ec⟩ := hcProj_toNat (BitVec.setWidth 32 he)
  refine ⟨k, hk, ?_⟩
  rw [hdrProj_eq]
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  exact word_toNat8p _ _ _ _ 11#32 (by rw [BitVec.toNat_and, hM, and_M]) (Nat.mod_lt _ (by decide)) ec hk
    (by decide)

end ConLecheX86.Prove.Store.MkProj
