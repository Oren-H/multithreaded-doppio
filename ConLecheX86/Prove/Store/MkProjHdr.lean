import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkProj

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

end ConLecheX86.Prove.Store.MkProj
