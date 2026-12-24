import ConLecheX86.F2.Store.GenBehind
import ConLecheX86.Prove.Store.GenProbe

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf)

variable {st : Store} {t : GenImg}

/-- The slot's offset at the first look, with the shift as the code reads it. -/
theorem GenOKx.first_rax (hg : GenOKx st t) (v : Node) :
    (genH64 v >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - t.flg)))))).toNat &&& 63) &&& 18446744073709551608#64).toNat = 8 * t.way v 0 := by
  rw [shamt8 (Nat.le_trans (by decide) hg.flg_ge3) (Nat.le_trans hg.flg_le hg.lg_le)]
  exact hg.first_step v

/-- The first `d` slots and this one are occupied: there is one more to look at. -/
theorem GenOKx.next_lt' (hg : GenOKx st t) {v : Node} {d : Nat} (hs : t.slot (t.way v d) ≠ 0#64)
    (hb : ∀ e, e < d → t.slot (t.way v e) ≠ 0#64) : d + 1 < t.seqLen := by
  refine hg.next_lt (v := v) fun e he => ?_
  rcases Nat.lt_or_ge e d with h | h
  · exact hb e h
  · have e' : e = d := by omega
    rw [e']; exact hs

/-- The low half of a register that a 32-bit instruction wrote. -/
theorem cnt_reg (c : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 c) = c := by
  apply BitVec.eq_of_toNat_eq
  have := c.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- No carry: the next slot of the same home. (The instance of the test is left open: the kernel would compare two of them by counting.) -/
theorem on_count {c : BitVec 32} {d : Nat} {i : Decidable (4294967296 ≤ 536870912 + c.toNat)} (hc : c = up 0 d)
    (hj : @decide (4294967296 ≤ 536870912 + c.toNat) i = false) :
    c + 536870912#32 = up 0 (d + 1) ∧ ((d + 1) % 8 ≠ 0 ∨ 528 ≤ d + 1) := by
  subst hc
  have hj := of_decide_eq_false hj
  have h : (d + 1) % 8 ≠ 0 := fun h => hj (by have := (up_carry (u := 0) (by decide) d).mpr h; omega)
  exact ⟨up_on (by decide) h, Or.inl h⟩

theorem carry_16 {d : Nat} {i : Decidable (4294967296 ≤ 536870912 + (up 0 d).toNat)}
    (hj : @decide (4294967296 ≤ 536870912 + (up 0 d).toNat) i = true) : (d + 1) % 8 = 0 :=
  (up_carry (u := 0) (by decide) d).mp (by have := of_decide_eq_true hj; omega)

/-- A carry, and the homes are used up: the next slot too. -/
theorem stay_count {c : BitVec 32} {d : Nat} {i : Decidable (4294967296 ≤ 536870912 + c.toNat)} (hc : c = up 0 d)
    (hj : @decide (4294967296 ≤ 536870912 + c.toNat) i = true)
    (hl : (c + 536870912#32).ult 1040#32 = false) :
    c + 536870912#32 = up 0 (d + 1) ∧ ((d + 1) % 8 ≠ 0 ∨ 528 ≤ d + 1) := by
  subst hc
  have h16 := carry_16 hj
  rw [BitVec.ult_eq_decide] at hl
  have h := (up_last (u := 0) (by decide) h16).mp (Nat.le_of_not_lt (of_decide_eq_false hl))
  exact ⟨up_stay (by decide) h16 h, Or.inr h⟩

/-- A carry, and there is another home: the count. -/
theorem far_count {c : BitVec 32} {d : Nat} {i : Decidable (4294967296 ≤ 536870912 + c.toNat)} (hc : c = up 0 d)
    (hj : @decide (4294967296 ≤ 536870912 + c.toNat) i = true)
    (hl : (c + 536870912#32).ult 1040#32 = true) :
    c + 536870928#32 = up 0 (d + 1) ∧ (d + 1) % 8 = 0 ∧ d + 1 < 528 := by
  subst hc
  have h16 := carry_16 hj
  rw [BitVec.ult_eq_decide] at hl
  have h : d + 1 < 528 := Nat.lt_of_not_le fun h =>
    Nat.not_lt.mpr ((up_last (u := 0) (by decide) h16).mpr h) (of_decide_eq_true hl)
  refine ⟨?_, h16, h⟩
  rw [← up_far (by decide) h16 h, BitVec.add_assoc]
  rfl

/-- One round of the fold as the stepper leaves it: the word first, the multiplier as a number. -/
def foldC (w x : BitVec 64) : BitVec 64 :=
  (w + x) * 18446744072069020081#64 ^^^ ((w + x) * 18446744072069020081#64) >>> 32

theorem foldC_eq (w x : BitVec 64) : foldC w x = foldW x w := by
  unfold foldC foldW
  rw [BitVec.add_comm w x]
  rfl

/-- **The next home's first slot**: the fold as the code runs it, from the count and the key's two words. The offset comes under a
name: with the whole fold in the state the kernel computes it at every field. -/
theorem GenOKx.far_rax (hg : GenOKx st t) {v : Node} (hv : genVar v = false) {d : Nat} {c : BitVec 32} {w3 w1 : BitVec 64}
    (hc : c = up 0 (d + 1)) (h16 : (d + 1) % 8 = 0) (hn : d + 1 < 528) (h3 : w3 = genW3 v) (h1 : w1 = genW1 v) :
    ∃ X, ((((w1 + ((w3 + BitVec.setWidth 64 (c >>> 4)) * 18446744072069020081#64 ^^^
          ((w3 + BitVec.setWidth 64 (c >>> 4)) * 18446744072069020081#64) >>> 32)) * 18446744072069020081#64 ^^^
          ((w1 + ((w3 + BitVec.setWidth 64 (c >>> 4)) * 18446744072069020081#64 ^^^
          ((w3 + BitVec.setWidth 64 (c >>> 4)) * 18446744072069020081#64) >>> 32)) * 18446744072069020081#64) >>> 32) * 11400714819323198485#64) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (BitVec.ofNat 64 (61 - t.lg)))))).toNat &&& 63) &&& 18446744073709551608#64) = X ∧ X.toNat = 8 * t.way v (d + 1) := by
  refine ⟨_, rfl, ?_⟩
  have h := hg.far_step (by rw [fold_fix hv, ← foldC_eq, ← foldC_eq, ← h3, ← h1, ← up_seed (u := 0) (by decide) h16, ← hc]) h16 hn
  rw [shamt8 hg.lg_pos hg.lg_le, BitVec.mul_comm]
  exact h

/-- The same where word 3 is not key: the code adds nothing in the fold's first round. -/
theorem GenOKx.far_rax0 (hg : GenOKx st t) {v : Node} (hv : genVar v = false) (hk : genKey3 v = false) {d : Nat} {c : BitVec 32}
    {w1 : BitVec 64} (hc : c = up 0 (d + 1)) (h16 : (d + 1) % 8 = 0) (hn : d + 1 < 528) (h1 : w1 = genW1 v) :
    ∃ X, ((((w1 + (BitVec.setWidth 64 (c >>> 4) * 18446744072069020081#64 ^^^ (BitVec.setWidth 64 (c >>> 4) * 18446744072069020081#64) >>> 32)) * 18446744072069020081#64 ^^^
          ((w1 + (BitVec.setWidth 64 (c >>> 4) * 18446744072069020081#64 ^^^ (BitVec.setWidth 64 (c >>> 4) * 18446744072069020081#64) >>> 32)) * 18446744072069020081#64) >>> 32) * 11400714819323198485#64) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (BitVec.ofNat 64 (61 - t.lg)))))).toNat &&& 63) &&& 18446744073709551608#64) = X ∧ X.toNat = 8 * t.way v (d + 1) := by
  have h := hg.far_rax hv hc h16 hn (genW3_of_not_key hk).symm h1
  rw [BitVec.zero_add] at h
  exact h

end ConLecheX86.Prove.Store
