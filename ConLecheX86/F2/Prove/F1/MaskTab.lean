import ConLecheX86.F2.Prove.F1.Masks
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F1.Masks

/-- The cells of the names' table. -/
def TabCells (S : BitVec 64) (T : NTab) : SepProp := (S + 3133440#64) ↦₆₄* packs T.keys T.bits

/-- The place `c` of the table: its address as the text's operand gives it. -/
theorem place_addr (S c : BitVec 64) (o : Nat) : S + c * 8#64 + BitVec.ofNat 64 (3133440 + o) = S + 3133440#64 + BitVec.ofNat 64 (8 * c.toNat) + BitVec.ofNat 64 o := by
  have e : c * 8#64 = BitVec.ofNat 64 (8 * c.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]; rfl
  rw [e, ← BitVec.ofNat_add_ofNat]
  ac_rfl

/-- A hash of 32 bits is a place. -/
theorem hash_lt (v : BitVec 32) : (BitVec.setWidth 64 (v >>> 24)).toNat < 256 := by
  have := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- The next place. -/
theorem step_place (c : BitVec 64) : (BitVec.setWidth 64 ((BitVec.setWidth 32 c + 1#32) &&& 255#32)).toNat = (c.toNat + 1) % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat]; omega

variable [XHost]

omit [XHost] in
theorem packs_lo_shift {lo hi : List (BitVec 32)} (h : lo.length = hi.length) (i : Nat) : ((packs lo hi).getD i 0#64 >>> (8 * 0)).setWidth 32 = lo.getD i 0#32 := by
  rw [Nat.mul_zero, BitVec.ushiftRight_zero]; exact packs_lo h i

/-- The access of one half of a place. -/
theorem tab_ok {S : BitVec 64} (h : RdOK (S + 3133440#64) 2048) {c : BitVec 64} (hc : c.toNat < 256) : RdOK (S + c * 8#64 + 3133440#64) 4 ∧ RdOK (S + c * 8#64 + 3133444#64) 4 := by
  have key : ∀ o, o ≤ 4 → RdOK (S + c * 8#64 + BitVec.ofNat 64 (3133440 + o)) 4 := fun o ho => by
    rw [place_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.sub _ _ (by omega)
  exact ⟨key 0 (by decide), key 4 (by decide)⟩

variable {T : NTab} {P F : SepProp} {S c : BitVec 64}

/-- **A place's key** is read. -/
theorem tab_key (hT : T.OK) (h : P ⊢ TabCells S T ∗ F) (hc : c.toNat < 256) : X86WP.MemRd (Satisfies P) (S + c * 8#64 + 3133440#64) .W32 (T.key c.toNat) := by
  have e := hT.klen.trans hT.blen.symm
  have r := MemRd.of_words64_word (o := 0) (w := .W32) (j := c.toNat) h (by decide) (by rw [packs_length e, hT.klen]; exact hc)
  rw [← place_addr, packs_lo_shift e] at r
  exact r

/-- **A place's bits** are read. -/
theorem tab_bit (hT : T.OK) (h : P ⊢ TabCells S T ∗ F) (hc : c.toNat < 256) : X86WP.MemRd (Satisfies P) (S + c * 8#64 + 3133444#64) .W32 (T.bit c.toNat) := by
  have e := hT.klen.trans hT.blen.symm
  have r := MemRd.of_words64_word (o := 4) (w := .W32) (j := c.toNat) h (by decide) (by rw [packs_length e, hT.klen]; exact hc)
  rw [← place_addr, packs_hi' e] at r
  exact r

/-- **A name's handle goes into the place `c`.** -/
theorem tab_put_key {ks bs : List (BitVec 32)} (h1 : ks.length = 256) (h2 : bs.length = 256) (h : P ⊢ ((S + 3133440#64) ↦₆₄* packs ks bs) ∗ F) (hc : c.toNat < 256) (v : BitVec 32) :
    X86WP.MemWr (Satisfies P) (S + c * 8#64 + 3133440#64) .W32 v (Satisfies (((S + 3133440#64) ↦₆₄* packs (ks.set c.toNat v) bs) ∗ F)) := by
  have e := h1.trans h2.symm
  have r := MemWr.of_words64_word (o := 0) (w := .W32) (j := c.toNat) (v := v) h (by decide) (by rw [packs_length e, h1]; exact hc)
  rw [← place_addr, packs_set_lo e] at r
  exact r

/-- **Its bits.** -/
theorem tab_put_bit {ks bs : List (BitVec 32)} (h1 : ks.length = 256) (h2 : bs.length = 256) (h : P ⊢ ((S + 3133440#64) ↦₆₄* packs ks bs) ∗ F) (hc : c.toNat < 256) (v : BitVec 32) :
    X86WP.MemWr (Satisfies P) (S + c * 8#64 + 3133444#64) .W32 v (Satisfies (((S + 3133440#64) ↦₆₄* packs ks (bs.set c.toNat v)) ∗ F)) := by
  have e := h1.trans h2.symm
  have r := MemWr.of_words64_word (o := 4) (w := .W32) (j := c.toNat) (v := v) h (by decide) (by rw [packs_length e, h1]; exact hc)
  rw [← place_addr, packs_set_hi e] at r
  exact r

/-- The access for the stores. -/
theorem tab_wok (h : WrOK (S + 3133440#64) 2048) (hc : c.toNat < 256) : WrOK (S + c * 8#64 + 3133440#64) 4 ∧ WrOK (S + c * 8#64 + 3133444#64) 4 := by
  have key : ∀ o, o ≤ 4 → WrOK (S + c * 8#64 + BitVec.ofNat 64 (3133440 + o)) 4 := fun o ho => by
    rw [place_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.sub _ _ (by omega)
  exact ⟨key 0 (by decide), key 4 (by decide)⟩

end ConLecheX86.F2.Prove.F1.Masks
