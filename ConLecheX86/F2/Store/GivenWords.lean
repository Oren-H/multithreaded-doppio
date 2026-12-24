import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Store.Given

section Words
variable {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}

/-- The low bits of word `j`, at any width. -/
theorem wd_low (w : Width) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (BitVec.setWidth w.bits (ws.getD j 0#64)) := by
  have h2 := X86WP.Heap.MemRd.of_words64_in_low (w := w) h he (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left j (by decide)] at h2

/-- The low byte of word `j`. -/
theorem wd_b (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W8 (BitVec.setWidth 8 (ws.getD j 0#64)) := wd_low .W8 h he hj

/-- The low half of word `j`. -/
theorem wd_lo (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64)) := wd_low .W32 h he hj

/-- The high half of word `j`. -/
theorem wd_hi (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (ea - a).toNat = 8 * j + 4) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64 >>> 32)) := by
  have e1 : (8 * j + 4) / 8 = j := by lia
  have e2 : 8 * ((8 * j + 4) % 8) = 32 := by lia
  have h2 := X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h he (by show (8 * j + 4) % 8 + 4 ≤ 8; lia) (by lia)
  rw [e1, e2] at h2
  exact h2

/-- The place of `c(%a,%i,8)` in the list. -/
theorem wd_ix_off {i : BitVec 64} {c : Nat} (hb : 8 * i.toNat + c < 2 ^ 64) :
    (a + i * 8#64 + BitVec.ofNat 64 c - a).toNat = 8 * i.toNat + c := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

/-- `movl c(%a,%i,8)`: the high half of word `i + k`, for `c = 8 k + 4`. -/
theorem wd_ix_hi {i : BitVec 64} (c k : Nat) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * k + 4) (hj : i.toNat + k < ws.length)
    (hb : 8 * i.toNat + c < 2 ^ 64) :
    X86WP.MemRd (Satisfies P) (a + i * 8#64 + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD (i.toNat + k) 0#64 >>> 32)) :=
  wd_hi h (by rw [wd_ix_off hb, hc]; lia) hj

/-- The place of `c(%a)` in the list. -/
theorem wd_c_off {c : Nat} (hc : c < 2 ^ 64) : (a + BitVec.ofNat 64 c - a).toNat = c := by
  rw [show a + BitVec.ofNat 64 c - a = BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- `movq c(%a)`: word `j` of the list at `a`, for `c = 8 j`. -/
theorem wd_c (c j : Nat) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * j) (hj : j < ws.length) (hl : c < 2 ^ 64) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W64 (ws.getD j 0#64) := by
  have h2 := MemRd.of_words64_in h (wd_c_off hl) (by lia) (by lia)
  rwa [hc, Nat.mul_div_cancel_left j (by decide), ← hc] at h2

/-- The same in a list that is only read. -/
theorem wd_c_ro (c j : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hc : c = 8 * j) (hj : j < ws.length) (hl : c < 2 ^ 64) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W64 (ws.getD j 0#64) := by
  have h2 := X86WP.Heap.MemRd.of_words64RO_in h (wd_c_off hl) (by lia) (by lia)
  rwa [hc, Nat.mul_div_cancel_left j (by decide), ← hc] at h2

/-- `movq v, c(%a)`: word `j` of the list becomes `v`. -/
theorem wd_c_set (c j : Nat) {v : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * j) (hj : j < ws.length) (hl : c < 2 ^ 64) :
    X86WP.MemWr (Satisfies P) (a + BitVec.ofNat 64 c) .W64 v (Satisfies ((a ↦₆₄* ws.set j v) ∗ F)) := by
  have h2 := MemWr.of_words64_in (v := v) h (wd_c_off hl) (by lia) (by lia)
  rwa [hc, Nat.mul_div_cancel_left j (by decide), ← hc] at h2

/-- The access check of a load of `n` bytes, `c` bytes behind the list's start. -/
theorem wd_acc [XHost] {N n c : Nat} (h : RdOK a N) (he : (ea - a).toNat = c) (hc : c + n ≤ N) : RdOK ea n :=
  RdOK.within h (by rw [he]; exact hc)
end Words

end ConLecheX86.F2.Store.Given
