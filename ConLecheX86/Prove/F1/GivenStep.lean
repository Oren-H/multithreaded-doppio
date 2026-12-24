import X86WP.Loop.Tactic
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F1.Given

section Step
variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
  {ea : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}

/-- A load's fact before the next step. -/
theorem wpS_rd (h : X86WP.MemRd (Satisfies P) ea w v)
    (k : X86WP.MemRd (Satisfies P) ea w v → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k h

/-- A store's fact before the next step. -/
theorem wpS_wr (h : X86WP.MemWr (Satisfies P) ea w v M)
    (k : X86WP.MemWr (Satisfies P) ea w v M → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k h

/-- A store's fact at a jump, for the block the jump goes to. -/
theorem exit_wr {a : Int64} (h : X86WP.MemWr (Satisfies P) ea w v M)
    (k : X86WP.MemWr (Satisfies P) ea w v M → ExitS E a s (Satisfies P)) : ExitS E a s (Satisfies P) := k h

theorem wpS_frame {A G : SepProp} (he : P ⊢ A ∗ G) (h : ∀ F, F = G → X86WP.wpS p Q E s (Satisfies (A ∗ F))) :
    X86WP.wpS p Q E s (Satisfies P) := fun m hm => h G rfl m (Satisfies.mono he hm)
end Step

section Words
variable {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {j : Nat}

/-- `movq e(%r)`: word `j` of the list. -/
theorem rd_at (e : BitVec 64) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (r + e - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) (r + e) .W64 (ws.getD ((r + e - a).toNat / 8) 0#64) :=
  MemRd.of_words64_in h rfl (by rw [he]; omega) (by rw [he]; omega)

/-- `movq (%r)`: word `j` of the list. -/
theorem rd_at0 (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (r - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) r .W64 (ws.getD ((r - a).toNat / 8) 0#64) :=
  MemRd.of_words64_in h rfl (by rw [he]; omega) (by rw [he]; omega)

/-- `movq c(%a)`: word `j` of the list at `a`, for `c = 8 j`. -/
theorem rd_word (c j : Nat) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c = 8 * j) (hj : j < ws.length) (hl : c < 2 ^ 64) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W64 (ws.getD j 0#64) := by
  have e : (a + BitVec.ofNat 64 c - a).toNat = 8 * j := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, hc]
  have h2 := rd_at (r := a) (BitVec.ofNat 64 c) h e hj
  rwa [e, Nat.mul_div_cancel_left j (by decide)] at h2

/-- `movq v, e(%r)`: word `j` of the list becomes `v`. -/
theorem wr_at (e v : BitVec 64) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (r + e - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemWr (Satisfies P) (r + e) .W64 v (Satisfies ((a ↦₆₄* ws.set ((r + e - a).toNat / 8) v) ∗ F)) :=
  MemWr.of_words64_in h rfl (by rw [he]; omega) (by rw [he]; omega)

/-- `movq v, (%r)`: word `j` of the list becomes `v`. -/
theorem wr_at0 (v : BitVec 64) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (r - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemWr (Satisfies P) r .W64 v (Satisfies ((a ↦₆₄* ws.set ((r - a).toNat / 8) v) ∗ F)) :=
  MemWr.of_words64_in h rfl (by rw [he]; omega) (by rw [he]; omega)

/-- A load at `ea`, word `j` of the list: the index as it stands in the model. -/
theorem rd_to {ea : BitVec 64} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  have h2 := rd_at0 (r := ea) h he hj
  rwa [he, Nat.mul_div_cancel_left j (by decide)] at h2

/-- The place of `r + e` when `r` is word `q` of the list. -/
theorem off_at {e : BitVec 64} {q c L : Nat} (hr : r.toNat = a.toNat + 8 * q) (he : e.toNat = 8 * c) (hc : q + c < L)
    (hL : a.toNat + 8 * L < 2 ^ 64) : (r + e - a).toNat = 8 * (q + c) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, he]; omega

/-- The place of `r` when `r` is word `q` of the list. -/
theorem off_at0 {q L : Nat} (hr : r.toNat = a.toNat + 8 * q) (hc : q < L) (hL : a.toNat + 8 * L < 2 ^ 64) :
    (r - a).toNat = 8 * q := by
  simp only [BitVec.toNat_sub]; omega

variable [XHost] {N n : Nat}

/-- The access check of `rd_at`. -/
theorem acc_at (e : BitVec 64) (h : RdOK a N) (he : (r + e - a).toNat = 8 * j) (hj : 8 * j + n ≤ N) : RdOK (r + e) n :=
  RdOK.within h (by rw [he]; exact hj)

/-- The access check of `rd_to`. -/
theorem acc_to {ea : BitVec 64} (h : RdOK a N) (he : (ea - a).toNat = 8 * j) (hj : 8 * j + n ≤ N) : RdOK ea n :=
  RdOK.within h (by rw [he]; exact hj)

/-- The access check of `wr_at`. -/
theorem wac_at (e : BitVec 64) (h : WrOK a N) (he : (r + e - a).toNat = 8 * j) (hj : 8 * j + n ≤ N) : WrOK (r + e) n :=
  WrOK.within h (by rw [he]; exact hj)
end Words

end ConLecheX86.Prove.F1.Given
