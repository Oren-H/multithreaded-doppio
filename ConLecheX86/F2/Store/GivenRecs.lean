import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Store.Given

section Recs
variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
  {P F : SepProp}

omit [XHost] in
/-- The offset of `c(base + 8 r)`. -/
theorem rec_off (base r : BitVec 64) (c n : Nat) (hB : base.toNat + n ≤ 2 ^ 64) (hj : 8 * r.toNat + c < n) :
    (base + r * 8#64 + BitVec.ofNat 64 c - base).toNat = 8 * r.toNat + c := by
  rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The offset of `base + 8 r`. -/
theorem rec_off0 (base r : BitVec 64) (n : Nat) (hB : base.toNat + n ≤ 2 ^ 64) (hj : 8 * r.toNat < n) :
    (base + r * 8#64 - base).toNat = 8 * r.toNat := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem wpS_rec0 (w : Width) (base r : BitVec 64) (ws : List (BitVec 64)) {v : w.type} (h : P ⊢ (base ↦₆₄* ws) ∗ F)
    (hR : RdOK base (8 * ws.length)) (hB : base.toNat + 8 * ws.length ≤ 2 ^ 64) (hj : r.toNat < ws.length)
    (hv : v = BitVec.setWidth w.bits (ws.getD r.toNat 0#64))
    (k : X86WP.MemRd (Satisfies P) (base + r * 8#64) w v → RdOK (base + r * 8#64) w.bytes →
      X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := by
  have e := rec_off0 base r _ hB (by omega : 8 * r.toNat < 8 * ws.length)
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  exact k (hv ▸ wd_low w h e hj) (wd_acc hR e (by omega))

/-- The low half of word `r + j`, `c(base + 8 r)` for `c = 8 j`. -/
theorem wpS_recLo (base r : BitVec 64) (ws : List (BitVec 64)) (c j : Nat) {v : BitVec 32} (h : P ⊢ (base ↦₆₄* ws) ∗ F)
    (hR : RdOK base (8 * ws.length)) (hB : base.toNat + 8 * ws.length ≤ 2 ^ 64) (hc : c = 8 * j)
    (hj : r.toNat + j < ws.length) (hv : v = BitVec.setWidth 32 (ws.getD (r.toNat + j) 0#64))
    (k : X86WP.MemRd (Satisfies P) (base + r * 8#64 + BitVec.ofNat 64 c) .W32 v →
      RdOK (base + r * 8#64 + BitVec.ofNat 64 c) 4 → X86WP.wpS p Q E s (Satisfies P)) :
    X86WP.wpS p Q E s (Satisfies P) := by
  have e := rec_off base r c _ hB (by omega : 8 * r.toNat + c < 8 * ws.length)
  exact k (hv ▸ wd_lo h (by rw [e]; omega) hj) (wd_acc hR e (by omega))

/-- The high half of word `r + j`, `c(base + 8 r)` for `c = 8 j + 4`. -/
theorem wpS_recHi (base r : BitVec 64) (ws : List (BitVec 64)) (c j : Nat) {v : BitVec 32} (h : P ⊢ (base ↦₆₄* ws) ∗ F)
    (hR : RdOK base (8 * ws.length)) (hB : base.toNat + 8 * ws.length ≤ 2 ^ 64) (hc : c = 8 * j + 4)
    (hj : r.toNat + j < ws.length) (hv : v = BitVec.setWidth 32 (ws.getD (r.toNat + j) 0#64 >>> 32))
    (k : X86WP.MemRd (Satisfies P) (base + r * 8#64 + BitVec.ofNat 64 c) .W32 v →
      RdOK (base + r * 8#64 + BitVec.ofNat 64 c) 4 → X86WP.wpS p Q E s (Satisfies P)) :
    X86WP.wpS p Q E s (Satisfies P) := by
  have e := rec_off base r c _ hB (by omega : 8 * r.toNat + c < 8 * ws.length)
  exact k (hv ▸ wd_hi h (by rw [e]; omega) hj) (wd_acc hR e (by omega))
end Recs

end ConLecheX86.F2.Store.Given
