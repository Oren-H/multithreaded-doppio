import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F10.BiInit

/-- `e` is `a + c` (the operand `c(%a)`, normalised). -/
def DispForm (e a : BitVec 64) (c : Nat) : Prop := e = a + BitVec.ofNat 64 c

@[xside] theorem DispForm.intro (a : BitVec 64) (c : Nat) : DispForm (a + BitVec.ofNat 64 c) a c := rfl

theorem h32_ix_addr (a idx : BitVec 64) (c : Nat) :
    a + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 c + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (idx * _)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

theorem h32_disp_addr (a : BitVec 64) (c0 c1 : Nat) (hc : c0 ≤ c1) (hal : (c1 - c0) % 4 = 0) :
    a + BitVec.ofNat 64 c1 = a + BitVec.ofNat 64 c0 + BitVec.ofNat 64 (4 * ((c1 - c0) / 4)) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

/-- `movl c(%a,%idx,4), r`: slot `idx` of the list at `a + c`. -/
@[xside] theorem MemRd.of_h32_ix {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {c : Nat}
    (hk : ea = e) (hf : IxForm e a idx 4 c)
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 c) vs) ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [h32_ix_addr]
  rw [ConLecheX86.Prove.Store.words32_cell _ vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- `movl r, c(%a,%idx,4)`: slot `idx` of the list at `a + c` written. -/
@[xside] theorem MemWr.of_h32_ix {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)} {c : Nat}
    {v : BitVec 32} (hk : ea = e) (hf : IxForm e a idx 4 c)
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 c) vs) ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v
      (Satisfies ((ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 c) (vs.set idx.toNat v)) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [h32_ix_addr]
  rw [ConLecheX86.Prove.Store.words32_cell _ vs _ hb, sepConj_assoc] at h
  refine ConLecheX86.Prove.Store.MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, ConLecheX86.Prove.Store.words32_cell_set _ vs _ hb v] at hm
  exact hm

/-- `movl c1(%a), r`: slot `(c1 - c0) / 4` of the list at `a + c0`. -/
@[xside] theorem MemRd.of_h32_disp {P F : SepProp} {a ea e : BitVec 64} {vs : List (BitVec 32)} {c0 c1 : Nat}
    (hk : ea = e) (hf : DispForm e a c1)
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 c0) vs) ∗ F)
    (hc : c0 ≤ c1) (hal : (c1 - c0) % 4 = 0) (hb : (c1 - c0) / 4 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD ((c1 - c0) / 4) 0#32) := by
  subst hk; simp only [DispForm] at hf; subst hf
  rw [h32_disp_addr a c0 c1 hc hal]
  rw [ConLecheX86.Prove.Store.words32_cell _ vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

end ConLecheX86.Prove.F10.BiInit

namespace ConLecheX86.Prove.F10.BiInit

theorem idx4_eq (S i : BitVec 64) (h : i.toNat < 2 ^ 62) :
    (S + i * 4#64 + 8192#64 - (S + 8192#64)).toNat / 4 = i.toNat := by
  have e : S + i * 4#64 + 8192#64 - (S + 8192#64) = i * 4#64 := by
    rw [BitVec.add_assoc, BitVec.add_comm (i * 4#64), ← BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
  rw [e, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem ofNat_succ64 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add_ofNat]

end ConLecheX86.Prove.F10.BiInit
