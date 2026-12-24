import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F1.GivenStep

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F1.Masks

/-- The operand's address, from the list's. -/
theorem addrC (S idx : BitVec 64) (C : Nat) : S + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 C = S + BitVec.ofNat 64 C + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

/-- **The load of a mask.** -/
theorem disp_rd {P F : SepProp} {S idx ea e : BitVec 64} {vs : List (BitVec 32)} (C : Nat) (hk : ea = e) (hf : IxForm e S idx 4 C)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + BitVec.ofNat 64 C) vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [addrC]
  rw [ConLecheX86.Prove.Store.words32_cell _ vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- **The store of a mask.** -/
theorem disp_wr {P F : SepProp} {S idx ea e : BitVec 64} {vs : List (BitVec 32)} {v : BitVec 32} (C : Nat) (hk : ea = e) (hf : IxForm e S idx 4 C)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + BitVec.ofNat 64 C) vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (ConLecheX86.Prove.Store.pointsToWords32 (S + BitVec.ofNat 64 C) (vs.set idx.toNat v) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [addrC]
  rw [ConLecheX86.Prove.Store.words32_cell _ vs _ hb, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) fun m hm => ?_
  rw [← sepConj_assoc, ConLecheX86.Prove.Store.words32_cell_set _ vs _ hb v] at hm
  exact hm

/-- An access inside the masks. -/
theorem wr_disp [XHost] {S idx : BitVec 64} {C n : Nat} (h : WrOK (S + BitVec.ofNat 64 C) (4 * n)) (hn : n ≤ 2 ^ 32) (hi : idx.toNat < n) : WrOK (S + idx * 4#64 + BitVec.ofNat 64 C) 4 := by
  have e := addrC S idx C
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, e]
  exact h.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)

/-- **Ahead of a load of a mask**: the load's value and its access, given to the stepper. -/
theorem mask_look [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S idx : BitVec 64} {vs : List (BitVec 32)} (C : Nat) {n : Nat}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + BitVec.ofNat 64 C) vs ∗ F) (hb : idx.toNat < vs.length) (ha : WrOK (S + BitVec.ofNat 64 C) (4 * n)) (hn : n ≤ 2 ^ 32) (hi : idx.toNat < n)
    (k : X86WP.MemRd (Satisfies P) (S + idx * 4#64 + BitVec.ofNat 64 C) .W32 (vs.getD idx.toNat 0#32) → RdOK (S + idx * 4#64 + BitVec.ofNat 64 C) 4 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := k (disp_rd C rfl rfl h hb) (RdOK.of_wr (wr_disp ha hn hi))

/-- The operand's address, from the list's. -/
theorem addrU (b idx K : BitVec 64) : b + idx * 4#64 - K = b - K + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 0 := by
  rw [show BitVec.ofNat 64 0 = (0#64 : BitVec 64) from rfl, BitVec.add_zero, show BitVec.ofNat 64 4 = (4#64 : BitVec 64) from rfl]
  generalize idx * 4#64 = y
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- An access inside such a list. -/
theorem wr_under [XHost] {b idx K : BitVec 64} {n : Nat} (h : WrOK (b - K) (4 * n)) (hn : n ≤ 2 ^ 32) (hi : idx.toNat < n) : WrOK (b + idx * 4#64 - K) 4 := by
  rw [addrU]
  exact wr_disp (C := 0) (by rw [show BitVec.ofNat 64 0 = (0#64 : BitVec 64) from rfl, BitVec.add_zero]; exact h) hn hi

/-- **The load.** -/
theorem under_rd {P F : SepProp} {b idx K : BitVec 64} {vs : List (BitVec 32)} (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (b - K) vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) (b + idx * 4#64 - K) .W32 (vs.getD idx.toNat 0#32) := by
  refine disp_rd (F := F) (S := b - K) (idx := idx) 0 (addrU b idx K) rfl ?_ hb
  rw [show BitVec.ofNat 64 0 = (0#64 : BitVec 64) from rfl, BitVec.add_zero]
  exact h

/-- **The store.** -/
theorem under_wr {P F : SepProp} {b idx K : BitVec 64} {vs : List (BitVec 32)} {v : BitVec 32} (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (b - K) vs ∗ F) (hb : idx.toNat < vs.length) :
    X86WP.MemWr (Satisfies P) (b + idx * 4#64 - K) .W32 v (Satisfies (ConLecheX86.Prove.Store.pointsToWords32 (b - K) (vs.set idx.toNat v) ∗ F)) := by
  have e : b - K + BitVec.ofNat 64 0 = b - K := by rw [show BitVec.ofNat 64 0 = (0#64 : BitVec 64) from rfl, BitVec.add_zero]
  have := disp_wr (S := b - K) (idx := idx) (v := v) (F := F) 0 (addrU b idx K) rfl (by rw [e]; exact h) hb
  rwa [e] at this

/-- **Ahead of such a load**: its value and its access, given to the stepper. -/
theorem under_look [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {b idx K : BitVec 64} {vs : List (BitVec 32)} {n : Nat}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (b - K) vs ∗ F) (hb : idx.toNat < vs.length) (ha : WrOK (b - K) (4 * n)) (hn : n ≤ 2 ^ 32) (hi : idx.toNat < n)
    (k : X86WP.MemRd (Satisfies P) (b + idx * 4#64 - K) .W32 (vs.getD idx.toNat 0#32) → RdOK (b + idx * 4#64 - K) 4 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := k (under_rd h hb) (RdOK.of_wr (wr_under ha hn hi))

end ConLecheX86.F2.Prove.F1.Masks
