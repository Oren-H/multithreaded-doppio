import ConLecheX86.Prove.Walk.LiftGoFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.Prove.Walk

theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

variable [XHost]

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by lia); rwa [key j hj] at this

/-- The top eight bytes of a region below `q`. -/
theorem top8 {q : BitVec 64} {D : Nat} (h : 8 ≤ D) (hD : D < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 D) D = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (D - 8)) (D - 8) :=
  region_top_split h hD

/-- **The frame of a compound arm as one region again**: the five pushed words below `r + 40` and the rest of the
reservation `dd` (`r` = the stack pointer at `lift_go__out` after the pops' reads, i.e. the entry's `rsp - 40`). -/
theorem region5 (r : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗
        (memRegion r 8 ∗ memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40))))) := by
  rw [top8 (q := r + 40#64) (by lia) hd, show r + 40#64 - 8#64 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 32#64) (D := dd - 8) (by lia) (by lia), show r + 32#64 - 8#64 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 24#64) (D := dd - 8 - 8) (by lia) (by lia), show r + 24#64 - 8#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 16#64) (D := dd - 8 - 8 - 8) (by lia) (by lia), show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 8#64) (D := dd - 8 - 8 - 8 - 8) (by lia) (by lia), show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 8 - 8 - 8 - 8 - 8 = dd - 40 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 8 - 8 - 8 - 8 - 8) = r + 40#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

/-- The three offsets of the slot from the area's address, with no wrap. -/
theorem slot_offs {rc wbase : BitVec 64} {j : Nat} (hr : rc.toNat = wbase.toNat + 16 * j)
    (hnw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hj : 2 * j + 1 < aWords) :
    (rc - wbase).toNat = 16 * j ∧ (rc + 8#64 - wbase).toNat = 16 * j + 8 ∧
      (rc + 12#64 - wbase).toNat = 16 * j + 12 := by
  simp only [aWords, kWords] at *
  have := wbase.isLt
  refine ⟨?_, ?_, ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> lia

end ConLecheX86.Prove.Walk.LiftGo
