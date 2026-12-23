import ConLecheX86.Prove.Walk.AbsGoFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo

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
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by omega); rwa [key j hj] at this

/-- The top eight bytes of a region below `q`. -/
theorem top8 {q : BitVec 64} {D : Nat} (h : 8 ≤ D) (hD : D < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 D) D = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (D - 8)) (D - 8) :=
  region_top_split h hD

/-- **The memo slot written at `abs_go__out`** (key at word `2j`, stamp at the low half and result at the high
half of word `2j + 1`) is `wPut`. -/
theorem area_put (ws : List (BitVec 64)) (rc wbase : BitVec 64) (j : Nat) (key : BitVec 64) (g res : BitVec 32)
    (h0 : (rc - wbase).toNat = 16 * j) (h8 : (rc + 8#64 - wbase).toNat = 16 * j + 8)
    (h12 : (rc + 12#64 - wbase).toNat = 16 * j + 12) :
    ((ws.set ((rc - wbase).toNat / 8) key).set ((rc + 8#64 - wbase).toNat / 8)
        (putW ((ws.set ((rc - wbase).toNat / 8) key).getD ((rc + 8#64 - wbase).toNat / 8) 0#64)
          ((rc + 8#64 - wbase).toNat % 8) Width.W32 g)).set ((rc + 12#64 - wbase).toNat / 8)
      (putW (((ws.set ((rc - wbase).toNat / 8) key).set ((rc + 8#64 - wbase).toNat / 8)
        (putW ((ws.set ((rc - wbase).toNat / 8) key).getD ((rc + 8#64 - wbase).toNat / 8) 0#64)
          ((rc + 8#64 - wbase).toNat % 8) Width.W32 g)).getD ((rc + 12#64 - wbase).toNat / 8) 0#64)
        ((rc + 12#64 - wbase).toNat % 8) Width.W32 res) = wPut ws j key g res := by
  rw [h0, h8, h12]
  have e1 : 16 * j / 8 = 2 * j := by omega
  have e2 : (16 * j + 8) / 8 = 2 * j + 1 := by omega
  have e3 : (16 * j + 8) % 8 = 0 := by omega
  have e4 : (16 * j + 12) / 8 = 2 * j + 1 := by omega
  have e5 : (16 * j + 12) % 8 = 4 := by omega
  rw [e1, e2, e3, e4, e5]
  rfl

/-- The three offsets of the slot from the area's address, with no wrap. -/
theorem slot_offs {rc wbase : BitVec 64} {j : Nat} (hr : rc.toNat = wbase.toNat + 16 * j)
    (hnw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hj : 2 * j + 1 < aWords) :
    (rc - wbase).toNat = 16 * j ∧ (rc + 8#64 - wbase).toNat = 16 * j + 8 ∧
      (rc + 12#64 - wbase).toNat = 16 * j + 12 := by
  simp only [aWords, kWords] at *
  have := wbase.isLt
  refine ⟨?_, ?_, ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

end ConLecheX86.Prove.Walk.AbsGo
