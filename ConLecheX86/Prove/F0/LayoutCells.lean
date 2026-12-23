import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

/-! ## Lists of state words -/

theorem cellsAt_append (S : BitVec 64) (l₁ l₂ : List (Nat × BitVec 64)) :
    cellsAt S (l₁ ++ l₂) = cellsAt S l₁ ∗ cellsAt S l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, cellsAt, emp_sepConj]
  | cons p r ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.cons_append, cellsAt, ih, sepConj_assoc]

theorem cellsAt_perm (S : BitVec 64) {l₁ l₂ : List (Nat × BitVec 64)} (h : l₁.Perm l₂) :
    cellsAt S l₁ = cellsAt S l₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨o, v⟩ := p; simp only [cellsAt, ih]
  | swap p q l => obtain ⟨o, v⟩ := p; obtain ⟨o', v'⟩ := q; simp only [cellsAt]; exact sepConj_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cellsAt_filter (S : BitVec 64) (l : List (Nat × BitVec 64)) (p : Nat × BitVec 64 → Bool) :
    cellsAt S l = cellsAt S (l.filter (fun x => !p x)) ∗ cellsAt S (l.filter p) := by
  rw [← cellsAt_append]
  exact cellsAt_perm S ((List.filter_append_perm p l).symm.trans List.perm_append_comm)

/-! ## Zero bytes -/

theorem at'_add (W : BitVec 64) (a m : Nat) : at' W a + BitVec.ofNat 64 m = at' W (a + m) := by
  rw [at', at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem zbytes_add (a : BitVec 64) (m n : Nat) :
    (a ↦ₛ List.replicate (m + n) 0) = (a ↦ₛ List.replicate m 0) ∗ ((a + BitVec.ofNat 64 m) ↦ₛ List.replicate n 0) := by
  rw [← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

theorem unpack64_zero : unpack64 0 = List.replicate 8 0 := by decide
theorem unpack32_zero : unpack32 0 = List.replicate 4 0 := by decide

theorem unpackL_replicate_zero (n : Nat) : unpackL (List.replicate n (0 : BitVec 64)) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, unpackL, List.flatMap_cons, ← unpackL, ih, unpack64_zero, Nat.mul_succ, Nat.add_comm,
      ← List.replicate_append_replicate]

theorem words64_zero (a : BitVec 64) (n : Nat) :
    (a ↦₆₄* List.replicate n (0 : BitVec 64)) = (a ↦ₛ List.replicate (8 * n) 0) := by
  rw [pointsToWords64_eq_pointsToBytes, unpackL_replicate_zero]

theorem words32_zero (a : BitVec 64) (n : Nat) :
    (a ↦₃₂* List.replicate n (0 : BitVec 32)) = (a ↦ₛ List.replicate (4 * n) 0) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pointsToWords32_cons, ih, pointsTo32_eq_pointsToBytes, unpack32_zero, Nat.mul_succ,
      Nat.add_comm, ← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

/-- The areas `l` lie in `[a, e)` in address order, without overlap. -/
def Fits : Nat → List (Nat × Nat) → Nat → Prop
  | a, [], e => a ≤ e
  | a, (o, n) :: r, e => a ≤ o ∧ Fits (o + n) r e

theorem Fits.le : ∀ {a : Nat} {l : List (Nat × Nat)} {e : Nat}, Fits a l e → a ≤ e
  | _, [], _, h => h
  | _, (_, _) :: _, _, ⟨h1, h2⟩ => by have := Fits.le h2; omega

theorem any_any (P Q : SepProp) : (P ∗ anyHeap) ∗ (Q ∗ anyHeap) ⊢ (P ∗ Q) ∗ anyHeap :=
  Entails.trans (Entails.of_eq (by ac_rfl : _ = (P ∗ Q) ∗ (anyHeap ∗ anyHeap))) (sepConj_mono_right (entails_anyHeap _))

/-- **Carving**: the zero bytes of `[a, e)` are the zero bytes of each area of `l` and the gaps (`anyHeap`). -/
theorem carve (W : BitVec 64) : ∀ (a : Nat) (l : List (Nat × Nat)) (e : Nat), Fits a l e →
    (at' W a ↦ₛ List.replicate (e - a) 0) ⊢ zeroAreas W l ∗ anyHeap
  | a, [], e, _ => by rw [zeroAreas, emp_sepConj]; exact entails_anyHeap _
  | a, (o, n) :: r, e, ⟨h1, h2⟩ => by
    have h3 := Fits.le h2
    have hs : e - a = (o - a) + (n + (e - (o + n))) := by omega
    rw [hs, zbytes_add, zbytes_add, at'_add, at'_add, Nat.add_sub_cancel' h1, zeroAreas]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (carve W (o + n) r e h2))) ?_
    refine Entails.trans (sepConj_mono_left (entails_anyHeap _)) ?_
    refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((at' W o ↦ₛ List.replicate n 0) ∗ zeroAreas W r) ∗
      (anyHeap ∗ anyHeap))) ?_
    exact sepConj_mono_right (entails_anyHeap _)

theorem zeroAreas_append (W : BitVec 64) (l₁ l₂ : List (Nat × Nat)) :
    zeroAreas W (l₁ ++ l₂) = zeroAreas W l₁ ∗ zeroAreas W l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, zeroAreas, emp_sepConj]
  | cons p r ih => obtain ⟨o, n⟩ := p; rw [List.cons_append, zeroAreas, zeroAreas, ih, sepConj_assoc]

theorem zeroAreas_single (W : BitVec 64) (o n : Nat) :
    zeroAreas W [(o, n)] = (at' W o ↦ₛ List.replicate n 0) := by
  rw [zeroAreas, zeroAreas, sepConj_emp]

/-! ## The areas above the boot stack, in address order -/

/-! ## The state words -/

variable [XHost]

end ConLecheX86.Prove.F0.Layout
