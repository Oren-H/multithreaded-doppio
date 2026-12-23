module

public import X86WP.Heap.Bridge

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-! ## Picking a factor -/

theorem hpick_lhere {X B : SepProp} : (X ∗ B) ⊢ X ∗ B := entails_refl _

theorem hpick_rhere {A X : SepProp} : (A ∗ X) ⊢ X ∗ A := by rw [sepConj_comm]; exact entails_refl _

theorem hpick_one {X : SepProp} : X ⊢ X ∗ emp := by rw [sepConj_emp]; exact entails_refl _

theorem hpick_left {A B X FA : SepProp} (h : A ⊢ X ∗ FA) : (A ∗ B) ⊢ X ∗ (FA ∗ B) := by
  rw [← sepConj_assoc]; exact sepConj_mono_left h

theorem hpick_right {A B X FB : SepProp} (h : B ⊢ X ∗ FB) : (A ∗ B) ⊢ X ∗ (A ∗ FB) := by
  rw [sepConj_left_comm]; exact sepConj_mono_right h

/-! ## Entailment by cancellation -/

theorem hent_refl {P : SepProp} : P ⊢ P := entails_refl _

theorem hent_assoc {Q A B C : SepProp} (h : Q ⊢ A ∗ (B ∗ C)) : Q ⊢ (A ∗ B) ∗ C := by
  rw [sepConj_assoc]; exact h

theorem hent_step {Q X F P : SepProp} (h1 : Q ⊢ X ∗ F) (h2 : F ⊢ P) : Q ⊢ X ∗ P :=
  entails_trans h1 (sepConj_mono_right h2)

theorem hent_leaf {Q X : SepProp} (h : Q ⊢ X ∗ emp) : Q ⊢ X := by rw [sepConj_emp] at h; exact h

/-- An owned region out of a read-write cell (weakening a cell to `memRegion`). -/
theorem hpick_region_of_pts64 {Q F : SepProp} {a v : BitVec 64} (h : Q ⊢ (a ↦₆₄ v) ∗ F) :
    Q ⊢ memRegion a 8 ∗ F :=
  entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))

theorem hpick_region_of_ptsW {Q F : SepProp} {w : Width} {a : BitVec 64} {v : w.type}
    (h : Q ⊢ ptsW w a v ∗ F) : Q ⊢ memRegion a w.bytes ∗ F := by
  refine entails_trans h (sepConj_mono_left ?_)
  rw [ptsW_eq]; have := pointsToBytes_memRegion a (bytesW w v); simpa using this

theorem hpick_region_of_pts32 {Q F : SepProp} {a : BitVec 64} {v : BitVec 32} (h : Q ⊢ (a ↦₃₂ v) ∗ F) :
    Q ⊢ memRegion a 4 ∗ F := hpick_region_of_ptsW (w := .W32) h

theorem hpick_region_of_pts16 {Q F : SepProp} {a : BitVec 64} {v : BitVec 16} (h : Q ⊢ (a ↦₁₆ v) ∗ F) :
    Q ⊢ memRegion a 2 ∗ F := hpick_region_of_ptsW (w := .W16) h

theorem hpick_region_of_pts8 {Q F : SepProp} {a : BitVec 64} {v : BitVec 8} (h : Q ⊢ (a ↦₈ v) ∗ F) :
    Q ⊢ memRegion a 1 ∗ F := hpick_region_of_ptsW (w := .W8) h

/-! ## The memory facts by cell -/

theorem MemRd.of_pts8 {P F : SepProp} {a : BitVec 64} {v : BitVec 8} (h : P ⊢ (a ↦₈ v) ∗ F) :
    MemRd (Satisfies P) a .W8 v := MemRd.of_ptsW (w := .W8) h
theorem MemRd.of_pts16 {P F : SepProp} {a : BitVec 64} {v : BitVec 16} (h : P ⊢ (a ↦₁₆ v) ∗ F) :
    MemRd (Satisfies P) a .W16 v := MemRd.of_ptsW (w := .W16) h
theorem MemRd.of_pts32 {P F : SepProp} {a : BitVec 64} {v : BitVec 32} (h : P ⊢ (a ↦₃₂ v) ∗ F) :
    MemRd (Satisfies P) a .W32 v := MemRd.of_ptsW (w := .W32) h
theorem MemRd.of_pts64 {P F : SepProp} {a : BitVec 64} {v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ F) :
    MemRd (Satisfies P) a .W64 v := MemRd.of_ptsW (w := .W64) h

theorem MemRd.of_pts8RO {P F : SepProp} {a : BitVec 64} {v : BitVec 8} (h : P ⊢ (a ↦₈ᵣ v) ∗ F) :
    MemRd (Satisfies P) a .W8 v := MemRd.of_ptsWRO (w := .W8) h
theorem MemRd.of_pts16RO {P F : SepProp} {a : BitVec 64} {v : BitVec 16} (h : P ⊢ (a ↦₁₆ᵣ v) ∗ F) :
    MemRd (Satisfies P) a .W16 v := MemRd.of_ptsWRO (w := .W16) h
theorem MemRd.of_pts32RO {P F : SepProp} {a : BitVec 64} {v : BitVec 32} (h : P ⊢ (a ↦₃₂ᵣ v) ∗ F) :
    MemRd (Satisfies P) a .W32 v := MemRd.of_ptsWRO (w := .W32) h
theorem MemRd.of_pts64RO {P F : SepProp} {a : BitVec 64} {v : BitVec 64} (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) :
    MemRd (Satisfies P) a .W64 v := MemRd.of_ptsWRO (w := .W64) h

theorem MemWr.of_pts8 {P F : SepProp} {a : BitVec 64} {v old : BitVec 8} (h : P ⊢ (a ↦₈ old) ∗ F) :
    MemWr (Satisfies P) a .W8 v (Satisfies ((a ↦₈ v) ∗ F)) := MemWr.of_ptsW (w := .W8) h
theorem MemWr.of_pts16 {P F : SepProp} {a : BitVec 64} {v old : BitVec 16} (h : P ⊢ (a ↦₁₆ old) ∗ F) :
    MemWr (Satisfies P) a .W16 v (Satisfies ((a ↦₁₆ v) ∗ F)) := MemWr.of_ptsW (w := .W16) h
theorem MemWr.of_pts32 {P F : SepProp} {a : BitVec 64} {v old : BitVec 32} (h : P ⊢ (a ↦₃₂ old) ∗ F) :
    MemWr (Satisfies P) a .W32 v (Satisfies ((a ↦₃₂ v) ∗ F)) := MemWr.of_ptsW (w := .W32) h
theorem MemWr.of_pts64 {P F : SepProp} {a : BitVec 64} {v old : BitVec 64} (h : P ⊢ (a ↦₆₄ old) ∗ F) :
    MemWr (Satisfies P) a .W64 v (Satisfies ((a ↦₆₄ v) ∗ F)) := MemWr.of_ptsW (w := .W64) h

theorem MemWr.of_region8 {P F : SepProp} {a : BitVec 64} {v : BitVec 8} (h : P ⊢ memRegion a 1 ∗ F) :
    MemWr (Satisfies P) a .W8 v (Satisfies ((a ↦₈ v) ∗ F)) := MemWr.of_region (w := .W8) h
theorem MemWr.of_region16 {P F : SepProp} {a : BitVec 64} {v : BitVec 16} (h : P ⊢ memRegion a 2 ∗ F) :
    MemWr (Satisfies P) a .W16 v (Satisfies ((a ↦₁₆ v) ∗ F)) := MemWr.of_region (w := .W16) h
theorem MemWr.of_region32 {P F : SepProp} {a : BitVec 64} {v : BitVec 32} (h : P ⊢ memRegion a 4 ∗ F) :
    MemWr (Satisfies P) a .W32 v (Satisfies ((a ↦₃₂ v) ∗ F)) := MemWr.of_region (w := .W32) h
theorem MemWr.of_region64 {P F : SepProp} {a : BitVec 64} {v : BitVec 64} (h : P ⊢ memRegion a 8 ∗ F) :
    MemWr (Satisfies P) a .W64 v (Satisfies ((a ↦₆₄ v) ∗ F)) := MemWr.of_region (w := .W64) h

end X86WP.Heap
