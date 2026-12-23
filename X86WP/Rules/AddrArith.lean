module

public import X86WP.Heap.Pick
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

@[xside] theorem MemRd.of_pts8_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 8}
    (h : P ⊢ (a ↦₈ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W8 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts8 h

@[xside] theorem MemRd.of_pts8RO_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 8}
    (h : P ⊢ (a ↦₈ᵣ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W8 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts8RO h

@[xside] theorem MemWr.of_pts8_eq {P F : SepProp} {a ea : BitVec 64} {v old : BitVec 8}
    (h : P ⊢ (a ↦₈ old) ∗ F) (ha : ea.toNat = a.toNat) :
    X86WP.MemWr (Satisfies P) ea .W8 v (Satisfies ((a ↦₈ v) ∗ F)) := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemWr.of_pts8 h

@[xside] theorem MemRd.of_pts16_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 16}
    (h : P ⊢ (a ↦₁₆ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W16 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts16 h

@[xside] theorem MemRd.of_pts16RO_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 16}
    (h : P ⊢ (a ↦₁₆ᵣ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W16 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts16RO h

@[xside] theorem MemWr.of_pts16_eq {P F : SepProp} {a ea : BitVec 64} {v old : BitVec 16}
    (h : P ⊢ (a ↦₁₆ old) ∗ F) (ha : ea.toNat = a.toNat) :
    X86WP.MemWr (Satisfies P) ea .W16 v (Satisfies ((a ↦₁₆ v) ∗ F)) := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemWr.of_pts16 h

@[xside] theorem MemRd.of_pts32_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 32}
    (h : P ⊢ (a ↦₃₂ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W32 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts32 h

@[xside] theorem MemRd.of_pts32RO_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 32}
    (h : P ⊢ (a ↦₃₂ᵣ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W32 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts32RO h

@[xside] theorem MemWr.of_pts32_eq {P F : SepProp} {a ea : BitVec 64} {v old : BitVec 32}
    (h : P ⊢ (a ↦₃₂ old) ∗ F) (ha : ea.toNat = a.toNat) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((a ↦₃₂ v) ∗ F)) := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemWr.of_pts32 h

@[xside] theorem MemRd.of_pts64_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 64}
    (h : P ⊢ (a ↦₆₄ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W64 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts64 h

@[xside] theorem MemRd.of_pts64RO_eq {P F : SepProp} {a ea : BitVec 64} {v : BitVec 64}
    (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) (ha : ea.toNat = a.toNat) : X86WP.MemRd (Satisfies P) ea .W64 v := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemRd.of_pts64RO h

@[xside] theorem MemWr.of_pts64_eq {P F : SepProp} {a ea : BitVec 64} {v old : BitVec 64}
    (h : P ⊢ (a ↦₆₄ old) ∗ F) (ha : ea.toNat = a.toNat) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies ((a ↦₆₄ v) ∗ F)) := by
  obtain rfl := BitVec.eq_of_toNat_eq ha; exact MemWr.of_pts64 h

end X86WP.Heap
