module

public import X86WP.Heap.Window
public import X86WP.Rules.Gap.Stack
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

@[xside] theorem MemRd.of_bytes_in {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hk : (ea - a).toNat = off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  rw [X86WP.eq_add_of_toNat hk]; exact MemRd.of_bytes_at h hoff

@[xside] theorem MemRd.of_bytesRO_in {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hk : (ea - a).toNat = off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  rw [X86WP.eq_add_of_toNat hk]; exact MemRd.of_bytesRO_at h hoff

@[xside] theorem MemWr.of_bytes_in {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : Width} {v : w.type} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hk : (ea - a).toNat = off)
    (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) ∗ F)) := by
  rw [X86WP.eq_add_of_toNat hk]; exact MemWr.of_bytes_at h hoff

/-- The length of a list after a store into it (the bound of a later access into the same list). -/
@[xnorm] theorem length_replaceWindow (bs : List (BitVec 8)) (off n : Nat) (ys : List (BitVec 8)) :
    (replaceWindow bs off n ys).length = min off bs.length + ys.length + (bs.length - (off + n)) := by
  simp only [replaceWindow, List.length_append, List.length_take, List.length_drop]

attribute [xnorm] bytesW_length List.drop_zero

end X86WP.Heap
