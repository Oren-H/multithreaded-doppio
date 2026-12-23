module

public import X86WP.Heap.Region
public import X86WP.Heap.Bridge
public import X86WP.Core

open Kraken.X64

@[expose] public section

open X86WP.Heap

namespace X86WP

theorem region_top_split {r : BitVec 64} {d n : Nat} (hn : n ≤ d) (hd : d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 d) d =
      memRegion (r - BitVec.ofNat 64 n) n ∗
        memRegion ((r - BitVec.ofNat 64 n) - BitVec.ofNat 64 (d - n)) (d - n) := by
  rw [memRegion_split_top hn hd]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A region of `n` bytes at `a` picked off the top of a grant whose top `r` is `a + n`. -/
theorem hpick_region_top {Q F : SepProp} {r a : BitVec 64} {d n : Nat}
    (h : Q ⊢ memRegion (r - BitVec.ofNat 64 d) d ∗ F) (hea : a = r - BitVec.ofNat 64 n)
    (hn : n ≤ d) (hd : d < 2 ^ 64) :
    Q ⊢ memRegion a n ∗ (memRegion (a - BitVec.ofNat 64 (d - n)) (d - n) ∗ F) := by
  subst hea
  rw [region_top_split hn hd, SepProp.sepConj_assoc] at h
  exact h

/-- A store of `w.bytes` bytes at `ea` just below the top `r` of a grant (a push, a frame store at the
top): the cell, then the rest of the grant top-relative to `ea`. -/
theorem MemWr.of_grant_top {P F : SepProp} {r ea : BitVec 64} {d : Nat} {w : Width} {v : w.type}
    (h : P ⊢ memRegion (r - BitVec.ofNat 64 d) d ∗ F) (hea : ea = r - BitVec.ofNat 64 w.bytes)
    (hn : w.bytes ≤ d) (hd : d < 2 ^ 64) :
    MemWr (SepProp.Satisfies P) ea w v
      (SepProp.Satisfies (ptsW w ea v ∗ (memRegion (ea - BitVec.ofNat 64 (d - w.bytes)) (d - w.bytes) ∗ F))) :=
  MemWr.of_region (hpick_region_top h hea hn hd)

/-- A byte list handed back as an owned region of its length (`n` the length the target names). -/
theorem hpick_region_of_bytes {Q F : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : Q ⊢ (a ↦ₛ bs) ∗ F) (hl : bs.length = n) : Q ⊢ memRegion a n ∗ F :=
  hl ▸ SepProp.entails_trans h (SepProp.sepConj_mono_left (pointsToBytes_memRegion a bs))

/-! ## Inside a region: locals of a frame, slots below a frame -/

end X86WP
