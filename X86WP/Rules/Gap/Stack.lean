module

public import X86WP.Stack
public import X86WP.Heap.Bridge
public import X86WP.Heap.Extra
public import X86WP.Heap.Vec
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

open X86WP.Heap

namespace X86WP

@[xnorm] theorem sub_sub_sub_cancel (x a b : BitVec 64) : (x - a) - (x - b) = b - a := by
  bv_omega
@[xnorm] theorem add_sub_add_cancel (x a b : BitVec 64) : (x + a) - (x + b) = a - b := by
  bv_omega
@[xnorm] theorem add_sub_sub_cancel (x a b : BitVec 64) : (x + a) - (x - b) = a + b := by
  bv_omega
@[xnorm] theorem sub_sub_add_cancel (x a b : BitVec 64) : (x - a) - (x + b) = -(a + b) := by
  bv_omega
@[xnorm] theorem self_sub_sub_cancel (x b : BitVec 64) : x - (x - b) = b := by
  bv_omega
@[xnorm] theorem add_sub_self_cancel (x a : BitVec 64) : (x + a) - x = a := by
  bv_omega

attribute [xnorm] X86WP.Heap.memRegion_zero X86WP.Heap.SepProp.emp_sepConj X86WP.Heap.SepProp.sepConj_emp

theorem eq_sub_of_toNat {r ea : BitVec 64} {k : Nat} (hk : (r - ea).toNat = k) :
    ea = r - BitVec.ofNat 64 k := by
  subst hk; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem eq_add_of_toNat {base ea : BitVec 64} {off : Nat} (hk : (ea - base).toNat = off) :
    ea = base + BitVec.ofNat 64 off := by
  subst hk; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

/-- A store inside the stack grant, `k` bytes below its top `r` (`w.bytes ≤ k ≤ d`). -/
@[xside] theorem MemWr.of_grant_in {P F : SepProp} {r ea : BitVec 64} {d k : Nat} {w : Width} {v : w.type}
    (h : P ⊢ memRegion (r - BitVec.ofNat 64 d) d ∗ F) (hk : (r - ea).toNat = k)
    (hkw : w.bytes ≤ k) (hkd : k ≤ d) (hd : d < 2 ^ 64) :
    MemWr (Satisfies P) ea w v
      (Satisfies (ptsW w ea v ∗ (memRegion (ea + BitVec.ofNat 64 w.bytes) (k - w.bytes) ∗
        (memRegion (ea - BitVec.ofNat 64 (d - k)) (d - k) ∗ F)))) := by
  have hea := eq_sub_of_toNat hk
  apply MemWr.of_region (F := memRegion (ea + BitVec.ofNat 64 w.bytes) (k - w.bytes) ∗
      (memRegion (ea - BitVec.ofNat 64 (d - k)) (d - k) ∗ F))
  refine SepProp.entails_trans h ?_
  rw [memRegion_split_top hkd hd]
  have h1 := memRegion_split (r - BitVec.ofNat 64 k) w.bytes (k - w.bytes) (by omega)
  rw [show w.bytes + (k - w.bytes) = k by omega] at h1
  rw [h1, ← hea]
  have h2 : r - BitVec.ofNat 64 d = ea - BitVec.ofNat 64 (d - k) := by
    subst hea; bv_omega
  rw [h2, SepProp.sepConj_assoc, SepProp.sepConj_assoc]
  exact SepProp.entails_refl _

/-- A vector store inside the stack grant, `k` bytes below its top `r` (`w.bytes ≤ k ≤ d`). -/
@[xside] theorem MemWrA.of_grant_in {P F : SepProp} {r ea : BitVec 64} {d k : Nat} {w : AvxWidth}
    {v : w.type}
    (h : P ⊢ memRegion (r - BitVec.ofNat 64 d) d ∗ F) (hk : (r - ea).toNat = k)
    (hkw : w.bytes ≤ k) (hkd : k ≤ d) (hd : d < 2 ^ 64) :
    MemWrA (Satisfies P) ea w v
      (Satisfies ((ea ↦ₛ bytesA w v) ∗ (memRegion (ea + BitVec.ofNat 64 w.bytes) (k - w.bytes) ∗
        (memRegion (ea - BitVec.ofNat 64 (d - k)) (d - k) ∗ F)))) := by
  have hea := eq_sub_of_toNat hk
  apply MemWrA.of_region (F := memRegion (ea + BitVec.ofNat 64 w.bytes) (k - w.bytes) ∗
      (memRegion (ea - BitVec.ofNat 64 (d - k)) (d - k) ∗ F))
  refine SepProp.entails_trans h ?_
  rw [memRegion_split_top hkd hd]
  have h1 := memRegion_split (r - BitVec.ofNat 64 k) w.bytes (k - w.bytes) (by omega)
  rw [show w.bytes + (k - w.bytes) = k by omega] at h1
  rw [h1, ← hea]
  have h2 : r - BitVec.ofNat 64 d = ea - BitVec.ofNat 64 (d - k) := by
    subst hea; bv_omega
  rw [h2, SepProp.sepConj_assoc, SepProp.sepConj_assoc]
  exact SepProp.entails_refl _

/-- A store inside an owned region `memRegion base n`, at the literal offset `off` (`off + w.bytes ≤ n`). -/
@[xside] theorem MemWr.of_region_in {P F : SepProp} {base ea : BitVec 64} {n off : Nat} {w : Width}
    {v : w.type}
    (h : P ⊢ memRegion base n ∗ F) (hk : (ea - base).toNat = off) (hkn : off + w.bytes ≤ n)
    (hn : n < 2 ^ 64) :
    MemWr (Satisfies P) ea w v
      (Satisfies (ptsW w ea v ∗ (memRegion base off ∗
        (memRegion (ea + BitVec.ofNat 64 w.bytes) (n - off - w.bytes) ∗ F)))) := by
  have hea := eq_add_of_toNat hk
  apply MemWr.of_region (F := memRegion base off ∗
      (memRegion (ea + BitVec.ofNat 64 w.bytes) (n - off - w.bytes) ∗ F))
  refine SepProp.entails_trans h ?_
  have h1 := memRegion_split base off (n - off) (by omega)
  rw [show off + (n - off) = n by omega] at h1
  have h2 := memRegion_split (base + BitVec.ofNat 64 off) w.bytes (n - off - w.bytes) (by omega)
  rw [show w.bytes + (n - off - w.bytes) = n - off by omega] at h2
  rw [h1, h2, ← hea]
  rw [SepProp.sepConj_assoc, SepProp.sepConj_assoc, SepProp.sepConj_left_comm]
  exact SepProp.entails_refl _

end X86WP
