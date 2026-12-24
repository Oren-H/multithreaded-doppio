import ConLecheX86.F2.Entries.InvariantH

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage imageFrom dirImage)
open ConLecheX86.Check.V2 (InBlock ImageSet ImageAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Entries.BridgeProof

theorem union_phys_left {h₁ h₂ : Heap} {a : BitVec 64} {c : HeapCell} (h : h₁.phys a = some c) :
    (h₁.union h₂).phys a = some c := by
  show (h₁.phys a).or (h₂.phys a) = some c
  rw [h]; rfl

/-- The cell of a union at an address where the left heap has none. -/
theorem union_phys_right {h₁ h₂ : Heap} {a : BitVec 64} (h : h₁.phys a = none) :
    (h₁.union h₂).phys a = h₂.phys a := by
  show (h₁.phys a).or (h₂.phys a) = h₂.phys a
  rw [h]; rfl

/-- The cell of a union at an address where the right heap has a cell, the two disjoint. -/
theorem union_phys_right_of {h₁ h₂ : Heap} {x : BitVec 64} {c : HeapCell} (hd : h₁.Disjoint h₂)
    (h : h₂.phys x = some c) : (h₁.union h₂).phys x = some c := by
  rcases hd.1 x with h0 | h0 | ⟨b, h1, h2⟩
  · rw [union_phys_right h0, h]
  · rw [h] at h0; cases h0
  · rw [h] at h2; rw [union_phys_left h1, h2]

/-- The cells of `pointsToBytes`. -/
theorem ptb_cell : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytes a bs).holds h →
    ∀ (j : Nat) (hj : j < bs.length), h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | b :: bs, a, h, hh, j, hj => by
    change (pointsTo8 a b ∗ pointsToBytes (a + 1#64) bs).holds h at hh
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := hh
    cases j with
    | zero =>
      have e : h1 = Heap.singleton a b := h1e
      subst e
      apply union_phys_left
      simp [Heap.singleton]
    | succ j =>
      have ih := ptb_cell bs (a + 1#64) h2 h2h j (by simp at hj; lia)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [ha]
      exact union_phys_right_of hd ih

/-- The cells of `pointsToBytesRO`. -/
theorem ptbRO_cell : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytesRO a bs).holds h →
    ∀ (j : Nat) (hj : j < bs.length), h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | b :: bs, a, h, hh, j, hj => by
    change (pointsTo8RO a b ∗ pointsToBytesRO (a + 1#64) bs).holds h at hh
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := hh
    cases j with
    | zero =>
      have e : h1 = Heap.singletonRO a b := h1e
      subst e
      apply union_phys_left
      simp [Heap.singletonRO]
    | succ j =>
      have ih := ptbRO_cell bs (a + 1#64) h2 h2h j (by simp at hj; lia)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [ha]
      exact union_phys_right_of hd ih

/-- The cells of `imageFrom`: the `i`-th directive's bytes at its address. -/
theorem imageFrom_cell [Kraken.Labels] (addr : Nat → Int64) : ∀ (ds : Program) (i0 : Nat) (h : Heap),
    (imageFrom addr ds i0).holds h → ∀ (i : Nat) d, ds[i]? = some d → ∀ n, n = i0 + i →
    ∀ (j : Nat) (hj : j < (dirImage d (addr n)).length),
      h.phys ((addr n).toBitVec + BitVec.ofNat 64 j) = some (.ro (dirImage d (addr n))[j])
  | [], _, _, _, i, d, hd, _, _, _, _ => by simp at hd
  | d0 :: ds, i0, h, hh, i, d, hd, n, hn, j, hj => by
    change (pointsToBytesRO (addr i0).toBitVec (dirImage d0 (addr i0)) ∗ imageFrom addr ds (i0 + 1)).holds h
      at hh
    obtain ⟨h1, h2, hdis, rfl, h1h, h2h⟩ := hh
    cases i with
    | zero =>
      simp at hd
      subst hd
      have e : n = i0 := hn
      subst e
      exact union_phys_left (ptbRO_cell _ _ h1 h1h j hj)
    | succ i =>
      have hd' : ds[i]? = some d := by simpa using hd
      exact union_phys_right_of hdis (imageFrom_cell addr ds (i0 + 1) h2 h2h i d hd' n (by lia) j hj)

theorem bytesOf_length (b : ByteArray) : (bytesOf b).length = b.size := by
  simp only [bytesOf, List.length_map, Array.length_toList]
  rfl

/-- An address given by its number as `p + i`. -/
theorem eq_add_of_toNat {x p : BitVec 64} {i : Nat} (hx : x.toNat = (p.toNat + i) % 2 ^ 64) :
    x = p + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- Two bytes a memory holds at one address are equal. -/
theorem byte_eq {m : Mem 64} {x : BitVec 64} {b v : BitVec 8} (h1 : m.get? x = some (UInt8.ofBitVec b))
    (h2 : m.get? x = some (UInt8.ofBitVec v)) : b = v := by
  rw [h1] at h2
  have := congrArg UInt8.toBitVec (Option.some.inj h2)
  simpa using this

/-- The cells of the text's image: at an address of `ImageSet`, every heap of `textImage` holds the
image's read-only byte there, the same for every such heap. -/
theorem textImage_cell [Host] {code ro : Program} {k0 k1 : Nat} {x : BitVec 64}
    (hx : ImageSet code ro k0 k1 x.toNat) : ∃ v : BitVec 8, ∀ h : Heap, (textImage code ro k0 k1).holds h →
      h.phys x = some (.ro v) := by
  rcases hx with ⟨i, d, hd, j, hj, hxe⟩ | ⟨i, d, hd, j, hj, hxe⟩
  · refine ⟨(dirImage d (Host.addrOf (k0 + i)))[j], fun h hh => ?_⟩
    obtain ⟨hc, hr, hdi, rfl, hC, -⟩ := hh
    rw [eq_add_of_toNat hxe]
    exact union_phys_left (imageFrom_cell _ code 0 hc hC i d hd i (Nat.zero_add i).symm j hj)
  · refine ⟨(dirImage d (Host.addrOf (k1 + i)))[j], fun h hh => ?_⟩
    obtain ⟨hc, hr, hdi, rfl, -, hR⟩ := hh
    rw [eq_add_of_toNat hxe]
    exact union_phys_right_of hdi (imageFrom_cell _ ro 0 hr hR i d hd i (Nat.zero_add i).symm j hj)

end ConLecheX86.F2.Entries.BridgeProof
