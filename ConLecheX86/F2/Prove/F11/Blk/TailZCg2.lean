import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## Sums over a mapped list (the arithmetic the group counts need) -/

private theorem sum_map_const {α : Type _} (c : Nat) : ∀ (l : List α),
    (l.map (fun _ => c)).sum = c * l.length
  | [] => by simp
  | _ :: t => by
      rw [List.map_cons, List.sum_cons, sum_map_const c t, List.length_cons, Nat.mul_add,
        Nat.mul_one]
      omega

private theorem sum_map_mul {α : Type _} (c : Nat) (f : α → Nat) : ∀ (l : List α),
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum
  | [] => by simp
  | a :: t => by
      rw [List.map_cons, List.sum_cons, sum_map_mul c f t, List.map_cons, List.sum_cons,
        Nat.mul_add]

private theorem sum_map_add {α : Type _} (u v : α → Nat) : ∀ (l : List α),
    (l.map (fun a => u a + v a)).sum = (l.map u).sum + (l.map v).sum
  | [] => by simp
  | a :: t => by
      rw [List.map_cons, List.sum_cons, sum_map_add u v t, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons]
      omega

/-- At most one member of `List.range k` is `c`: the indicator sums to one when `c < k`. -/
private theorem sum_indicator_range (c : Nat) : ∀ (k : Nat),
    ((List.range k).map (fun m => if c = m then 1 else 0)).sum = if c < k then 1 else 0
  | 0 => by simp
  | n + 1 => by
      rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.map_append,
        List.sum_append, sum_indicator_range c n]
      rcases Nat.lt_trichotomy c n with h | h | h
      · have h1 : c < n + 1 := by omega
        have h2 : c ≠ n := by omega
        simp [h, h1, h2]
      · subst h; simp
      · have h1 : ¬ c < n := by omega
        have h2 : c ≠ n := by omega
        have h3 : ¬ c < n + 1 := by omega
        simp [h1, h2, h3]

/-- The groups are disjoint: the sizes of the groups `f · = m`, `m < k`, add up to at most the whole list. -/
private theorem filter_count_sum_le (f : Nat → Nat) (k : Nat) : ∀ (L : List Nat),
    ((List.range k).map (fun m => (L.filter (fun j => f j == m)).length)).sum ≤ L.length
  | [] => by simp [sum_map_const]
  | a :: t => by
      have hsplit : ∀ m, ((a :: t).filter (fun j => f j == m)).length
          = (if f a = m then 1 else 0) + (t.filter (fun j => f j == m)).length := by
        intro m
        rw [List.filter_cons]
        by_cases h : f a = m
        · simp [h]; omega
        · simp [h]
      simp only [hsplit]
      rw [sum_map_add (fun m => if f a = m then 1 else 0)
        (fun m => (t.filter (fun j => f j == m)).length), sum_indicator_range]
      have ht := filter_count_sum_le f k t
      have hone : (if f a < k then 1 else 0) ≤ 1 := by split <;> omega
      simp only [List.length_cons]
      omega

/-! ## The two halves of SHAPE word 0 -/

/-- The high half of `cgSetHi32 w v` reads back as `v`, for `v < 2 ^ 32`. -/
theorem hi_cgSetHi32 (w : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 32 (cgSetHi32 w v >>> 32)).toNat = v := by
  have hcst : ∀ j, (4294967295 : Nat).testBit j = decide (j < 32) := by
    intro j
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have hbv : BitVec.setWidth 32 (cgSetHi32 w v >>> 32) = BitVec.ofNat 32 v := by
    unfold cgSetHi32
    ext i
    have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h3 : i < 64 := by omega
    have h4 : i < 32 := by omega
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hcst]
    simp [h1, h2, h3, h4]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- The low half of `cgSetHi32 w v` is the low half of `w`. -/
theorem lo_cgSetHi32 (w : BitVec 64) (v : Nat) :
    BitVec.setWidth 32 (cgSetHi32 w v) = BitVec.setWidth 32 w := by
  have e1 : BitVec.setWidth 32 (BitVec.ofNat 64 v <<< 32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.setWidth 32 (4294967295#64) = BitVec.allOnes 32 := rfl
  unfold cgSetHi32
  rw [BitVec.setWidth_or, BitVec.setWidth_and, e1, e2, BitVec.and_allOnes, BitVec.or_zero]

/-! ## The CS words and the entries in groups -/

variable {σ : Type} [IndCtx σ]

/-- The CS words written are three per entry in groups. -/
theorem cgCsWords_length (x : CGArgs σ) : (cgCsWords x).length = 3 * x.total := by
  have hentry : ∀ j m, (cgEntry x j m).length = 3 := by intro j m; simp [cgEntry]
  have hinner : ∀ m, ((x.idx m).flatMap (fun j => cgEntry x j m)).length = 3 * x.cnt m := by
    intro m
    rw [List.length_flatMap]
    simp only [hentry]
    rw [sum_map_const]
  rw [cgCsWords, List.length_flatMap]
  simp only [hinner]
  rw [sum_map_mul 3 x.cnt]
  simp [CGArgs.total, CGArgs.ctor0]

/-- The entries in groups are at most the block's constructors. -/
theorem total_le_nC (x : CGArgs σ) : x.total ≤ x.nC := by
  have h := filter_count_sum_le x.code x.k (List.range x.nC)
  rw [List.length_range] at h
  exact h

/-! ## `cgMs` rewrites word `5 m + 2` only -/

/-- `cgMs` keeps the length of the MS array. -/
theorem cgMs_length (x : CGArgs σ) : (cgMs x).length = x.ms.length := by
  simp [cgMs]

/-- Every MS word other than word `5 m + 2` of an entry is unchanged. -/
theorem cgMs_getD (x : CGArgs σ) (i : Nat) (hi : i % 5 ≠ 2) :
    (cgMs x).getD i 0#64 = x.ms.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [cgMs, List.getElem?_mapIdx]
  cases h : x.ms[i]? with
  | none => simp
  | some w => simp [hi]

/-- Word `5 m + 2` of MS entry `m` holds `MS_CTOR0 | MS_NCTORS` of group `m`. -/
theorem cgMs_getD_two (x : CGArgs σ) (m : Nat) (hm : 5 * m + 2 < x.ms.length) :
    (cgMs x).getD (5 * m + 2) 0#64 = BitVec.ofNat 64 (x.ctor0 m + 2 ^ 32 * x.cnt m) := by
  have h5 : (5 * m + 2) % 5 = 2 := by omega
  have hd : (5 * m + 2) / 5 = m := by omega
  rw [List.getD_eq_getElem?_getD]
  simp only [cgMs, List.getElem?_mapIdx, List.getElem?_eq_getElem hm]
  simp [h5, hd]

end ConLecheX86.F2.Prove.F11.Blk
