import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open X86WP (RdOK XHost)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem rec_off {base : BitVec 64} {ws : List (BitVec 64)} {P off k : Nat} {r : BitVec 64}
    (hR : SegRec base ws P k) (hw : 8 * ws.length ≤ 2 ^ 64) (hr : r.toNat = P) (hoff : off < 8 * k) :
    (r + BitVec.ofNat 64 off - base).toNat = P - base.toNat + off := by
  obtain ⟨hba, hal, hin⟩ := hR
  have hb := base.isLt
  have hrl := r.isLt
  have hmod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr, hmod]
  by_cases hc : P + off < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc]; omega
  · rw [show (P + off) % 2 ^ 64 = P + off - 2 ^ 64 by omega]; omega

/-- The byte offset of `r` itself from the segment's base (a load with no displacement). -/
theorem rec_off0 {base : BitVec 64} {ws : List (BitVec 64)} {P k : Nat} {r : BitVec 64}
    (hR : SegRec base ws P k) (hw : 8 * ws.length ≤ 2 ^ 64) (hr : r.toNat = P) :
    (r - base).toNat = P - base.toNat := by
  obtain ⟨hba, hal, hin⟩ := hR
  have hb := base.isLt
  simp only [BitVec.toNat_sub, hr]
  omega

theorem rec_al {base : BitVec 64} {ws : List (BitVec 64)} {P off k : Nat} (hb8 : base.toNat % 8 = 0)
    (hR : SegRec base ws P k) (h8 : off % 8 = 0) : (P - base.toNat + off) % 8 = 0 := by
  obtain ⟨hba, hal, -⟩ := hR
  omega

theorem rec_in {base : BitVec 64} {ws : List (BitVec 64)} {P off k : Nat} (hR : SegRec base ws P k)
    (hoff : off < 8 * k) : (P - base.toNat + off) / 8 < ws.length := by
  obtain ⟨hba, -, hin⟩ := hR
  omega

theorem rec_val {base : BitVec 64} {ws : List (BitVec 64)} {P off k : Nat} (hb8 : base.toNat % 8 = 0)
    (hR : SegRec base ws P k) (h8 : off % 8 = 0) :
    (ws.getD ((P - base.toNat + off) / 8) 0#64).toNat = segW base ws (P + off) := by
  obtain ⟨hba, hal, -⟩ := hR
  have e : (P - base.toNat + off) / 8 = (P + off - base.toNat) / 8 := by omega
  rw [e]
  rfl

/-! ## The US words (a 32-bit compare) -/

/-- The low 32 bits of a word whose value is below `2 ^ 32`. -/
theorem us_low {w : BitVec 64} {u : Nat} (h : w.toNat = u) (k : u < 2 ^ 32) :
    (BitVec.setWidth 32 w).toNat = u := by
  rw [BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt k]

/-- The 32-bit compare of two words below `2 ^ 32` decides their equality. -/
theorem us_iff {w1 w2 : BitVec 64} {u1 u2 : Nat} (h1 : w1.toNat = u1) (h2 : w2.toNat = u2)
    (k1 : u1 < 2 ^ 32) (k2 : u2 < 2 ^ 32) :
    BitVec.setWidth 32 w1 = BitVec.setWidth 32 w2 ↔ u1 = u2 := by
  constructor
  · intro h
    rw [← us_low h1 k1, ← us_low h2 k2, h]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [us_low h1 k1, us_low h2 k2, h]

/-! ## The length of a list in a small segment -/

/-- A u32 list in a segment of at most `2 ^ 32` words is shorter than `2 ^ 60` (`lps_eq`'s bound). -/
theorem seg_len_lt {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) (hw : ws.length ≤ 2 ^ 32) : hs.length < 2 ^ 60 := by
  by_cases hne : hs = []
  · rw [hne]
    simp only [List.length_nil]
    first
      | exact Nat.two_pow_pos 60
      | exact Nat.lt_of_lt_of_le Nat.zero_lt_one Nat.one_le_two_pow
      | omega
  · obtain ⟨hba, -, hin⟩ := hseg.1 hne
    omega

/-! ## The cell index of a list in the segment -/

open ConLecheX86.Prove.F9.Pin (halves)
open ConLecheX86.Prove.F11.G0 (cells32)

def segIx (base : BitVec 64) (a : Nat) (hs : List Handle) : Nat :=
  if hs = [] then 0 else (a - base.toNat) / 4

/-- The slice at `segIx` IS the list, as u32 cells. -/
theorem segIx_slice {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) :
    ((halves ws).drop (segIx base a hs)).take hs.length = cells32 hs := by
  by_cases hne : hs = []
  · rw [hne]; simp [cells32]
  · rw [segIx, if_neg hne]; exact PartsRelSlice.slice_eq_cells hseg hb8

/-- The slice lies in the segment. -/
theorem segIx_bound {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) : segIx base a hs + hs.length ≤ 2 * ws.length := by
  by_cases hne : hs = []
  · rw [segIx, if_pos hne, hne]; simp
  · rw [segIx, if_neg hne]; exact PartsRelSlice.seg_bound hseg hne

/-- A nonempty list's pointer is the segment's base plus four times its cell index. -/
theorem segIx_addr {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle} {r : BitVec 64}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) (hw : 8 * ws.length ≤ 2 ^ 64)
    (hr : r.toNat = a) (hne : hs.length ≠ 0) :
    r = base + BitVec.ofNat 64 (4 * segIx base a hs) := by
  have hne' : hs ≠ [] := fun h => hne (by rw [h]; rfl)
  rw [segIx, if_neg hne']
  exact PartsRelSlice.seg_addr hseg hb8 hw hr hne'

/-- The list's bytes are readable (the segment's read fact, narrowed). -/
theorem segIx_rd [XHost] {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    {r : BitVec 64} (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0)
    (hw : 8 * ws.length ≤ 2 ^ 64) (hr : r.toNat = a) (hacc : RdOK base (8 * ws.length)) :
    RdOK r (4 * hs.length) := by
  by_cases hne : hs = []
  · rw [hne]
    simpa using RdOK.zero r
  · obtain ⟨hba, hal, hin⟩ := hseg.1 hne
    refine RdOK.within hacc ?_
    have h1 := base.isLt
    have h2 := r.isLt
    have hd : (r - base).toNat = a - base.toNat := by
      simp only [BitVec.toNat_sub, hr]; omega
    rw [hd]; omega

theorem segIx_eq_iff2 {ba bb : BitVec 64} {wa wb : List (BitVec 64)} {a b : Nat} {as bs : List Handle}
    (hA : SegList ba wa a as) (hB : SegList bb wb b bs) (ha8 : ba.toNat % 8 = 0)
    (hb8 : bb.toNat % 8 = 0) :
    (((halves wa).drop (segIx ba a as)).take as.length =
      ((halves wb).drop (segIx bb b bs)).take bs.length) ↔ as = bs := by
  rw [segIx_slice hA ha8, segIx_slice hB hb8]
  constructor
  · exact fun h => PartsRelSlice.cells32_inj (PartsRelSlice.seg_mem_lt hA) (PartsRelSlice.seg_mem_lt hB) h
  · exact fun h => by rw [h]

/-- **The answer `lps_eq` gives on two lists of one segment**: the slices are equal exactly when the lists are. -/
theorem segIx_eq_iff {base : BitVec 64} {ws : List (BitVec 64)} {a b : Nat} {as bs : List Handle}
    (hA : SegList base ws a as) (hB : SegList base ws b bs) (hb8 : base.toNat % 8 = 0) :
    (((halves ws).drop (segIx base a as)).take as.length =
      ((halves ws).drop (segIx base b bs)).take bs.length) ↔ as = bs := by
  rw [segIx_slice hA hb8, segIx_slice hB hb8]
  constructor
  · exact fun h => PartsRelSlice.cells32_inj (PartsRelSlice.seg_mem_lt hA) (PartsRelSlice.seg_mem_lt hB) h
  · exact fun h => by rw [h]

end ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
