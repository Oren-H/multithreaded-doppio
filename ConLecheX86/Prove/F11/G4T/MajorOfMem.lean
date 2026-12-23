import ConLecheX86.Prove.F11.G4T.MajorOfModel
import X86WP.Heap.Words
import X86WP.Heap.Narrow

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

/-! ## Four owned bytes, one u32 cell -/

/-- Every 4-byte list is the little-endian bytes of one 32-bit word (as `bytesW_W64_surj`). -/
theorem bytes4_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Four owned bytes are a u32 cell of some value (as `memRegion_eight`). -/
theorem region4_cell (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytes4_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- A u32 cell is four owned bytes. -/
theorem cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- A W_IB list of u32 cells is owned bytes. -/
theorem ibl_region (a : BitVec 64) (vs : List (BitVec 32)) (hb : 4 * vs.length ≤ 2 ^ 64) :
    (a ↦₃₂* vs) ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    simp only [List.length_cons] at hb
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by omega)]
    exact sepConj_mono (cell32_region a v) (ih _ (by omega))

/-- `4 n` owned bytes are a list of `n` u32 cells of some values. -/
theorem region_ibl (a : BitVec 64) (n : Nat) (hb : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = n⌝ ∗ (a ↦₃₂* vs) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (by rw [pointsToWords32_nil]; exact pure_intro rfl)
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, memRegion_split _ _ _ (by omega), region4_cell,
      sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    refine SepProp.entails_trans (sepConj_mono_right (ih _ (by omega))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun vs => ?_
    refine Entails.sepExists_right (v :: vs) ?_
    rw [pointsToWords32_cons, sepConj_left_comm]
    refine Entails.pure_left fun hl => ?_
    exact pure_intro (by simp [hl])

/-! ## The TMAJ's 64 bytes -/

/-- One cut of owned bytes, at named addresses and sizes. -/
theorem region_cut (a b : BitVec 64) (i j n : Nat) (hb : a + BitVec.ofNat 64 i = b) (hn : i + j = n)
    (hle : n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b j := by
  subst hb hn; exact memRegion_split a i j hle

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
