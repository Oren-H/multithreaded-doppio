import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import X86WP.Heap.Words
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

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

theorem lo32_cat (x y : BitVec 32) : BitVec.setWidth 32 (y ++ x) = x := BitVec.setWidth_append_eq_right

theorem hi32_cat (x y : BitVec 32) : BitVec.setWidth 32 ((y ++ x) >>> 32) = y := by
  have e : BitVec.setWidth 32 ((y ++ x) >>> 32) = (y ++ x).extractLsb' 32 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
  rw [e]; exact BitVec.extractLsb'_append_eq_left

/-- Two u32 cells are one u64 cell (the high one the word's high half). -/
theorem cat32 (a : BitVec 64) (x y : BitVec 32) : ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ (y ++ x)) := by
  rw [pointsTo64_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

/-- One cut of owned bytes, at named addresses and sizes. -/
theorem region_cut (a b : BitVec 64) (i j n : Nat) (hb : a + BitVec.ofNat 64 i = b) (hn : i + j = n)
    (hle : n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b j := by
  subst hb hn; exact memRegion_split a i j hle

theorem addr_step (r : BitVec 64) (k i : Nat) :
    r + BitVec.ofNat 64 k + BitVec.ofNat 64 i = r + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The TMAJ's 64 bytes, cut as its fields are written (`TMAJ_IND` 0, `TMAJ_LVLS` 4, `TMAJ_NPC` 8, `TMAJ_NIDX` 12,
`TMAJ_MEMBER` 16, `TMAJ_NPFVS` 20: u32; `TMAJ_DS` 24, `TMAJ_CTORS` 32, `TMAJ_NFS` 40, `TMAJ_PFVS` 48: u64;
`TMAJ_NCTORS` 56, `TMAJ_NNFS` 60: u32). -/
theorem tmaj_split (r : BitVec 64) :
    memRegion r 64 = memRegion r 4 ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 4 ∗
      memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 4 ∗ memRegion (r + 20#64) 4 ∗ memRegion (r + 24#64) 8 ∗
      memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8 ∗ memRegion (r + 56#64) 4 ∗
      memRegion (r + 60#64) 4 := by
  rw [region_cut r (r + 4#64) 4 60 64 rfl rfl (by decide),
    region_cut (r + 4#64) (r + 8#64) 4 56 60 (addr_step r 4 4) rfl (by decide),
    region_cut (r + 8#64) (r + 12#64) 4 52 56 (addr_step r 8 4) rfl (by decide),
    region_cut (r + 12#64) (r + 16#64) 4 48 52 (addr_step r 12 4) rfl (by decide),
    region_cut (r + 16#64) (r + 20#64) 4 44 48 (addr_step r 16 4) rfl (by decide),
    region_cut (r + 20#64) (r + 24#64) 4 40 44 (addr_step r 20 4) rfl (by decide),
    region_cut (r + 24#64) (r + 32#64) 8 32 40 (addr_step r 24 8) rfl (by decide),
    region_cut (r + 32#64) (r + 40#64) 8 24 32 (addr_step r 32 8) rfl (by decide),
    region_cut (r + 40#64) (r + 48#64) 8 16 24 (addr_step r 40 8) rfl (by decide),
    region_cut (r + 48#64) (r + 56#64) 8 8 16 (addr_step r 48 8) rfl (by decide),
    region_cut (r + 56#64) (r + 60#64) 4 4 8 (addr_step r 56 4) rfl (by decide)]

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
