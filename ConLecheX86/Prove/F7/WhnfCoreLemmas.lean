import ConLecheX86.Prove.F7.WhnfCoreBase
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.Whnf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7

/-- The stack needs of the callees in the knot form. -/
structure Needs where
  ng : Nat
  np : Nat
  nm : Nat
  nr : Nat
  ni : Nat
  nrr : Nat
  n1 : Nat

section

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end

/-! ## Numbers -/

/-- The mask `-16` on a 64-bit number rounds it down to a multiple of 16. -/
theorem land_mask16 {n : Nat} (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 16) = n / 16 * 16 := by
  have hm : (2 ^ 64 - 16 : Nat) = (2 ^ 60 - 1) <<< 4 := by rw [Nat.shiftLeft_eq]
  have hq : n / 16 * 16 = (n >>> 4) <<< 4 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · by_cases h64 : i < 64
    · have e : 4 + (i - 4) = i := by lia
      simp [h4, show i - 4 < 60 by lia, e]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by lia) (by lia)))
      simp [this, h4, show ¬ i - 4 < 60 by lia]
  · simp [h4]

/-- The text's buffer size (`leaq 15(,%rax,4), %rcx; andq $-16, %rcx`) is `bufSz k`. -/
theorem bufSz_bv {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64) &&& (BitVec.ofInt 64 (-16)) = BitVec.ofNat 64 (bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 15#64).toNat = 4 * k + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    lia
  have h2 : (BitVec.ofInt 64 (-16)).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by lia), BitVec.toNat_ofNat]
  unfold bufSz; lia

theorem bufSz_ge (k : Nat) : 4 * k ≤ bufSz k := by
  unfold bufSz; lia

theorem bufSz_lt (k : Nat) : bufSz k < 4 * k + 16 := by
  unfold bufSz; lia

theorem bufSz_mod (k : Nat) : bufSz k % 16 = 0 := by
  unfold bufSz; lia

/-! ## The frame's addresses -/

theorem pk_cons (t : MachineData) (p : Handle) (P : List Handle) :
    pk t (p :: P) = pk t P - 16#64 := by
  unfold pk
  simp only [List.length_cons]
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem pk_nil (t : MachineData) : pk t [] = fb t := by
  unfold pk; simp

/-- **A push** (`subq $16, %rsp; movl %ebx, (%rsp)`): the new slot below the old top. -/
theorem pend_push (t : MachineData) (p : Handle) (P : List Handle) :
    ((pk t P - 16#64) ↦₃₂ BitVec.ofNat 32 p) ∗ memRegion (pk t P - 16#64 + 4#64) 12 ∗ PendAt (pk t P) P =
      PendAt (pk t (p :: P)) (p :: P) := by
  rw [pk_cons]
  simp only [PendAt]
  rw [show pk t P - 16#64 + 16#64 = pk t P by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- **A pop** (the store loop: the key at `rsp`, then `addq $16, %rsp`). -/
theorem pend_pop (t : MachineData) (p : Handle) (P : List Handle) :
    PendAt (pk t (p :: P)) (p :: P) =
      ((pk t (p :: P)) ↦₃₂ BitVec.ofNat 32 p) ∗ memRegion (pk t (p :: P) + 4#64) 12 ∗ PendAt (pk t P) P := by
  rw [← pend_push, pk_cons]

/-! ## Spine buffers -/

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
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

/-- A region of `4k` bytes is exactly `k` u32 cells of any contents. -/
theorem memRegion_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) =
      ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a old := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    ext hp
    constructor
    · intro he
      refine ⟨[], ?_⟩
      show (⌜([] : List (BitVec 32)).length = 0⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a []).holds hp
      rw [pure_sepConj]; exact ⟨rfl, he⟩
    · rintro ⟨old, hh⟩
      dsimp only at hh
      rw [pure_sepConj] at hh
      obtain ⟨hl, hh⟩ := hh
      rw [List.length_eq_zero_iff.mp hl] at hh; exact hh
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four,
      ih _ (by lia)]
    ext hp
    constructor
    · rintro ⟨h1, h2, hd, rfl, ⟨v, hv⟩, ⟨old, ho⟩⟩
      dsimp only at ho hv
      rw [pure_sepConj] at ho
      refine ⟨v :: old, ?_⟩
      show (⌜(v :: old).length = k + 1⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a (v :: old)).holds _
      rw [pure_sepConj]
      exact ⟨by simp [ho.1], h1, h2, hd, rfl, hv, ho.2⟩
    · rintro ⟨old, hh⟩
      dsimp only at hh
      rw [pure_sepConj] at hh
      obtain ⟨hl, hh⟩ := hh
      cases old with
      | nil => simp at hl
      | cons v old =>
        rw [ConLecheX86.Prove.Store.pointsToWords32_cons] at hh
        obtain ⟨h1, h2, hd, rfl, hv, ho⟩ := hh
        refine ⟨h1, h2, hd, rfl, ⟨v, hv⟩, ⟨old, ?_⟩⟩
        show (⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) old).holds h2
        rw [pure_sepConj]
        exact ⟨by simpa using hl, ho⟩

/-- A region of `4k` bytes is `k` u32 cells (the buffer handed to `spine_fill`). -/
theorem region_words32 {a : BitVec 64} {k : Nat} (h : a.toNat + 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a old := by
  rw [memRegion_words32 a k (by lia)]; exact fun _ hh => hh

/-- u32 cells are a region again (a buffer freed). -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (h : 4 * ws.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  rw [memRegion_words32 a ws.length h]
  intro hp hh
  refine ⟨ws, ?_⟩
  show (⌜ws.length = ws.length⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws).holds hp
  rw [pure_sepConj]; exact ⟨rfl, hh⟩

/-- A filled buffer given back as a region of its size. -/
theorem buf_region {a : BitVec 64} {ws : List (BitVec 32)} {sz : Nat} (h : 4 * ws.length ≤ sz)
    (h2 : a.toNat + sz ≤ 2 ^ 64) : Buf a ws sz ⊢ memRegion a sz := by
  have e := memRegion_split a (4 * ws.length) (sz - 4 * ws.length) (by lia)
  rw [show 4 * ws.length + (sz - 4 * ws.length) = sz by lia] at e
  rw [e]
  unfold Buf
  exact sepConj_mono_left (words32_region a ws (by lia))

end ConLecheX86.Prove.F7.WhnfCore
